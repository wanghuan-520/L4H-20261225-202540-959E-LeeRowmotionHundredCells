import PeriodPrefix

namespace AllDiagrams.NumericCompact30

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b2368 : Bucket := ([1961, 246, 721], [[9, 4, 3, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs2368 : b2368.2.all (fun w => decide (numericShortKey w = b2368.1)) = true := by decide +kernel

private theorem pass2368 : (mixedCheck b2368 || distinguishes numericPairs b2368) = true := by
  rw [show mixedCheck b2368 = true from (numericMixedCheck_eq b2368).symm.trans (by decide +kernel : numericMixedCheck b2368 = true), Bool.true_or]

def b2369 : Bucket := ([1961, 256, 772], [[10, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs2369 : b2369.2.all (fun w => decide (numericShortKey w = b2369.1)) = true := by decide +kernel

private theorem pass2369 : (mixedCheck b2369 || distinguishes numericPairs b2369) = true := by
  rw [show mixedCheck b2369 = true from (numericMixedCheck_eq b2369).symm.trans (by decide +kernel : numericMixedCheck b2369 = true), Bool.true_or]

def b2370 : Bucket := ([1963, 241, 687], [[7, 7, 5, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs2370 : b2370.2.all (fun w => decide (numericShortKey w = b2370.1)) = true := by decide +kernel

private theorem pass2370 : (mixedCheck b2370 || distinguishes numericPairs b2370) = true := by
  rw [show mixedCheck b2370 = true from (numericMixedCheck_eq b2370).symm.trans (by decide +kernel : numericMixedCheck b2370 = true), Bool.true_or]

def b2371 : Bucket := ([1965, 243, 710], [[7, 4, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs2371 : b2371.2.all (fun w => decide (numericShortKey w = b2371.1)) = true := by decide +kernel

private theorem pass2371 : (mixedCheck b2371 || distinguishes numericPairs b2371) = true := by
  rw [show mixedCheck b2371 = true from (numericMixedCheck_eq b2371).symm.trans (by decide +kernel : numericMixedCheck b2371 = true), Bool.true_or]

def b2372 : Bucket := ([1965, 249, 728], [[9, 8, 4, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs2372 : b2372.2.all (fun w => decide (numericShortKey w = b2372.1)) = true := by decide +kernel

private theorem pass2372 : (mixedCheck b2372 || distinguishes numericPairs b2372) = true := by
  rw [show mixedCheck b2372 = true from (numericMixedCheck_eq b2372).symm.trans (by decide +kernel : numericMixedCheck b2372 = true), Bool.true_or]

def b2373 : Bucket := ([1966, 246, 728], [[9, 4, 4, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs2373 : b2373.2.all (fun w => decide (numericShortKey w = b2373.1)) = true := by decide +kernel

private theorem pass2373 : (mixedCheck b2373 || distinguishes numericPairs b2373) = true := by
  rw [show mixedCheck b2373 = true from (numericMixedCheck_eq b2373).symm.trans (by decide +kernel : numericMixedCheck b2373 = true), Bool.true_or]

def b2374 : Bucket := ([1966, 250, 724], [[7, 6, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2374 : b2374.2.all (fun w => decide (numericShortKey w = b2374.1)) = true := by decide +kernel

private theorem pass2374 : (mixedCheck b2374 || distinguishes numericPairs b2374) = true := by
  rw [show mixedCheck b2374 = true from (numericMixedCheck_eq b2374).symm.trans (by decide +kernel : numericMixedCheck b2374 = true), Bool.true_or]

def b2375 : Bucket := ([1968, 240, 697], [[7, 5, 3, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs2375 : b2375.2.all (fun w => decide (numericShortKey w = b2375.1)) = true := by decide +kernel

private theorem pass2375 : (mixedCheck b2375 || distinguishes numericPairs b2375) = true := by
  rw [show mixedCheck b2375 = true from (numericMixedCheck_eq b2375).symm.trans (by decide +kernel : numericMixedCheck b2375 = true), Bool.true_or]

def b2376 : Bucket := ([1969, 237, 670], [[8, 5, 5, 3, 3, 2, 2, 2], [8, 8, 5, 3, 3, 1, 1, 1]])

private theorem hs2376 : b2376.2.all (fun w => decide (numericShortKey w = b2376.1)) = true := by decide +kernel

private theorem pass2376 : (mixedCheck b2376 || distinguishes numericPairs b2376) = true := by
  rw [show mixedCheck b2376 = true from (numericMixedCheck_eq b2376).symm.trans (by decide +kernel : numericMixedCheck b2376 = true), Bool.true_or]

def b2377 : Bucket := ([1971, 229, 632], [[7, 6, 6, 4, 3, 2, 1, 1]])

private theorem hs2377 : b2377.2.all (fun w => decide (numericShortKey w = b2377.1)) = true := by decide +kernel

private theorem pass2377 : (mixedCheck b2377 || distinguishes numericPairs b2377) = true := by
  rw [show mixedCheck b2377 = true from (numericMixedCheck_eq b2377).symm.trans (by decide +kernel : numericMixedCheck b2377 = true), Bool.true_or]

def b2378 : Bucket := ([1972, 244, 718], [[8, 4, 3, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs2378 : b2378.2.all (fun w => decide (numericShortKey w = b2378.1)) = true := by decide +kernel

private theorem pass2378 : (mixedCheck b2378 || distinguishes numericPairs b2378) = true := by
  rw [show mixedCheck b2378 = true from (numericMixedCheck_eq b2378).symm.trans (by decide +kernel : numericMixedCheck b2378 = true), Bool.true_or]

def b2379 : Bucket := ([1973, 248, 726], [[7, 5, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2379 : b2379.2.all (fun w => decide (numericShortKey w = b2379.1)) = true := by decide +kernel

private theorem pass2379 : (mixedCheck b2379 || distinguishes numericPairs b2379) = true := by
  rw [show mixedCheck b2379 = true from (numericMixedCheck_eq b2379).symm.trans (by decide +kernel : numericMixedCheck b2379 = true), Bool.true_or]

def b2380 : Bucket := ([1973, 258, 773], [[10, 5, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2380 : b2380.2.all (fun w => decide (numericShortKey w = b2380.1)) = true := by decide +kernel

private theorem pass2380 : (mixedCheck b2380 || distinguishes numericPairs b2380) = true := by
  rw [show mixedCheck b2380 = true from (numericMixedCheck_eq b2380).symm.trans (by decide +kernel : numericMixedCheck b2380 = true), Bool.true_or]

def b2381 : Bucket := ([1974, 231, 653], [[8, 5, 5, 5, 3, 2, 1, 1], [8, 6, 5, 4, 4, 1, 1, 1]])

private theorem hs2381 : b2381.2.all (fun w => decide (numericShortKey w = b2381.1)) = true := by decide +kernel

private theorem pass2381 : (mixedCheck b2381 || distinguishes numericPairs b2381) = true := by
  rw [show mixedCheck b2381 = true from (numericMixedCheck_eq b2381).symm.trans (by decide +kernel : numericMixedCheck b2381 = true), Bool.true_or]

def b2382 : Bucket := ([1974, 240, 671], [[7, 7, 4, 3, 2, 2, 2, 2, 1]])

private theorem hs2382 : b2382.2.all (fun w => decide (numericShortKey w = b2382.1)) = true := by decide +kernel

private theorem pass2382 : (mixedCheck b2382 || distinguishes numericPairs b2382) = true := by
  rw [show mixedCheck b2382 = true from (numericMixedCheck_eq b2382).symm.trans (by decide +kernel : numericMixedCheck b2382 = true), Bool.true_or]

def b2383 : Bucket := ([1974, 246, 721], [[7, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2383 : b2383.2.all (fun w => decide (numericShortKey w = b2383.1)) = true := by decide +kernel

private theorem pass2383 : (mixedCheck b2383 || distinguishes numericPairs b2383) = true := by
  rw [show mixedCheck b2383 = true from (numericMixedCheck_eq b2383).symm.trans (by decide +kernel : numericMixedCheck b2383 = true), Bool.true_or]

def b2384 : Bucket := ([1975, 240, 698], [[9, 5, 4, 4, 4, 1, 1, 1, 1], [9, 5, 5, 5, 2, 1, 1, 1, 1]])

private theorem hs2384 : b2384.2.all (fun w => decide (numericShortKey w = b2384.1)) = true := by decide +kernel

private theorem pass2384 : (mixedCheck b2384 || distinguishes numericPairs b2384) = true := by
  rw [show mixedCheck b2384 = true from (numericMixedCheck_eq b2384).symm.trans (by decide +kernel : numericMixedCheck b2384 = true), Bool.true_or]

def b2385 : Bucket := ([1975, 241, 694], [[7, 6, 3, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs2385 : b2385.2.all (fun w => decide (numericShortKey w = b2385.1)) = true := by decide +kernel

private theorem pass2385 : (mixedCheck b2385 || distinguishes numericPairs b2385) = true := by
  rw [show mixedCheck b2385 = true from (numericMixedCheck_eq b2385).symm.trans (by decide +kernel : numericMixedCheck b2385 = true), Bool.true_or]

def b2386 : Bucket := ([1976, 244, 712], [[9, 4, 4, 3, 3, 2, 2, 2, 1], [9, 8, 5, 3, 1, 1, 1, 1, 1]])

private theorem hs2386 : b2386.2.all (fun w => decide (numericShortKey w = b2386.1)) = true := by decide +kernel

private theorem pass2386 : (mixedCheck b2386 || distinguishes numericPairs b2386) = true := by
  rw [show mixedCheck b2386 = true from (numericMixedCheck_eq b2386).symm.trans (by decide +kernel : numericMixedCheck b2386 = true), Bool.true_or]

def b2387 : Bucket := ([1976, 247, 721], [[7, 5, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2387 : b2387.2.all (fun w => decide (numericShortKey w = b2387.1)) = true := by decide +kernel

private theorem pass2387 : (mixedCheck b2387 || distinguishes numericPairs b2387) = true := by
  rw [show mixedCheck b2387 = true from (numericMixedCheck_eq b2387).symm.trans (by decide +kernel : numericMixedCheck b2387 = true), Bool.true_or]

def b2388 : Bucket := ([1977, 240, 685], [[6, 5, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs2388 : b2388.2.all (fun w => decide (numericShortKey w = b2388.1)) = true := by decide +kernel

private theorem pass2388 : (mixedCheck b2388 || distinguishes numericPairs b2388) = true := by
  rw [show mixedCheck b2388 = true from (numericMixedCheck_eq b2388).symm.trans (by decide +kernel : numericMixedCheck b2388 = true), Bool.true_or]

def b2389 : Bucket := ([1979, 232, 655], [[8, 5, 4, 4, 4, 2, 2, 1], [8, 7, 5, 5, 2, 1, 1, 1]])

private theorem hs2389 : b2389.2.all (fun w => decide (numericShortKey w = b2389.1)) = true := by decide +kernel

private theorem pass2389 : (mixedCheck b2389 || distinguishes numericPairs b2389) = true := by
  rw [show mixedCheck b2389 = true from (numericMixedCheck_eq b2389).symm.trans (by decide +kernel : numericMixedCheck b2389 = true), Bool.true_or]

def b2390 : Bucket := ([1979, 242, 698], [[8, 5, 3, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs2390 : b2390.2.all (fun w => decide (numericShortKey w = b2390.1)) = true := by decide +kernel

private theorem pass2390 : (mixedCheck b2390 || distinguishes numericPairs b2390) = true := by
  rw [show mixedCheck b2390 = true from (numericMixedCheck_eq b2390).symm.trans (by decide +kernel : numericMixedCheck b2390 = true), Bool.true_or]

def b2391 : Bucket := ([1979, 251, 738], [[10, 4, 3, 3, 2, 2, 2, 2, 1, 1], [10, 8, 4, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2391 : b2391.2.all (fun w => decide (numericShortKey w = b2391.1)) = true := by decide +kernel

private theorem pass2391 : (mixedCheck b2391 || distinguishes numericPairs b2391) = true := by
  rw [show mixedCheck b2391 = true from (numericMixedCheck_eq b2391).symm.trans (by decide +kernel : numericMixedCheck b2391 = true), Bool.true_or]

def b2392 : Bucket := ([1983, 243, 695], [[6, 5, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2392 : b2392.2.all (fun w => decide (numericShortKey w = b2392.1)) = true := by decide +kernel

private theorem pass2392 : (mixedCheck b2392 || distinguishes numericPairs b2392) = true := by
  rw [show mixedCheck b2392 = true from (numericMixedCheck_eq b2392).symm.trans (by decide +kernel : numericMixedCheck b2392 = true), Bool.true_or]

def b2393 : Bucket := ([1983, 249, 713], [[7, 7, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2393 : b2393.2.all (fun w => decide (numericShortKey w = b2393.1)) = true := by decide +kernel

private theorem pass2393 : (mixedCheck b2393 || distinguishes numericPairs b2393) = true := by
  rw [show mixedCheck b2393 = true from (numericMixedCheck_eq b2393).symm.trans (by decide +kernel : numericMixedCheck b2393 = true), Bool.true_or]

def b2394 : Bucket := ([1983, 252, 747], [[8, 6, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2394 : b2394.2.all (fun w => decide (numericShortKey w = b2394.1)) = true := by decide +kernel

private theorem pass2394 : (mixedCheck b2394 || distinguishes numericPairs b2394) = true := by
  rw [show mixedCheck b2394 = true from (numericMixedCheck_eq b2394).symm.trans (by decide +kernel : numericMixedCheck b2394 = true), Bool.true_or]

def b2395 : Bucket := ([1984, 232, 656], [[7, 5, 5, 4, 3, 3, 1, 1, 1]])

private theorem hs2395 : b2395.2.all (fun w => decide (numericShortKey w = b2395.1)) = true := by decide +kernel

private theorem pass2395 : (mixedCheck b2395 || distinguishes numericPairs b2395) = true := by
  rw [show mixedCheck b2395 = true from (numericMixedCheck_eq b2395).symm.trans (by decide +kernel : numericMixedCheck b2395 = true), Bool.true_or]

def b2396 : Bucket := ([1985, 229, 635], [[7, 6, 5, 4, 3, 3, 1, 1]])

private theorem hs2396 : b2396.2.all (fun w => decide (numericShortKey w = b2396.1)) = true := by decide +kernel

private theorem pass2396 : (mixedCheck b2396 || distinguishes numericPairs b2396) = true := by
  rw [show mixedCheck b2396 = true from (numericMixedCheck_eq b2396).symm.trans (by decide +kernel : numericMixedCheck b2396 = true), Bool.true_or]

def b2397 : Bucket := ([1985, 233, 656], [[7, 6, 5, 5, 2, 2, 1, 1, 1]])

private theorem hs2397 : b2397.2.all (fun w => decide (numericShortKey w = b2397.1)) = true := by decide +kernel

private theorem pass2397 : (mixedCheck b2397 || distinguishes numericPairs b2397) = true := by
  rw [show mixedCheck b2397 = true from (numericMixedCheck_eq b2397).symm.trans (by decide +kernel : numericMixedCheck b2397 = true), Bool.true_or]

def b2398 : Bucket := ([1985, 247, 732], [[8, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs2398 : b2398.2.all (fun w => decide (numericShortKey w = b2398.1)) = true := by decide +kernel

private theorem pass2398 : (mixedCheck b2398 || distinguishes numericPairs b2398) = true := by
  rw [show mixedCheck b2398 = true from (numericMixedCheck_eq b2398).symm.trans (by decide +kernel : numericMixedCheck b2398 = true), Bool.true_or]

def b2399 : Bucket := ([1985, 248, 716], [[8, 8, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs2399 : b2399.2.all (fun w => decide (numericShortKey w = b2399.1)) = true := by decide +kernel

private theorem pass2399 : (mixedCheck b2399 || distinguishes numericPairs b2399) = true := by
  rw [show mixedCheck b2399 = true from (numericMixedCheck_eq b2399).symm.trans (by decide +kernel : numericMixedCheck b2399 = true), Bool.true_or]

def b2400 : Bucket := ([1989, 231, 655], [[8, 5, 5, 4, 4, 2, 1, 1], [8, 6, 5, 5, 3, 1, 1, 1]])

private theorem hs2400 : b2400.2.all (fun w => decide (numericShortKey w = b2400.1)) = true := by decide +kernel

private theorem pass2400 : (mixedCheck b2400 || distinguishes numericPairs b2400) = true := by
  rw [show mixedCheck b2400 = true from (numericMixedCheck_eq b2400).symm.trans (by decide +kernel : numericMixedCheck b2400 = true), Bool.true_or]

def b2401 : Bucket := ([1991, 248, 737], [[9, 6, 5, 4, 1, 1, 1, 1, 1, 1]])

private theorem hs2401 : b2401.2.all (fun w => decide (numericShortKey w = b2401.1)) = true := by decide +kernel

private theorem pass2401 : (mixedCheck b2401 || distinguishes numericPairs b2401) = true := by
  rw [show mixedCheck b2401 = true from (numericMixedCheck_eq b2401).symm.trans (by decide +kernel : numericMixedCheck b2401 = true), Bool.true_or]

def b2402 : Bucket := ([1991, 255, 759], [[10, 6, 5, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2402 : b2402.2.all (fun w => decide (numericShortKey w = b2402.1)) = true := by decide +kernel

private theorem pass2402 : (mixedCheck b2402 || distinguishes numericPairs b2402) = true := by
  rw [show mixedCheck b2402 = true from (numericMixedCheck_eq b2402).symm.trans (by decide +kernel : numericMixedCheck b2402 = true), Bool.true_or]

def b2403 : Bucket := ([1992, 253, 739], [[8, 7, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2403 : b2403.2.all (fun w => decide (numericShortKey w = b2403.1)) = true := by decide +kernel

private theorem pass2403 : (mixedCheck b2403 || distinguishes numericPairs b2403) = true := by
  rw [show mixedCheck b2403 = true from (numericMixedCheck_eq b2403).symm.trans (by decide +kernel : numericMixedCheck b2403 = true), Bool.true_or]

def b2404 : Bucket := ([1995, 237, 684], [[8, 6, 4, 4, 4, 1, 1, 1, 1]])

private theorem hs2404 : b2404.2.all (fun w => decide (numericShortKey w = b2404.1)) = true := by decide +kernel

private theorem pass2404 : (mixedCheck b2404 || distinguishes numericPairs b2404) = true := by
  rw [show mixedCheck b2404 = true from (numericMixedCheck_eq b2404).symm.trans (by decide +kernel : numericMixedCheck b2404 = true), Bool.true_or]

def b2405 : Bucket := ([1996, 240, 700], [[7, 4, 4, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs2405 : b2405.2.all (fun w => decide (numericShortKey w = b2405.1)) = true := by decide +kernel

private theorem pass2405 : (mixedCheck b2405 || distinguishes numericPairs b2405) = true := by
  rw [show mixedCheck b2405 = true from (numericMixedCheck_eq b2405).symm.trans (by decide +kernel : numericMixedCheck b2405 = true), Bool.true_or]

def b2406 : Bucket := ([1996, 245, 712], [[8, 6, 6, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs2406 : b2406.2.all (fun w => decide (numericShortKey w = b2406.1)) = true := by decide +kernel

private theorem pass2406 : (mixedCheck b2406 || distinguishes numericPairs b2406) = true := by
  rw [show mixedCheck b2406 = true from (numericMixedCheck_eq b2406).symm.trans (by decide +kernel : numericMixedCheck b2406 = true), Bool.true_or]

def b2407 : Bucket := ([1997, 231, 652], [[7, 5, 4, 4, 4, 2, 2, 1, 1]])

private theorem hs2407 : b2407.2.all (fun w => decide (numericShortKey w = b2407.1)) = true := by decide +kernel

private theorem pass2407 : (mixedCheck b2407 || distinguishes numericPairs b2407) = true := by
  rw [show mixedCheck b2407 = true from (numericMixedCheck_eq b2407).symm.trans (by decide +kernel : numericMixedCheck b2407 = true), Bool.true_or]

def b2408 : Bucket := ([1997, 248, 718], [[8, 8, 4, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs2408 : b2408.2.all (fun w => decide (numericShortKey w = b2408.1)) = true := by decide +kernel

private theorem pass2408 : (mixedCheck b2408 || distinguishes numericPairs b2408) = true := by
  rw [show mixedCheck b2408 = true from (numericMixedCheck_eq b2408).symm.trans (by decide +kernel : numericMixedCheck b2408 = true), Bool.true_or]

def b2409 : Bucket := ([1999, 241, 708], [[8, 4, 4, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs2409 : b2409.2.all (fun w => decide (numericShortKey w = b2409.1)) = true := by decide +kernel

private theorem pass2409 : (mixedCheck b2409 || distinguishes numericPairs b2409) = true := by
  rw [show mixedCheck b2409 = true from (numericMixedCheck_eq b2409).symm.trans (by decide +kernel : numericMixedCheck b2409 = true), Bool.true_or]

def b2410 : Bucket := ([2000, 244, 720], [[9, 4, 4, 4, 3, 2, 2, 1, 1], [9, 7, 5, 4, 1, 1, 1, 1, 1]])

private theorem hs2410 : b2410.2.all (fun w => decide (numericShortKey w = b2410.1)) = true := by decide +kernel

private theorem pass2410 : (mixedCheck b2410 || distinguishes numericPairs b2410) = true := by
  rw [show mixedCheck b2410 = true from (numericMixedCheck_eq b2410).symm.trans (by decide +kernel : numericMixedCheck b2410 = true), Bool.true_or]

def b2411 : Bucket := ([2000, 250, 745], [[8, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2411 : b2411.2.all (fun w => decide (numericShortKey w = b2411.1)) = true := by decide +kernel

private theorem pass2411 : (mixedCheck b2411 || distinguishes numericPairs b2411) = true := by
  rw [show mixedCheck b2411 = true from (numericMixedCheck_eq b2411).symm.trans (by decide +kernel : numericMixedCheck b2411 = true), Bool.true_or]

def b2412 : Bucket := ([2001, 246, 706], [[7, 7, 5, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2412 : b2412.2.all (fun w => decide (numericShortKey w = b2412.1)) = true := by decide +kernel

private theorem pass2412 : (mixedCheck b2412 || distinguishes numericPairs b2412) = true := by
  rw [show mixedCheck b2412 = true from (numericMixedCheck_eq b2412).symm.trans (by decide +kernel : numericMixedCheck b2412 = true), Bool.true_or]

def b2413 : Bucket := ([2001, 258, 779], [[10, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2413 : b2413.2.all (fun w => decide (numericShortKey w = b2413.1)) = true := by decide +kernel

private theorem pass2413 : (mixedCheck b2413 || distinguishes numericPairs b2413) = true := by
  rw [show mixedCheck b2413 = true from (numericMixedCheck_eq b2413).symm.trans (by decide +kernel : numericMixedCheck b2413 = true), Bool.true_or]

def b2414 : Bucket := ([2002, 250, 730], [[7, 6, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2414 : b2414.2.all (fun w => decide (numericShortKey w = b2414.1)) = true := by decide +kernel

private theorem pass2414 : (mixedCheck b2414 || distinguishes numericPairs b2414) = true := by
  rw [show mixedCheck b2414 = true from (numericMixedCheck_eq b2414).symm.trans (by decide +kernel : numericMixedCheck b2414 = true), Bool.true_or]

def b2415 : Bucket := ([2003, 235, 668], [[8, 5, 5, 3, 3, 3, 2, 1], [8, 7, 6, 3, 3, 1, 1, 1]])

private theorem hs2415 : b2415.2.all (fun w => decide (numericShortKey w = b2415.1)) = true := by decide +kernel

private theorem pass2415 : (mixedCheck b2415 || distinguishes numericPairs b2415) = true := by
  rw [show mixedCheck b2415 = true from (numericMixedCheck_eq b2415).symm.trans (by decide +kernel : numericMixedCheck b2415 = true), Bool.true_or]

def b2416 : Bucket := ([2003, 246, 731], [[8, 4, 4, 4, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs2416 : b2416.2.all (fun w => decide (numericShortKey w = b2416.1)) = true := by decide +kernel

private theorem pass2416 : (mixedCheck b2416 || distinguishes numericPairs b2416) = true := by
  rw [show mixedCheck b2416 = true from (numericMixedCheck_eq b2416).symm.trans (by decide +kernel : numericMixedCheck b2416 = true), Bool.true_or]

def b2417 : Bucket := ([2003, 253, 741], [[8, 7, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2417 : b2417.2.all (fun w => decide (numericShortKey w = b2417.1)) = true := by decide +kernel

private theorem pass2417 : (mixedCheck b2417 || distinguishes numericPairs b2417) = true := by
  rw [show mixedCheck b2417 = true from (numericMixedCheck_eq b2417).symm.trans (by decide +kernel : numericMixedCheck b2417 = true), Bool.true_or]

def b2418 : Bucket := ([2003, 253, 759], [[9, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2418 : b2418.2.all (fun w => decide (numericShortKey w = b2418.1)) = true := by decide +kernel

private theorem pass2418 : (mixedCheck b2418 || distinguishes numericPairs b2418) = true := by
  rw [show mixedCheck b2418 = true from (numericMixedCheck_eq b2418).symm.trans (by decide +kernel : numericMixedCheck b2418 = true), Bool.true_or]

def b2419 : Bucket := ([2004, 249, 738], [[8, 5, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs2419 : b2419.2.all (fun w => decide (numericShortKey w = b2419.1)) = true := by decide +kernel

private theorem pass2419 : (mixedCheck b2419 || distinguishes numericPairs b2419) = true := by
  rw [show mixedCheck b2419 = true from (numericMixedCheck_eq b2419).symm.trans (by decide +kernel : numericMixedCheck b2419 = true), Bool.true_or]

def b2420 : Bucket := ([2004, 251, 734], [[8, 7, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs2420 : b2420.2.all (fun w => decide (numericShortKey w = b2420.1)) = true := by decide +kernel

private theorem pass2420 : (mixedCheck b2420 || distinguishes numericPairs b2420) = true := by
  rw [show mixedCheck b2420 = true from (numericMixedCheck_eq b2420).symm.trans (by decide +kernel : numericMixedCheck b2420 = true), Bool.true_or]

def b2421 : Bucket := ([2005, 247, 736], [[8, 4, 4, 4, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs2421 : b2421.2.all (fun w => decide (numericShortKey w = b2421.1)) = true := by decide +kernel

private theorem pass2421 : (mixedCheck b2421 || distinguishes numericPairs b2421) = true := by
  rw [show mixedCheck b2421 = true from (numericMixedCheck_eq b2421).symm.trans (by decide +kernel : numericMixedCheck b2421 = true), Bool.true_or]

def b2422 : Bucket := ([2006, 241, 692], [[6, 6, 4, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs2422 : b2422.2.all (fun w => decide (numericShortKey w = b2422.1)) = true := by decide +kernel

private theorem pass2422 : (mixedCheck b2422 || distinguishes numericPairs b2422) = true := by
  rw [show mixedCheck b2422 = true from (numericMixedCheck_eq b2422).symm.trans (by decide +kernel : numericMixedCheck b2422 = true), Bool.true_or]

def b2423 : Bucket := ([2007, 248, 728], [[7, 6, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2423 : b2423.2.all (fun w => decide (numericShortKey w = b2423.1)) = true := by decide +kernel

private theorem pass2423 : (mixedCheck b2423 || distinguishes numericPairs b2423) = true := by
  rw [show mixedCheck b2423 = true from (numericMixedCheck_eq b2423).symm.trans (by decide +kernel : numericMixedCheck b2423 = true), Bool.true_or]

def b2424 : Bucket := ([2007, 258, 768], [[10, 6, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2424 : b2424.2.all (fun w => decide (numericShortKey w = b2424.1)) = true := by decide +kernel

private theorem pass2424 : (mixedCheck b2424 || distinguishes numericPairs b2424) = true := by
  rw [show mixedCheck b2424 = true from (numericMixedCheck_eq b2424).symm.trans (by decide +kernel : numericMixedCheck b2424 = true), Bool.true_or]

def b2425 : Bucket := ([2010, 236, 670], [[8, 5, 4, 4, 3, 2, 2, 2], [8, 8, 5, 4, 2, 1, 1, 1]])

private theorem hs2425 : b2425.2.all (fun w => decide (numericShortKey w = b2425.1)) = true := by decide +kernel

private theorem pass2425 : (mixedCheck b2425 || distinguishes numericPairs b2425) = true := by
  rw [show mixedCheck b2425 = true from (numericMixedCheck_eq b2425).symm.trans (by decide +kernel : numericMixedCheck b2425 = true), Bool.true_or]

def b2426 : Bucket := ([2010, 242, 696], [[8, 8, 4, 4, 2, 1, 1, 1, 1]])

private theorem hs2426 : b2426.2.all (fun w => decide (numericShortKey w = b2426.1)) = true := by decide +kernel

private theorem pass2426 : (mixedCheck b2426 || distinguishes numericPairs b2426) = true := by
  rw [show mixedCheck b2426 = true from (numericMixedCheck_eq b2426).symm.trans (by decide +kernel : numericMixedCheck b2426 = true), Bool.true_or]

def b2427 : Bucket := ([2010, 247, 712], [[7, 6, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2427 : b2427.2.all (fun w => decide (numericShortKey w = b2427.1)) = true := by decide +kernel

private theorem pass2427 : (mixedCheck b2427 || distinguishes numericPairs b2427) = true := by
  rw [show mixedCheck b2427 = true from (numericMixedCheck_eq b2427).symm.trans (by decide +kernel : numericMixedCheck b2427 = true), Bool.true_or]

def b2428 : Bucket := ([2012, 240, 685], [[7, 7, 4, 4, 2, 2, 2, 1, 1]])

private theorem hs2428 : b2428.2.all (fun w => decide (numericShortKey w = b2428.1)) = true := by decide +kernel

private theorem pass2428 : (mixedCheck b2428 || distinguishes numericPairs b2428) = true := by
  rw [show mixedCheck b2428 = true from (numericMixedCheck_eq b2428).symm.trans (by decide +kernel : numericMixedCheck b2428 = true), Bool.true_or]

def b2429 : Bucket := ([2013, 255, 765], [[9, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2429 : b2429.2.all (fun w => decide (numericShortKey w = b2429.1)) = true := by decide +kernel

private theorem pass2429 : (mixedCheck b2429 || distinguishes numericPairs b2429) = true := by
  rw [show mixedCheck b2429 = true from (numericMixedCheck_eq b2429).symm.trans (by decide +kernel : numericMixedCheck b2429 = true), Bool.true_or]

def b2430 : Bucket := ([2014, 235, 664], [[7, 6, 6, 4, 2, 2, 1, 1, 1]])

private theorem hs2430 : b2430.2.all (fun w => decide (numericShortKey w = b2430.1)) = true := by decide +kernel

private theorem pass2430 : (mixedCheck b2430 || distinguishes numericPairs b2430) = true := by
  rw [show mixedCheck b2430 = true from (numericMixedCheck_eq b2430).symm.trans (by decide +kernel : numericMixedCheck b2430 = true), Bool.true_or]

def b2431 : Bucket := ([2014, 237, 665], [[7, 6, 6, 3, 2, 2, 2, 1, 1]])

private theorem hs2431 : b2431.2.all (fun w => decide (numericShortKey w = b2431.1)) = true := by decide +kernel

private theorem pass2431 : (mixedCheck b2431 || distinguishes numericPairs b2431) = true := by
  rw [show mixedCheck b2431 = true from (numericMixedCheck_eq b2431).symm.trans (by decide +kernel : numericMixedCheck b2431 = true), Bool.true_or]

def chunk37 : List Bucket := [b2368, b2369, b2370, b2371, b2372, b2373, b2374, b2375, b2376, b2377, b2378, b2379, b2380, b2381, b2382, b2383, b2384, b2385, b2386, b2387, b2388, b2389, b2390, b2391, b2392, b2393, b2394, b2395, b2396, b2397, b2398, b2399, b2400, b2401, b2402, b2403, b2404, b2405, b2406, b2407, b2408, b2409, b2410, b2411, b2412, b2413, b2414, b2415, b2416, b2417, b2418, b2419, b2420, b2421, b2422, b2423, b2424, b2425, b2426, b2427, b2428, b2429, b2430, b2431]

theorem chunk37_checks : chunk37.all (fun g => mixedCheck g || distinguishes numericPairs g) = true := by
  simp only [chunk37, List.all_cons, List.all_nil, Bool.true_and, pass2368, pass2369, pass2370, pass2371, pass2372, pass2373, pass2374, pass2375, pass2376, pass2377, pass2378, pass2379, pass2380, pass2381, pass2382, pass2383, pass2384, pass2385, pass2386, pass2387, pass2388, pass2389, pass2390, pass2391, pass2392, pass2393, pass2394, pass2395, pass2396, pass2397, pass2398, pass2399, pass2400, pass2401, pass2402, pass2403, pass2404, pass2405, pass2406, pass2407, pass2408, pass2409, pass2410, pass2411, pass2412, pass2413, pass2414, pass2415, pass2416, pass2417, pass2418, pass2419, pass2420, pass2421, pass2422, pass2423, pass2424, pass2425, pass2426, pass2427, pass2428, pass2429, pass2430, pass2431]

theorem chunk37_keys : chunk37.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk37, List.all_cons, List.all_nil, Bool.true_and, hs2368, hs2369, hs2370, hs2371, hs2372, hs2373, hs2374, hs2375, hs2376, hs2377, hs2378, hs2379, hs2380, hs2381, hs2382, hs2383, hs2384, hs2385, hs2386, hs2387, hs2388, hs2389, hs2390, hs2391, hs2392, hs2393, hs2394, hs2395, hs2396, hs2397, hs2398, hs2399, hs2400, hs2401, hs2402, hs2403, hs2404, hs2405, hs2406, hs2407, hs2408, hs2409, hs2410, hs2411, hs2412, hs2413, hs2414, hs2415, hs2416, hs2417, hs2418, hs2419, hs2420, hs2421, hs2422, hs2423, hs2424, hs2425, hs2426, hs2427, hs2428, hs2429, hs2430, hs2431]

end AllDiagrams.NumericCompact30
