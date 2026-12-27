import PeriodPrefix

namespace AllDiagrams.NumericCompact30

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b2496 : Bucket := ([2059, 250, 724], [[7, 6, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2496 : b2496.2.all (fun w => decide (numericShortKey w = b2496.1)) = true := by decide +kernel

private theorem pass2496 : (mixedCheck b2496 || distinguishes numericPairs b2496) = true := by
  rw [show mixedCheck b2496 = true from (numericMixedCheck_eq b2496).symm.trans (by decide +kernel : numericMixedCheck b2496 = true), Bool.true_or]

def b2497 : Bucket := ([2059, 250, 748], [[8, 5, 5, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs2497 : b2497.2.all (fun w => decide (numericShortKey w = b2497.1)) = true := by decide +kernel

private theorem pass2497 : (mixedCheck b2497 || distinguishes numericPairs b2497) = true := by
  rw [show mixedCheck b2497 = true from (numericMixedCheck_eq b2497).symm.trans (by decide +kernel : numericMixedCheck b2497 = true), Bool.true_or]

def b2498 : Bucket := ([2059, 251, 743], [[9, 8, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs2498 : b2498.2.all (fun w => decide (numericShortKey w = b2498.1)) = true := by decide +kernel

private theorem pass2498 : (mixedCheck b2498 || distinguishes numericPairs b2498) = true := by
  rw [show mixedCheck b2498 = true from (numericMixedCheck_eq b2498).symm.trans (by decide +kernel : numericMixedCheck b2498 = true), Bool.true_or]

def b2499 : Bucket := ([2060, 244, 705], [[7, 6, 5, 4, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2499 : b2499.2.all (fun w => decide (numericShortKey w = b2499.1)) = true := by decide +kernel

private theorem pass2499 : (mixedCheck b2499 || distinguishes numericPairs b2499) = true := by
  rw [show mixedCheck b2499 = true from (numericMixedCheck_eq b2499).symm.trans (by decide +kernel : numericMixedCheck b2499 = true), Bool.true_or]

def b2500 : Bucket := ([2060, 253, 759], [[9, 6, 5, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2500 : b2500.2.all (fun w => decide (numericShortKey w = b2500.1)) = true := by decide +kernel

private theorem pass2500 : (mixedCheck b2500 || distinguishes numericPairs b2500) = true := by
  rw [show mixedCheck b2500 = true from (numericMixedCheck_eq b2500).symm.trans (by decide +kernel : numericMixedCheck b2500 = true), Bool.true_or]

def b2501 : Bucket := ([2061, 241, 696], [[6, 5, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2501 : b2501.2.all (fun w => decide (numericShortKey w = b2501.1)) = true := by decide +kernel

private theorem pass2501 : (mixedCheck b2501 || distinguishes numericPairs b2501) = true := by
  rw [show mixedCheck b2501 = true from (numericMixedCheck_eq b2501).symm.trans (by decide +kernel : numericMixedCheck b2501 = true), Bool.true_or]

def b2502 : Bucket := ([2063, 234, 669], [[8, 5, 4, 4, 3, 3, 2, 1], [8, 7, 6, 4, 2, 1, 1, 1]])

private theorem hs2502 : b2502.2.all (fun w => decide (numericShortKey w = b2502.1)) = true := by decide +kernel

private theorem pass2502 : (mixedCheck b2502 || distinguishes numericPairs b2502) = true := by
  rw [show mixedCheck b2502 = true from (numericMixedCheck_eq b2502).symm.trans (by decide +kernel : numericMixedCheck b2502 = true), Bool.true_or]

def b2503 : Bucket := ([2064, 236, 675], [[7, 6, 5, 3, 3, 3, 1, 1, 1]])

private theorem hs2503 : b2503.2.all (fun w => decide (numericShortKey w = b2503.1)) = true := by decide +kernel

private theorem pass2503 : (mixedCheck b2503 || distinguishes numericPairs b2503) = true := by
  rw [show mixedCheck b2503 = true from (numericMixedCheck_eq b2503).symm.trans (by decide +kernel : numericMixedCheck b2503 = true), Bool.true_or]

def b2504 : Bucket := ([2064, 245, 716], [[8, 7, 3, 3, 3, 2, 2, 1, 1]])

private theorem hs2504 : b2504.2.all (fun w => decide (numericShortKey w = b2504.1)) = true := by decide +kernel

private theorem pass2504 : (mixedCheck b2504 || distinguishes numericPairs b2504) = true := by
  rw [show mixedCheck b2504 = true from (numericMixedCheck_eq b2504).symm.trans (by decide +kernel : numericMixedCheck b2504 = true), Bool.true_or]

def b2505 : Bucket := ([2066, 235, 674], [[7, 6, 4, 4, 3, 3, 1, 1, 1]])

private theorem hs2505 : b2505.2.all (fun w => decide (numericShortKey w = b2505.1)) = true := by decide +kernel

private theorem pass2505 : (mixedCheck b2505 || distinguishes numericPairs b2505) = true := by
  rw [show mixedCheck b2505 = true from (numericMixedCheck_eq b2505).symm.trans (by decide +kernel : numericMixedCheck b2505 = true), Bool.true_or]

def b2506 : Bucket := ([2066, 248, 736], [[7, 5, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2506 : b2506.2.all (fun w => decide (numericShortKey w = b2506.1)) = true := by decide +kernel

private theorem pass2506 : (mixedCheck b2506 || distinguishes numericPairs b2506) = true := by
  rw [show mixedCheck b2506 = true from (numericMixedCheck_eq b2506).symm.trans (by decide +kernel : numericMixedCheck b2506 = true), Bool.true_or]

def b2507 : Bucket := ([2066, 254, 761], [[9, 7, 4, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2507 : b2507.2.all (fun w => decide (numericShortKey w = b2507.1)) = true := by decide +kernel

private theorem pass2507 : (mixedCheck b2507 || distinguishes numericPairs b2507) = true := by
  rw [show mixedCheck b2507 = true from (numericMixedCheck_eq b2507).symm.trans (by decide +kernel : numericMixedCheck b2507 = true), Bool.true_or]

def b2508 : Bucket := ([2069, 259, 785], [[11, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1], [11, 6, 4, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2508 : b2508.2.all (fun w => decide (numericShortKey w = b2508.1)) = true := by decide +kernel

private theorem pass2508 : (mixedCheck b2508 || distinguishes numericPairs b2508) = true := by
  rw [show mixedCheck b2508 = true from (numericMixedCheck_eq b2508).symm.trans (by decide +kernel : numericMixedCheck b2508 = true), Bool.true_or]

def b2509 : Bucket := ([2071, 258, 784], [[10, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2509 : b2509.2.all (fun w => decide (numericShortKey w = b2509.1)) = true := by decide +kernel

private theorem pass2509 : (mixedCheck b2509 || distinguishes numericPairs b2509) = true := by
  rw [show mixedCheck b2509 = true from (numericMixedCheck_eq b2509).symm.trans (by decide +kernel : numericMixedCheck b2509 = true), Bool.true_or]

def b2510 : Bucket := ([2072, 251, 758], [[9, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs2510 : b2510.2.all (fun w => decide (numericShortKey w = b2510.1)) = true := by decide +kernel

private theorem pass2510 : (mixedCheck b2510 || distinguishes numericPairs b2510) = true := by
  rw [show mixedCheck b2510 = true from (numericMixedCheck_eq b2510).symm.trans (by decide +kernel : numericMixedCheck b2510 = true), Bool.true_or]

def b2511 : Bucket := ([2073, 261, 789], [[11, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2511 : b2511.2.all (fun w => decide (numericShortKey w = b2511.1)) = true := by decide +kernel

private theorem pass2511 : (mixedCheck b2511 || distinguishes numericPairs b2511) = true := by
  rw [show mixedCheck b2511 = true from (numericMixedCheck_eq b2511).symm.trans (by decide +kernel : numericMixedCheck b2511 = true), Bool.true_or]

def b2512 : Bucket := ([2075, 247, 740], [[8, 4, 4, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs2512 : b2512.2.all (fun w => decide (numericShortKey w = b2512.1)) = true := by decide +kernel

private theorem pass2512 : (mixedCheck b2512 || distinguishes numericPairs b2512) = true := by
  rw [show mixedCheck b2512 = true from (numericMixedCheck_eq b2512).symm.trans (by decide +kernel : numericMixedCheck b2512 = true), Bool.true_or]

def b2513 : Bucket := ([2075, 249, 746], [[9, 4, 4, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs2513 : b2513.2.all (fun w => decide (numericShortKey w = b2513.1)) = true := by decide +kernel

private theorem pass2513 : (mixedCheck b2513 || distinguishes numericPairs b2513) = true := by
  rw [show mixedCheck b2513 = true from (numericMixedCheck_eq b2513).symm.trans (by decide +kernel : numericMixedCheck b2513 = true), Bool.true_or]

def b2514 : Bucket := ([2075, 250, 753], [[8, 4, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2514 : b2514.2.all (fun w => decide (numericShortKey w = b2514.1)) = true := by decide +kernel

private theorem pass2514 : (mixedCheck b2514 || distinguishes numericPairs b2514) = true := by
  rw [show mixedCheck b2514 = true from (numericMixedCheck_eq b2514).symm.trans (by decide +kernel : numericMixedCheck b2514 = true), Bool.true_or]

def b2515 : Bucket := ([2076, 252, 756], [[9, 5, 3, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs2515 : b2515.2.all (fun w => decide (numericShortKey w = b2515.1)) = true := by decide +kernel

private theorem pass2515 : (mixedCheck b2515 || distinguishes numericPairs b2515) = true := by
  rw [show mixedCheck b2515 = true from (numericMixedCheck_eq b2515).symm.trans (by decide +kernel : numericMixedCheck b2515 = true), Bool.true_or]

def b2516 : Bucket := ([2077, 248, 718], [[7, 6, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2516 : b2516.2.all (fun w => decide (numericShortKey w = b2516.1)) = true := by decide +kernel

private theorem pass2516 : (mixedCheck b2516 || distinguishes numericPairs b2516) = true := by
  rw [show mixedCheck b2516 = true from (numericMixedCheck_eq b2516).symm.trans (by decide +kernel : numericMixedCheck b2516 = true), Bool.true_or]

def b2517 : Bucket := ([2077, 251, 745], [[9, 6, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs2517 : b2517.2.all (fun w => decide (numericShortKey w = b2517.1)) = true := by decide +kernel

private theorem pass2517 : (mixedCheck b2517 || distinguishes numericPairs b2517) = true := by
  rw [show mixedCheck b2517 = true from (numericMixedCheck_eq b2517).symm.trans (by decide +kernel : numericMixedCheck b2517 = true), Bool.true_or]

def b2518 : Bucket := ([2079, 237, 688], [[7, 5, 4, 4, 3, 3, 1, 1, 1, 1]])

private theorem hs2518 : b2518.2.all (fun w => decide (numericShortKey w = b2518.1)) = true := by decide +kernel

private theorem pass2518 : (mixedCheck b2518 || distinguishes numericPairs b2518) = true := by
  rw [show mixedCheck b2518 = true from (numericMixedCheck_eq b2518).symm.trans (by decide +kernel : numericMixedCheck b2518 = true), Bool.true_or]

def b2519 : Bucket := ([2079, 243, 721], [[8, 5, 3, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs2519 : b2519.2.all (fun w => decide (numericShortKey w = b2519.1)) = true := by decide +kernel

private theorem pass2519 : (mixedCheck b2519 || distinguishes numericPairs b2519) = true := by
  rw [show mixedCheck b2519 = true from (numericMixedCheck_eq b2519).symm.trans (by decide +kernel : numericMixedCheck b2519 = true), Bool.true_or]

def b2520 : Bucket := ([2080, 239, 679], [[7, 6, 5, 3, 2, 2, 2, 2, 1]])

private theorem hs2520 : b2520.2.all (fun w => decide (numericShortKey w = b2520.1)) = true := by decide +kernel

private theorem pass2520 : (mixedCheck b2520 || distinguishes numericPairs b2520) = true := by
  rw [show mixedCheck b2520 = true from (numericMixedCheck_eq b2520).symm.trans (by decide +kernel : numericMixedCheck b2520 = true), Bool.true_or]

def b2521 : Bucket := ([2080, 257, 772], [[9, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2521 : b2521.2.all (fun w => decide (numericShortKey w = b2521.1)) = true := by decide +kernel

private theorem pass2521 : (mixedCheck b2521 || distinguishes numericPairs b2521) = true := by
  rw [show mixedCheck b2521 = true from (numericMixedCheck_eq b2521).symm.trans (by decide +kernel : numericMixedCheck b2521 = true), Bool.true_or]

def b2522 : Bucket := ([2081, 239, 689], [[7, 7, 5, 4, 2, 2, 1, 1, 1]])

private theorem hs2522 : b2522.2.all (fun w => decide (numericShortKey w = b2522.1)) = true := by decide +kernel

private theorem pass2522 : (mixedCheck b2522 || distinguishes numericPairs b2522) = true := by
  rw [show mixedCheck b2522 = true from (numericMixedCheck_eq b2522).symm.trans (by decide +kernel : numericMixedCheck b2522 = true), Bool.true_or]

def b2523 : Bucket := ([2081, 248, 744], [[9, 5, 3, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs2523 : b2523.2.all (fun w => decide (numericShortKey w = b2523.1)) = true := by decide +kernel

private theorem pass2523 : (mixedCheck b2523 || distinguishes numericPairs b2523) = true := by
  rw [show mixedCheck b2523 = true from (numericMixedCheck_eq b2523).symm.trans (by decide +kernel : numericMixedCheck b2523 = true), Bool.true_or]

def b2524 : Bucket := ([2081, 252, 760], [[9, 7, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs2524 : b2524.2.all (fun w => decide (numericShortKey w = b2524.1)) = true := by decide +kernel

private theorem pass2524 : (mixedCheck b2524 || distinguishes numericPairs b2524) = true := by
  rw [show mixedCheck b2524 = true from (numericMixedCheck_eq b2524).symm.trans (by decide +kernel : numericMixedCheck b2524 = true), Bool.true_or]

def b2525 : Bucket := ([2082, 237, 687], [[8, 6, 5, 5, 2, 1, 1, 1, 1]])

private theorem hs2525 : b2525.2.all (fun w => decide (numericShortKey w = b2525.1)) = true := by decide +kernel

private theorem pass2525 : (mixedCheck b2525 || distinguishes numericPairs b2525) = true := by
  rw [show mixedCheck b2525 = true from (numericMixedCheck_eq b2525).symm.trans (by decide +kernel : numericMixedCheck b2525 = true), Bool.true_or]

def b2526 : Bucket := ([2082, 246, 731], [[9, 6, 3, 3, 3, 3, 1, 1, 1], [9, 6, 6, 2, 2, 2, 1, 1, 1]])

private theorem hs2526 : b2526.2.all (fun w => decide (numericShortKey w = b2526.1)) = true := by decide +kernel

private theorem pass2526 : (mixedCheck b2526 || distinguishes numericPairs b2526) = true := by
  rw [show mixedCheck b2526 = true from (numericMixedCheck_eq b2526).symm.trans (by decide +kernel : numericMixedCheck b2526 = true), Bool.true_or]

def b2527 : Bucket := ([2083, 240, 700], [[8, 6, 6, 3, 3, 1, 1, 1, 1]])

private theorem hs2527 : b2527.2.all (fun w => decide (numericShortKey w = b2527.1)) = true := by decide +kernel

private theorem pass2527 : (mixedCheck b2527 || distinguishes numericPairs b2527) = true := by
  rw [show mixedCheck b2527 = true from (numericMixedCheck_eq b2527).symm.trans (by decide +kernel : numericMixedCheck b2527 = true), Bool.true_or]

def b2528 : Bucket := ([2084, 239, 689], [[7, 7, 4, 4, 3, 2, 1, 1, 1]])

private theorem hs2528 : b2528.2.all (fun w => decide (numericShortKey w = b2528.1)) = true := by decide +kernel

private theorem pass2528 : (mixedCheck b2528 || distinguishes numericPairs b2528) = true := by
  rw [show mixedCheck b2528 = true from (numericMixedCheck_eq b2528).symm.trans (by decide +kernel : numericMixedCheck b2528 = true), Bool.true_or]

def b2529 : Bucket := ([2084, 246, 729], [[7, 6, 3, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs2529 : b2529.2.all (fun w => decide (numericShortKey w = b2529.1)) = true := by decide +kernel

private theorem pass2529 : (mixedCheck b2529 || distinguishes numericPairs b2529) = true := by
  rw [show mixedCheck b2529 = true from (numericMixedCheck_eq b2529).symm.trans (by decide +kernel : numericMixedCheck b2529 = true), Bool.true_or]

def b2530 : Bucket := ([2085, 249, 739], [[7, 6, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2530 : b2530.2.all (fun w => decide (numericShortKey w = b2530.1)) = true := by decide +kernel

private theorem pass2530 : (mixedCheck b2530 || distinguishes numericPairs b2530) = true := by
  rw [show mixedCheck b2530 = true from (numericMixedCheck_eq b2530).symm.trans (by decide +kernel : numericMixedCheck b2530 = true), Bool.true_or]

def b2531 : Bucket := ([2086, 244, 712], [[7, 7, 4, 4, 2, 2, 1, 1, 1, 1]])

private theorem hs2531 : b2531.2.all (fun w => decide (numericShortKey w = b2531.1)) = true := by decide +kernel

private theorem pass2531 : (mixedCheck b2531 || distinguishes numericPairs b2531) = true := by
  rw [show mixedCheck b2531 = true from (numericMixedCheck_eq b2531).symm.trans (by decide +kernel : numericMixedCheck b2531 = true), Bool.true_or]

def b2532 : Bucket := ([2090, 241, 692], [[7, 7, 5, 3, 2, 2, 2, 1, 1]])

private theorem hs2532 : b2532.2.all (fun w => decide (numericShortKey w = b2532.1)) = true := by decide +kernel

private theorem pass2532 : (mixedCheck b2532 || distinguishes numericPairs b2532) = true := by
  rw [show mixedCheck b2532 = true from (numericMixedCheck_eq b2532).symm.trans (by decide +kernel : numericMixedCheck b2532 = true), Bool.true_or]

def b2533 : Bucket := ([2090, 246, 728], [[9, 5, 3, 3, 3, 2, 2, 2, 1], [9, 8, 5, 2, 2, 1, 1, 1, 1]])

private theorem hs2533 : b2533.2.all (fun w => decide (numericShortKey w = b2533.1)) = true := by decide +kernel

private theorem pass2533 : (mixedCheck b2533 || distinguishes numericPairs b2533) = true := by
  rw [show mixedCheck b2533 = true from (numericMixedCheck_eq b2533).symm.trans (by decide +kernel : numericMixedCheck b2533 = true), Bool.true_or]

def b2534 : Bucket := ([2090, 254, 772], [[9, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2534 : b2534.2.all (fun w => decide (numericShortKey w = b2534.1)) = true := by decide +kernel

private theorem pass2534 : (mixedCheck b2534 || distinguishes numericPairs b2534) = true := by
  rw [show mixedCheck b2534 = true from (numericMixedCheck_eq b2534).symm.trans (by decide +kernel : numericMixedCheck b2534 = true), Bool.true_or]

def b2535 : Bucket := ([2091, 235, 672], [[7, 5, 4, 4, 3, 2, 2, 2, 1]])

private theorem hs2535 : b2535.2.all (fun w => decide (numericShortKey w = b2535.1)) = true := by decide +kernel

private theorem pass2535 : (mixedCheck b2535 || distinguishes numericPairs b2535) = true := by
  rw [show mixedCheck b2535 = true from (numericMixedCheck_eq b2535).symm.trans (by decide +kernel : numericMixedCheck b2535 = true), Bool.true_or]

def b2536 : Bucket := ([2091, 241, 692], [[7, 6, 6, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs2536 : b2536.2.all (fun w => decide (numericShortKey w = b2536.1)) = true := by decide +kernel

private theorem pass2536 : (mixedCheck b2536 || distinguishes numericPairs b2536) = true := by
  rw [show mixedCheck b2536 = true from (numericMixedCheck_eq b2536).symm.trans (by decide +kernel : numericMixedCheck b2536 = true), Bool.true_or]

def b2537 : Bucket := ([2091, 257, 784], [[10, 5, 5, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2537 : b2537.2.all (fun w => decide (numericShortKey w = b2537.1)) = true := by decide +kernel

private theorem pass2537 : (mixedCheck b2537 || distinguishes numericPairs b2537) = true := by
  rw [show mixedCheck b2537 = true from (numericMixedCheck_eq b2537).symm.trans (by decide +kernel : numericMixedCheck b2537 = true), Bool.true_or]

def b2538 : Bucket := ([2092, 253, 759], [[8, 6, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2538 : b2538.2.all (fun w => decide (numericShortKey w = b2538.1)) = true := by decide +kernel

private theorem pass2538 : (mixedCheck b2538 || distinguishes numericPairs b2538) = true := by
  rw [show mixedCheck b2538 = true from (numericMixedCheck_eq b2538).symm.trans (by decide +kernel : numericMixedCheck b2538 = true), Bool.true_or]

def b2539 : Bucket := ([2092, 257, 776], [[9, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2539 : b2539.2.all (fun w => decide (numericShortKey w = b2539.1)) = true := by decide +kernel

private theorem pass2539 : (mixedCheck b2539 || distinguishes numericPairs b2539) = true := by
  rw [show mixedCheck b2539 = true from (numericMixedCheck_eq b2539).symm.trans (by decide +kernel : numericMixedCheck b2539 = true), Bool.true_or]

def b2540 : Bucket := ([2093, 250, 750], [[9, 7, 5, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs2540 : b2540.2.all (fun w => decide (numericShortKey w = b2540.1)) = true := by decide +kernel

private theorem pass2540 : (mixedCheck b2540 || distinguishes numericPairs b2540) = true := by
  rw [show mixedCheck b2540 = true from (numericMixedCheck_eq b2540).symm.trans (by decide +kernel : numericMixedCheck b2540 = true), Bool.true_or]

def b2541 : Bucket := ([2095, 233, 668], [[7, 5, 4, 4, 3, 3, 2, 1, 1]])

private theorem hs2541 : b2541.2.all (fun w => decide (numericShortKey w = b2541.1)) = true := by decide +kernel

private theorem pass2541 : (mixedCheck b2541 || distinguishes numericPairs b2541) = true := by
  rw [show mixedCheck b2541 = true from (numericMixedCheck_eq b2541).symm.trans (by decide +kernel : numericMixedCheck b2541 = true), Bool.true_or]

def b2542 : Bucket := ([2095, 246, 733], [[7, 5, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2542 : b2542.2.all (fun w => decide (numericShortKey w = b2542.1)) = true := by decide +kernel

private theorem pass2542 : (mixedCheck b2542 || distinguishes numericPairs b2542) = true := by
  rw [show mixedCheck b2542 = true from (numericMixedCheck_eq b2542).symm.trans (by decide +kernel : numericMixedCheck b2542 = true), Bool.true_or]

def b2543 : Bucket := ([2097, 240, 685], [[8, 6, 5, 3, 2, 2, 2, 2], [8, 8, 4, 3, 3, 2, 1, 1]])

private theorem hs2543 : b2543.2.all (fun w => decide (numericShortKey w = b2543.1)) = true := by decide +kernel

private theorem pass2543 : (mixedCheck b2543 || distinguishes numericPairs b2543) = true := by
  rw [show mixedCheck b2543 = true from (numericMixedCheck_eq b2543).symm.trans (by decide +kernel : numericMixedCheck b2543 = true), Bool.true_or]

def b2544 : Bucket := ([2097, 257, 787], [[10, 5, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs2544 : b2544.2.all (fun w => decide (numericShortKey w = b2544.1)) = true := by decide +kernel

private theorem pass2544 : (mixedCheck b2544 || distinguishes numericPairs b2544) = true := by
  rw [show mixedCheck b2544 = true from (numericMixedCheck_eq b2544).symm.trans (by decide +kernel : numericMixedCheck b2544 = true), Bool.true_or]

def b2545 : Bucket := ([2100, 238, 680], [[8, 6, 6, 3, 2, 2, 2, 1], [8, 7, 4, 3, 3, 3, 1, 1]])

private theorem hs2545 : b2545.2.all (fun w => decide (numericShortKey w = b2545.1)) = true := by decide +kernel

private theorem pass2545 : (mixedCheck b2545 || distinguishes numericPairs b2545) = true := by
  rw [show mixedCheck b2545 = true from (numericMixedCheck_eq b2545).symm.trans (by decide +kernel : numericMixedCheck b2545 = true), Bool.true_or]

def b2546 : Bucket := ([2102, 257, 779], [[9, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2546 : b2546.2.all (fun w => decide (numericShortKey w = b2546.1)) = true := by decide +kernel

private theorem pass2546 : (mixedCheck b2546 || distinguishes numericPairs b2546) = true := by
  rw [show mixedCheck b2546 = true from (numericMixedCheck_eq b2546).symm.trans (by decide +kernel : numericMixedCheck b2546 = true), Bool.true_or]

def b2547 : Bucket := ([2103, 241, 698], [[7, 5, 5, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs2547 : b2547.2.all (fun w => decide (numericShortKey w = b2547.1)) = true := by decide +kernel

private theorem pass2547 : (mixedCheck b2547 || distinguishes numericPairs b2547) = true := by
  rw [show mixedCheck b2547 = true from (numericMixedCheck_eq b2547).symm.trans (by decide +kernel : numericMixedCheck b2547 = true), Bool.true_or]

def b2548 : Bucket := ([2103, 249, 747], [[8, 5, 4, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs2548 : b2548.2.all (fun w => decide (numericShortKey w = b2548.1)) = true := by decide +kernel

private theorem pass2548 : (mixedCheck b2548 || distinguishes numericPairs b2548) = true := by
  rw [show mixedCheck b2548 = true from (numericMixedCheck_eq b2548).symm.trans (by decide +kernel : numericMixedCheck b2548 = true), Bool.true_or]

def b2549 : Bucket := ([2104, 240, 698], [[7, 5, 4, 4, 2, 2, 2, 2, 1, 1]])

private theorem hs2549 : b2549.2.all (fun w => decide (numericShortKey w = b2549.1)) = true := by decide +kernel

private theorem pass2549 : (mixedCheck b2549 || distinguishes numericPairs b2549) = true := by
  rw [show mixedCheck b2549 = true from (numericMixedCheck_eq b2549).symm.trans (by decide +kernel : numericMixedCheck b2549 = true), Bool.true_or]

def b2550 : Bucket := ([2106, 256, 779], [[10, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs2550 : b2550.2.all (fun w => decide (numericShortKey w = b2550.1)) = true := by decide +kernel

private theorem pass2550 : (mixedCheck b2550 || distinguishes numericPairs b2550) = true := by
  rw [show mixedCheck b2550 = true from (numericMixedCheck_eq b2550).symm.trans (by decide +kernel : numericMixedCheck b2550 = true), Bool.true_or]

def b2551 : Bucket := ([2108, 244, 727], [[8, 5, 5, 4, 3, 1, 1, 1, 1, 1]])

private theorem hs2551 : b2551.2.all (fun w => decide (numericShortKey w = b2551.1)) = true := by decide +kernel

private theorem pass2551 : (mixedCheck b2551 || distinguishes numericPairs b2551) = true := by
  rw [show mixedCheck b2551 = true from (numericMixedCheck_eq b2551).symm.trans (by decide +kernel : numericMixedCheck b2551 = true), Bool.true_or]

def b2552 : Bucket := ([2112, 234, 674], [[8, 6, 4, 4, 4, 2, 1, 1], [8, 6, 5, 5, 2, 2, 1, 1]])

private theorem hs2552 : b2552.2.all (fun w => decide (numericShortKey w = b2552.1)) = true := by decide +kernel

private theorem pass2552 : (mixedCheck b2552 || distinguishes numericPairs b2552) = true := by
  rw [show mixedCheck b2552 = true from (numericMixedCheck_eq b2552).symm.trans (by decide +kernel : numericMixedCheck b2552 = true), Bool.true_or]

def b2553 : Bucket := ([2117, 254, 766], [[8, 5, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2553 : b2553.2.all (fun w => decide (numericShortKey w = b2553.1)) = true := by decide +kernel

private theorem pass2553 : (mixedCheck b2553 || distinguishes numericPairs b2553) = true := by
  rw [show mixedCheck b2553 = true from (numericMixedCheck_eq b2553).symm.trans (by decide +kernel : numericMixedCheck b2553 = true), Bool.true_or]

def b2554 : Bucket := ([2120, 240, 695], [[7, 7, 5, 3, 3, 2, 1, 1, 1]])

private theorem hs2554 : b2554.2.all (fun w => decide (numericShortKey w = b2554.1)) = true := by decide +kernel

private theorem pass2554 : (mixedCheck b2554 || distinguishes numericPairs b2554) = true := by
  rw [show mixedCheck b2554 = true from (numericMixedCheck_eq b2554).symm.trans (by decide +kernel : numericMixedCheck b2554 = true), Bool.true_or]

def b2555 : Bucket := ([2121, 248, 736], [[8, 6, 4, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs2555 : b2555.2.all (fun w => decide (numericShortKey w = b2555.1)) = true := by decide +kernel

private theorem pass2555 : (mixedCheck b2555 || distinguishes numericPairs b2555) = true := by
  rw [show mixedCheck b2555 = true from (numericMixedCheck_eq b2555).symm.trans (by decide +kernel : numericMixedCheck b2555 = true), Bool.true_or]

def b2556 : Bucket := ([2123, 233, 660], [[7, 6, 5, 4, 3, 2, 2, 1]])

private theorem hs2556 : b2556.2.all (fun w => decide (numericShortKey w = b2556.1)) = true := by decide +kernel

private theorem pass2556 : (mixedCheck b2556 || distinguishes numericPairs b2556) = true := by
  rw [show mixedCheck b2556 = true from (numericMixedCheck_eq b2556).symm.trans (by decide +kernel : numericMixedCheck b2556 = true), Bool.true_or]

def b2557 : Bucket := ([2124, 248, 739], [[8, 5, 5, 4, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2557 : b2557.2.all (fun w => decide (numericShortKey w = b2557.1)) = true := by decide +kernel

private theorem pass2557 : (mixedCheck b2557 || distinguishes numericPairs b2557) = true := by
  rw [show mixedCheck b2557 = true from (numericMixedCheck_eq b2557).symm.trans (by decide +kernel : numericMixedCheck b2557 = true), Bool.true_or]

def b2558 : Bucket := ([2125, 239, 698], [[8, 6, 6, 4, 2, 1, 1, 1, 1]])

private theorem hs2558 : b2558.2.all (fun w => decide (numericShortKey w = b2558.1)) = true := by decide +kernel

private theorem pass2558 : (mixedCheck b2558 || distinguishes numericPairs b2558) = true := by
  rw [show mixedCheck b2558 = true from (numericMixedCheck_eq b2558).symm.trans (by decide +kernel : numericMixedCheck b2558 = true), Bool.true_or]

def b2559 : Bucket := ([2125, 249, 748], [[8, 5, 5, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs2559 : b2559.2.all (fun w => decide (numericShortKey w = b2559.1)) = true := by decide +kernel

private theorem pass2559 : (mixedCheck b2559 || distinguishes numericPairs b2559) = true := by
  rw [show mixedCheck b2559 = true from (numericMixedCheck_eq b2559).symm.trans (by decide +kernel : numericMixedCheck b2559 = true), Bool.true_or]

def chunk39 : List Bucket := [b2496, b2497, b2498, b2499, b2500, b2501, b2502, b2503, b2504, b2505, b2506, b2507, b2508, b2509, b2510, b2511, b2512, b2513, b2514, b2515, b2516, b2517, b2518, b2519, b2520, b2521, b2522, b2523, b2524, b2525, b2526, b2527, b2528, b2529, b2530, b2531, b2532, b2533, b2534, b2535, b2536, b2537, b2538, b2539, b2540, b2541, b2542, b2543, b2544, b2545, b2546, b2547, b2548, b2549, b2550, b2551, b2552, b2553, b2554, b2555, b2556, b2557, b2558, b2559]

theorem chunk39_checks : chunk39.all (fun g => mixedCheck g || distinguishes numericPairs g) = true := by
  simp only [chunk39, List.all_cons, List.all_nil, Bool.true_and, pass2496, pass2497, pass2498, pass2499, pass2500, pass2501, pass2502, pass2503, pass2504, pass2505, pass2506, pass2507, pass2508, pass2509, pass2510, pass2511, pass2512, pass2513, pass2514, pass2515, pass2516, pass2517, pass2518, pass2519, pass2520, pass2521, pass2522, pass2523, pass2524, pass2525, pass2526, pass2527, pass2528, pass2529, pass2530, pass2531, pass2532, pass2533, pass2534, pass2535, pass2536, pass2537, pass2538, pass2539, pass2540, pass2541, pass2542, pass2543, pass2544, pass2545, pass2546, pass2547, pass2548, pass2549, pass2550, pass2551, pass2552, pass2553, pass2554, pass2555, pass2556, pass2557, pass2558, pass2559]

theorem chunk39_keys : chunk39.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk39, List.all_cons, List.all_nil, Bool.true_and, hs2496, hs2497, hs2498, hs2499, hs2500, hs2501, hs2502, hs2503, hs2504, hs2505, hs2506, hs2507, hs2508, hs2509, hs2510, hs2511, hs2512, hs2513, hs2514, hs2515, hs2516, hs2517, hs2518, hs2519, hs2520, hs2521, hs2522, hs2523, hs2524, hs2525, hs2526, hs2527, hs2528, hs2529, hs2530, hs2531, hs2532, hs2533, hs2534, hs2535, hs2536, hs2537, hs2538, hs2539, hs2540, hs2541, hs2542, hs2543, hs2544, hs2545, hs2546, hs2547, hs2548, hs2549, hs2550, hs2551, hs2552, hs2553, hs2554, hs2555, hs2556, hs2557, hs2558, hs2559]

end AllDiagrams.NumericCompact30
