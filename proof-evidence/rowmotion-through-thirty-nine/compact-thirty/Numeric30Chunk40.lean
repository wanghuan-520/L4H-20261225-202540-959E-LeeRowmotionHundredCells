import PeriodPrefix

namespace AllDiagrams.NumericCompact30

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b2560 : Bucket := ([2125, 252, 766], [[9, 5, 5, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs2560 : b2560.2.all (fun w => decide (numericShortKey w = b2560.1)) = true := by decide +kernel

private theorem pass2560 : (mixedCheck b2560 || distinguishes numericPairs b2560) = true := by
  rw [show mixedCheck b2560 = true from (numericMixedCheck_eq b2560).symm.trans (by decide +kernel : numericMixedCheck b2560 = true), Bool.true_or]

def b2561 : Bucket := ([2126, 249, 744], [[8, 7, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs2561 : b2561.2.all (fun w => decide (numericShortKey w = b2561.1)) = true := by decide +kernel

private theorem pass2561 : (mixedCheck b2561 || distinguishes numericPairs b2561) = true := by
  rw [show mixedCheck b2561 = true from (numericMixedCheck_eq b2561).symm.trans (by decide +kernel : numericMixedCheck b2561 = true), Bool.true_or]

def b2562 : Bucket := ([2128, 242, 713], [[7, 5, 4, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs2562 : b2562.2.all (fun w => decide (numericShortKey w = b2562.1)) = true := by decide +kernel

private theorem pass2562 : (mixedCheck b2562 || distinguishes numericPairs b2562) = true := by
  rw [show mixedCheck b2562 = true from (numericMixedCheck_eq b2562).symm.trans (by decide +kernel : numericMixedCheck b2562 = true), Bool.true_or]

def b2563 : Bucket := ([2128, 251, 748], [[9, 8, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2563 : b2563.2.all (fun w => decide (numericShortKey w = b2563.1)) = true := by decide +kernel

private theorem pass2563 : (mixedCheck b2563 || distinguishes numericPairs b2563) = true := by
  rw [show mixedCheck b2563 = true from (numericMixedCheck_eq b2563).symm.trans (by decide +kernel : numericMixedCheck b2563 = true), Bool.true_or]

def b2564 : Bucket := ([2128, 253, 758], [[9, 7, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs2564 : b2564.2.all (fun w => decide (numericShortKey w = b2564.1)) = true := by decide +kernel

private theorem pass2564 : (mixedCheck b2564 || distinguishes numericPairs b2564) = true := by
  rw [show mixedCheck b2564 = true from (numericMixedCheck_eq b2564).symm.trans (by decide +kernel : numericMixedCheck b2564 = true), Bool.true_or]

def b2565 : Bucket := ([2130, 244, 717], [[7, 5, 5, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2565 : b2565.2.all (fun w => decide (numericShortKey w = b2565.1)) = true := by decide +kernel

private theorem pass2565 : (mixedCheck b2565 || distinguishes numericPairs b2565) = true := by
  rw [show mixedCheck b2565 = true from (numericMixedCheck_eq b2565).symm.trans (by decide +kernel : numericMixedCheck b2565 = true), Bool.true_or]

def b2566 : Bucket := ([2131, 249, 739], [[9, 6, 4, 2, 2, 2, 2, 2, 1], [9, 8, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs2566 : b2566.2.all (fun w => decide (numericShortKey w = b2566.1)) = true := by decide +kernel

private theorem pass2566 : (mixedCheck b2566 || distinguishes numericPairs b2566) = true := by
  rw [show mixedCheck b2566 = true from (numericMixedCheck_eq b2566).symm.trans (by decide +kernel : numericMixedCheck b2566 = true), Bool.true_or]

def b2567 : Bucket := ([2132, 241, 696], [[7, 7, 4, 3, 3, 2, 2, 1, 1]])

private theorem hs2567 : b2567.2.all (fun w => decide (numericShortKey w = b2567.1)) = true := by decide +kernel

private theorem pass2567 : (mixedCheck b2567 || distinguishes numericPairs b2567) = true := by
  rw [show mixedCheck b2567 = true from (numericMixedCheck_eq b2567).symm.trans (by decide +kernel : numericMixedCheck b2567 = true), Bool.true_or]

def b2568 : Bucket := ([2132, 255, 781], [[9, 6, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs2568 : b2568.2.all (fun w => decide (numericShortKey w = b2568.1)) = true := by decide +kernel

private theorem pass2568 : (mixedCheck b2568 || distinguishes numericPairs b2568) = true := by
  rw [show mixedCheck b2568 = true from (numericMixedCheck_eq b2568).symm.trans (by decide +kernel : numericMixedCheck b2568 = true), Bool.true_or]

def b2569 : Bucket := ([2133, 240, 707], [[8, 5, 5, 3, 3, 3, 1, 1, 1]])

private theorem hs2569 : b2569.2.all (fun w => decide (numericShortKey w = b2569.1)) = true := by decide +kernel

private theorem pass2569 : (mixedCheck b2569 || distinguishes numericPairs b2569) = true := by
  rw [show mixedCheck b2569 = true from (numericMixedCheck_eq b2569).symm.trans (by decide +kernel : numericMixedCheck b2569 = true), Bool.true_or]

def b2570 : Bucket := ([2134, 237, 694], [[8, 5, 4, 4, 4, 2, 1, 1, 1]])

private theorem hs2570 : b2570.2.all (fun w => decide (numericShortKey w = b2570.1)) = true := by decide +kernel

private theorem pass2570 : (mixedCheck b2570 || distinguishes numericPairs b2570) = true := by
  rw [show mixedCheck b2570 = true from (numericMixedCheck_eq b2570).symm.trans (by decide +kernel : numericMixedCheck b2570 = true), Bool.true_or]

def b2571 : Bucket := ([2135, 243, 710], [[8, 8, 5, 3, 2, 1, 1, 1, 1]])

private theorem hs2571 : b2571.2.all (fun w => decide (numericShortKey w = b2571.1)) = true := by decide +kernel

private theorem pass2571 : (mixedCheck b2571 || distinguishes numericPairs b2571) = true := by
  rw [show mixedCheck b2571 = true from (numericMixedCheck_eq b2571).symm.trans (by decide +kernel : numericMixedCheck b2571 = true), Bool.true_or]

def b2572 : Bucket := ([2135, 251, 764], [[8, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2572 : b2572.2.all (fun w => decide (numericShortKey w = b2572.1)) = true := by decide +kernel

private theorem pass2572 : (mixedCheck b2572 || distinguishes numericPairs b2572) = true := by
  rw [show mixedCheck b2572 = true from (numericMixedCheck_eq b2572).symm.trans (by decide +kernel : numericMixedCheck b2572 = true), Bool.true_or]

def b2573 : Bucket := ([2137, 241, 706], [[7, 5, 5, 4, 2, 2, 2, 1, 1, 1]])

private theorem hs2573 : b2573.2.all (fun w => decide (numericShortKey w = b2573.1)) = true := by decide +kernel

private theorem pass2573 : (mixedCheck b2573 || distinguishes numericPairs b2573) = true := by
  rw [show mixedCheck b2573 = true from (numericMixedCheck_eq b2573).symm.trans (by decide +kernel : numericMixedCheck b2573 = true), Bool.true_or]

def b2574 : Bucket := ([2139, 248, 745], [[8, 5, 4, 4, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs2574 : b2574.2.all (fun w => decide (numericShortKey w = b2574.1)) = true := by decide +kernel

private theorem pass2574 : (mixedCheck b2574 || distinguishes numericPairs b2574) = true := by
  rw [show mixedCheck b2574 = true from (numericMixedCheck_eq b2574).symm.trans (by decide +kernel : numericMixedCheck b2574 = true), Bool.true_or]

def b2575 : Bucket := ([2140, 251, 757], [[9, 5, 4, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs2575 : b2575.2.all (fun w => decide (numericShortKey w = b2575.1)) = true := by decide +kernel

private theorem pass2575 : (mixedCheck b2575 || distinguishes numericPairs b2575) = true := by
  rw [show mixedCheck b2575 = true from (numericMixedCheck_eq b2575).symm.trans (by decide +kernel : numericMixedCheck b2575 = true), Bool.true_or]

def b2576 : Bucket := ([2142, 251, 750], [[8, 5, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2576 : b2576.2.all (fun w => decide (numericShortKey w = b2576.1)) = true := by decide +kernel

private theorem pass2576 : (mixedCheck b2576 || distinguishes numericPairs b2576) = true := by
  rw [show mixedCheck b2576 = true from (numericMixedCheck_eq b2576).symm.trans (by decide +kernel : numericMixedCheck b2576 = true), Bool.true_or]

def b2577 : Bucket := ([2144, 249, 744], [[8, 7, 5, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs2577 : b2577.2.all (fun w => decide (numericShortKey w = b2577.1)) = true := by decide +kernel

private theorem pass2577 : (mixedCheck b2577 || distinguishes numericPairs b2577) = true := by
  rw [show mixedCheck b2577 = true from (numericMixedCheck_eq b2577).symm.trans (by decide +kernel : numericMixedCheck b2577 = true), Bool.true_or]

def b2578 : Bucket := ([2145, 240, 693], [[8, 6, 4, 3, 3, 2, 2, 2], [8, 8, 5, 3, 2, 2, 1, 1]])

private theorem hs2578 : b2578.2.all (fun w => decide (numericShortKey w = b2578.1)) = true := by decide +kernel

private theorem pass2578 : (mixedCheck b2578 || distinguishes numericPairs b2578) = true := by
  rw [show mixedCheck b2578 = true from (numericMixedCheck_eq b2578).symm.trans (by decide +kernel : numericMixedCheck b2578 = true), Bool.true_or]

def b2579 : Bucket := ([2145, 245, 733], [[8, 5, 3, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs2579 : b2579.2.all (fun w => decide (numericShortKey w = b2579.1)) = true := by decide +kernel

private theorem pass2579 : (mixedCheck b2579 || distinguishes numericPairs b2579) = true := by
  rw [show mixedCheck b2579 = true from (numericMixedCheck_eq b2579).symm.trans (by decide +kernel : numericMixedCheck b2579 = true), Bool.true_or]

def b2580 : Bucket := ([2145, 248, 729], [[8, 8, 4, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs2580 : b2580.2.all (fun w => decide (numericShortKey w = b2580.1)) = true := by decide +kernel

private theorem pass2580 : (mixedCheck b2580 || distinguishes numericPairs b2580) = true := by
  rw [show mixedCheck b2580 = true from (numericMixedCheck_eq b2580).symm.trans (by decide +kernel : numericMixedCheck b2580 = true), Bool.true_or]

def b2581 : Bucket := ([2146, 241, 700], [[8, 7, 4, 4, 2, 2, 2, 1]])

private theorem hs2581 : b2581.2.all (fun w => decide (numericShortKey w = b2581.1)) = true := by decide +kernel

private theorem pass2581 : (mixedCheck b2581 || distinguishes numericPairs b2581) = true := by
  rw [show mixedCheck b2581 = true from (numericMixedCheck_eq b2581).symm.trans (by decide +kernel : numericMixedCheck b2581 = true), Bool.true_or]

def b2582 : Bucket := ([2150, 237, 685], [[7, 6, 4, 3, 3, 3, 2, 1, 1]])

private theorem hs2582 : b2582.2.all (fun w => decide (numericShortKey w = b2582.1)) = true := by decide +kernel

private theorem pass2582 : (mixedCheck b2582 || distinguishes numericPairs b2582) = true := by
  rw [show mixedCheck b2582 = true from (numericMixedCheck_eq b2582).symm.trans (by decide +kernel : numericMixedCheck b2582 = true), Bool.true_or]

def b2583 : Bucket := ([2151, 241, 707], [[7, 6, 4, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs2583 : b2583.2.all (fun w => decide (numericShortKey w = b2583.1)) = true := by decide +kernel

private theorem pass2583 : (mixedCheck b2583 || distinguishes numericPairs b2583) = true := by
  rw [show mixedCheck b2583 = true from (numericMixedCheck_eq b2583).symm.trans (by decide +kernel : numericMixedCheck b2583 = true), Bool.true_or]

def b2584 : Bucket := ([2151, 242, 711], [[8, 5, 4, 4, 2, 2, 2, 2, 1]])

private theorem hs2584 : b2584.2.all (fun w => decide (numericShortKey w = b2584.1)) = true := by decide +kernel

private theorem pass2584 : (mixedCheck b2584 || distinguishes numericPairs b2584) = true := by
  rw [show mixedCheck b2584 = true from (numericMixedCheck_eq b2584).symm.trans (by decide +kernel : numericMixedCheck b2584 = true), Bool.true_or]

def b2585 : Bucket := ([2151, 254, 779], [[10, 4, 4, 3, 3, 2, 1, 1, 1, 1], [10, 6, 5, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs2585 : b2585.2.all (fun w => decide (numericShortKey w = b2585.1)) = true := by decide +kernel

private theorem pass2585 : (mixedCheck b2585 || distinguishes numericPairs b2585) = true := by
  rw [show mixedCheck b2585 = true from (numericMixedCheck_eq b2585).symm.trans (by decide +kernel : numericMixedCheck b2585 = true), Bool.true_or]

def b2586 : Bucket := ([2153, 260, 794], [[10, 6, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2586 : b2586.2.all (fun w => decide (numericShortKey w = b2586.1)) = true := by decide +kernel

private theorem pass2586 : (mixedCheck b2586 || distinguishes numericPairs b2586) = true := by
  rw [show mixedCheck b2586 = true from (numericMixedCheck_eq b2586).symm.trans (by decide +kernel : numericMixedCheck b2586 = true), Bool.true_or]

def b2587 : Bucket := ([2154, 236, 684], [[8, 6, 4, 4, 3, 3, 1, 1], [8, 6, 6, 4, 2, 2, 1, 1]])

private theorem hs2587 : b2587.2.all (fun w => decide (numericShortKey w = b2587.1)) = true := by decide +kernel

private theorem pass2587 : (mixedCheck b2587 || distinguishes numericPairs b2587) = true := by
  rw [show mixedCheck b2587 = true from (numericMixedCheck_eq b2587).symm.trans (by decide +kernel : numericMixedCheck b2587 = true), Bool.true_or]

def b2588 : Bucket := ([2154, 250, 746], [[8, 7, 4, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs2588 : b2588.2.all (fun w => decide (numericShortKey w = b2588.1)) = true := by decide +kernel

private theorem pass2588 : (mixedCheck b2588 || distinguishes numericPairs b2588) = true := by
  rw [show mixedCheck b2588 = true from (numericMixedCheck_eq b2588).symm.trans (by decide +kernel : numericMixedCheck b2588 = true), Bool.true_or]

def b2589 : Bucket := ([2155, 243, 720], [[8, 7, 4, 4, 3, 1, 1, 1, 1]])

private theorem hs2589 : b2589.2.all (fun w => decide (numericShortKey w = b2589.1)) = true := by decide +kernel

private theorem pass2589 : (mixedCheck b2589 || distinguishes numericPairs b2589) = true := by
  rw [show mixedCheck b2589 = true from (numericMixedCheck_eq b2589).symm.trans (by decide +kernel : numericMixedCheck b2589 = true), Bool.true_or]

def b2590 : Bucket := ([2155, 256, 784], [[9, 5, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2590 : b2590.2.all (fun w => decide (numericShortKey w = b2590.1)) = true := by decide +kernel

private theorem pass2590 : (mixedCheck b2590 || distinguishes numericPairs b2590) = true := by
  rw [show mixedCheck b2590 = true from (numericMixedCheck_eq b2590).symm.trans (by decide +kernel : numericMixedCheck b2590 = true), Bool.true_or]

def b2591 : Bucket := ([2156, 253, 777], [[9, 4, 4, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs2591 : b2591.2.all (fun w => decide (numericShortKey w = b2591.1)) = true := by decide +kernel

private theorem pass2591 : (mixedCheck b2591 || distinguishes numericPairs b2591) = true := by
  rw [show mixedCheck b2591 = true from (numericMixedCheck_eq b2591).symm.trans (by decide +kernel : numericMixedCheck b2591 = true), Bool.true_or]

def b2592 : Bucket := ([2156, 256, 788], [[9, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2592 : b2592.2.all (fun w => decide (numericShortKey w = b2592.1)) = true := by decide +kernel

private theorem pass2592 : (mixedCheck b2592 || distinguishes numericPairs b2592) = true := by
  rw [show mixedCheck b2592 = true from (numericMixedCheck_eq b2592).symm.trans (by decide +kernel : numericMixedCheck b2592 = true), Bool.true_or]

def b2593 : Bucket := ([2156, 258, 794], [[10, 6, 4, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2593 : b2593.2.all (fun w => decide (numericShortKey w = b2593.1)) = true := by decide +kernel

private theorem pass2593 : (mixedCheck b2593 || distinguishes numericPairs b2593) = true := by
  rw [show mixedCheck b2593 = true from (numericMixedCheck_eq b2593).symm.trans (by decide +kernel : numericMixedCheck b2593 = true), Bool.true_or]

def b2594 : Bucket := ([2157, 258, 786], [[10, 7, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2594 : b2594.2.all (fun w => decide (numericShortKey w = b2594.1)) = true := by decide +kernel

private theorem pass2594 : (mixedCheck b2594 || distinguishes numericPairs b2594) = true := by
  rw [show mixedCheck b2594 = true from (numericMixedCheck_eq b2594).symm.trans (by decide +kernel : numericMixedCheck b2594 = true), Bool.true_or]

def b2595 : Bucket := ([2159, 243, 713], [[8, 5, 5, 3, 2, 2, 2, 2, 1]])

private theorem hs2595 : b2595.2.all (fun w => decide (numericShortKey w = b2595.1)) = true := by decide +kernel

private theorem pass2595 : (mixedCheck b2595 || distinguishes numericPairs b2595) = true := by
  rw [show mixedCheck b2595 = true from (numericMixedCheck_eq b2595).symm.trans (by decide +kernel : numericMixedCheck b2595 = true), Bool.true_or]

def b2596 : Bucket := ([2160, 255, 783], [[9, 5, 5, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2596 : b2596.2.all (fun w => decide (numericShortKey w = b2596.1)) = true := by decide +kernel

private theorem pass2596 : (mixedCheck b2596 || distinguishes numericPairs b2596) = true := by
  rw [show mixedCheck b2596 = true from (numericMixedCheck_eq b2596).symm.trans (by decide +kernel : numericMixedCheck b2596 = true), Bool.true_or]

def b2597 : Bucket := ([2162, 237, 690], [[8, 5, 5, 4, 3, 2, 2, 1], [8, 7, 5, 4, 3, 1, 1, 1]])

private theorem hs2597 : b2597.2.all (fun w => decide (numericShortKey w = b2597.1)) = true := by decide +kernel

private theorem pass2597 : (mixedCheck b2597 || distinguishes numericPairs b2597) = true := by
  rw [show mixedCheck b2597 = true from (numericMixedCheck_eq b2597).symm.trans (by decide +kernel : numericMixedCheck b2597 = true), Bool.true_or]

def b2598 : Bucket := ([2163, 248, 754], [[8, 4, 4, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs2598 : b2598.2.all (fun w => decide (numericShortKey w = b2598.1)) = true := by decide +kernel

private theorem pass2598 : (mixedCheck b2598 || distinguishes numericPairs b2598) = true := by
  rw [show mixedCheck b2598 = true from (numericMixedCheck_eq b2598).symm.trans (by decide +kernel : numericMixedCheck b2598 = true), Bool.true_or]

def b2599 : Bucket := ([2165, 247, 732], [[7, 5, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2599 : b2599.2.all (fun w => decide (numericShortKey w = b2599.1)) = true := by decide +kernel

private theorem pass2599 : (mixedCheck b2599 || distinguishes numericPairs b2599) = true := by
  rw [show mixedCheck b2599 = true from (numericMixedCheck_eq b2599).symm.trans (by decide +kernel : numericMixedCheck b2599 = true), Bool.true_or]

def b2600 : Bucket := ([2165, 252, 755], [[8, 5, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2600 : b2600.2.all (fun w => decide (numericShortKey w = b2600.1)) = true := by decide +kernel

private theorem pass2600 : (mixedCheck b2600 || distinguishes numericPairs b2600) = true := by
  rw [show mixedCheck b2600 = true from (numericMixedCheck_eq b2600).symm.trans (by decide +kernel : numericMixedCheck b2600 = true), Bool.true_or]

def b2601 : Bucket := ([2166, 249, 743], [[9, 6, 3, 3, 2, 2, 2, 2, 1], [9, 8, 4, 2, 2, 2, 1, 1, 1]])

private theorem hs2601 : b2601.2.all (fun w => decide (numericShortKey w = b2601.1)) = true := by decide +kernel

private theorem pass2601 : (mixedCheck b2601 || distinguishes numericPairs b2601) = true := by
  rw [show mixedCheck b2601 = true from (numericMixedCheck_eq b2601).symm.trans (by decide +kernel : numericMixedCheck b2601 = true), Bool.true_or]

def b2602 : Bucket := ([2166, 249, 748], [[8, 6, 5, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs2602 : b2602.2.all (fun w => decide (numericShortKey w = b2602.1)) = true := by decide +kernel

private theorem pass2602 : (mixedCheck b2602 || distinguishes numericPairs b2602) = true := by
  rw [show mixedCheck b2602 = true from (numericMixedCheck_eq b2602).symm.trans (by decide +kernel : numericMixedCheck b2602 = true), Bool.true_or]

def b2603 : Bucket := ([2167, 239, 691], [[7, 6, 4, 3, 3, 2, 2, 2, 1]])

private theorem hs2603 : b2603.2.all (fun w => decide (numericShortKey w = b2603.1)) = true := by decide +kernel

private theorem pass2603 : (mixedCheck b2603 || distinguishes numericPairs b2603) = true := by
  rw [show mixedCheck b2603 = true from (numericMixedCheck_eq b2603).symm.trans (by decide +kernel : numericMixedCheck b2603 = true), Bool.true_or]

def b2604 : Bucket := ([2167, 241, 706], [[8, 7, 6, 3, 2, 1, 1, 1, 1]])

private theorem hs2604 : b2604.2.all (fun w => decide (numericShortKey w = b2604.1)) = true := by decide +kernel

private theorem pass2604 : (mixedCheck b2604 || distinguishes numericPairs b2604) = true := by
  rw [show mixedCheck b2604 = true from (numericMixedCheck_eq b2604).symm.trans (by decide +kernel : numericMixedCheck b2604 = true), Bool.true_or]

def b2605 : Bucket := ([2168, 236, 684], [[7, 5, 5, 4, 3, 2, 2, 1, 1]])

private theorem hs2605 : b2605.2.all (fun w => decide (numericShortKey w = b2605.1)) = true := by decide +kernel

private theorem pass2605 : (mixedCheck b2605 || distinguishes numericPairs b2605) = true := by
  rw [show mixedCheck b2605 = true from (numericMixedCheck_eq b2605).symm.trans (by decide +kernel : numericMixedCheck b2605 = true), Bool.true_or]

def b2606 : Bucket := ([2170, 237, 687], [[8, 6, 5, 3, 3, 3, 1, 1], [8, 6, 6, 3, 3, 2, 1, 1]])

private theorem hs2606 : b2606.2.all (fun w => decide (numericShortKey w = b2606.1)) = true := by decide +kernel

private theorem pass2606 : (mixedCheck b2606 || distinguishes numericPairs b2606) = true := by
  rw [show mixedCheck b2606 = true from (numericMixedCheck_eq b2606).symm.trans (by decide +kernel : numericMixedCheck b2606 = true), Bool.true_or]

def b2607 : Bucket := ([2170, 245, 720], [[7, 7, 5, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs2607 : b2607.2.all (fun w => decide (numericShortKey w = b2607.1)) = true := by decide +kernel

private theorem pass2607 : (mixedCheck b2607 || distinguishes numericPairs b2607) = true := by
  rw [show mixedCheck b2607 = true from (numericMixedCheck_eq b2607).symm.trans (by decide +kernel : numericMixedCheck b2607 = true), Bool.true_or]

def b2608 : Bucket := ([2170, 245, 740], [[9, 5, 5, 4, 3, 1, 1, 1, 1]])

private theorem hs2608 : b2608.2.all (fun w => decide (numericShortKey w = b2608.1)) = true := by decide +kernel

private theorem pass2608 : (mixedCheck b2608 || distinguishes numericPairs b2608) = true := by
  rw [show mixedCheck b2608 = true from (numericMixedCheck_eq b2608).symm.trans (by decide +kernel : numericMixedCheck b2608 = true), Bool.true_or]

def b2609 : Bucket := ([2170, 256, 777], [[9, 7, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2609 : b2609.2.all (fun w => decide (numericShortKey w = b2609.1)) = true := by decide +kernel

private theorem pass2609 : (mixedCheck b2609 || distinguishes numericPairs b2609) = true := by
  rw [show mixedCheck b2609 = true from (numericMixedCheck_eq b2609).symm.trans (by decide +kernel : numericMixedCheck b2609 = true), Bool.true_or]

def b2610 : Bucket := ([2171, 248, 734], [[7, 5, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2610 : b2610.2.all (fun w => decide (numericShortKey w = b2610.1)) = true := by decide +kernel

private theorem pass2610 : (mixedCheck b2610 || distinguishes numericPairs b2610) = true := by
  rw [show mixedCheck b2610 = true from (numericMixedCheck_eq b2610).symm.trans (by decide +kernel : numericMixedCheck b2610 = true), Bool.true_or]

def b2611 : Bucket := ([2174, 250, 748], [[8, 7, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs2611 : b2611.2.all (fun w => decide (numericShortKey w = b2611.1)) = true := by decide +kernel

private theorem pass2611 : (mixedCheck b2611 || distinguishes numericPairs b2611) = true := by
  rw [show mixedCheck b2611 = true from (numericMixedCheck_eq b2611).symm.trans (by decide +kernel : numericMixedCheck b2611 = true), Bool.true_or]

def b2612 : Bucket := ([2175, 248, 742], [[8, 6, 3, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs2612 : b2612.2.all (fun w => decide (numericShortKey w = b2612.1)) = true := by decide +kernel

private theorem pass2612 : (mixedCheck b2612 || distinguishes numericPairs b2612) = true := by
  rw [show mixedCheck b2612 = true from (numericMixedCheck_eq b2612).symm.trans (by decide +kernel : numericMixedCheck b2612 = true), Bool.true_or]

def b2613 : Bucket := ([2179, 253, 773], [[8, 5, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2613 : b2613.2.all (fun w => decide (numericShortKey w = b2613.1)) = true := by decide +kernel

private theorem pass2613 : (mixedCheck b2613 || distinguishes numericPairs b2613) = true := by
  rw [show mixedCheck b2613 = true from (numericMixedCheck_eq b2613).symm.trans (by decide +kernel : numericMixedCheck b2613 = true), Bool.true_or]

def b2614 : Bucket := ([2179, 260, 800], [[10, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2614 : b2614.2.all (fun w => decide (numericShortKey w = b2614.1)) = true := by decide +kernel

private theorem pass2614 : (mixedCheck b2614 || distinguishes numericPairs b2614) = true := by
  rw [show mixedCheck b2614 = true from (numericMixedCheck_eq b2614).symm.trans (by decide +kernel : numericMixedCheck b2614 = true), Bool.true_or]

def b2615 : Bucket := ([2180, 238, 690], [[8, 6, 4, 3, 3, 3, 2, 1], [8, 7, 6, 3, 2, 2, 1, 1]])

private theorem hs2615 : b2615.2.all (fun w => decide (numericShortKey w = b2615.1)) = true := by decide +kernel

private theorem pass2615 : (mixedCheck b2615 || distinguishes numericPairs b2615) = true := by
  rw [show mixedCheck b2615 = true from (numericMixedCheck_eq b2615).symm.trans (by decide +kernel : numericMixedCheck b2615 = true), Bool.true_or]

def b2616 : Bucket := ([2180, 239, 695], [[7, 6, 5, 4, 2, 2, 2, 1, 1]])

private theorem hs2616 : b2616.2.all (fun w => decide (numericShortKey w = b2616.1)) = true := by decide +kernel

private theorem pass2616 : (mixedCheck b2616 || distinguishes numericPairs b2616) = true := by
  rw [show mixedCheck b2616 = true from (numericMixedCheck_eq b2616).symm.trans (by decide +kernel : numericMixedCheck b2616 = true), Bool.true_or]

def b2617 : Bucket := ([2180, 254, 773], [[8, 5, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2617 : b2617.2.all (fun w => decide (numericShortKey w = b2617.1)) = true := by decide +kernel

private theorem pass2617 : (mixedCheck b2617 || distinguishes numericPairs b2617) = true := by
  rw [show mixedCheck b2617 = true from (numericMixedCheck_eq b2617).symm.trans (by decide +kernel : numericMixedCheck b2617 = true), Bool.true_or]

def b2618 : Bucket := ([2181, 245, 722], [[7, 7, 4, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs2618 : b2618.2.all (fun w => decide (numericShortKey w = b2618.1)) = true := by decide +kernel

private theorem pass2618 : (mixedCheck b2618 || distinguishes numericPairs b2618) = true := by
  rw [show mixedCheck b2618 = true from (numericMixedCheck_eq b2618).symm.trans (by decide +kernel : numericMixedCheck b2618 = true), Bool.true_or]

def b2619 : Bucket := ([2181, 252, 763], [[8, 5, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2619 : b2619.2.all (fun w => decide (numericShortKey w = b2619.1)) = true := by decide +kernel

private theorem pass2619 : (mixedCheck b2619 || distinguishes numericPairs b2619) = true := by
  rw [show mixedCheck b2619 = true from (numericMixedCheck_eq b2619).symm.trans (by decide +kernel : numericMixedCheck b2619 = true), Bool.true_or]

def b2620 : Bucket := ([2181, 255, 784], [[10, 4, 4, 3, 2, 2, 2, 1, 1, 1], [10, 7, 4, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs2620 : b2620.2.all (fun w => decide (numericShortKey w = b2620.1)) = true := by decide +kernel

private theorem pass2620 : (mixedCheck b2620 || distinguishes numericPairs b2620) = true := by
  rw [show mixedCheck b2620 = true from (numericMixedCheck_eq b2620).symm.trans (by decide +kernel : numericMixedCheck b2620 = true), Bool.true_or]

def b2621 : Bucket := ([2182, 252, 769], [[8, 5, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2621 : b2621.2.all (fun w => decide (numericShortKey w = b2621.1)) = true := by decide +kernel

private theorem pass2621 : (mixedCheck b2621 || distinguishes numericPairs b2621) = true := by
  rw [show mixedCheck b2621 = true from (numericMixedCheck_eq b2621).symm.trans (by decide +kernel : numericMixedCheck b2621 = true), Bool.true_or]

def b2622 : Bucket := ([2183, 250, 764], [[9, 4, 4, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs2622 : b2622.2.all (fun w => decide (numericShortKey w = b2622.1)) = true := by decide +kernel

private theorem pass2622 : (mixedCheck b2622 || distinguishes numericPairs b2622) = true := by
  rw [show mixedCheck b2622 = true from (numericMixedCheck_eq b2622).symm.trans (by decide +kernel : numericMixedCheck b2622 = true), Bool.true_or]

def b2623 : Bucket := ([2185, 239, 707], [[8, 5, 4, 4, 3, 3, 1, 1, 1]])

private theorem hs2623 : b2623.2.all (fun w => decide (numericShortKey w = b2623.1)) = true := by decide +kernel

private theorem pass2623 : (mixedCheck b2623 || distinguishes numericPairs b2623) = true := by
  rw [show mixedCheck b2623 = true from (numericMixedCheck_eq b2623).symm.trans (by decide +kernel : numericMixedCheck b2623 = true), Bool.true_or]

def chunk40 : List Bucket := [b2560, b2561, b2562, b2563, b2564, b2565, b2566, b2567, b2568, b2569, b2570, b2571, b2572, b2573, b2574, b2575, b2576, b2577, b2578, b2579, b2580, b2581, b2582, b2583, b2584, b2585, b2586, b2587, b2588, b2589, b2590, b2591, b2592, b2593, b2594, b2595, b2596, b2597, b2598, b2599, b2600, b2601, b2602, b2603, b2604, b2605, b2606, b2607, b2608, b2609, b2610, b2611, b2612, b2613, b2614, b2615, b2616, b2617, b2618, b2619, b2620, b2621, b2622, b2623]

theorem chunk40_checks : chunk40.all (fun g => mixedCheck g || distinguishes numericPairs g) = true := by
  simp only [chunk40, List.all_cons, List.all_nil, Bool.true_and, pass2560, pass2561, pass2562, pass2563, pass2564, pass2565, pass2566, pass2567, pass2568, pass2569, pass2570, pass2571, pass2572, pass2573, pass2574, pass2575, pass2576, pass2577, pass2578, pass2579, pass2580, pass2581, pass2582, pass2583, pass2584, pass2585, pass2586, pass2587, pass2588, pass2589, pass2590, pass2591, pass2592, pass2593, pass2594, pass2595, pass2596, pass2597, pass2598, pass2599, pass2600, pass2601, pass2602, pass2603, pass2604, pass2605, pass2606, pass2607, pass2608, pass2609, pass2610, pass2611, pass2612, pass2613, pass2614, pass2615, pass2616, pass2617, pass2618, pass2619, pass2620, pass2621, pass2622, pass2623]

theorem chunk40_keys : chunk40.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk40, List.all_cons, List.all_nil, Bool.true_and, hs2560, hs2561, hs2562, hs2563, hs2564, hs2565, hs2566, hs2567, hs2568, hs2569, hs2570, hs2571, hs2572, hs2573, hs2574, hs2575, hs2576, hs2577, hs2578, hs2579, hs2580, hs2581, hs2582, hs2583, hs2584, hs2585, hs2586, hs2587, hs2588, hs2589, hs2590, hs2591, hs2592, hs2593, hs2594, hs2595, hs2596, hs2597, hs2598, hs2599, hs2600, hs2601, hs2602, hs2603, hs2604, hs2605, hs2606, hs2607, hs2608, hs2609, hs2610, hs2611, hs2612, hs2613, hs2614, hs2615, hs2616, hs2617, hs2618, hs2619, hs2620, hs2621, hs2622, hs2623]

end AllDiagrams.NumericCompact30
