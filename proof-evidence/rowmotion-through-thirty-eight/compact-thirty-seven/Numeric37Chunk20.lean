import ReturnFeature

import ListCornerPeriodComparison

import MemoKey

namespace AllDiagrams.NumericCompact37

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b2560 : Bucket := ([2747, 350, 1045], [[6, 4, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2560 : b2560.2.all (fun w => decide (numericShortKey w = b2560.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2560 : (mixedCheck b2560 || distinguishes numericPairs b2560) = true := by
  rw [show mixedCheck b2560 = true from (numericMixedCheck_eq b2560).symm.trans (by decide +kernel : numericMixedCheck b2560 = true), Bool.true_or]

private theorem pass2560 : (mixedCheck b2560 || distinguishes numericPairs b2560 || distinguishes (singletonReturnSignature [32]) b2560) = true := by
  rw [baseline2560, Bool.true_or]

def b2561 : Bucket := ([2747, 393, 1294], [[13, 6, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2561 : b2561.2.all (fun w => decide (numericShortKey w = b2561.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2561 : (mixedCheck b2561 || distinguishes numericPairs b2561) = true := by
  rw [show mixedCheck b2561 = true from (numericMixedCheck_eq b2561).symm.trans (by decide +kernel : numericMixedCheck b2561 = true), Bool.true_or]

private theorem pass2561 : (mixedCheck b2561 || distinguishes numericPairs b2561 || distinguishes (singletonReturnSignature [32]) b2561) = true := by
  rw [baseline2561, Bool.true_or]

def b2562 : Bucket := ([2748, 354, 1071], [[8, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2562 : b2562.2.all (fun w => decide (numericShortKey w = b2562.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2562 : (mixedCheck b2562 || distinguishes numericPairs b2562) = true := by
  rw [show mixedCheck b2562 = true from (numericMixedCheck_eq b2562).symm.trans (by decide +kernel : numericMixedCheck b2562 = true), Bool.true_or]

private theorem pass2562 : (mixedCheck b2562 || distinguishes numericPairs b2562 || distinguishes (singletonReturnSignature [32]) b2562) = true := by
  rw [baseline2562, Bool.true_or]

def b2563 : Bucket := ([2748, 357, 1189], [[9, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs2563 : b2563.2.all (fun w => decide (numericShortKey w = b2563.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2563 : (mixedCheck b2563 || distinguishes numericPairs b2563) = true := by
  rw [show mixedCheck b2563 = true from (numericMixedCheck_eq b2563).symm.trans (by decide +kernel : numericMixedCheck b2563 = true), Bool.true_or]

private theorem pass2563 : (mixedCheck b2563 || distinguishes numericPairs b2563 || distinguishes (singletonReturnSignature [32]) b2563) = true := by
  rw [baseline2563, Bool.true_or]

def b2564 : Bucket := ([2748, 370, 1094], [[8, 6, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2564 : b2564.2.all (fun w => decide (numericShortKey w = b2564.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2564 : (mixedCheck b2564 || distinguishes numericPairs b2564) = true := by
  rw [show mixedCheck b2564 = true from (numericMixedCheck_eq b2564).symm.trans (by decide +kernel : numericMixedCheck b2564 = true), Bool.true_or]

private theorem pass2564 : (mixedCheck b2564 || distinguishes numericPairs b2564 || distinguishes (singletonReturnSignature [32]) b2564) = true := by
  rw [baseline2564, Bool.true_or]

def b2565 : Bucket := ([2749, 315, 947], [[6, 4, 4, 3, 3, 3, 3, 3, 3, 3, 1, 1]])

private theorem hs2565 : b2565.2.all (fun w => decide (numericShortKey w = b2565.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2565 : (mixedCheck b2565 || distinguishes numericPairs b2565) = true := by
  rw [show mixedCheck b2565 = true from (numericMixedCheck_eq b2565).symm.trans (by decide +kernel : numericMixedCheck b2565 = true), Bool.true_or]

private theorem pass2565 : (mixedCheck b2565 || distinguishes numericPairs b2565 || distinguishes (singletonReturnSignature [32]) b2565) = true := by
  rw [baseline2565, Bool.true_or]

def b2566 : Bucket := ([2749, 367, 1224], [[11, 3, 3, 3, 3, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs2566 : b2566.2.all (fun w => decide (numericShortKey w = b2566.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2566 : (mixedCheck b2566 || distinguishes numericPairs b2566) = true := by
  rw [show mixedCheck b2566 = true from (numericMixedCheck_eq b2566).symm.trans (by decide +kernel : numericMixedCheck b2566 = true), Bool.true_or]

private theorem pass2566 : (mixedCheck b2566 || distinguishes numericPairs b2566 || distinguishes (singletonReturnSignature [32]) b2566) = true := by
  rw [baseline2566, Bool.true_or]

def b2567 : Bucket := ([2750, 331, 991], [[5, 4, 4, 4, 4, 3, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs2567 : b2567.2.all (fun w => decide (numericShortKey w = b2567.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2567 : (mixedCheck b2567 || distinguishes numericPairs b2567) = true := by
  rw [show mixedCheck b2567 = true from (numericMixedCheck_eq b2567).symm.trans (by decide +kernel : numericMixedCheck b2567 = true), Bool.true_or]

private theorem pass2567 : (mixedCheck b2567 || distinguishes numericPairs b2567 || distinguishes (singletonReturnSignature [32]) b2567) = true := by
  rw [baseline2567, Bool.true_or]

def b2568 : Bucket := ([2750, 337, 1025], [[5, 4, 4, 4, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs2568 : b2568.2.all (fun w => decide (numericShortKey w = b2568.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2568 : (mixedCheck b2568 || distinguishes numericPairs b2568) = true := by
  rw [show mixedCheck b2568 = true from (numericMixedCheck_eq b2568).symm.trans (by decide +kernel : numericMixedCheck b2568 = true), Bool.true_or]

private theorem pass2568 : (mixedCheck b2568 || distinguishes numericPairs b2568 || distinguishes (singletonReturnSignature [32]) b2568) = true := by
  rw [baseline2568, Bool.true_or]

def b2569 : Bucket := ([2750, 367, 1126], [[8, 5, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2569 : b2569.2.all (fun w => decide (numericShortKey w = b2569.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2569 : (mixedCheck b2569 || distinguishes numericPairs b2569) = true := by
  rw [show mixedCheck b2569 = true from (numericMixedCheck_eq b2569).symm.trans (by decide +kernel : numericMixedCheck b2569 = true), Bool.true_or]

private theorem pass2569 : (mixedCheck b2569 || distinguishes numericPairs b2569 || distinguishes (singletonReturnSignature [32]) b2569) = true := by
  rw [baseline2569, Bool.true_or]

def b2570 : Bucket := ([2750, 368, 1109], [[7, 6, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2570 : b2570.2.all (fun w => decide (numericShortKey w = b2570.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2570 : (mixedCheck b2570 || distinguishes numericPairs b2570) = true := by
  rw [show mixedCheck b2570 = true from (numericMixedCheck_eq b2570).symm.trans (by decide +kernel : numericMixedCheck b2570 = true), Bool.true_or]

private theorem pass2570 : (mixedCheck b2570 || distinguishes numericPairs b2570 || distinguishes (singletonReturnSignature [32]) b2570) = true := by
  rw [baseline2570, Bool.true_or]

def b2571 : Bucket := ([2750, 391, 1216], [[16, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2571 : b2571.2.all (fun w => decide (numericShortKey w = b2571.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2571 : (mixedCheck b2571 || distinguishes numericPairs b2571) = true := by
  rw [show mixedCheck b2571 = true from (numericMixedCheck_eq b2571).symm.trans (by decide +kernel : numericMixedCheck b2571 = true), Bool.true_or]

private theorem pass2571 : (mixedCheck b2571 || distinguishes numericPairs b2571 || distinguishes (singletonReturnSignature [32]) b2571) = true := by
  rw [baseline2571, Bool.true_or]

def b2572 : Bucket := ([2750, 392, 1280], [[13, 8, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2572 : b2572.2.all (fun w => decide (numericShortKey w = b2572.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2572 : (mixedCheck b2572 || distinguishes numericPairs b2572) = true := by
  rw [show mixedCheck b2572 = true from (numericMixedCheck_eq b2572).symm.trans (by decide +kernel : numericMixedCheck b2572 = true), Bool.true_or]

private theorem pass2572 : (mixedCheck b2572 || distinguishes numericPairs b2572 || distinguishes (singletonReturnSignature [32]) b2572) = true := by
  rw [baseline2572, Bool.true_or]

def b2573 : Bucket := ([2751, 334, 1008], [[5, 5, 5, 5, 5, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs2573 : b2573.2.all (fun w => decide (numericShortKey w = b2573.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2573 : (mixedCheck b2573 || distinguishes numericPairs b2573) = true := by
  rw [show mixedCheck b2573 = true from (numericMixedCheck_eq b2573).symm.trans (by decide +kernel : numericMixedCheck b2573 = true), Bool.true_or]

private theorem pass2573 : (mixedCheck b2573 || distinguishes numericPairs b2573 || distinguishes (singletonReturnSignature [32]) b2573) = true := by
  rw [baseline2573, Bool.true_or]

def b2574 : Bucket := ([2751, 338, 1045], [[6, 5, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs2574 : b2574.2.all (fun w => decide (numericShortKey w = b2574.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2574 : (mixedCheck b2574 || distinguishes numericPairs b2574) = true := by
  rw [show mixedCheck b2574 = true from (numericMixedCheck_eq b2574).symm.trans (by decide +kernel : numericMixedCheck b2574 = true), Bool.true_or]

private theorem pass2574 : (mixedCheck b2574 || distinguishes numericPairs b2574 || distinguishes (singletonReturnSignature [32]) b2574) = true := by
  rw [baseline2574, Bool.true_or]

def b2575 : Bucket := ([2751, 355, 1078], [[6, 5, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2575 : b2575.2.all (fun w => decide (numericShortKey w = b2575.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2575 : (mixedCheck b2575 || distinguishes numericPairs b2575) = true := by
  rw [show mixedCheck b2575 = true from (numericMixedCheck_eq b2575).symm.trans (by decide +kernel : numericMixedCheck b2575 = true), Bool.true_or]

private theorem pass2575 : (mixedCheck b2575 || distinguishes numericPairs b2575 || distinguishes (singletonReturnSignature [32]) b2575) = true := by
  rw [baseline2575, Bool.true_or]

def b2576 : Bucket := ([2751, 358, 1074], [[6, 6, 6, 6, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2576 : b2576.2.all (fun w => decide (numericShortKey w = b2576.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2576 : (mixedCheck b2576 || distinguishes numericPairs b2576) = true := by
  rw [show mixedCheck b2576 = true from (numericMixedCheck_eq b2576).symm.trans (by decide +kernel : numericMixedCheck b2576 = true), Bool.true_or]

private theorem pass2576 : (mixedCheck b2576 || distinguishes numericPairs b2576 || distinguishes (singletonReturnSignature [32]) b2576) = true := by
  rw [baseline2576, Bool.true_or]

def b2577 : Bucket := ([2751, 375, 1222], [[10, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2577 : b2577.2.all (fun w => decide (numericShortKey w = b2577.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2577 : (mixedCheck b2577 || distinguishes numericPairs b2577) = true := by
  rw [show mixedCheck b2577 = true from (numericMixedCheck_eq b2577).symm.trans (by decide +kernel : numericMixedCheck b2577 = true), Bool.true_or]

private theorem pass2577 : (mixedCheck b2577 || distinguishes numericPairs b2577 || distinguishes (singletonReturnSignature [32]) b2577) = true := by
  rw [baseline2577, Bool.true_or]

def b2578 : Bucket := ([2752, 316, 919], [[7, 7, 6, 6, 5, 4, 2]])

private theorem hs2578 : b2578.2.all (fun w => decide (numericShortKey w = b2578.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2578 : (mixedCheck b2578 || distinguishes numericPairs b2578) = true := by
  rw [show mixedCheck b2578 = true from (numericMixedCheck_eq b2578).symm.trans (by decide +kernel : numericMixedCheck b2578 = true), Bool.true_or]

private theorem pass2578 : (mixedCheck b2578 || distinguishes numericPairs b2578 || distinguishes (singletonReturnSignature [32]) b2578) = true := by
  rw [baseline2578, Bool.true_or]

def b2579 : Bucket := ([2752, 357, 1089], [[7, 5, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2579 : b2579.2.all (fun w => decide (numericShortKey w = b2579.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2579 : (mixedCheck b2579 || distinguishes numericPairs b2579) = true := by
  rw [show mixedCheck b2579 = true from (numericMixedCheck_eq b2579).symm.trans (by decide +kernel : numericMixedCheck b2579 = true), Bool.true_or]

private theorem pass2579 : (mixedCheck b2579 || distinguishes numericPairs b2579 || distinguishes (singletonReturnSignature [32]) b2579) = true := by
  rw [baseline2579, Bool.true_or]

def b2580 : Bucket := ([2752, 394, 1293], [[14, 7, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2580 : b2580.2.all (fun w => decide (numericShortKey w = b2580.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2580 : (mixedCheck b2580 || distinguishes numericPairs b2580) = true := by
  rw [show mixedCheck b2580 = true from (numericMixedCheck_eq b2580).symm.trans (by decide +kernel : numericMixedCheck b2580 = true), Bool.true_or]

private theorem pass2580 : (mixedCheck b2580 || distinguishes numericPairs b2580 || distinguishes (singletonReturnSignature [32]) b2580) = true := by
  rw [baseline2580, Bool.true_or]

def b2581 : Bucket := ([2753, 332, 1027], [[6, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs2581 : b2581.2.all (fun w => decide (numericShortKey w = b2581.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2581 : (mixedCheck b2581 || distinguishes numericPairs b2581) = true := by
  rw [show mixedCheck b2581 = true from (numericMixedCheck_eq b2581).symm.trans (by decide +kernel : numericMixedCheck b2581 = true), Bool.true_or]

private theorem pass2581 : (mixedCheck b2581 || distinguishes numericPairs b2581 || distinguishes (singletonReturnSignature [32]) b2581) = true := by
  rw [baseline2581, Bool.true_or]

def b2582 : Bucket := ([2753, 350, 1064], [[7, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2582 : b2582.2.all (fun w => decide (numericShortKey w = b2582.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2582 : (mixedCheck b2582 || distinguishes numericPairs b2582) = true := by
  rw [show mixedCheck b2582 = true from (numericMixedCheck_eq b2582).symm.trans (by decide +kernel : numericMixedCheck b2582 = true), Bool.true_or]

private theorem pass2582 : (mixedCheck b2582 || distinguishes numericPairs b2582 || distinguishes (singletonReturnSignature [32]) b2582) = true := by
  rw [baseline2582, Bool.true_or]

def b2583 : Bucket := ([2754, 346, 1090], [[5, 5, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2583 : b2583.2.all (fun w => decide (numericShortKey w = b2583.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2583 : (mixedCheck b2583 || distinguishes numericPairs b2583) = true := by
  rw [show mixedCheck b2583 = true from (numericMixedCheck_eq b2583).symm.trans (by decide +kernel : numericMixedCheck b2583 = true), Bool.true_or]

private theorem pass2583 : (mixedCheck b2583 || distinguishes numericPairs b2583 || distinguishes (singletonReturnSignature [32]) b2583) = true := by
  rw [baseline2583, Bool.true_or]

def b2584 : Bucket := ([2754, 366, 1216], [[8, 6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2584 : b2584.2.all (fun w => decide (numericShortKey w = b2584.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2584 : (mixedCheck b2584 || distinguishes numericPairs b2584) = true := by
  rw [show mixedCheck b2584 = true from (numericMixedCheck_eq b2584).symm.trans (by decide +kernel : numericMixedCheck b2584 = true), Bool.true_or]

private theorem pass2584 : (mixedCheck b2584 || distinguishes numericPairs b2584 || distinguishes (singletonReturnSignature [32]) b2584) = true := by
  rw [baseline2584, Bool.true_or]

def b2585 : Bucket := ([2755, 371, 1221], [[9, 5, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2585 : b2585.2.all (fun w => decide (numericShortKey w = b2585.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2585 : (mixedCheck b2585 || distinguishes numericPairs b2585) = true := by
  rw [show mixedCheck b2585 = true from (numericMixedCheck_eq b2585).symm.trans (by decide +kernel : numericMixedCheck b2585 = true), Bool.true_or]

private theorem pass2585 : (mixedCheck b2585 || distinguishes numericPairs b2585 || distinguishes (singletonReturnSignature [32]) b2585) = true := by
  rw [baseline2585, Bool.true_or]

def b2586 : Bucket := ([2756, 319, 918], [[6, 5, 5, 5, 5, 3, 3, 3, 2]])

private theorem hs2586 : b2586.2.all (fun w => decide (numericShortKey w = b2586.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2586 : (mixedCheck b2586 || distinguishes numericPairs b2586) = true := by
  rw [show mixedCheck b2586 = true from (numericMixedCheck_eq b2586).symm.trans (by decide +kernel : numericMixedCheck b2586 = true), Bool.true_or]

private theorem pass2586 : (mixedCheck b2586 || distinguishes numericPairs b2586 || distinguishes (singletonReturnSignature [32]) b2586) = true := by
  rw [baseline2586, Bool.true_or]

def b2587 : Bucket := ([2758, 320, 980], [[7, 4, 3, 3, 3, 3, 3, 3, 3, 3, 1, 1]])

private theorem hs2587 : b2587.2.all (fun w => decide (numericShortKey w = b2587.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2587 : (mixedCheck b2587 || distinguishes numericPairs b2587) = true := by
  rw [show mixedCheck b2587 = true from (numericMixedCheck_eq b2587).symm.trans (by decide +kernel : numericMixedCheck b2587 = true), Bool.true_or]

private theorem pass2587 : (mixedCheck b2587 || distinguishes numericPairs b2587 || distinguishes (singletonReturnSignature [32]) b2587) = true := by
  rw [baseline2587, Bool.true_or]

def b2588 : Bucket := ([2758, 335, 1008], [[5, 4, 4, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2588 : b2588.2.all (fun w => decide (numericShortKey w = b2588.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2588 : (mixedCheck b2588 || distinguishes numericPairs b2588) = true := by
  rw [show mixedCheck b2588 = true from (numericMixedCheck_eq b2588).symm.trans (by decide +kernel : numericMixedCheck b2588 = true), Bool.true_or]

private theorem pass2588 : (mixedCheck b2588 || distinguishes numericPairs b2588 || distinguishes (singletonReturnSignature [32]) b2588) = true := by
  rw [baseline2588, Bool.true_or]

def b2589 : Bucket := ([2758, 347, 1048], [[5, 4, 4, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2589 : b2589.2.all (fun w => decide (numericShortKey w = b2589.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2589 : (mixedCheck b2589 || distinguishes numericPairs b2589) = true := by
  rw [show mixedCheck b2589 = true from (numericMixedCheck_eq b2589).symm.trans (by decide +kernel : numericMixedCheck b2589 = true), Bool.true_or]

private theorem pass2589 : (mixedCheck b2589 || distinguishes numericPairs b2589 || distinguishes (singletonReturnSignature [32]) b2589) = true := by
  rw [baseline2589, Bool.true_or]

def b2590 : Bucket := ([2758, 390, 1340], [[12, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2590 : b2590.2.all (fun w => decide (numericShortKey w = b2590.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2590 : (mixedCheck b2590 || distinguishes numericPairs b2590) = true := by
  rw [show mixedCheck b2590 = true from (numericMixedCheck_eq b2590).symm.trans (by decide +kernel : numericMixedCheck b2590 = true), Bool.true_or]

private theorem pass2590 : (mixedCheck b2590 || distinguishes numericPairs b2590 || distinguishes (singletonReturnSignature [32]) b2590) = true := by
  rw [baseline2590, Bool.true_or]

def b2591 : Bucket := ([2759, 319, 930], [[7, 7, 6, 5, 5, 4, 3], [7, 7, 7, 6, 5, 3, 2]])

private theorem hs2591 : b2591.2.all (fun w => decide (numericShortKey w = b2591.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2591 : (mixedCheck b2591 || distinguishes numericPairs b2591) = true := by
  rw [show mixedCheck b2591 = true from (numericMixedCheck_eq b2591).symm.trans (by decide +kernel : numericMixedCheck b2591 = true), Bool.true_or]

private theorem pass2591 : (mixedCheck b2591 || distinguishes numericPairs b2591 || distinguishes (singletonReturnSignature [32]) b2591) = true := by
  rw [baseline2591, Bool.true_or]

def b2592 : Bucket := ([2759, 377, 1117], [[9, 9, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2592 : b2592.2.all (fun w => decide (numericShortKey w = b2592.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2592 : (mixedCheck b2592 || distinguishes numericPairs b2592) = true := by
  rw [show mixedCheck b2592 = true from (numericMixedCheck_eq b2592).symm.trans (by decide +kernel : numericMixedCheck b2592 = true), Bool.true_or]

private theorem pass2592 : (mixedCheck b2592 || distinguishes numericPairs b2592 || distinguishes (singletonReturnSignature [32]) b2592) = true := by
  rw [baseline2592, Bool.true_or]

def b2593 : Bucket := ([2759, 392, 1279], [[14, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2593 : b2593.2.all (fun w => decide (numericShortKey w = b2593.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2593 : (mixedCheck b2593 || distinguishes numericPairs b2593) = true := by
  rw [show mixedCheck b2593 = true from (numericMixedCheck_eq b2593).symm.trans (by decide +kernel : numericMixedCheck b2593 = true), Bool.true_or]

private theorem pass2593 : (mixedCheck b2593 || distinguishes numericPairs b2593 || distinguishes (singletonReturnSignature [32]) b2593) = true := by
  rw [baseline2593, Bool.true_or]

def b2594 : Bucket := ([2760, 322, 972], [[6, 4, 4, 4, 4, 4, 4, 3, 1, 1, 1, 1]])

private theorem hs2594 : b2594.2.all (fun w => decide (numericShortKey w = b2594.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2594 : (mixedCheck b2594 || distinguishes numericPairs b2594) = true := by
  rw [show mixedCheck b2594 = true from (numericMixedCheck_eq b2594).symm.trans (by decide +kernel : numericMixedCheck b2594 = true), Bool.true_or]

private theorem pass2594 : (mixedCheck b2594 || distinguishes numericPairs b2594 || distinguishes (singletonReturnSignature [32]) b2594) = true := by
  rw [baseline2594, Bool.true_or]

def b2595 : Bucket := ([2760, 328, 1006], [[7, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs2595 : b2595.2.all (fun w => decide (numericShortKey w = b2595.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2595 : (mixedCheck b2595 || distinguishes numericPairs b2595) = true := by
  rw [show mixedCheck b2595 = true from (numericMixedCheck_eq b2595).symm.trans (by decide +kernel : numericMixedCheck b2595 = true), Bool.true_or]

private theorem pass2595 : (mixedCheck b2595 || distinguishes numericPairs b2595 || distinguishes (singletonReturnSignature [32]) b2595) = true := by
  rw [baseline2595, Bool.true_or]

def b2596 : Bucket := ([2760, 329, 986], [[5, 5, 5, 4, 4, 4, 3, 2, 2, 2, 1]])

private theorem hs2596 : b2596.2.all (fun w => decide (numericShortKey w = b2596.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2596 : (mixedCheck b2596 || distinguishes numericPairs b2596) = true := by
  rw [show mixedCheck b2596 = true from (numericMixedCheck_eq b2596).symm.trans (by decide +kernel : numericMixedCheck b2596 = true), Bool.true_or]

private theorem pass2596 : (mixedCheck b2596 || distinguishes numericPairs b2596 || distinguishes (singletonReturnSignature [32]) b2596) = true := by
  rw [baseline2596, Bool.true_or]

def b2597 : Bucket := ([2760, 382, 1262], [[11, 8, 7, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2597 : b2597.2.all (fun w => decide (numericShortKey w = b2597.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2597 : (mixedCheck b2597 || distinguishes numericPairs b2597) = true := by
  rw [show mixedCheck b2597 = true from (numericMixedCheck_eq b2597).symm.trans (by decide +kernel : numericMixedCheck b2597 = true), Bool.true_or]

private theorem pass2597 : (mixedCheck b2597 || distinguishes numericPairs b2597 || distinguishes (singletonReturnSignature [32]) b2597) = true := by
  rw [baseline2597, Bool.true_or]

def b2598 : Bucket := ([2760, 390, 1276], [[13, 9, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2598 : b2598.2.all (fun w => decide (numericShortKey w = b2598.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2598 : (mixedCheck b2598 || distinguishes numericPairs b2598) = true := by
  rw [show mixedCheck b2598 = true from (numericMixedCheck_eq b2598).symm.trans (by decide +kernel : numericMixedCheck b2598 = true), Bool.true_or]

private theorem pass2598 : (mixedCheck b2598 || distinguishes numericPairs b2598 || distinguishes (singletonReturnSignature [32]) b2598) = true := by
  rw [baseline2598, Bool.true_or]

def b2599 : Bucket := ([2761, 353, 1078], [[5, 5, 4, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2599 : b2599.2.all (fun w => decide (numericShortKey w = b2599.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2599 : (mixedCheck b2599 || distinguishes numericPairs b2599) = true := by
  rw [show mixedCheck b2599 = true from (numericMixedCheck_eq b2599).symm.trans (by decide +kernel : numericMixedCheck b2599 = true), Bool.true_or]

private theorem pass2599 : (mixedCheck b2599 || distinguishes numericPairs b2599 || distinguishes (singletonReturnSignature [32]) b2599) = true := by
  rw [baseline2599, Bool.true_or]

def b2600 : Bucket := ([2761, 394, 1279], [[15, 6, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2600 : b2600.2.all (fun w => decide (numericShortKey w = b2600.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2600 : (mixedCheck b2600 || distinguishes numericPairs b2600) = true := by
  rw [show mixedCheck b2600 = true from (numericMixedCheck_eq b2600).symm.trans (by decide +kernel : numericMixedCheck b2600 = true), Bool.true_or]

private theorem pass2600 : (mixedCheck b2600 || distinguishes numericPairs b2600 || distinguishes (singletonReturnSignature [32]) b2600) = true := by
  rw [baseline2600, Bool.true_or]

def b2601 : Bucket := ([2762, 369, 1200], [[11, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs2601 : b2601.2.all (fun w => decide (numericShortKey w = b2601.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2601 : (mixedCheck b2601 || distinguishes numericPairs b2601) = true := by
  rw [show mixedCheck b2601 = true from (numericMixedCheck_eq b2601).symm.trans (by decide +kernel : numericMixedCheck b2601 = true), Bool.true_or]

private theorem pass2601 : (mixedCheck b2601 || distinguishes numericPairs b2601 || distinguishes (singletonReturnSignature [32]) b2601) = true := by
  rw [baseline2601, Bool.true_or]

def b2602 : Bucket := ([2763, 374, 1259], [[10, 4, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2602 : b2602.2.all (fun w => decide (numericShortKey w = b2602.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2602 : (mixedCheck b2602 || distinguishes numericPairs b2602) = true := by
  rw [show mixedCheck b2602 = true from (numericMixedCheck_eq b2602).symm.trans (by decide +kernel : numericMixedCheck b2602 = true), Bool.true_or]

private theorem pass2602 : (mixedCheck b2602 || distinguishes numericPairs b2602 || distinguishes (singletonReturnSignature [32]) b2602) = true := by
  rw [baseline2602, Bool.true_or]

def b2603 : Bucket := ([2764, 386, 1295], [[12, 7, 7, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2603 : b2603.2.all (fun w => decide (numericShortKey w = b2603.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2603 : (mixedCheck b2603 || distinguishes numericPairs b2603) = true := by
  rw [show mixedCheck b2603 = true from (numericMixedCheck_eq b2603).symm.trans (by decide +kernel : numericMixedCheck b2603 = true), Bool.true_or]

private theorem pass2603 : (mixedCheck b2603 || distinguishes numericPairs b2603 || distinguishes (singletonReturnSignature [32]) b2603) = true := by
  rw [baseline2603, Bool.true_or]

def b2604 : Bucket := ([2765, 342, 1064], [[5, 5, 4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs2604 : b2604.2.all (fun w => decide (numericShortKey w = b2604.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2604 : (mixedCheck b2604 || distinguishes numericPairs b2604) = true := by
  rw [show mixedCheck b2604 = true from (numericMixedCheck_eq b2604).symm.trans (by decide +kernel : numericMixedCheck b2604 = true), Bool.true_or]

private theorem pass2604 : (mixedCheck b2604 || distinguishes numericPairs b2604 || distinguishes (singletonReturnSignature [32]) b2604) = true := by
  rw [baseline2604, Bool.true_or]

def b2605 : Bucket := ([2765, 347, 1085], [[8, 8, 8, 6, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2605 : b2605.2.all (fun w => decide (numericShortKey w = b2605.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2605 : (mixedCheck b2605 || distinguishes numericPairs b2605) = true := by
  rw [show mixedCheck b2605 = true from (numericMixedCheck_eq b2605).symm.trans (by decide +kernel : numericMixedCheck b2605 = true), Bool.true_or]

private theorem pass2605 : (mixedCheck b2605 || distinguishes numericPairs b2605 || distinguishes (singletonReturnSignature [32]) b2605) = true := by
  rw [baseline2605, Bool.true_or]

def b2606 : Bucket := ([2765, 381, 1221], [[10, 7, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2606 : b2606.2.all (fun w => decide (numericShortKey w = b2606.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2606 : (mixedCheck b2606 || distinguishes numericPairs b2606) = true := by
  rw [show mixedCheck b2606 = true from (numericMixedCheck_eq b2606).symm.trans (by decide +kernel : numericMixedCheck b2606 = true), Bool.true_or]

private theorem pass2606 : (mixedCheck b2606 || distinguishes numericPairs b2606 || distinguishes (singletonReturnSignature [32]) b2606) = true := by
  rw [baseline2606, Bool.true_or]

def b2607 : Bucket := ([2765, 386, 1276], [[11, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2607 : b2607.2.all (fun w => decide (numericShortKey w = b2607.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2607 : (mixedCheck b2607 || distinguishes numericPairs b2607) = true := by
  rw [show mixedCheck b2607 = true from (numericMixedCheck_eq b2607).symm.trans (by decide +kernel : numericMixedCheck b2607 = true), Bool.true_or]

private theorem pass2607 : (mixedCheck b2607 || distinguishes numericPairs b2607 || distinguishes (singletonReturnSignature [32]) b2607) = true := by
  rw [baseline2607, Bool.true_or]

def b2608 : Bucket := ([2766, 335, 1013], [[6, 4, 4, 4, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2608 : b2608.2.all (fun w => decide (numericShortKey w = b2608.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2608 : (mixedCheck b2608 || distinguishes numericPairs b2608) = true := by
  rw [show mixedCheck b2608 = true from (numericMixedCheck_eq b2608).symm.trans (by decide +kernel : numericMixedCheck b2608 = true), Bool.true_or]

private theorem pass2608 : (mixedCheck b2608 || distinguishes numericPairs b2608 || distinguishes (singletonReturnSignature [32]) b2608) = true := by
  rw [baseline2608, Bool.true_or]

def b2609 : Bucket := ([2766, 349, 1093], [[5, 5, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2609 : b2609.2.all (fun w => decide (numericShortKey w = b2609.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2609 : (mixedCheck b2609 || distinguishes numericPairs b2609) = true := by
  rw [show mixedCheck b2609 = true from (numericMixedCheck_eq b2609).symm.trans (by decide +kernel : numericMixedCheck b2609 = true), Bool.true_or]

private theorem pass2609 : (mixedCheck b2609 || distinguishes numericPairs b2609 || distinguishes (singletonReturnSignature [32]) b2609) = true := by
  rw [baseline2609, Bool.true_or]

def b2610 : Bucket := ([2766, 351, 1061], [[5, 4, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2610 : b2610.2.all (fun w => decide (numericShortKey w = b2610.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2610 : (mixedCheck b2610 || distinguishes numericPairs b2610) = true := by
  rw [show mixedCheck b2610 = true from (numericMixedCheck_eq b2610).symm.trans (by decide +kernel : numericMixedCheck b2610 = true), Bool.true_or]

private theorem pass2610 : (mixedCheck b2610 || distinguishes numericPairs b2610 || distinguishes (singletonReturnSignature [32]) b2610) = true := by
  rw [baseline2610, Bool.true_or]

def b2611 : Bucket := ([2767, 361, 1067], [[6, 6, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2611 : b2611.2.all (fun w => decide (numericShortKey w = b2611.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2611 : (mixedCheck b2611 || distinguishes numericPairs b2611) = true := by
  rw [show mixedCheck b2611 = true from (numericMixedCheck_eq b2611).symm.trans (by decide +kernel : numericMixedCheck b2611 = true), Bool.true_or]

private theorem pass2611 : (mixedCheck b2611 || distinguishes numericPairs b2611 || distinguishes (singletonReturnSignature [32]) b2611) = true := by
  rw [baseline2611, Bool.true_or]

def b2612 : Bucket := ([2767, 364, 1195], [[9, 6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs2612 : b2612.2.all (fun w => decide (numericShortKey w = b2612.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2612 : (mixedCheck b2612 || distinguishes numericPairs b2612) = true := by
  rw [show mixedCheck b2612 = true from (numericMixedCheck_eq b2612).symm.trans (by decide +kernel : numericMixedCheck b2612 = true), Bool.true_or]

private theorem pass2612 : (mixedCheck b2612 || distinguishes numericPairs b2612 || distinguishes (singletonReturnSignature [32]) b2612) = true := by
  rw [baseline2612, Bool.true_or]

def b2613 : Bucket := ([2767, 385, 1304], [[11, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2613 : b2613.2.all (fun w => decide (numericShortKey w = b2613.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2613 : (mixedCheck b2613 || distinguishes numericPairs b2613) = true := by
  rw [show mixedCheck b2613 = true from (numericMixedCheck_eq b2613).symm.trans (by decide +kernel : numericMixedCheck b2613 = true), Bool.true_or]

private theorem pass2613 : (mixedCheck b2613 || distinguishes numericPairs b2613 || distinguishes (singletonReturnSignature [32]) b2613) = true := by
  rw [baseline2613, Bool.true_or]

def b2614 : Bucket := ([2768, 389, 1277], [[11, 7, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2614 : b2614.2.all (fun w => decide (numericShortKey w = b2614.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2614 : (mixedCheck b2614 || distinguishes numericPairs b2614) = true := by
  rw [show mixedCheck b2614 = true from (numericMixedCheck_eq b2614).symm.trans (by decide +kernel : numericMixedCheck b2614 = true), Bool.true_or]

private theorem pass2614 : (mixedCheck b2614 || distinguishes numericPairs b2614 || distinguishes (singletonReturnSignature [32]) b2614) = true := by
  rw [baseline2614, Bool.true_or]

def b2615 : Bucket := ([2769, 344, 1061], [[5, 5, 5, 4, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2615 : b2615.2.all (fun w => decide (numericShortKey w = b2615.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2615 : (mixedCheck b2615 || distinguishes numericPairs b2615) = true := by
  rw [show mixedCheck b2615 = true from (numericMixedCheck_eq b2615).symm.trans (by decide +kernel : numericMixedCheck b2615 = true), Bool.true_or]

private theorem pass2615 : (mixedCheck b2615 || distinguishes numericPairs b2615 || distinguishes (singletonReturnSignature [32]) b2615) = true := by
  rw [baseline2615, Bool.true_or]

def b2616 : Bucket := ([2769, 356, 1099], [[5, 5, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2616 : b2616.2.all (fun w => decide (numericShortKey w = b2616.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2616 : (mixedCheck b2616 || distinguishes numericPairs b2616) = true := by
  rw [show mixedCheck b2616 = true from (numericMixedCheck_eq b2616).symm.trans (by decide +kernel : numericMixedCheck b2616 = true), Bool.true_or]

private theorem pass2616 : (mixedCheck b2616 || distinguishes numericPairs b2616 || distinguishes (singletonReturnSignature [32]) b2616) = true := by
  rw [baseline2616, Bool.true_or]

def b2617 : Bucket := ([2769, 373, 1111], [[8, 8, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2617 : b2617.2.all (fun w => decide (numericShortKey w = b2617.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2617 : (mixedCheck b2617 || distinguishes numericPairs b2617) = true := by
  rw [show mixedCheck b2617 = true from (numericMixedCheck_eq b2617).symm.trans (by decide +kernel : numericMixedCheck b2617 = true), Bool.true_or]

private theorem pass2617 : (mixedCheck b2617 || distinguishes numericPairs b2617 || distinguishes (singletonReturnSignature [32]) b2617) = true := by
  rw [baseline2617, Bool.true_or]

def b2618 : Bucket := ([2770, 325, 981], [[5, 5, 4, 4, 4, 3, 3, 3, 3, 1, 1, 1]])

private theorem hs2618 : b2618.2.all (fun w => decide (numericShortKey w = b2618.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2618 : (mixedCheck b2618 || distinguishes numericPairs b2618) = true := by
  rw [show mixedCheck b2618 = true from (numericMixedCheck_eq b2618).symm.trans (by decide +kernel : numericMixedCheck b2618 = true), Bool.true_or]

private theorem pass2618 : (mixedCheck b2618 || distinguishes numericPairs b2618 || distinguishes (singletonReturnSignature [32]) b2618) = true := by
  rw [baseline2618, Bool.true_or]

def b2619 : Bucket := ([2770, 362, 1210], [[8, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2619 : b2619.2.all (fun w => decide (numericShortKey w = b2619.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2619 : (mixedCheck b2619 || distinguishes numericPairs b2619) = true := by
  rw [show mixedCheck b2619 = true from (numericMixedCheck_eq b2619).symm.trans (by decide +kernel : numericMixedCheck b2619 = true), Bool.true_or]

private theorem pass2619 : (mixedCheck b2619 || distinguishes numericPairs b2619 || distinguishes (singletonReturnSignature [32]) b2619) = true := by
  rw [baseline2619, Bool.true_or]

def b2620 : Bucket := ([2770, 365, 1145], [[9, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2620 : b2620.2.all (fun w => decide (numericShortKey w = b2620.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2620 : (mixedCheck b2620 || distinguishes numericPairs b2620) = true := by
  rw [show mixedCheck b2620 = true from (numericMixedCheck_eq b2620).symm.trans (by decide +kernel : numericMixedCheck b2620 = true), Bool.true_or]

private theorem pass2620 : (mixedCheck b2620 || distinguishes numericPairs b2620 || distinguishes (singletonReturnSignature [32]) b2620) = true := by
  rw [baseline2620, Bool.true_or]

def b2621 : Bucket := ([2770, 378, 1254], [[11, 9, 7, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2621 : b2621.2.all (fun w => decide (numericShortKey w = b2621.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2621 : (mixedCheck b2621 || distinguishes numericPairs b2621) = true := by
  rw [show mixedCheck b2621 = true from (numericMixedCheck_eq b2621).symm.trans (by decide +kernel : numericMixedCheck b2621 = true), Bool.true_or]

private theorem pass2621 : (mixedCheck b2621 || distinguishes numericPairs b2621 || distinguishes (singletonReturnSignature [32]) b2621) = true := by
  rw [baseline2621, Bool.true_or]

def b2622 : Bucket := ([2771, 361, 1091], [[6, 6, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2622 : b2622.2.all (fun w => decide (numericShortKey w = b2622.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2622 : (mixedCheck b2622 || distinguishes numericPairs b2622) = true := by
  rw [show mixedCheck b2622 = true from (numericMixedCheck_eq b2622).symm.trans (by decide +kernel : numericMixedCheck b2622 = true), Bool.true_or]

private theorem pass2622 : (mixedCheck b2622 || distinguishes numericPairs b2622 || distinguishes (singletonReturnSignature [32]) b2622) = true := by
  rw [baseline2622, Bool.true_or]

def b2623 : Bucket := ([2772, 341, 1028], [[5, 4, 4, 4, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2623 : b2623.2.all (fun w => decide (numericShortKey w = b2623.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2623 : (mixedCheck b2623 || distinguishes numericPairs b2623) = true := by
  rw [show mixedCheck b2623 = true from (numericMixedCheck_eq b2623).symm.trans (by decide +kernel : numericMixedCheck b2623 = true), Bool.true_or]

private theorem pass2623 : (mixedCheck b2623 || distinguishes numericPairs b2623 || distinguishes (singletonReturnSignature [32]) b2623) = true := by
  rw [baseline2623, Bool.true_or]

def b2624 : Bucket := ([2772, 361, 1067], [[6, 5, 5, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2624 : b2624.2.all (fun w => decide (numericShortKey w = b2624.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2624 : (mixedCheck b2624 || distinguishes numericPairs b2624) = true := by
  rw [show mixedCheck b2624 = true from (numericMixedCheck_eq b2624).symm.trans (by decide +kernel : numericMixedCheck b2624 = true), Bool.true_or]

private theorem pass2624 : (mixedCheck b2624 || distinguishes numericPairs b2624 || distinguishes (singletonReturnSignature [32]) b2624) = true := by
  rw [baseline2624, Bool.true_or]

def b2625 : Bucket := ([2772, 379, 1255], [[11, 10, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2625 : b2625.2.all (fun w => decide (numericShortKey w = b2625.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2625 : (mixedCheck b2625 || distinguishes numericPairs b2625) = true := by
  rw [show mixedCheck b2625 = true from (numericMixedCheck_eq b2625).symm.trans (by decide +kernel : numericMixedCheck b2625 = true), Bool.true_or]

private theorem pass2625 : (mixedCheck b2625 || distinguishes numericPairs b2625 || distinguishes (singletonReturnSignature [32]) b2625) = true := by
  rw [baseline2625, Bool.true_or]

def b2626 : Bucket := ([2772, 394, 1350], [[14, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], [14, 6, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2626 : b2626.2.all (fun w => decide (numericShortKey w = b2626.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2626 : (mixedCheck b2626 || distinguishes numericPairs b2626) = true := by
  rw [show mixedCheck b2626 = true from (numericMixedCheck_eq b2626).symm.trans (by decide +kernel : numericMixedCheck b2626 = true), Bool.true_or]

private theorem pass2626 : (mixedCheck b2626 || distinguishes numericPairs b2626 || distinguishes (singletonReturnSignature [32]) b2626) = true := by
  rw [baseline2626, Bool.true_or]

def b2627 : Bucket := ([2773, 352, 1064], [[6, 5, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2627 : b2627.2.all (fun w => decide (numericShortKey w = b2627.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2627 : (mixedCheck b2627 || distinguishes numericPairs b2627) = true := by
  rw [show mixedCheck b2627 = true from (numericMixedCheck_eq b2627).symm.trans (by decide +kernel : numericMixedCheck b2627 = true), Bool.true_or]

private theorem pass2627 : (mixedCheck b2627 || distinguishes numericPairs b2627 || distinguishes (singletonReturnSignature [32]) b2627) = true := by
  rw [baseline2627, Bool.true_or]

def b2628 : Bucket := ([2773, 370, 1195], [[11, 6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs2628 : b2628.2.all (fun w => decide (numericShortKey w = b2628.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2628 : (mixedCheck b2628 || distinguishes numericPairs b2628) = true := by
  rw [show mixedCheck b2628 = true from (numericMixedCheck_eq b2628).symm.trans (by decide +kernel : numericMixedCheck b2628 = true), Bool.true_or]

private theorem pass2628 : (mixedCheck b2628 || distinguishes numericPairs b2628 || distinguishes (singletonReturnSignature [32]) b2628) = true := by
  rw [baseline2628, Bool.true_or]

def b2629 : Bucket := ([2773, 376, 1267], [[10, 4, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2629 : b2629.2.all (fun w => decide (numericShortKey w = b2629.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2629 : (mixedCheck b2629 || distinguishes numericPairs b2629) = true := by
  rw [show mixedCheck b2629 = true from (numericMixedCheck_eq b2629).symm.trans (by decide +kernel : numericMixedCheck b2629 = true), Bool.true_or]

private theorem pass2629 : (mixedCheck b2629 || distinguishes numericPairs b2629 || distinguishes (singletonReturnSignature [32]) b2629) = true := by
  rw [baseline2629, Bool.true_or]

def b2630 : Bucket := ([2774, 353, 1071], [[5, 5, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2630 : b2630.2.all (fun w => decide (numericShortKey w = b2630.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2630 : (mixedCheck b2630 || distinguishes numericPairs b2630) = true := by
  rw [show mixedCheck b2630 = true from (numericMixedCheck_eq b2630).symm.trans (by decide +kernel : numericMixedCheck b2630 = true), Bool.true_or]

private theorem pass2630 : (mixedCheck b2630 || distinguishes numericPairs b2630 || distinguishes (singletonReturnSignature [32]) b2630) = true := by
  rw [baseline2630, Bool.true_or]

def b2631 : Bucket := ([2775, 306, 882], [[7, 6, 6, 6, 6, 4, 1, 1]])

private theorem hs2631 : b2631.2.all (fun w => decide (numericShortKey w = b2631.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2631 : (mixedCheck b2631 || distinguishes numericPairs b2631) = true := by
  rw [show mixedCheck b2631 = true from (numericMixedCheck_eq b2631).symm.trans (by decide +kernel : numericMixedCheck b2631 = true), Bool.true_or]

private theorem pass2631 : (mixedCheck b2631 || distinguishes numericPairs b2631 || distinguishes (singletonReturnSignature [32]) b2631) = true := by
  rw [baseline2631, Bool.true_or]

def b2632 : Bucket := ([2775, 311, 911], [[6, 6, 5, 5, 5, 5, 3, 1, 1]])

private theorem hs2632 : b2632.2.all (fun w => decide (numericShortKey w = b2632.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2632 : (mixedCheck b2632 || distinguishes numericPairs b2632) = true := by
  rw [show mixedCheck b2632 = true from (numericMixedCheck_eq b2632).symm.trans (by decide +kernel : numericMixedCheck b2632 = true), Bool.true_or]

private theorem pass2632 : (mixedCheck b2632 || distinguishes numericPairs b2632 || distinguishes (singletonReturnSignature [32]) b2632) = true := by
  rw [baseline2632, Bool.true_or]

def b2633 : Bucket := ([2775, 356, 1076], [[6, 4, 4, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2633 : b2633.2.all (fun w => decide (numericShortKey w = b2633.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2633 : (mixedCheck b2633 || distinguishes numericPairs b2633) = true := by
  rw [show mixedCheck b2633 = true from (numericMixedCheck_eq b2633).symm.trans (by decide +kernel : numericMixedCheck b2633 = true), Bool.true_or]

private theorem pass2633 : (mixedCheck b2633 || distinguishes numericPairs b2633 || distinguishes (singletonReturnSignature [32]) b2633) = true := by
  rw [baseline2633, Bool.true_or]

def b2634 : Bucket := ([2775, 371, 1141], [[9, 5, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2634 : b2634.2.all (fun w => decide (numericShortKey w = b2634.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2634 : (mixedCheck b2634 || distinguishes numericPairs b2634) = true := by
  rw [show mixedCheck b2634 = true from (numericMixedCheck_eq b2634).symm.trans (by decide +kernel : numericMixedCheck b2634 = true), Bool.true_or]

private theorem pass2634 : (mixedCheck b2634 || distinguishes numericPairs b2634 || distinguishes (singletonReturnSignature [32]) b2634) = true := by
  rw [baseline2634, Bool.true_or]

def b2635 : Bucket := ([2775, 386, 1259], [[13, 10, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2635 : b2635.2.all (fun w => decide (numericShortKey w = b2635.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2635 : (mixedCheck b2635 || distinguishes numericPairs b2635) = true := by
  rw [show mixedCheck b2635 = true from (numericMixedCheck_eq b2635).symm.trans (by decide +kernel : numericMixedCheck b2635 = true), Bool.true_or]

private theorem pass2635 : (mixedCheck b2635 || distinguishes numericPairs b2635 || distinguishes (singletonReturnSignature [32]) b2635) = true := by
  rw [baseline2635, Bool.true_or]

def b2636 : Bucket := ([2776, 306, 883], [[7, 6, 6, 6, 5, 5, 1, 1]])

private theorem hs2636 : b2636.2.all (fun w => decide (numericShortKey w = b2636.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2636 : (mixedCheck b2636 || distinguishes numericPairs b2636) = true := by
  rw [show mixedCheck b2636 = true from (numericMixedCheck_eq b2636).symm.trans (by decide +kernel : numericMixedCheck b2636 = true), Bool.true_or]

private theorem pass2636 : (mixedCheck b2636 || distinguishes numericPairs b2636 || distinguishes (singletonReturnSignature [32]) b2636) = true := by
  rw [baseline2636, Bool.true_or]

def b2637 : Bucket := ([2776, 330, 989], [[5, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2]])

private theorem hs2637 : b2637.2.all (fun w => decide (numericShortKey w = b2637.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2637 : (mixedCheck b2637 || distinguishes numericPairs b2637) = true := by
  rw [show mixedCheck b2637 = true from (numericMixedCheck_eq b2637).symm.trans (by decide +kernel : numericMixedCheck b2637 = true), Bool.true_or]

private theorem pass2637 : (mixedCheck b2637 || distinguishes numericPairs b2637 || distinguishes (singletonReturnSignature [32]) b2637) = true := by
  rw [baseline2637, Bool.true_or]

def b2638 : Bucket := ([2776, 358, 1094], [[5, 5, 5, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2638 : b2638.2.all (fun w => decide (numericShortKey w = b2638.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2638 : (mixedCheck b2638 || distinguishes numericPairs b2638) = true := by
  rw [show mixedCheck b2638 = true from (numericMixedCheck_eq b2638).symm.trans (by decide +kernel : numericMixedCheck b2638 = true), Bool.true_or]

private theorem pass2638 : (mixedCheck b2638 || distinguishes numericPairs b2638 || distinguishes (singletonReturnSignature [32]) b2638) = true := by
  rw [baseline2638, Bool.true_or]

def b2639 : Bucket := ([2776, 394, 1286], [[15, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2639 : b2639.2.all (fun w => decide (numericShortKey w = b2639.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2639 : (mixedCheck b2639 || distinguishes numericPairs b2639) = true := by
  rw [show mixedCheck b2639 = true from (numericMixedCheck_eq b2639).symm.trans (by decide +kernel : numericMixedCheck b2639 = true), Bool.true_or]

private theorem pass2639 : (mixedCheck b2639 || distinguishes numericPairs b2639 || distinguishes (singletonReturnSignature [32]) b2639) = true := by
  rw [baseline2639, Bool.true_or]

def b2640 : Bucket := ([2777, 324, 995], [[8, 4, 3, 3, 3, 3, 3, 3, 3, 3, 1]])

private theorem hs2640 : b2640.2.all (fun w => decide (numericShortKey w = b2640.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2640 : (mixedCheck b2640 || distinguishes numericPairs b2640) = true := by
  rw [show mixedCheck b2640 = true from (numericMixedCheck_eq b2640).symm.trans (by decide +kernel : numericMixedCheck b2640 = true), Bool.true_or]

private theorem pass2640 : (mixedCheck b2640 || distinguishes numericPairs b2640 || distinguishes (singletonReturnSignature [32]) b2640) = true := by
  rw [baseline2640, Bool.true_or]

def b2641 : Bucket := ([2777, 326, 970], [[6, 4, 4, 4, 4, 4, 3, 2, 2, 2, 2]])

private theorem hs2641 : b2641.2.all (fun w => decide (numericShortKey w = b2641.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2641 : (mixedCheck b2641 || distinguishes numericPairs b2641) = true := by
  rw [show mixedCheck b2641 = true from (numericMixedCheck_eq b2641).symm.trans (by decide +kernel : numericMixedCheck b2641 = true), Bool.true_or]

private theorem pass2641 : (mixedCheck b2641 || distinguishes numericPairs b2641 || distinguishes (singletonReturnSignature [32]) b2641) = true := by
  rw [baseline2641, Bool.true_or]

def b2642 : Bucket := ([2777, 331, 1011], [[5, 5, 5, 4, 4, 4, 3, 3, 1, 1, 1, 1]])

private theorem hs2642 : b2642.2.all (fun w => decide (numericShortKey w = b2642.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2642 : (mixedCheck b2642 || distinguishes numericPairs b2642) = true := by
  rw [show mixedCheck b2642 = true from (numericMixedCheck_eq b2642).symm.trans (by decide +kernel : numericMixedCheck b2642 = true), Bool.true_or]

private theorem pass2642 : (mixedCheck b2642 || distinguishes numericPairs b2642 || distinguishes (singletonReturnSignature [32]) b2642) = true := by
  rw [baseline2642, Bool.true_or]

def b2643 : Bucket := ([2777, 358, 1193], [[9, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs2643 : b2643.2.all (fun w => decide (numericShortKey w = b2643.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2643 : (mixedCheck b2643 || distinguishes numericPairs b2643) = true := by
  rw [show mixedCheck b2643 = true from (numericMixedCheck_eq b2643).symm.trans (by decide +kernel : numericMixedCheck b2643 = true), Bool.true_or]

private theorem pass2643 : (mixedCheck b2643 || distinguishes numericPairs b2643 || distinguishes (singletonReturnSignature [32]) b2643) = true := by
  rw [baseline2643, Bool.true_or]

def b2644 : Bucket := ([2777, 383, 1256], [[11, 10, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2644 : b2644.2.all (fun w => decide (numericShortKey w = b2644.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2644 : (mixedCheck b2644 || distinguishes numericPairs b2644) = true := by
  rw [show mixedCheck b2644 = true from (numericMixedCheck_eq b2644).symm.trans (by decide +kernel : numericMixedCheck b2644 = true), Bool.true_or]

private theorem pass2644 : (mixedCheck b2644 || distinguishes numericPairs b2644 || distinguishes (singletonReturnSignature [32]) b2644) = true := by
  rw [baseline2644, Bool.true_or]

def b2645 : Bucket := ([2778, 372, 1234], [[8, 6, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2645 : b2645.2.all (fun w => decide (numericShortKey w = b2645.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2645 : (mixedCheck b2645 || distinguishes numericPairs b2645) = true := by
  rw [show mixedCheck b2645 = true from (numericMixedCheck_eq b2645).symm.trans (by decide +kernel : numericMixedCheck b2645 = true), Bool.true_or]

private theorem pass2645 : (mixedCheck b2645 || distinguishes numericPairs b2645 || distinguishes (singletonReturnSignature [32]) b2645) = true := by
  rw [baseline2645, Bool.true_or]

def b2646 : Bucket := ([2779, 337, 1037], [[5, 4, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs2646 : b2646.2.all (fun w => decide (numericShortKey w = b2646.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2646 : (mixedCheck b2646 || distinguishes numericPairs b2646) = true := by
  rw [show mixedCheck b2646 = true from (numericMixedCheck_eq b2646).symm.trans (by decide +kernel : numericMixedCheck b2646 = true), Bool.true_or]

private theorem pass2646 : (mixedCheck b2646 || distinguishes numericPairs b2646 || distinguishes (singletonReturnSignature [32]) b2646) = true := by
  rw [baseline2646, Bool.true_or]

def b2647 : Bucket := ([2779, 350, 1105], [[5, 5, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2647 : b2647.2.all (fun w => decide (numericShortKey w = b2647.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2647 : (mixedCheck b2647 || distinguishes numericPairs b2647) = true := by
  rw [show mixedCheck b2647 = true from (numericMixedCheck_eq b2647).symm.trans (by decide +kernel : numericMixedCheck b2647 = true), Bool.true_or]

private theorem pass2647 : (mixedCheck b2647 || distinguishes numericPairs b2647 || distinguishes (singletonReturnSignature [32]) b2647) = true := by
  rw [baseline2647, Bool.true_or]

def b2648 : Bucket := ([2780, 335, 1024], [[6, 4, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs2648 : b2648.2.all (fun w => decide (numericShortKey w = b2648.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2648 : (mixedCheck b2648 || distinguishes numericPairs b2648) = true := by
  rw [show mixedCheck b2648 = true from (numericMixedCheck_eq b2648).symm.trans (by decide +kernel : numericMixedCheck b2648 = true), Bool.true_or]

private theorem pass2648 : (mixedCheck b2648 || distinguishes numericPairs b2648 || distinguishes (singletonReturnSignature [32]) b2648) = true := by
  rw [baseline2648, Bool.true_or]

def b2649 : Bucket := ([2780, 341, 1081], [[7, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs2649 : b2649.2.all (fun w => decide (numericShortKey w = b2649.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2649 : (mixedCheck b2649 || distinguishes numericPairs b2649) = true := by
  rw [show mixedCheck b2649 = true from (numericMixedCheck_eq b2649).symm.trans (by decide +kernel : numericMixedCheck b2649 = true), Bool.true_or]

private theorem pass2649 : (mixedCheck b2649 || distinguishes numericPairs b2649 || distinguishes (singletonReturnSignature [32]) b2649) = true := by
  rw [baseline2649, Bool.true_or]

def b2650 : Bucket := ([2780, 348, 1058], [[6, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2650 : b2650.2.all (fun w => decide (numericShortKey w = b2650.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2650 : (mixedCheck b2650 || distinguishes numericPairs b2650) = true := by
  rw [show mixedCheck b2650 = true from (numericMixedCheck_eq b2650).symm.trans (by decide +kernel : numericMixedCheck b2650 = true), Bool.true_or]

private theorem pass2650 : (mixedCheck b2650 || distinguishes numericPairs b2650 || distinguishes (singletonReturnSignature [32]) b2650) = true := by
  rw [baseline2650, Bool.true_or]

def b2651 : Bucket := ([2780, 389, 1252], [[13, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2651 : b2651.2.all (fun w => decide (numericShortKey w = b2651.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2651 : (mixedCheck b2651 || distinguishes numericPairs b2651) = true := by
  rw [show mixedCheck b2651 = true from (numericMixedCheck_eq b2651).symm.trans (by decide +kernel : numericMixedCheck b2651 = true), Bool.true_or]

private theorem pass2651 : (mixedCheck b2651 || distinguishes numericPairs b2651 || distinguishes (singletonReturnSignature [32]) b2651) = true := by
  rw [baseline2651, Bool.true_or]

def b2652 : Bucket := ([2781, 333, 1000], [[5, 5, 5, 5, 4, 3, 3, 2, 2, 2, 1]])

private theorem hs2652 : b2652.2.all (fun w => decide (numericShortKey w = b2652.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2652 : (mixedCheck b2652 || distinguishes numericPairs b2652) = true := by
  rw [show mixedCheck b2652 = true from (numericMixedCheck_eq b2652).symm.trans (by decide +kernel : numericMixedCheck b2652 = true), Bool.true_or]

private theorem pass2652 : (mixedCheck b2652 || distinguishes numericPairs b2652 || distinguishes (singletonReturnSignature [32]) b2652) = true := by
  rw [baseline2652, Bool.true_or]

def b2653 : Bucket := ([2781, 356, 1086], [[5, 5, 5, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2653 : b2653.2.all (fun w => decide (numericShortKey w = b2653.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2653 : (mixedCheck b2653 || distinguishes numericPairs b2653) = true := by
  rw [show mixedCheck b2653 = true from (numericMixedCheck_eq b2653).symm.trans (by decide +kernel : numericMixedCheck b2653 = true), Bool.true_or]

private theorem pass2653 : (mixedCheck b2653 || distinguishes numericPairs b2653 || distinguishes (singletonReturnSignature [32]) b2653) = true := by
  rw [baseline2653, Bool.true_or]

def b2654 : Bucket := ([2781, 366, 1207], [[10, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs2654 : b2654.2.all (fun w => decide (numericShortKey w = b2654.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2654 : (mixedCheck b2654 || distinguishes numericPairs b2654) = true := by
  rw [show mixedCheck b2654 = true from (numericMixedCheck_eq b2654).symm.trans (by decide +kernel : numericMixedCheck b2654 = true), Bool.true_or]

private theorem pass2654 : (mixedCheck b2654 || distinguishes numericPairs b2654 || distinguishes (singletonReturnSignature [32]) b2654) = true := by
  rw [baseline2654, Bool.true_or]

def b2655 : Bucket := ([2784, 316, 921], [[6, 5, 5, 5, 4, 4, 4, 2, 2]])

private theorem hs2655 : b2655.2.all (fun w => decide (numericShortKey w = b2655.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2655 : (mixedCheck b2655 || distinguishes numericPairs b2655) = true := by
  rw [show mixedCheck b2655 = true from (numericMixedCheck_eq b2655).symm.trans (by decide +kernel : numericMixedCheck b2655 = true), Bool.true_or]

private theorem pass2655 : (mixedCheck b2655 || distinguishes numericPairs b2655 || distinguishes (singletonReturnSignature [32]) b2655) = true := by
  rw [baseline2655, Bool.true_or]

def b2656 : Bucket := ([2784, 361, 1079], [[6, 5, 5, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2656 : b2656.2.all (fun w => decide (numericShortKey w = b2656.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2656 : (mixedCheck b2656 || distinguishes numericPairs b2656) = true := by
  rw [show mixedCheck b2656 = true from (numericMixedCheck_eq b2656).symm.trans (by decide +kernel : numericMixedCheck b2656 = true), Bool.true_or]

private theorem pass2656 : (mixedCheck b2656 || distinguishes numericPairs b2656 || distinguishes (singletonReturnSignature [32]) b2656) = true := by
  rw [baseline2656, Bool.true_or]

def b2657 : Bucket := ([2784, 366, 1220], [[8, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2657 : b2657.2.all (fun w => decide (numericShortKey w = b2657.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2657 : (mixedCheck b2657 || distinguishes numericPairs b2657) = true := by
  rw [show mixedCheck b2657 = true from (numericMixedCheck_eq b2657).symm.trans (by decide +kernel : numericMixedCheck b2657 = true), Bool.true_or]

private theorem pass2657 : (mixedCheck b2657 || distinguishes numericPairs b2657 || distinguishes (singletonReturnSignature [32]) b2657) = true := by
  rw [baseline2657, Bool.true_or]

def b2658 : Bucket := ([2784, 374, 1262], [[9, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2658 : b2658.2.all (fun w => decide (numericShortKey w = b2658.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2658 : (mixedCheck b2658 || distinguishes numericPairs b2658) = true := by
  rw [show mixedCheck b2658 = true from (numericMixedCheck_eq b2658).symm.trans (by decide +kernel : numericMixedCheck b2658 = true), Bool.true_or]

private theorem pass2658 : (mixedCheck b2658 || distinguishes numericPairs b2658 || distinguishes (singletonReturnSignature [32]) b2658) = true := by
  rw [baseline2658, Bool.true_or]

def b2659 : Bucket := ([2785, 353, 1071], [[9, 9, 9, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2659 : b2659.2.all (fun w => decide (numericShortKey w = b2659.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2659 : (mixedCheck b2659 || distinguishes numericPairs b2659) = true := by
  rw [show mixedCheck b2659 = true from (numericMixedCheck_eq b2659).symm.trans (by decide +kernel : numericMixedCheck b2659 = true), Bool.true_or]

private theorem pass2659 : (mixedCheck b2659 || distinguishes numericPairs b2659 || distinguishes (singletonReturnSignature [32]) b2659) = true := by
  rw [baseline2659, Bool.true_or]

def b2660 : Bucket := ([2785, 384, 1229], [[10, 8, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2660 : b2660.2.all (fun w => decide (numericShortKey w = b2660.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2660 : (mixedCheck b2660 || distinguishes numericPairs b2660) = true := by
  rw [show mixedCheck b2660 = true from (numericMixedCheck_eq b2660).symm.trans (by decide +kernel : numericMixedCheck b2660 = true), Bool.true_or]

private theorem pass2660 : (mixedCheck b2660 || distinguishes numericPairs b2660 || distinguishes (singletonReturnSignature [32]) b2660) = true := by
  rw [baseline2660, Bool.true_or]

def b2661 : Bucket := ([2785, 389, 1257], [[13, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2661 : b2661.2.all (fun w => decide (numericShortKey w = b2661.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2661 : (mixedCheck b2661 || distinguishes numericPairs b2661) = true := by
  rw [show mixedCheck b2661 = true from (numericMixedCheck_eq b2661).symm.trans (by decide +kernel : numericMixedCheck b2661 = true), Bool.true_or]

private theorem pass2661 : (mixedCheck b2661 || distinguishes numericPairs b2661 || distinguishes (singletonReturnSignature [32]) b2661) = true := by
  rw [baseline2661, Bool.true_or]

def b2662 : Bucket := ([2786, 329, 991], [[5, 5, 5, 4, 4, 3, 3, 3, 2, 2, 1]])

private theorem hs2662 : b2662.2.all (fun w => decide (numericShortKey w = b2662.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2662 : (mixedCheck b2662 || distinguishes numericPairs b2662) = true := by
  rw [show mixedCheck b2662 = true from (numericMixedCheck_eq b2662).symm.trans (by decide +kernel : numericMixedCheck b2662 = true), Bool.true_or]

private theorem pass2662 : (mixedCheck b2662 || distinguishes numericPairs b2662 || distinguishes (singletonReturnSignature [32]) b2662) = true := by
  rw [baseline2662, Bool.true_or]

def b2663 : Bucket := ([2786, 393, 1355], [[13, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2663 : b2663.2.all (fun w => decide (numericShortKey w = b2663.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2663 : (mixedCheck b2663 || distinguishes numericPairs b2663) = true := by
  rw [show mixedCheck b2663 = true from (numericMixedCheck_eq b2663).symm.trans (by decide +kernel : numericMixedCheck b2663 = true), Bool.true_or]

private theorem pass2663 : (mixedCheck b2663 || distinguishes numericPairs b2663 || distinguishes (singletonReturnSignature [32]) b2663) = true := by
  rw [baseline2663, Bool.true_or]

def b2664 : Bucket := ([2787, 353, 1084], [[6, 5, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2664 : b2664.2.all (fun w => decide (numericShortKey w = b2664.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2664 : (mixedCheck b2664 || distinguishes numericPairs b2664) = true := by
  rw [show mixedCheck b2664 = true from (numericMixedCheck_eq b2664).symm.trans (by decide +kernel : numericMixedCheck b2664 = true), Bool.true_or]

private theorem pass2664 : (mixedCheck b2664 || distinguishes numericPairs b2664 || distinguishes (singletonReturnSignature [32]) b2664) = true := by
  rw [baseline2664, Bool.true_or]

def b2665 : Bucket := ([2787, 359, 1102], [[6, 5, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2665 : b2665.2.all (fun w => decide (numericShortKey w = b2665.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2665 : (mixedCheck b2665 || distinguishes numericPairs b2665) = true := by
  rw [show mixedCheck b2665 = true from (numericMixedCheck_eq b2665).symm.trans (by decide +kernel : numericMixedCheck b2665 = true), Bool.true_or]

private theorem pass2665 : (mixedCheck b2665 || distinguishes numericPairs b2665 || distinguishes (singletonReturnSignature [32]) b2665) = true := by
  rw [baseline2665, Bool.true_or]

def b2666 : Bucket := ([2787, 369, 1253], [[10, 3, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs2666 : b2666.2.all (fun w => decide (numericShortKey w = b2666.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2666 : (mixedCheck b2666 || distinguishes numericPairs b2666) = true := by
  rw [show mixedCheck b2666 = true from (numericMixedCheck_eq b2666).symm.trans (by decide +kernel : numericMixedCheck b2666 = true), Bool.true_or]

private theorem pass2666 : (mixedCheck b2666 || distinguishes numericPairs b2666 || distinguishes (singletonReturnSignature [32]) b2666) = true := by
  rw [baseline2666, Bool.true_or]

def b2667 : Bucket := ([2787, 392, 1277], [[13, 7, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2667 : b2667.2.all (fun w => decide (numericShortKey w = b2667.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2667 : (mixedCheck b2667 || distinguishes numericPairs b2667) = true := by
  rw [show mixedCheck b2667 = true from (numericMixedCheck_eq b2667).symm.trans (by decide +kernel : numericMixedCheck b2667 = true), Bool.true_or]

private theorem pass2667 : (mixedCheck b2667 || distinguishes numericPairs b2667 || distinguishes (singletonReturnSignature [32]) b2667) = true := by
  rw [baseline2667, Bool.true_or]

def b2668 : Bucket := ([2788, 351, 1101], [[5, 5, 5, 4, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs2668 : b2668.2.all (fun w => decide (numericShortKey w = b2668.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2668 : (mixedCheck b2668 || distinguishes numericPairs b2668) = true := by
  rw [show mixedCheck b2668 = true from (numericMixedCheck_eq b2668).symm.trans (by decide +kernel : numericMixedCheck b2668 = true), Bool.true_or]

private theorem pass2668 : (mixedCheck b2668 || distinguishes numericPairs b2668 || distinguishes (singletonReturnSignature [32]) b2668) = true := by
  rw [baseline2668, Bool.true_or]

def b2669 : Bucket := ([2788, 382, 1234], [[9, 8, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2669 : b2669.2.all (fun w => decide (numericShortKey w = b2669.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2669 : (mixedCheck b2669 || distinguishes numericPairs b2669) = true := by
  rw [show mixedCheck b2669 = true from (numericMixedCheck_eq b2669).symm.trans (by decide +kernel : numericMixedCheck b2669 = true), Bool.true_or]

private theorem pass2669 : (mixedCheck b2669 || distinguishes numericPairs b2669 || distinguishes (singletonReturnSignature [32]) b2669) = true := by
  rw [baseline2669, Bool.true_or]

def b2670 : Bucket := ([2789, 364, 1109], [[6, 6, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2670 : b2670.2.all (fun w => decide (numericShortKey w = b2670.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2670 : (mixedCheck b2670 || distinguishes numericPairs b2670) = true := by
  rw [show mixedCheck b2670 = true from (numericMixedCheck_eq b2670).symm.trans (by decide +kernel : numericMixedCheck b2670 = true), Bool.true_or]

private theorem pass2670 : (mixedCheck b2670 || distinguishes numericPairs b2670 || distinguishes (singletonReturnSignature [32]) b2670) = true := by
  rw [baseline2670, Bool.true_or]

def b2671 : Bucket := ([2790, 313, 918], [[6, 6, 5, 5, 5, 4, 4, 1, 1]])

private theorem hs2671 : b2671.2.all (fun w => decide (numericShortKey w = b2671.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2671 : (mixedCheck b2671 || distinguishes numericPairs b2671) = true := by
  rw [show mixedCheck b2671 = true from (numericMixedCheck_eq b2671).symm.trans (by decide +kernel : numericMixedCheck b2671 = true), Bool.true_or]

private theorem pass2671 : (mixedCheck b2671 || distinguishes numericPairs b2671 || distinguishes (singletonReturnSignature [32]) b2671) = true := by
  rw [baseline2671, Bool.true_or]

def b2672 : Bucket := ([2790, 372, 1260], [[11, 3, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs2672 : b2672.2.all (fun w => decide (numericShortKey w = b2672.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2672 : (mixedCheck b2672 || distinguishes numericPairs b2672) = true := by
  rw [show mixedCheck b2672 = true from (numericMixedCheck_eq b2672).symm.trans (by decide +kernel : numericMixedCheck b2672 = true), Bool.true_or]

private theorem pass2672 : (mixedCheck b2672 || distinguishes numericPairs b2672 || distinguishes (singletonReturnSignature [32]) b2672) = true := by
  rw [baseline2672, Bool.true_or]

def b2673 : Bucket := ([2790, 373, 1124], [[8, 8, 7, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2673 : b2673.2.all (fun w => decide (numericShortKey w = b2673.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2673 : (mixedCheck b2673 || distinguishes numericPairs b2673) = true := by
  rw [show mixedCheck b2673 = true from (numericMixedCheck_eq b2673).symm.trans (by decide +kernel : numericMixedCheck b2673 = true), Bool.true_or]

private theorem pass2673 : (mixedCheck b2673 || distinguishes numericPairs b2673 || distinguishes (singletonReturnSignature [32]) b2673) = true := by
  rw [baseline2673, Bool.true_or]

def b2674 : Bucket := ([2790, 382, 1290], [[11, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2674 : b2674.2.all (fun w => decide (numericShortKey w = b2674.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2674 : (mixedCheck b2674 || distinguishes numericPairs b2674) = true := by
  rw [show mixedCheck b2674 = true from (numericMixedCheck_eq b2674).symm.trans (by decide +kernel : numericMixedCheck b2674 = true), Bool.true_or]

private theorem pass2674 : (mixedCheck b2674 || distinguishes numericPairs b2674 || distinguishes (singletonReturnSignature [32]) b2674) = true := by
  rw [baseline2674, Bool.true_or]

def b2675 : Bucket := ([2791, 312, 911], [[6, 5, 4, 4, 3, 3, 3, 3, 3, 3]])

private theorem hs2675 : b2675.2.all (fun w => decide (numericShortKey w = b2675.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2675 : (mixedCheck b2675 || distinguishes numericPairs b2675) = true := by
  rw [show mixedCheck b2675 = true from (numericMixedCheck_eq b2675).symm.trans (by decide +kernel : numericMixedCheck b2675 = true), Bool.true_or]

private theorem pass2675 : (mixedCheck b2675 || distinguishes numericPairs b2675 || distinguishes (singletonReturnSignature [32]) b2675) = true := by
  rw [baseline2675, Bool.true_or]

def b2676 : Bucket := ([2791, 349, 1059], [[5, 4, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2676 : b2676.2.all (fun w => decide (numericShortKey w = b2676.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2676 : (mixedCheck b2676 || distinguishes numericPairs b2676) = true := by
  rw [show mixedCheck b2676 = true from (numericMixedCheck_eq b2676).symm.trans (by decide +kernel : numericMixedCheck b2676 = true), Bool.true_or]

private theorem pass2676 : (mixedCheck b2676 || distinguishes numericPairs b2676 || distinguishes (singletonReturnSignature [32]) b2676) = true := by
  rw [baseline2676, Bool.true_or]

def b2677 : Bucket := ([2791, 351, 1101], [[5, 5, 5, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2677 : b2677.2.all (fun w => decide (numericShortKey w = b2677.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2677 : (mixedCheck b2677 || distinguishes numericPairs b2677) = true := by
  rw [show mixedCheck b2677 = true from (numericMixedCheck_eq b2677).symm.trans (by decide +kernel : numericMixedCheck b2677 = true), Bool.true_or]

private theorem pass2677 : (mixedCheck b2677 || distinguishes numericPairs b2677 || distinguishes (singletonReturnSignature [32]) b2677) = true := by
  rw [baseline2677, Bool.true_or]

def b2678 : Bucket := ([2791, 360, 1122], [[5, 5, 5, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2678 : b2678.2.all (fun w => decide (numericShortKey w = b2678.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2678 : (mixedCheck b2678 || distinguishes numericPairs b2678) = true := by
  rw [show mixedCheck b2678 = true from (numericMixedCheck_eq b2678).symm.trans (by decide +kernel : numericMixedCheck b2678 = true), Bool.true_or]

private theorem pass2678 : (mixedCheck b2678 || distinguishes numericPairs b2678 || distinguishes (singletonReturnSignature [32]) b2678) = true := by
  rw [baseline2678, Bool.true_or]

def b2679 : Bucket := ([2791, 377, 1251], [[8, 7, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2679 : b2679.2.all (fun w => decide (numericShortKey w = b2679.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2679 : (mixedCheck b2679 || distinguishes numericPairs b2679) = true := by
  rw [show mixedCheck b2679 = true from (numericMixedCheck_eq b2679).symm.trans (by decide +kernel : numericMixedCheck b2679 = true), Bool.true_or]

private theorem pass2679 : (mixedCheck b2679 || distinguishes numericPairs b2679 || distinguishes (singletonReturnSignature [32]) b2679) = true := by
  rw [baseline2679, Bool.true_or]

def b2680 : Bucket := ([2792, 373, 1253], [[9, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2680 : b2680.2.all (fun w => decide (numericShortKey w = b2680.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2680 : (mixedCheck b2680 || distinguishes numericPairs b2680) = true := by
  rw [show mixedCheck b2680 = true from (numericMixedCheck_eq b2680).symm.trans (by decide +kernel : numericMixedCheck b2680 = true), Bool.true_or]

private theorem pass2680 : (mixedCheck b2680 || distinguishes numericPairs b2680 || distinguishes (singletonReturnSignature [32]) b2680) = true := by
  rw [baseline2680, Bool.true_or]

def b2681 : Bucket := ([2792, 388, 1304], [[12, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2681 : b2681.2.all (fun w => decide (numericShortKey w = b2681.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2681 : (mixedCheck b2681 || distinguishes numericPairs b2681) = true := by
  rw [show mixedCheck b2681 = true from (numericMixedCheck_eq b2681).symm.trans (by decide +kernel : numericMixedCheck b2681 = true), Bool.true_or]

private theorem pass2681 : (mixedCheck b2681 || distinguishes numericPairs b2681 || distinguishes (singletonReturnSignature [32]) b2681) = true := by
  rw [baseline2681, Bool.true_or]

def b2682 : Bucket := ([2793, 361, 1218], [[9, 3, 3, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs2682 : b2682.2.all (fun w => decide (numericShortKey w = b2682.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2682 : (mixedCheck b2682 || distinguishes numericPairs b2682) = true := by
  rw [show mixedCheck b2682 = true from (numericMixedCheck_eq b2682).symm.trans (by decide +kernel : numericMixedCheck b2682 = true), Bool.true_or]

private theorem pass2682 : (mixedCheck b2682 || distinguishes numericPairs b2682 || distinguishes (singletonReturnSignature [32]) b2682) = true := by
  rw [baseline2682, Bool.true_or]

def b2683 : Bucket := ([2793, 364, 1079], [[6, 6, 5, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2683 : b2683.2.all (fun w => decide (numericShortKey w = b2683.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2683 : (mixedCheck b2683 || distinguishes numericPairs b2683) = true := by
  rw [show mixedCheck b2683 = true from (numericMixedCheck_eq b2683).symm.trans (by decide +kernel : numericMixedCheck b2683 = true), Bool.true_or]

private theorem pass2683 : (mixedCheck b2683 || distinguishes numericPairs b2683 || distinguishes (singletonReturnSignature [32]) b2683) = true := by
  rw [baseline2683, Bool.true_or]

def b2684 : Bucket := ([2793, 373, 1151], [[7, 7, 6, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2684 : b2684.2.all (fun w => decide (numericShortKey w = b2684.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2684 : (mixedCheck b2684 || distinguishes numericPairs b2684) = true := by
  rw [show mixedCheck b2684 = true from (numericMixedCheck_eq b2684).symm.trans (by decide +kernel : numericMixedCheck b2684 = true), Bool.true_or]

private theorem pass2684 : (mixedCheck b2684 || distinguishes numericPairs b2684 || distinguishes (singletonReturnSignature [32]) b2684) = true := by
  rw [baseline2684, Bool.true_or]

def b2685 : Bucket := ([2794, 385, 1281], [[13, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs2685 : b2685.2.all (fun w => decide (numericShortKey w = b2685.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2685 : (mixedCheck b2685 || distinguishes numericPairs b2685) = true := by
  rw [show mixedCheck b2685 = true from (numericMixedCheck_eq b2685).symm.trans (by decide +kernel : numericMixedCheck b2685 = true), Bool.true_or]

private theorem pass2685 : (mixedCheck b2685 || distinguishes numericPairs b2685 || distinguishes (singletonReturnSignature [32]) b2685) = true := by
  rw [baseline2685, Bool.true_or]

def b2686 : Bucket := ([2796, 324, 983], [[7, 4, 4, 4, 4, 4, 4, 2, 2, 2]])

private theorem hs2686 : b2686.2.all (fun w => decide (numericShortKey w = b2686.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2686 : (mixedCheck b2686 || distinguishes numericPairs b2686) = true := by
  rw [show mixedCheck b2686 = true from (numericMixedCheck_eq b2686).symm.trans (by decide +kernel : numericMixedCheck b2686 = true), Bool.true_or]

private theorem pass2686 : (mixedCheck b2686 || distinguishes numericPairs b2686 || distinguishes (singletonReturnSignature [32]) b2686) = true := by
  rw [baseline2686, Bool.true_or]

def b2687 : Bucket := ([2796, 335, 1025], [[5, 5, 5, 5, 4, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs2687 : b2687.2.all (fun w => decide (numericShortKey w = b2687.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2687 : (mixedCheck b2687 || distinguishes numericPairs b2687) = true := by
  rw [show mixedCheck b2687 = true from (numericMixedCheck_eq b2687).symm.trans (by decide +kernel : numericMixedCheck b2687 = true), Bool.true_or]

private theorem pass2687 : (mixedCheck b2687 || distinguishes numericPairs b2687 || distinguishes (singletonReturnSignature [32]) b2687) = true := by
  rw [baseline2687, Bool.true_or]

def chunk20 : List Bucket := [b2560, b2561, b2562, b2563, b2564, b2565, b2566, b2567, b2568, b2569, b2570, b2571, b2572, b2573, b2574, b2575, b2576, b2577, b2578, b2579, b2580, b2581, b2582, b2583, b2584, b2585, b2586, b2587, b2588, b2589, b2590, b2591, b2592, b2593, b2594, b2595, b2596, b2597, b2598, b2599, b2600, b2601, b2602, b2603, b2604, b2605, b2606, b2607, b2608, b2609, b2610, b2611, b2612, b2613, b2614, b2615, b2616, b2617, b2618, b2619, b2620, b2621, b2622, b2623, b2624, b2625, b2626, b2627, b2628, b2629, b2630, b2631, b2632, b2633, b2634, b2635, b2636, b2637, b2638, b2639, b2640, b2641, b2642, b2643, b2644, b2645, b2646, b2647, b2648, b2649, b2650, b2651, b2652, b2653, b2654, b2655, b2656, b2657, b2658, b2659, b2660, b2661, b2662, b2663, b2664, b2665, b2666, b2667, b2668, b2669, b2670, b2671, b2672, b2673, b2674, b2675, b2676, b2677, b2678, b2679, b2680, b2681, b2682, b2683, b2684, b2685, b2686, b2687]

theorem chunk20_checks : chunk20.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnSignature [32]) g) = true := by
  simp only [chunk20, List.all_cons, List.all_nil, Bool.true_and, pass2560, pass2561, pass2562, pass2563, pass2564, pass2565, pass2566, pass2567, pass2568, pass2569, pass2570, pass2571, pass2572, pass2573, pass2574, pass2575, pass2576, pass2577, pass2578, pass2579, pass2580, pass2581, pass2582, pass2583, pass2584, pass2585, pass2586, pass2587, pass2588, pass2589, pass2590, pass2591, pass2592, pass2593, pass2594, pass2595, pass2596, pass2597, pass2598, pass2599, pass2600, pass2601, pass2602, pass2603, pass2604, pass2605, pass2606, pass2607, pass2608, pass2609, pass2610, pass2611, pass2612, pass2613, pass2614, pass2615, pass2616, pass2617, pass2618, pass2619, pass2620, pass2621, pass2622, pass2623, pass2624, pass2625, pass2626, pass2627, pass2628, pass2629, pass2630, pass2631, pass2632, pass2633, pass2634, pass2635, pass2636, pass2637, pass2638, pass2639, pass2640, pass2641, pass2642, pass2643, pass2644, pass2645, pass2646, pass2647, pass2648, pass2649, pass2650, pass2651, pass2652, pass2653, pass2654, pass2655, pass2656, pass2657, pass2658, pass2659, pass2660, pass2661, pass2662, pass2663, pass2664, pass2665, pass2666, pass2667, pass2668, pass2669, pass2670, pass2671, pass2672, pass2673, pass2674, pass2675, pass2676, pass2677, pass2678, pass2679, pass2680, pass2681, pass2682, pass2683, pass2684, pass2685, pass2686, pass2687]

theorem chunk20_keys : chunk20.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk20, List.all_cons, List.all_nil, Bool.true_and, hs2560, hs2561, hs2562, hs2563, hs2564, hs2565, hs2566, hs2567, hs2568, hs2569, hs2570, hs2571, hs2572, hs2573, hs2574, hs2575, hs2576, hs2577, hs2578, hs2579, hs2580, hs2581, hs2582, hs2583, hs2584, hs2585, hs2586, hs2587, hs2588, hs2589, hs2590, hs2591, hs2592, hs2593, hs2594, hs2595, hs2596, hs2597, hs2598, hs2599, hs2600, hs2601, hs2602, hs2603, hs2604, hs2605, hs2606, hs2607, hs2608, hs2609, hs2610, hs2611, hs2612, hs2613, hs2614, hs2615, hs2616, hs2617, hs2618, hs2619, hs2620, hs2621, hs2622, hs2623, hs2624, hs2625, hs2626, hs2627, hs2628, hs2629, hs2630, hs2631, hs2632, hs2633, hs2634, hs2635, hs2636, hs2637, hs2638, hs2639, hs2640, hs2641, hs2642, hs2643, hs2644, hs2645, hs2646, hs2647, hs2648, hs2649, hs2650, hs2651, hs2652, hs2653, hs2654, hs2655, hs2656, hs2657, hs2658, hs2659, hs2660, hs2661, hs2662, hs2663, hs2664, hs2665, hs2666, hs2667, hs2668, hs2669, hs2670, hs2671, hs2672, hs2673, hs2674, hs2675, hs2676, hs2677, hs2678, hs2679, hs2680, hs2681, hs2682, hs2683, hs2684, hs2685, hs2686, hs2687]

end AllDiagrams.NumericCompact37
