import ReturnFeature

import ListCornerPeriodComparison

import MemoKey

namespace AllDiagrams.NumericCompact37

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b2432 : Bucket := ([2690, 383, 1216], [[12, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2432 : b2432.2.all (fun w => decide (numericShortKey w = b2432.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2432 : (mixedCheck b2432 || distinguishes numericPairs b2432) = true := by
  rw [show mixedCheck b2432 = true from (numericMixedCheck_eq b2432).symm.trans (by decide +kernel : numericMixedCheck b2432 = true), Bool.true_or]

private theorem pass2432 : (mixedCheck b2432 || distinguishes numericPairs b2432 || distinguishes (singletonReturnSignature [32]) b2432) = true := by
  rw [baseline2432, Bool.true_or]

def b2433 : Bucket := ([2691, 347, 1039], [[5, 4, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2433 : b2433.2.all (fun w => decide (numericShortKey w = b2433.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2433 : (mixedCheck b2433 || distinguishes numericPairs b2433) = true := by
  rw [show mixedCheck b2433 = true from (numericMixedCheck_eq b2433).symm.trans (by decide +kernel : numericMixedCheck b2433 = true), Bool.true_or]

private theorem pass2433 : (mixedCheck b2433 || distinguishes numericPairs b2433 || distinguishes (singletonReturnSignature [32]) b2433) = true := by
  rw [baseline2433, Bool.true_or]

def b2434 : Bucket := ([2693, 381, 1258], [[11, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2434 : b2434.2.all (fun w => decide (numericShortKey w = b2434.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2434 : (mixedCheck b2434 || distinguishes numericPairs b2434) = true := by
  rw [show mixedCheck b2434 = true from (numericMixedCheck_eq b2434).symm.trans (by decide +kernel : numericMixedCheck b2434 = true), Bool.true_or]

private theorem pass2434 : (mixedCheck b2434 || distinguishes numericPairs b2434 || distinguishes (singletonReturnSignature [32]) b2434) = true := by
  rw [baseline2434, Bool.true_or]

def b2435 : Bucket := ([2694, 309, 883], [[6, 5, 5, 5, 5, 4, 4, 2, 1]])

private theorem hs2435 : b2435.2.all (fun w => decide (numericShortKey w = b2435.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2435 : (mixedCheck b2435 || distinguishes numericPairs b2435) = true := by
  rw [show mixedCheck b2435 = true from (numericMixedCheck_eq b2435).symm.trans (by decide +kernel : numericMixedCheck b2435 = true), Bool.true_or]

private theorem pass2435 : (mixedCheck b2435 || distinguishes numericPairs b2435 || distinguishes (singletonReturnSignature [32]) b2435) = true := by
  rw [baseline2435, Bool.true_or]

def b2436 : Bucket := ([2694, 322, 972], [[6, 4, 3, 3, 3, 3, 3, 3, 3, 2, 2, 1, 1]])

private theorem hs2436 : b2436.2.all (fun w => decide (numericShortKey w = b2436.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2436 : (mixedCheck b2436 || distinguishes numericPairs b2436) = true := by
  rw [show mixedCheck b2436 = true from (numericMixedCheck_eq b2436).symm.trans (by decide +kernel : numericMixedCheck b2436 = true), Bool.true_or]

private theorem pass2436 : (mixedCheck b2436 || distinguishes numericPairs b2436 || distinguishes (singletonReturnSignature [32]) b2436) = true := by
  rw [baseline2436, Bool.true_or]

def b2437 : Bucket := ([2694, 387, 1192], [[14, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2437 : b2437.2.all (fun w => decide (numericShortKey w = b2437.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2437 : (mixedCheck b2437 || distinguishes numericPairs b2437) = true := by
  rw [show mixedCheck b2437 = true from (numericMixedCheck_eq b2437).symm.trans (by decide +kernel : numericMixedCheck b2437 = true), Bool.true_or]

private theorem pass2437 : (mixedCheck b2437 || distinguishes numericPairs b2437 || distinguishes (singletonReturnSignature [32]) b2437) = true := by
  rw [baseline2437, Bool.true_or]

def b2438 : Bucket := ([2695, 342, 1051], [[5, 5, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs2438 : b2438.2.all (fun w => decide (numericShortKey w = b2438.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2438 : (mixedCheck b2438 || distinguishes numericPairs b2438) = true := by
  rw [show mixedCheck b2438 = true from (numericMixedCheck_eq b2438).symm.trans (by decide +kernel : numericMixedCheck b2438 = true), Bool.true_or]

private theorem pass2438 : (mixedCheck b2438 || distinguishes numericPairs b2438 || distinguishes (singletonReturnSignature [32]) b2438) = true := by
  rw [baseline2438, Bool.true_or]

def b2439 : Bucket := ([2695, 344, 1032], [[5, 5, 5, 5, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2439 : b2439.2.all (fun w => decide (numericShortKey w = b2439.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2439 : (mixedCheck b2439 || distinguishes numericPairs b2439) = true := by
  rw [show mixedCheck b2439 = true from (numericMixedCheck_eq b2439).symm.trans (by decide +kernel : numericMixedCheck b2439 = true), Bool.true_or]

private theorem pass2439 : (mixedCheck b2439 || distinguishes numericPairs b2439 || distinguishes (singletonReturnSignature [32]) b2439) = true := by
  rw [baseline2439, Bool.true_or]

def b2440 : Bucket := ([2695, 367, 1165], [[10, 7, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs2440 : b2440.2.all (fun w => decide (numericShortKey w = b2440.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2440 : (mixedCheck b2440 || distinguishes numericPairs b2440) = true := by
  rw [show mixedCheck b2440 = true from (numericMixedCheck_eq b2440).symm.trans (by decide +kernel : numericMixedCheck b2440 = true), Bool.true_or]

private theorem pass2440 : (mixedCheck b2440 || distinguishes numericPairs b2440 || distinguishes (singletonReturnSignature [32]) b2440) = true := by
  rw [baseline2440, Bool.true_or]

def b2441 : Bucket := ([2695, 391, 1286], [[12, 6, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2441 : b2441.2.all (fun w => decide (numericShortKey w = b2441.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2441 : (mixedCheck b2441 || distinguishes numericPairs b2441) = true := by
  rw [show mixedCheck b2441 = true from (numericMixedCheck_eq b2441).symm.trans (by decide +kernel : numericMixedCheck b2441 = true), Bool.true_or]

private theorem pass2441 : (mixedCheck b2441 || distinguishes numericPairs b2441 || distinguishes (singletonReturnSignature [32]) b2441) = true := by
  rw [baseline2441, Bool.true_or]

def b2442 : Bucket := ([2697, 348, 1087], [[6, 6, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs2442 : b2442.2.all (fun w => decide (numericShortKey w = b2442.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2442 : (mixedCheck b2442 || distinguishes numericPairs b2442) = true := by
  rw [show mixedCheck b2442 = true from (numericMixedCheck_eq b2442).symm.trans (by decide +kernel : numericMixedCheck b2442 = true), Bool.true_or]

private theorem pass2442 : (mixedCheck b2442 || distinguishes numericPairs b2442 || distinguishes (singletonReturnSignature [32]) b2442) = true := by
  rw [baseline2442, Bool.true_or]

def b2443 : Bucket := ([2698, 367, 1114], [[10, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2443 : b2443.2.all (fun w => decide (numericShortKey w = b2443.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2443 : (mixedCheck b2443 || distinguishes numericPairs b2443) = true := by
  rw [show mixedCheck b2443 = true from (numericMixedCheck_eq b2443).symm.trans (by decide +kernel : numericMixedCheck b2443 = true), Bool.true_or]

private theorem pass2443 : (mixedCheck b2443 || distinguishes numericPairs b2443 || distinguishes (singletonReturnSignature [32]) b2443) = true := by
  rw [baseline2443, Bool.true_or]

def b2444 : Bucket := ([2699, 371, 1108], [[7, 7, 6, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2444 : b2444.2.all (fun w => decide (numericShortKey w = b2444.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2444 : (mixedCheck b2444 || distinguishes numericPairs b2444) = true := by
  rw [show mixedCheck b2444 = true from (numericMixedCheck_eq b2444).symm.trans (by decide +kernel : numericMixedCheck b2444 = true), Bool.true_or]

private theorem pass2444 : (mixedCheck b2444 || distinguishes numericPairs b2444 || distinguishes (singletonReturnSignature [32]) b2444) = true := by
  rw [baseline2444, Bool.true_or]

def b2445 : Bucket := ([2700, 316, 936], [[6, 4, 4, 4, 4, 4, 4, 3, 2, 1, 1]])

private theorem hs2445 : b2445.2.all (fun w => decide (numericShortKey w = b2445.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2445 : (mixedCheck b2445 || distinguishes numericPairs b2445) = true := by
  rw [show mixedCheck b2445 = true from (numericMixedCheck_eq b2445).symm.trans (by decide +kernel : numericMixedCheck b2445 = true), Bool.true_or]

private theorem pass2445 : (mixedCheck b2445 || distinguishes numericPairs b2445 || distinguishes (singletonReturnSignature [32]) b2445) = true := by
  rw [baseline2445, Bool.true_or]

def b2446 : Bucket := ([2700, 317, 939], [[6, 4, 4, 4, 4, 4, 3, 3, 3, 1, 1]])

private theorem hs2446 : b2446.2.all (fun w => decide (numericShortKey w = b2446.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2446 : (mixedCheck b2446 || distinguishes numericPairs b2446) = true := by
  rw [show mixedCheck b2446 = true from (numericMixedCheck_eq b2446).symm.trans (by decide +kernel : numericMixedCheck b2446 = true), Bool.true_or]

private theorem pass2446 : (mixedCheck b2446 || distinguishes numericPairs b2446 || distinguishes (singletonReturnSignature [32]) b2446) = true := by
  rw [baseline2446, Bool.true_or]

def b2447 : Bucket := ([2700, 373, 1233], [[11, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs2447 : b2447.2.all (fun w => decide (numericShortKey w = b2447.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2447 : (mixedCheck b2447 || distinguishes numericPairs b2447) = true := by
  rw [show mixedCheck b2447 = true from (numericMixedCheck_eq b2447).symm.trans (by decide +kernel : numericMixedCheck b2447 = true), Bool.true_or]

private theorem pass2447 : (mixedCheck b2447 || distinguishes numericPairs b2447 || distinguishes (singletonReturnSignature [32]) b2447) = true := by
  rw [baseline2447, Bool.true_or]

def b2448 : Bucket := ([2701, 352, 1083], [[8, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2448 : b2448.2.all (fun w => decide (numericShortKey w = b2448.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2448 : (mixedCheck b2448 || distinguishes numericPairs b2448) = true := by
  rw [show mixedCheck b2448 = true from (numericMixedCheck_eq b2448).symm.trans (by decide +kernel : numericMixedCheck b2448 = true), Bool.true_or]

private theorem pass2448 : (mixedCheck b2448 || distinguishes numericPairs b2448 || distinguishes (singletonReturnSignature [32]) b2448) = true := by
  rw [baseline2448, Bool.true_or]

def b2449 : Bucket := ([2701, 358, 1055], [[6, 5, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2449 : b2449.2.all (fun w => decide (numericShortKey w = b2449.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2449 : (mixedCheck b2449 || distinguishes numericPairs b2449) = true := by
  rw [show mixedCheck b2449 = true from (numericMixedCheck_eq b2449).symm.trans (by decide +kernel : numericMixedCheck b2449 = true), Bool.true_or]

private theorem pass2449 : (mixedCheck b2449 || distinguishes numericPairs b2449 || distinguishes (singletonReturnSignature [32]) b2449) = true := by
  rw [baseline2449, Bool.true_or]

def b2450 : Bucket := ([2703, 355, 1176], [[9, 3, 3, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs2450 : b2450.2.all (fun w => decide (numericShortKey w = b2450.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2450 : (mixedCheck b2450 || distinguishes numericPairs b2450) = true := by
  rw [show mixedCheck b2450 = true from (numericMixedCheck_eq b2450).symm.trans (by decide +kernel : numericMixedCheck b2450 = true), Bool.true_or]

private theorem pass2450 : (mixedCheck b2450 || distinguishes numericPairs b2450 || distinguishes (singletonReturnSignature [32]) b2450) = true := by
  rw [baseline2450, Bool.true_or]

def b2451 : Bucket := ([2703, 385, 1246], [[13, 10, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2451 : b2451.2.all (fun w => decide (numericShortKey w = b2451.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2451 : (mixedCheck b2451 || distinguishes numericPairs b2451) = true := by
  rw [show mixedCheck b2451 = true from (numericMixedCheck_eq b2451).symm.trans (by decide +kernel : numericMixedCheck b2451 = true), Bool.true_or]

private theorem pass2451 : (mixedCheck b2451 || distinguishes numericPairs b2451 || distinguishes (singletonReturnSignature [32]) b2451) = true := by
  rw [baseline2451, Bool.true_or]

def b2452 : Bucket := ([2704, 310, 888], [[6, 5, 5, 5, 4, 4, 4, 3, 1]])

private theorem hs2452 : b2452.2.all (fun w => decide (numericShortKey w = b2452.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2452 : (mixedCheck b2452 || distinguishes numericPairs b2452) = true := by
  rw [show mixedCheck b2452 = true from (numericMixedCheck_eq b2452).symm.trans (by decide +kernel : numericMixedCheck b2452 = true), Bool.true_or]

private theorem pass2452 : (mixedCheck b2452 || distinguishes numericPairs b2452 || distinguishes (singletonReturnSignature [32]) b2452) = true := by
  rw [baseline2452, Bool.true_or]

def b2453 : Bucket := ([2704, 359, 1060], [[6, 5, 5, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2453 : b2453.2.all (fun w => decide (numericShortKey w = b2453.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2453 : (mixedCheck b2453 || distinguishes numericPairs b2453) = true := by
  rw [show mixedCheck b2453 = true from (numericMixedCheck_eq b2453).symm.trans (by decide +kernel : numericMixedCheck b2453 = true), Bool.true_or]

private theorem pass2453 : (mixedCheck b2453 || distinguishes numericPairs b2453 || distinguishes (singletonReturnSignature [32]) b2453) = true := by
  rw [baseline2453, Bool.true_or]

def b2454 : Bucket := ([2704, 362, 1072], [[8, 6, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2454 : b2454.2.all (fun w => decide (numericShortKey w = b2454.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2454 : (mixedCheck b2454 || distinguishes numericPairs b2454) = true := by
  rw [show mixedCheck b2454 = true from (numericMixedCheck_eq b2454).symm.trans (by decide +kernel : numericMixedCheck b2454 = true), Bool.true_or]

private theorem pass2454 : (mixedCheck b2454 || distinguishes numericPairs b2454 || distinguishes (singletonReturnSignature [32]) b2454) = true := by
  rw [baseline2454, Bool.true_or]

def b2455 : Bucket := ([2705, 366, 1209], [[8, 5, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2455 : b2455.2.all (fun w => decide (numericShortKey w = b2455.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2455 : (mixedCheck b2455 || distinguishes numericPairs b2455) = true := by
  rw [show mixedCheck b2455 = true from (numericMixedCheck_eq b2455).symm.trans (by decide +kernel : numericMixedCheck b2455 = true), Bool.true_or]

private theorem pass2455 : (mixedCheck b2455 || distinguishes numericPairs b2455 || distinguishes (singletonReturnSignature [32]) b2455) = true := by
  rw [baseline2455, Bool.true_or]

def b2456 : Bucket := ([2705, 378, 1239], [[8, 8, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2456 : b2456.2.all (fun w => decide (numericShortKey w = b2456.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2456 : (mixedCheck b2456 || distinguishes numericPairs b2456) = true := by
  rw [show mixedCheck b2456 = true from (numericMixedCheck_eq b2456).symm.trans (by decide +kernel : numericMixedCheck b2456 = true), Bool.true_or]

private theorem pass2456 : (mixedCheck b2456 || distinguishes numericPairs b2456 || distinguishes (singletonReturnSignature [32]) b2456) = true := by
  rw [baseline2456, Bool.true_or]

def b2457 : Bucket := ([2706, 312, 901], [[6, 5, 5, 4, 4, 4, 4, 3, 2]])

private theorem hs2457 : b2457.2.all (fun w => decide (numericShortKey w = b2457.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2457 : (mixedCheck b2457 || distinguishes numericPairs b2457) = true := by
  rw [show mixedCheck b2457 = true from (numericMixedCheck_eq b2457).symm.trans (by decide +kernel : numericMixedCheck b2457 = true), Bool.true_or]

private theorem pass2457 : (mixedCheck b2457 || distinguishes numericPairs b2457 || distinguishes (singletonReturnSignature [32]) b2457) = true := by
  rw [baseline2457, Bool.true_or]

def b2458 : Bucket := ([2706, 333, 1017], [[5, 5, 5, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs2458 : b2458.2.all (fun w => decide (numericShortKey w = b2458.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2458 : (mixedCheck b2458 || distinguishes numericPairs b2458) = true := by
  rw [show mixedCheck b2458 = true from (numericMixedCheck_eq b2458).symm.trans (by decide +kernel : numericMixedCheck b2458 = true), Bool.true_or]

private theorem pass2458 : (mixedCheck b2458 || distinguishes numericPairs b2458 || distinguishes (singletonReturnSignature [32]) b2458) = true := by
  rw [baseline2458, Bool.true_or]

def b2459 : Bucket := ([2706, 371, 1131], [[7, 7, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2459 : b2459.2.all (fun w => decide (numericShortKey w = b2459.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2459 : (mixedCheck b2459 || distinguishes numericPairs b2459) = true := by
  rw [show mixedCheck b2459 = true from (numericMixedCheck_eq b2459).symm.trans (by decide +kernel : numericMixedCheck b2459 = true), Bool.true_or]

private theorem pass2459 : (mixedCheck b2459 || distinguishes numericPairs b2459 || distinguishes (singletonReturnSignature [32]) b2459) = true := by
  rw [baseline2459, Bool.true_or]

def b2460 : Bucket := ([2707, 350, 1101], [[6, 4, 4, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2460 : b2460.2.all (fun w => decide (numericShortKey w = b2460.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2460 : (mixedCheck b2460 || distinguishes numericPairs b2460) = true := by
  rw [show mixedCheck b2460 = true from (numericMixedCheck_eq b2460).symm.trans (by decide +kernel : numericMixedCheck b2460 = true), Bool.true_or]

private theorem pass2460 : (mixedCheck b2460 || distinguishes numericPairs b2460 || distinguishes (singletonReturnSignature [32]) b2460) = true := by
  rw [baseline2460, Bool.true_or]

def b2461 : Bucket := ([2707, 369, 1103], [[7, 6, 6, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2461 : b2461.2.all (fun w => decide (numericShortKey w = b2461.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2461 : (mixedCheck b2461 || distinguishes numericPairs b2461) = true := by
  rw [show mixedCheck b2461 = true from (numericMixedCheck_eq b2461).symm.trans (by decide +kernel : numericMixedCheck b2461 = true), Bool.true_or]

private theorem pass2461 : (mixedCheck b2461 || distinguishes numericPairs b2461 || distinguishes (singletonReturnSignature [32]) b2461) = true := by
  rw [baseline2461, Bool.true_or]

def b2462 : Bucket := ([2709, 311, 902], [[7, 5, 5, 5, 5, 4, 4, 2]])

private theorem hs2462 : b2462.2.all (fun w => decide (numericShortKey w = b2462.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2462 : (mixedCheck b2462 || distinguishes numericPairs b2462) = true := by
  rw [show mixedCheck b2462 = true from (numericMixedCheck_eq b2462).symm.trans (by decide +kernel : numericMixedCheck b2462 = true), Bool.true_or]

private theorem pass2462 : (mixedCheck b2462 || distinguishes numericPairs b2462 || distinguishes (singletonReturnSignature [32]) b2462) = true := by
  rw [baseline2462, Bool.true_or]

def b2463 : Bucket := ([2710, 352, 1160], [[8, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs2463 : b2463.2.all (fun w => decide (numericShortKey w = b2463.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2463 : (mixedCheck b2463 || distinguishes numericPairs b2463) = true := by
  rw [show mixedCheck b2463 = true from (numericMixedCheck_eq b2463).symm.trans (by decide +kernel : numericMixedCheck b2463 = true), Bool.true_or]

private theorem pass2463 : (mixedCheck b2463 || distinguishes numericPairs b2463 || distinguishes (singletonReturnSignature [32]) b2463) = true := by
  rw [baseline2463, Bool.true_or]

def b2464 : Bucket := ([2710, 361, 1186], [[9, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs2464 : b2464.2.all (fun w => decide (numericShortKey w = b2464.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2464 : (mixedCheck b2464 || distinguishes numericPairs b2464) = true := by
  rw [show mixedCheck b2464 = true from (numericMixedCheck_eq b2464).symm.trans (by decide +kernel : numericMixedCheck b2464 = true), Bool.true_or]

private theorem pass2464 : (mixedCheck b2464 || distinguishes numericPairs b2464 || distinguishes (singletonReturnSignature [32]) b2464) = true := by
  rw [baseline2464, Bool.true_or]

def b2465 : Bucket := ([2710, 376, 1204], [[9, 9, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs2465 : b2465.2.all (fun w => decide (numericShortKey w = b2465.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2465 : (mixedCheck b2465 || distinguishes numericPairs b2465) = true := by
  rw [show mixedCheck b2465 = true from (numericMixedCheck_eq b2465).symm.trans (by decide +kernel : numericMixedCheck b2465 = true), Bool.true_or]

private theorem pass2465 : (mixedCheck b2465 || distinguishes numericPairs b2465 || distinguishes (singletonReturnSignature [32]) b2465) = true := by
  rw [baseline2465, Bool.true_or]

def b2466 : Bucket := ([2710, 388, 1258], [[13, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2466 : b2466.2.all (fun w => decide (numericShortKey w = b2466.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2466 : (mixedCheck b2466 || distinguishes numericPairs b2466) = true := by
  rw [show mixedCheck b2466 = true from (numericMixedCheck_eq b2466).symm.trans (by decide +kernel : numericMixedCheck b2466 = true), Bool.true_or]

private theorem pass2466 : (mixedCheck b2466 || distinguishes numericPairs b2466 || distinguishes (singletonReturnSignature [32]) b2466) = true := by
  rw [baseline2466, Bool.true_or]

def b2467 : Bucket := ([2711, 327, 985], [[5, 5, 5, 4, 4, 4, 4, 2, 1, 1, 1, 1]])

private theorem hs2467 : b2467.2.all (fun w => decide (numericShortKey w = b2467.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2467 : (mixedCheck b2467 || distinguishes numericPairs b2467) = true := by
  rw [show mixedCheck b2467 = true from (numericMixedCheck_eq b2467).symm.trans (by decide +kernel : numericMixedCheck b2467 = true), Bool.true_or]

private theorem pass2467 : (mixedCheck b2467 || distinguishes numericPairs b2467 || distinguishes (singletonReturnSignature [32]) b2467) = true := by
  rw [baseline2467, Bool.true_or]

def b2468 : Bucket := ([2711, 375, 1245], [[10, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2468 : b2468.2.all (fun w => decide (numericShortKey w = b2468.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2468 : (mixedCheck b2468 || distinguishes numericPairs b2468) = true := by
  rw [show mixedCheck b2468 = true from (numericMixedCheck_eq b2468).symm.trans (by decide +kernel : numericMixedCheck b2468 = true), Bool.true_or]

private theorem pass2468 : (mixedCheck b2468 || distinguishes numericPairs b2468 || distinguishes (singletonReturnSignature [32]) b2468) = true := by
  rw [baseline2468, Bool.true_or]

def b2469 : Bucket := ([2712, 327, 978], [[5, 4, 4, 4, 3, 3, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs2469 : b2469.2.all (fun w => decide (numericShortKey w = b2469.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2469 : (mixedCheck b2469 || distinguishes numericPairs b2469) = true := by
  rw [show mixedCheck b2469 = true from (numericMixedCheck_eq b2469).symm.trans (by decide +kernel : numericMixedCheck b2469 = true), Bool.true_or]

private theorem pass2469 : (mixedCheck b2469 || distinguishes numericPairs b2469 || distinguishes (singletonReturnSignature [32]) b2469) = true := by
  rw [baseline2469, Bool.true_or]

def b2470 : Bucket := ([2712, 331, 983], [[5, 5, 5, 4, 4, 3, 3, 2, 2, 2, 2]])

private theorem hs2470 : b2470.2.all (fun w => decide (numericShortKey w = b2470.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2470 : (mixedCheck b2470 || distinguishes numericPairs b2470) = true := by
  rw [show mixedCheck b2470 = true from (numericMixedCheck_eq b2470).symm.trans (by decide +kernel : numericMixedCheck b2470 = true), Bool.true_or]

private theorem pass2470 : (mixedCheck b2470 || distinguishes numericPairs b2470 || distinguishes (singletonReturnSignature [32]) b2470) = true := by
  rw [baseline2470, Bool.true_or]

def b2471 : Bucket := ([2712, 364, 1218], [[9, 3, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2471 : b2471.2.all (fun w => decide (numericShortKey w = b2471.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2471 : (mixedCheck b2471 || distinguishes numericPairs b2471) = true := by
  rw [show mixedCheck b2471 = true from (numericMixedCheck_eq b2471).symm.trans (by decide +kernel : numericMixedCheck b2471 = true), Bool.true_or]

private theorem pass2471 : (mixedCheck b2471 || distinguishes numericPairs b2471 || distinguishes (singletonReturnSignature [32]) b2471) = true := by
  rw [baseline2471, Bool.true_or]

def b2472 : Bucket := ([2713, 360, 1063], [[6, 6, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2472 : b2472.2.all (fun w => decide (numericShortKey w = b2472.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2472 : (mixedCheck b2472 || distinguishes numericPairs b2472) = true := by
  rw [show mixedCheck b2472 = true from (numericMixedCheck_eq b2472).symm.trans (by decide +kernel : numericMixedCheck b2472 = true), Bool.true_or]

private theorem pass2472 : (mixedCheck b2472 || distinguishes numericPairs b2472 || distinguishes (singletonReturnSignature [32]) b2472) = true := by
  rw [baseline2472, Bool.true_or]

def b2473 : Bucket := ([2713, 388, 1237], [[12, 9, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2473 : b2473.2.all (fun w => decide (numericShortKey w = b2473.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2473 : (mixedCheck b2473 || distinguishes numericPairs b2473) = true := by
  rw [show mixedCheck b2473 = true from (numericMixedCheck_eq b2473).symm.trans (by decide +kernel : numericMixedCheck b2473 = true), Bool.true_or]

private theorem pass2473 : (mixedCheck b2473 || distinguishes numericPairs b2473 || distinguishes (singletonReturnSignature [32]) b2473) = true := by
  rw [baseline2473, Bool.true_or]

def b2474 : Bucket := ([2714, 337, 1054], [[7, 4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs2474 : b2474.2.all (fun w => decide (numericShortKey w = b2474.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2474 : (mixedCheck b2474 || distinguishes numericPairs b2474) = true := by
  rw [show mixedCheck b2474 = true from (numericMixedCheck_eq b2474).symm.trans (by decide +kernel : numericMixedCheck b2474 = true), Bool.true_or]

private theorem pass2474 : (mixedCheck b2474 || distinguishes numericPairs b2474 || distinguishes (singletonReturnSignature [32]) b2474) = true := by
  rw [baseline2474, Bool.true_or]

def b2475 : Bucket := ([2714, 365, 1096], [[9, 6, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2475 : b2475.2.all (fun w => decide (numericShortKey w = b2475.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2475 : (mixedCheck b2475 || distinguishes numericPairs b2475) = true := by
  rw [show mixedCheck b2475 = true from (numericMixedCheck_eq b2475).symm.trans (by decide +kernel : numericMixedCheck b2475 = true), Bool.true_or]

private theorem pass2475 : (mixedCheck b2475 || distinguishes numericPairs b2475 || distinguishes (singletonReturnSignature [32]) b2475) = true := by
  rw [baseline2475, Bool.true_or]

def b2476 : Bucket := ([2714, 392, 1258], [[14, 6, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2476 : b2476.2.all (fun w => decide (numericShortKey w = b2476.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2476 : (mixedCheck b2476 || distinguishes numericPairs b2476) = true := by
  rw [show mixedCheck b2476 = true from (numericMixedCheck_eq b2476).symm.trans (by decide +kernel : numericMixedCheck b2476 = true), Bool.true_or]

private theorem pass2476 : (mixedCheck b2476 || distinguishes numericPairs b2476 || distinguishes (singletonReturnSignature [32]) b2476) = true := by
  rw [baseline2476, Bool.true_or]

def b2477 : Bucket := ([2715, 328, 954], [[6, 6, 6, 6, 5, 2, 2, 2, 2]])

private theorem hs2477 : b2477.2.all (fun w => decide (numericShortKey w = b2477.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2477 : (mixedCheck b2477 || distinguishes numericPairs b2477) = true := by
  rw [show mixedCheck b2477 = true from (numericMixedCheck_eq b2477).symm.trans (by decide +kernel : numericMixedCheck b2477 = true), Bool.true_or]

private theorem pass2477 : (mixedCheck b2477 || distinguishes numericPairs b2477 || distinguishes (singletonReturnSignature [32]) b2477) = true := by
  rw [baseline2477, Bool.true_or]

def b2478 : Bucket := ([2715, 342, 1032], [[5, 4, 4, 4, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2478 : b2478.2.all (fun w => decide (numericShortKey w = b2478.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2478 : (mixedCheck b2478 || distinguishes numericPairs b2478) = true := by
  rw [show mixedCheck b2478 = true from (numericMixedCheck_eq b2478).symm.trans (by decide +kernel : numericMixedCheck b2478 = true), Bool.true_or]

private theorem pass2478 : (mixedCheck b2478 || distinguishes numericPairs b2478 || distinguishes (singletonReturnSignature [32]) b2478) = true := by
  rw [baseline2478, Bool.true_or]

def b2479 : Bucket := ([2716, 322, 930], [[7, 7, 7, 5, 5, 3, 3]])

private theorem hs2479 : b2479.2.all (fun w => decide (numericShortKey w = b2479.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2479 : (mixedCheck b2479 || distinguishes numericPairs b2479) = true := by
  rw [show mixedCheck b2479 = true from (numericMixedCheck_eq b2479).symm.trans (by decide +kernel : numericMixedCheck b2479 = true), Bool.true_or]

private theorem pass2479 : (mixedCheck b2479 || distinguishes numericPairs b2479 || distinguishes (singletonReturnSignature [32]) b2479) = true := by
  rw [baseline2479, Bool.true_or]

def b2480 : Bucket := ([2716, 324, 968], [[6, 6, 6, 6, 5, 4, 1, 1, 1, 1]])

private theorem hs2480 : b2480.2.all (fun w => decide (numericShortKey w = b2480.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2480 : (mixedCheck b2480 || distinguishes numericPairs b2480) = true := by
  rw [show mixedCheck b2480 = true from (numericMixedCheck_eq b2480).symm.trans (by decide +kernel : numericMixedCheck b2480 = true), Bool.true_or]

private theorem pass2480 : (mixedCheck b2480 || distinguishes numericPairs b2480 || distinguishes (singletonReturnSignature [32]) b2480) = true := by
  rw [baseline2480, Bool.true_or]

def b2481 : Bucket := ([2716, 331, 977], [[5, 5, 4, 4, 4, 3, 2, 2, 2, 2, 2, 2]])

private theorem hs2481 : b2481.2.all (fun w => decide (numericShortKey w = b2481.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2481 : (mixedCheck b2481 || distinguishes numericPairs b2481) = true := by
  rw [show mixedCheck b2481 = true from (numericMixedCheck_eq b2481).symm.trans (by decide +kernel : numericMixedCheck b2481 = true), Bool.true_or]

private theorem pass2481 : (mixedCheck b2481 || distinguishes numericPairs b2481 || distinguishes (singletonReturnSignature [32]) b2481) = true := by
  rw [baseline2481, Bool.true_or]

def b2482 : Bucket := ([2716, 342, 1030], [[5, 5, 5, 5, 5, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs2482 : b2482.2.all (fun w => decide (numericShortKey w = b2482.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2482 : (mixedCheck b2482 || distinguishes numericPairs b2482) = true := by
  rw [show mixedCheck b2482 = true from (numericMixedCheck_eq b2482).symm.trans (by decide +kernel : numericMixedCheck b2482 = true), Bool.true_or]

private theorem pass2482 : (mixedCheck b2482 || distinguishes numericPairs b2482 || distinguishes (singletonReturnSignature [32]) b2482) = true := by
  rw [baseline2482, Bool.true_or]

def b2483 : Bucket := ([2716, 357, 1095], [[5, 5, 5, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2483 : b2483.2.all (fun w => decide (numericShortKey w = b2483.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2483 : (mixedCheck b2483 || distinguishes numericPairs b2483) = true := by
  rw [show mixedCheck b2483 = true from (numericMixedCheck_eq b2483).symm.trans (by decide +kernel : numericMixedCheck b2483 = true), Bool.true_or]

private theorem pass2483 : (mixedCheck b2483 || distinguishes numericPairs b2483 || distinguishes (singletonReturnSignature [32]) b2483) = true := by
  rw [baseline2483, Bool.true_or]

def b2484 : Bucket := ([2716, 357, 1102], [[5, 5, 5, 5, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2484 : b2484.2.all (fun w => decide (numericShortKey w = b2484.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2484 : (mixedCheck b2484 || distinguishes numericPairs b2484) = true := by
  rw [show mixedCheck b2484 = true from (numericMixedCheck_eq b2484).symm.trans (by decide +kernel : numericMixedCheck b2484 = true), Bool.true_or]

private theorem pass2484 : (mixedCheck b2484 || distinguishes numericPairs b2484 || distinguishes (singletonReturnSignature [32]) b2484) = true := by
  rw [baseline2484, Bool.true_or]

def b2485 : Bucket := ([2716, 393, 1325], [[13, 6, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2485 : b2485.2.all (fun w => decide (numericShortKey w = b2485.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2485 : (mixedCheck b2485 || distinguishes numericPairs b2485) = true := by
  rw [show mixedCheck b2485 = true from (numericMixedCheck_eq b2485).symm.trans (by decide +kernel : numericMixedCheck b2485 = true), Bool.true_or]

private theorem pass2485 : (mixedCheck b2485 || distinguishes numericPairs b2485 || distinguishes (singletonReturnSignature [32]) b2485) = true := by
  rw [baseline2485, Bool.true_or]

def b2486 : Bucket := ([2718, 325, 982], [[6, 4, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 1]])

private theorem hs2486 : b2486.2.all (fun w => decide (numericShortKey w = b2486.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2486 : (mixedCheck b2486 || distinguishes numericPairs b2486) = true := by
  rw [show mixedCheck b2486 = true from (numericMixedCheck_eq b2486).symm.trans (by decide +kernel : numericMixedCheck b2486 = true), Bool.true_or]

private theorem pass2486 : (mixedCheck b2486 || distinguishes numericPairs b2486 || distinguishes (singletonReturnSignature [32]) b2486) = true := by
  rw [baseline2486, Bool.true_or]

def b2487 : Bucket := ([2718, 329, 990], [[5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs2487 : b2487.2.all (fun w => decide (numericShortKey w = b2487.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2487 : (mixedCheck b2487 || distinguishes numericPairs b2487) = true := by
  rw [show mixedCheck b2487 = true from (numericMixedCheck_eq b2487).symm.trans (by decide +kernel : numericMixedCheck b2487 = true), Bool.true_or]

private theorem pass2487 : (mixedCheck b2487 || distinguishes numericPairs b2487 || distinguishes (singletonReturnSignature [32]) b2487) = true := by
  rw [baseline2487, Bool.true_or]

def b2488 : Bucket := ([2718, 352, 1163], [[8, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs2488 : b2488.2.all (fun w => decide (numericShortKey w = b2488.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2488 : (mixedCheck b2488 || distinguishes numericPairs b2488) = true := by
  rw [show mixedCheck b2488 = true from (numericMixedCheck_eq b2488).symm.trans (by decide +kernel : numericMixedCheck b2488 = true), Bool.true_or]

private theorem pass2488 : (mixedCheck b2488 || distinguishes numericPairs b2488 || distinguishes (singletonReturnSignature [32]) b2488) = true := by
  rw [baseline2488, Bool.true_or]

def b2489 : Bucket := ([2718, 355, 1165], [[7, 3, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2489 : b2489.2.all (fun w => decide (numericShortKey w = b2489.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2489 : (mixedCheck b2489 || distinguishes numericPairs b2489) = true := by
  rw [show mixedCheck b2489 = true from (numericMixedCheck_eq b2489).symm.trans (by decide +kernel : numericMixedCheck b2489 = true), Bool.true_or]

private theorem pass2489 : (mixedCheck b2489 || distinguishes numericPairs b2489 || distinguishes (singletonReturnSignature [32]) b2489) = true := by
  rw [baseline2489, Bool.true_or]

def b2490 : Bucket := ([2719, 344, 1042], [[5, 5, 4, 4, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2490 : b2490.2.all (fun w => decide (numericShortKey w = b2490.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2490 : (mixedCheck b2490 || distinguishes numericPairs b2490) = true := by
  rw [show mixedCheck b2490 = true from (numericMixedCheck_eq b2490).symm.trans (by decide +kernel : numericMixedCheck b2490 = true), Bool.true_or]

private theorem pass2490 : (mixedCheck b2490 || distinguishes numericPairs b2490 || distinguishes (singletonReturnSignature [32]) b2490) = true := by
  rw [baseline2490, Bool.true_or]

def b2491 : Bucket := ([2719, 365, 1212], [[8, 5, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2491 : b2491.2.all (fun w => decide (numericShortKey w = b2491.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2491 : (mixedCheck b2491 || distinguishes numericPairs b2491) = true := by
  rw [show mixedCheck b2491 = true from (numericMixedCheck_eq b2491).symm.trans (by decide +kernel : numericMixedCheck b2491 = true), Bool.true_or]

private theorem pass2491 : (mixedCheck b2491 || distinguishes numericPairs b2491 || distinguishes (singletonReturnSignature [32]) b2491) = true := by
  rw [baseline2491, Bool.true_or]

def b2492 : Bucket := ([2719, 370, 1136], [[7, 7, 6, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2492 : b2492.2.all (fun w => decide (numericShortKey w = b2492.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2492 : (mixedCheck b2492 || distinguishes numericPairs b2492) = true := by
  rw [show mixedCheck b2492 = true from (numericMixedCheck_eq b2492).symm.trans (by decide +kernel : numericMixedCheck b2492 = true), Bool.true_or]

private theorem pass2492 : (mixedCheck b2492 || distinguishes numericPairs b2492 || distinguishes (singletonReturnSignature [32]) b2492) = true := by
  rw [baseline2492, Bool.true_or]

def b2493 : Bucket := ([2719, 377, 1233], [[12, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs2493 : b2493.2.all (fun w => decide (numericShortKey w = b2493.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2493 : (mixedCheck b2493 || distinguishes numericPairs b2493) = true := by
  rw [show mixedCheck b2493 = true from (numericMixedCheck_eq b2493).symm.trans (by decide +kernel : numericMixedCheck b2493 = true), Bool.true_or]

private theorem pass2493 : (mixedCheck b2493 || distinguishes numericPairs b2493 || distinguishes (singletonReturnSignature [32]) b2493) = true := by
  rw [baseline2493, Bool.true_or]

def b2494 : Bucket := ([2720, 346, 1036], [[7, 7, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs2494 : b2494.2.all (fun w => decide (numericShortKey w = b2494.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2494 : (mixedCheck b2494 || distinguishes numericPairs b2494) = true := by
  rw [show mixedCheck b2494 = true from (numericMixedCheck_eq b2494).symm.trans (by decide +kernel : numericMixedCheck b2494 = true), Bool.true_or]

private theorem pass2494 : (mixedCheck b2494 || distinguishes numericPairs b2494 || distinguishes (singletonReturnSignature [32]) b2494) = true := by
  rw [baseline2494, Bool.true_or]

def b2495 : Bucket := ([2720, 351, 1093], [[5, 5, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2495 : b2495.2.all (fun w => decide (numericShortKey w = b2495.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2495 : (mixedCheck b2495 || distinguishes numericPairs b2495) = true := by
  rw [show mixedCheck b2495 = true from (numericMixedCheck_eq b2495).symm.trans (by decide +kernel : numericMixedCheck b2495 = true), Bool.true_or]

private theorem pass2495 : (mixedCheck b2495 || distinguishes numericPairs b2495 || distinguishes (singletonReturnSignature [32]) b2495) = true := by
  rw [baseline2495, Bool.true_or]

def b2496 : Bucket := ([2720, 358, 1184], [[9, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs2496 : b2496.2.all (fun w => decide (numericShortKey w = b2496.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2496 : (mixedCheck b2496 || distinguishes numericPairs b2496) = true := by
  rw [show mixedCheck b2496 = true from (numericMixedCheck_eq b2496).symm.trans (by decide +kernel : numericMixedCheck b2496 = true), Bool.true_or]

private theorem pass2496 : (mixedCheck b2496 || distinguishes numericPairs b2496 || distinguishes (singletonReturnSignature [32]) b2496) = true := by
  rw [baseline2496, Bool.true_or]

def b2497 : Bucket := ([2721, 303, 880], [[6, 5, 4, 4, 4, 4, 4, 4, 1, 1]])

private theorem hs2497 : b2497.2.all (fun w => decide (numericShortKey w = b2497.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2497 : (mixedCheck b2497 || distinguishes numericPairs b2497) = true := by
  rw [show mixedCheck b2497 = true from (numericMixedCheck_eq b2497).symm.trans (by decide +kernel : numericMixedCheck b2497 = true), Bool.true_or]

private theorem pass2497 : (mixedCheck b2497 || distinguishes numericPairs b2497 || distinguishes (singletonReturnSignature [32]) b2497) = true := by
  rw [baseline2497, Bool.true_or]

def b2498 : Bucket := ([2721, 373, 1239], [[12, 3, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1], [12, 8, 8, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2498 : b2498.2.all (fun w => decide (numericShortKey w = b2498.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2498 : (mixedCheck b2498 || distinguishes numericPairs b2498) = true := by
  rw [show mixedCheck b2498 = true from (numericMixedCheck_eq b2498).symm.trans (by decide +kernel : numericMixedCheck b2498 = true), Bool.true_or]

private theorem pass2498 : (mixedCheck b2498 || distinguishes numericPairs b2498 || distinguishes (singletonReturnSignature [32]) b2498) = true := by
  rw [baseline2498, Bool.true_or]

def b2499 : Bucket := ([2721, 380, 1253], [[11, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2499 : b2499.2.all (fun w => decide (numericShortKey w = b2499.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2499 : (mixedCheck b2499 || distinguishes numericPairs b2499) = true := by
  rw [show mixedCheck b2499 = true from (numericMixedCheck_eq b2499).symm.trans (by decide +kernel : numericMixedCheck b2499 = true), Bool.true_or]

private theorem pass2499 : (mixedCheck b2499 || distinguishes numericPairs b2499 || distinguishes (singletonReturnSignature [32]) b2499) = true := by
  rw [baseline2499, Bool.true_or]

def b2500 : Bucket := ([2722, 317, 906], [[6, 5, 5, 5, 4, 3, 3, 3, 3]])

private theorem hs2500 : b2500.2.all (fun w => decide (numericShortKey w = b2500.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2500 : (mixedCheck b2500 || distinguishes numericPairs b2500) = true := by
  rw [show mixedCheck b2500 = true from (numericMixedCheck_eq b2500).symm.trans (by decide +kernel : numericMixedCheck b2500 = true), Bool.true_or]

private theorem pass2500 : (mixedCheck b2500 || distinguishes numericPairs b2500 || distinguishes (singletonReturnSignature [32]) b2500) = true := by
  rw [baseline2500, Bool.true_or]

def b2501 : Bucket := ([2722, 325, 972], [[5, 5, 5, 4, 4, 4, 3, 3, 2, 1, 1]])

private theorem hs2501 : b2501.2.all (fun w => decide (numericShortKey w = b2501.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2501 : (mixedCheck b2501 || distinguishes numericPairs b2501) = true := by
  rw [show mixedCheck b2501 = true from (numericMixedCheck_eq b2501).symm.trans (by decide +kernel : numericMixedCheck b2501 = true), Bool.true_or]

private theorem pass2501 : (mixedCheck b2501 || distinguishes numericPairs b2501 || distinguishes (singletonReturnSignature [32]) b2501) = true := by
  rw [baseline2501, Bool.true_or]

def b2502 : Bucket := ([2723, 384, 1209], [[10, 9, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2502 : b2502.2.all (fun w => decide (numericShortKey w = b2502.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2502 : (mixedCheck b2502 || distinguishes numericPairs b2502) = true := by
  rw [show mixedCheck b2502 = true from (numericMixedCheck_eq b2502).symm.trans (by decide +kernel : numericMixedCheck b2502 = true), Bool.true_or]

private theorem pass2502 : (mixedCheck b2502 || distinguishes numericPairs b2502 || distinguishes (singletonReturnSignature [32]) b2502) = true := by
  rw [baseline2502, Bool.true_or]

def b2503 : Bucket := ([2724, 370, 1112], [[7, 7, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2503 : b2503.2.all (fun w => decide (numericShortKey w = b2503.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2503 : (mixedCheck b2503 || distinguishes numericPairs b2503) = true := by
  rw [show mixedCheck b2503 = true from (numericMixedCheck_eq b2503).symm.trans (by decide +kernel : numericMixedCheck b2503 = true), Bool.true_or]

private theorem pass2503 : (mixedCheck b2503 || distinguishes numericPairs b2503 || distinguishes (singletonReturnSignature [32]) b2503) = true := by
  rw [baseline2503, Bool.true_or]

def b2504 : Bucket := ([2725, 389, 1245], [[12, 8, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2504 : b2504.2.all (fun w => decide (numericShortKey w = b2504.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2504 : (mixedCheck b2504 || distinguishes numericPairs b2504) = true := by
  rw [show mixedCheck b2504 = true from (numericMixedCheck_eq b2504).symm.trans (by decide +kernel : numericMixedCheck b2504 = true), Bool.true_or]

private theorem pass2504 : (mixedCheck b2504 || distinguishes numericPairs b2504 || distinguishes (singletonReturnSignature [32]) b2504) = true := by
  rw [baseline2504, Bool.true_or]

def b2505 : Bucket := ([2726, 341, 1033], [[5, 4, 4, 4, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs2505 : b2505.2.all (fun w => decide (numericShortKey w = b2505.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2505 : (mixedCheck b2505 || distinguishes numericPairs b2505) = true := by
  rw [show mixedCheck b2505 = true from (numericMixedCheck_eq b2505).symm.trans (by decide +kernel : numericMixedCheck b2505 = true), Bool.true_or]

private theorem pass2505 : (mixedCheck b2505 || distinguishes numericPairs b2505 || distinguishes (singletonReturnSignature [32]) b2505) = true := by
  rw [baseline2505, Bool.true_or]

def b2506 : Bucket := ([2728, 315, 913], [[7, 5, 5, 5, 5, 4, 3, 3]])

private theorem hs2506 : b2506.2.all (fun w => decide (numericShortKey w = b2506.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2506 : (mixedCheck b2506 || distinguishes numericPairs b2506) = true := by
  rw [show mixedCheck b2506 = true from (numericMixedCheck_eq b2506).symm.trans (by decide +kernel : numericMixedCheck b2506 = true), Bool.true_or]

private theorem pass2506 : (mixedCheck b2506 || distinguishes numericPairs b2506 || distinguishes (singletonReturnSignature [32]) b2506) = true := by
  rw [baseline2506, Bool.true_or]

def b2507 : Bucket := ([2729, 336, 1006], [[5, 5, 4, 4, 4, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs2507 : b2507.2.all (fun w => decide (numericShortKey w = b2507.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2507 : (mixedCheck b2507 || distinguishes numericPairs b2507) = true := by
  rw [show mixedCheck b2507 = true from (numericMixedCheck_eq b2507).symm.trans (by decide +kernel : numericMixedCheck b2507 = true), Bool.true_or]

private theorem pass2507 : (mixedCheck b2507 || distinguishes numericPairs b2507 || distinguishes (singletonReturnSignature [32]) b2507) = true := by
  rw [baseline2507, Bool.true_or]

def b2508 : Bucket := ([2730, 320, 947], [[6, 4, 4, 4, 4, 4, 4, 2, 2, 2, 1]])

private theorem hs2508 : b2508.2.all (fun w => decide (numericShortKey w = b2508.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2508 : (mixedCheck b2508 || distinguishes numericPairs b2508) = true := by
  rw [show mixedCheck b2508 = true from (numericMixedCheck_eq b2508).symm.trans (by decide +kernel : numericMixedCheck b2508 = true), Bool.true_or]

private theorem pass2508 : (mixedCheck b2508 || distinguishes numericPairs b2508 || distinguishes (singletonReturnSignature [32]) b2508) = true := by
  rw [baseline2508, Bool.true_or]

def b2509 : Bucket := ([2730, 325, 960], [[6, 5, 5, 5, 5, 5, 1, 1, 1, 1, 1, 1], [6, 6, 6, 6, 6, 2, 1, 1, 1, 1, 1]])

private theorem hs2509 : b2509.2.all (fun w => decide (numericShortKey w = b2509.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2509 : (mixedCheck b2509 || distinguishes numericPairs b2509) = true := by
  have pass : numericMixedCheck b2509 = true :=
    numericMixedCheck_of_doubleton (a := [6, 5, 5, 5, 5, 5, 1, 1, 1, 1, 1, 1]) (b := [6, 6, 6, 6, 6, 2, 1, 1, 1, 1, 1]) rfl
      ((numericEmptyRows_ne_of_list_corner_return [6, 6, 6, 6, 6, 2, 1, 1, 1, 1, 1] [6, 5, 5, 5, 5, 5, 1, 1, 1, 1, 1, 1] 34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm)
  rw [← numericMixedCheck_eq b2509, pass, Bool.true_or]

private theorem pass2509 : (mixedCheck b2509 || distinguishes numericPairs b2509 || distinguishes (singletonReturnSignature [32]) b2509) = true := by
  rw [baseline2509, Bool.true_or]

def b2510 : Bucket := ([2730, 336, 1006], [[5, 4, 4, 4, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs2510 : b2510.2.all (fun w => decide (numericShortKey w = b2510.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2510 : (mixedCheck b2510 || distinguishes numericPairs b2510) = true := by
  rw [show mixedCheck b2510 = true from (numericMixedCheck_eq b2510).symm.trans (by decide +kernel : numericMixedCheck b2510 = true), Bool.true_or]

private theorem pass2510 : (mixedCheck b2510 || distinguishes numericPairs b2510 || distinguishes (singletonReturnSignature [32]) b2510) = true := by
  rw [baseline2510, Bool.true_or]

def b2511 : Bucket := ([2730, 346, 1045], [[5, 5, 5, 5, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2511 : b2511.2.all (fun w => decide (numericShortKey w = b2511.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2511 : (mixedCheck b2511 || distinguishes numericPairs b2511) = true := by
  rw [show mixedCheck b2511 = true from (numericMixedCheck_eq b2511).symm.trans (by decide +kernel : numericMixedCheck b2511 = true), Bool.true_or]

private theorem pass2511 : (mixedCheck b2511 || distinguishes numericPairs b2511 || distinguishes (singletonReturnSignature [32]) b2511) = true := by
  rw [baseline2511, Bool.true_or]

def b2512 : Bucket := ([2730, 358, 1189], [[8, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2512 : b2512.2.all (fun w => decide (numericShortKey w = b2512.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2512 : (mixedCheck b2512 || distinguishes numericPairs b2512) = true := by
  rw [show mixedCheck b2512 = true from (numericMixedCheck_eq b2512).symm.trans (by decide +kernel : numericMixedCheck b2512 = true), Bool.true_or]

private theorem pass2512 : (mixedCheck b2512 || distinguishes numericPairs b2512 || distinguishes (singletonReturnSignature [32]) b2512) = true := by
  rw [baseline2512, Bool.true_or]

def b2513 : Bucket := ([2730, 364, 1208], [[8, 3, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2513 : b2513.2.all (fun w => decide (numericShortKey w = b2513.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2513 : (mixedCheck b2513 || distinguishes numericPairs b2513) = true := by
  rw [show mixedCheck b2513 = true from (numericMixedCheck_eq b2513).symm.trans (by decide +kernel : numericMixedCheck b2513 = true), Bool.true_or]

private theorem pass2513 : (mixedCheck b2513 || distinguishes numericPairs b2513 || distinguishes (singletonReturnSignature [32]) b2513) = true := by
  rw [baseline2513, Bool.true_or]

def b2514 : Bucket := ([2730, 378, 1224], [[12, 11, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2514 : b2514.2.all (fun w => decide (numericShortKey w = b2514.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2514 : (mixedCheck b2514 || distinguishes numericPairs b2514) = true := by
  rw [show mixedCheck b2514 = true from (numericMixedCheck_eq b2514).symm.trans (by decide +kernel : numericMixedCheck b2514 = true), Bool.true_or]

private theorem pass2514 : (mixedCheck b2514 || distinguishes numericPairs b2514 || distinguishes (singletonReturnSignature [32]) b2514) = true := by
  rw [baseline2514, Bool.true_or]

def b2515 : Bucket := ([2731, 319, 924], [[7, 7, 6, 6, 5, 3, 3], [7, 7, 7, 5, 5, 4, 2]])

private theorem hs2515 : b2515.2.all (fun w => decide (numericShortKey w = b2515.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2515 : (mixedCheck b2515 || distinguishes numericPairs b2515) = true := by
  rw [show mixedCheck b2515 = true from (numericMixedCheck_eq b2515).symm.trans (by decide +kernel : numericMixedCheck b2515 = true), Bool.true_or]

private theorem pass2515 : (mixedCheck b2515 || distinguishes numericPairs b2515 || distinguishes (singletonReturnSignature [32]) b2515) = true := by
  rw [baseline2515, Bool.true_or]

def b2516 : Bucket := ([2731, 324, 968], [[5, 5, 4, 4, 4, 4, 4, 2, 2, 1, 1, 1]])

private theorem hs2516 : b2516.2.all (fun w => decide (numericShortKey w = b2516.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2516 : (mixedCheck b2516 || distinguishes numericPairs b2516) = true := by
  rw [show mixedCheck b2516 = true from (numericMixedCheck_eq b2516).symm.trans (by decide +kernel : numericMixedCheck b2516 = true), Bool.true_or]

private theorem pass2516 : (mixedCheck b2516 || distinguishes numericPairs b2516 || distinguishes (singletonReturnSignature [32]) b2516) = true := by
  rw [baseline2516, Bool.true_or]

def b2517 : Bucket := ([2731, 329, 984], [[5, 5, 5, 5, 4, 3, 3, 3, 2, 1, 1]])

private theorem hs2517 : b2517.2.all (fun w => decide (numericShortKey w = b2517.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2517 : (mixedCheck b2517 || distinguishes numericPairs b2517) = true := by
  rw [show mixedCheck b2517 = true from (numericMixedCheck_eq b2517).symm.trans (by decide +kernel : numericMixedCheck b2517 = true), Bool.true_or]

private theorem pass2517 : (mixedCheck b2517 || distinguishes numericPairs b2517 || distinguishes (singletonReturnSignature [32]) b2517) = true := by
  rw [baseline2517, Bool.true_or]

def b2518 : Bucket := ([2731, 358, 1117], [[6, 6, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2518 : b2518.2.all (fun w => decide (numericShortKey w = b2518.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2518 : (mixedCheck b2518 || distinguishes numericPairs b2518) = true := by
  rw [show mixedCheck b2518 = true from (numericMixedCheck_eq b2518).symm.trans (by decide +kernel : numericMixedCheck b2518 = true), Bool.true_or]

private theorem pass2518 : (mixedCheck b2518 || distinguishes numericPairs b2518 || distinguishes (singletonReturnSignature [32]) b2518) = true := by
  rw [baseline2518, Bool.true_or]

def b2519 : Bucket := ([2731, 364, 1076], [[6, 6, 6, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2519 : b2519.2.all (fun w => decide (numericShortKey w = b2519.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2519 : (mixedCheck b2519 || distinguishes numericPairs b2519) = true := by
  rw [show mixedCheck b2519 = true from (numericMixedCheck_eq b2519).symm.trans (by decide +kernel : numericMixedCheck b2519 = true), Bool.true_or]

private theorem pass2519 : (mixedCheck b2519 || distinguishes numericPairs b2519 || distinguishes (singletonReturnSignature [32]) b2519) = true := by
  rw [baseline2519, Bool.true_or]

def b2520 : Bucket := ([2731, 373, 1204], [[9, 6, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2520 : b2520.2.all (fun w => decide (numericShortKey w = b2520.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2520 : (mixedCheck b2520 || distinguishes numericPairs b2520) = true := by
  rw [show mixedCheck b2520 = true from (numericMixedCheck_eq b2520).symm.trans (by decide +kernel : numericMixedCheck b2520 = true), Bool.true_or]

private theorem pass2520 : (mixedCheck b2520 || distinguishes numericPairs b2520 || distinguishes (singletonReturnSignature [32]) b2520) = true := by
  rw [baseline2520, Bool.true_or]

def b2521 : Bucket := ([2731, 374, 1239], [[11, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs2521 : b2521.2.all (fun w => decide (numericShortKey w = b2521.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2521 : (mixedCheck b2521 || distinguishes numericPairs b2521) = true := by
  rw [show mixedCheck b2521 = true from (numericMixedCheck_eq b2521).symm.trans (by decide +kernel : numericMixedCheck b2521 = true), Bool.true_or]

private theorem pass2521 : (mixedCheck b2521 || distinguishes numericPairs b2521 || distinguishes (singletonReturnSignature [32]) b2521) = true := by
  rw [baseline2521, Bool.true_or]

def b2522 : Bucket := ([2732, 348, 1058], [[7, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2522 : b2522.2.all (fun w => decide (numericShortKey w = b2522.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2522 : (mixedCheck b2522 || distinguishes numericPairs b2522) = true := by
  rw [show mixedCheck b2522 = true from (numericMixedCheck_eq b2522).symm.trans (by decide +kernel : numericMixedCheck b2522 = true), Bool.true_or]

private theorem pass2522 : (mixedCheck b2522 || distinguishes numericPairs b2522 || distinguishes (singletonReturnSignature [32]) b2522) = true := by
  rw [baseline2522, Bool.true_or]

def b2523 : Bucket := ([2733, 313, 896], [[6, 5, 5, 5, 5, 4, 3, 3, 1]])

private theorem hs2523 : b2523.2.all (fun w => decide (numericShortKey w = b2523.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2523 : (mixedCheck b2523 || distinguishes numericPairs b2523) = true := by
  rw [show mixedCheck b2523 = true from (numericMixedCheck_eq b2523).symm.trans (by decide +kernel : numericMixedCheck b2523 = true), Bool.true_or]

private theorem pass2523 : (mixedCheck b2523 || distinguishes numericPairs b2523 || distinguishes (singletonReturnSignature [32]) b2523) = true := by
  rw [baseline2523, Bool.true_or]

def b2524 : Bucket := ([2733, 352, 1078], [[5, 5, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2524 : b2524.2.all (fun w => decide (numericShortKey w = b2524.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2524 : (mixedCheck b2524 || distinguishes numericPairs b2524) = true := by
  rw [show mixedCheck b2524 = true from (numericMixedCheck_eq b2524).symm.trans (by decide +kernel : numericMixedCheck b2524 = true), Bool.true_or]

private theorem pass2524 : (mixedCheck b2524 || distinguishes numericPairs b2524 || distinguishes (singletonReturnSignature [32]) b2524) = true := by
  rw [baseline2524, Bool.true_or]

def b2525 : Bucket := ([2735, 320, 926], [[7, 7, 6, 6, 4, 4, 3], [7, 7, 7, 6, 4, 4, 2]])

private theorem hs2525 : b2525.2.all (fun w => decide (numericShortKey w = b2525.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2525 : (mixedCheck b2525 || distinguishes numericPairs b2525) = true := by
  rw [show mixedCheck b2525 = true from (numericMixedCheck_eq b2525).symm.trans (by decide +kernel : numericMixedCheck b2525 = true), Bool.true_or]

private theorem pass2525 : (mixedCheck b2525 || distinguishes numericPairs b2525 || distinguishes (singletonReturnSignature [32]) b2525) = true := by
  rw [baseline2525, Bool.true_or]

def b2526 : Bucket := ([2735, 321, 941], [[7, 7, 4, 4, 4, 4, 4, 3]])

private theorem hs2526 : b2526.2.all (fun w => decide (numericShortKey w = b2526.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2526 : (mixedCheck b2526 || distinguishes numericPairs b2526) = true := by
  rw [show mixedCheck b2526 = true from (numericMixedCheck_eq b2526).symm.trans (by decide +kernel : numericMixedCheck b2526 = true), Bool.true_or]

private theorem pass2526 : (mixedCheck b2526 || distinguishes numericPairs b2526 || distinguishes (singletonReturnSignature [32]) b2526) = true := by
  rw [baseline2526, Bool.true_or]

def b2527 : Bucket := ([2735, 332, 1005], [[5, 5, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs2527 : b2527.2.all (fun w => decide (numericShortKey w = b2527.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2527 : (mixedCheck b2527 || distinguishes numericPairs b2527) = true := by
  rw [show mixedCheck b2527 = true from (numericMixedCheck_eq b2527).symm.trans (by decide +kernel : numericMixedCheck b2527 = true), Bool.true_or]

private theorem pass2527 : (mixedCheck b2527 || distinguishes numericPairs b2527 || distinguishes (singletonReturnSignature [32]) b2527) = true := by
  rw [baseline2527, Bool.true_or]

def b2528 : Bucket := ([2735, 363, 1204], [[8, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2528 : b2528.2.all (fun w => decide (numericShortKey w = b2528.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2528 : (mixedCheck b2528 || distinguishes numericPairs b2528) = true := by
  rw [show mixedCheck b2528 = true from (numericMixedCheck_eq b2528).symm.trans (by decide +kernel : numericMixedCheck b2528 = true), Bool.true_or]

private theorem pass2528 : (mixedCheck b2528 || distinguishes numericPairs b2528 || distinguishes (singletonReturnSignature [32]) b2528) = true := by
  rw [baseline2528, Bool.true_or]

def b2529 : Bucket := ([2735, 387, 1244], [[11, 9, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2529 : b2529.2.all (fun w => decide (numericShortKey w = b2529.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2529 : (mixedCheck b2529 || distinguishes numericPairs b2529) = true := by
  rw [show mixedCheck b2529 = true from (numericMixedCheck_eq b2529).symm.trans (by decide +kernel : numericMixedCheck b2529 = true), Bool.true_or]

private theorem pass2529 : (mixedCheck b2529 || distinguishes numericPairs b2529 || distinguishes (singletonReturnSignature [32]) b2529) = true := by
  rw [baseline2529, Bool.true_or]

def b2530 : Bucket := ([2736, 323, 933], [[7, 7, 7, 5, 4, 4, 3], [7, 7, 7, 6, 4, 3, 3]])

private theorem hs2530 : b2530.2.all (fun w => decide (numericShortKey w = b2530.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2530 : (mixedCheck b2530 || distinguishes numericPairs b2530) = true := by
  rw [show mixedCheck b2530 = true from (numericMixedCheck_eq b2530).symm.trans (by decide +kernel : numericMixedCheck b2530 = true), Bool.true_or]

private theorem pass2530 : (mixedCheck b2530 || distinguishes numericPairs b2530 || distinguishes (singletonReturnSignature [32]) b2530) = true := by
  rw [baseline2530, Bool.true_or]

def b2531 : Bucket := ([2736, 329, 989], [[5, 5, 4, 4, 4, 4, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs2531 : b2531.2.all (fun w => decide (numericShortKey w = b2531.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2531 : (mixedCheck b2531 || distinguishes numericPairs b2531) = true := by
  rw [show mixedCheck b2531 = true from (numericMixedCheck_eq b2531).symm.trans (by decide +kernel : numericMixedCheck b2531 = true), Bool.true_or]

private theorem pass2531 : (mixedCheck b2531 || distinguishes numericPairs b2531 || distinguishes (singletonReturnSignature [32]) b2531) = true := by
  rw [baseline2531, Bool.true_or]

def b2532 : Bucket := ([2736, 331, 983], [[5, 5, 4, 4, 4, 4, 2, 2, 2, 2, 2, 1]])

private theorem hs2532 : b2532.2.all (fun w => decide (numericShortKey w = b2532.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2532 : (mixedCheck b2532 || distinguishes numericPairs b2532) = true := by
  rw [show mixedCheck b2532 = true from (numericMixedCheck_eq b2532).symm.trans (by decide +kernel : numericMixedCheck b2532 = true), Bool.true_or]

private theorem pass2532 : (mixedCheck b2532 || distinguishes numericPairs b2532 || distinguishes (singletonReturnSignature [32]) b2532) = true := by
  rw [baseline2532, Bool.true_or]

def b2533 : Bucket := ([2736, 340, 1062], [[5, 5, 3, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs2533 : b2533.2.all (fun w => decide (numericShortKey w = b2533.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2533 : (mixedCheck b2533 || distinguishes numericPairs b2533) = true := by
  rw [show mixedCheck b2533 = true from (numericMixedCheck_eq b2533).symm.trans (by decide +kernel : numericMixedCheck b2533 = true), Bool.true_or]

private theorem pass2533 : (mixedCheck b2533 || distinguishes numericPairs b2533 || distinguishes (singletonReturnSignature [32]) b2533) = true := by
  rw [baseline2533, Bool.true_or]

def b2534 : Bucket := ([2736, 345, 1051], [[5, 5, 5, 5, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2534 : b2534.2.all (fun w => decide (numericShortKey w = b2534.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2534 : (mixedCheck b2534 || distinguishes numericPairs b2534) = true := by
  rw [show mixedCheck b2534 = true from (numericMixedCheck_eq b2534).symm.trans (by decide +kernel : numericMixedCheck b2534 = true), Bool.true_or]

private theorem pass2534 : (mixedCheck b2534 || distinguishes numericPairs b2534 || distinguishes (singletonReturnSignature [32]) b2534) = true := by
  rw [baseline2534, Bool.true_or]

def b2535 : Bucket := ([2736, 350, 1058], [[6, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2535 : b2535.2.all (fun w => decide (numericShortKey w = b2535.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2535 : (mixedCheck b2535 || distinguishes numericPairs b2535) = true := by
  rw [show mixedCheck b2535 = true from (numericMixedCheck_eq b2535).symm.trans (by decide +kernel : numericMixedCheck b2535 = true), Bool.true_or]

private theorem pass2535 : (mixedCheck b2535 || distinguishes numericPairs b2535 || distinguishes (singletonReturnSignature [32]) b2535) = true := by
  rw [baseline2535, Bool.true_or]

def b2536 : Bucket := ([2736, 390, 1210], [[15, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2536 : b2536.2.all (fun w => decide (numericShortKey w = b2536.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2536 : (mixedCheck b2536 || distinguishes numericPairs b2536) = true := by
  rw [show mixedCheck b2536 = true from (numericMixedCheck_eq b2536).symm.trans (by decide +kernel : numericMixedCheck b2536 = true), Bool.true_or]

private theorem pass2536 : (mixedCheck b2536 || distinguishes numericPairs b2536 || distinguishes (singletonReturnSignature [32]) b2536) = true := by
  rw [baseline2536, Bool.true_or]

def b2537 : Bucket := ([2737, 384, 1235], [[12, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2537 : b2537.2.all (fun w => decide (numericShortKey w = b2537.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2537 : (mixedCheck b2537 || distinguishes numericPairs b2537) = true := by
  rw [show mixedCheck b2537 = true from (numericMixedCheck_eq b2537).symm.trans (by decide +kernel : numericMixedCheck b2537 = true), Bool.true_or]

private theorem pass2537 : (mixedCheck b2537 || distinguishes numericPairs b2537 || distinguishes (singletonReturnSignature [32]) b2537) = true := by
  rw [baseline2537, Bool.true_or]

def b2538 : Bucket := ([2740, 329, 995], [[5, 4, 4, 3, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs2538 : b2538.2.all (fun w => decide (numericShortKey w = b2538.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2538 : (mixedCheck b2538 || distinguishes numericPairs b2538) = true := by
  rw [show mixedCheck b2538 = true from (numericMixedCheck_eq b2538).symm.trans (by decide +kernel : numericMixedCheck b2538 = true), Bool.true_or]

private theorem pass2538 : (mixedCheck b2538 || distinguishes numericPairs b2538 || distinguishes (singletonReturnSignature [32]) b2538) = true := by
  rw [baseline2538, Bool.true_or]

def b2539 : Bucket := ([2740, 343, 1064], [[8, 8, 7, 7, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2539 : b2539.2.all (fun w => decide (numericShortKey w = b2539.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2539 : (mixedCheck b2539 || distinguishes numericPairs b2539) = true := by
  rw [show mixedCheck b2539 = true from (numericMixedCheck_eq b2539).symm.trans (by decide +kernel : numericMixedCheck b2539 = true), Bool.true_or]

private theorem pass2539 : (mixedCheck b2539 || distinguishes numericPairs b2539 || distinguishes (singletonReturnSignature [32]) b2539) = true := by
  rw [baseline2539, Bool.true_or]

def b2540 : Bucket := ([2741, 329, 987], [[5, 5, 5, 5, 4, 4, 3, 2, 2, 1, 1]])

private theorem hs2540 : b2540.2.all (fun w => decide (numericShortKey w = b2540.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2540 : (mixedCheck b2540 || distinguishes numericPairs b2540) = true := by
  rw [show mixedCheck b2540 = true from (numericMixedCheck_eq b2540).symm.trans (by decide +kernel : numericMixedCheck b2540 = true), Bool.true_or]

private theorem pass2540 : (mixedCheck b2540 || distinguishes numericPairs b2540 || distinguishes (singletonReturnSignature [32]) b2540) = true := by
  rw [baseline2540, Bool.true_or]

def b2541 : Bucket := ([2741, 329, 988], [[5, 4, 4, 4, 4, 3, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs2541 : b2541.2.all (fun w => decide (numericShortKey w = b2541.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2541 : (mixedCheck b2541 || distinguishes numericPairs b2541) = true := by
  rw [show mixedCheck b2541 = true from (numericMixedCheck_eq b2541).symm.trans (by decide +kernel : numericMixedCheck b2541 = true), Bool.true_or]

private theorem pass2541 : (mixedCheck b2541 || distinguishes numericPairs b2541 || distinguishes (singletonReturnSignature [32]) b2541) = true := by
  rw [baseline2541, Bool.true_or]

def b2542 : Bucket := ([2741, 353, 1061], [[6, 4, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2542 : b2542.2.all (fun w => decide (numericShortKey w = b2542.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2542 : (mixedCheck b2542 || distinguishes numericPairs b2542) = true := by
  rw [show mixedCheck b2542 = true from (numericMixedCheck_eq b2542).symm.trans (by decide +kernel : numericMixedCheck b2542 = true), Bool.true_or]

private theorem pass2542 : (mixedCheck b2542 || distinguishes numericPairs b2542 || distinguishes (singletonReturnSignature [32]) b2542) = true := by
  rw [baseline2542, Bool.true_or]

def b2543 : Bucket := ([2741, 363, 1199], [[10, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs2543 : b2543.2.all (fun w => decide (numericShortKey w = b2543.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2543 : (mixedCheck b2543 || distinguishes numericPairs b2543) = true := by
  rw [show mixedCheck b2543 = true from (numericMixedCheck_eq b2543).symm.trans (by decide +kernel : numericMixedCheck b2543 = true), Bool.true_or]

private theorem pass2543 : (mixedCheck b2543 || distinguishes numericPairs b2543 || distinguishes (singletonReturnSignature [32]) b2543) = true := by
  rw [baseline2543, Bool.true_or]

def b2544 : Bucket := ([2742, 343, 1074], [[6, 5, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2544 : b2544.2.all (fun w => decide (numericShortKey w = b2544.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2544 : (mixedCheck b2544 || distinguishes numericPairs b2544) = true := by
  rw [show mixedCheck b2544 = true from (numericMixedCheck_eq b2544).symm.trans (by decide +kernel : numericMixedCheck b2544 = true), Bool.true_or]

private theorem pass2544 : (mixedCheck b2544 || distinguishes numericPairs b2544 || distinguishes (singletonReturnSignature [32]) b2544) = true := by
  rw [baseline2544, Bool.true_or]

def b2545 : Bucket := ([2742, 388, 1252], [[11, 8, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2545 : b2545.2.all (fun w => decide (numericShortKey w = b2545.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2545 : (mixedCheck b2545 || distinguishes numericPairs b2545) = true := by
  rw [show mixedCheck b2545 = true from (numericMixedCheck_eq b2545).symm.trans (by decide +kernel : numericMixedCheck b2545 = true), Bool.true_or]

private theorem pass2545 : (mixedCheck b2545 || distinguishes numericPairs b2545 || distinguishes (singletonReturnSignature [32]) b2545) = true := by
  rw [baseline2545, Bool.true_or]

def b2546 : Bucket := ([2742, 388, 1276], [[11, 7, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2546 : b2546.2.all (fun w => decide (numericShortKey w = b2546.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2546 : (mixedCheck b2546 || distinguishes numericPairs b2546) = true := by
  rw [show mixedCheck b2546 = true from (numericMixedCheck_eq b2546).symm.trans (by decide +kernel : numericMixedCheck b2546 = true), Bool.true_or]

private theorem pass2546 : (mixedCheck b2546 || distinguishes numericPairs b2546 || distinguishes (singletonReturnSignature [32]) b2546) = true := by
  rw [baseline2546, Bool.true_or]

def b2547 : Bucket := ([2743, 362, 1101], [[8, 5, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2547 : b2547.2.all (fun w => decide (numericShortKey w = b2547.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2547 : (mixedCheck b2547 || distinguishes numericPairs b2547) = true := by
  rw [show mixedCheck b2547 = true from (numericMixedCheck_eq b2547).symm.trans (by decide +kernel : numericMixedCheck b2547 = true), Bool.true_or]

private theorem pass2547 : (mixedCheck b2547 || distinguishes numericPairs b2547 || distinguishes (singletonReturnSignature [32]) b2547) = true := by
  rw [baseline2547, Bool.true_or]

def b2548 : Bucket := ([2743, 372, 1199], [[9, 8, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs2548 : b2548.2.all (fun w => decide (numericShortKey w = b2548.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2548 : (mixedCheck b2548 || distinguishes numericPairs b2548) = true := by
  rw [show mixedCheck b2548 = true from (numericMixedCheck_eq b2548).symm.trans (by decide +kernel : numericMixedCheck b2548 = true), Bool.true_or]

private theorem pass2548 : (mixedCheck b2548 || distinguishes numericPairs b2548 || distinguishes (singletonReturnSignature [32]) b2548) = true := by
  rw [baseline2548, Bool.true_or]

def b2549 : Bucket := ([2743, 373, 1254], [[10, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2549 : b2549.2.all (fun w => decide (numericShortKey w = b2549.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2549 : (mixedCheck b2549 || distinguishes numericPairs b2549) = true := by
  rw [show mixedCheck b2549 = true from (numericMixedCheck_eq b2549).symm.trans (by decide +kernel : numericMixedCheck b2549 = true), Bool.true_or]

private theorem pass2549 : (mixedCheck b2549 || distinguishes numericPairs b2549 || distinguishes (singletonReturnSignature [32]) b2549) = true := by
  rw [baseline2549, Bool.true_or]

def b2550 : Bucket := ([2744, 314, 912], [[6, 6, 6, 6, 6, 3, 2, 1, 1]])

private theorem hs2550 : b2550.2.all (fun w => decide (numericShortKey w = b2550.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2550 : (mixedCheck b2550 || distinguishes numericPairs b2550) = true := by
  rw [show mixedCheck b2550 = true from (numericMixedCheck_eq b2550).symm.trans (by decide +kernel : numericMixedCheck b2550 = true), Bool.true_or]

private theorem pass2550 : (mixedCheck b2550 || distinguishes numericPairs b2550 || distinguishes (singletonReturnSignature [32]) b2550) = true := by
  rw [baseline2550, Bool.true_or]

def b2551 : Bucket := ([2744, 355, 1050], [[6, 4, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2551 : b2551.2.all (fun w => decide (numericShortKey w = b2551.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2551 : (mixedCheck b2551 || distinguishes numericPairs b2551) = true := by
  rw [show mixedCheck b2551 = true from (numericMixedCheck_eq b2551).symm.trans (by decide +kernel : numericMixedCheck b2551 = true), Bool.true_or]

private theorem pass2551 : (mixedCheck b2551 || distinguishes numericPairs b2551 || distinguishes (singletonReturnSignature [32]) b2551) = true := by
  rw [baseline2551, Bool.true_or]

def b2552 : Bucket := ([2744, 355, 1070], [[6, 6, 5, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2552 : b2552.2.all (fun w => decide (numericShortKey w = b2552.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2552 : (mixedCheck b2552 || distinguishes numericPairs b2552) = true := by
  rw [show mixedCheck b2552 = true from (numericMixedCheck_eq b2552).symm.trans (by decide +kernel : numericMixedCheck b2552 = true), Bool.true_or]

private theorem pass2552 : (mixedCheck b2552 || distinguishes numericPairs b2552 || distinguishes (singletonReturnSignature [32]) b2552) = true := by
  rw [baseline2552, Bool.true_or]

def b2553 : Bucket := ([2744, 362, 1196], [[10, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs2553 : b2553.2.all (fun w => decide (numericShortKey w = b2553.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2553 : (mixedCheck b2553 || distinguishes numericPairs b2553) = true := by
  rw [show mixedCheck b2553 = true from (numericMixedCheck_eq b2553).symm.trans (by decide +kernel : numericMixedCheck b2553 = true), Bool.true_or]

private theorem pass2553 : (mixedCheck b2553 || distinguishes numericPairs b2553 || distinguishes (singletonReturnSignature [32]) b2553) = true := by
  rw [baseline2553, Bool.true_or]

def b2554 : Bucket := ([2744, 371, 1138], [[8, 5, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2554 : b2554.2.all (fun w => decide (numericShortKey w = b2554.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2554 : (mixedCheck b2554 || distinguishes numericPairs b2554) = true := by
  rw [show mixedCheck b2554 = true from (numericMixedCheck_eq b2554).symm.trans (by decide +kernel : numericMixedCheck b2554 = true), Bool.true_or]

private theorem pass2554 : (mixedCheck b2554 || distinguishes numericPairs b2554 || distinguishes (singletonReturnSignature [32]) b2554) = true := by
  rw [baseline2554, Bool.true_or]

def b2555 : Bucket := ([2744, 386, 1285], [[12, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2555 : b2555.2.all (fun w => decide (numericShortKey w = b2555.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2555 : (mixedCheck b2555 || distinguishes numericPairs b2555) = true := by
  rw [show mixedCheck b2555 = true from (numericMixedCheck_eq b2555).symm.trans (by decide +kernel : numericMixedCheck b2555 = true), Bool.true_or]

private theorem pass2555 : (mixedCheck b2555 || distinguishes numericPairs b2555 || distinguishes (singletonReturnSignature [32]) b2555) = true := by
  rw [baseline2555, Bool.true_or]

def b2556 : Bucket := ([2745, 365, 1111], [[9, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2556 : b2556.2.all (fun w => decide (numericShortKey w = b2556.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2556 : (mixedCheck b2556 || distinguishes numericPairs b2556) = true := by
  rw [show mixedCheck b2556 = true from (numericMixedCheck_eq b2556).symm.trans (by decide +kernel : numericMixedCheck b2556 = true), Bool.true_or]

private theorem pass2556 : (mixedCheck b2556 || distinguishes numericPairs b2556 || distinguishes (singletonReturnSignature [32]) b2556) = true := by
  rw [baseline2556, Bool.true_or]

def b2557 : Bucket := ([2745, 375, 1261], [[10, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2557 : b2557.2.all (fun w => decide (numericShortKey w = b2557.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2557 : (mixedCheck b2557 || distinguishes numericPairs b2557) = true := by
  rw [show mixedCheck b2557 = true from (numericMixedCheck_eq b2557).symm.trans (by decide +kernel : numericMixedCheck b2557 = true), Bool.true_or]

private theorem pass2557 : (mixedCheck b2557 || distinguishes numericPairs b2557 || distinguishes (singletonReturnSignature [32]) b2557) = true := by
  rw [baseline2557, Bool.true_or]

def b2558 : Bucket := ([2746, 356, 1100], [[5, 5, 5, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2558 : b2558.2.all (fun w => decide (numericShortKey w = b2558.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2558 : (mixedCheck b2558 || distinguishes numericPairs b2558) = true := by
  rw [show mixedCheck b2558 = true from (numericMixedCheck_eq b2558).symm.trans (by decide +kernel : numericMixedCheck b2558 = true), Bool.true_or]

private theorem pass2558 : (mixedCheck b2558 || distinguishes numericPairs b2558 || distinguishes (singletonReturnSignature [32]) b2558) = true := by
  rw [baseline2558, Bool.true_or]

def b2559 : Bucket := ([2746, 357, 1056], [[6, 5, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2559 : b2559.2.all (fun w => decide (numericShortKey w = b2559.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2559 : (mixedCheck b2559 || distinguishes numericPairs b2559) = true := by
  rw [show mixedCheck b2559 = true from (numericMixedCheck_eq b2559).symm.trans (by decide +kernel : numericMixedCheck b2559 = true), Bool.true_or]

private theorem pass2559 : (mixedCheck b2559 || distinguishes numericPairs b2559 || distinguishes (singletonReturnSignature [32]) b2559) = true := by
  rw [baseline2559, Bool.true_or]

def chunk19 : List Bucket := [b2432, b2433, b2434, b2435, b2436, b2437, b2438, b2439, b2440, b2441, b2442, b2443, b2444, b2445, b2446, b2447, b2448, b2449, b2450, b2451, b2452, b2453, b2454, b2455, b2456, b2457, b2458, b2459, b2460, b2461, b2462, b2463, b2464, b2465, b2466, b2467, b2468, b2469, b2470, b2471, b2472, b2473, b2474, b2475, b2476, b2477, b2478, b2479, b2480, b2481, b2482, b2483, b2484, b2485, b2486, b2487, b2488, b2489, b2490, b2491, b2492, b2493, b2494, b2495, b2496, b2497, b2498, b2499, b2500, b2501, b2502, b2503, b2504, b2505, b2506, b2507, b2508, b2509, b2510, b2511, b2512, b2513, b2514, b2515, b2516, b2517, b2518, b2519, b2520, b2521, b2522, b2523, b2524, b2525, b2526, b2527, b2528, b2529, b2530, b2531, b2532, b2533, b2534, b2535, b2536, b2537, b2538, b2539, b2540, b2541, b2542, b2543, b2544, b2545, b2546, b2547, b2548, b2549, b2550, b2551, b2552, b2553, b2554, b2555, b2556, b2557, b2558, b2559]

theorem chunk19_checks : chunk19.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnSignature [32]) g) = true := by
  simp only [chunk19, List.all_cons, List.all_nil, Bool.true_and, pass2432, pass2433, pass2434, pass2435, pass2436, pass2437, pass2438, pass2439, pass2440, pass2441, pass2442, pass2443, pass2444, pass2445, pass2446, pass2447, pass2448, pass2449, pass2450, pass2451, pass2452, pass2453, pass2454, pass2455, pass2456, pass2457, pass2458, pass2459, pass2460, pass2461, pass2462, pass2463, pass2464, pass2465, pass2466, pass2467, pass2468, pass2469, pass2470, pass2471, pass2472, pass2473, pass2474, pass2475, pass2476, pass2477, pass2478, pass2479, pass2480, pass2481, pass2482, pass2483, pass2484, pass2485, pass2486, pass2487, pass2488, pass2489, pass2490, pass2491, pass2492, pass2493, pass2494, pass2495, pass2496, pass2497, pass2498, pass2499, pass2500, pass2501, pass2502, pass2503, pass2504, pass2505, pass2506, pass2507, pass2508, pass2509, pass2510, pass2511, pass2512, pass2513, pass2514, pass2515, pass2516, pass2517, pass2518, pass2519, pass2520, pass2521, pass2522, pass2523, pass2524, pass2525, pass2526, pass2527, pass2528, pass2529, pass2530, pass2531, pass2532, pass2533, pass2534, pass2535, pass2536, pass2537, pass2538, pass2539, pass2540, pass2541, pass2542, pass2543, pass2544, pass2545, pass2546, pass2547, pass2548, pass2549, pass2550, pass2551, pass2552, pass2553, pass2554, pass2555, pass2556, pass2557, pass2558, pass2559]

theorem chunk19_keys : chunk19.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk19, List.all_cons, List.all_nil, Bool.true_and, hs2432, hs2433, hs2434, hs2435, hs2436, hs2437, hs2438, hs2439, hs2440, hs2441, hs2442, hs2443, hs2444, hs2445, hs2446, hs2447, hs2448, hs2449, hs2450, hs2451, hs2452, hs2453, hs2454, hs2455, hs2456, hs2457, hs2458, hs2459, hs2460, hs2461, hs2462, hs2463, hs2464, hs2465, hs2466, hs2467, hs2468, hs2469, hs2470, hs2471, hs2472, hs2473, hs2474, hs2475, hs2476, hs2477, hs2478, hs2479, hs2480, hs2481, hs2482, hs2483, hs2484, hs2485, hs2486, hs2487, hs2488, hs2489, hs2490, hs2491, hs2492, hs2493, hs2494, hs2495, hs2496, hs2497, hs2498, hs2499, hs2500, hs2501, hs2502, hs2503, hs2504, hs2505, hs2506, hs2507, hs2508, hs2509, hs2510, hs2511, hs2512, hs2513, hs2514, hs2515, hs2516, hs2517, hs2518, hs2519, hs2520, hs2521, hs2522, hs2523, hs2524, hs2525, hs2526, hs2527, hs2528, hs2529, hs2530, hs2531, hs2532, hs2533, hs2534, hs2535, hs2536, hs2537, hs2538, hs2539, hs2540, hs2541, hs2542, hs2543, hs2544, hs2545, hs2546, hs2547, hs2548, hs2549, hs2550, hs2551, hs2552, hs2553, hs2554, hs2555, hs2556, hs2557, hs2558, hs2559]

end AllDiagrams.NumericCompact37
