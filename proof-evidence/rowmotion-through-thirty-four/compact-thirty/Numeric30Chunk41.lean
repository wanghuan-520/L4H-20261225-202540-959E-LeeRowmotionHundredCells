import PeriodPrefix

namespace AllDiagrams.NumericCompact30

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b2624 : Bucket := ([2185, 260, 802], [[10, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1], [10, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2624 : b2624.2.all (fun w => decide (numericShortKey w = b2624.1)) = true := by decide +kernel

private theorem pass2624 : (mixedCheck b2624 || distinguishes numericPairs b2624) = true := by
  have pass : numericMixedCheck b2624 = true :=
    numericMixedCheck_of_doubleton (a := [10, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]) (b := [10, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]) rfl
      ((numericEmptyRows_ne_of_return [10, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1] [10, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1] 135 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm)
  rw [← numericMixedCheck_eq b2624, pass, Bool.true_or]

def b2625 : Bucket := ([2189, 253, 763], [[8, 7, 4, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2625 : b2625.2.all (fun w => decide (numericShortKey w = b2625.1)) = true := by decide +kernel

private theorem pass2625 : (mixedCheck b2625 || distinguishes numericPairs b2625) = true := by
  rw [show mixedCheck b2625 = true from (numericMixedCheck_eq b2625).symm.trans (by decide +kernel : numericMixedCheck b2625 = true), Bool.true_or]

def b2626 : Bucket := ([2189, 253, 764], [[8, 7, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2626 : b2626.2.all (fun w => decide (numericShortKey w = b2626.1)) = true := by decide +kernel

private theorem pass2626 : (mixedCheck b2626 || distinguishes numericPairs b2626) = true := by
  rw [show mixedCheck b2626 = true from (numericMixedCheck_eq b2626).symm.trans (by decide +kernel : numericMixedCheck b2626 = true), Bool.true_or]

def b2627 : Bucket := ([2190, 246, 724], [[7, 7, 4, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs2627 : b2627.2.all (fun w => decide (numericShortKey w = b2627.1)) = true := by decide +kernel

private theorem pass2627 : (mixedCheck b2627 || distinguishes numericPairs b2627) = true := by
  rw [show mixedCheck b2627 = true from (numericMixedCheck_eq b2627).symm.trans (by decide +kernel : numericMixedCheck b2627 = true), Bool.true_or]

def b2628 : Bucket := ([2191, 245, 725], [[8, 6, 6, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs2628 : b2628.2.all (fun w => decide (numericShortKey w = b2628.1)) = true := by decide +kernel

private theorem pass2628 : (mixedCheck b2628 || distinguishes numericPairs b2628) = true := by
  rw [show mixedCheck b2628 = true from (numericMixedCheck_eq b2628).symm.trans (by decide +kernel : numericMixedCheck b2628 = true), Bool.true_or]

def b2629 : Bucket := ([2191, 256, 793], [[10, 5, 5, 2, 2, 2, 1, 1, 1, 1], [10, 6, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs2629 : b2629.2.all (fun w => decide (numericShortKey w = b2629.1)) = true := by decide +kernel

private theorem pass2629 : (mixedCheck b2629 || distinguishes numericPairs b2629) = true := by
  rw [show mixedCheck b2629 = true from (numericMixedCheck_eq b2629).symm.trans (by decide +kernel : numericMixedCheck b2629 = true), Bool.true_or]

def b2630 : Bucket := ([2193, 249, 738], [[7, 7, 4, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2630 : b2630.2.all (fun w => decide (numericShortKey w = b2630.1)) = true := by decide +kernel

private theorem pass2630 : (mixedCheck b2630 || distinguishes numericPairs b2630) = true := by
  rw [show mixedCheck b2630 = true from (numericMixedCheck_eq b2630).symm.trans (by decide +kernel : numericMixedCheck b2630 = true), Bool.true_or]

def b2631 : Bucket := ([2193, 258, 801], [[10, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2631 : b2631.2.all (fun w => decide (numericShortKey w = b2631.1)) = true := by decide +kernel

private theorem pass2631 : (mixedCheck b2631 || distinguishes numericPairs b2631) = true := by
  rw [show mixedCheck b2631 = true from (numericMixedCheck_eq b2631).symm.trans (by decide +kernel : numericMixedCheck b2631 = true), Bool.true_or]

def b2632 : Bucket := ([2196, 258, 795], [[10, 5, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs2632 : b2632.2.all (fun w => decide (numericShortKey w = b2632.1)) = true := by decide +kernel

private theorem pass2632 : (mixedCheck b2632 || distinguishes numericPairs b2632) = true := by
  rw [show mixedCheck b2632 = true from (numericMixedCheck_eq b2632).symm.trans (by decide +kernel : numericMixedCheck b2632 = true), Bool.true_or]

def b2633 : Bucket := ([2197, 256, 782], [[9, 7, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2633 : b2633.2.all (fun w => decide (numericShortKey w = b2633.1)) = true := by decide +kernel

private theorem pass2633 : (mixedCheck b2633 || distinguishes numericPairs b2633) = true := by
  rw [show mixedCheck b2633 = true from (numericMixedCheck_eq b2633).symm.trans (by decide +kernel : numericMixedCheck b2633 = true), Bool.true_or]

def b2634 : Bucket := ([2199, 252, 764], [[8, 6, 5, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2634 : b2634.2.all (fun w => decide (numericShortKey w = b2634.1)) = true := by decide +kernel

private theorem pass2634 : (mixedCheck b2634 || distinguishes numericPairs b2634) = true := by
  rw [show mixedCheck b2634 = true from (numericMixedCheck_eq b2634).symm.trans (by decide +kernel : numericMixedCheck b2634 = true), Bool.true_or]

def b2635 : Bucket := ([2201, 240, 707], [[7, 5, 5, 4, 3, 2, 1, 1, 1, 1]])

private theorem hs2635 : b2635.2.all (fun w => decide (numericShortKey w = b2635.1)) = true := by decide +kernel

private theorem pass2635 : (mixedCheck b2635 || distinguishes numericPairs b2635) = true := by
  rw [show mixedCheck b2635 = true from (numericMixedCheck_eq b2635).symm.trans (by decide +kernel : numericMixedCheck b2635 = true), Bool.true_or]

def b2636 : Bucket := ([2202, 249, 756], [[8, 5, 3, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs2636 : b2636.2.all (fun w => decide (numericShortKey w = b2636.1)) = true := by decide +kernel

private theorem pass2636 : (mixedCheck b2636 || distinguishes numericPairs b2636) = true := by
  rw [show mixedCheck b2636 = true from (numericMixedCheck_eq b2636).symm.trans (by decide +kernel : numericMixedCheck b2636 = true), Bool.true_or]

def b2637 : Bucket := ([2202, 261, 807], [[11, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1], [11, 6, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2637 : b2637.2.all (fun w => decide (numericShortKey w = b2637.1)) = true := by decide +kernel

private theorem pass2637 : (mixedCheck b2637 || distinguishes numericPairs b2637) = true := by
  rw [show mixedCheck b2637 = true from (numericMixedCheck_eq b2637).symm.trans (by decide +kernel : numericMixedCheck b2637 = true), Bool.true_or]

def b2638 : Bucket := ([2204, 254, 785], [[9, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs2638 : b2638.2.all (fun w => decide (numericShortKey w = b2638.1)) = true := by decide +kernel

private theorem pass2638 : (mixedCheck b2638 || distinguishes numericPairs b2638) = true := by
  rw [show mixedCheck b2638 = true from (numericMixedCheck_eq b2638).symm.trans (by decide +kernel : numericMixedCheck b2638 = true), Bool.true_or]

def b2639 : Bucket := ([2205, 254, 765], [[8, 5, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2639 : b2639.2.all (fun w => decide (numericShortKey w = b2639.1)) = true := by decide +kernel

private theorem pass2639 : (mixedCheck b2639 || distinguishes numericPairs b2639) = true := by
  rw [show mixedCheck b2639 = true from (numericMixedCheck_eq b2639).symm.trans (by decide +kernel : numericMixedCheck b2639 = true), Bool.true_or]

def b2640 : Bucket := ([2206, 245, 729], [[7, 5, 5, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs2640 : b2640.2.all (fun w => decide (numericShortKey w = b2640.1)) = true := by decide +kernel

private theorem pass2640 : (mixedCheck b2640 || distinguishes numericPairs b2640) = true := by
  rw [show mixedCheck b2640 = true from (numericMixedCheck_eq b2640).symm.trans (by decide +kernel : numericMixedCheck b2640 = true), Bool.true_or]

def b2641 : Bucket := ([2207, 258, 793], [[9, 6, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2641 : b2641.2.all (fun w => decide (numericShortKey w = b2641.1)) = true := by decide +kernel

private theorem pass2641 : (mixedCheck b2641 || distinguishes numericPairs b2641) = true := by
  rw [show mixedCheck b2641 = true from (numericMixedCheck_eq b2641).symm.trans (by decide +kernel : numericMixedCheck b2641 = true), Bool.true_or]

def b2642 : Bucket := ([2214, 261, 810], [[11, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1], [11, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2642 : b2642.2.all (fun w => decide (numericShortKey w = b2642.1)) = true := by decide +kernel

private theorem pass2642 : (mixedCheck b2642 || distinguishes numericPairs b2642) = true := by
  rw [show mixedCheck b2642 = true from (numericMixedCheck_eq b2642).symm.trans (by decide +kernel : numericMixedCheck b2642 = true), Bool.true_or]

def b2643 : Bucket := ([2217, 239, 706], [[7, 5, 4, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs2643 : b2643.2.all (fun w => decide (numericShortKey w = b2643.1)) = true := by decide +kernel

private theorem pass2643 : (mixedCheck b2643 || distinguishes numericPairs b2643) = true := by
  rw [show mixedCheck b2643 = true from (numericMixedCheck_eq b2643).symm.trans (by decide +kernel : numericMixedCheck b2643 = true), Bool.true_or]

def b2644 : Bucket := ([2217, 258, 794], [[9, 6, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2644 : b2644.2.all (fun w => decide (numericShortKey w = b2644.1)) = true := by decide +kernel

private theorem pass2644 : (mixedCheck b2644 || distinguishes numericPairs b2644) = true := by
  rw [show mixedCheck b2644 = true from (numericMixedCheck_eq b2644).symm.trans (by decide +kernel : numericMixedCheck b2644 = true), Bool.true_or]

def b2645 : Bucket := ([2220, 256, 787], [[9, 6, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs2645 : b2645.2.all (fun w => decide (numericShortKey w = b2645.1)) = true := by decide +kernel

private theorem pass2645 : (mixedCheck b2645 || distinguishes numericPairs b2645) = true := by
  rw [show mixedCheck b2645 = true from (numericMixedCheck_eq b2645).symm.trans (by decide +kernel : numericMixedCheck b2645 = true), Bool.true_or]

def b2646 : Bucket := ([2222, 250, 759], [[9, 6, 5, 2, 2, 2, 2, 1, 1], [9, 7, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs2646 : b2646.2.all (fun w => decide (numericShortKey w = b2646.1)) = true := by decide +kernel

private theorem pass2646 : (mixedCheck b2646 || distinguishes numericPairs b2646) = true := by
  rw [show mixedCheck b2646 = true from (numericMixedCheck_eq b2646).symm.trans (by decide +kernel : numericMixedCheck b2646 = true), Bool.true_or]

def b2647 : Bucket := ([2224, 255, 781], [[9, 6, 5, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2647 : b2647.2.all (fun w => decide (numericShortKey w = b2647.1)) = true := by decide +kernel

private theorem pass2647 : (mixedCheck b2647 || distinguishes numericPairs b2647) = true := by
  rw [show mixedCheck b2647 = true from (numericMixedCheck_eq b2647).symm.trans (by decide +kernel : numericMixedCheck b2647 = true), Bool.true_or]

def b2648 : Bucket := ([2227, 250, 748], [[7, 5, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2648 : b2648.2.all (fun w => decide (numericShortKey w = b2648.1)) = true := by decide +kernel

private theorem pass2648 : (mixedCheck b2648 || distinguishes numericPairs b2648) = true := by
  rw [show mixedCheck b2648 = true from (numericMixedCheck_eq b2648).symm.trans (by decide +kernel : numericMixedCheck b2648 = true), Bool.true_or]

def b2649 : Bucket := ([2227, 251, 764], [[9, 5, 3, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs2649 : b2649.2.all (fun w => decide (numericShortKey w = b2649.1)) = true := by decide +kernel

private theorem pass2649 : (mixedCheck b2649 || distinguishes numericPairs b2649) = true := by
  rw [show mixedCheck b2649 = true from (numericMixedCheck_eq b2649).symm.trans (by decide +kernel : numericMixedCheck b2649 = true), Bool.true_or]

def b2650 : Bucket := ([2229, 245, 733], [[7, 5, 4, 4, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs2650 : b2650.2.all (fun w => decide (numericShortKey w = b2650.1)) = true := by decide +kernel

private theorem pass2650 : (mixedCheck b2650 || distinguishes numericPairs b2650) = true := by
  rw [show mixedCheck b2650 = true from (numericMixedCheck_eq b2650).symm.trans (by decide +kernel : numericMixedCheck b2650 = true), Bool.true_or]

def b2651 : Bucket := ([2229, 248, 745], [[8, 7, 4, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs2651 : b2651.2.all (fun w => decide (numericShortKey w = b2651.1)) = true := by decide +kernel

private theorem pass2651 : (mixedCheck b2651 || distinguishes numericPairs b2651) = true := by
  rw [show mixedCheck b2651 = true from (numericMixedCheck_eq b2651).symm.trans (by decide +kernel : numericMixedCheck b2651 = true), Bool.true_or]

def b2652 : Bucket := ([2230, 246, 734], [[7, 5, 5, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs2652 : b2652.2.all (fun w => decide (numericShortKey w = b2652.1)) = true := by decide +kernel

private theorem pass2652 : (mixedCheck b2652 || distinguishes numericPairs b2652) = true := by
  rw [show mixedCheck b2652 = true from (numericMixedCheck_eq b2652).symm.trans (by decide +kernel : numericMixedCheck b2652 = true), Bool.true_or]

def b2653 : Bucket := ([2231, 251, 772], [[9, 5, 5, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs2653 : b2653.2.all (fun w => decide (numericShortKey w = b2653.1)) = true := by decide +kernel

private theorem pass2653 : (mixedCheck b2653 || distinguishes numericPairs b2653) = true := by
  rw [show mixedCheck b2653 = true from (numericMixedCheck_eq b2653).symm.trans (by decide +kernel : numericMixedCheck b2653 = true), Bool.true_or]

def b2654 : Bucket := ([2235, 250, 765], [[9, 5, 5, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs2654 : b2654.2.all (fun w => decide (numericShortKey w = b2654.1)) = true := by decide +kernel

private theorem pass2654 : (mixedCheck b2654 || distinguishes numericPairs b2654) = true := by
  rw [show mixedCheck b2654 = true from (numericMixedCheck_eq b2654).symm.trans (by decide +kernel : numericMixedCheck b2654 = true), Bool.true_or]

def b2655 : Bucket := ([2236, 252, 769], [[9, 7, 5, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2655 : b2655.2.all (fun w => decide (numericShortKey w = b2655.1)) = true := by decide +kernel

private theorem pass2655 : (mixedCheck b2655 || distinguishes numericPairs b2655) = true := by
  rw [show mixedCheck b2655 = true from (numericMixedCheck_eq b2655).symm.trans (by decide +kernel : numericMixedCheck b2655 = true), Bool.true_or]

def b2656 : Bucket := ([2237, 243, 727], [[8, 5, 5, 4, 2, 2, 2, 1, 1]])

private theorem hs2656 : b2656.2.all (fun w => decide (numericShortKey w = b2656.1)) = true := by decide +kernel

private theorem pass2656 : (mixedCheck b2656 || distinguishes numericPairs b2656) = true := by
  rw [show mixedCheck b2656 = true from (numericMixedCheck_eq b2656).symm.trans (by decide +kernel : numericMixedCheck b2656 = true), Bool.true_or]

def b2657 : Bucket := ([2237, 244, 729], [[8, 7, 5, 3, 3, 1, 1, 1, 1]])

private theorem hs2657 : b2657.2.all (fun w => decide (numericShortKey w = b2657.1)) = true := by decide +kernel

private theorem pass2657 : (mixedCheck b2657 || distinguishes numericPairs b2657) = true := by
  rw [show mixedCheck b2657 = true from (numericMixedCheck_eq b2657).symm.trans (by decide +kernel : numericMixedCheck b2657 = true), Bool.true_or]

def b2658 : Bucket := ([2240, 247, 739], [[7, 6, 4, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2658 : b2658.2.all (fun w => decide (numericShortKey w = b2658.1)) = true := by decide +kernel

private theorem pass2658 : (mixedCheck b2658 || distinguishes numericPairs b2658) = true := by
  rw [show mixedCheck b2658 = true from (numericMixedCheck_eq b2658).symm.trans (by decide +kernel : numericMixedCheck b2658 = true), Bool.true_or]

def b2659 : Bucket := ([2240, 250, 767], [[9, 5, 4, 4, 3, 1, 1, 1, 1, 1]])

private theorem hs2659 : b2659.2.all (fun w => decide (numericShortKey w = b2659.1)) = true := by decide +kernel

private theorem pass2659 : (mixedCheck b2659 || distinguishes numericPairs b2659) = true := by
  rw [show mixedCheck b2659 = true from (numericMixedCheck_eq b2659).symm.trans (by decide +kernel : numericMixedCheck b2659 = true), Bool.true_or]

def b2660 : Bucket := ([2241, 252, 773], [[8, 6, 3, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs2660 : b2660.2.all (fun w => decide (numericShortKey w = b2660.1)) = true := by decide +kernel

private theorem pass2660 : (mixedCheck b2660 || distinguishes numericPairs b2660) = true := by
  rw [show mixedCheck b2660 = true from (numericMixedCheck_eq b2660).symm.trans (by decide +kernel : numericMixedCheck b2660 = true), Bool.true_or]

def b2661 : Bucket := ([2242, 255, 780], [[8, 6, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2661 : b2661.2.all (fun w => decide (numericShortKey w = b2661.1)) = true := by decide +kernel

private theorem pass2661 : (mixedCheck b2661 || distinguishes numericPairs b2661) = true := by
  rw [show mixedCheck b2661 = true from (numericMixedCheck_eq b2661).symm.trans (by decide +kernel : numericMixedCheck b2661 = true), Bool.true_or]

def b2662 : Bucket := ([2245, 244, 721], [[7, 6, 4, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs2662 : b2662.2.all (fun w => decide (numericShortKey w = b2662.1)) = true := by decide +kernel

private theorem pass2662 : (mixedCheck b2662 || distinguishes numericPairs b2662) = true := by
  rw [show mixedCheck b2662 = true from (numericMixedCheck_eq b2662).symm.trans (by decide +kernel : numericMixedCheck b2662 = true), Bool.true_or]

def b2663 : Bucket := ([2245, 244, 727], [[7, 6, 4, 4, 2, 2, 2, 1, 1, 1]])

private theorem hs2663 : b2663.2.all (fun w => decide (numericShortKey w = b2663.1)) = true := by decide +kernel

private theorem pass2663 : (mixedCheck b2663 || distinguishes numericPairs b2663) = true := by
  rw [show mixedCheck b2663 = true from (numericMixedCheck_eq b2663).symm.trans (by decide +kernel : numericMixedCheck b2663 = true), Bool.true_or]

def b2664 : Bucket := ([2245, 246, 727], [[8, 8, 4, 3, 2, 2, 1, 1, 1]])

private theorem hs2664 : b2664.2.all (fun w => decide (numericShortKey w = b2664.1)) = true := by decide +kernel

private theorem pass2664 : (mixedCheck b2664 || distinguishes numericPairs b2664) = true := by
  rw [show mixedCheck b2664 = true from (numericMixedCheck_eq b2664).symm.trans (by decide +kernel : numericMixedCheck b2664 = true), Bool.true_or]

def b2665 : Bucket := ([2246, 251, 760], [[9, 7, 3, 3, 2, 2, 2, 1, 1], [9, 7, 4, 2, 2, 2, 2, 1, 1]])

private theorem hs2665 : b2665.2.all (fun w => decide (numericShortKey w = b2665.1)) = true := by decide +kernel

private theorem pass2665 : (mixedCheck b2665 || distinguishes numericPairs b2665) = true := by
  rw [show mixedCheck b2665 = true from (numericMixedCheck_eq b2665).symm.trans (by decide +kernel : numericMixedCheck b2665 = true), Bool.true_or]

def b2666 : Bucket := ([2246, 257, 793], [[10, 6, 3, 2, 2, 2, 2, 1, 1, 1], [10, 7, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs2666 : b2666.2.all (fun w => decide (numericShortKey w = b2666.1)) = true := by decide +kernel

private theorem pass2666 : (mixedCheck b2666 || distinguishes numericPairs b2666) = true := by
  rw [show mixedCheck b2666 = true from (numericMixedCheck_eq b2666).symm.trans (by decide +kernel : numericMixedCheck b2666 = true), Bool.true_or]

def b2667 : Bucket := ([2247, 242, 719], [[7, 5, 5, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs2667 : b2667.2.all (fun w => decide (numericShortKey w = b2667.1)) = true := by decide +kernel

private theorem pass2667 : (mixedCheck b2667 || distinguishes numericPairs b2667) = true := by
  rw [show mixedCheck b2667 = true from (numericMixedCheck_eq b2667).symm.trans (by decide +kernel : numericMixedCheck b2667 = true), Bool.true_or]

def b2668 : Bucket := ([2248, 258, 793], [[9, 6, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2668 : b2668.2.all (fun w => decide (numericShortKey w = b2668.1)) = true := by decide +kernel

private theorem pass2668 : (mixedCheck b2668 || distinguishes numericPairs b2668) = true := by
  rw [show mixedCheck b2668 = true from (numericMixedCheck_eq b2668).symm.trans (by decide +kernel : numericMixedCheck b2668 = true), Bool.true_or]

def b2669 : Bucket := ([2251, 249, 752], [[8, 7, 4, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs2669 : b2669.2.all (fun w => decide (numericShortKey w = b2669.1)) = true := by decide +kernel

private theorem pass2669 : (mixedCheck b2669 || distinguishes numericPairs b2669) = true := by
  rw [show mixedCheck b2669 = true from (numericMixedCheck_eq b2669).symm.trans (by decide +kernel : numericMixedCheck b2669 = true), Bool.true_or]

def b2670 : Bucket := ([2252, 244, 729], [[7, 5, 4, 4, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs2670 : b2670.2.all (fun w => decide (numericShortKey w = b2670.1)) = true := by decide +kernel

private theorem pass2670 : (mixedCheck b2670 || distinguishes numericPairs b2670) = true := by
  rw [show mixedCheck b2670 = true from (numericMixedCheck_eq b2670).symm.trans (by decide +kernel : numericMixedCheck b2670 = true), Bool.true_or]

def b2671 : Bucket := ([2254, 256, 784], [[9, 7, 4, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2671 : b2671.2.all (fun w => decide (numericShortKey w = b2671.1)) = true := by decide +kernel

private theorem pass2671 : (mixedCheck b2671 || distinguishes numericPairs b2671) = true := by
  rw [show mixedCheck b2671 = true from (numericMixedCheck_eq b2671).symm.trans (by decide +kernel : numericMixedCheck b2671 = true), Bool.true_or]

def b2672 : Bucket := ([2255, 243, 721], [[7, 6, 5, 4, 2, 2, 1, 1, 1, 1]])

private theorem hs2672 : b2672.2.all (fun w => decide (numericShortKey w = b2672.1)) = true := by decide +kernel

private theorem pass2672 : (mixedCheck b2672 || distinguishes numericPairs b2672) = true := by
  rw [show mixedCheck b2672 = true from (numericMixedCheck_eq b2672).symm.trans (by decide +kernel : numericMixedCheck b2672 = true), Bool.true_or]

def b2673 : Bucket := ([2256, 242, 709], [[8, 7, 4, 3, 3, 2, 2, 1], [8, 7, 5, 3, 2, 2, 2, 1]])

private theorem hs2673 : b2673.2.all (fun w => decide (numericShortKey w = b2673.1)) = true := by decide +kernel

private theorem pass2673 : (mixedCheck b2673 || distinguishes numericPairs b2673) = true := by
  rw [show mixedCheck b2673 = true from (numericMixedCheck_eq b2673).symm.trans (by decide +kernel : numericMixedCheck b2673 = true), Bool.true_or]

def b2674 : Bucket := ([2259, 239, 703], [[7, 6, 4, 4, 3, 2, 2, 1, 1]])

private theorem hs2674 : b2674.2.all (fun w => decide (numericShortKey w = b2674.1)) = true := by decide +kernel

private theorem pass2674 : (mixedCheck b2674 || distinguishes numericPairs b2674) = true := by
  rw [show mixedCheck b2674 = true from (numericMixedCheck_eq b2674).symm.trans (by decide +kernel : numericMixedCheck b2674 = true), Bool.true_or]

def b2675 : Bucket := ([2259, 247, 750], [[8, 6, 4, 4, 3, 1, 1, 1, 1, 1]])

private theorem hs2675 : b2675.2.all (fun w => decide (numericShortKey w = b2675.1)) = true := by decide +kernel

private theorem pass2675 : (mixedCheck b2675 || distinguishes numericPairs b2675) = true := by
  rw [show mixedCheck b2675 = true from (numericMixedCheck_eq b2675).symm.trans (by decide +kernel : numericMixedCheck b2675 = true), Bool.true_or]

def b2676 : Bucket := ([2262, 249, 760], [[8, 6, 3, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs2676 : b2676.2.all (fun w => decide (numericShortKey w = b2676.1)) = true := by decide +kernel

private theorem pass2676 : (mixedCheck b2676 || distinguishes numericPairs b2676) = true := by
  rw [show mixedCheck b2676 = true from (numericMixedCheck_eq b2676).symm.trans (by decide +kernel : numericMixedCheck b2676 = true), Bool.true_or]

def b2677 : Bucket := ([2264, 240, 705], [[7, 6, 5, 3, 3, 2, 2, 1, 1]])

private theorem hs2677 : b2677.2.all (fun w => decide (numericShortKey w = b2677.1)) = true := by decide +kernel

private theorem pass2677 : (mixedCheck b2677 || distinguishes numericPairs b2677) = true := by
  rw [show mixedCheck b2677 = true from (numericMixedCheck_eq b2677).symm.trans (by decide +kernel : numericMixedCheck b2677 = true), Bool.true_or]

def b2678 : Bucket := ([2264, 240, 707], [[8, 6, 5, 4, 2, 2, 2, 1], [8, 7, 4, 4, 3, 2, 1, 1]])

private theorem hs2678 : b2678.2.all (fun w => decide (numericShortKey w = b2678.1)) = true := by decide +kernel

private theorem pass2678 : (mixedCheck b2678 || distinguishes numericPairs b2678) = true := by
  rw [show mixedCheck b2678 = true from (numericMixedCheck_eq b2678).symm.trans (by decide +kernel : numericMixedCheck b2678 = true), Bool.true_or]

def b2679 : Bucket := ([2264, 250, 769], [[8, 5, 3, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs2679 : b2679.2.all (fun w => decide (numericShortKey w = b2679.1)) = true := by decide +kernel

private theorem pass2679 : (mixedCheck b2679 || distinguishes numericPairs b2679) = true := by
  rw [show mixedCheck b2679 = true from (numericMixedCheck_eq b2679).symm.trans (by decide +kernel : numericMixedCheck b2679 = true), Bool.true_or]

def b2680 : Bucket := ([2264, 253, 776], [[8, 6, 4, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs2680 : b2680.2.all (fun w => decide (numericShortKey w = b2680.1)) = true := by decide +kernel

private theorem pass2680 : (mixedCheck b2680 || distinguishes numericPairs b2680) = true := by
  rw [show mixedCheck b2680 = true from (numericMixedCheck_eq b2680).symm.trans (by decide +kernel : numericMixedCheck b2680 = true), Bool.true_or]

def b2681 : Bucket := ([2265, 258, 803], [[9, 5, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2681 : b2681.2.all (fun w => decide (numericShortKey w = b2681.1)) = true := by decide +kernel

private theorem pass2681 : (mixedCheck b2681 || distinguishes numericPairs b2681) = true := by
  rw [show mixedCheck b2681 = true from (numericMixedCheck_eq b2681).symm.trans (by decide +kernel : numericMixedCheck b2681 = true), Bool.true_or]

def b2682 : Bucket := ([2266, 255, 784], [[8, 6, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2682 : b2682.2.all (fun w => decide (numericShortKey w = b2682.1)) = true := by decide +kernel

private theorem pass2682 : (mixedCheck b2682 || distinguishes numericPairs b2682) = true := by
  rw [show mixedCheck b2682 = true from (numericMixedCheck_eq b2682).symm.trans (by decide +kernel : numericMixedCheck b2682 = true), Bool.true_or]

def b2683 : Bucket := ([2269, 253, 781], [[8, 5, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2683 : b2683.2.all (fun w => decide (numericShortKey w = b2683.1)) = true := by decide +kernel

private theorem pass2683 : (mixedCheck b2683 || distinguishes numericPairs b2683) = true := by
  rw [show mixedCheck b2683 = true from (numericMixedCheck_eq b2683).symm.trans (by decide +kernel : numericMixedCheck b2683 = true), Bool.true_or]

def b2684 : Bucket := ([2271, 241, 716], [[7, 5, 4, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs2684 : b2684.2.all (fun w => decide (numericShortKey w = b2684.1)) = true := by decide +kernel

private theorem pass2684 : (mixedCheck b2684 || distinguishes numericPairs b2684) = true := by
  rw [show mixedCheck b2684 = true from (numericMixedCheck_eq b2684).symm.trans (by decide +kernel : numericMixedCheck b2684 = true), Bool.true_or]

def b2685 : Bucket := ([2271, 245, 735], [[7, 5, 4, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs2685 : b2685.2.all (fun w => decide (numericShortKey w = b2685.1)) = true := by decide +kernel

private theorem pass2685 : (mixedCheck b2685 || distinguishes numericPairs b2685) = true := by
  rw [show mixedCheck b2685 = true from (numericMixedCheck_eq b2685).symm.trans (by decide +kernel : numericMixedCheck b2685 = true), Bool.true_or]

def b2686 : Bucket := ([2275, 243, 726], [[8, 7, 5, 4, 2, 1, 1, 1, 1]])

private theorem hs2686 : b2686.2.all (fun w => decide (numericShortKey w = b2686.1)) = true := by decide +kernel

private theorem pass2686 : (mixedCheck b2686 || distinguishes numericPairs b2686) = true := by
  rw [show mixedCheck b2686 = true from (numericMixedCheck_eq b2686).symm.trans (by decide +kernel : numericMixedCheck b2686 = true), Bool.true_or]

def b2687 : Bucket := ([2280, 254, 783], [[9, 5, 4, 4, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2687 : b2687.2.all (fun w => decide (numericShortKey w = b2687.1)) = true := by decide +kernel

private theorem pass2687 : (mixedCheck b2687 || distinguishes numericPairs b2687) = true := by
  rw [show mixedCheck b2687 = true from (numericMixedCheck_eq b2687).symm.trans (by decide +kernel : numericMixedCheck b2687 = true), Bool.true_or]

def chunk41 : List Bucket := [b2624, b2625, b2626, b2627, b2628, b2629, b2630, b2631, b2632, b2633, b2634, b2635, b2636, b2637, b2638, b2639, b2640, b2641, b2642, b2643, b2644, b2645, b2646, b2647, b2648, b2649, b2650, b2651, b2652, b2653, b2654, b2655, b2656, b2657, b2658, b2659, b2660, b2661, b2662, b2663, b2664, b2665, b2666, b2667, b2668, b2669, b2670, b2671, b2672, b2673, b2674, b2675, b2676, b2677, b2678, b2679, b2680, b2681, b2682, b2683, b2684, b2685, b2686, b2687]

theorem chunk41_checks : chunk41.all (fun g => mixedCheck g || distinguishes numericPairs g) = true := by
  simp only [chunk41, List.all_cons, List.all_nil, Bool.true_and, pass2624, pass2625, pass2626, pass2627, pass2628, pass2629, pass2630, pass2631, pass2632, pass2633, pass2634, pass2635, pass2636, pass2637, pass2638, pass2639, pass2640, pass2641, pass2642, pass2643, pass2644, pass2645, pass2646, pass2647, pass2648, pass2649, pass2650, pass2651, pass2652, pass2653, pass2654, pass2655, pass2656, pass2657, pass2658, pass2659, pass2660, pass2661, pass2662, pass2663, pass2664, pass2665, pass2666, pass2667, pass2668, pass2669, pass2670, pass2671, pass2672, pass2673, pass2674, pass2675, pass2676, pass2677, pass2678, pass2679, pass2680, pass2681, pass2682, pass2683, pass2684, pass2685, pass2686, pass2687]

theorem chunk41_keys : chunk41.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk41, List.all_cons, List.all_nil, Bool.true_and, hs2624, hs2625, hs2626, hs2627, hs2628, hs2629, hs2630, hs2631, hs2632, hs2633, hs2634, hs2635, hs2636, hs2637, hs2638, hs2639, hs2640, hs2641, hs2642, hs2643, hs2644, hs2645, hs2646, hs2647, hs2648, hs2649, hs2650, hs2651, hs2652, hs2653, hs2654, hs2655, hs2656, hs2657, hs2658, hs2659, hs2660, hs2661, hs2662, hs2663, hs2664, hs2665, hs2666, hs2667, hs2668, hs2669, hs2670, hs2671, hs2672, hs2673, hs2674, hs2675, hs2676, hs2677, hs2678, hs2679, hs2680, hs2681, hs2682, hs2683, hs2684, hs2685, hs2686, hs2687]

end AllDiagrams.NumericCompact30
