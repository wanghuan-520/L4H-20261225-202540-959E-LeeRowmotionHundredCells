import PeriodPrefix

namespace AllDiagrams.NumericCompact30

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b2688 : Bucket := ([2282, 248, 748], [[7, 5, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2688 : b2688.2.all (fun w => decide (numericShortKey w = b2688.1)) = true := by decide +kernel

private theorem pass2688 : (mixedCheck b2688 || distinguishes numericPairs b2688) = true := by
  rw [show mixedCheck b2688 = true from (numericMixedCheck_eq b2688).symm.trans (by decide +kernel : numericMixedCheck b2688 = true), Bool.true_or]

def b2689 : Bucket := ([2282, 250, 765], [[9, 6, 3, 3, 3, 2, 2, 1, 1], [9, 7, 5, 2, 2, 2, 1, 1, 1]])

private theorem hs2689 : b2689.2.all (fun w => decide (numericShortKey w = b2689.1)) = true := by decide +kernel

private theorem pass2689 : (mixedCheck b2689 || distinguishes numericPairs b2689) = true := by
  rw [show mixedCheck b2689 = true from (numericMixedCheck_eq b2689).symm.trans (by decide +kernel : numericMixedCheck b2689 = true), Bool.true_or]

def b2690 : Bucket := ([2285, 242, 727], [[8, 6, 5, 4, 3, 1, 1, 1, 1]])

private theorem hs2690 : b2690.2.all (fun w => decide (numericShortKey w = b2690.1)) = true := by decide +kernel

private theorem pass2690 : (mixedCheck b2690 || distinguishes numericPairs b2690) = true := by
  rw [show mixedCheck b2690 = true from (numericMixedCheck_eq b2690).symm.trans (by decide +kernel : numericMixedCheck b2690 = true), Bool.true_or]

def b2691 : Bucket := ([2285, 256, 798], [[9, 5, 4, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs2691 : b2691.2.all (fun w => decide (numericShortKey w = b2691.1)) = true := by decide +kernel

private theorem pass2691 : (mixedCheck b2691 || distinguishes numericPairs b2691) = true := by
  rw [show mixedCheck b2691 = true from (numericMixedCheck_eq b2691).symm.trans (by decide +kernel : numericMixedCheck b2691 = true), Bool.true_or]

def b2692 : Bucket := ([2287, 241, 720], [[8, 5, 4, 3, 3, 3, 2, 1, 1]])

private theorem hs2692 : b2692.2.all (fun w => decide (numericShortKey w = b2692.1)) = true := by decide +kernel

private theorem pass2692 : (mixedCheck b2692 || distinguishes numericPairs b2692) = true := by
  rw [show mixedCheck b2692 = true from (numericMixedCheck_eq b2692).symm.trans (by decide +kernel : numericMixedCheck b2692 = true), Bool.true_or]

def b2693 : Bucket := ([2288, 238, 700], [[7, 6, 5, 4, 3, 2, 1, 1, 1]])

private theorem hs2693 : b2693.2.all (fun w => decide (numericShortKey w = b2693.1)) = true := by decide +kernel

private theorem pass2693 : (mixedCheck b2693 || distinguishes numericPairs b2693) = true := by
  rw [show mixedCheck b2693 = true from (numericMixedCheck_eq b2693).symm.trans (by decide +kernel : numericMixedCheck b2693 = true), Bool.true_or]

def b2694 : Bucket := ([2289, 251, 764], [[8, 6, 4, 4, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2694 : b2694.2.all (fun w => decide (numericShortKey w = b2694.1)) = true := by decide +kernel

private theorem pass2694 : (mixedCheck b2694 || distinguishes numericPairs b2694) = true := by
  rw [show mixedCheck b2694 = true from (numericMixedCheck_eq b2694).symm.trans (by decide +kernel : numericMixedCheck b2694 = true), Bool.true_or]

def b2695 : Bucket := ([2291, 245, 743], [[8, 5, 4, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs2695 : b2695.2.all (fun w => decide (numericShortKey w = b2695.1)) = true := by decide +kernel

private theorem pass2695 : (mixedCheck b2695 || distinguishes numericPairs b2695) = true := by
  rw [show mixedCheck b2695 = true from (numericMixedCheck_eq b2695).symm.trans (by decide +kernel : numericMixedCheck b2695 = true), Bool.true_or]

def b2696 : Bucket := ([2291, 257, 801], [[10, 5, 4, 2, 2, 2, 2, 1, 1, 1], [10, 7, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs2696 : b2696.2.all (fun w => decide (numericShortKey w = b2696.1)) = true := by decide +kernel

private theorem pass2696 : (mixedCheck b2696 || distinguishes numericPairs b2696) = true := by
  rw [show mixedCheck b2696 = true from (numericMixedCheck_eq b2696).symm.trans (by decide +kernel : numericMixedCheck b2696 = true), Bool.true_or]

def b2697 : Bucket := ([2291, 260, 813], [[10, 6, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2697 : b2697.2.all (fun w => decide (numericShortKey w = b2697.1)) = true := by decide +kernel

private theorem pass2697 : (mixedCheck b2697 || distinguishes numericPairs b2697) = true := by
  rw [show mixedCheck b2697 = true from (numericMixedCheck_eq b2697).symm.trans (by decide +kernel : numericMixedCheck b2697 = true), Bool.true_or]

def b2698 : Bucket := ([2292, 255, 795], [[9, 5, 3, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs2698 : b2698.2.all (fun w => decide (numericShortKey w = b2698.1)) = true := by decide +kernel

private theorem pass2698 : (mixedCheck b2698 || distinguishes numericPairs b2698) = true := by
  rw [show mixedCheck b2698 = true from (numericMixedCheck_eq b2698).symm.trans (by decide +kernel : numericMixedCheck b2698 = true), Bool.true_or]

def b2699 : Bucket := ([2297, 243, 727], [[7, 6, 4, 4, 3, 2, 1, 1, 1, 1]])

private theorem hs2699 : b2699.2.all (fun w => decide (numericShortKey w = b2699.1)) = true := by decide +kernel

private theorem pass2699 : (mixedCheck b2699 || distinguishes numericPairs b2699) = true := by
  rw [show mixedCheck b2699 = true from (numericMixedCheck_eq b2699).symm.trans (by decide +kernel : numericMixedCheck b2699 = true), Bool.true_or]

def b2700 : Bucket := ([2303, 243, 725], [[8, 6, 6, 3, 2, 2, 1, 1, 1]])

private theorem hs2700 : b2700.2.all (fun w => decide (numericShortKey w = b2700.1)) = true := by decide +kernel

private theorem pass2700 : (mixedCheck b2700 || distinguishes numericPairs b2700) = true := by
  rw [show mixedCheck b2700 = true from (numericMixedCheck_eq b2700).symm.trans (by decide +kernel : numericMixedCheck b2700 = true), Bool.true_or]

def b2701 : Bucket := ([2305, 241, 720], [[7, 5, 4, 4, 3, 2, 2, 1, 1, 1]])

private theorem hs2701 : b2701.2.all (fun w => decide (numericShortKey w = b2701.1)) = true := by decide +kernel

private theorem pass2701 : (mixedCheck b2701 || distinguishes numericPairs b2701) = true := by
  rw [show mixedCheck b2701 = true from (numericMixedCheck_eq b2701).symm.trans (by decide +kernel : numericMixedCheck b2701 = true), Bool.true_or]

def b2702 : Bucket := ([2306, 240, 711], [[8, 6, 4, 4, 3, 2, 2, 1], [8, 7, 5, 4, 2, 2, 1, 1]])

private theorem hs2702 : b2702.2.all (fun w => decide (numericShortKey w = b2702.1)) = true := by decide +kernel

private theorem pass2702 : (mixedCheck b2702 || distinguishes numericPairs b2702) = true := by
  rw [show mixedCheck b2702 = true from (numericMixedCheck_eq b2702).symm.trans (by decide +kernel : numericMixedCheck b2702 = true), Bool.true_or]

def b2703 : Bucket := ([2306, 248, 744], [[7, 6, 5, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2703 : b2703.2.all (fun w => decide (numericShortKey w = b2703.1)) = true := by decide +kernel

private theorem pass2703 : (mixedCheck b2703 || distinguishes numericPairs b2703) = true := by
  rw [show mixedCheck b2703 = true from (numericMixedCheck_eq b2703).symm.trans (by decide +kernel : numericMixedCheck b2703 = true), Bool.true_or]

def b2704 : Bucket := ([2306, 256, 799], [[10, 5, 3, 3, 3, 2, 1, 1, 1, 1], [10, 6, 5, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2704 : b2704.2.all (fun w => decide (numericShortKey w = b2704.1)) = true := by decide +kernel

private theorem pass2704 : (mixedCheck b2704 || distinguishes numericPairs b2704) = true := by
  rw [show mixedCheck b2704 = true from (numericMixedCheck_eq b2704).symm.trans (by decide +kernel : numericMixedCheck b2704 = true), Bool.true_or]

def b2705 : Bucket := ([2307, 243, 727], [[8, 5, 4, 3, 3, 2, 2, 2, 1]])

private theorem hs2705 : b2705.2.all (fun w => decide (numericShortKey w = b2705.1)) = true := by decide +kernel

private theorem pass2705 : (mixedCheck b2705 || distinguishes numericPairs b2705) = true := by
  rw [show mixedCheck b2705 = true from (numericMixedCheck_eq b2705).symm.trans (by decide +kernel : numericMixedCheck b2705 = true), Bool.true_or]

def b2706 : Bucket := ([2307, 245, 731], [[7, 6, 5, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs2706 : b2706.2.all (fun w => decide (numericShortKey w = b2706.1)) = true := by decide +kernel

private theorem pass2706 : (mixedCheck b2706 || distinguishes numericPairs b2706) = true := by
  rw [show mixedCheck b2706 = true from (numericMixedCheck_eq b2706).symm.trans (by decide +kernel : numericMixedCheck b2706 = true), Bool.true_or]

def b2707 : Bucket := ([2310, 255, 790], [[9, 5, 5, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2707 : b2707.2.all (fun w => decide (numericShortKey w = b2707.1)) = true := by decide +kernel

private theorem pass2707 : (mixedCheck b2707 || distinguishes numericPairs b2707) = true := by
  rw [show mixedCheck b2707 = true from (numericMixedCheck_eq b2707).symm.trans (by decide +kernel : numericMixedCheck b2707 = true), Bool.true_or]

def b2708 : Bucket := ([2311, 244, 730], [[7, 6, 5, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs2708 : b2708.2.all (fun w => decide (numericShortKey w = b2708.1)) = true := by decide +kernel

private theorem pass2708 : (mixedCheck b2708 || distinguishes numericPairs b2708) = true := by
  rw [show mixedCheck b2708 = true from (numericMixedCheck_eq b2708).symm.trans (by decide +kernel : numericMixedCheck b2708 = true), Bool.true_or]

def b2709 : Bucket := ([2311, 248, 756], [[8, 6, 5, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs2709 : b2709.2.all (fun w => decide (numericShortKey w = b2709.1)) = true := by decide +kernel

private theorem pass2709 : (mixedCheck b2709 || distinguishes numericPairs b2709) = true := by
  rw [show mixedCheck b2709 = true from (numericMixedCheck_eq b2709).symm.trans (by decide +kernel : numericMixedCheck b2709 = true), Bool.true_or]

def b2710 : Bucket := ([2311, 252, 781], [[9, 5, 3, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs2710 : b2710.2.all (fun w => decide (numericShortKey w = b2710.1)) = true := by decide +kernel

private theorem pass2710 : (mixedCheck b2710 || distinguishes numericPairs b2710) = true := by
  rw [show mixedCheck b2710 = true from (numericMixedCheck_eq b2710).symm.trans (by decide +kernel : numericMixedCheck b2710 = true), Bool.true_or]

def b2711 : Bucket := ([2312, 246, 747], [[9, 5, 4, 3, 3, 3, 1, 1, 1], [9, 6, 6, 3, 2, 1, 1, 1, 1]])

private theorem hs2711 : b2711.2.all (fun w => decide (numericShortKey w = b2711.1)) = true := by decide +kernel

private theorem pass2711 : (mixedCheck b2711 || distinguishes numericPairs b2711) = true := by
  rw [show mixedCheck b2711 = true from (numericMixedCheck_eq b2711).symm.trans (by decide +kernel : numericMixedCheck b2711 = true), Bool.true_or]

def b2712 : Bucket := ([2312, 253, 781], [[8, 6, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs2712 : b2712.2.all (fun w => decide (numericShortKey w = b2712.1)) = true := by decide +kernel

private theorem pass2712 : (mixedCheck b2712 || distinguishes numericPairs b2712) = true := by
  rw [show mixedCheck b2712 = true from (numericMixedCheck_eq b2712).symm.trans (by decide +kernel : numericMixedCheck b2712 = true), Bool.true_or]

def b2713 : Bucket := ([2315, 260, 817], [[10, 6, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2713 : b2713.2.all (fun w => decide (numericShortKey w = b2713.1)) = true := by decide +kernel

private theorem pass2713 : (mixedCheck b2713 || distinguishes numericPairs b2713) = true := by
  rw [show mixedCheck b2713 = true from (numericMixedCheck_eq b2713).symm.trans (by decide +kernel : numericMixedCheck b2713 = true), Bool.true_or]

def b2714 : Bucket := ([2317, 247, 754], [[8, 5, 5, 4, 2, 2, 1, 1, 1, 1]])

private theorem hs2714 : b2714.2.all (fun w => decide (numericShortKey w = b2714.1)) = true := by decide +kernel

private theorem pass2714 : (mixedCheck b2714 || distinguishes numericPairs b2714) = true := by
  rw [show mixedCheck b2714 = true from (numericMixedCheck_eq b2714).symm.trans (by decide +kernel : numericMixedCheck b2714 = true), Bool.true_or]

def b2715 : Bucket := ([2318, 255, 794], [[9, 5, 4, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs2715 : b2715.2.all (fun w => decide (numericShortKey w = b2715.1)) = true := by decide +kernel

private theorem pass2715 : (mixedCheck b2715 || distinguishes numericPairs b2715) = true := by
  rw [show mixedCheck b2715 = true from (numericMixedCheck_eq b2715).symm.trans (by decide +kernel : numericMixedCheck b2715 = true), Bool.true_or]

def b2716 : Bucket := ([2319, 251, 759], [[7, 6, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2716 : b2716.2.all (fun w => decide (numericShortKey w = b2716.1)) = true := by decide +kernel

private theorem pass2716 : (mixedCheck b2716 || distinguishes numericPairs b2716) = true := by
  rw [show mixedCheck b2716 = true from (numericMixedCheck_eq b2716).symm.trans (by decide +kernel : numericMixedCheck b2716 = true), Bool.true_or]

def b2717 : Bucket := ([2319, 252, 774], [[8, 6, 4, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs2717 : b2717.2.all (fun w => decide (numericShortKey w = b2717.1)) = true := by decide +kernel

private theorem pass2717 : (mixedCheck b2717 || distinguishes numericPairs b2717) = true := by
  rw [show mixedCheck b2717 = true from (numericMixedCheck_eq b2717).symm.trans (by decide +kernel : numericMixedCheck b2717 = true), Bool.true_or]

def b2718 : Bucket := ([2323, 243, 730], [[8, 6, 4, 3, 3, 3, 1, 1, 1]])

private theorem hs2718 : b2718.2.all (fun w => decide (numericShortKey w = b2718.1)) = true := by decide +kernel

private theorem pass2718 : (mixedCheck b2718 || distinguishes numericPairs b2718) = true := by
  rw [show mixedCheck b2718 = true from (numericMixedCheck_eq b2718).symm.trans (by decide +kernel : numericMixedCheck b2718 = true), Bool.true_or]

def b2719 : Bucket := ([2323, 258, 808], [[9, 5, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2719 : b2719.2.all (fun w => decide (numericShortKey w = b2719.1)) = true := by decide +kernel

private theorem pass2719 : (mixedCheck b2719 || distinguishes numericPairs b2719) = true := by
  rw [show mixedCheck b2719 = true from (numericMixedCheck_eq b2719).symm.trans (by decide +kernel : numericMixedCheck b2719 = true), Bool.true_or]

def b2720 : Bucket := ([2326, 255, 794], [[10, 5, 4, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs2720 : b2720.2.all (fun w => decide (numericShortKey w = b2720.1)) = true := by decide +kernel

private theorem pass2720 : (mixedCheck b2720 || distinguishes numericPairs b2720) = true := by
  rw [show mixedCheck b2720 = true from (numericMixedCheck_eq b2720).symm.trans (by decide +kernel : numericMixedCheck b2720 = true), Bool.true_or]

def b2721 : Bucket := ([2331, 241, 715], [[8, 6, 5, 3, 3, 2, 2, 1], [8, 7, 5, 3, 3, 2, 1, 1]])

private theorem hs2721 : b2721.2.all (fun w => decide (numericShortKey w = b2721.1)) = true := by decide +kernel

private theorem pass2721 : (mixedCheck b2721 || distinguishes numericPairs b2721) = true := by
  rw [show mixedCheck b2721 = true from (numericMixedCheck_eq b2721).symm.trans (by decide +kernel : numericMixedCheck b2721 = true), Bool.true_or]

def b2722 : Bucket := ([2331, 260, 820], [[10, 5, 4, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2722 : b2722.2.all (fun w => decide (numericShortKey w = b2722.1)) = true := by decide +kernel

private theorem pass2722 : (mixedCheck b2722 || distinguishes numericPairs b2722) = true := by
  rw [show mixedCheck b2722 = true from (numericMixedCheck_eq b2722).symm.trans (by decide +kernel : numericMixedCheck b2722 = true), Bool.true_or]

def b2723 : Bucket := ([2333, 242, 731], [[8, 5, 5, 4, 3, 2, 1, 1, 1]])

private theorem hs2723 : b2723.2.all (fun w => decide (numericShortKey w = b2723.1)) = true := by decide +kernel

private theorem pass2723 : (mixedCheck b2723 || distinguishes numericPairs b2723) = true := by
  rw [show mixedCheck b2723 = true from (numericMixedCheck_eq b2723).symm.trans (by decide +kernel : numericMixedCheck b2723 = true), Bool.true_or]

def b2724 : Bucket := ([2333, 249, 758], [[7, 5, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2724 : b2724.2.all (fun w => decide (numericShortKey w = b2724.1)) = true := by decide +kernel

private theorem pass2724 : (mixedCheck b2724 || distinguishes numericPairs b2724) = true := by
  rw [show mixedCheck b2724 = true from (numericMixedCheck_eq b2724).symm.trans (by decide +kernel : numericMixedCheck b2724 = true), Bool.true_or]

def b2725 : Bucket := ([2333, 253, 770], [[8, 7, 4, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2725 : b2725.2.all (fun w => decide (numericShortKey w = b2725.1)) = true := by decide +kernel

private theorem pass2725 : (mixedCheck b2725 || distinguishes numericPairs b2725) = true := by
  rw [show mixedCheck b2725 = true from (numericMixedCheck_eq b2725).symm.trans (by decide +kernel : numericMixedCheck b2725 = true), Bool.true_or]

def b2726 : Bucket := ([2336, 247, 750], [[8, 6, 5, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs2726 : b2726.2.all (fun w => decide (numericShortKey w = b2726.1)) = true := by decide +kernel

private theorem pass2726 : (mixedCheck b2726 || distinguishes numericPairs b2726) = true := by
  rw [show mixedCheck b2726 = true from (numericMixedCheck_eq b2726).symm.trans (by decide +kernel : numericMixedCheck b2726 = true), Bool.true_or]

def b2727 : Bucket := ([2337, 254, 791], [[9, 6, 5, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs2727 : b2727.2.all (fun w => decide (numericShortKey w = b2727.1)) = true := by decide +kernel

private theorem pass2727 : (mixedCheck b2727 || distinguishes numericPairs b2727) = true := by
  rw [show mixedCheck b2727 = true from (numericMixedCheck_eq b2727).symm.trans (by decide +kernel : numericMixedCheck b2727 = true), Bool.true_or]

def b2728 : Bucket := ([2339, 244, 738], [[8, 5, 5, 3, 3, 2, 2, 1, 1]])

private theorem hs2728 : b2728.2.all (fun w => decide (numericShortKey w = b2728.1)) = true := by decide +kernel

private theorem pass2728 : (mixedCheck b2728 || distinguishes numericPairs b2728) = true := by
  rw [show mixedCheck b2728 = true from (numericMixedCheck_eq b2728).symm.trans (by decide +kernel : numericMixedCheck b2728 = true), Bool.true_or]

def b2729 : Bucket := ([2346, 255, 792], [[9, 7, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs2729 : b2729.2.all (fun w => decide (numericShortKey w = b2729.1)) = true := by decide +kernel

private theorem pass2729 : (mixedCheck b2729 || distinguishes numericPairs b2729) = true := by
  rw [show mixedCheck b2729 = true from (numericMixedCheck_eq b2729).symm.trans (by decide +kernel : numericMixedCheck b2729 = true), Bool.true_or]

def b2730 : Bucket := ([2350, 248, 752], [[7, 6, 4, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs2730 : b2730.2.all (fun w => decide (numericShortKey w = b2730.1)) = true := by decide +kernel

private theorem pass2730 : (mixedCheck b2730 || distinguishes numericPairs b2730) = true := by
  rw [show mixedCheck b2730 = true from (numericMixedCheck_eq b2730).symm.trans (by decide +kernel : numericMixedCheck b2730 = true), Bool.true_or]

def b2731 : Bucket := ([2351, 246, 745], [[8, 7, 4, 4, 2, 2, 1, 1, 1]])

private theorem hs2731 : b2731.2.all (fun w => decide (numericShortKey w = b2731.1)) = true := by decide +kernel

private theorem pass2731 : (mixedCheck b2731 || distinguishes numericPairs b2731) = true := by
  rw [show mixedCheck b2731 = true from (numericMixedCheck_eq b2731).symm.trans (by decide +kernel : numericMixedCheck b2731 = true), Bool.true_or]

def b2732 : Bucket := ([2351, 254, 794], [[9, 6, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs2732 : b2732.2.all (fun w => decide (numericShortKey w = b2732.1)) = true := by decide +kernel

private theorem pass2732 : (mixedCheck b2732 || distinguishes numericPairs b2732) = true := by
  rw [show mixedCheck b2732 = true from (numericMixedCheck_eq b2732).symm.trans (by decide +kernel : numericMixedCheck b2732 = true), Bool.true_or]

def b2733 : Bucket := ([2353, 249, 756], [[8, 7, 5, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs2733 : b2733.2.all (fun w => decide (numericShortKey w = b2733.1)) = true := by decide +kernel

private theorem pass2733 : (mixedCheck b2733 || distinguishes numericPairs b2733) = true := by
  rw [show mixedCheck b2733 = true from (numericMixedCheck_eq b2733).symm.trans (by decide +kernel : numericMixedCheck b2733 = true), Bool.true_or]

def b2734 : Bucket := ([2355, 249, 757], [[9, 5, 4, 3, 2, 2, 2, 2, 1], [9, 8, 4, 3, 2, 1, 1, 1, 1]])

private theorem hs2734 : b2734.2.all (fun w => decide (numericShortKey w = b2734.1)) = true := by decide +kernel

private theorem pass2734 : (mixedCheck b2734 || distinguishes numericPairs b2734) = true := by
  rw [show mixedCheck b2734 = true from (numericMixedCheck_eq b2734).symm.trans (by decide +kernel : numericMixedCheck b2734 = true), Bool.true_or]

def b2735 : Bucket := ([2357, 260, 818], [[10, 6, 4, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2735 : b2735.2.all (fun w => decide (numericShortKey w = b2735.1)) = true := by decide +kernel

private theorem pass2735 : (mixedCheck b2735 || distinguishes numericPairs b2735) = true := by
  rw [show mixedCheck b2735 = true from (numericMixedCheck_eq b2735).symm.trans (by decide +kernel : numericMixedCheck b2735 = true), Bool.true_or]

def b2736 : Bucket := ([2358, 246, 738], [[8, 6, 4, 3, 2, 2, 2, 2, 1]])

private theorem hs2736 : b2736.2.all (fun w => decide (numericShortKey w = b2736.1)) = true := by decide +kernel

private theorem pass2736 : (mixedCheck b2736 || distinguishes numericPairs b2736) = true := by
  rw [show mixedCheck b2736 = true from (numericMixedCheck_eq b2736).symm.trans (by decide +kernel : numericMixedCheck b2736 = true), Bool.true_or]

def b2737 : Bucket := ([2360, 248, 765], [[9, 5, 5, 4, 2, 2, 1, 1, 1], [9, 6, 4, 4, 3, 1, 1, 1, 1]])

private theorem hs2737 : b2737.2.all (fun w => decide (numericShortKey w = b2737.1)) = true := by decide +kernel

private theorem pass2737 : (mixedCheck b2737 || distinguishes numericPairs b2737) = true := by
  rw [show mixedCheck b2737 = true from (numericMixedCheck_eq b2737).symm.trans (by decide +kernel : numericMixedCheck b2737 = true), Bool.true_or]

def b2738 : Bucket := ([2361, 256, 803], [[10, 5, 4, 3, 3, 1, 1, 1, 1, 1], [10, 5, 5, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs2738 : b2738.2.all (fun w => decide (numericShortKey w = b2738.1)) = true := by decide +kernel

private theorem pass2738 : (mixedCheck b2738 || distinguishes numericPairs b2738) = true := by
  rw [show mixedCheck b2738 = true from (numericMixedCheck_eq b2738).symm.trans (by decide +kernel : numericMixedCheck b2738 = true), Bool.true_or]

def b2739 : Bucket := ([2363, 257, 805], [[10, 5, 3, 3, 2, 2, 2, 1, 1, 1], [10, 7, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2739 : b2739.2.all (fun w => decide (numericShortKey w = b2739.1)) = true := by decide +kernel

private theorem pass2739 : (mixedCheck b2739 || distinguishes numericPairs b2739) = true := by
  rw [show mixedCheck b2739 = true from (numericMixedCheck_eq b2739).symm.trans (by decide +kernel : numericMixedCheck b2739 = true), Bool.true_or]

def b2740 : Bucket := ([2364, 255, 793], [[9, 7, 4, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs2740 : b2740.2.all (fun w => decide (numericShortKey w = b2740.1)) = true := by decide +kernel

private theorem pass2740 : (mixedCheck b2740 || distinguishes numericPairs b2740) = true := by
  rw [show mixedCheck b2740 = true from (numericMixedCheck_eq b2740).symm.trans (by decide +kernel : numericMixedCheck b2740 = true), Bool.true_or]

def b2741 : Bucket := ([2367, 255, 783], [[8, 6, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2741 : b2741.2.all (fun w => decide (numericShortKey w = b2741.1)) = true := by decide +kernel

private theorem pass2741 : (mixedCheck b2741 || distinguishes numericPairs b2741) = true := by
  rw [show mixedCheck b2741 = true from (numericMixedCheck_eq b2741).symm.trans (by decide +kernel : numericMixedCheck b2741 = true), Bool.true_or]

def b2742 : Bucket := ([2368, 256, 804], [[9, 5, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs2742 : b2742.2.all (fun w => decide (numericShortKey w = b2742.1)) = true := by decide +kernel

private theorem pass2742 : (mixedCheck b2742 || distinguishes numericPairs b2742) = true := by
  rw [show mixedCheck b2742 = true from (numericMixedCheck_eq b2742).symm.trans (by decide +kernel : numericMixedCheck b2742 = true), Bool.true_or]

def b2743 : Bucket := ([2371, 255, 796], [[9, 6, 4, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs2743 : b2743.2.all (fun w => decide (numericShortKey w = b2743.1)) = true := by decide +kernel

private theorem pass2743 : (mixedCheck b2743 || distinguishes numericPairs b2743) = true := by
  rw [show mixedCheck b2743 = true from (numericMixedCheck_eq b2743).symm.trans (by decide +kernel : numericMixedCheck b2743 = true), Bool.true_or]

def b2744 : Bucket := ([2373, 258, 805], [[9, 5, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2744 : b2744.2.all (fun w => decide (numericShortKey w = b2744.1)) = true := by decide +kernel

private theorem pass2744 : (mixedCheck b2744 || distinguishes numericPairs b2744) = true := by
  rw [show mixedCheck b2744 = true from (numericMixedCheck_eq b2744).symm.trans (by decide +kernel : numericMixedCheck b2744 = true), Bool.true_or]

def b2745 : Bucket := ([2381, 249, 758], [[7, 6, 4, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs2745 : b2745.2.all (fun w => decide (numericShortKey w = b2745.1)) = true := by decide +kernel

private theorem pass2745 : (mixedCheck b2745 || distinguishes numericPairs b2745) = true := by
  rw [show mixedCheck b2745 = true from (numericMixedCheck_eq b2745).symm.trans (by decide +kernel : numericMixedCheck b2745 = true), Bool.true_or]

def b2746 : Bucket := ([2382, 251, 776], [[8, 5, 4, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2746 : b2746.2.all (fun w => decide (numericShortKey w = b2746.1)) = true := by decide +kernel

private theorem pass2746 : (mixedCheck b2746 || distinguishes numericPairs b2746) = true := by
  rw [show mixedCheck b2746 = true from (numericMixedCheck_eq b2746).symm.trans (by decide +kernel : numericMixedCheck b2746 = true), Bool.true_or]

def b2747 : Bucket := ([2382, 252, 772], [[8, 6, 5, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2747 : b2747.2.all (fun w => decide (numericShortKey w = b2747.1)) = true := by decide +kernel

private theorem pass2747 : (mixedCheck b2747 || distinguishes numericPairs b2747) = true := by
  rw [show mixedCheck b2747 = true from (numericMixedCheck_eq b2747).symm.trans (by decide +kernel : numericMixedCheck b2747 = true), Bool.true_or]

def b2748 : Bucket := ([2382, 260, 823], [[10, 5, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2748 : b2748.2.all (fun w => decide (numericShortKey w = b2748.1)) = true := by decide +kernel

private theorem pass2748 : (mixedCheck b2748 || distinguishes numericPairs b2748) = true := by
  rw [show mixedCheck b2748 = true from (numericMixedCheck_eq b2748).symm.trans (by decide +kernel : numericMixedCheck b2748 = true), Bool.true_or]

def b2749 : Bucket := ([2385, 248, 763], [[8, 5, 4, 4, 2, 2, 2, 1, 1, 1]])

private theorem hs2749 : b2749.2.all (fun w => decide (numericShortKey w = b2749.1)) = true := by decide +kernel

private theorem pass2749 : (mixedCheck b2749 || distinguishes numericPairs b2749) = true := by
  rw [show mixedCheck b2749 = true from (numericMixedCheck_eq b2749).symm.trans (by decide +kernel : numericMixedCheck b2749 = true), Bool.true_or]

def b2750 : Bucket := ([2385, 249, 767], [[9, 5, 4, 4, 2, 2, 2, 1, 1], [9, 7, 4, 4, 2, 1, 1, 1, 1]])

private theorem hs2750 : b2750.2.all (fun w => decide (numericShortKey w = b2750.1)) = true := by decide +kernel

private theorem pass2750 : (mixedCheck b2750 || distinguishes numericPairs b2750) = true := by
  rw [show mixedCheck b2750 = true from (numericMixedCheck_eq b2750).symm.trans (by decide +kernel : numericMixedCheck b2750 = true), Bool.true_or]

def b2751 : Bucket := ([2389, 243, 737], [[8, 5, 4, 4, 3, 2, 2, 1, 1]])

private theorem hs2751 : b2751.2.all (fun w => decide (numericShortKey w = b2751.1)) = true := by decide +kernel

private theorem pass2751 : (mixedCheck b2751 || distinguishes numericPairs b2751) = true := by
  rw [show mixedCheck b2751 = true from (numericMixedCheck_eq b2751).symm.trans (by decide +kernel : numericMixedCheck b2751 = true), Bool.true_or]

def chunk42 : List Bucket := [b2688, b2689, b2690, b2691, b2692, b2693, b2694, b2695, b2696, b2697, b2698, b2699, b2700, b2701, b2702, b2703, b2704, b2705, b2706, b2707, b2708, b2709, b2710, b2711, b2712, b2713, b2714, b2715, b2716, b2717, b2718, b2719, b2720, b2721, b2722, b2723, b2724, b2725, b2726, b2727, b2728, b2729, b2730, b2731, b2732, b2733, b2734, b2735, b2736, b2737, b2738, b2739, b2740, b2741, b2742, b2743, b2744, b2745, b2746, b2747, b2748, b2749, b2750, b2751]

theorem chunk42_checks : chunk42.all (fun g => mixedCheck g || distinguishes numericPairs g) = true := by
  simp only [chunk42, List.all_cons, List.all_nil, Bool.true_and, pass2688, pass2689, pass2690, pass2691, pass2692, pass2693, pass2694, pass2695, pass2696, pass2697, pass2698, pass2699, pass2700, pass2701, pass2702, pass2703, pass2704, pass2705, pass2706, pass2707, pass2708, pass2709, pass2710, pass2711, pass2712, pass2713, pass2714, pass2715, pass2716, pass2717, pass2718, pass2719, pass2720, pass2721, pass2722, pass2723, pass2724, pass2725, pass2726, pass2727, pass2728, pass2729, pass2730, pass2731, pass2732, pass2733, pass2734, pass2735, pass2736, pass2737, pass2738, pass2739, pass2740, pass2741, pass2742, pass2743, pass2744, pass2745, pass2746, pass2747, pass2748, pass2749, pass2750, pass2751]

theorem chunk42_keys : chunk42.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk42, List.all_cons, List.all_nil, Bool.true_and, hs2688, hs2689, hs2690, hs2691, hs2692, hs2693, hs2694, hs2695, hs2696, hs2697, hs2698, hs2699, hs2700, hs2701, hs2702, hs2703, hs2704, hs2705, hs2706, hs2707, hs2708, hs2709, hs2710, hs2711, hs2712, hs2713, hs2714, hs2715, hs2716, hs2717, hs2718, hs2719, hs2720, hs2721, hs2722, hs2723, hs2724, hs2725, hs2726, hs2727, hs2728, hs2729, hs2730, hs2731, hs2732, hs2733, hs2734, hs2735, hs2736, hs2737, hs2738, hs2739, hs2740, hs2741, hs2742, hs2743, hs2744, hs2745, hs2746, hs2747, hs2748, hs2749, hs2750, hs2751]

end AllDiagrams.NumericCompact30
