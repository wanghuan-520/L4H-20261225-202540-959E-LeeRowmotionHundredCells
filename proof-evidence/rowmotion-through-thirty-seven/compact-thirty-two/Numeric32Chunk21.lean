import SingletonReturn

namespace AllDiagrams.NumericCompact32

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b2688 : Bucket := ([2255, 267, 793], [[6, 4, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2688 : b2688.2.all (fun w => decide (numericShortKey w = b2688.1)) = true := by decide +kernel

private theorem baseline2688 : (mixedCheck b2688 || distinguishes numericPairs b2688) = true := by
  rw [show mixedCheck b2688 = true from (numericMixedCheck_eq b2688).symm.trans (by decide +kernel : numericMixedCheck b2688 = true), Bool.true_or]

private theorem pass2688 : (mixedCheck b2688 || distinguishes numericPairs b2688 || distinguishes (singletonReturnKey 26) b2688) = true := by
  rw [baseline2688, Bool.true_or]

def b2689 : Bucket := ([2255, 267, 794], [[6, 4, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs2689 : b2689.2.all (fun w => decide (numericShortKey w = b2689.1)) = true := by decide +kernel

private theorem baseline2689 : (mixedCheck b2689 || distinguishes numericPairs b2689) = true := by
  rw [show mixedCheck b2689 = true from (numericMixedCheck_eq b2689).symm.trans (by decide +kernel : numericMixedCheck b2689 = true), Bool.true_or]

private theorem pass2689 : (mixedCheck b2689 || distinguishes numericPairs b2689 || distinguishes (singletonReturnKey 26) b2689) = true := by
  rw [baseline2689, Bool.true_or]

def b2690 : Bucket := ([2255, 269, 777], [[7, 7, 4, 4, 2, 2, 2, 2, 2]])

private theorem hs2690 : b2690.2.all (fun w => decide (numericShortKey w = b2690.1)) = true := by decide +kernel

private theorem baseline2690 : (mixedCheck b2690 || distinguishes numericPairs b2690) = true := by
  rw [show mixedCheck b2690 = true from (numericMixedCheck_eq b2690).symm.trans (by decide +kernel : numericMixedCheck b2690 = true), Bool.true_or]

private theorem pass2690 : (mixedCheck b2690 || distinguishes numericPairs b2690 || distinguishes (singletonReturnKey 26) b2690) = true := by
  rw [baseline2690, Bool.true_or]

def b2691 : Bucket := ([2255, 269, 798], [[6, 4, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2691 : b2691.2.all (fun w => decide (numericShortKey w = b2691.1)) = true := by decide +kernel

private theorem baseline2691 : (mixedCheck b2691 || distinguishes numericPairs b2691) = true := by
  rw [show mixedCheck b2691 = true from (numericMixedCheck_eq b2691).symm.trans (by decide +kernel : numericMixedCheck b2691 = true), Bool.true_or]

private theorem pass2691 : (mixedCheck b2691 || distinguishes numericPairs b2691 || distinguishes (singletonReturnKey 26) b2691) = true := by
  rw [baseline2691, Bool.true_or]

def b2692 : Bucket := ([2255, 269, 805], [[6, 5, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs2692 : b2692.2.all (fun w => decide (numericShortKey w = b2692.1)) = true := by decide +kernel

private theorem baseline2692 : (mixedCheck b2692 || distinguishes numericPairs b2692) = true := by
  rw [show mixedCheck b2692 = true from (numericMixedCheck_eq b2692).symm.trans (by decide +kernel : numericMixedCheck b2692 = true), Bool.true_or]

private theorem pass2692 : (mixedCheck b2692 || distinguishes numericPairs b2692 || distinguishes (singletonReturnKey 26) b2692) = true := by
  rw [baseline2692, Bool.true_or]

def b2693 : Bucket := ([2255, 273, 803], [[6, 5, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2693 : b2693.2.all (fun w => decide (numericShortKey w = b2693.1)) = true := by decide +kernel

private theorem baseline2693 : (mixedCheck b2693 || distinguishes numericPairs b2693) = true := by
  rw [show mixedCheck b2693 = true from (numericMixedCheck_eq b2693).symm.trans (by decide +kernel : numericMixedCheck b2693 = true), Bool.true_or]

private theorem pass2693 : (mixedCheck b2693 || distinguishes numericPairs b2693 || distinguishes (singletonReturnKey 26) b2693) = true := by
  rw [baseline2693, Bool.true_or]

def b2694 : Bucket := ([2255, 279, 821], [[6, 6, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2694 : b2694.2.all (fun w => decide (numericShortKey w = b2694.1)) = true := by decide +kernel

private theorem baseline2694 : (mixedCheck b2694 || distinguishes numericPairs b2694) = true := by
  rw [show mixedCheck b2694 = true from (numericMixedCheck_eq b2694).symm.trans (by decide +kernel : numericMixedCheck b2694 = true), Bool.true_or]

private theorem pass2694 : (mixedCheck b2694 || distinguishes numericPairs b2694 || distinguishes (singletonReturnKey 26) b2694) = true := by
  rw [baseline2694, Bool.true_or]

def b2695 : Bucket := ([2256, 262, 749], [[7, 7, 6, 3, 3, 3, 2, 1]])

private theorem hs2695 : b2695.2.all (fun w => decide (numericShortKey w = b2695.1)) = true := by decide +kernel

private theorem baseline2695 : (mixedCheck b2695 || distinguishes numericPairs b2695) = true := by
  rw [show mixedCheck b2695 = true from (numericMixedCheck_eq b2695).symm.trans (by decide +kernel : numericMixedCheck b2695 = true), Bool.true_or]

private theorem pass2695 : (mixedCheck b2695 || distinguishes numericPairs b2695 || distinguishes (singletonReturnKey 26) b2695) = true := by
  rw [baseline2695, Bool.true_or]

def b2696 : Bucket := ([2256, 282, 851], [[7, 6, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2696 : b2696.2.all (fun w => decide (numericShortKey w = b2696.1)) = true := by decide +kernel

private theorem baseline2696 : (mixedCheck b2696 || distinguishes numericPairs b2696) = true := by
  rw [show mixedCheck b2696 = true from (numericMixedCheck_eq b2696).symm.trans (by decide +kernel : numericMixedCheck b2696 = true), Bool.true_or]

private theorem pass2696 : (mixedCheck b2696 || distinguishes numericPairs b2696 || distinguishes (singletonReturnKey 26) b2696) = true := by
  rw [baseline2696, Bool.true_or]

def b2697 : Bucket := ([2257, 257, 729], [[7, 7, 7, 4, 3, 2, 1, 1]])

private theorem hs2697 : b2697.2.all (fun w => decide (numericShortKey w = b2697.1)) = true := by decide +kernel

private theorem baseline2697 : (mixedCheck b2697 || distinguishes numericPairs b2697) = true := by
  rw [show mixedCheck b2697 = true from (numericMixedCheck_eq b2697).symm.trans (by decide +kernel : numericMixedCheck b2697 = true), Bool.true_or]

private theorem pass2697 : (mixedCheck b2697 || distinguishes numericPairs b2697 || distinguishes (singletonReturnKey 26) b2697) = true := by
  rw [baseline2697, Bool.true_or]

def b2698 : Bucket := ([2257, 263, 763], [[6, 6, 4, 3, 3, 3, 2, 2, 2, 1]])

private theorem hs2698 : b2698.2.all (fun w => decide (numericShortKey w = b2698.1)) = true := by decide +kernel

private theorem baseline2698 : (mixedCheck b2698 || distinguishes numericPairs b2698) = true := by
  rw [show mixedCheck b2698 = true from (numericMixedCheck_eq b2698).symm.trans (by decide +kernel : numericMixedCheck b2698 = true), Bool.true_or]

private theorem pass2698 : (mixedCheck b2698 || distinguishes numericPairs b2698 || distinguishes (singletonReturnKey 26) b2698) = true := by
  rw [baseline2698, Bool.true_or]

def b2699 : Bucket := ([2257, 264, 758], [[7, 7, 5, 3, 3, 3, 2, 2]])

private theorem hs2699 : b2699.2.all (fun w => decide (numericShortKey w = b2699.1)) = true := by decide +kernel

private theorem baseline2699 : (mixedCheck b2699 || distinguishes numericPairs b2699) = true := by
  rw [show mixedCheck b2699 = true from (numericMixedCheck_eq b2699).symm.trans (by decide +kernel : numericMixedCheck b2699 = true), Bool.true_or]

private theorem pass2699 : (mixedCheck b2699 || distinguishes numericPairs b2699 || distinguishes (singletonReturnKey 26) b2699) = true := by
  rw [baseline2699, Bool.true_or]

def b2700 : Bucket := ([2257, 297, 930], [[12, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2700 : b2700.2.all (fun w => decide (numericShortKey w = b2700.1)) = true := by decide +kernel

private theorem baseline2700 : (mixedCheck b2700 || distinguishes numericPairs b2700) = true := by
  rw [show mixedCheck b2700 = true from (numericMixedCheck_eq b2700).symm.trans (by decide +kernel : numericMixedCheck b2700 = true), Bool.true_or]

private theorem pass2700 : (mixedCheck b2700 || distinguishes numericPairs b2700 || distinguishes (singletonReturnKey 26) b2700) = true := by
  rw [baseline2700, Bool.true_or]

def b2701 : Bucket := ([2259, 265, 793], [[7, 4, 4, 4, 4, 3, 2, 1, 1, 1, 1]])

private theorem hs2701 : b2701.2.all (fun w => decide (numericShortKey w = b2701.1)) = true := by decide +kernel

private theorem baseline2701 : (mixedCheck b2701 || distinguishes numericPairs b2701) = true := by
  rw [show mixedCheck b2701 = true from (numericMixedCheck_eq b2701).symm.trans (by decide +kernel : numericMixedCheck b2701 = true), Bool.true_or]

private theorem pass2701 : (mixedCheck b2701 || distinguishes numericPairs b2701 || distinguishes (singletonReturnKey 26) b2701) = true := by
  rw [baseline2701, Bool.true_or]

def b2702 : Bucket := ([2260, 288, 860], [[9, 8, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2702 : b2702.2.all (fun w => decide (numericShortKey w = b2702.1)) = true := by decide +kernel

private theorem baseline2702 : (mixedCheck b2702 || distinguishes numericPairs b2702) = true := by
  rw [show mixedCheck b2702 = true from (numericMixedCheck_eq b2702).symm.trans (by decide +kernel : numericMixedCheck b2702 = true), Bool.true_or]

private theorem pass2702 : (mixedCheck b2702 || distinguishes numericPairs b2702 || distinguishes (singletonReturnKey 26) b2702) = true := by
  rw [baseline2702, Bool.true_or]

def b2703 : Bucket := ([2261, 275, 829], [[9, 4, 3, 3, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs2703 : b2703.2.all (fun w => decide (numericShortKey w = b2703.1)) = true := by decide +kernel

private theorem baseline2703 : (mixedCheck b2703 || distinguishes numericPairs b2703) = true := by
  rw [show mixedCheck b2703 = true from (numericMixedCheck_eq b2703).symm.trans (by decide +kernel : numericMixedCheck b2703 = true), Bool.true_or]

private theorem pass2703 : (mixedCheck b2703 || distinguishes numericPairs b2703 || distinguishes (singletonReturnKey 26) b2703) = true := by
  rw [baseline2703, Bool.true_or]

def b2704 : Bucket := ([2262, 265, 758], [[7, 7, 7, 3, 2, 2, 2, 1, 1]])

private theorem hs2704 : b2704.2.all (fun w => decide (numericShortKey w = b2704.1)) = true := by decide +kernel

private theorem baseline2704 : (mixedCheck b2704 || distinguishes numericPairs b2704) = true := by
  rw [show mixedCheck b2704 = true from (numericMixedCheck_eq b2704).symm.trans (by decide +kernel : numericMixedCheck b2704 = true), Bool.true_or]

private theorem pass2704 : (mixedCheck b2704 || distinguishes numericPairs b2704 || distinguishes (singletonReturnKey 26) b2704) = true := by
  rw [baseline2704, Bool.true_or]

def b2705 : Bucket := ([2262, 265, 780], [[6, 6, 4, 3, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs2705 : b2705.2.all (fun w => decide (numericShortKey w = b2705.1)) = true := by decide +kernel

private theorem baseline2705 : (mixedCheck b2705 || distinguishes numericPairs b2705) = true := by
  rw [show mixedCheck b2705 = true from (numericMixedCheck_eq b2705).symm.trans (by decide +kernel : numericMixedCheck b2705 = true), Bool.true_or]

private theorem pass2705 : (mixedCheck b2705 || distinguishes numericPairs b2705 || distinguishes (singletonReturnKey 26) b2705) = true := by
  rw [baseline2705, Bool.true_or]

def b2706 : Bucket := ([2263, 254, 721], [[7, 6, 6, 5, 3, 3, 1, 1]])

private theorem hs2706 : b2706.2.all (fun w => decide (numericShortKey w = b2706.1)) = true := by decide +kernel

private theorem baseline2706 : (mixedCheck b2706 || distinguishes numericPairs b2706) = true := by
  rw [show mixedCheck b2706 = true from (numericMixedCheck_eq b2706).symm.trans (by decide +kernel : numericMixedCheck b2706 = true), Bool.true_or]

private theorem pass2706 : (mixedCheck b2706 || distinguishes numericPairs b2706 || distinguishes (singletonReturnKey 26) b2706) = true := by
  rw [baseline2706, Bool.true_or]

def b2707 : Bucket := ([2263, 273, 825], [[9, 4, 3, 3, 3, 3, 2, 2, 2, 1]])

private theorem hs2707 : b2707.2.all (fun w => decide (numericShortKey w = b2707.1)) = true := by decide +kernel

private theorem baseline2707 : (mixedCheck b2707 || distinguishes numericPairs b2707) = true := by
  rw [show mixedCheck b2707 = true from (numericMixedCheck_eq b2707).symm.trans (by decide +kernel : numericMixedCheck b2707 = true), Bool.true_or]

private theorem pass2707 : (mixedCheck b2707 || distinguishes numericPairs b2707 || distinguishes (singletonReturnKey 26) b2707) = true := by
  rw [baseline2707, Bool.true_or]

def b2708 : Bucket := ([2263, 274, 826], [[8, 5, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs2708 : b2708.2.all (fun w => decide (numericShortKey w = b2708.1)) = true := by decide +kernel

private theorem baseline2708 : (mixedCheck b2708 || distinguishes numericPairs b2708) = true := by
  rw [show mixedCheck b2708 = true from (numericMixedCheck_eq b2708).symm.trans (by decide +kernel : numericMixedCheck b2708 = true), Bool.true_or]

private theorem pass2708 : (mixedCheck b2708 || distinguishes numericPairs b2708 || distinguishes (singletonReturnKey 26) b2708) = true := by
  rw [baseline2708, Bool.true_or]

def b2709 : Bucket := ([2264, 269, 792], [[8, 7, 3, 3, 3, 3, 3, 1, 1]])

private theorem hs2709 : b2709.2.all (fun w => decide (numericShortKey w = b2709.1)) = true := by decide +kernel

private theorem baseline2709 : (mixedCheck b2709 || distinguishes numericPairs b2709) = true := by
  rw [show mixedCheck b2709 = true from (numericMixedCheck_eq b2709).symm.trans (by decide +kernel : numericMixedCheck b2709 = true), Bool.true_or]

private theorem pass2709 : (mixedCheck b2709 || distinguishes numericPairs b2709 || distinguishes (singletonReturnKey 26) b2709) = true := by
  rw [baseline2709, Bool.true_or]

def b2710 : Bucket := ([2264, 270, 796], [[7, 6, 3, 3, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs2710 : b2710.2.all (fun w => decide (numericShortKey w = b2710.1)) = true := by decide +kernel

private theorem baseline2710 : (mixedCheck b2710 || distinguishes numericPairs b2710) = true := by
  rw [show mixedCheck b2710 = true from (numericMixedCheck_eq b2710).symm.trans (by decide +kernel : numericMixedCheck b2710 = true), Bool.true_or]

private theorem pass2710 : (mixedCheck b2710 || distinguishes numericPairs b2710 || distinguishes (singletonReturnKey 26) b2710) = true := by
  rw [baseline2710, Bool.true_or]

def b2711 : Bucket := ([2264, 271, 820], [[9, 4, 4, 4, 4, 2, 2, 2, 1], [9, 8, 5, 5, 1, 1, 1, 1, 1]])

private theorem hs2711 : b2711.2.all (fun w => decide (numericShortKey w = b2711.1)) = true := by decide +kernel

private theorem baseline2711 : (mixedCheck b2711 || distinguishes numericPairs b2711) = true := by
  rw [show mixedCheck b2711 = true from (numericMixedCheck_eq b2711).symm.trans (by decide +kernel : numericMixedCheck b2711 = true), Bool.true_or]

private theorem pass2711 : (mixedCheck b2711 || distinguishes numericPairs b2711 || distinguishes (singletonReturnKey 26) b2711) = true := by
  rw [baseline2711, Bool.true_or]

def b2712 : Bucket := ([2264, 294, 922], [[11, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2712 : b2712.2.all (fun w => decide (numericShortKey w = b2712.1)) = true := by decide +kernel

private theorem baseline2712 : (mixedCheck b2712 || distinguishes numericPairs b2712) = true := by
  rw [show mixedCheck b2712 = true from (numericMixedCheck_eq b2712).symm.trans (by decide +kernel : numericMixedCheck b2712 = true), Bool.true_or]

private theorem pass2712 : (mixedCheck b2712 || distinguishes numericPairs b2712 || distinguishes (singletonReturnKey 26) b2712) = true := by
  rw [baseline2712, Bool.true_or]

def b2713 : Bucket := ([2265, 252, 716], [[7, 6, 6, 5, 4, 2, 1, 1]])

private theorem hs2713 : b2713.2.all (fun w => decide (numericShortKey w = b2713.1)) = true := by decide +kernel

private theorem baseline2713 : (mixedCheck b2713 || distinguishes numericPairs b2713) = true := by
  rw [show mixedCheck b2713 = true from (numericMixedCheck_eq b2713).symm.trans (by decide +kernel : numericMixedCheck b2713 = true), Bool.true_or]

private theorem pass2713 : (mixedCheck b2713 || distinguishes numericPairs b2713 || distinguishes (singletonReturnKey 26) b2713) = true := by
  rw [baseline2713, Bool.true_or]

def b2714 : Bucket := ([2265, 272, 824], [[8, 4, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs2714 : b2714.2.all (fun w => decide (numericShortKey w = b2714.1)) = true := by decide +kernel

private theorem baseline2714 : (mixedCheck b2714 || distinguishes numericPairs b2714) = true := by
  rw [show mixedCheck b2714 = true from (numericMixedCheck_eq b2714).symm.trans (by decide +kernel : numericMixedCheck b2714 = true), Bool.true_or]

private theorem pass2714 : (mixedCheck b2714 || distinguishes numericPairs b2714 || distinguishes (singletonReturnKey 26) b2714) = true := by
  rw [baseline2714, Bool.true_or]

def b2715 : Bucket := ([2265, 273, 831], [[7, 4, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2715 : b2715.2.all (fun w => decide (numericShortKey w = b2715.1)) = true := by decide +kernel

private theorem baseline2715 : (mixedCheck b2715 || distinguishes numericPairs b2715) = true := by
  rw [show mixedCheck b2715 = true from (numericMixedCheck_eq b2715).symm.trans (by decide +kernel : numericMixedCheck b2715 = true), Bool.true_or]

private theorem pass2715 : (mixedCheck b2715 || distinguishes numericPairs b2715 || distinguishes (singletonReturnKey 26) b2715) = true := by
  rw [baseline2715, Bool.true_or]

def b2716 : Bucket := ([2265, 289, 871], [[9, 6, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2716 : b2716.2.all (fun w => decide (numericShortKey w = b2716.1)) = true := by decide +kernel

private theorem baseline2716 : (mixedCheck b2716 || distinguishes numericPairs b2716) = true := by
  rw [show mixedCheck b2716 = true from (numericMixedCheck_eq b2716).symm.trans (by decide +kernel : numericMixedCheck b2716 = true), Bool.true_or]

private theorem pass2716 : (mixedCheck b2716 || distinguishes numericPairs b2716 || distinguishes (singletonReturnKey 26) b2716) = true := by
  rw [baseline2716, Bool.true_or]

def b2717 : Bucket := ([2266, 263, 774], [[7, 6, 5, 5, 4, 1, 1, 1, 1, 1]])

private theorem hs2717 : b2717.2.all (fun w => decide (numericShortKey w = b2717.1)) = true := by decide +kernel

private theorem baseline2717 : (mixedCheck b2717 || distinguishes numericPairs b2717) = true := by
  rw [show mixedCheck b2717 = true from (numericMixedCheck_eq b2717).symm.trans (by decide +kernel : numericMixedCheck b2717 = true), Bool.true_or]

private theorem pass2717 : (mixedCheck b2717 || distinguishes numericPairs b2717 || distinguishes (singletonReturnKey 26) b2717) = true := by
  rw [baseline2717, Bool.true_or]

def b2718 : Bucket := ([2266, 265, 787], [[7, 4, 4, 3, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs2718 : b2718.2.all (fun w => decide (numericShortKey w = b2718.1)) = true := by decide +kernel

private theorem baseline2718 : (mixedCheck b2718 || distinguishes numericPairs b2718) = true := by
  rw [show mixedCheck b2718 = true from (numericMixedCheck_eq b2718).symm.trans (by decide +kernel : numericMixedCheck b2718 = true), Bool.true_or]

private theorem pass2718 : (mixedCheck b2718 || distinguishes numericPairs b2718 || distinguishes (singletonReturnKey 26) b2718) = true := by
  rw [baseline2718, Bool.true_or]

def b2719 : Bucket := ([2266, 273, 840], [[9, 4, 4, 4, 4, 3, 1, 1, 1, 1]])

private theorem hs2719 : b2719.2.all (fun w => decide (numericShortKey w = b2719.1)) = true := by decide +kernel

private theorem baseline2719 : (mixedCheck b2719 || distinguishes numericPairs b2719) = true := by
  rw [show mixedCheck b2719 = true from (numericMixedCheck_eq b2719).symm.trans (by decide +kernel : numericMixedCheck b2719 = true), Bool.true_or]

private theorem pass2719 : (mixedCheck b2719 || distinguishes numericPairs b2719 || distinguishes (singletonReturnKey 26) b2719) = true := by
  rw [baseline2719, Bool.true_or]

def b2720 : Bucket := ([2267, 284, 860], [[8, 6, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2720 : b2720.2.all (fun w => decide (numericShortKey w = b2720.1)) = true := by decide +kernel

private theorem baseline2720 : (mixedCheck b2720 || distinguishes numericPairs b2720) = true := by
  rw [show mixedCheck b2720 = true from (numericMixedCheck_eq b2720).symm.trans (by decide +kernel : numericMixedCheck b2720 = true), Bool.true_or]

private theorem pass2720 : (mixedCheck b2720 || distinguishes numericPairs b2720 || distinguishes (singletonReturnKey 26) b2720) = true := by
  rw [baseline2720, Bool.true_or]

def b2721 : Bucket := ([2268, 258, 752], [[8, 6, 6, 6, 2, 1, 1, 1, 1]])

private theorem hs2721 : b2721.2.all (fun w => decide (numericShortKey w = b2721.1)) = true := by decide +kernel

private theorem baseline2721 : (mixedCheck b2721 || distinguishes numericPairs b2721) = true := by
  rw [show mixedCheck b2721 = true from (numericMixedCheck_eq b2721).symm.trans (by decide +kernel : numericMixedCheck b2721 = true), Bool.true_or]

private theorem pass2721 : (mixedCheck b2721 || distinguishes numericPairs b2721 || distinguishes (singletonReturnKey 26) b2721) = true := by
  rw [baseline2721, Bool.true_or]

def b2722 : Bucket := ([2268, 273, 813], [[6, 6, 5, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs2722 : b2722.2.all (fun w => decide (numericShortKey w = b2722.1)) = true := by decide +kernel

private theorem baseline2722 : (mixedCheck b2722 || distinguishes numericPairs b2722) = true := by
  rw [show mixedCheck b2722 = true from (numericMixedCheck_eq b2722).symm.trans (by decide +kernel : numericMixedCheck b2722 = true), Bool.true_or]

private theorem pass2722 : (mixedCheck b2722 || distinguishes numericPairs b2722 || distinguishes (singletonReturnKey 26) b2722) = true := by
  rw [baseline2722, Bool.true_or]

def b2723 : Bucket := ([2269, 254, 722], [[7, 6, 6, 4, 4, 3, 1, 1]])

private theorem hs2723 : b2723.2.all (fun w => decide (numericShortKey w = b2723.1)) = true := by decide +kernel

private theorem baseline2723 : (mixedCheck b2723 || distinguishes numericPairs b2723) = true := by
  rw [show mixedCheck b2723 = true from (numericMixedCheck_eq b2723).symm.trans (by decide +kernel : numericMixedCheck b2723 = true), Bool.true_or]

private theorem pass2723 : (mixedCheck b2723 || distinguishes numericPairs b2723 || distinguishes (singletonReturnKey 26) b2723) = true := by
  rw [baseline2723, Bool.true_or]

def b2724 : Bucket := ([2269, 275, 820], [[6, 6, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2724 : b2724.2.all (fun w => decide (numericShortKey w = b2724.1)) = true := by decide +kernel

private theorem baseline2724 : (mixedCheck b2724 || distinguishes numericPairs b2724) = true := by
  rw [show mixedCheck b2724 = true from (numericMixedCheck_eq b2724).symm.trans (by decide +kernel : numericMixedCheck b2724 = true), Bool.true_or]

private theorem pass2724 : (mixedCheck b2724 || distinguishes numericPairs b2724 || distinguishes (singletonReturnKey 26) b2724) = true := by
  rw [baseline2724, Bool.true_or]

def b2725 : Bucket := ([2270, 273, 824], [[9, 4, 4, 4, 3, 2, 2, 2, 2], [9, 9, 5, 4, 1, 1, 1, 1, 1]])

private theorem hs2725 : b2725.2.all (fun w => decide (numericShortKey w = b2725.1)) = true := by decide +kernel

private theorem baseline2725 : (mixedCheck b2725 || distinguishes numericPairs b2725) = true := by
  rw [show mixedCheck b2725 = true from (numericMixedCheck_eq b2725).symm.trans (by decide +kernel : numericMixedCheck b2725 = true), Bool.true_or]

private theorem pass2725 : (mixedCheck b2725 || distinguishes numericPairs b2725 || distinguishes (singletonReturnKey 26) b2725) = true := by
  rw [baseline2725, Bool.true_or]

def b2726 : Bucket := ([2270, 287, 900], [[9, 4, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2726 : b2726.2.all (fun w => decide (numericShortKey w = b2726.1)) = true := by decide +kernel

private theorem baseline2726 : (mixedCheck b2726 || distinguishes numericPairs b2726) = true := by
  rw [show mixedCheck b2726 = true from (numericMixedCheck_eq b2726).symm.trans (by decide +kernel : numericMixedCheck b2726 = true), Bool.true_or]

private theorem pass2726 : (mixedCheck b2726 || distinguishes numericPairs b2726 || distinguishes (singletonReturnKey 26) b2726) = true := by
  rw [baseline2726, Bool.true_or]

def b2727 : Bucket := ([2270, 289, 901], [[9, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2727 : b2727.2.all (fun w => decide (numericShortKey w = b2727.1)) = true := by decide +kernel

private theorem baseline2727 : (mixedCheck b2727 || distinguishes numericPairs b2727) = true := by
  rw [show mixedCheck b2727 = true from (numericMixedCheck_eq b2727).symm.trans (by decide +kernel : numericMixedCheck b2727 = true), Bool.true_or]

private theorem pass2727 : (mixedCheck b2727 || distinguishes numericPairs b2727 || distinguishes (singletonReturnKey 26) b2727) = true := by
  rw [baseline2727, Bool.true_or]

def b2728 : Bucket := ([2271, 265, 775], [[6, 5, 4, 3, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs2728 : b2728.2.all (fun w => decide (numericShortKey w = b2728.1)) = true := by decide +kernel

private theorem baseline2728 : (mixedCheck b2728 || distinguishes numericPairs b2728) = true := by
  rw [show mixedCheck b2728 = true from (numericMixedCheck_eq b2728).symm.trans (by decide +kernel : numericMixedCheck b2728 = true), Bool.true_or]

private theorem pass2728 : (mixedCheck b2728 || distinguishes numericPairs b2728 || distinguishes (singletonReturnKey 26) b2728) = true := by
  rw [baseline2728, Bool.true_or]

def b2729 : Bucket := ([2271, 265, 780], [[7, 6, 6, 4, 4, 1, 1, 1, 1, 1]])

private theorem hs2729 : b2729.2.all (fun w => decide (numericShortKey w = b2729.1)) = true := by decide +kernel

private theorem baseline2729 : (mixedCheck b2729 || distinguishes numericPairs b2729) = true := by
  rw [show mixedCheck b2729 = true from (numericMixedCheck_eq b2729).symm.trans (by decide +kernel : numericMixedCheck b2729 = true), Bool.true_or]

private theorem pass2729 : (mixedCheck b2729 || distinguishes numericPairs b2729 || distinguishes (singletonReturnKey 26) b2729) = true := by
  rw [baseline2729, Bool.true_or]

def b2730 : Bucket := ([2271, 285, 871], [[8, 5, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2730 : b2730.2.all (fun w => decide (numericShortKey w = b2730.1)) = true := by decide +kernel

private theorem baseline2730 : (mixedCheck b2730 || distinguishes numericPairs b2730) = true := by
  rw [show mixedCheck b2730 = true from (numericMixedCheck_eq b2730).symm.trans (by decide +kernel : numericMixedCheck b2730 = true), Bool.true_or]

private theorem pass2730 : (mixedCheck b2730 || distinguishes numericPairs b2730 || distinguishes (singletonReturnKey 26) b2730) = true := by
  rw [baseline2730, Bool.true_or]

def b2731 : Bucket := ([2271, 286, 859], [[8, 6, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2731 : b2731.2.all (fun w => decide (numericShortKey w = b2731.1)) = true := by decide +kernel

private theorem baseline2731 : (mixedCheck b2731 || distinguishes numericPairs b2731) = true := by
  rw [show mixedCheck b2731 = true from (numericMixedCheck_eq b2731).symm.trans (by decide +kernel : numericMixedCheck b2731 = true), Bool.true_or]

private theorem pass2731 : (mixedCheck b2731 || distinguishes numericPairs b2731 || distinguishes (singletonReturnKey 26) b2731) = true := by
  rw [baseline2731, Bool.true_or]

def b2732 : Bucket := ([2272, 270, 790], [[6, 6, 5, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs2732 : b2732.2.all (fun w => decide (numericShortKey w = b2732.1)) = true := by decide +kernel

private theorem baseline2732 : (mixedCheck b2732 || distinguishes numericPairs b2732) = true := by
  rw [show mixedCheck b2732 = true from (numericMixedCheck_eq b2732).symm.trans (by decide +kernel : numericMixedCheck b2732 = true), Bool.true_or]

private theorem pass2732 : (mixedCheck b2732 || distinguishes numericPairs b2732 || distinguishes (singletonReturnKey 26) b2732) = true := by
  rw [baseline2732, Bool.true_or]

def b2733 : Bucket := ([2273, 256, 740], [[8, 5, 4, 4, 4, 3, 3, 1], [8, 7, 7, 5, 2, 1, 1, 1]])

private theorem hs2733 : b2733.2.all (fun w => decide (numericShortKey w = b2733.1)) = true := by decide +kernel

private theorem baseline2733 : (mixedCheck b2733 || distinguishes numericPairs b2733) = true := by
  rw [show mixedCheck b2733 = true from (numericMixedCheck_eq b2733).symm.trans (by decide +kernel : numericMixedCheck b2733 = true), Bool.true_or]

private theorem pass2733 : (mixedCheck b2733 || distinguishes numericPairs b2733 || distinguishes (singletonReturnKey 26) b2733) = true := by
  rw [baseline2733, Bool.true_or]

def b2734 : Bucket := ([2273, 263, 768], [[6, 6, 4, 4, 4, 2, 2, 2, 1, 1]])

private theorem hs2734 : b2734.2.all (fun w => decide (numericShortKey w = b2734.1)) = true := by decide +kernel

private theorem baseline2734 : (mixedCheck b2734 || distinguishes numericPairs b2734) = true := by
  rw [show mixedCheck b2734 = true from (numericMixedCheck_eq b2734).symm.trans (by decide +kernel : numericMixedCheck b2734 = true), Bool.true_or]

private theorem pass2734 : (mixedCheck b2734 || distinguishes numericPairs b2734 || distinguishes (singletonReturnKey 26) b2734) = true := by
  rw [baseline2734, Bool.true_or]

def b2735 : Bucket := ([2273, 269, 786], [[7, 6, 6, 5, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2735 : b2735.2.all (fun w => decide (numericShortKey w = b2735.1)) = true := by decide +kernel

private theorem baseline2735 : (mixedCheck b2735 || distinguishes numericPairs b2735) = true := by
  rw [show mixedCheck b2735 = true from (numericMixedCheck_eq b2735).symm.trans (by decide +kernel : numericMixedCheck b2735 = true), Bool.true_or]

private theorem pass2735 : (mixedCheck b2735 || distinguishes numericPairs b2735 || distinguishes (singletonReturnKey 26) b2735) = true := by
  rw [baseline2735, Bool.true_or]

def b2736 : Bucket := ([2273, 272, 810], [[7, 7, 3, 3, 3, 3, 2, 2, 1, 1]])

private theorem hs2736 : b2736.2.all (fun w => decide (numericShortKey w = b2736.1)) = true := by decide +kernel

private theorem baseline2736 : (mixedCheck b2736 || distinguishes numericPairs b2736) = true := by
  rw [show mixedCheck b2736 = true from (numericMixedCheck_eq b2736).symm.trans (by decide +kernel : numericMixedCheck b2736 = true), Bool.true_or]

private theorem pass2736 : (mixedCheck b2736 || distinguishes numericPairs b2736 || distinguishes (singletonReturnKey 26) b2736) = true := by
  rw [baseline2736, Bool.true_or]

def b2737 : Bucket := ([2273, 295, 925], [[12, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1], [12, 5, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2737 : b2737.2.all (fun w => decide (numericShortKey w = b2737.1)) = true := by decide +kernel

private theorem baseline2737 : (mixedCheck b2737 || distinguishes numericPairs b2737) = true := by
  rw [show mixedCheck b2737 = true from (numericMixedCheck_eq b2737).symm.trans (by decide +kernel : numericMixedCheck b2737 = true), Bool.true_or]

private theorem pass2737 : (mixedCheck b2737 || distinguishes numericPairs b2737 || distinguishes (singletonReturnKey 26) b2737) = true := by
  rw [baseline2737, Bool.true_or]

def b2738 : Bucket := ([2274, 282, 872], [[9, 4, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs2738 : b2738.2.all (fun w => decide (numericShortKey w = b2738.1)) = true := by decide +kernel

private theorem baseline2738 : (mixedCheck b2738 || distinguishes numericPairs b2738) = true := by
  rw [show mixedCheck b2738 = true from (numericMixedCheck_eq b2738).symm.trans (by decide +kernel : numericMixedCheck b2738 = true), Bool.true_or]

private theorem pass2738 : (mixedCheck b2738 || distinguishes numericPairs b2738 || distinguishes (singletonReturnKey 26) b2738) = true := by
  rw [baseline2738, Bool.true_or]

def b2739 : Bucket := ([2276, 295, 909], [[11, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2739 : b2739.2.all (fun w => decide (numericShortKey w = b2739.1)) = true := by decide +kernel

private theorem baseline2739 : (mixedCheck b2739 || distinguishes numericPairs b2739) = true := by
  rw [show mixedCheck b2739 = true from (numericMixedCheck_eq b2739).symm.trans (by decide +kernel : numericMixedCheck b2739 = true), Bool.true_or]

private theorem pass2739 : (mixedCheck b2739 || distinguishes numericPairs b2739 || distinguishes (singletonReturnKey 26) b2739) = true := by
  rw [baseline2739, Bool.true_or]

def b2740 : Bucket := ([2277, 252, 727], [[7, 5, 4, 4, 4, 4, 2, 1, 1]])

private theorem hs2740 : b2740.2.all (fun w => decide (numericShortKey w = b2740.1)) = true := by decide +kernel

private theorem baseline2740 : (mixedCheck b2740 || distinguishes numericPairs b2740) = true := by
  rw [show mixedCheck b2740 = true from (numericMixedCheck_eq b2740).symm.trans (by decide +kernel : numericMixedCheck b2740 = true), Bool.true_or]

private theorem pass2740 : (mixedCheck b2740 || distinguishes numericPairs b2740 || distinguishes (singletonReturnKey 26) b2740) = true := by
  rw [baseline2740, Bool.true_or]

def b2741 : Bucket := ([2277, 284, 856], [[8, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [9, 7, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2741 : b2741.2.all (fun w => decide (numericShortKey w = b2741.1)) = true := by decide +kernel

private theorem baseline2741 : (mixedCheck b2741 || distinguishes numericPairs b2741) = true := by
  have pass : numericMixedCheck b2741 = true :=
    numericMixedCheck_of_doubleton (a := [8, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]) (b := [9, 7, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1]) rfl
      (numericEmptyRows_ne_of_return [8, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] [9, 7, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1] 81 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  rw [← numericMixedCheck_eq b2741, pass, Bool.true_or]

private theorem pass2741 : (mixedCheck b2741 || distinguishes numericPairs b2741 || distinguishes (singletonReturnKey 26) b2741) = true := by
  rw [baseline2741, Bool.true_or]

def b2742 : Bucket := ([2278, 276, 842], [[7, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2742 : b2742.2.all (fun w => decide (numericShortKey w = b2742.1)) = true := by decide +kernel

private theorem baseline2742 : (mixedCheck b2742 || distinguishes numericPairs b2742) = true := by
  rw [show mixedCheck b2742 = true from (numericMixedCheck_eq b2742).symm.trans (by decide +kernel : numericMixedCheck b2742 = true), Bool.true_or]

private theorem pass2742 : (mixedCheck b2742 || distinguishes numericPairs b2742 || distinguishes (singletonReturnKey 26) b2742) = true := by
  rw [baseline2742, Bool.true_or]

def b2743 : Bucket := ([2278, 279, 823], [[6, 6, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2743 : b2743.2.all (fun w => decide (numericShortKey w = b2743.1)) = true := by decide +kernel

private theorem baseline2743 : (mixedCheck b2743 || distinguishes numericPairs b2743) = true := by
  rw [show mixedCheck b2743 = true from (numericMixedCheck_eq b2743).symm.trans (by decide +kernel : numericMixedCheck b2743 = true), Bool.true_or]

private theorem pass2743 : (mixedCheck b2743 || distinguishes numericPairs b2743 || distinguishes (singletonReturnKey 26) b2743) = true := by
  rw [baseline2743, Bool.true_or]

def b2744 : Bucket := ([2279, 256, 747], [[8, 5, 5, 5, 4, 3, 1, 1], [8, 6, 6, 5, 4, 1, 1, 1]])

private theorem hs2744 : b2744.2.all (fun w => decide (numericShortKey w = b2744.1)) = true := by decide +kernel

private theorem baseline2744 : (mixedCheck b2744 || distinguishes numericPairs b2744) = true := by
  rw [show mixedCheck b2744 = true from (numericMixedCheck_eq b2744).symm.trans (by decide +kernel : numericMixedCheck b2744 = true), Bool.true_or]

private theorem pass2744 : (mixedCheck b2744 || distinguishes numericPairs b2744 || distinguishes (singletonReturnKey 26) b2744) = true := by
  rw [baseline2744, Bool.true_or]

def b2745 : Bucket := ([2279, 266, 772], [[6, 6, 5, 3, 3, 2, 2, 2, 2, 1]])

private theorem hs2745 : b2745.2.all (fun w => decide (numericShortKey w = b2745.1)) = true := by decide +kernel

private theorem baseline2745 : (mixedCheck b2745 || distinguishes numericPairs b2745) = true := by
  rw [show mixedCheck b2745 = true from (numericMixedCheck_eq b2745).symm.trans (by decide +kernel : numericMixedCheck b2745 = true), Bool.true_or]

private theorem pass2745 : (mixedCheck b2745 || distinguishes numericPairs b2745 || distinguishes (singletonReturnKey 26) b2745) = true := by
  rw [baseline2745, Bool.true_or]

def b2746 : Bucket := ([2280, 268, 809], [[7, 4, 4, 3, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs2746 : b2746.2.all (fun w => decide (numericShortKey w = b2746.1)) = true := by decide +kernel

private theorem baseline2746 : (mixedCheck b2746 || distinguishes numericPairs b2746) = true := by
  rw [show mixedCheck b2746 = true from (numericMixedCheck_eq b2746).symm.trans (by decide +kernel : numericMixedCheck b2746 = true), Bool.true_or]

private theorem pass2746 : (mixedCheck b2746 || distinguishes numericPairs b2746 || distinguishes (singletonReturnKey 26) b2746) = true := by
  rw [baseline2746, Bool.true_or]

def b2747 : Bucket := ([2280, 275, 842], [[9, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs2747 : b2747.2.all (fun w => decide (numericShortKey w = b2747.1)) = true := by decide +kernel

private theorem baseline2747 : (mixedCheck b2747 || distinguishes numericPairs b2747) = true := by
  rw [show mixedCheck b2747 = true from (numericMixedCheck_eq b2747).symm.trans (by decide +kernel : numericMixedCheck b2747 = true), Bool.true_or]

private theorem pass2747 : (mixedCheck b2747 || distinguishes numericPairs b2747 || distinguishes (singletonReturnKey 26) b2747) = true := by
  rw [baseline2747, Bool.true_or]

def b2748 : Bucket := ([2280, 282, 840], [[8, 8, 3, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs2748 : b2748.2.all (fun w => decide (numericShortKey w = b2748.1)) = true := by decide +kernel

private theorem baseline2748 : (mixedCheck b2748 || distinguishes numericPairs b2748) = true := by
  rw [show mixedCheck b2748 = true from (numericMixedCheck_eq b2748).symm.trans (by decide +kernel : numericMixedCheck b2748 = true), Bool.true_or]

private theorem pass2748 : (mixedCheck b2748 || distinguishes numericPairs b2748 || distinguishes (singletonReturnKey 26) b2748) = true := by
  rw [baseline2748, Bool.true_or]

def b2749 : Bucket := ([2281, 291, 901], [[10, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2749 : b2749.2.all (fun w => decide (numericShortKey w = b2749.1)) = true := by decide +kernel

private theorem baseline2749 : (mixedCheck b2749 || distinguishes numericPairs b2749) = true := by
  rw [show mixedCheck b2749 = true from (numericMixedCheck_eq b2749).symm.trans (by decide +kernel : numericMixedCheck b2749 = true), Bool.true_or]

private theorem pass2749 : (mixedCheck b2749 || distinguishes numericPairs b2749 || distinguishes (singletonReturnKey 26) b2749) = true := by
  rw [baseline2749, Bool.true_or]

def b2750 : Bucket := ([2282, 261, 764], [[6, 6, 4, 4, 4, 3, 2, 1, 1, 1]])

private theorem hs2750 : b2750.2.all (fun w => decide (numericShortKey w = b2750.1)) = true := by decide +kernel

private theorem baseline2750 : (mixedCheck b2750 || distinguishes numericPairs b2750) = true := by
  rw [show mixedCheck b2750 = true from (numericMixedCheck_eq b2750).symm.trans (by decide +kernel : numericMixedCheck b2750 = true), Bool.true_or]

private theorem pass2750 : (mixedCheck b2750 || distinguishes numericPairs b2750 || distinguishes (singletonReturnKey 26) b2750) = true := by
  rw [baseline2750, Bool.true_or]

def b2751 : Bucket := ([2283, 285, 886], [[10, 4, 4, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs2751 : b2751.2.all (fun w => decide (numericShortKey w = b2751.1)) = true := by decide +kernel

private theorem baseline2751 : (mixedCheck b2751 || distinguishes numericPairs b2751) = true := by
  rw [show mixedCheck b2751 = true from (numericMixedCheck_eq b2751).symm.trans (by decide +kernel : numericMixedCheck b2751 = true), Bool.true_or]

private theorem pass2751 : (mixedCheck b2751 || distinguishes numericPairs b2751 || distinguishes (singletonReturnKey 26) b2751) = true := by
  rw [baseline2751, Bool.true_or]

def b2752 : Bucket := ([2284, 277, 842], [[7, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2752 : b2752.2.all (fun w => decide (numericShortKey w = b2752.1)) = true := by decide +kernel

private theorem baseline2752 : (mixedCheck b2752 || distinguishes numericPairs b2752) = true := by
  rw [show mixedCheck b2752 = true from (numericMixedCheck_eq b2752).symm.trans (by decide +kernel : numericMixedCheck b2752 = true), Bool.true_or]

private theorem pass2752 : (mixedCheck b2752 || distinguishes numericPairs b2752 || distinguishes (singletonReturnKey 26) b2752) = true := by
  rw [baseline2752, Bool.true_or]

def b2753 : Bucket := ([2285, 252, 719], [[7, 6, 5, 5, 4, 3, 1, 1]])

private theorem hs2753 : b2753.2.all (fun w => decide (numericShortKey w = b2753.1)) = true := by decide +kernel

private theorem baseline2753 : (mixedCheck b2753 || distinguishes numericPairs b2753) = true := by
  rw [show mixedCheck b2753 = true from (numericMixedCheck_eq b2753).symm.trans (by decide +kernel : numericMixedCheck b2753 = true), Bool.true_or]

private theorem pass2753 : (mixedCheck b2753 || distinguishes numericPairs b2753 || distinguishes (singletonReturnKey 26) b2753) = true := by
  rw [baseline2753, Bool.true_or]

def b2754 : Bucket := ([2285, 260, 750], [[7, 5, 4, 4, 4, 2, 2, 2, 2]])

private theorem hs2754 : b2754.2.all (fun w => decide (numericShortKey w = b2754.1)) = true := by decide +kernel

private theorem baseline2754 : (mixedCheck b2754 || distinguishes numericPairs b2754) = true := by
  rw [show mixedCheck b2754 = true from (numericMixedCheck_eq b2754).symm.trans (by decide +kernel : numericMixedCheck b2754 = true), Bool.true_or]

private theorem pass2754 : (mixedCheck b2754 || distinguishes numericPairs b2754 || distinguishes (singletonReturnKey 26) b2754) = true := by
  rw [baseline2754, Bool.true_or]

def b2755 : Bucket := ([2285, 271, 811], [[6, 4, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2755 : b2755.2.all (fun w => decide (numericShortKey w = b2755.1)) = true := by decide +kernel

private theorem baseline2755 : (mixedCheck b2755 || distinguishes numericPairs b2755) = true := by
  rw [show mixedCheck b2755 = true from (numericMixedCheck_eq b2755).symm.trans (by decide +kernel : numericMixedCheck b2755 = true), Bool.true_or]

private theorem pass2755 : (mixedCheck b2755 || distinguishes numericPairs b2755 || distinguishes (singletonReturnKey 26) b2755) = true := by
  rw [baseline2755, Bool.true_or]

def b2756 : Bucket := ([2285, 272, 825], [[7, 4, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs2756 : b2756.2.all (fun w => decide (numericShortKey w = b2756.1)) = true := by decide +kernel

private theorem baseline2756 : (mixedCheck b2756 || distinguishes numericPairs b2756) = true := by
  rw [show mixedCheck b2756 = true from (numericMixedCheck_eq b2756).symm.trans (by decide +kernel : numericMixedCheck b2756 = true), Bool.true_or]

private theorem pass2756 : (mixedCheck b2756 || distinguishes numericPairs b2756 || distinguishes (singletonReturnKey 26) b2756) = true := by
  rw [baseline2756, Bool.true_or]

def b2757 : Bucket := ([2285, 283, 886], [[8, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2757 : b2757.2.all (fun w => decide (numericShortKey w = b2757.1)) = true := by decide +kernel

private theorem baseline2757 : (mixedCheck b2757 || distinguishes numericPairs b2757) = true := by
  rw [show mixedCheck b2757 = true from (numericMixedCheck_eq b2757).symm.trans (by decide +kernel : numericMixedCheck b2757 = true), Bool.true_or]

private theorem pass2757 : (mixedCheck b2757 || distinguishes numericPairs b2757 || distinguishes (singletonReturnKey 26) b2757) = true := by
  rw [baseline2757, Bool.true_or]

def b2758 : Bucket := ([2285, 294, 916], [[10, 6, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2758 : b2758.2.all (fun w => decide (numericShortKey w = b2758.1)) = true := by decide +kernel

private theorem baseline2758 : (mixedCheck b2758 || distinguishes numericPairs b2758) = true := by
  rw [show mixedCheck b2758 = true from (numericMixedCheck_eq b2758).symm.trans (by decide +kernel : numericMixedCheck b2758 = true), Bool.true_or]

private theorem pass2758 : (mixedCheck b2758 || distinguishes numericPairs b2758 || distinguishes (singletonReturnKey 26) b2758) = true := by
  rw [baseline2758, Bool.true_or]

def b2759 : Bucket := ([2285, 295, 905], [[11, 6, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2759 : b2759.2.all (fun w => decide (numericShortKey w = b2759.1)) = true := by decide +kernel

private theorem baseline2759 : (mixedCheck b2759 || distinguishes numericPairs b2759) = true := by
  rw [show mixedCheck b2759 = true from (numericMixedCheck_eq b2759).symm.trans (by decide +kernel : numericMixedCheck b2759 = true), Bool.true_or]

private theorem pass2759 : (mixedCheck b2759 || distinguishes numericPairs b2759 || distinguishes (singletonReturnKey 26) b2759) = true := by
  rw [baseline2759, Bool.true_or]

def b2760 : Bucket := ([2286, 267, 805], [[8, 5, 5, 5, 4, 1, 1, 1, 1, 1]])

private theorem hs2760 : b2760.2.all (fun w => decide (numericShortKey w = b2760.1)) = true := by decide +kernel

private theorem baseline2760 : (mixedCheck b2760 || distinguishes numericPairs b2760) = true := by
  rw [show mixedCheck b2760 = true from (numericMixedCheck_eq b2760).symm.trans (by decide +kernel : numericMixedCheck b2760 = true), Bool.true_or]

private theorem pass2760 : (mixedCheck b2760 || distinguishes numericPairs b2760 || distinguishes (singletonReturnKey 26) b2760) = true := by
  rw [baseline2760, Bool.true_or]

def b2761 : Bucket := ([2286, 273, 804], [[8, 6, 4, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs2761 : b2761.2.all (fun w => decide (numericShortKey w = b2761.1)) = true := by decide +kernel

private theorem baseline2761 : (mixedCheck b2761 || distinguishes numericPairs b2761) = true := by
  rw [show mixedCheck b2761 = true from (numericMixedCheck_eq b2761).symm.trans (by decide +kernel : numericMixedCheck b2761 = true), Bool.true_or]

private theorem pass2761 : (mixedCheck b2761 || distinguishes numericPairs b2761 || distinguishes (singletonReturnKey 26) b2761) = true := by
  rw [baseline2761, Bool.true_or]

def b2762 : Bucket := ([2287, 269, 789], [[6, 6, 6, 4, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs2762 : b2762.2.all (fun w => decide (numericShortKey w = b2762.1)) = true := by decide +kernel

private theorem baseline2762 : (mixedCheck b2762 || distinguishes numericPairs b2762) = true := by
  rw [show mixedCheck b2762 = true from (numericMixedCheck_eq b2762).symm.trans (by decide +kernel : numericMixedCheck b2762 = true), Bool.true_or]

private theorem pass2762 : (mixedCheck b2762 || distinguishes numericPairs b2762 || distinguishes (singletonReturnKey 26) b2762) = true := by
  rw [baseline2762, Bool.true_or]

def b2763 : Bucket := ([2288, 280, 825], [[7, 5, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2763 : b2763.2.all (fun w => decide (numericShortKey w = b2763.1)) = true := by decide +kernel

private theorem baseline2763 : (mixedCheck b2763 || distinguishes numericPairs b2763) = true := by
  rw [show mixedCheck b2763 = true from (numericMixedCheck_eq b2763).symm.trans (by decide +kernel : numericMixedCheck b2763 = true), Bool.true_or]

private theorem pass2763 : (mixedCheck b2763 || distinguishes numericPairs b2763 || distinguishes (singletonReturnKey 26) b2763) = true := by
  rw [baseline2763, Bool.true_or]

def b2764 : Bucket := ([2289, 256, 739], [[6, 5, 4, 4, 3, 3, 3, 2, 1, 1]])

private theorem hs2764 : b2764.2.all (fun w => decide (numericShortKey w = b2764.1)) = true := by decide +kernel

private theorem baseline2764 : (mixedCheck b2764 || distinguishes numericPairs b2764) = true := by
  rw [show mixedCheck b2764 = true from (numericMixedCheck_eq b2764).symm.trans (by decide +kernel : numericMixedCheck b2764 = true), Bool.true_or]

private theorem pass2764 : (mixedCheck b2764 || distinguishes numericPairs b2764 || distinguishes (singletonReturnKey 26) b2764) = true := by
  rw [baseline2764, Bool.true_or]

def b2765 : Bucket := ([2289, 263, 763], [[7, 7, 7, 4, 2, 2, 1, 1, 1]])

private theorem hs2765 : b2765.2.all (fun w => decide (numericShortKey w = b2765.1)) = true := by decide +kernel

private theorem baseline2765 : (mixedCheck b2765 || distinguishes numericPairs b2765) = true := by
  rw [show mixedCheck b2765 = true from (numericMixedCheck_eq b2765).symm.trans (by decide +kernel : numericMixedCheck b2765 = true), Bool.true_or]

private theorem pass2765 : (mixedCheck b2765 || distinguishes numericPairs b2765 || distinguishes (singletonReturnKey 26) b2765) = true := by
  rw [baseline2765, Bool.true_or]

def b2766 : Bucket := ([2289, 266, 768], [[7, 5, 5, 3, 2, 2, 2, 2, 2, 2]])

private theorem hs2766 : b2766.2.all (fun w => decide (numericShortKey w = b2766.1)) = true := by decide +kernel

private theorem baseline2766 : (mixedCheck b2766 || distinguishes numericPairs b2766) = true := by
  rw [show mixedCheck b2766 = true from (numericMixedCheck_eq b2766).symm.trans (by decide +kernel : numericMixedCheck b2766 = true), Bool.true_or]

private theorem pass2766 : (mixedCheck b2766 || distinguishes numericPairs b2766 || distinguishes (singletonReturnKey 26) b2766) = true := by
  rw [baseline2766, Bool.true_or]

def b2767 : Bucket := ([2289, 269, 817], [[9, 4, 4, 4, 4, 3, 2, 1, 1], [9, 7, 6, 5, 1, 1, 1, 1, 1]])

private theorem hs2767 : b2767.2.all (fun w => decide (numericShortKey w = b2767.1)) = true := by decide +kernel

private theorem baseline2767 : (mixedCheck b2767 || distinguishes numericPairs b2767) = true := by
  rw [show mixedCheck b2767 = true from (numericMixedCheck_eq b2767).symm.trans (by decide +kernel : numericMixedCheck b2767 = true), Bool.true_or]

private theorem pass2767 : (mixedCheck b2767 || distinguishes numericPairs b2767 || distinguishes (singletonReturnKey 26) b2767) = true := by
  rw [baseline2767, Bool.true_or]

def b2768 : Bucket := ([2289, 273, 823], [[6, 5, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2768 : b2768.2.all (fun w => decide (numericShortKey w = b2768.1)) = true := by decide +kernel

private theorem baseline2768 : (mixedCheck b2768 || distinguishes numericPairs b2768) = true := by
  rw [show mixedCheck b2768 = true from (numericMixedCheck_eq b2768).symm.trans (by decide +kernel : numericMixedCheck b2768 = true), Bool.true_or]

private theorem pass2768 : (mixedCheck b2768 || distinguishes numericPairs b2768 || distinguishes (singletonReturnKey 26) b2768) = true := by
  rw [baseline2768, Bool.true_or]

def b2769 : Bucket := ([2289, 278, 844], [[7, 5, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2769 : b2769.2.all (fun w => decide (numericShortKey w = b2769.1)) = true := by decide +kernel

private theorem baseline2769 : (mixedCheck b2769 || distinguishes numericPairs b2769) = true := by
  rw [show mixedCheck b2769 = true from (numericMixedCheck_eq b2769).symm.trans (by decide +kernel : numericMixedCheck b2769 = true), Bool.true_or]

private theorem pass2769 : (mixedCheck b2769 || distinguishes numericPairs b2769 || distinguishes (singletonReturnKey 26) b2769) = true := by
  rw [baseline2769, Bool.true_or]

def b2770 : Bucket := ([2289, 279, 838], [[8, 8, 6, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2770 : b2770.2.all (fun w => decide (numericShortKey w = b2770.1)) = true := by decide +kernel

private theorem baseline2770 : (mixedCheck b2770 || distinguishes numericPairs b2770) = true := by
  rw [show mixedCheck b2770 = true from (numericMixedCheck_eq b2770).symm.trans (by decide +kernel : numericMixedCheck b2770 = true), Bool.true_or]

private theorem pass2770 : (mixedCheck b2770 || distinguishes numericPairs b2770 || distinguishes (singletonReturnKey 26) b2770) = true := by
  rw [baseline2770, Bool.true_or]

def b2771 : Bucket := ([2291, 267, 783], [[6, 6, 5, 5, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs2771 : b2771.2.all (fun w => decide (numericShortKey w = b2771.1)) = true := by decide +kernel

private theorem baseline2771 : (mixedCheck b2771 || distinguishes numericPairs b2771) = true := by
  rw [show mixedCheck b2771 = true from (numericMixedCheck_eq b2771).symm.trans (by decide +kernel : numericMixedCheck b2771 = true), Bool.true_or]

private theorem pass2771 : (mixedCheck b2771 || distinguishes numericPairs b2771 || distinguishes (singletonReturnKey 26) b2771) = true := by
  rw [baseline2771, Bool.true_or]

def b2772 : Bucket := ([2291, 281, 852], [[9, 9, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs2772 : b2772.2.all (fun w => decide (numericShortKey w = b2772.1)) = true := by decide +kernel

private theorem baseline2772 : (mixedCheck b2772 || distinguishes numericPairs b2772) = true := by
  rw [show mixedCheck b2772 = true from (numericMixedCheck_eq b2772).symm.trans (by decide +kernel : numericMixedCheck b2772 = true), Bool.true_or]

private theorem pass2772 : (mixedCheck b2772 || distinguishes numericPairs b2772 || distinguishes (singletonReturnKey 26) b2772) = true := by
  rw [baseline2772, Bool.true_or]

def b2773 : Bucket := ([2292, 260, 751], [[6, 5, 5, 4, 4, 2, 2, 2, 1, 1]])

private theorem hs2773 : b2773.2.all (fun w => decide (numericShortKey w = b2773.1)) = true := by decide +kernel

private theorem baseline2773 : (mixedCheck b2773 || distinguishes numericPairs b2773) = true := by
  rw [show mixedCheck b2773 = true from (numericMixedCheck_eq b2773).symm.trans (by decide +kernel : numericMixedCheck b2773 = true), Bool.true_or]

private theorem pass2773 : (mixedCheck b2773 || distinguishes numericPairs b2773 || distinguishes (singletonReturnKey 26) b2773) = true := by
  rw [baseline2773, Bool.true_or]

def b2774 : Bucket := ([2292, 267, 802], [[7, 4, 4, 4, 4, 2, 2, 2, 1, 1, 1]])

private theorem hs2774 : b2774.2.all (fun w => decide (numericShortKey w = b2774.1)) = true := by decide +kernel

private theorem baseline2774 : (mixedCheck b2774 || distinguishes numericPairs b2774) = true := by
  rw [show mixedCheck b2774 = true from (numericMixedCheck_eq b2774).symm.trans (by decide +kernel : numericMixedCheck b2774 = true), Bool.true_or]

private theorem pass2774 : (mixedCheck b2774 || distinguishes numericPairs b2774 || distinguishes (singletonReturnKey 26) b2774) = true := by
  rw [baseline2774, Bool.true_or]

def b2775 : Bucket := ([2293, 265, 770], [[7, 5, 4, 4, 2, 2, 2, 2, 2, 2]])

private theorem hs2775 : b2775.2.all (fun w => decide (numericShortKey w = b2775.1)) = true := by decide +kernel

private theorem baseline2775 : (mixedCheck b2775 || distinguishes numericPairs b2775) = true := by
  rw [show mixedCheck b2775 = true from (numericMixedCheck_eq b2775).symm.trans (by decide +kernel : numericMixedCheck b2775 = true), Bool.true_or]

private theorem pass2775 : (mixedCheck b2775 || distinguishes numericPairs b2775 || distinguishes (singletonReturnKey 26) b2775) = true := by
  rw [baseline2775, Bool.true_or]

def b2776 : Bucket := ([2294, 275, 821], [[7, 6, 5, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs2776 : b2776.2.all (fun w => decide (numericShortKey w = b2776.1)) = true := by decide +kernel

private theorem baseline2776 : (mixedCheck b2776 || distinguishes numericPairs b2776) = true := by
  rw [show mixedCheck b2776 = true from (numericMixedCheck_eq b2776).symm.trans (by decide +kernel : numericMixedCheck b2776 = true), Bool.true_or]

private theorem pass2776 : (mixedCheck b2776 || distinguishes numericPairs b2776 || distinguishes (singletonReturnKey 26) b2776) = true := by
  rw [baseline2776, Bool.true_or]

def b2777 : Bucket := ([2295, 268, 798], [[7, 6, 3, 3, 3, 3, 2, 2, 2, 1]])

private theorem hs2777 : b2777.2.all (fun w => decide (numericShortKey w = b2777.1)) = true := by decide +kernel

private theorem baseline2777 : (mixedCheck b2777 || distinguishes numericPairs b2777) = true := by
  rw [show mixedCheck b2777 = true from (numericMixedCheck_eq b2777).symm.trans (by decide +kernel : numericMixedCheck b2777 = true), Bool.true_or]

private theorem pass2777 : (mixedCheck b2777 || distinguishes numericPairs b2777 || distinguishes (singletonReturnKey 26) b2777) = true := by
  rw [baseline2777, Bool.true_or]

def b2778 : Bucket := ([2295, 276, 817], [[8, 8, 5, 2, 2, 2, 2, 2, 1]])

private theorem hs2778 : b2778.2.all (fun w => decide (numericShortKey w = b2778.1)) = true := by decide +kernel

private theorem baseline2778 : (mixedCheck b2778 || distinguishes numericPairs b2778) = true := by
  rw [show mixedCheck b2778 = true from (numericMixedCheck_eq b2778).symm.trans (by decide +kernel : numericMixedCheck b2778 = true), Bool.true_or]

private theorem pass2778 : (mixedCheck b2778 || distinguishes numericPairs b2778 || distinguishes (singletonReturnKey 26) b2778) = true := by
  rw [baseline2778, Bool.true_or]

def b2779 : Bucket := ([2295, 276, 822], [[7, 7, 3, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs2779 : b2779.2.all (fun w => decide (numericShortKey w = b2779.1)) = true := by decide +kernel

private theorem baseline2779 : (mixedCheck b2779 || distinguishes numericPairs b2779) = true := by
  rw [show mixedCheck b2779 = true from (numericMixedCheck_eq b2779).symm.trans (by decide +kernel : numericMixedCheck b2779 = true), Bool.true_or]

private theorem pass2779 : (mixedCheck b2779 || distinguishes numericPairs b2779 || distinguishes (singletonReturnKey 26) b2779) = true := by
  rw [baseline2779, Bool.true_or]

def b2780 : Bucket := ([2296, 277, 835], [[9, 5, 3, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs2780 : b2780.2.all (fun w => decide (numericShortKey w = b2780.1)) = true := by decide +kernel

private theorem baseline2780 : (mixedCheck b2780 || distinguishes numericPairs b2780) = true := by
  rw [show mixedCheck b2780 = true from (numericMixedCheck_eq b2780).symm.trans (by decide +kernel : numericMixedCheck b2780 = true), Bool.true_or]

private theorem pass2780 : (mixedCheck b2780 || distinguishes numericPairs b2780 || distinguishes (singletonReturnKey 26) b2780) = true := by
  rw [baseline2780, Bool.true_or]

def b2781 : Bucket := ([2296, 285, 880], [[10, 4, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs2781 : b2781.2.all (fun w => decide (numericShortKey w = b2781.1)) = true := by decide +kernel

private theorem baseline2781 : (mixedCheck b2781 || distinguishes numericPairs b2781) = true := by
  rw [show mixedCheck b2781 = true from (numericMixedCheck_eq b2781).symm.trans (by decide +kernel : numericMixedCheck b2781 = true), Bool.true_or]

private theorem pass2781 : (mixedCheck b2781 || distinguishes numericPairs b2781 || distinguishes (singletonReturnKey 26) b2781) = true := by
  rw [baseline2781, Bool.true_or]

def b2782 : Bucket := ([2297, 260, 749], [[6, 6, 5, 4, 3, 3, 2, 2, 1]])

private theorem hs2782 : b2782.2.all (fun w => decide (numericShortKey w = b2782.1)) = true := by decide +kernel

private theorem baseline2782 : (mixedCheck b2782 || distinguishes numericPairs b2782) = true := by
  rw [show mixedCheck b2782 = true from (numericMixedCheck_eq b2782).symm.trans (by decide +kernel : numericMixedCheck b2782 = true), Bool.true_or]

private theorem pass2782 : (mixedCheck b2782 || distinguishes numericPairs b2782 || distinguishes (singletonReturnKey 26) b2782) = true := by
  rw [baseline2782, Bool.true_or]

def b2783 : Bucket := ([2297, 274, 818], [[8, 8, 6, 2, 2, 2, 2, 1, 1]])

private theorem hs2783 : b2783.2.all (fun w => decide (numericShortKey w = b2783.1)) = true := by decide +kernel

private theorem baseline2783 : (mixedCheck b2783 || distinguishes numericPairs b2783) = true := by
  rw [show mixedCheck b2783 = true from (numericMixedCheck_eq b2783).symm.trans (by decide +kernel : numericMixedCheck b2783 = true), Bool.true_or]

private theorem pass2783 : (mixedCheck b2783 || distinguishes numericPairs b2783 || distinguishes (singletonReturnKey 26) b2783) = true := by
  rw [baseline2783, Bool.true_or]

def b2784 : Bucket := ([2297, 281, 857], [[7, 6, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2784 : b2784.2.all (fun w => decide (numericShortKey w = b2784.1)) = true := by decide +kernel

private theorem baseline2784 : (mixedCheck b2784 || distinguishes numericPairs b2784) = true := by
  rw [show mixedCheck b2784 = true from (numericMixedCheck_eq b2784).symm.trans (by decide +kernel : numericMixedCheck b2784 = true), Bool.true_or]

private theorem pass2784 : (mixedCheck b2784 || distinguishes numericPairs b2784 || distinguishes (singletonReturnKey 26) b2784) = true := by
  rw [baseline2784, Bool.true_or]

def b2785 : Bucket := ([2297, 283, 857], [[9, 9, 4, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2785 : b2785.2.all (fun w => decide (numericShortKey w = b2785.1)) = true := by decide +kernel

private theorem baseline2785 : (mixedCheck b2785 || distinguishes numericPairs b2785) = true := by
  rw [show mixedCheck b2785 = true from (numericMixedCheck_eq b2785).symm.trans (by decide +kernel : numericMixedCheck b2785 = true), Bool.true_or]

private theorem pass2785 : (mixedCheck b2785 || distinguishes numericPairs b2785 || distinguishes (singletonReturnKey 26) b2785) = true := by
  rw [baseline2785, Bool.true_or]

def b2786 : Bucket := ([2298, 267, 794], [[8, 6, 3, 3, 3, 3, 3, 2, 1]])

private theorem hs2786 : b2786.2.all (fun w => decide (numericShortKey w = b2786.1)) = true := by decide +kernel

private theorem baseline2786 : (mixedCheck b2786 || distinguishes numericPairs b2786) = true := by
  rw [show mixedCheck b2786 = true from (numericMixedCheck_eq b2786).symm.trans (by decide +kernel : numericMixedCheck b2786 = true), Bool.true_or]

private theorem pass2786 : (mixedCheck b2786 || distinguishes numericPairs b2786 || distinguishes (singletonReturnKey 26) b2786) = true := by
  rw [baseline2786, Bool.true_or]

def b2787 : Bucket := ([2299, 271, 801], [[6, 5, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2787 : b2787.2.all (fun w => decide (numericShortKey w = b2787.1)) = true := by decide +kernel

private theorem baseline2787 : (mixedCheck b2787 || distinguishes numericPairs b2787) = true := by
  rw [show mixedCheck b2787 = true from (numericMixedCheck_eq b2787).symm.trans (by decide +kernel : numericMixedCheck b2787 = true), Bool.true_or]

private theorem pass2787 : (mixedCheck b2787 || distinguishes numericPairs b2787 || distinguishes (singletonReturnKey 26) b2787) = true := by
  rw [baseline2787, Bool.true_or]

def b2788 : Bucket := ([2299, 274, 812], [[8, 8, 3, 3, 3, 3, 2, 1, 1]])

private theorem hs2788 : b2788.2.all (fun w => decide (numericShortKey w = b2788.1)) = true := by decide +kernel

private theorem baseline2788 : (mixedCheck b2788 || distinguishes numericPairs b2788) = true := by
  rw [show mixedCheck b2788 = true from (numericMixedCheck_eq b2788).symm.trans (by decide +kernel : numericMixedCheck b2788 = true), Bool.true_or]

private theorem pass2788 : (mixedCheck b2788 || distinguishes numericPairs b2788 || distinguishes (singletonReturnKey 26) b2788) = true := by
  rw [baseline2788, Bool.true_or]

def b2789 : Bucket := ([2300, 283, 886], [[9, 4, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs2789 : b2789.2.all (fun w => decide (numericShortKey w = b2789.1)) = true := by decide +kernel

private theorem baseline2789 : (mixedCheck b2789 || distinguishes numericPairs b2789) = true := by
  rw [show mixedCheck b2789 = true from (numericMixedCheck_eq b2789).symm.trans (by decide +kernel : numericMixedCheck b2789 = true), Bool.true_or]

private theorem pass2789 : (mixedCheck b2789 || distinguishes numericPairs b2789 || distinguishes (singletonReturnKey 26) b2789) = true := by
  rw [baseline2789, Bool.true_or]

def b2790 : Bucket := ([2300, 287, 894], [[9, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2790 : b2790.2.all (fun w => decide (numericShortKey w = b2790.1)) = true := by decide +kernel

private theorem baseline2790 : (mixedCheck b2790 || distinguishes numericPairs b2790) = true := by
  rw [show mixedCheck b2790 = true from (numericMixedCheck_eq b2790).symm.trans (by decide +kernel : numericMixedCheck b2790 = true), Bool.true_or]

private theorem pass2790 : (mixedCheck b2790 || distinguishes numericPairs b2790 || distinguishes (singletonReturnKey 26) b2790) = true := by
  rw [baseline2790, Bool.true_or]

def b2791 : Bucket := ([2301, 256, 738], [[7, 7, 5, 5, 4, 2, 1, 1]])

private theorem hs2791 : b2791.2.all (fun w => decide (numericShortKey w = b2791.1)) = true := by decide +kernel

private theorem baseline2791 : (mixedCheck b2791 || distinguishes numericPairs b2791) = true := by
  rw [show mixedCheck b2791 = true from (numericMixedCheck_eq b2791).symm.trans (by decide +kernel : numericMixedCheck b2791 = true), Bool.true_or]

private theorem pass2791 : (mixedCheck b2791 || distinguishes numericPairs b2791 || distinguishes (singletonReturnKey 26) b2791) = true := by
  rw [baseline2791, Bool.true_or]

def b2792 : Bucket := ([2301, 280, 825], [[7, 5, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2792 : b2792.2.all (fun w => decide (numericShortKey w = b2792.1)) = true := by decide +kernel

private theorem baseline2792 : (mixedCheck b2792 || distinguishes numericPairs b2792) = true := by
  rw [show mixedCheck b2792 = true from (numericMixedCheck_eq b2792).symm.trans (by decide +kernel : numericMixedCheck b2792 = true), Bool.true_or]

private theorem pass2792 : (mixedCheck b2792 || distinguishes numericPairs b2792 || distinguishes (singletonReturnKey 26) b2792) = true := by
  rw [baseline2792, Bool.true_or]

def b2793 : Bucket := ([2301, 283, 871], [[8, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2793 : b2793.2.all (fun w => decide (numericShortKey w = b2793.1)) = true := by decide +kernel

private theorem baseline2793 : (mixedCheck b2793 || distinguishes numericPairs b2793) = true := by
  rw [show mixedCheck b2793 = true from (numericMixedCheck_eq b2793).symm.trans (by decide +kernel : numericMixedCheck b2793 = true), Bool.true_or]

private theorem pass2793 : (mixedCheck b2793 || distinguishes numericPairs b2793 || distinguishes (singletonReturnKey 26) b2793) = true := by
  rw [baseline2793, Bool.true_or]

def b2794 : Bucket := ([2303, 278, 842], [[7, 4, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2794 : b2794.2.all (fun w => decide (numericShortKey w = b2794.1)) = true := by decide +kernel

private theorem baseline2794 : (mixedCheck b2794 || distinguishes numericPairs b2794) = true := by
  rw [show mixedCheck b2794 = true from (numericMixedCheck_eq b2794).symm.trans (by decide +kernel : numericMixedCheck b2794 = true), Bool.true_or]

private theorem pass2794 : (mixedCheck b2794 || distinguishes numericPairs b2794 || distinguishes (singletonReturnKey 26) b2794) = true := by
  rw [baseline2794, Bool.true_or]

def b2795 : Bucket := ([2303, 287, 863], [[8, 8, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2795 : b2795.2.all (fun w => decide (numericShortKey w = b2795.1)) = true := by decide +kernel

private theorem baseline2795 : (mixedCheck b2795 || distinguishes numericPairs b2795) = true := by
  rw [show mixedCheck b2795 = true from (numericMixedCheck_eq b2795).symm.trans (by decide +kernel : numericMixedCheck b2795 = true), Bool.true_or]

private theorem pass2795 : (mixedCheck b2795 || distinguishes numericPairs b2795 || distinguishes (singletonReturnKey 26) b2795) = true := by
  rw [baseline2795, Bool.true_or]

def b2796 : Bucket := ([2304, 264, 765], [[7, 7, 7, 3, 3, 2, 1, 1, 1]])

private theorem hs2796 : b2796.2.all (fun w => decide (numericShortKey w = b2796.1)) = true := by decide +kernel

private theorem baseline2796 : (mixedCheck b2796 || distinguishes numericPairs b2796) = true := by
  rw [show mixedCheck b2796 = true from (numericMixedCheck_eq b2796).symm.trans (by decide +kernel : numericMixedCheck b2796 = true), Bool.true_or]

private theorem pass2796 : (mixedCheck b2796 || distinguishes numericPairs b2796 || distinguishes (singletonReturnKey 26) b2796) = true := by
  rw [baseline2796, Bool.true_or]

def b2797 : Bucket := ([2304, 272, 814], [[6, 6, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs2797 : b2797.2.all (fun w => decide (numericShortKey w = b2797.1)) = true := by decide +kernel

private theorem baseline2797 : (mixedCheck b2797 || distinguishes numericPairs b2797) = true := by
  rw [show mixedCheck b2797 = true from (numericMixedCheck_eq b2797).symm.trans (by decide +kernel : numericMixedCheck b2797 = true), Bool.true_or]

private theorem pass2797 : (mixedCheck b2797 || distinguishes numericPairs b2797 || distinguishes (singletonReturnKey 26) b2797) = true := by
  rw [baseline2797, Bool.true_or]

def b2798 : Bucket := ([2304, 281, 828], [[7, 5, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2798 : b2798.2.all (fun w => decide (numericShortKey w = b2798.1)) = true := by decide +kernel

private theorem baseline2798 : (mixedCheck b2798 || distinguishes numericPairs b2798) = true := by
  rw [show mixedCheck b2798 = true from (numericMixedCheck_eq b2798).symm.trans (by decide +kernel : numericMixedCheck b2798 = true), Bool.true_or]

private theorem pass2798 : (mixedCheck b2798 || distinguishes numericPairs b2798 || distinguishes (singletonReturnKey 26) b2798) = true := by
  rw [baseline2798, Bool.true_or]

def b2799 : Bucket := ([2304, 285, 859], [[7, 7, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2799 : b2799.2.all (fun w => decide (numericShortKey w = b2799.1)) = true := by decide +kernel

private theorem baseline2799 : (mixedCheck b2799 || distinguishes numericPairs b2799) = true := by
  rw [show mixedCheck b2799 = true from (numericMixedCheck_eq b2799).symm.trans (by decide +kernel : numericMixedCheck b2799 = true), Bool.true_or]

private theorem pass2799 : (mixedCheck b2799 || distinguishes numericPairs b2799 || distinguishes (singletonReturnKey 26) b2799) = true := by
  rw [baseline2799, Bool.true_or]

def b2800 : Bucket := ([2304, 290, 875], [[9, 7, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2800 : b2800.2.all (fun w => decide (numericShortKey w = b2800.1)) = true := by decide +kernel

private theorem baseline2800 : (mixedCheck b2800 || distinguishes numericPairs b2800) = true := by
  rw [show mixedCheck b2800 = true from (numericMixedCheck_eq b2800).symm.trans (by decide +kernel : numericMixedCheck b2800 = true), Bool.true_or]

private theorem pass2800 : (mixedCheck b2800 || distinguishes numericPairs b2800 || distinguishes (singletonReturnKey 26) b2800) = true := by
  rw [baseline2800, Bool.true_or]

def b2801 : Bucket := ([2305, 269, 794], [[6, 5, 5, 4, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs2801 : b2801.2.all (fun w => decide (numericShortKey w = b2801.1)) = true := by decide +kernel

private theorem baseline2801 : (mixedCheck b2801 || distinguishes numericPairs b2801) = true := by
  rw [show mixedCheck b2801 = true from (numericMixedCheck_eq b2801).symm.trans (by decide +kernel : numericMixedCheck b2801 = true), Bool.true_or]

private theorem pass2801 : (mixedCheck b2801 || distinguishes numericPairs b2801 || distinguishes (singletonReturnKey 26) b2801) = true := by
  rw [baseline2801, Bool.true_or]

def b2802 : Bucket := ([2305, 270, 806], [[8, 6, 3, 3, 3, 3, 2, 2, 2]])

private theorem hs2802 : b2802.2.all (fun w => decide (numericShortKey w = b2802.1)) = true := by decide +kernel

private theorem baseline2802 : (mixedCheck b2802 || distinguishes numericPairs b2802) = true := by
  rw [show mixedCheck b2802 = true from (numericMixedCheck_eq b2802).symm.trans (by decide +kernel : numericMixedCheck b2802 = true), Bool.true_or]

private theorem pass2802 : (mixedCheck b2802 || distinguishes numericPairs b2802 || distinguishes (singletonReturnKey 26) b2802) = true := by
  rw [baseline2802, Bool.true_or]

def b2803 : Bucket := ([2305, 276, 827], [[9, 5, 4, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs2803 : b2803.2.all (fun w => decide (numericShortKey w = b2803.1)) = true := by decide +kernel

private theorem baseline2803 : (mixedCheck b2803 || distinguishes numericPairs b2803) = true := by
  rw [show mixedCheck b2803 = true from (numericMixedCheck_eq b2803).symm.trans (by decide +kernel : numericMixedCheck b2803 = true), Bool.true_or]

private theorem pass2803 : (mixedCheck b2803 || distinguishes numericPairs b2803 || distinguishes (singletonReturnKey 26) b2803) = true := by
  rw [baseline2803, Bool.true_or]

def b2804 : Bucket := ([2305, 279, 837], [[7, 6, 6, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2804 : b2804.2.all (fun w => decide (numericShortKey w = b2804.1)) = true := by decide +kernel

private theorem baseline2804 : (mixedCheck b2804 || distinguishes numericPairs b2804) = true := by
  rw [show mixedCheck b2804 = true from (numericMixedCheck_eq b2804).symm.trans (by decide +kernel : numericMixedCheck b2804 = true), Bool.true_or]

private theorem pass2804 : (mixedCheck b2804 || distinguishes numericPairs b2804 || distinguishes (singletonReturnKey 26) b2804) = true := by
  rw [baseline2804, Bool.true_or]

def b2805 : Bucket := ([2305, 291, 906], [[10, 8, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2805 : b2805.2.all (fun w => decide (numericShortKey w = b2805.1)) = true := by decide +kernel

private theorem baseline2805 : (mixedCheck b2805 || distinguishes numericPairs b2805) = true := by
  rw [show mixedCheck b2805 = true from (numericMixedCheck_eq b2805).symm.trans (by decide +kernel : numericMixedCheck b2805 = true), Bool.true_or]

private theorem pass2805 : (mixedCheck b2805 || distinguishes numericPairs b2805 || distinguishes (singletonReturnKey 26) b2805) = true := by
  rw [baseline2805, Bool.true_or]

def b2806 : Bucket := ([2305, 292, 917], [[10, 5, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2806 : b2806.2.all (fun w => decide (numericShortKey w = b2806.1)) = true := by decide +kernel

private theorem baseline2806 : (mixedCheck b2806 || distinguishes numericPairs b2806) = true := by
  rw [show mixedCheck b2806 = true from (numericMixedCheck_eq b2806).symm.trans (by decide +kernel : numericMixedCheck b2806 = true), Bool.true_or]

private theorem pass2806 : (mixedCheck b2806 || distinguishes numericPairs b2806 || distinguishes (singletonReturnKey 26) b2806) = true := by
  rw [baseline2806, Bool.true_or]

def b2807 : Bucket := ([2306, 257, 743], [[6, 5, 4, 4, 4, 3, 2, 2, 1, 1]])

private theorem hs2807 : b2807.2.all (fun w => decide (numericShortKey w = b2807.1)) = true := by decide +kernel

private theorem baseline2807 : (mixedCheck b2807 || distinguishes numericPairs b2807) = true := by
  rw [show mixedCheck b2807 = true from (numericMixedCheck_eq b2807).symm.trans (by decide +kernel : numericMixedCheck b2807 = true), Bool.true_or]

private theorem pass2807 : (mixedCheck b2807 || distinguishes numericPairs b2807 || distinguishes (singletonReturnKey 26) b2807) = true := by
  rw [baseline2807, Bool.true_or]

def b2808 : Bucket := ([2306, 258, 744], [[7, 7, 5, 5, 3, 3, 1, 1]])

private theorem hs2808 : b2808.2.all (fun w => decide (numericShortKey w = b2808.1)) = true := by decide +kernel

private theorem baseline2808 : (mixedCheck b2808 || distinguishes numericPairs b2808) = true := by
  rw [show mixedCheck b2808 = true from (numericMixedCheck_eq b2808).symm.trans (by decide +kernel : numericMixedCheck b2808 = true), Bool.true_or]

private theorem pass2808 : (mixedCheck b2808 || distinguishes numericPairs b2808 || distinguishes (singletonReturnKey 26) b2808) = true := by
  rw [baseline2808, Bool.true_or]

def b2809 : Bucket := ([2306, 267, 788], [[6, 6, 5, 4, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs2809 : b2809.2.all (fun w => decide (numericShortKey w = b2809.1)) = true := by decide +kernel

private theorem baseline2809 : (mixedCheck b2809 || distinguishes numericPairs b2809) = true := by
  rw [show mixedCheck b2809 = true from (numericMixedCheck_eq b2809).symm.trans (by decide +kernel : numericMixedCheck b2809 = true), Bool.true_or]

private theorem pass2809 : (mixedCheck b2809 || distinguishes numericPairs b2809 || distinguishes (singletonReturnKey 26) b2809) = true := by
  rw [baseline2809, Bool.true_or]

def b2810 : Bucket := ([2306, 279, 845], [[7, 4, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2810 : b2810.2.all (fun w => decide (numericShortKey w = b2810.1)) = true := by decide +kernel

private theorem baseline2810 : (mixedCheck b2810 || distinguishes numericPairs b2810) = true := by
  rw [show mixedCheck b2810 = true from (numericMixedCheck_eq b2810).symm.trans (by decide +kernel : numericMixedCheck b2810 = true), Bool.true_or]

private theorem pass2810 : (mixedCheck b2810 || distinguishes numericPairs b2810 || distinguishes (singletonReturnKey 26) b2810) = true := by
  rw [baseline2810, Bool.true_or]

def b2811 : Bucket := ([2307, 260, 759], [[8, 5, 4, 4, 3, 3, 3, 2], [8, 8, 7, 4, 2, 1, 1, 1]])

private theorem hs2811 : b2811.2.all (fun w => decide (numericShortKey w = b2811.1)) = true := by decide +kernel

private theorem baseline2811 : (mixedCheck b2811 || distinguishes numericPairs b2811) = true := by
  rw [show mixedCheck b2811 = true from (numericMixedCheck_eq b2811).symm.trans (by decide +kernel : numericMixedCheck b2811 = true), Bool.true_or]

private theorem pass2811 : (mixedCheck b2811 || distinguishes numericPairs b2811 || distinguishes (singletonReturnKey 26) b2811) = true := by
  rw [baseline2811, Bool.true_or]

def b2812 : Bucket := ([2307, 262, 762], [[6, 5, 4, 3, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs2812 : b2812.2.all (fun w => decide (numericShortKey w = b2812.1)) = true := by decide +kernel

private theorem baseline2812 : (mixedCheck b2812 || distinguishes numericPairs b2812) = true := by
  rw [show mixedCheck b2812 = true from (numericMixedCheck_eq b2812).symm.trans (by decide +kernel : numericMixedCheck b2812 = true), Bool.true_or]

private theorem pass2812 : (mixedCheck b2812 || distinguishes numericPairs b2812 || distinguishes (singletonReturnKey 26) b2812) = true := by
  rw [baseline2812, Bool.true_or]

def b2813 : Bucket := ([2307, 277, 823], [[6, 6, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2813 : b2813.2.all (fun w => decide (numericShortKey w = b2813.1)) = true := by decide +kernel

private theorem baseline2813 : (mixedCheck b2813 || distinguishes numericPairs b2813) = true := by
  rw [show mixedCheck b2813 = true from (numericMixedCheck_eq b2813).symm.trans (by decide +kernel : numericMixedCheck b2813 = true), Bool.true_or]

private theorem pass2813 : (mixedCheck b2813 || distinguishes numericPairs b2813 || distinguishes (singletonReturnKey 26) b2813) = true := by
  rw [baseline2813, Bool.true_or]

def b2814 : Bucket := ([2307, 289, 895], [[9, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2814 : b2814.2.all (fun w => decide (numericShortKey w = b2814.1)) = true := by decide +kernel

private theorem baseline2814 : (mixedCheck b2814 || distinguishes numericPairs b2814) = true := by
  rw [show mixedCheck b2814 = true from (numericMixedCheck_eq b2814).symm.trans (by decide +kernel : numericMixedCheck b2814 = true), Bool.true_or]

private theorem pass2814 : (mixedCheck b2814 || distinguishes numericPairs b2814 || distinguishes (singletonReturnKey 26) b2814) = true := by
  rw [baseline2814, Bool.true_or]

def b2815 : Bucket := ([2308, 264, 794], [[7, 4, 4, 3, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs2815 : b2815.2.all (fun w => decide (numericShortKey w = b2815.1)) = true := by decide +kernel

private theorem baseline2815 : (mixedCheck b2815 || distinguishes numericPairs b2815) = true := by
  rw [show mixedCheck b2815 = true from (numericMixedCheck_eq b2815).symm.trans (by decide +kernel : numericMixedCheck b2815 = true), Bool.true_or]

private theorem pass2815 : (mixedCheck b2815 || distinguishes numericPairs b2815 || distinguishes (singletonReturnKey 26) b2815) = true := by
  rw [baseline2815, Bool.true_or]

def chunk21 : List Bucket := [b2688, b2689, b2690, b2691, b2692, b2693, b2694, b2695, b2696, b2697, b2698, b2699, b2700, b2701, b2702, b2703, b2704, b2705, b2706, b2707, b2708, b2709, b2710, b2711, b2712, b2713, b2714, b2715, b2716, b2717, b2718, b2719, b2720, b2721, b2722, b2723, b2724, b2725, b2726, b2727, b2728, b2729, b2730, b2731, b2732, b2733, b2734, b2735, b2736, b2737, b2738, b2739, b2740, b2741, b2742, b2743, b2744, b2745, b2746, b2747, b2748, b2749, b2750, b2751, b2752, b2753, b2754, b2755, b2756, b2757, b2758, b2759, b2760, b2761, b2762, b2763, b2764, b2765, b2766, b2767, b2768, b2769, b2770, b2771, b2772, b2773, b2774, b2775, b2776, b2777, b2778, b2779, b2780, b2781, b2782, b2783, b2784, b2785, b2786, b2787, b2788, b2789, b2790, b2791, b2792, b2793, b2794, b2795, b2796, b2797, b2798, b2799, b2800, b2801, b2802, b2803, b2804, b2805, b2806, b2807, b2808, b2809, b2810, b2811, b2812, b2813, b2814, b2815]

theorem chunk21_checks : chunk21.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnKey 26) g) = true := by
  simp only [chunk21, List.all_cons, List.all_nil, Bool.true_and, pass2688, pass2689, pass2690, pass2691, pass2692, pass2693, pass2694, pass2695, pass2696, pass2697, pass2698, pass2699, pass2700, pass2701, pass2702, pass2703, pass2704, pass2705, pass2706, pass2707, pass2708, pass2709, pass2710, pass2711, pass2712, pass2713, pass2714, pass2715, pass2716, pass2717, pass2718, pass2719, pass2720, pass2721, pass2722, pass2723, pass2724, pass2725, pass2726, pass2727, pass2728, pass2729, pass2730, pass2731, pass2732, pass2733, pass2734, pass2735, pass2736, pass2737, pass2738, pass2739, pass2740, pass2741, pass2742, pass2743, pass2744, pass2745, pass2746, pass2747, pass2748, pass2749, pass2750, pass2751, pass2752, pass2753, pass2754, pass2755, pass2756, pass2757, pass2758, pass2759, pass2760, pass2761, pass2762, pass2763, pass2764, pass2765, pass2766, pass2767, pass2768, pass2769, pass2770, pass2771, pass2772, pass2773, pass2774, pass2775, pass2776, pass2777, pass2778, pass2779, pass2780, pass2781, pass2782, pass2783, pass2784, pass2785, pass2786, pass2787, pass2788, pass2789, pass2790, pass2791, pass2792, pass2793, pass2794, pass2795, pass2796, pass2797, pass2798, pass2799, pass2800, pass2801, pass2802, pass2803, pass2804, pass2805, pass2806, pass2807, pass2808, pass2809, pass2810, pass2811, pass2812, pass2813, pass2814, pass2815]

theorem chunk21_keys : chunk21.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk21, List.all_cons, List.all_nil, Bool.true_and, hs2688, hs2689, hs2690, hs2691, hs2692, hs2693, hs2694, hs2695, hs2696, hs2697, hs2698, hs2699, hs2700, hs2701, hs2702, hs2703, hs2704, hs2705, hs2706, hs2707, hs2708, hs2709, hs2710, hs2711, hs2712, hs2713, hs2714, hs2715, hs2716, hs2717, hs2718, hs2719, hs2720, hs2721, hs2722, hs2723, hs2724, hs2725, hs2726, hs2727, hs2728, hs2729, hs2730, hs2731, hs2732, hs2733, hs2734, hs2735, hs2736, hs2737, hs2738, hs2739, hs2740, hs2741, hs2742, hs2743, hs2744, hs2745, hs2746, hs2747, hs2748, hs2749, hs2750, hs2751, hs2752, hs2753, hs2754, hs2755, hs2756, hs2757, hs2758, hs2759, hs2760, hs2761, hs2762, hs2763, hs2764, hs2765, hs2766, hs2767, hs2768, hs2769, hs2770, hs2771, hs2772, hs2773, hs2774, hs2775, hs2776, hs2777, hs2778, hs2779, hs2780, hs2781, hs2782, hs2783, hs2784, hs2785, hs2786, hs2787, hs2788, hs2789, hs2790, hs2791, hs2792, hs2793, hs2794, hs2795, hs2796, hs2797, hs2798, hs2799, hs2800, hs2801, hs2802, hs2803, hs2804, hs2805, hs2806, hs2807, hs2808, hs2809, hs2810, hs2811, hs2812, hs2813, hs2814, hs2815]

end AllDiagrams.NumericCompact32
