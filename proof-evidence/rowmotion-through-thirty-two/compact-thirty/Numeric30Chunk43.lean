import PeriodPrefix

namespace AllDiagrams.NumericCompact30

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b2752 : Bucket := ([2389, 246, 750], [[7, 5, 4, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs2752 : b2752.2.all (fun w => decide (numericShortKey w = b2752.1)) = true := by decide +kernel

private theorem pass2752 : (mixedCheck b2752 || distinguishes numericPairs b2752) = true := by
  rw [show mixedCheck b2752 = true from (numericMixedCheck_eq b2752).symm.trans (by decide +kernel : numericMixedCheck b2752 = true), Bool.true_or]

def b2753 : Bucket := ([2391, 248, 764], [[8, 5, 5, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs2753 : b2753.2.all (fun w => decide (numericShortKey w = b2753.1)) = true := by decide +kernel

private theorem pass2753 : (mixedCheck b2753 || distinguishes numericPairs b2753) = true := by
  rw [show mixedCheck b2753 = true from (numericMixedCheck_eq b2753).symm.trans (by decide +kernel : numericMixedCheck b2753 = true), Bool.true_or]

def b2754 : Bucket := ([2392, 245, 741], [[7, 6, 4, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs2754 : b2754.2.all (fun w => decide (numericShortKey w = b2754.1)) = true := by decide +kernel

private theorem pass2754 : (mixedCheck b2754 || distinguishes numericPairs b2754) = true := by
  rw [show mixedCheck b2754 = true from (numericMixedCheck_eq b2754).symm.trans (by decide +kernel : numericMixedCheck b2754 = true), Bool.true_or]

def b2755 : Bucket := ([2395, 249, 766], [[8, 5, 5, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs2755 : b2755.2.all (fun w => decide (numericShortKey w = b2755.1)) = true := by decide +kernel

private theorem pass2755 : (mixedCheck b2755 || distinguishes numericPairs b2755) = true := by
  rw [show mixedCheck b2755 = true from (numericMixedCheck_eq b2755).symm.trans (by decide +kernel : numericMixedCheck b2755 = true), Bool.true_or]

def b2756 : Bucket := ([2397, 248, 759], [[8, 5, 4, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs2756 : b2756.2.all (fun w => decide (numericShortKey w = b2756.1)) = true := by decide +kernel

private theorem pass2756 : (mixedCheck b2756 || distinguishes numericPairs b2756) = true := by
  rw [show mixedCheck b2756 = true from (numericMixedCheck_eq b2756).symm.trans (by decide +kernel : numericMixedCheck b2756 = true), Bool.true_or]

def b2757 : Bucket := ([2397, 252, 780], [[8, 5, 5, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2757 : b2757.2.all (fun w => decide (numericShortKey w = b2757.1)) = true := by decide +kernel

private theorem pass2757 : (mixedCheck b2757 || distinguishes numericPairs b2757) = true := by
  rw [show mixedCheck b2757 = true from (numericMixedCheck_eq b2757).symm.trans (by decide +kernel : numericMixedCheck b2757 = true), Bool.true_or]

def b2758 : Bucket := ([2402, 250, 772], [[9, 5, 5, 3, 2, 2, 2, 1, 1], [9, 7, 4, 3, 3, 1, 1, 1, 1]])

private theorem hs2758 : b2758.2.all (fun w => decide (numericShortKey w = b2758.1)) = true := by decide +kernel

private theorem pass2758 : (mixedCheck b2758 || distinguishes numericPairs b2758) = true := by
  rw [show mixedCheck b2758 = true from (numericMixedCheck_eq b2758).symm.trans (by decide +kernel : numericMixedCheck b2758 = true), Bool.true_or]

def b2759 : Bucket := ([2404, 246, 750], [[8, 6, 4, 4, 2, 2, 2, 1, 1]])

private theorem hs2759 : b2759.2.all (fun w => decide (numericShortKey w = b2759.1)) = true := by decide +kernel

private theorem pass2759 : (mixedCheck b2759 || distinguishes numericPairs b2759) = true := by
  rw [show mixedCheck b2759 = true from (numericMixedCheck_eq b2759).symm.trans (by decide +kernel : numericMixedCheck b2759 = true), Bool.true_or]

def b2760 : Bucket := ([2405, 255, 799], [[9, 6, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs2760 : b2760.2.all (fun w => decide (numericShortKey w = b2760.1)) = true := by decide +kernel

private theorem pass2760 : (mixedCheck b2760 || distinguishes numericPairs b2760) = true := by
  rw [show mixedCheck b2760 = true from (numericMixedCheck_eq b2760).symm.trans (by decide +kernel : numericMixedCheck b2760 = true), Bool.true_or]

def b2761 : Bucket := ([2410, 258, 814], [[9, 6, 4, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2761 : b2761.2.all (fun w => decide (numericShortKey w = b2761.1)) = true := by decide +kernel

private theorem pass2761 : (mixedCheck b2761 || distinguishes numericPairs b2761) = true := by
  rw [show mixedCheck b2761 = true from (numericMixedCheck_eq b2761).symm.trans (by decide +kernel : numericMixedCheck b2761 = true), Bool.true_or]

def b2762 : Bucket := ([2420, 239, 715], [[8, 6, 5, 4, 3, 2, 1, 1]])

private theorem hs2762 : b2762.2.all (fun w => decide (numericShortKey w = b2762.1)) = true := by decide +kernel

private theorem pass2762 : (mixedCheck b2762 || distinguishes numericPairs b2762) = true := by
  rw [show mixedCheck b2762 = true from (numericMixedCheck_eq b2762).symm.trans (by decide +kernel : numericMixedCheck b2762 = true), Bool.true_or]

def b2763 : Bucket := ([2422, 258, 816], [[9, 6, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2763 : b2763.2.all (fun w => decide (numericShortKey w = b2763.1)) = true := by decide +kernel

private theorem pass2763 : (mixedCheck b2763 || distinguishes numericPairs b2763) = true := by
  rw [show mixedCheck b2763 = true from (numericMixedCheck_eq b2763).symm.trans (by decide +kernel : numericMixedCheck b2763 = true), Bool.true_or]

def b2764 : Bucket := ([2426, 248, 752], [[8, 7, 4, 3, 2, 2, 2, 1, 1]])

private theorem hs2764 : b2764.2.all (fun w => decide (numericShortKey w = b2764.1)) = true := by decide +kernel

private theorem pass2764 : (mixedCheck b2764 || distinguishes numericPairs b2764) = true := by
  rw [show mixedCheck b2764 = true from (numericMixedCheck_eq b2764).symm.trans (by decide +kernel : numericMixedCheck b2764 = true), Bool.true_or]

def b2765 : Bucket := ([2426, 249, 773], [[9, 5, 5, 3, 3, 2, 1, 1, 1], [9, 6, 5, 3, 3, 1, 1, 1, 1]])

private theorem hs2765 : b2765.2.all (fun w => decide (numericShortKey w = b2765.1)) = true := by decide +kernel

private theorem pass2765 : (mixedCheck b2765 || distinguishes numericPairs b2765) = true := by
  rw [show mixedCheck b2765 = true from (numericMixedCheck_eq b2765).symm.trans (by decide +kernel : numericMixedCheck b2765 = true), Bool.true_or]

def b2766 : Bucket := ([2432, 247, 762], [[8, 5, 4, 4, 3, 2, 1, 1, 1, 1]])

private theorem hs2766 : b2766.2.all (fun w => decide (numericShortKey w = b2766.1)) = true := by decide +kernel

private theorem pass2766 : (mixedCheck b2766 || distinguishes numericPairs b2766) = true := by
  rw [show mixedCheck b2766 = true from (numericMixedCheck_eq b2766).symm.trans (by decide +kernel : numericMixedCheck b2766 = true), Bool.true_or]

def b2767 : Bucket := ([2444, 253, 792], [[9, 6, 4, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs2767 : b2767.2.all (fun w => decide (numericShortKey w = b2767.1)) = true := by decide +kernel

private theorem pass2767 : (mixedCheck b2767 || distinguishes numericPairs b2767) = true := by
  rw [show mixedCheck b2767 = true from (numericMixedCheck_eq b2767).symm.trans (by decide +kernel : numericMixedCheck b2767 = true), Bool.true_or]

def b2768 : Bucket := ([2447, 247, 753], [[8, 7, 4, 3, 3, 2, 1, 1, 1]])

private theorem hs2768 : b2768.2.all (fun w => decide (numericShortKey w = b2768.1)) = true := by decide +kernel

private theorem pass2768 : (mixedCheck b2768 || distinguishes numericPairs b2768) = true := by
  rw [show mixedCheck b2768 = true from (numericMixedCheck_eq b2768).symm.trans (by decide +kernel : numericMixedCheck b2768 = true), Bool.true_or]

def b2769 : Bucket := ([2457, 260, 825], [[10, 5, 4, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2769 : b2769.2.all (fun w => decide (numericShortKey w = b2769.1)) = true := by decide +kernel

private theorem pass2769 : (mixedCheck b2769 || distinguishes numericPairs b2769) = true := by
  rw [show mixedCheck b2769 = true from (numericMixedCheck_eq b2769).symm.trans (by decide +kernel : numericMixedCheck b2769 = true), Bool.true_or]

def b2770 : Bucket := ([2460, 248, 769], [[9, 5, 4, 4, 3, 2, 1, 1, 1], [9, 6, 5, 4, 2, 1, 1, 1, 1]])

private theorem hs2770 : b2770.2.all (fun w => decide (numericShortKey w = b2770.1)) = true := by decide +kernel

private theorem pass2770 : (mixedCheck b2770 || distinguishes numericPairs b2770) = true := by
  rw [show mixedCheck b2770 = true from (numericMixedCheck_eq b2770).symm.trans (by decide +kernel : numericMixedCheck b2770 = true), Bool.true_or]

def b2771 : Bucket := ([2470, 259, 826], [[10, 6, 3, 3, 2, 2, 1, 1, 1, 1], [10, 6, 4, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs2771 : b2771.2.all (fun w => decide (numericShortKey w = b2771.1)) = true := by decide +kernel

private theorem pass2771 : (mixedCheck b2771 || distinguishes numericPairs b2771) = true := by
  rw [show mixedCheck b2771 = true from (numericMixedCheck_eq b2771).symm.trans (by decide +kernel : numericMixedCheck b2771 = true), Bool.true_or]

def b2772 : Bucket := ([2471, 254, 800], [[9, 6, 4, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs2772 : b2772.2.all (fun w => decide (numericShortKey w = b2772.1)) = true := by decide +kernel

private theorem pass2772 : (mixedCheck b2772 || distinguishes numericPairs b2772) = true := by
  rw [show mixedCheck b2772 = true from (numericMixedCheck_eq b2772).symm.trans (by decide +kernel : numericMixedCheck b2772 = true), Bool.true_or]

def b2773 : Bucket := ([2474, 247, 755], [[8, 7, 5, 3, 2, 2, 1, 1, 1]])

private theorem hs2773 : b2773.2.all (fun w => decide (numericShortKey w = b2773.1)) = true := by decide +kernel

private theorem pass2773 : (mixedCheck b2773 || distinguishes numericPairs b2773) = true := by
  rw [show mixedCheck b2773 = true from (numericMixedCheck_eq b2773).symm.trans (by decide +kernel : numericMixedCheck b2773 = true), Bool.true_or]

def b2774 : Bucket := ([2475, 253, 796], [[9, 5, 4, 4, 2, 2, 1, 1, 1, 1]])

private theorem hs2774 : b2774.2.all (fun w => decide (numericShortKey w = b2774.1)) = true := by decide +kernel

private theorem pass2774 : (mixedCheck b2774 || distinguishes numericPairs b2774) = true := by
  rw [show mixedCheck b2774 = true from (numericMixedCheck_eq b2774).symm.trans (by decide +kernel : numericMixedCheck b2774 = true), Bool.true_or]

def b2775 : Bucket := ([2477, 245, 751], [[8, 6, 5, 4, 2, 2, 1, 1, 1]])

private theorem hs2775 : b2775.2.all (fun w => decide (numericShortKey w = b2775.1)) = true := by decide +kernel

private theorem pass2775 : (mixedCheck b2775 || distinguishes numericPairs b2775) = true := by
  rw [show mixedCheck b2775 = true from (numericMixedCheck_eq b2775).symm.trans (by decide +kernel : numericMixedCheck b2775 = true), Bool.true_or]

def b2776 : Bucket := ([2479, 255, 799], [[8, 5, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2776 : b2776.2.all (fun w => decide (numericShortKey w = b2776.1)) = true := by decide +kernel

private theorem pass2776 : (mixedCheck b2776 || distinguishes numericPairs b2776) = true := by
  rw [show mixedCheck b2776 = true from (numericMixedCheck_eq b2776).symm.trans (by decide +kernel : numericMixedCheck b2776 = true), Bool.true_or]

def b2777 : Bucket := ([2489, 247, 756], [[8, 6, 5, 3, 2, 2, 2, 1, 1]])

private theorem hs2777 : b2777.2.all (fun w => decide (numericShortKey w = b2777.1)) = true := by decide +kernel

private theorem pass2777 : (mixedCheck b2777 || distinguishes numericPairs b2777) = true := by
  rw [show mixedCheck b2777 = true from (numericMixedCheck_eq b2777).symm.trans (by decide +kernel : numericMixedCheck b2777 = true), Bool.true_or]

def b2778 : Bucket := ([2491, 245, 753], [[8, 6, 4, 4, 3, 2, 1, 1, 1]])

private theorem hs2778 : b2778.2.all (fun w => decide (numericShortKey w = b2778.1)) = true := by decide +kernel

private theorem pass2778 : (mixedCheck b2778 || distinguishes numericPairs b2778) = true := by
  rw [show mixedCheck b2778 = true from (numericMixedCheck_eq b2778).symm.trans (by decide +kernel : numericMixedCheck b2778 = true), Bool.true_or]

def b2779 : Bucket := ([2492, 250, 778], [[8, 6, 4, 4, 2, 2, 1, 1, 1, 1]])

private theorem hs2779 : b2779.2.all (fun w => decide (numericShortKey w = b2779.1)) = true := by decide +kernel

private theorem pass2779 : (mixedCheck b2779 || distinguishes numericPairs b2779) = true := by
  rw [show mixedCheck b2779 = true from (numericMixedCheck_eq b2779).symm.trans (by decide +kernel : numericMixedCheck b2779 = true), Bool.true_or]

def b2780 : Bucket := ([2497, 254, 802], [[9, 5, 5, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs2780 : b2780.2.all (fun w => decide (numericShortKey w = b2780.1)) = true := by decide +kernel

private theorem pass2780 : (mixedCheck b2780 || distinguishes numericPairs b2780) = true := by
  rw [show mixedCheck b2780 = true from (numericMixedCheck_eq b2780).symm.trans (by decide +kernel : numericMixedCheck b2780 = true), Bool.true_or]

def b2781 : Bucket := ([2505, 252, 790], [[8, 5, 4, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs2781 : b2781.2.all (fun w => decide (numericShortKey w = b2781.1)) = true := by decide +kernel

private theorem pass2781 : (mixedCheck b2781 || distinguishes numericPairs b2781) = true := by
  rw [show mixedCheck b2781 = true from (numericMixedCheck_eq b2781).symm.trans (by decide +kernel : numericMixedCheck b2781 = true), Bool.true_or]

def b2782 : Bucket := ([2522, 252, 782], [[8, 7, 4, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs2782 : b2782.2.all (fun w => decide (numericShortKey w = b2782.1)) = true := by decide +kernel

private theorem pass2782 : (mixedCheck b2782 || distinguishes numericPairs b2782) = true := by
  rw [show mixedCheck b2782 = true from (numericMixedCheck_eq b2782).symm.trans (by decide +kernel : numericMixedCheck b2782 = true), Bool.true_or]

def b2783 : Bucket := ([2525, 246, 758], [[8, 6, 5, 3, 3, 2, 1, 1, 1]])

private theorem hs2783 : b2783.2.all (fun w => decide (numericShortKey w = b2783.1)) = true := by decide +kernel

private theorem pass2783 : (mixedCheck b2783 || distinguishes numericPairs b2783) = true := by
  rw [show mixedCheck b2783 = true from (numericMixedCheck_eq b2783).symm.trans (by decide +kernel : numericMixedCheck b2783 = true), Bool.true_or]

def b2784 : Bucket := ([2535, 250, 780], [[9, 5, 4, 3, 3, 2, 2, 1, 1], [9, 7, 5, 3, 2, 1, 1, 1, 1]])

private theorem hs2784 : b2784.2.all (fun w => decide (numericShortKey w = b2784.1)) = true := by decide +kernel

private theorem pass2784 : (mixedCheck b2784 || distinguishes numericPairs b2784) = true := by
  rw [show mixedCheck b2784 = true from (numericMixedCheck_eq b2784).symm.trans (by decide +kernel : numericMixedCheck b2784 = true), Bool.true_or]

def b2785 : Bucket := ([2543, 253, 797], [[8, 5, 4, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs2785 : b2785.2.all (fun w => decide (numericShortKey w = b2785.1)) = true := by decide +kernel

private theorem pass2785 : (mixedCheck b2785 || distinguishes numericPairs b2785) = true := by
  rw [show mixedCheck b2785 = true from (numericMixedCheck_eq b2785).symm.trans (by decide +kernel : numericMixedCheck b2785 = true), Bool.true_or]

def b2786 : Bucket := ([2543, 255, 803], [[9, 7, 4, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs2786 : b2786.2.all (fun w => decide (numericShortKey w = b2786.1)) = true := by decide +kernel

private theorem pass2786 : (mixedCheck b2786 || distinguishes numericPairs b2786) = true := by
  rw [show mixedCheck b2786 = true from (numericMixedCheck_eq b2786).symm.trans (by decide +kernel : numericMixedCheck b2786 = true), Bool.true_or]

def b2787 : Bucket := ([2547, 249, 778], [[8, 5, 4, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs2787 : b2787.2.all (fun w => decide (numericShortKey w = b2787.1)) = true := by decide +kernel

private theorem pass2787 : (mixedCheck b2787 || distinguishes numericPairs b2787) = true := by
  rw [show mixedCheck b2787 = true from (numericMixedCheck_eq b2787).symm.trans (by decide +kernel : numericMixedCheck b2787 = true), Bool.true_or]

def b2788 : Bucket := ([2548, 247, 762], [[8, 6, 4, 3, 3, 2, 2, 1, 1]])

private theorem hs2788 : b2788.2.all (fun w => decide (numericShortKey w = b2788.1)) = true := by decide +kernel

private theorem pass2788 : (mixedCheck b2788 || distinguishes numericPairs b2788) = true := by
  rw [show mixedCheck b2788 = true from (numericMixedCheck_eq b2788).symm.trans (by decide +kernel : numericMixedCheck b2788 = true), Bool.true_or]

def b2789 : Bucket := ([2555, 254, 802], [[9, 6, 5, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs2789 : b2789.2.all (fun w => decide (numericShortKey w = b2789.1)) = true := by decide +kernel

private theorem pass2789 : (mixedCheck b2789 || distinguishes numericPairs b2789) = true := by
  rw [show mixedCheck b2789 = true from (numericMixedCheck_eq b2789).symm.trans (by decide +kernel : numericMixedCheck b2789 = true), Bool.true_or]

def b2790 : Bucket := ([2563, 258, 820], [[9, 6, 4, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2790 : b2790.2.all (fun w => decide (numericShortKey w = b2790.1)) = true := by decide +kernel

private theorem pass2790 : (mixedCheck b2790 || distinguishes numericPairs b2790) = true := by
  rw [show mixedCheck b2790 = true from (numericMixedCheck_eq b2790).symm.trans (by decide +kernel : numericMixedCheck b2790 = true), Bool.true_or]

def b2791 : Bucket := ([2576, 251, 791], [[9, 6, 4, 4, 2, 2, 1, 1, 1]])

private theorem hs2791 : b2791.2.all (fun w => decide (numericShortKey w = b2791.1)) = true := by decide +kernel

private theorem pass2791 : (mixedCheck b2791 || distinguishes numericPairs b2791) = true := by
  rw [show mixedCheck b2791 = true from (numericMixedCheck_eq b2791).symm.trans (by decide +kernel : numericMixedCheck b2791 = true), Bool.true_or]

def b2792 : Bucket := ([2584, 251, 785], [[8, 6, 5, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs2792 : b2792.2.all (fun w => decide (numericShortKey w = b2792.1)) = true := by decide +kernel

private theorem pass2792 : (mixedCheck b2792 || distinguishes numericPairs b2792) = true := by
  rw [show mixedCheck b2792 = true from (numericMixedCheck_eq b2792).symm.trans (by decide +kernel : numericMixedCheck b2792 = true), Bool.true_or]

def b2793 : Bucket := ([2596, 254, 808], [[9, 5, 4, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs2793 : b2793.2.all (fun w => decide (numericShortKey w = b2793.1)) = true := by decide +kernel

private theorem pass2793 : (mixedCheck b2793 || distinguishes numericPairs b2793) = true := by
  rw [show mixedCheck b2793 = true from (numericMixedCheck_eq b2793).symm.trans (by decide +kernel : numericMixedCheck b2793 = true), Bool.true_or]

def b2794 : Bucket := ([2606, 251, 789], [[8, 6, 4, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs2794 : b2794.2.all (fun w => decide (numericShortKey w = b2794.1)) = true := by decide +kernel

private theorem pass2794 : (mixedCheck b2794 || distinguishes numericPairs b2794) = true := by
  rw [show mixedCheck b2794 = true from (numericMixedCheck_eq b2794).symm.trans (by decide +kernel : numericMixedCheck b2794 = true), Bool.true_or]

def b2795 : Bucket := ([2613, 255, 812], [[9, 5, 4, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs2795 : b2795.2.all (fun w => decide (numericShortKey w = b2795.1)) = true := by decide +kernel

private theorem pass2795 : (mixedCheck b2795 || distinguishes numericPairs b2795) = true := by
  rw [show mixedCheck b2795 = true from (numericMixedCheck_eq b2795).symm.trans (by decide +kernel : numericMixedCheck b2795 = true), Bool.true_or]

def b2796 : Bucket := ([2616, 252, 792], [[8, 6, 4, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs2796 : b2796.2.all (fun w => decide (numericShortKey w = b2796.1)) = true := by decide +kernel

private theorem pass2796 : (mixedCheck b2796 || distinguishes numericPairs b2796) = true := by
  rw [show mixedCheck b2796 = true from (numericMixedCheck_eq b2796).symm.trans (by decide +kernel : numericMixedCheck b2796 = true), Bool.true_or]

def b2797 : Bucket := ([2619, 255, 807], [[8, 6, 4, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2797 : b2797.2.all (fun w => decide (numericShortKey w = b2797.1)) = true := by decide +kernel

private theorem pass2797 : (mixedCheck b2797 || distinguishes numericPairs b2797) = true := by
  rw [show mixedCheck b2797 = true from (numericMixedCheck_eq b2797).symm.trans (by decide +kernel : numericMixedCheck b2797 = true), Bool.true_or]

def b2798 : Bucket := ([2619, 258, 828], [[9, 5, 4, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2798 : b2798.2.all (fun w => decide (numericShortKey w = b2798.1)) = true := by decide +kernel

private theorem pass2798 : (mixedCheck b2798 || distinguishes numericPairs b2798) = true := by
  rw [show mixedCheck b2798 = true from (numericMixedCheck_eq b2798).symm.trans (by decide +kernel : numericMixedCheck b2798 = true), Bool.true_or]

def b2799 : Bucket := ([2647, 259, 835], [[10, 5, 4, 3, 2, 2, 1, 1, 1, 1], [10, 6, 4, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs2799 : b2799.2.all (fun w => decide (numericShortKey w = b2799.1)) = true := by decide +kernel

private theorem pass2799 : (mixedCheck b2799 || distinguishes numericPairs b2799) = true := by
  rw [show mixedCheck b2799 = true from (numericMixedCheck_eq b2799).symm.trans (by decide +kernel : numericMixedCheck b2799 = true), Bool.true_or]

def b2800 : Bucket := ([2663, 253, 800], [[9, 6, 4, 3, 2, 2, 2, 1, 1], [9, 7, 4, 3, 2, 2, 1, 1, 1]])

private theorem hs2800 : b2800.2.all (fun w => decide (numericShortKey w = b2800.1)) = true := by decide +kernel

private theorem pass2800 : (mixedCheck b2800 || distinguishes numericPairs b2800) = true := by
  rw [show mixedCheck b2800 = true from (numericMixedCheck_eq b2800).symm.trans (by decide +kernel : numericMixedCheck b2800 = true), Bool.true_or]

def b2801 : Bucket := ([2684, 252, 800], [[9, 6, 4, 3, 3, 2, 1, 1, 1], [9, 6, 5, 3, 2, 2, 1, 1, 1]])

private theorem hs2801 : b2801.2.all (fun w => decide (numericShortKey w = b2801.1)) = true := by decide +kernel

private theorem pass2801 : (mixedCheck b2801 || distinguishes numericPairs b2801) = true := by
  rw [show mixedCheck b2801 = true from (numericMixedCheck_eq b2801).symm.trans (by decide +kernel : numericMixedCheck b2801 = true), Bool.true_or]

def b2802 : Bucket := ([2769, 257, 831], [[9, 6, 4, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs2802 : b2802.2.all (fun w => decide (numericShortKey w = b2802.1)) = true := by decide +kernel

private theorem pass2802 : (mixedCheck b2802 || distinguishes numericPairs b2802) = true := by
  rw [show mixedCheck b2802 = true from (numericMixedCheck_eq b2802).symm.trans (by decide +kernel : numericMixedCheck b2802 = true), Bool.true_or]

def chunk43 : List Bucket := [b2752, b2753, b2754, b2755, b2756, b2757, b2758, b2759, b2760, b2761, b2762, b2763, b2764, b2765, b2766, b2767, b2768, b2769, b2770, b2771, b2772, b2773, b2774, b2775, b2776, b2777, b2778, b2779, b2780, b2781, b2782, b2783, b2784, b2785, b2786, b2787, b2788, b2789, b2790, b2791, b2792, b2793, b2794, b2795, b2796, b2797, b2798, b2799, b2800, b2801, b2802]

theorem chunk43_checks : chunk43.all (fun g => mixedCheck g || distinguishes numericPairs g) = true := by
  simp only [chunk43, List.all_cons, List.all_nil, Bool.true_and, pass2752, pass2753, pass2754, pass2755, pass2756, pass2757, pass2758, pass2759, pass2760, pass2761, pass2762, pass2763, pass2764, pass2765, pass2766, pass2767, pass2768, pass2769, pass2770, pass2771, pass2772, pass2773, pass2774, pass2775, pass2776, pass2777, pass2778, pass2779, pass2780, pass2781, pass2782, pass2783, pass2784, pass2785, pass2786, pass2787, pass2788, pass2789, pass2790, pass2791, pass2792, pass2793, pass2794, pass2795, pass2796, pass2797, pass2798, pass2799, pass2800, pass2801, pass2802]

theorem chunk43_keys : chunk43.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk43, List.all_cons, List.all_nil, Bool.true_and, hs2752, hs2753, hs2754, hs2755, hs2756, hs2757, hs2758, hs2759, hs2760, hs2761, hs2762, hs2763, hs2764, hs2765, hs2766, hs2767, hs2768, hs2769, hs2770, hs2771, hs2772, hs2773, hs2774, hs2775, hs2776, hs2777, hs2778, hs2779, hs2780, hs2781, hs2782, hs2783, hs2784, hs2785, hs2786, hs2787, hs2788, hs2789, hs2790, hs2791, hs2792, hs2793, hs2794, hs2795, hs2796, hs2797, hs2798, hs2799, hs2800, hs2801, hs2802]

end AllDiagrams.NumericCompact30
