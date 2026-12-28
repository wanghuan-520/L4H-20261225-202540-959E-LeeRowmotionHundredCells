import ReturnFeature

import ListCornerPeriodComparison

import MemoKey

namespace AllDiagrams.NumericCompact37

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b2816 : Bucket := ([2856, 342, 1062], [[5, 5, 5, 5, 3, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs2816 : b2816.2.all (fun w => decide (numericShortKey w = b2816.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2816 : (mixedCheck b2816 || distinguishes numericPairs b2816) = true := by
  rw [show mixedCheck b2816 = true from (numericMixedCheck_eq b2816).symm.trans (by decide +kernel : numericMixedCheck b2816 = true), Bool.true_or]

private theorem pass2816 : (mixedCheck b2816 || distinguishes numericPairs b2816 || distinguishes (singletonReturnSignature [32]) b2816) = true := by
  rw [baseline2816, Bool.true_or]

def b2817 : Bucket := ([2856, 345, 1055], [[5, 5, 5, 5, 3, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs2817 : b2817.2.all (fun w => decide (numericShortKey w = b2817.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2817 : (mixedCheck b2817 || distinguishes numericPairs b2817) = true := by
  rw [show mixedCheck b2817 = true from (numericMixedCheck_eq b2817).symm.trans (by decide +kernel : numericMixedCheck b2817 = true), Bool.true_or]

private theorem pass2817 : (mixedCheck b2817 || distinguishes numericPairs b2817 || distinguishes (singletonReturnSignature [32]) b2817) = true := by
  rw [baseline2817, Bool.true_or]

def b2818 : Bucket := ([2856, 356, 1129], [[5, 5, 5, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2818 : b2818.2.all (fun w => decide (numericShortKey w = b2818.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2818 : (mixedCheck b2818 || distinguishes numericPairs b2818) = true := by
  rw [show mixedCheck b2818 = true from (numericMixedCheck_eq b2818).symm.trans (by decide +kernel : numericMixedCheck b2818 = true), Bool.true_or]

private theorem pass2818 : (mixedCheck b2818 || distinguishes numericPairs b2818 || distinguishes (singletonReturnSignature [32]) b2818) = true := by
  rw [baseline2818, Bool.true_or]

def b2819 : Bucket := ([2856, 358, 1118], [[7, 4, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2819 : b2819.2.all (fun w => decide (numericShortKey w = b2819.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2819 : (mixedCheck b2819 || distinguishes numericPairs b2819) = true := by
  rw [show mixedCheck b2819 = true from (numericMixedCheck_eq b2819).symm.trans (by decide +kernel : numericMixedCheck b2819 = true), Bool.true_or]

private theorem pass2819 : (mixedCheck b2819 || distinguishes numericPairs b2819 || distinguishes (singletonReturnSignature [32]) b2819) = true := by
  rw [baseline2819, Bool.true_or]

def b2820 : Bucket := ([2856, 358, 1210], [[8, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs2820 : b2820.2.all (fun w => decide (numericShortKey w = b2820.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2820 : (mixedCheck b2820 || distinguishes numericPairs b2820) = true := by
  rw [show mixedCheck b2820 = true from (numericMixedCheck_eq b2820).symm.trans (by decide +kernel : numericMixedCheck b2820 = true), Bool.true_or]

private theorem pass2820 : (mixedCheck b2820 || distinguishes numericPairs b2820 || distinguishes (singletonReturnSignature [32]) b2820) = true := by
  rw [baseline2820, Bool.true_or]

def b2821 : Bucket := ([2856, 386, 1292], [[13, 4, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs2821 : b2821.2.all (fun w => decide (numericShortKey w = b2821.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2821 : (mixedCheck b2821 || distinguishes numericPairs b2821) = true := by
  rw [show mixedCheck b2821 = true from (numericMixedCheck_eq b2821).symm.trans (by decide +kernel : numericMixedCheck b2821 = true), Bool.true_or]

private theorem pass2821 : (mixedCheck b2821 || distinguishes numericPairs b2821 || distinguishes (singletonReturnSignature [32]) b2821) = true := by
  rw [baseline2821, Bool.true_or]

def b2822 : Bucket := ([2856, 387, 1331], [[13, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1], [13, 7, 7, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2822 : b2822.2.all (fun w => decide (numericShortKey w = b2822.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2822 : (mixedCheck b2822 || distinguishes numericPairs b2822) = true := by
  rw [show mixedCheck b2822 = true from (numericMixedCheck_eq b2822).symm.trans (by decide +kernel : numericMixedCheck b2822 = true), Bool.true_or]

private theorem pass2822 : (mixedCheck b2822 || distinguishes numericPairs b2822 || distinguishes (singletonReturnSignature [32]) b2822) = true := by
  rw [baseline2822, Bool.true_or]

def b2823 : Bucket := ([2858, 341, 1043], [[5, 5, 5, 4, 3, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs2823 : b2823.2.all (fun w => decide (numericShortKey w = b2823.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2823 : (mixedCheck b2823 || distinguishes numericPairs b2823) = true := by
  rw [show mixedCheck b2823 = true from (numericMixedCheck_eq b2823).symm.trans (by decide +kernel : numericMixedCheck b2823 = true), Bool.true_or]

private theorem pass2823 : (mixedCheck b2823 || distinguishes numericPairs b2823 || distinguishes (singletonReturnSignature [32]) b2823) = true := by
  rw [baseline2823, Bool.true_or]

def b2824 : Bucket := ([2858, 350, 1116], [[5, 5, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2824 : b2824.2.all (fun w => decide (numericShortKey w = b2824.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2824 : (mixedCheck b2824 || distinguishes numericPairs b2824) = true := by
  rw [show mixedCheck b2824 = true from (numericMixedCheck_eq b2824).symm.trans (by decide +kernel : numericMixedCheck b2824 = true), Bool.true_or]

private theorem pass2824 : (mixedCheck b2824 || distinguishes numericPairs b2824 || distinguishes (singletonReturnSignature [32]) b2824) = true := by
  rw [baseline2824, Bool.true_or]

def b2825 : Bucket := ([2859, 320, 941], [[6, 5, 5, 5, 4, 4, 3, 3, 2]])

private theorem hs2825 : b2825.2.all (fun w => decide (numericShortKey w = b2825.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2825 : (mixedCheck b2825 || distinguishes numericPairs b2825) = true := by
  rw [show mixedCheck b2825 = true from (numericMixedCheck_eq b2825).symm.trans (by decide +kernel : numericMixedCheck b2825 = true), Bool.true_or]

private theorem pass2825 : (mixedCheck b2825 || distinguishes numericPairs b2825 || distinguishes (singletonReturnSignature [32]) b2825) = true := by
  rw [baseline2825, Bool.true_or]

def b2826 : Bucket := ([2859, 324, 980], [[6, 4, 4, 4, 4, 4, 3, 3, 2, 2, 1]])

private theorem hs2826 : b2826.2.all (fun w => decide (numericShortKey w = b2826.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2826 : (mixedCheck b2826 || distinguishes numericPairs b2826) = true := by
  rw [show mixedCheck b2826 = true from (numericMixedCheck_eq b2826).symm.trans (by decide +kernel : numericMixedCheck b2826 = true), Bool.true_or]

private theorem pass2826 : (mixedCheck b2826 || distinguishes numericPairs b2826 || distinguishes (singletonReturnSignature [32]) b2826) = true := by
  rw [baseline2826, Bool.true_or]

def b2827 : Bucket := ([2860, 371, 1259], [[11, 3, 3, 3, 3, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs2827 : b2827.2.all (fun w => decide (numericShortKey w = b2827.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2827 : (mixedCheck b2827 || distinguishes numericPairs b2827) = true := by
  rw [show mixedCheck b2827 = true from (numericMixedCheck_eq b2827).symm.trans (by decide +kernel : numericMixedCheck b2827 = true), Bool.true_or]

private theorem pass2827 : (mixedCheck b2827 || distinguishes numericPairs b2827 || distinguishes (singletonReturnSignature [32]) b2827) = true := by
  rw [baseline2827, Bool.true_or]

def b2828 : Bucket := ([2861, 333, 1023], [[5, 5, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs2828 : b2828.2.all (fun w => decide (numericShortKey w = b2828.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2828 : (mixedCheck b2828 || distinguishes numericPairs b2828) = true := by
  rw [show mixedCheck b2828 = true from (numericMixedCheck_eq b2828).symm.trans (by decide +kernel : numericMixedCheck b2828 = true), Bool.true_or]

private theorem pass2828 : (mixedCheck b2828 || distinguishes numericPairs b2828 || distinguishes (singletonReturnSignature [32]) b2828) = true := by
  rw [baseline2828, Bool.true_or]

def b2829 : Bucket := ([2862, 350, 1082], [[5, 5, 5, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2829 : b2829.2.all (fun w => decide (numericShortKey w = b2829.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2829 : (mixedCheck b2829 || distinguishes numericPairs b2829) = true := by
  rw [show mixedCheck b2829 = true from (numericMixedCheck_eq b2829).symm.trans (by decide +kernel : numericMixedCheck b2829 = true), Bool.true_or]

private theorem pass2829 : (mixedCheck b2829 || distinguishes numericPairs b2829 || distinguishes (singletonReturnSignature [32]) b2829) = true := by
  rw [baseline2829, Bool.true_or]

def b2830 : Bucket := ([2863, 325, 955], [[6, 6, 5, 5, 3, 3, 3, 3, 3]])

private theorem hs2830 : b2830.2.all (fun w => decide (numericShortKey w = b2830.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2830 : (mixedCheck b2830 || distinguishes numericPairs b2830) = true := by
  rw [show mixedCheck b2830 = true from (numericMixedCheck_eq b2830).symm.trans (by decide +kernel : numericMixedCheck b2830 = true), Bool.true_or]

private theorem pass2830 : (mixedCheck b2830 || distinguishes numericPairs b2830 || distinguishes (singletonReturnSignature [32]) b2830) = true := by
  rw [baseline2830, Bool.true_or]

def b2831 : Bucket := ([2863, 335, 1041], [[6, 4, 3, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs2831 : b2831.2.all (fun w => decide (numericShortKey w = b2831.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2831 : (mixedCheck b2831 || distinguishes numericPairs b2831) = true := by
  rw [show mixedCheck b2831 = true from (numericMixedCheck_eq b2831).symm.trans (by decide +kernel : numericMixedCheck b2831 = true), Bool.true_or]

private theorem pass2831 : (mixedCheck b2831 || distinguishes numericPairs b2831 || distinguishes (singletonReturnSignature [32]) b2831) = true := by
  rw [baseline2831, Bool.true_or]

def b2832 : Bucket := ([2863, 382, 1267], [[9, 9, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2832 : b2832.2.all (fun w => decide (numericShortKey w = b2832.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2832 : (mixedCheck b2832 || distinguishes numericPairs b2832) = true := by
  rw [show mixedCheck b2832 = true from (numericMixedCheck_eq b2832).symm.trans (by decide +kernel : numericMixedCheck b2832 = true), Bool.true_or]

private theorem pass2832 : (mixedCheck b2832 || distinguishes numericPairs b2832 || distinguishes (singletonReturnSignature [32]) b2832) = true := by
  rw [baseline2832, Bool.true_or]

def b2833 : Bucket := ([2864, 359, 1156], [[6, 6, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2833 : b2833.2.all (fun w => decide (numericShortKey w = b2833.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2833 : (mixedCheck b2833 || distinguishes numericPairs b2833) = true := by
  rw [show mixedCheck b2833 = true from (numericMixedCheck_eq b2833).symm.trans (by decide +kernel : numericMixedCheck b2833 = true), Bool.true_or]

private theorem pass2833 : (mixedCheck b2833 || distinguishes numericPairs b2833 || distinguishes (singletonReturnSignature [32]) b2833) = true := by
  rw [baseline2833, Bool.true_or]

def b2834 : Bucket := ([2865, 320, 951], [[6, 6, 6, 6, 5, 4, 2, 1, 1]])

private theorem hs2834 : b2834.2.all (fun w => decide (numericShortKey w = b2834.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2834 : (mixedCheck b2834 || distinguishes numericPairs b2834) = true := by
  rw [show mixedCheck b2834 = true from (numericMixedCheck_eq b2834).symm.trans (by decide +kernel : numericMixedCheck b2834 = true), Bool.true_or]

private theorem pass2834 : (mixedCheck b2834 || distinguishes numericPairs b2834 || distinguishes (singletonReturnSignature [32]) b2834) = true := by
  rw [baseline2834, Bool.true_or]

def b2835 : Bucket := ([2865, 326, 992], [[6, 4, 4, 3, 3, 3, 3, 3, 2, 2, 2, 2]])

private theorem hs2835 : b2835.2.all (fun w => decide (numericShortKey w = b2835.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2835 : (mixedCheck b2835 || distinguishes numericPairs b2835) = true := by
  rw [show mixedCheck b2835 = true from (numericMixedCheck_eq b2835).symm.trans (by decide +kernel : numericMixedCheck b2835 = true), Bool.true_or]

private theorem pass2835 : (mixedCheck b2835 || distinguishes numericPairs b2835 || distinguishes (singletonReturnSignature [32]) b2835) = true := by
  rw [baseline2835, Bool.true_or]

def b2836 : Bucket := ([2865, 362, 1092], [[6, 5, 5, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2836 : b2836.2.all (fun w => decide (numericShortKey w = b2836.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2836 : (mixedCheck b2836 || distinguishes numericPairs b2836) = true := by
  rw [show mixedCheck b2836 = true from (numericMixedCheck_eq b2836).symm.trans (by decide +kernel : numericMixedCheck b2836 = true), Bool.true_or]

private theorem pass2836 : (mixedCheck b2836 || distinguishes numericPairs b2836 || distinguishes (singletonReturnSignature [32]) b2836) = true := by
  rw [baseline2836, Bool.true_or]

def b2837 : Bucket := ([2866, 386, 1254], [[11, 10, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2837 : b2837.2.all (fun w => decide (numericShortKey w = b2837.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2837 : (mixedCheck b2837 || distinguishes numericPairs b2837) = true := by
  rw [show mixedCheck b2837 = true from (numericMixedCheck_eq b2837).symm.trans (by decide +kernel : numericMixedCheck b2837 = true), Bool.true_or]

private theorem pass2837 : (mixedCheck b2837 || distinguishes numericPairs b2837 || distinguishes (singletonReturnSignature [32]) b2837) = true := by
  rw [baseline2837, Bool.true_or]

def b2838 : Bucket := ([2866, 388, 1324], [[12, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2838 : b2838.2.all (fun w => decide (numericShortKey w = b2838.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2838 : (mixedCheck b2838 || distinguishes numericPairs b2838) = true := by
  rw [show mixedCheck b2838 = true from (numericMixedCheck_eq b2838).symm.trans (by decide +kernel : numericMixedCheck b2838 = true), Bool.true_or]

private theorem pass2838 : (mixedCheck b2838 || distinguishes numericPairs b2838 || distinguishes (singletonReturnSignature [32]) b2838) = true := by
  rw [baseline2838, Bool.true_or]

def b2839 : Bucket := ([2867, 354, 1115], [[5, 5, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2839 : b2839.2.all (fun w => decide (numericShortKey w = b2839.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2839 : (mixedCheck b2839 || distinguishes numericPairs b2839) = true := by
  rw [show mixedCheck b2839 = true from (numericMixedCheck_eq b2839).symm.trans (by decide +kernel : numericMixedCheck b2839 = true), Bool.true_or]

private theorem pass2839 : (mixedCheck b2839 || distinguishes numericPairs b2839 || distinguishes (singletonReturnSignature [32]) b2839) = true := by
  rw [baseline2839, Bool.true_or]

def b2840 : Bucket := ([2867, 388, 1301], [[11, 8, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2840 : b2840.2.all (fun w => decide (numericShortKey w = b2840.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2840 : (mixedCheck b2840 || distinguishes numericPairs b2840) = true := by
  rw [show mixedCheck b2840 = true from (numericMixedCheck_eq b2840).symm.trans (by decide +kernel : numericMixedCheck b2840 = true), Bool.true_or]

private theorem pass2840 : (mixedCheck b2840 || distinguishes numericPairs b2840 || distinguishes (singletonReturnSignature [32]) b2840) = true := by
  rw [baseline2840, Bool.true_or]

def b2841 : Bucket := ([2868, 360, 1220], [[8, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2841 : b2841.2.all (fun w => decide (numericShortKey w = b2841.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2841 : (mixedCheck b2841 || distinguishes numericPairs b2841) = true := by
  rw [show mixedCheck b2841 = true from (numericMixedCheck_eq b2841).symm.trans (by decide +kernel : numericMixedCheck b2841 = true), Bool.true_or]

private theorem pass2841 : (mixedCheck b2841 || distinguishes numericPairs b2841 || distinguishes (singletonReturnSignature [32]) b2841) = true := by
  rw [baseline2841, Bool.true_or]

def b2842 : Bucket := ([2870, 325, 990], [[6, 6, 5, 5, 5, 5, 1, 1, 1, 1, 1]])

private theorem hs2842 : b2842.2.all (fun w => decide (numericShortKey w = b2842.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2842 : (mixedCheck b2842 || distinguishes numericPairs b2842) = true := by
  rw [show mixedCheck b2842 = true from (numericMixedCheck_eq b2842).symm.trans (by decide +kernel : numericMixedCheck b2842 = true), Bool.true_or]

private theorem pass2842 : (mixedCheck b2842 || distinguishes numericPairs b2842 || distinguishes (singletonReturnSignature [32]) b2842) = true := by
  rw [baseline2842, Bool.true_or]

def b2843 : Bucket := ([2870, 328, 958], [[6, 6, 6, 6, 3, 3, 3, 3, 1]])

private theorem hs2843 : b2843.2.all (fun w => decide (numericShortKey w = b2843.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2843 : (mixedCheck b2843 || distinguishes numericPairs b2843) = true := by
  rw [show mixedCheck b2843 = true from (numericMixedCheck_eq b2843).symm.trans (by decide +kernel : numericMixedCheck b2843 = true), Bool.true_or]

private theorem pass2843 : (mixedCheck b2843 || distinguishes numericPairs b2843 || distinguishes (singletonReturnSignature [32]) b2843) = true := by
  rw [baseline2843, Bool.true_or]

def b2844 : Bucket := ([2870, 330, 1026], [[6, 4, 3, 3, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs2844 : b2844.2.all (fun w => decide (numericShortKey w = b2844.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2844 : (mixedCheck b2844 || distinguishes numericPairs b2844) = true := by
  rw [show mixedCheck b2844 = true from (numericMixedCheck_eq b2844).symm.trans (by decide +kernel : numericMixedCheck b2844 = true), Bool.true_or]

private theorem pass2844 : (mixedCheck b2844 || distinguishes numericPairs b2844 || distinguishes (singletonReturnSignature [32]) b2844) = true := by
  rw [baseline2844, Bool.true_or]

def b2845 : Bucket := ([2870, 349, 1073], [[5, 4, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2845 : b2845.2.all (fun w => decide (numericShortKey w = b2845.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2845 : (mixedCheck b2845 || distinguishes numericPairs b2845) = true := by
  rw [show mixedCheck b2845 = true from (numericMixedCheck_eq b2845).symm.trans (by decide +kernel : numericMixedCheck b2845 = true), Bool.true_or]

private theorem pass2845 : (mixedCheck b2845 || distinguishes numericPairs b2845 || distinguishes (singletonReturnSignature [32]) b2845) = true := by
  rw [baseline2845, Bool.true_or]

def b2846 : Bucket := ([2870, 360, 1089], [[7, 6, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2846 : b2846.2.all (fun w => decide (numericShortKey w = b2846.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2846 : (mixedCheck b2846 || distinguishes numericPairs b2846) = true := by
  rw [show mixedCheck b2846 = true from (numericMixedCheck_eq b2846).symm.trans (by decide +kernel : numericMixedCheck b2846 = true), Bool.true_or]

private theorem pass2846 : (mixedCheck b2846 || distinguishes numericPairs b2846 || distinguishes (singletonReturnSignature [32]) b2846) = true := by
  rw [baseline2846, Bool.true_or]

def b2847 : Bucket := ([2870, 388, 1292], [[11, 9, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2847 : b2847.2.all (fun w => decide (numericShortKey w = b2847.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2847 : (mixedCheck b2847 || distinguishes numericPairs b2847) = true := by
  rw [show mixedCheck b2847 = true from (numericMixedCheck_eq b2847).symm.trans (by decide +kernel : numericMixedCheck b2847 = true), Bool.true_or]

private theorem pass2847 : (mixedCheck b2847 || distinguishes numericPairs b2847 || distinguishes (singletonReturnSignature [32]) b2847) = true := by
  rw [baseline2847, Bool.true_or]

def b2848 : Bucket := ([2871, 325, 996], [[8, 5, 3, 3, 3, 3, 3, 3, 3, 3]])

private theorem hs2848 : b2848.2.all (fun w => decide (numericShortKey w = b2848.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2848 : (mixedCheck b2848 || distinguishes numericPairs b2848) = true := by
  rw [show mixedCheck b2848 = true from (numericMixedCheck_eq b2848).symm.trans (by decide +kernel : numericMixedCheck b2848 = true), Bool.true_or]

private theorem pass2848 : (mixedCheck b2848 || distinguishes numericPairs b2848 || distinguishes (singletonReturnSignature [32]) b2848) = true := by
  rw [baseline2848, Bool.true_or]

def b2849 : Bucket := ([2871, 362, 1130], [[6, 6, 6, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2849 : b2849.2.all (fun w => decide (numericShortKey w = b2849.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2849 : (mixedCheck b2849 || distinguishes numericPairs b2849) = true := by
  rw [show mixedCheck b2849 = true from (numericMixedCheck_eq b2849).symm.trans (by decide +kernel : numericMixedCheck b2849 = true), Bool.true_or]

private theorem pass2849 : (mixedCheck b2849 || distinguishes numericPairs b2849 || distinguishes (singletonReturnSignature [32]) b2849) = true := by
  rw [baseline2849, Bool.true_or]

def b2850 : Bucket := ([2871, 367, 1126], [[7, 7, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2850 : b2850.2.all (fun w => decide (numericShortKey w = b2850.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2850 : (mixedCheck b2850 || distinguishes numericPairs b2850) = true := by
  rw [show mixedCheck b2850 = true from (numericMixedCheck_eq b2850).symm.trans (by decide +kernel : numericMixedCheck b2850 = true), Bool.true_or]

private theorem pass2850 : (mixedCheck b2850 || distinguishes numericPairs b2850 || distinguishes (singletonReturnSignature [32]) b2850) = true := by
  rw [baseline2850, Bool.true_or]

def b2851 : Bucket := ([2871, 385, 1293], [[11, 9, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2851 : b2851.2.all (fun w => decide (numericShortKey w = b2851.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2851 : (mixedCheck b2851 || distinguishes numericPairs b2851) = true := by
  rw [show mixedCheck b2851 = true from (numericMixedCheck_eq b2851).symm.trans (by decide +kernel : numericMixedCheck b2851 = true), Bool.true_or]

private theorem pass2851 : (mixedCheck b2851 || distinguishes numericPairs b2851 || distinguishes (singletonReturnSignature [32]) b2851) = true := by
  rw [baseline2851, Bool.true_or]

def b2852 : Bucket := ([2871, 395, 1313], [[14, 7, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2852 : b2852.2.all (fun w => decide (numericShortKey w = b2852.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2852 : (mixedCheck b2852 || distinguishes numericPairs b2852) = true := by
  rw [show mixedCheck b2852 = true from (numericMixedCheck_eq b2852).symm.trans (by decide +kernel : numericMixedCheck b2852 = true), Bool.true_or]

private theorem pass2852 : (mixedCheck b2852 || distinguishes numericPairs b2852 || distinguishes (singletonReturnSignature [32]) b2852) = true := by
  rw [baseline2852, Bool.true_or]

def b2853 : Bucket := ([2872, 383, 1331], [[11, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2853 : b2853.2.all (fun w => decide (numericShortKey w = b2853.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2853 : (mixedCheck b2853 || distinguishes numericPairs b2853) = true := by
  rw [show mixedCheck b2853 = true from (numericMixedCheck_eq b2853).symm.trans (by decide +kernel : numericMixedCheck b2853 = true), Bool.true_or]

private theorem pass2853 : (mixedCheck b2853 || distinguishes numericPairs b2853 || distinguishes (singletonReturnSignature [32]) b2853) = true := by
  rw [baseline2853, Bool.true_or]

def b2854 : Bucket := ([2872, 386, 1282], [[12, 10, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2854 : b2854.2.all (fun w => decide (numericShortKey w = b2854.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2854 : (mixedCheck b2854 || distinguishes numericPairs b2854) = true := by
  rw [show mixedCheck b2854 = true from (numericMixedCheck_eq b2854).symm.trans (by decide +kernel : numericMixedCheck b2854 = true), Bool.true_or]

private theorem pass2854 : (mixedCheck b2854 || distinguishes numericPairs b2854 || distinguishes (singletonReturnSignature [32]) b2854) = true := by
  rw [baseline2854, Bool.true_or]

def b2855 : Bucket := ([2872, 390, 1300], [[11, 8, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2855 : b2855.2.all (fun w => decide (numericShortKey w = b2855.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2855 : (mixedCheck b2855 || distinguishes numericPairs b2855) = true := by
  rw [show mixedCheck b2855 = true from (numericMixedCheck_eq b2855).symm.trans (by decide +kernel : numericMixedCheck b2855 = true), Bool.true_or]

private theorem pass2855 : (mixedCheck b2855 || distinguishes numericPairs b2855 || distinguishes (singletonReturnSignature [32]) b2855) = true := by
  rw [baseline2855, Bool.true_or]

def b2856 : Bucket := ([2873, 397, 1346], [[15, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], [15, 6, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2856 : b2856.2.all (fun w => decide (numericShortKey w = b2856.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2856 : (mixedCheck b2856 || distinguishes numericPairs b2856) = true := by
  rw [show mixedCheck b2856 = true from (numericMixedCheck_eq b2856).symm.trans (by decide +kernel : numericMixedCheck b2856 = true), Bool.true_or]

private theorem pass2856 : (mixedCheck b2856 || distinguishes numericPairs b2856 || distinguishes (singletonReturnSignature [32]) b2856) = true := by
  rw [baseline2856, Bool.true_or]

def b2857 : Bucket := ([2874, 360, 1101], [[7, 6, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2857 : b2857.2.all (fun w => decide (numericShortKey w = b2857.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2857 : (mixedCheck b2857 || distinguishes numericPairs b2857) = true := by
  rw [show mixedCheck b2857 = true from (numericMixedCheck_eq b2857).symm.trans (by decide +kernel : numericMixedCheck b2857 = true), Bool.true_or]

private theorem pass2857 : (mixedCheck b2857 || distinguishes numericPairs b2857 || distinguishes (singletonReturnSignature [32]) b2857) = true := by
  rw [baseline2857, Bool.true_or]

def b2858 : Bucket := ([2875, 331, 1029], [[7, 4, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2]])

private theorem hs2858 : b2858.2.all (fun w => decide (numericShortKey w = b2858.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2858 : (mixedCheck b2858 || distinguishes numericPairs b2858) = true := by
  rw [show mixedCheck b2858 = true from (numericMixedCheck_eq b2858).symm.trans (by decide +kernel : numericMixedCheck b2858 = true), Bool.true_or]

private theorem pass2858 : (mixedCheck b2858 || distinguishes numericPairs b2858 || distinguishes (singletonReturnSignature [32]) b2858) = true := by
  rw [baseline2858, Bool.true_or]

def b2859 : Bucket := ([2875, 369, 1253], [[9, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2859 : b2859.2.all (fun w => decide (numericShortKey w = b2859.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2859 : (mixedCheck b2859 || distinguishes numericPairs b2859) = true := by
  rw [show mixedCheck b2859 = true from (numericMixedCheck_eq b2859).symm.trans (by decide +kernel : numericMixedCheck b2859 = true), Bool.true_or]

private theorem pass2859 : (mixedCheck b2859 || distinguishes numericPairs b2859 || distinguishes (singletonReturnSignature [32]) b2859) = true := by
  rw [baseline2859, Bool.true_or]

def b2860 : Bucket := ([2876, 337, 1038], [[5, 5, 5, 5, 3, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs2860 : b2860.2.all (fun w => decide (numericShortKey w = b2860.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2860 : (mixedCheck b2860 || distinguishes numericPairs b2860) = true := by
  rw [show mixedCheck b2860 = true from (numericMixedCheck_eq b2860).symm.trans (by decide +kernel : numericMixedCheck b2860 = true), Bool.true_or]

private theorem pass2860 : (mixedCheck b2860 || distinguishes numericPairs b2860 || distinguishes (singletonReturnSignature [32]) b2860) = true := by
  rw [baseline2860, Bool.true_or]

def b2861 : Bucket := ([2876, 349, 1101], [[5, 5, 5, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2861 : b2861.2.all (fun w => decide (numericShortKey w = b2861.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2861 : (mixedCheck b2861 || distinguishes numericPairs b2861) = true := by
  rw [show mixedCheck b2861 = true from (numericMixedCheck_eq b2861).symm.trans (by decide +kernel : numericMixedCheck b2861 = true), Bool.true_or]

private theorem pass2861 : (mixedCheck b2861 || distinguishes numericPairs b2861 || distinguishes (singletonReturnSignature [32]) b2861) = true := by
  rw [baseline2861, Bool.true_or]

def b2862 : Bucket := ([2877, 330, 1008], [[5, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 1]])

private theorem hs2862 : b2862.2.all (fun w => decide (numericShortKey w = b2862.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2862 : (mixedCheck b2862 || distinguishes numericPairs b2862) = true := by
  rw [show mixedCheck b2862 = true from (numericMixedCheck_eq b2862).symm.trans (by decide +kernel : numericMixedCheck b2862 = true), Bool.true_or]

private theorem pass2862 : (mixedCheck b2862 || distinguishes numericPairs b2862 || distinguishes (singletonReturnSignature [32]) b2862) = true := by
  rw [baseline2862, Bool.true_or]

def b2863 : Bucket := ([2877, 342, 1051], [[5, 5, 5, 5, 5, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2863 : b2863.2.all (fun w => decide (numericShortKey w = b2863.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2863 : (mixedCheck b2863 || distinguishes numericPairs b2863) = true := by
  rw [show mixedCheck b2863 = true from (numericMixedCheck_eq b2863).symm.trans (by decide +kernel : numericMixedCheck b2863 = true), Bool.true_or]

private theorem pass2863 : (mixedCheck b2863 || distinguishes numericPairs b2863 || distinguishes (singletonReturnSignature [32]) b2863) = true := by
  rw [baseline2863, Bool.true_or]

def b2864 : Bucket := ([2878, 395, 1296], [[15, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2864 : b2864.2.all (fun w => decide (numericShortKey w = b2864.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2864 : (mixedCheck b2864 || distinguishes numericPairs b2864) = true := by
  rw [show mixedCheck b2864 = true from (numericMixedCheck_eq b2864).symm.trans (by decide +kernel : numericMixedCheck b2864 = true), Bool.true_or]

private theorem pass2864 : (mixedCheck b2864 || distinguishes numericPairs b2864 || distinguishes (singletonReturnSignature [32]) b2864) = true := by
  rw [baseline2864, Bool.true_or]

def b2865 : Bucket := ([2879, 395, 1297], [[15, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2865 : b2865.2.all (fun w => decide (numericShortKey w = b2865.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2865 : (mixedCheck b2865 || distinguishes numericPairs b2865) = true := by
  rw [show mixedCheck b2865 = true from (numericMixedCheck_eq b2865).symm.trans (by decide +kernel : numericMixedCheck b2865 = true), Bool.true_or]

private theorem pass2865 : (mixedCheck b2865 || distinguishes numericPairs b2865 || distinguishes (singletonReturnSignature [32]) b2865) = true := by
  rw [baseline2865, Bool.true_or]

def b2866 : Bucket := ([2879, 397, 1364], [[14, 6, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2866 : b2866.2.all (fun w => decide (numericShortKey w = b2866.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2866 : (mixedCheck b2866 || distinguishes numericPairs b2866) = true := by
  rw [show mixedCheck b2866 = true from (numericMixedCheck_eq b2866).symm.trans (by decide +kernel : numericMixedCheck b2866 = true), Bool.true_or]

private theorem pass2866 : (mixedCheck b2866 || distinguishes numericPairs b2866 || distinguishes (singletonReturnSignature [32]) b2866) = true := by
  rw [baseline2866, Bool.true_or]

def b2867 : Bucket := ([2880, 346, 1114], [[7, 4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2867 : b2867.2.all (fun w => decide (numericShortKey w = b2867.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2867 : (mixedCheck b2867 || distinguishes numericPairs b2867) = true := by
  rw [show mixedCheck b2867 = true from (numericMixedCheck_eq b2867).symm.trans (by decide +kernel : numericMixedCheck b2867 = true), Bool.true_or]

private theorem pass2867 : (mixedCheck b2867 || distinguishes numericPairs b2867 || distinguishes (singletonReturnSignature [32]) b2867) = true := by
  rw [baseline2867, Bool.true_or]

def b2868 : Bucket := ([2881, 384, 1303], [[12, 4, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2868 : b2868.2.all (fun w => decide (numericShortKey w = b2868.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2868 : (mixedCheck b2868 || distinguishes numericPairs b2868) = true := by
  rw [show mixedCheck b2868 = true from (numericMixedCheck_eq b2868).symm.trans (by decide +kernel : numericMixedCheck b2868 = true), Bool.true_or]

private theorem pass2868 : (mixedCheck b2868 || distinguishes numericPairs b2868 || distinguishes (singletonReturnSignature [32]) b2868) = true := by
  rw [baseline2868, Bool.true_or]

def b2869 : Bucket := ([2882, 366, 1248], [[9, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2869 : b2869.2.all (fun w => decide (numericShortKey w = b2869.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2869 : (mixedCheck b2869 || distinguishes numericPairs b2869) = true := by
  rw [show mixedCheck b2869 = true from (numericMixedCheck_eq b2869).symm.trans (by decide +kernel : numericMixedCheck b2869 = true), Bool.true_or]

private theorem pass2869 : (mixedCheck b2869 || distinguishes numericPairs b2869 || distinguishes (singletonReturnSignature [32]) b2869) = true := by
  rw [baseline2869, Bool.true_or]

def b2870 : Bucket := ([2882, 378, 1269], [[12, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs2870 : b2870.2.all (fun w => decide (numericShortKey w = b2870.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2870 : (mixedCheck b2870 || distinguishes numericPairs b2870) = true := by
  rw [show mixedCheck b2870 = true from (numericMixedCheck_eq b2870).symm.trans (by decide +kernel : numericMixedCheck b2870 = true), Bool.true_or]

private theorem pass2870 : (mixedCheck b2870 || distinguishes numericPairs b2870 || distinguishes (singletonReturnSignature [32]) b2870) = true := by
  rw [baseline2870, Bool.true_or]

def b2871 : Bucket := ([2882, 396, 1348], [[14, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2871 : b2871.2.all (fun w => decide (numericShortKey w = b2871.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2871 : (mixedCheck b2871 || distinguishes numericPairs b2871) = true := by
  rw [show mixedCheck b2871 = true from (numericMixedCheck_eq b2871).symm.trans (by decide +kernel : numericMixedCheck b2871 = true), Bool.true_or]

private theorem pass2871 : (mixedCheck b2871 || distinguishes numericPairs b2871 || distinguishes (singletonReturnSignature [32]) b2871) = true := by
  rw [baseline2871, Bool.true_or]

def b2872 : Bucket := ([2883, 323, 988], [[6, 4, 4, 3, 3, 3, 3, 3, 3, 2, 2, 1]])

private theorem hs2872 : b2872.2.all (fun w => decide (numericShortKey w = b2872.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2872 : (mixedCheck b2872 || distinguishes numericPairs b2872) = true := by
  rw [show mixedCheck b2872 = true from (numericMixedCheck_eq b2872).symm.trans (by decide +kernel : numericMixedCheck b2872 = true), Bool.true_or]

private theorem pass2872 : (mixedCheck b2872 || distinguishes numericPairs b2872 || distinguishes (singletonReturnSignature [32]) b2872) = true := by
  rw [baseline2872, Bool.true_or]

def b2873 : Bucket := ([2883, 349, 1108], [[5, 5, 4, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2873 : b2873.2.all (fun w => decide (numericShortKey w = b2873.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2873 : (mixedCheck b2873 || distinguishes numericPairs b2873) = true := by
  rw [show mixedCheck b2873 = true from (numericMixedCheck_eq b2873).symm.trans (by decide +kernel : numericMixedCheck b2873 = true), Bool.true_or]

private theorem pass2873 : (mixedCheck b2873 || distinguishes numericPairs b2873 || distinguishes (singletonReturnSignature [32]) b2873) = true := by
  rw [baseline2873, Bool.true_or]

def b2874 : Bucket := ([2883, 352, 1094], [[5, 5, 4, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2874 : b2874.2.all (fun w => decide (numericShortKey w = b2874.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2874 : (mixedCheck b2874 || distinguishes numericPairs b2874) = true := by
  rw [show mixedCheck b2874 = true from (numericMixedCheck_eq b2874).symm.trans (by decide +kernel : numericMixedCheck b2874 = true), Bool.true_or]

private theorem pass2874 : (mixedCheck b2874 || distinguishes numericPairs b2874 || distinguishes (singletonReturnSignature [32]) b2874) = true := by
  rw [baseline2874, Bool.true_or]

def b2875 : Bucket := ([2884, 355, 1106], [[7, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2875 : b2875.2.all (fun w => decide (numericShortKey w = b2875.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2875 : (mixedCheck b2875 || distinguishes numericPairs b2875) = true := by
  rw [show mixedCheck b2875 = true from (numericMixedCheck_eq b2875).symm.trans (by decide +kernel : numericMixedCheck b2875 = true), Bool.true_or]

private theorem pass2875 : (mixedCheck b2875 || distinguishes numericPairs b2875 || distinguishes (singletonReturnSignature [32]) b2875) = true := by
  rw [baseline2875, Bool.true_or]

def b2876 : Bucket := ([2885, 365, 1103], [[6, 6, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2876 : b2876.2.all (fun w => decide (numericShortKey w = b2876.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2876 : (mixedCheck b2876 || distinguishes numericPairs b2876) = true := by
  rw [show mixedCheck b2876 = true from (numericMixedCheck_eq b2876).symm.trans (by decide +kernel : numericMixedCheck b2876 = true), Bool.true_or]

private theorem pass2876 : (mixedCheck b2876 || distinguishes numericPairs b2876 || distinguishes (singletonReturnSignature [32]) b2876) = true := by
  rw [baseline2876, Bool.true_or]

def b2877 : Bucket := ([2885, 365, 1125], [[6, 6, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2877 : b2877.2.all (fun w => decide (numericShortKey w = b2877.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2877 : (mixedCheck b2877 || distinguishes numericPairs b2877) = true := by
  rw [show mixedCheck b2877 = true from (numericMixedCheck_eq b2877).symm.trans (by decide +kernel : numericMixedCheck b2877 = true), Bool.true_or]

private theorem pass2877 : (mixedCheck b2877 || distinguishes numericPairs b2877 || distinguishes (singletonReturnSignature [32]) b2877) = true := by
  rw [baseline2877, Bool.true_or]

def b2878 : Bucket := ([2885, 392, 1330], [[12, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2878 : b2878.2.all (fun w => decide (numericShortKey w = b2878.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2878 : (mixedCheck b2878 || distinguishes numericPairs b2878) = true := by
  rw [show mixedCheck b2878 = true from (numericMixedCheck_eq b2878).symm.trans (by decide +kernel : numericMixedCheck b2878 = true), Bool.true_or]

private theorem pass2878 : (mixedCheck b2878 || distinguishes numericPairs b2878 || distinguishes (singletonReturnSignature [32]) b2878) = true := by
  rw [baseline2878, Bool.true_or]

def b2879 : Bucket := ([2886, 338, 1043], [[5, 5, 5, 5, 4, 4, 2, 2, 2, 1, 1, 1]])

private theorem hs2879 : b2879.2.all (fun w => decide (numericShortKey w = b2879.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2879 : (mixedCheck b2879 || distinguishes numericPairs b2879) = true := by
  rw [show mixedCheck b2879 = true from (numericMixedCheck_eq b2879).symm.trans (by decide +kernel : numericMixedCheck b2879 = true), Bool.true_or]

private theorem pass2879 : (mixedCheck b2879 || distinguishes numericPairs b2879 || distinguishes (singletonReturnSignature [32]) b2879) = true := by
  rw [baseline2879, Bool.true_or]

def b2880 : Bucket := ([2886, 362, 1140], [[6, 6, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2880 : b2880.2.all (fun w => decide (numericShortKey w = b2880.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2880 : (mixedCheck b2880 || distinguishes numericPairs b2880) = true := by
  rw [show mixedCheck b2880 = true from (numericMixedCheck_eq b2880).symm.trans (by decide +kernel : numericMixedCheck b2880 = true), Bool.true_or]

private theorem pass2880 : (mixedCheck b2880 || distinguishes numericPairs b2880 || distinguishes (singletonReturnSignature [32]) b2880) = true := by
  rw [baseline2880, Bool.true_or]

def b2881 : Bucket := ([2886, 367, 1117], [[7, 7, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2881 : b2881.2.all (fun w => decide (numericShortKey w = b2881.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2881 : (mixedCheck b2881 || distinguishes numericPairs b2881) = true := by
  rw [show mixedCheck b2881 = true from (numericMixedCheck_eq b2881).symm.trans (by decide +kernel : numericMixedCheck b2881 = true), Bool.true_or]

private theorem pass2881 : (mixedCheck b2881 || distinguishes numericPairs b2881 || distinguishes (singletonReturnSignature [32]) b2881) = true := by
  rw [baseline2881, Bool.true_or]

def b2882 : Bucket := ([2887, 313, 927], [[7, 7, 7, 6, 6, 2, 1, 1]])

private theorem hs2882 : b2882.2.all (fun w => decide (numericShortKey w = b2882.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2882 : (mixedCheck b2882 || distinguishes numericPairs b2882) = true := by
  rw [show mixedCheck b2882 = true from (numericMixedCheck_eq b2882).symm.trans (by decide +kernel : numericMixedCheck b2882 = true), Bool.true_or]

private theorem pass2882 : (mixedCheck b2882 || distinguishes numericPairs b2882 || distinguishes (singletonReturnSignature [32]) b2882) = true := by
  rw [baseline2882, Bool.true_or]

def b2883 : Bucket := ([2887, 328, 1023], [[7, 4, 3, 3, 3, 3, 3, 3, 3, 2, 2, 1]])

private theorem hs2883 : b2883.2.all (fun w => decide (numericShortKey w = b2883.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2883 : (mixedCheck b2883 || distinguishes numericPairs b2883) = true := by
  rw [show mixedCheck b2883 = true from (numericMixedCheck_eq b2883).symm.trans (by decide +kernel : numericMixedCheck b2883 = true), Bool.true_or]

private theorem pass2883 : (mixedCheck b2883 || distinguishes numericPairs b2883 || distinguishes (singletonReturnSignature [32]) b2883) = true := by
  rw [baseline2883, Bool.true_or]

def b2884 : Bucket := ([2887, 381, 1253], [[12, 11, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2884 : b2884.2.all (fun w => decide (numericShortKey w = b2884.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2884 : (mixedCheck b2884 || distinguishes numericPairs b2884) = true := by
  rw [show mixedCheck b2884 = true from (numericMixedCheck_eq b2884).symm.trans (by decide +kernel : numericMixedCheck b2884 = true), Bool.true_or]

private theorem pass2884 : (mixedCheck b2884 || distinguishes numericPairs b2884 || distinguishes (singletonReturnSignature [32]) b2884) = true := by
  rw [baseline2884, Bool.true_or]

def b2885 : Bucket := ([2888, 383, 1312], [[11, 4, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2885 : b2885.2.all (fun w => decide (numericShortKey w = b2885.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2885 : (mixedCheck b2885 || distinguishes numericPairs b2885) = true := by
  rw [show mixedCheck b2885 = true from (numericMixedCheck_eq b2885).symm.trans (by decide +kernel : numericMixedCheck b2885 = true), Bool.true_or]

private theorem pass2885 : (mixedCheck b2885 || distinguishes numericPairs b2885 || distinguishes (singletonReturnSignature [32]) b2885) = true := by
  rw [baseline2885, Bool.true_or]

def b2886 : Bucket := ([2890, 323, 961], [[6, 6, 6, 6, 5, 3, 3, 1, 1]])

private theorem hs2886 : b2886.2.all (fun w => decide (numericShortKey w = b2886.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2886 : (mixedCheck b2886 || distinguishes numericPairs b2886) = true := by
  rw [show mixedCheck b2886 = true from (numericMixedCheck_eq b2886).symm.trans (by decide +kernel : numericMixedCheck b2886 = true), Bool.true_or]

private theorem pass2886 : (mixedCheck b2886 || distinguishes numericPairs b2886 || distinguishes (singletonReturnSignature [32]) b2886) = true := by
  rw [baseline2886, Bool.true_or]

def b2887 : Bucket := ([2890, 357, 1132], [[5, 5, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2887 : b2887.2.all (fun w => decide (numericShortKey w = b2887.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2887 : (mixedCheck b2887 || distinguishes numericPairs b2887) = true := by
  rw [show mixedCheck b2887 = true from (numericMixedCheck_eq b2887).symm.trans (by decide +kernel : numericMixedCheck b2887 = true), Bool.true_or]

private theorem pass2887 : (mixedCheck b2887 || distinguishes numericPairs b2887 || distinguishes (singletonReturnSignature [32]) b2887) = true := by
  rw [baseline2887, Bool.true_or]

def b2888 : Bucket := ([2891, 357, 1141], [[5, 5, 5, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2888 : b2888.2.all (fun w => decide (numericShortKey w = b2888.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2888 : (mixedCheck b2888 || distinguishes numericPairs b2888) = true := by
  rw [show mixedCheck b2888 = true from (numericMixedCheck_eq b2888).symm.trans (by decide +kernel : numericMixedCheck b2888 = true), Bool.true_or]

private theorem pass2888 : (mixedCheck b2888 || distinguishes numericPairs b2888 || distinguishes (singletonReturnSignature [32]) b2888) = true := by
  rw [baseline2888, Bool.true_or]

def b2889 : Bucket := ([2891, 366, 1127], [[6, 6, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2889 : b2889.2.all (fun w => decide (numericShortKey w = b2889.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2889 : (mixedCheck b2889 || distinguishes numericPairs b2889) = true := by
  rw [show mixedCheck b2889 = true from (numericMixedCheck_eq b2889).symm.trans (by decide +kernel : numericMixedCheck b2889 = true), Bool.true_or]

private theorem pass2889 : (mixedCheck b2889 || distinguishes numericPairs b2889 || distinguishes (singletonReturnSignature [32]) b2889) = true := by
  rw [baseline2889, Bool.true_or]

def b2890 : Bucket := ([2892, 306, 907], [[7, 5, 4, 4, 4, 4, 4, 4, 1]])

private theorem hs2890 : b2890.2.all (fun w => decide (numericShortKey w = b2890.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2890 : (mixedCheck b2890 || distinguishes numericPairs b2890) = true := by
  rw [show mixedCheck b2890 = true from (numericMixedCheck_eq b2890).symm.trans (by decide +kernel : numericMixedCheck b2890 = true), Bool.true_or]

private theorem pass2890 : (mixedCheck b2890 || distinguishes numericPairs b2890 || distinguishes (singletonReturnSignature [32]) b2890) = true := by
  rw [baseline2890, Bool.true_or]

def b2891 : Bucket := ([2892, 315, 930], [[7, 7, 7, 7, 5, 2, 1, 1]])

private theorem hs2891 : b2891.2.all (fun w => decide (numericShortKey w = b2891.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2891 : (mixedCheck b2891 || distinguishes numericPairs b2891) = true := by
  rw [show mixedCheck b2891 = true from (numericMixedCheck_eq b2891).symm.trans (by decide +kernel : numericMixedCheck b2891 = true), Bool.true_or]

private theorem pass2891 : (mixedCheck b2891 || distinguishes numericPairs b2891 || distinguishes (singletonReturnSignature [32]) b2891) = true := by
  rw [baseline2891, Bool.true_or]

def b2892 : Bucket := ([2892, 344, 1078], [[5, 4, 4, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2892 : b2892.2.all (fun w => decide (numericShortKey w = b2892.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2892 : (mixedCheck b2892 || distinguishes numericPairs b2892) = true := by
  rw [show mixedCheck b2892 = true from (numericMixedCheck_eq b2892).symm.trans (by decide +kernel : numericMixedCheck b2892 = true), Bool.true_or]

private theorem pass2892 : (mixedCheck b2892 || distinguishes numericPairs b2892 || distinguishes (singletonReturnSignature [32]) b2892) = true := by
  rw [baseline2892, Bool.true_or]

def b2893 : Bucket := ([2892, 360, 1148], [[5, 5, 5, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2893 : b2893.2.all (fun w => decide (numericShortKey w = b2893.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2893 : (mixedCheck b2893 || distinguishes numericPairs b2893) = true := by
  rw [show mixedCheck b2893 = true from (numericMixedCheck_eq b2893).symm.trans (by decide +kernel : numericMixedCheck b2893 = true), Bool.true_or]

private theorem pass2893 : (mixedCheck b2893 || distinguishes numericPairs b2893 || distinguishes (singletonReturnSignature [32]) b2893) = true := by
  rw [baseline2893, Bool.true_or]

def b2894 : Bucket := ([2892, 386, 1343], [[12, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2894 : b2894.2.all (fun w => decide (numericShortKey w = b2894.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2894 : (mixedCheck b2894 || distinguishes numericPairs b2894) = true := by
  rw [show mixedCheck b2894 = true from (numericMixedCheck_eq b2894).symm.trans (by decide +kernel : numericMixedCheck b2894 = true), Bool.true_or]

private theorem pass2894 : (mixedCheck b2894 || distinguishes numericPairs b2894 || distinguishes (singletonReturnSignature [32]) b2894) = true := by
  rw [baseline2894, Bool.true_or]

def b2895 : Bucket := ([2892, 394, 1338], [[14, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2895 : b2895.2.all (fun w => decide (numericShortKey w = b2895.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2895 : (mixedCheck b2895 || distinguishes numericPairs b2895) = true := by
  rw [show mixedCheck b2895 = true from (numericMixedCheck_eq b2895).symm.trans (by decide +kernel : numericMixedCheck b2895 = true), Bool.true_or]

private theorem pass2895 : (mixedCheck b2895 || distinguishes numericPairs b2895 || distinguishes (singletonReturnSignature [32]) b2895) = true := by
  rw [baseline2895, Bool.true_or]

def b2896 : Bucket := ([2893, 379, 1244], [[10, 9, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs2896 : b2896.2.all (fun w => decide (numericShortKey w = b2896.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2896 : (mixedCheck b2896 || distinguishes numericPairs b2896) = true := by
  rw [show mixedCheck b2896 = true from (numericMixedCheck_eq b2896).symm.trans (by decide +kernel : numericMixedCheck b2896 = true), Bool.true_or]

private theorem pass2896 : (mixedCheck b2896 || distinguishes numericPairs b2896 || distinguishes (singletonReturnSignature [32]) b2896) = true := by
  rw [baseline2896, Bool.true_or]

def b2897 : Bucket := ([2894, 359, 1113], [[5, 5, 5, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2897 : b2897.2.all (fun w => decide (numericShortKey w = b2897.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2897 : (mixedCheck b2897 || distinguishes numericPairs b2897) = true := by
  rw [show mixedCheck b2897 = true from (numericMixedCheck_eq b2897).symm.trans (by decide +kernel : numericMixedCheck b2897 = true), Bool.true_or]

private theorem pass2897 : (mixedCheck b2897 || distinguishes numericPairs b2897 || distinguishes (singletonReturnSignature [32]) b2897) = true := by
  rw [baseline2897, Bool.true_or]

def b2898 : Bucket := ([2894, 368, 1104], [[7, 6, 6, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2898 : b2898.2.all (fun w => decide (numericShortKey w = b2898.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2898 : (mixedCheck b2898 || distinguishes numericPairs b2898) = true := by
  rw [show mixedCheck b2898 = true from (numericMixedCheck_eq b2898).symm.trans (by decide +kernel : numericMixedCheck b2898 = true), Bool.true_or]

private theorem pass2898 : (mixedCheck b2898 || distinguishes numericPairs b2898 || distinguishes (singletonReturnSignature [32]) b2898) = true := by
  rw [baseline2898, Bool.true_or]

def b2899 : Bucket := ([2894, 381, 1251], [[11, 11, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2899 : b2899.2.all (fun w => decide (numericShortKey w = b2899.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2899 : (mixedCheck b2899 || distinguishes numericPairs b2899) = true := by
  rw [show mixedCheck b2899 = true from (numericMixedCheck_eq b2899).symm.trans (by decide +kernel : numericMixedCheck b2899 = true), Bool.true_or]

private theorem pass2899 : (mixedCheck b2899 || distinguishes numericPairs b2899 || distinguishes (singletonReturnSignature [32]) b2899) = true := by
  rw [baseline2899, Bool.true_or]

def b2900 : Bucket := ([2895, 387, 1327], [[12, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2900 : b2900.2.all (fun w => decide (numericShortKey w = b2900.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2900 : (mixedCheck b2900 || distinguishes numericPairs b2900) = true := by
  rw [show mixedCheck b2900 = true from (numericMixedCheck_eq b2900).symm.trans (by decide +kernel : numericMixedCheck b2900 = true), Bool.true_or]

private theorem pass2900 : (mixedCheck b2900 || distinguishes numericPairs b2900 || distinguishes (singletonReturnSignature [32]) b2900) = true := by
  rw [baseline2900, Bool.true_or]

def b2901 : Bucket := ([2895, 392, 1325], [[13, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2901 : b2901.2.all (fun w => decide (numericShortKey w = b2901.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2901 : (mixedCheck b2901 || distinguishes numericPairs b2901) = true := by
  rw [show mixedCheck b2901 = true from (numericMixedCheck_eq b2901).symm.trans (by decide +kernel : numericMixedCheck b2901 = true), Bool.true_or]

private theorem pass2901 : (mixedCheck b2901 || distinguishes numericPairs b2901 || distinguishes (singletonReturnSignature [32]) b2901) = true := by
  rw [baseline2901, Bool.true_or]

def b2902 : Bucket := ([2896, 335, 1035], [[5, 4, 4, 4, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs2902 : b2902.2.all (fun w => decide (numericShortKey w = b2902.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2902 : (mixedCheck b2902 || distinguishes numericPairs b2902) = true := by
  rw [show mixedCheck b2902 = true from (numericMixedCheck_eq b2902).symm.trans (by decide +kernel : numericMixedCheck b2902 = true), Bool.true_or]

private theorem pass2902 : (mixedCheck b2902 || distinguishes numericPairs b2902 || distinguishes (singletonReturnSignature [32]) b2902) = true := by
  rw [baseline2902, Bool.true_or]

def b2903 : Bucket := ([2897, 333, 1043], [[6, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs2903 : b2903.2.all (fun w => decide (numericShortKey w = b2903.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2903 : (mixedCheck b2903 || distinguishes numericPairs b2903) = true := by
  rw [show mixedCheck b2903 = true from (numericMixedCheck_eq b2903).symm.trans (by decide +kernel : numericMixedCheck b2903 = true), Bool.true_or]

private theorem pass2903 : (mixedCheck b2903 || distinguishes numericPairs b2903 || distinguishes (singletonReturnSignature [32]) b2903) = true := by
  rw [baseline2903, Bool.true_or]

def b2904 : Bucket := ([2897, 340, 1053], [[5, 4, 4, 4, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2904 : b2904.2.all (fun w => decide (numericShortKey w = b2904.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2904 : (mixedCheck b2904 || distinguishes numericPairs b2904) = true := by
  rw [show mixedCheck b2904 = true from (numericMixedCheck_eq b2904).symm.trans (by decide +kernel : numericMixedCheck b2904 = true), Bool.true_or]

private theorem pass2904 : (mixedCheck b2904 || distinguishes numericPairs b2904 || distinguishes (singletonReturnSignature [32]) b2904) = true := by
  rw [baseline2904, Bool.true_or]

def b2905 : Bucket := ([2897, 351, 1083], [[6, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2905 : b2905.2.all (fun w => decide (numericShortKey w = b2905.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2905 : (mixedCheck b2905 || distinguishes numericPairs b2905) = true := by
  rw [show mixedCheck b2905 = true from (numericMixedCheck_eq b2905).symm.trans (by decide +kernel : numericMixedCheck b2905 = true), Bool.true_or]

private theorem pass2905 : (mixedCheck b2905 || distinguishes numericPairs b2905 || distinguishes (singletonReturnSignature [32]) b2905) = true := by
  rw [baseline2905, Bool.true_or]

def b2906 : Bucket := ([2897, 377, 1187], [[11, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2906 : b2906.2.all (fun w => decide (numericShortKey w = b2906.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2906 : (mixedCheck b2906 || distinguishes numericPairs b2906) = true := by
  rw [show mixedCheck b2906 = true from (numericMixedCheck_eq b2906).symm.trans (by decide +kernel : numericMixedCheck b2906 = true), Bool.true_or]

private theorem pass2906 : (mixedCheck b2906 || distinguishes numericPairs b2906 || distinguishes (singletonReturnSignature [32]) b2906) = true := by
  rw [baseline2906, Bool.true_or]

def b2907 : Bucket := ([2898, 331, 1038], [[9, 4, 4, 4, 4, 4, 4, 3, 1], [9, 8, 8, 7, 1, 1, 1, 1, 1]])

private theorem hs2907 : b2907.2.all (fun w => decide (numericShortKey w = b2907.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2907 : (mixedCheck b2907 || distinguishes numericPairs b2907) = true := by
  rw [show mixedCheck b2907 = true from (numericMixedCheck_eq b2907).symm.trans (by decide +kernel : numericMixedCheck b2907 = true), Bool.true_or]

private theorem pass2907 : (mixedCheck b2907 || distinguishes numericPairs b2907 || distinguishes (singletonReturnSignature [32]) b2907) = true := by
  rw [baseline2907, Bool.true_or]

def b2908 : Bucket := ([2898, 390, 1330], [[13, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2908 : b2908.2.all (fun w => decide (numericShortKey w = b2908.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2908 : (mixedCheck b2908 || distinguishes numericPairs b2908) = true := by
  rw [show mixedCheck b2908 = true from (numericMixedCheck_eq b2908).symm.trans (by decide +kernel : numericMixedCheck b2908 = true), Bool.true_or]

private theorem pass2908 : (mixedCheck b2908 || distinguishes numericPairs b2908 || distinguishes (singletonReturnSignature [32]) b2908) = true := by
  rw [baseline2908, Bool.true_or]

def b2909 : Bucket := ([2899, 352, 1084], [[5, 4, 4, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2909 : b2909.2.all (fun w => decide (numericShortKey w = b2909.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2909 : (mixedCheck b2909 || distinguishes numericPairs b2909) = true := by
  rw [show mixedCheck b2909 = true from (numericMixedCheck_eq b2909).symm.trans (by decide +kernel : numericMixedCheck b2909 = true), Bool.true_or]

private theorem pass2909 : (mixedCheck b2909 || distinguishes numericPairs b2909 || distinguishes (singletonReturnSignature [32]) b2909) = true := by
  rw [baseline2909, Bool.true_or]

def b2910 : Bucket := ([2900, 320, 954], [[6, 6, 6, 5, 4, 4, 4, 1, 1]])

private theorem hs2910 : b2910.2.all (fun w => decide (numericShortKey w = b2910.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2910 : (mixedCheck b2910 || distinguishes numericPairs b2910) = true := by
  rw [show mixedCheck b2910 = true from (numericMixedCheck_eq b2910).symm.trans (by decide +kernel : numericMixedCheck b2910 = true), Bool.true_or]

private theorem pass2910 : (mixedCheck b2910 || distinguishes numericPairs b2910 || distinguishes (singletonReturnSignature [32]) b2910) = true := by
  rw [baseline2910, Bool.true_or]

def b2911 : Bucket := ([2900, 392, 1340], [[13, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2911 : b2911.2.all (fun w => decide (numericShortKey w = b2911.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2911 : (mixedCheck b2911 || distinguishes numericPairs b2911) = true := by
  rw [show mixedCheck b2911 = true from (numericMixedCheck_eq b2911).symm.trans (by decide +kernel : numericMixedCheck b2911 = true), Bool.true_or]

private theorem pass2911 : (mixedCheck b2911 || distinguishes numericPairs b2911 || distinguishes (singletonReturnSignature [32]) b2911) = true := by
  rw [baseline2911, Bool.true_or]

def b2912 : Bucket := ([2901, 347, 1080], [[5, 5, 5, 5, 4, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs2912 : b2912.2.all (fun w => decide (numericShortKey w = b2912.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2912 : (mixedCheck b2912 || distinguishes numericPairs b2912) = true := by
  rw [show mixedCheck b2912 = true from (numericMixedCheck_eq b2912).symm.trans (by decide +kernel : numericMixedCheck b2912 = true), Bool.true_or]

private theorem pass2912 : (mixedCheck b2912 || distinguishes numericPairs b2912 || distinguishes (singletonReturnSignature [32]) b2912) = true := by
  rw [baseline2912, Bool.true_or]

def b2913 : Bucket := ([2901, 357, 1099], [[5, 5, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2913 : b2913.2.all (fun w => decide (numericShortKey w = b2913.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2913 : (mixedCheck b2913 || distinguishes numericPairs b2913) = true := by
  rw [show mixedCheck b2913 = true from (numericMixedCheck_eq b2913).symm.trans (by decide +kernel : numericMixedCheck b2913 = true), Bool.true_or]

private theorem pass2913 : (mixedCheck b2913 || distinguishes numericPairs b2913 || distinguishes (singletonReturnSignature [32]) b2913) = true := by
  rw [baseline2913, Bool.true_or]

def b2914 : Bucket := ([2901, 365, 1159], [[9, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2914 : b2914.2.all (fun w => decide (numericShortKey w = b2914.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2914 : (mixedCheck b2914 || distinguishes numericPairs b2914) = true := by
  rw [show mixedCheck b2914 = true from (numericMixedCheck_eq b2914).symm.trans (by decide +kernel : numericMixedCheck b2914 = true), Bool.true_or]

private theorem pass2914 : (mixedCheck b2914 || distinguishes numericPairs b2914 || distinguishes (singletonReturnSignature [32]) b2914) = true := by
  rw [baseline2914, Bool.true_or]

def b2915 : Bucket := ([2902, 375, 1274], [[9, 5, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2915 : b2915.2.all (fun w => decide (numericShortKey w = b2915.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2915 : (mixedCheck b2915 || distinguishes numericPairs b2915) = true := by
  rw [show mixedCheck b2915 = true from (numericMixedCheck_eq b2915).symm.trans (by decide +kernel : numericMixedCheck b2915 = true), Bool.true_or]

private theorem pass2915 : (mixedCheck b2915 || distinguishes numericPairs b2915 || distinguishes (singletonReturnSignature [32]) b2915) = true := by
  rw [baseline2915, Bool.true_or]

def b2916 : Bucket := ([2903, 395, 1370], [[13, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2916 : b2916.2.all (fun w => decide (numericShortKey w = b2916.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2916 : (mixedCheck b2916 || distinguishes numericPairs b2916) = true := by
  rw [show mixedCheck b2916 = true from (numericMixedCheck_eq b2916).symm.trans (by decide +kernel : numericMixedCheck b2916 = true), Bool.true_or]

private theorem pass2916 : (mixedCheck b2916 || distinguishes numericPairs b2916 || distinguishes (singletonReturnSignature [32]) b2916) = true := by
  rw [baseline2916, Bool.true_or]

def b2917 : Bucket := ([2905, 367, 1250], [[8, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2917 : b2917.2.all (fun w => decide (numericShortKey w = b2917.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2917 : (mixedCheck b2917 || distinguishes numericPairs b2917) = true := by
  rw [show mixedCheck b2917 = true from (numericMixedCheck_eq b2917).symm.trans (by decide +kernel : numericMixedCheck b2917 = true), Bool.true_or]

private theorem pass2917 : (mixedCheck b2917 || distinguishes numericPairs b2917 || distinguishes (singletonReturnSignature [32]) b2917) = true := by
  rw [baseline2917, Bool.true_or]

def b2918 : Bucket := ([2905, 377, 1161], [[8, 8, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2918 : b2918.2.all (fun w => decide (numericShortKey w = b2918.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2918 : (mixedCheck b2918 || distinguishes numericPairs b2918) = true := by
  rw [show mixedCheck b2918 = true from (numericMixedCheck_eq b2918).symm.trans (by decide +kernel : numericMixedCheck b2918 = true), Bool.true_or]

private theorem pass2918 : (mixedCheck b2918 || distinguishes numericPairs b2918 || distinguishes (singletonReturnSignature [32]) b2918) = true := by
  rw [baseline2918, Bool.true_or]

def b2919 : Bucket := ([2906, 328, 1014], [[7, 4, 4, 4, 4, 4, 3, 3, 2, 2]])

private theorem hs2919 : b2919.2.all (fun w => decide (numericShortKey w = b2919.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2919 : (mixedCheck b2919 || distinguishes numericPairs b2919) = true := by
  rw [show mixedCheck b2919 = true from (numericMixedCheck_eq b2919).symm.trans (by decide +kernel : numericMixedCheck b2919 = true), Bool.true_or]

private theorem pass2919 : (mixedCheck b2919 || distinguishes numericPairs b2919 || distinguishes (singletonReturnSignature [32]) b2919) = true := by
  rw [baseline2919, Bool.true_or]

def b2920 : Bucket := ([2907, 345, 1079], [[5, 4, 4, 4, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2920 : b2920.2.all (fun w => decide (numericShortKey w = b2920.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2920 : (mixedCheck b2920 || distinguishes numericPairs b2920) = true := by
  rw [show mixedCheck b2920 = true from (numericMixedCheck_eq b2920).symm.trans (by decide +kernel : numericMixedCheck b2920 = true), Bool.true_or]

private theorem pass2920 : (mixedCheck b2920 || distinguishes numericPairs b2920 || distinguishes (singletonReturnSignature [32]) b2920) = true := by
  rw [baseline2920, Bool.true_or]

def b2921 : Bucket := ([2907, 394, 1305], [[14, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2921 : b2921.2.all (fun w => decide (numericShortKey w = b2921.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2921 : (mixedCheck b2921 || distinguishes numericPairs b2921) = true := by
  rw [show mixedCheck b2921 = true from (numericMixedCheck_eq b2921).symm.trans (by decide +kernel : numericMixedCheck b2921 = true), Bool.true_or]

private theorem pass2921 : (mixedCheck b2921 || distinguishes numericPairs b2921 || distinguishes (singletonReturnSignature [32]) b2921) = true := by
  rw [baseline2921, Bool.true_or]

def b2922 : Bucket := ([2908, 335, 1053], [[6, 6, 3, 3, 3, 3, 3, 3, 3, 2, 1, 1]])

private theorem hs2922 : b2922.2.all (fun w => decide (numericShortKey w = b2922.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2922 : (mixedCheck b2922 || distinguishes numericPairs b2922) = true := by
  rw [show mixedCheck b2922 = true from (numericMixedCheck_eq b2922).symm.trans (by decide +kernel : numericMixedCheck b2922 = true), Bool.true_or]

private theorem pass2922 : (mixedCheck b2922 || distinguishes numericPairs b2922 || distinguishes (singletonReturnSignature [32]) b2922) = true := by
  rw [baseline2922, Bool.true_or]

def b2923 : Bucket := ([2908, 385, 1288], [[9, 9, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2923 : b2923.2.all (fun w => decide (numericShortKey w = b2923.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2923 : (mixedCheck b2923 || distinguishes numericPairs b2923) = true := by
  rw [show mixedCheck b2923 = true from (numericMixedCheck_eq b2923).symm.trans (by decide +kernel : numericMixedCheck b2923 = true), Bool.true_or]

private theorem pass2923 : (mixedCheck b2923 || distinguishes numericPairs b2923 || distinguishes (singletonReturnSignature [32]) b2923) = true := by
  rw [baseline2923, Bool.true_or]

def b2924 : Bucket := ([2909, 340, 1058], [[6, 6, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs2924 : b2924.2.all (fun w => decide (numericShortKey w = b2924.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2924 : (mixedCheck b2924 || distinguishes numericPairs b2924) = true := by
  rw [show mixedCheck b2924 = true from (numericMixedCheck_eq b2924).symm.trans (by decide +kernel : numericMixedCheck b2924 = true), Bool.true_or]

private theorem pass2924 : (mixedCheck b2924 || distinguishes numericPairs b2924 || distinguishes (singletonReturnSignature [32]) b2924) = true := by
  rw [baseline2924, Bool.true_or]

def b2925 : Bucket := ([2909, 362, 1159], [[8, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2925 : b2925.2.all (fun w => decide (numericShortKey w = b2925.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2925 : (mixedCheck b2925 || distinguishes numericPairs b2925) = true := by
  rw [show mixedCheck b2925 = true from (numericMixedCheck_eq b2925).symm.trans (by decide +kernel : numericMixedCheck b2925 = true), Bool.true_or]

private theorem pass2925 : (mixedCheck b2925 || distinguishes numericPairs b2925 || distinguishes (singletonReturnSignature [32]) b2925) = true := by
  rw [baseline2925, Bool.true_or]

def b2926 : Bucket := ([2910, 347, 1082], [[6, 4, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2926 : b2926.2.all (fun w => decide (numericShortKey w = b2926.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2926 : (mixedCheck b2926 || distinguishes numericPairs b2926) = true := by
  rw [show mixedCheck b2926 = true from (numericMixedCheck_eq b2926).symm.trans (by decide +kernel : numericMixedCheck b2926 = true), Bool.true_or]

private theorem pass2926 : (mixedCheck b2926 || distinguishes numericPairs b2926 || distinguishes (singletonReturnSignature [32]) b2926) = true := by
  rw [baseline2926, Bool.true_or]

def b2927 : Bucket := ([2910, 372, 1282], [[9, 3, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2927 : b2927.2.all (fun w => decide (numericShortKey w = b2927.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2927 : (mixedCheck b2927 || distinguishes numericPairs b2927) = true := by
  rw [show mixedCheck b2927 = true from (numericMixedCheck_eq b2927).symm.trans (by decide +kernel : numericMixedCheck b2927 = true), Bool.true_or]

private theorem pass2927 : (mixedCheck b2927 || distinguishes numericPairs b2927 || distinguishes (singletonReturnSignature [32]) b2927) = true := by
  rw [baseline2927, Bool.true_or]

def b2928 : Bucket := ([2910, 392, 1340], [[12, 7, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2928 : b2928.2.all (fun w => decide (numericShortKey w = b2928.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2928 : (mixedCheck b2928 || distinguishes numericPairs b2928) = true := by
  rw [show mixedCheck b2928 = true from (numericMixedCheck_eq b2928).symm.trans (by decide +kernel : numericMixedCheck b2928 = true), Bool.true_or]

private theorem pass2928 : (mixedCheck b2928 || distinguishes numericPairs b2928 || distinguishes (singletonReturnSignature [32]) b2928) = true := by
  rw [baseline2928, Bool.true_or]

def b2929 : Bucket := ([2911, 397, 1376], [[14, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2929 : b2929.2.all (fun w => decide (numericShortKey w = b2929.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2929 : (mixedCheck b2929 || distinguishes numericPairs b2929) = true := by
  rw [show mixedCheck b2929 = true from (numericMixedCheck_eq b2929).symm.trans (by decide +kernel : numericMixedCheck b2929 = true), Bool.true_or]

private theorem pass2929 : (mixedCheck b2929 || distinguishes numericPairs b2929 || distinguishes (singletonReturnSignature [32]) b2929) = true := by
  rw [baseline2929, Bool.true_or]

def b2930 : Bucket := ([2913, 333, 1034], [[5, 5, 4, 3, 3, 3, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs2930 : b2930.2.all (fun w => decide (numericShortKey w = b2930.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2930 : (mixedCheck b2930 || distinguishes numericPairs b2930) = true := by
  rw [show mixedCheck b2930 = true from (numericMixedCheck_eq b2930).symm.trans (by decide +kernel : numericMixedCheck b2930 = true), Bool.true_or]

private theorem pass2930 : (mixedCheck b2930 || distinguishes numericPairs b2930 || distinguishes (singletonReturnSignature [32]) b2930) = true := by
  rw [baseline2930, Bool.true_or]

def b2931 : Bucket := ([2913, 340, 1065], [[6, 6, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2]])

private theorem hs2931 : b2931.2.all (fun w => decide (numericShortKey w = b2931.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2931 : (mixedCheck b2931 || distinguishes numericPairs b2931) = true := by
  rw [show mixedCheck b2931 = true from (numericMixedCheck_eq b2931).symm.trans (by decide +kernel : numericMixedCheck b2931 = true), Bool.true_or]

private theorem pass2931 : (mixedCheck b2931 || distinguishes numericPairs b2931 || distinguishes (singletonReturnSignature [32]) b2931) = true := by
  rw [baseline2931, Bool.true_or]

def b2932 : Bucket := ([2913, 376, 1211], [[10, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2932 : b2932.2.all (fun w => decide (numericShortKey w = b2932.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2932 : (mixedCheck b2932 || distinguishes numericPairs b2932) = true := by
  rw [show mixedCheck b2932 = true from (numericMixedCheck_eq b2932).symm.trans (by decide +kernel : numericMixedCheck b2932 = true), Bool.true_or]

private theorem pass2932 : (mixedCheck b2932 || distinguishes numericPairs b2932 || distinguishes (singletonReturnSignature [32]) b2932) = true := by
  rw [baseline2932, Bool.true_or]

def b2933 : Bucket := ([2915, 348, 1092], [[5, 4, 4, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2933 : b2933.2.all (fun w => decide (numericShortKey w = b2933.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2933 : (mixedCheck b2933 || distinguishes numericPairs b2933) = true := by
  rw [show mixedCheck b2933 = true from (numericMixedCheck_eq b2933).symm.trans (by decide +kernel : numericMixedCheck b2933 = true), Bool.true_or]

private theorem pass2933 : (mixedCheck b2933 || distinguishes numericPairs b2933 || distinguishes (singletonReturnSignature [32]) b2933) = true := by
  rw [baseline2933, Bool.true_or]

def b2934 : Bucket := ([2915, 352, 1097], [[5, 4, 4, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2934 : b2934.2.all (fun w => decide (numericShortKey w = b2934.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2934 : (mixedCheck b2934 || distinguishes numericPairs b2934) = true := by
  rw [show mixedCheck b2934 = true from (numericMixedCheck_eq b2934).symm.trans (by decide +kernel : numericMixedCheck b2934 = true), Bool.true_or]

private theorem pass2934 : (mixedCheck b2934 || distinguishes numericPairs b2934 || distinguishes (singletonReturnSignature [32]) b2934) = true := by
  rw [baseline2934, Bool.true_or]

def b2935 : Bucket := ([2915, 356, 1102], [[6, 4, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2935 : b2935.2.all (fun w => decide (numericShortKey w = b2935.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2935 : (mixedCheck b2935 || distinguishes numericPairs b2935) = true := by
  rw [show mixedCheck b2935 = true from (numericMixedCheck_eq b2935).symm.trans (by decide +kernel : numericMixedCheck b2935 = true), Bool.true_or]

private theorem pass2935 : (mixedCheck b2935 || distinguishes numericPairs b2935 || distinguishes (singletonReturnSignature [32]) b2935) = true := by
  rw [baseline2935, Bool.true_or]

def b2936 : Bucket := ([2915, 377, 1159], [[8, 8, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2936 : b2936.2.all (fun w => decide (numericShortKey w = b2936.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2936 : (mixedCheck b2936 || distinguishes numericPairs b2936) = true := by
  rw [show mixedCheck b2936 = true from (numericMixedCheck_eq b2936).symm.trans (by decide +kernel : numericMixedCheck b2936 = true), Bool.true_or]

private theorem pass2936 : (mixedCheck b2936 || distinguishes numericPairs b2936 || distinguishes (singletonReturnSignature [32]) b2936) = true := by
  rw [baseline2936, Bool.true_or]

def b2937 : Bucket := ([2916, 320, 987], [[7, 4, 4, 3, 3, 3, 3, 3, 3, 3, 1]])

private theorem hs2937 : b2937.2.all (fun w => decide (numericShortKey w = b2937.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2937 : (mixedCheck b2937 || distinguishes numericPairs b2937) = true := by
  rw [show mixedCheck b2937 = true from (numericMixedCheck_eq b2937).symm.trans (by decide +kernel : numericMixedCheck b2937 = true), Bool.true_or]

private theorem pass2937 : (mixedCheck b2937 || distinguishes numericPairs b2937 || distinguishes (singletonReturnSignature [32]) b2937) = true := by
  rw [baseline2937, Bool.true_or]

def b2938 : Bucket := ([2916, 367, 1141], [[7, 7, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2938 : b2938.2.all (fun w => decide (numericShortKey w = b2938.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2938 : (mixedCheck b2938 || distinguishes numericPairs b2938) = true := by
  rw [show mixedCheck b2938 = true from (numericMixedCheck_eq b2938).symm.trans (by decide +kernel : numericMixedCheck b2938 = true), Bool.true_or]

private theorem pass2938 : (mixedCheck b2938 || distinguishes numericPairs b2938 || distinguishes (singletonReturnSignature [32]) b2938) = true := by
  rw [baseline2938, Bool.true_or]

def b2939 : Bucket := ([2917, 353, 1125], [[5, 5, 4, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2939 : b2939.2.all (fun w => decide (numericShortKey w = b2939.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2939 : (mixedCheck b2939 || distinguishes numericPairs b2939) = true := by
  rw [show mixedCheck b2939 = true from (numericMixedCheck_eq b2939).symm.trans (by decide +kernel : numericMixedCheck b2939 = true), Bool.true_or]

private theorem pass2939 : (mixedCheck b2939 || distinguishes numericPairs b2939 || distinguishes (singletonReturnSignature [32]) b2939) = true := by
  rw [baseline2939, Bool.true_or]

def b2940 : Bucket := ([2917, 366, 1145], [[6, 6, 6, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2940 : b2940.2.all (fun w => decide (numericShortKey w = b2940.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2940 : (mixedCheck b2940 || distinguishes numericPairs b2940) = true := by
  rw [show mixedCheck b2940 = true from (numericMixedCheck_eq b2940).symm.trans (by decide +kernel : numericMixedCheck b2940 = true), Bool.true_or]

private theorem pass2940 : (mixedCheck b2940 || distinguishes numericPairs b2940 || distinguishes (singletonReturnSignature [32]) b2940) = true := by
  rw [baseline2940, Bool.true_or]

def b2941 : Bucket := ([2917, 396, 1333], [[15, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], [15, 7, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2941 : b2941.2.all (fun w => decide (numericShortKey w = b2941.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2941 : (mixedCheck b2941 || distinguishes numericPairs b2941) = true := by
  rw [show mixedCheck b2941 = true from (numericMixedCheck_eq b2941).symm.trans (by decide +kernel : numericMixedCheck b2941 = true), Bool.true_or]

private theorem pass2941 : (mixedCheck b2941 || distinguishes numericPairs b2941 || distinguishes (singletonReturnSignature [32]) b2941) = true := by
  rw [baseline2941, Bool.true_or]

def b2942 : Bucket := ([2918, 355, 1135], [[5, 5, 4, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2942 : b2942.2.all (fun w => decide (numericShortKey w = b2942.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2942 : (mixedCheck b2942 || distinguishes numericPairs b2942) = true := by
  rw [show mixedCheck b2942 = true from (numericMixedCheck_eq b2942).symm.trans (by decide +kernel : numericMixedCheck b2942 = true), Bool.true_or]

private theorem pass2942 : (mixedCheck b2942 || distinguishes numericPairs b2942 || distinguishes (singletonReturnSignature [32]) b2942) = true := by
  rw [baseline2942, Bool.true_or]

def b2943 : Bucket := ([2920, 341, 1084], [[6, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2943 : b2943.2.all (fun w => decide (numericShortKey w = b2943.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2943 : (mixedCheck b2943 || distinguishes numericPairs b2943) = true := by
  rw [show mixedCheck b2943 = true from (numericMixedCheck_eq b2943).symm.trans (by decide +kernel : numericMixedCheck b2943 = true), Bool.true_or]

private theorem pass2943 : (mixedCheck b2943 || distinguishes numericPairs b2943 || distinguishes (singletonReturnSignature [32]) b2943) = true := by
  rw [baseline2943, Bool.true_or]

def chunk22 : List Bucket := [b2816, b2817, b2818, b2819, b2820, b2821, b2822, b2823, b2824, b2825, b2826, b2827, b2828, b2829, b2830, b2831, b2832, b2833, b2834, b2835, b2836, b2837, b2838, b2839, b2840, b2841, b2842, b2843, b2844, b2845, b2846, b2847, b2848, b2849, b2850, b2851, b2852, b2853, b2854, b2855, b2856, b2857, b2858, b2859, b2860, b2861, b2862, b2863, b2864, b2865, b2866, b2867, b2868, b2869, b2870, b2871, b2872, b2873, b2874, b2875, b2876, b2877, b2878, b2879, b2880, b2881, b2882, b2883, b2884, b2885, b2886, b2887, b2888, b2889, b2890, b2891, b2892, b2893, b2894, b2895, b2896, b2897, b2898, b2899, b2900, b2901, b2902, b2903, b2904, b2905, b2906, b2907, b2908, b2909, b2910, b2911, b2912, b2913, b2914, b2915, b2916, b2917, b2918, b2919, b2920, b2921, b2922, b2923, b2924, b2925, b2926, b2927, b2928, b2929, b2930, b2931, b2932, b2933, b2934, b2935, b2936, b2937, b2938, b2939, b2940, b2941, b2942, b2943]

theorem chunk22_checks : chunk22.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnSignature [32]) g) = true := by
  simp only [chunk22, List.all_cons, List.all_nil, Bool.true_and, pass2816, pass2817, pass2818, pass2819, pass2820, pass2821, pass2822, pass2823, pass2824, pass2825, pass2826, pass2827, pass2828, pass2829, pass2830, pass2831, pass2832, pass2833, pass2834, pass2835, pass2836, pass2837, pass2838, pass2839, pass2840, pass2841, pass2842, pass2843, pass2844, pass2845, pass2846, pass2847, pass2848, pass2849, pass2850, pass2851, pass2852, pass2853, pass2854, pass2855, pass2856, pass2857, pass2858, pass2859, pass2860, pass2861, pass2862, pass2863, pass2864, pass2865, pass2866, pass2867, pass2868, pass2869, pass2870, pass2871, pass2872, pass2873, pass2874, pass2875, pass2876, pass2877, pass2878, pass2879, pass2880, pass2881, pass2882, pass2883, pass2884, pass2885, pass2886, pass2887, pass2888, pass2889, pass2890, pass2891, pass2892, pass2893, pass2894, pass2895, pass2896, pass2897, pass2898, pass2899, pass2900, pass2901, pass2902, pass2903, pass2904, pass2905, pass2906, pass2907, pass2908, pass2909, pass2910, pass2911, pass2912, pass2913, pass2914, pass2915, pass2916, pass2917, pass2918, pass2919, pass2920, pass2921, pass2922, pass2923, pass2924, pass2925, pass2926, pass2927, pass2928, pass2929, pass2930, pass2931, pass2932, pass2933, pass2934, pass2935, pass2936, pass2937, pass2938, pass2939, pass2940, pass2941, pass2942, pass2943]

theorem chunk22_keys : chunk22.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk22, List.all_cons, List.all_nil, Bool.true_and, hs2816, hs2817, hs2818, hs2819, hs2820, hs2821, hs2822, hs2823, hs2824, hs2825, hs2826, hs2827, hs2828, hs2829, hs2830, hs2831, hs2832, hs2833, hs2834, hs2835, hs2836, hs2837, hs2838, hs2839, hs2840, hs2841, hs2842, hs2843, hs2844, hs2845, hs2846, hs2847, hs2848, hs2849, hs2850, hs2851, hs2852, hs2853, hs2854, hs2855, hs2856, hs2857, hs2858, hs2859, hs2860, hs2861, hs2862, hs2863, hs2864, hs2865, hs2866, hs2867, hs2868, hs2869, hs2870, hs2871, hs2872, hs2873, hs2874, hs2875, hs2876, hs2877, hs2878, hs2879, hs2880, hs2881, hs2882, hs2883, hs2884, hs2885, hs2886, hs2887, hs2888, hs2889, hs2890, hs2891, hs2892, hs2893, hs2894, hs2895, hs2896, hs2897, hs2898, hs2899, hs2900, hs2901, hs2902, hs2903, hs2904, hs2905, hs2906, hs2907, hs2908, hs2909, hs2910, hs2911, hs2912, hs2913, hs2914, hs2915, hs2916, hs2917, hs2918, hs2919, hs2920, hs2921, hs2922, hs2923, hs2924, hs2925, hs2926, hs2927, hs2928, hs2929, hs2930, hs2931, hs2932, hs2933, hs2934, hs2935, hs2936, hs2937, hs2938, hs2939, hs2940, hs2941, hs2942, hs2943]

end AllDiagrams.NumericCompact37
