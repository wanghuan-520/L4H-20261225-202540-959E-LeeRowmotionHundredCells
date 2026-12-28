import ListCornerPeriodComparison

import MemoKey

namespace AllDiagrams.NumericCompact36

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b768 : Bucket := ([1414, 288, 669], [[4, 4, 4, 4, 4, 4, 3, 2, 2, 2, 2, 1]])

private theorem hs768 : b768.2.all (fun w => decide (numericShortKey w = b768.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass768 : (mixedCheck b768 || distinguishes numericPairs b768) = true := by
  rw [show mixedCheck b768 = true from (numericMixedCheck_eq b768).symm.trans (by decide +kernel : numericMixedCheck b768 = true), Bool.true_or]

def b769 : Bucket := ([1415, 283, 670], [[4, 4, 4, 4, 4, 3, 3, 3, 3, 2, 1, 1]])

private theorem hs769 : b769.2.all (fun w => decide (numericShortKey w = b769.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass769 : (mixedCheck b769 || distinguishes numericPairs b769) = true := by
  rw [show mixedCheck b769 = true from (numericMixedCheck_eq b769).symm.trans (by decide +kernel : numericMixedCheck b769 = true), Bool.true_or]

def b770 : Bucket := ([1415, 289, 633], [[5, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs770 : b770.2.all (fun w => decide (numericShortKey w = b770.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass770 : (mixedCheck b770 || distinguishes numericPairs b770) = true := by
  rw [show mixedCheck b770 = true from (numericMixedCheck_eq b770).symm.trans (by decide +kernel : numericMixedCheck b770 = true), Bool.true_or]

def b771 : Bucket := ([1415, 299, 696], [[4, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs771 : b771.2.all (fun w => decide (numericShortKey w = b771.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass771 : (mixedCheck b771 || distinguishes numericPairs b771) = true := by
  rw [show mixedCheck b771 = true from (numericMixedCheck_eq b771).symm.trans (by decide +kernel : numericMixedCheck b771 = true), Bool.true_or]

def b772 : Bucket := ([1415, 318, 690], [[7, 7, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs772 : b772.2.all (fun w => decide (numericShortKey w = b772.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass772 : (mixedCheck b772 || distinguishes numericPairs b772) = true := by
  rw [show mixedCheck b772 = true from (numericMixedCheck_eq b772).symm.trans (by decide +kernel : numericMixedCheck b772 = true), Bool.true_or]

def b773 : Bucket := ([1418, 291, 685], [[6, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs773 : b773.2.all (fun w => decide (numericShortKey w = b773.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass773 : (mixedCheck b773 || distinguishes numericPairs b773) = true := by
  rw [show mixedCheck b773 = true from (numericMixedCheck_eq b773).symm.trans (by decide +kernel : numericMixedCheck b773 = true), Bool.true_or]

def b774 : Bucket := ([1420, 286, 687], [[5, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs774 : b774.2.all (fun w => decide (numericShortKey w = b774.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass774 : (mixedCheck b774 || distinguishes numericPairs b774) = true := by
  rw [show mixedCheck b774 = true from (numericMixedCheck_eq b774).symm.trans (by decide +kernel : numericMixedCheck b774 = true), Bool.true_or]

def b775 : Bucket := ([1421, 329, 715], [[7, 6, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs775 : b775.2.all (fun w => decide (numericShortKey w = b775.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass775 : (mixedCheck b775 || distinguishes numericPairs b775) = true := by
  rw [show mixedCheck b775 = true from (numericMixedCheck_eq b775).symm.trans (by decide +kernel : numericMixedCheck b775 = true), Bool.true_or]

def b776 : Bucket := ([1422, 283, 666], [[4, 4, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs776 : b776.2.all (fun w => decide (numericShortKey w = b776.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass776 : (mixedCheck b776 || distinguishes numericPairs b776) = true := by
  rw [show mixedCheck b776 = true from (numericMixedCheck_eq b776).symm.trans (by decide +kernel : numericMixedCheck b776 = true), Bool.true_or]

def b777 : Bucket := ([1422, 293, 686], [[4, 4, 4, 4, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs777 : b777.2.all (fun w => decide (numericShortKey w = b777.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass777 : (mixedCheck b777 || distinguishes numericPairs b777) = true := by
  rw [show mixedCheck b777 = true from (numericMixedCheck_eq b777).symm.trans (by decide +kernel : numericMixedCheck b777 = true), Bool.true_or]

def b778 : Bucket := ([1422, 309, 686], [[7, 6, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs778 : b778.2.all (fun w => decide (numericShortKey w = b778.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass778 : (mixedCheck b778 || distinguishes numericPairs b778) = true := by
  rw [show mixedCheck b778 = true from (numericMixedCheck_eq b778).symm.trans (by decide +kernel : numericMixedCheck b778 = true), Bool.true_or]

def b779 : Bucket := ([1423, 301, 737], [[6, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs779 : b779.2.all (fun w => decide (numericShortKey w = b779.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass779 : (mixedCheck b779 || distinguishes numericPairs b779) = true := by
  rw [show mixedCheck b779 = true from (numericMixedCheck_eq b779).symm.trans (by decide +kernel : numericMixedCheck b779 = true), Bool.true_or]

def b780 : Bucket := ([1423, 334, 746], [[12, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs780 : b780.2.all (fun w => decide (numericShortKey w = b780.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass780 : (mixedCheck b780 || distinguishes numericPairs b780) = true := by
  rw [show mixedCheck b780 = true from (numericMixedCheck_eq b780).symm.trans (by decide +kernel : numericMixedCheck b780 = true), Bool.true_or]

def b781 : Bucket := ([1426, 300, 738], [[6, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs781 : b781.2.all (fun w => decide (numericShortKey w = b781.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass781 : (mixedCheck b781 || distinguishes numericPairs b781) = true := by
  rw [show mixedCheck b781 = true from (numericMixedCheck_eq b781).symm.trans (by decide +kernel : numericMixedCheck b781 = true), Bool.true_or]

def b782 : Bucket := ([1426, 309, 765], [[5, 5, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs782 : b782.2.all (fun w => decide (numericShortKey w = b782.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass782 : (mixedCheck b782 || distinguishes numericPairs b782) = true := by
  rw [show mixedCheck b782 = true from (numericMixedCheck_eq b782).symm.trans (by decide +kernel : numericMixedCheck b782 = true), Bool.true_or]

def b783 : Bucket := ([1428, 282, 668], [[4, 4, 3, 3, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs783 : b783.2.all (fun w => decide (numericShortKey w = b783.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass783 : (mixedCheck b783 || distinguishes numericPairs b783) = true := by
  rw [show mixedCheck b783 = true from (numericMixedCheck_eq b783).symm.trans (by decide +kernel : numericMixedCheck b783 = true), Bool.true_or]

def b784 : Bucket := ([1428, 286, 676], [[4, 4, 4, 4, 4, 4, 3, 3, 2, 2, 1, 1]])

private theorem hs784 : b784.2.all (fun w => decide (numericShortKey w = b784.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass784 : (mixedCheck b784 || distinguishes numericPairs b784) = true := by
  rw [show mixedCheck b784 = true from (numericMixedCheck_eq b784).symm.trans (by decide +kernel : numericMixedCheck b784 = true), Bool.true_or]

def b785 : Bucket := ([1429, 323, 727], [[9, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs785 : b785.2.all (fun w => decide (numericShortKey w = b785.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass785 : (mixedCheck b785 || distinguishes numericPairs b785) = true := by
  rw [show mixedCheck b785 = true from (numericMixedCheck_eq b785).symm.trans (by decide +kernel : numericMixedCheck b785 = true), Bool.true_or]

def b786 : Bucket := ([1430, 277, 660], [[5, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs786 : b786.2.all (fun w => decide (numericShortKey w = b786.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass786 : (mixedCheck b786 || distinguishes numericPairs b786) = true := by
  rw [show mixedCheck b786 = true from (numericMixedCheck_eq b786).symm.trans (by decide +kernel : numericMixedCheck b786 = true), Bool.true_or]

def b787 : Bucket := ([1430, 296, 701], [[7, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs787 : b787.2.all (fun w => decide (numericShortKey w = b787.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass787 : (mixedCheck b787 || distinguishes numericPairs b787) = true := by
  rw [show mixedCheck b787 = true from (numericMixedCheck_eq b787).symm.trans (by decide +kernel : numericMixedCheck b787 = true), Bool.true_or]

def b788 : Bucket := ([1432, 338, 721], [[9, 9, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs788 : b788.2.all (fun w => decide (numericShortKey w = b788.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass788 : (mixedCheck b788 || distinguishes numericPairs b788) = true := by
  rw [show mixedCheck b788 = true from (numericMixedCheck_eq b788).symm.trans (by decide +kernel : numericMixedCheck b788 = true), Bool.true_or]

def b789 : Bucket := ([1435, 319, 718], [[7, 6, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs789 : b789.2.all (fun w => decide (numericShortKey w = b789.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass789 : (mixedCheck b789 || distinguishes numericPairs b789) = true := by
  rw [show mixedCheck b789 = true from (numericMixedCheck_eq b789).symm.trans (by decide +kernel : numericMixedCheck b789 = true), Bool.true_or]

def b790 : Bucket := ([1438, 312, 747], [[9, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs790 : b790.2.all (fun w => decide (numericShortKey w = b790.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass790 : (mixedCheck b790 || distinguishes numericPairs b790) = true := by
  rw [show mixedCheck b790 = true from (numericMixedCheck_eq b790).symm.trans (by decide +kernel : numericMixedCheck b790 = true), Bool.true_or]

def b791 : Bucket := ([1440, 279, 664], [[5, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs791 : b791.2.all (fun w => decide (numericShortKey w = b791.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass791 : (mixedCheck b791 || distinguishes numericPairs b791) = true := by
  rw [show mixedCheck b791 = true from (numericMixedCheck_eq b791).symm.trans (by decide +kernel : numericMixedCheck b791 = true), Bool.true_or]

def b792 : Bucket := ([1440, 289, 701], [[4, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs792 : b792.2.all (fun w => decide (numericShortKey w = b792.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass792 : (mixedCheck b792 || distinguishes numericPairs b792) = true := by
  rw [show mixedCheck b792 = true from (numericMixedCheck_eq b792).symm.trans (by decide +kernel : numericMixedCheck b792 = true), Bool.true_or]

def b793 : Bucket := ([1440, 313, 742], [[9, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs793 : b793.2.all (fun w => decide (numericShortKey w = b793.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass793 : (mixedCheck b793 || distinguishes numericPairs b793) = true := by
  rw [show mixedCheck b793 = true from (numericMixedCheck_eq b793).symm.trans (by decide +kernel : numericMixedCheck b793 = true), Bool.true_or]

def b794 : Bucket := ([1440, 324, 775], [[9, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs794 : b794.2.all (fun w => decide (numericShortKey w = b794.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass794 : (mixedCheck b794 || distinguishes numericPairs b794) = true := by
  rw [show mixedCheck b794 = true from (numericMixedCheck_eq b794).symm.trans (by decide +kernel : numericMixedCheck b794 = true), Bool.true_or]

def b795 : Bucket := ([1441, 285, 674], [[4, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2]])

private theorem hs795 : b795.2.all (fun w => decide (numericShortKey w = b795.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass795 : (mixedCheck b795 || distinguishes numericPairs b795) = true := by
  rw [show mixedCheck b795 = true from (numericMixedCheck_eq b795).symm.trans (by decide +kernel : numericMixedCheck b795 = true), Bool.true_or]

def b796 : Bucket := ([1442, 295, 688], [[5, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs796 : b796.2.all (fun w => decide (numericShortKey w = b796.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass796 : (mixedCheck b796 || distinguishes numericPairs b796) = true := by
  rw [show mixedCheck b796 = true from (numericMixedCheck_eq b796).symm.trans (by decide +kernel : numericMixedCheck b796 = true), Bool.true_or]

def b797 : Bucket := ([1442, 310, 710], [[4, 4, 4, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs797 : b797.2.all (fun w => decide (numericShortKey w = b797.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass797 : (mixedCheck b797 || distinguishes numericPairs b797) = true := by
  rw [show mixedCheck b797 = true from (numericMixedCheck_eq b797).symm.trans (by decide +kernel : numericMixedCheck b797 = true), Bool.true_or]

def b798 : Bucket := ([1442, 327, 736], [[7, 7, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs798 : b798.2.all (fun w => decide (numericShortKey w = b798.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass798 : (mixedCheck b798 || distinguishes numericPairs b798) = true := by
  rw [show mixedCheck b798 = true from (numericMixedCheck_eq b798).symm.trans (by decide +kernel : numericMixedCheck b798 = true), Bool.true_or]

def b799 : Bucket := ([1444, 298, 658], [[5, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs799 : b799.2.all (fun w => decide (numericShortKey w = b799.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass799 : (mixedCheck b799 || distinguishes numericPairs b799) = true := by
  rw [show mixedCheck b799 = true from (numericMixedCheck_eq b799).symm.trans (by decide +kernel : numericMixedCheck b799 = true), Bool.true_or]

def b800 : Bucket := ([1446, 289, 686], [[4, 4, 4, 4, 4, 4, 4, 2, 2, 1, 1, 1, 1]])

private theorem hs800 : b800.2.all (fun w => decide (numericShortKey w = b800.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass800 : (mixedCheck b800 || distinguishes numericPairs b800) = true := by
  rw [show mixedCheck b800 = true from (numericMixedCheck_eq b800).symm.trans (by decide +kernel : numericMixedCheck b800 = true), Bool.true_or]

def b801 : Bucket := ([1446, 308, 777], [[5, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs801 : b801.2.all (fun w => decide (numericShortKey w = b801.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass801 : (mixedCheck b801 || distinguishes numericPairs b801) = true := by
  rw [show mixedCheck b801 = true from (numericMixedCheck_eq b801).symm.trans (by decide +kernel : numericMixedCheck b801 = true), Bool.true_or]

def b802 : Bucket := ([1446, 312, 717], [[8, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs802 : b802.2.all (fun w => decide (numericShortKey w = b802.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass802 : (mixedCheck b802 || distinguishes numericPairs b802) = true := by
  rw [show mixedCheck b802 = true from (numericMixedCheck_eq b802).symm.trans (by decide +kernel : numericMixedCheck b802 = true), Bool.true_or]

def b803 : Bucket := ([1447, 335, 755], [[7, 7, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs803 : b803.2.all (fun w => decide (numericShortKey w = b803.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass803 : (mixedCheck b803 || distinguishes numericPairs b803) = true := by
  rw [show mixedCheck b803 = true from (numericMixedCheck_eq b803).symm.trans (by decide +kernel : numericMixedCheck b803 = true), Bool.true_or]

def b804 : Bucket := ([1448, 296, 705], [[5, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs804 : b804.2.all (fun w => decide (numericShortKey w = b804.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass804 : (mixedCheck b804 || distinguishes numericPairs b804) = true := by
  rw [show mixedCheck b804 = true from (numericMixedCheck_eq b804).symm.trans (by decide +kernel : numericMixedCheck b804 = true), Bool.true_or]

def b805 : Bucket := ([1449, 264, 602], [[5, 5, 5, 5, 5, 5, 4, 1, 1]])

private theorem hs805 : b805.2.all (fun w => decide (numericShortKey w = b805.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass805 : (mixedCheck b805 || distinguishes numericPairs b805) = true := by
  rw [show mixedCheck b805 = true from (numericMixedCheck_eq b805).symm.trans (by decide +kernel : numericMixedCheck b805 = true), Bool.true_or]

def b806 : Bucket := ([1449, 303, 749], [[7, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs806 : b806.2.all (fun w => decide (numericShortKey w = b806.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass806 : (mixedCheck b806 || distinguishes numericPairs b806) = true := by
  rw [show mixedCheck b806 = true from (numericMixedCheck_eq b806).symm.trans (by decide +kernel : numericMixedCheck b806 = true), Bool.true_or]

def b807 : Bucket := ([1450, 297, 720], [[6, 6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs807 : b807.2.all (fun w => decide (numericShortKey w = b807.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass807 : (mixedCheck b807 || distinguishes numericPairs b807) = true := by
  rw [show mixedCheck b807 = true from (numericMixedCheck_eq b807).symm.trans (by decide +kernel : numericMixedCheck b807 = true), Bool.true_or]

def b808 : Bucket := ([1450, 334, 764], [[12, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs808 : b808.2.all (fun w => decide (numericShortKey w = b808.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass808 : (mixedCheck b808 || distinguishes numericPairs b808) = true := by
  rw [show mixedCheck b808 = true from (numericMixedCheck_eq b808).symm.trans (by decide +kernel : numericMixedCheck b808 = true), Bool.true_or]

def b809 : Bucket := ([1451, 288, 686], [[4, 4, 4, 4, 4, 3, 3, 3, 2, 2, 2, 1]])

private theorem hs809 : b809.2.all (fun w => decide (numericShortKey w = b809.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass809 : (mixedCheck b809 || distinguishes numericPairs b809) = true := by
  rw [show mixedCheck b809 = true from (numericMixedCheck_eq b809).symm.trans (by decide +kernel : numericMixedCheck b809 = true), Bool.true_or]

def b810 : Bucket := ([1451, 310, 780], [[5, 5, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs810 : b810.2.all (fun w => decide (numericShortKey w = b810.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass810 : (mixedCheck b810 || distinguishes numericPairs b810) = true := by
  rw [show mixedCheck b810 = true from (numericMixedCheck_eq b810).symm.trans (by decide +kernel : numericMixedCheck b810 = true), Bool.true_or]

def b811 : Bucket := ([1451, 325, 747], [[10, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs811 : b811.2.all (fun w => decide (numericShortKey w = b811.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass811 : (mixedCheck b811 || distinguishes numericPairs b811) = true := by
  rw [show mixedCheck b811 = true from (numericMixedCheck_eq b811).symm.trans (by decide +kernel : numericMixedCheck b811 = true), Bool.true_or]

def b812 : Bucket := ([1455, 285, 680], [[4, 4, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs812 : b812.2.all (fun w => decide (numericShortKey w = b812.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass812 : (mixedCheck b812 || distinguishes numericPairs b812) = true := by
  rw [show mixedCheck b812 = true from (numericMixedCheck_eq b812).symm.trans (by decide +kernel : numericMixedCheck b812 = true), Bool.true_or]

def b813 : Bucket := ([1456, 295, 652], [[6, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs813 : b813.2.all (fun w => decide (numericShortKey w = b813.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass813 : (mixedCheck b813 || distinguishes numericPairs b813) = true := by
  rw [show mixedCheck b813 = true from (numericMixedCheck_eq b813).symm.trans (by decide +kernel : numericMixedCheck b813 = true), Bool.true_or]

def b814 : Bucket := ([1456, 297, 716], [[4, 4, 4, 4, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs814 : b814.2.all (fun w => decide (numericShortKey w = b814.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass814 : (mixedCheck b814 || distinguishes numericPairs b814) = true := by
  rw [show mixedCheck b814 = true from (numericMixedCheck_eq b814).symm.trans (by decide +kernel : numericMixedCheck b814 = true), Bool.true_or]

def b815 : Bucket := ([1457, 293, 693], [[4, 4, 3, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs815 : b815.2.all (fun w => decide (numericShortKey w = b815.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass815 : (mixedCheck b815 || distinguishes numericPairs b815) = true := by
  rw [show mixedCheck b815 = true from (numericMixedCheck_eq b815).symm.trans (by decide +kernel : numericMixedCheck b815 = true), Bool.true_or]

def b816 : Bucket := ([1459, 297, 705], [[7, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs816 : b816.2.all (fun w => decide (numericShortKey w = b816.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass816 : (mixedCheck b816 || distinguishes numericPairs b816) = true := by
  rw [show mixedCheck b816 = true from (numericMixedCheck_eq b816).symm.trans (by decide +kernel : numericMixedCheck b816 = true), Bool.true_or]

def b817 : Bucket := ([1459, 303, 704], [[4, 4, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs817 : b817.2.all (fun w => decide (numericShortKey w = b817.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass817 : (mixedCheck b817 || distinguishes numericPairs b817) = true := by
  rw [show mixedCheck b817 = true from (numericMixedCheck_eq b817).symm.trans (by decide +kernel : numericMixedCheck b817 = true), Bool.true_or]

def b818 : Bucket := ([1460, 326, 737], [[7, 6, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs818 : b818.2.all (fun w => decide (numericShortKey w = b818.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass818 : (mixedCheck b818 || distinguishes numericPairs b818) = true := by
  rw [show mixedCheck b818 = true from (numericMixedCheck_eq b818).symm.trans (by decide +kernel : numericMixedCheck b818 = true), Bool.true_or]

def b819 : Bucket := ([1461, 311, 685], [[5, 5, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs819 : b819.2.all (fun w => decide (numericShortKey w = b819.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass819 : (mixedCheck b819 || distinguishes numericPairs b819) = true := by
  rw [show mixedCheck b819 = true from (numericMixedCheck_eq b819).symm.trans (by decide +kernel : numericMixedCheck b819 = true), Bool.true_or]

def b820 : Bucket := ([1465, 290, 689], [[4, 4, 4, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs820 : b820.2.all (fun w => decide (numericShortKey w = b820.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass820 : (mixedCheck b820 || distinguishes numericPairs b820) = true := by
  rw [show mixedCheck b820 = true from (numericMixedCheck_eq b820).symm.trans (by decide +kernel : numericMixedCheck b820 = true), Bool.true_or]

def b821 : Bucket := ([1470, 281, 688], [[5, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs821 : b821.2.all (fun w => decide (numericShortKey w = b821.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass821 : (mixedCheck b821 || distinguishes numericPairs b821) = true := by
  rw [show mixedCheck b821 = true from (numericMixedCheck_eq b821).symm.trans (by decide +kernel : numericMixedCheck b821 = true), Bool.true_or]

def b822 : Bucket := ([1472, 293, 714], [[5, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs822 : b822.2.all (fun w => decide (numericShortKey w = b822.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass822 : (mixedCheck b822 || distinguishes numericPairs b822) = true := by
  rw [show mixedCheck b822 = true from (numericMixedCheck_eq b822).symm.trans (by decide +kernel : numericMixedCheck b822 = true), Bool.true_or]

def b823 : Bucket := ([1473, 297, 749], [[8, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs823 : b823.2.all (fun w => decide (numericShortKey w = b823.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass823 : (mixedCheck b823 || distinguishes numericPairs b823) = true := by
  rw [show mixedCheck b823 = true from (numericMixedCheck_eq b823).symm.trans (by decide +kernel : numericMixedCheck b823 = true), Bool.true_or]

def b824 : Bucket := ([1476, 271, 646], [[5, 4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs824 : b824.2.all (fun w => decide (numericShortKey w = b824.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass824 : (mixedCheck b824 || distinguishes numericPairs b824) = true := by
  rw [show mixedCheck b824 = true from (numericMixedCheck_eq b824).symm.trans (by decide +kernel : numericMixedCheck b824 = true), Bool.true_or]

def b825 : Bucket := ([1476, 289, 664], [[5, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs825 : b825.2.all (fun w => decide (numericShortKey w = b825.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass825 : (mixedCheck b825 || distinguishes numericPairs b825) = true := by
  rw [show mixedCheck b825 = true from (numericMixedCheck_eq b825).symm.trans (by decide +kernel : numericMixedCheck b825 = true), Bool.true_or]

def b826 : Bucket := ([1476, 303, 684], [[5, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs826 : b826.2.all (fun w => decide (numericShortKey w = b826.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass826 : (mixedCheck b826 || distinguishes numericPairs b826) = true := by
  rw [show mixedCheck b826 = true from (numericMixedCheck_eq b826).symm.trans (by decide +kernel : numericMixedCheck b826 = true), Bool.true_or]

def b827 : Bucket := ([1476, 333, 766], [[7, 7, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs827 : b827.2.all (fun w => decide (numericShortKey w = b827.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass827 : (mixedCheck b827 || distinguishes numericPairs b827) = true := by
  rw [show mixedCheck b827 = true from (numericMixedCheck_eq b827).symm.trans (by decide +kernel : numericMixedCheck b827 = true), Bool.true_or]

def b828 : Bucket := ([1476, 336, 746], [[9, 8, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs828 : b828.2.all (fun w => decide (numericShortKey w = b828.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass828 : (mixedCheck b828 || distinguishes numericPairs b828) = true := by
  rw [show mixedCheck b828 = true from (numericMixedCheck_eq b828).symm.trans (by decide +kernel : numericMixedCheck b828 = true), Bool.true_or]

def b829 : Bucket := ([1477, 315, 730], [[4, 4, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs829 : b829.2.all (fun w => decide (numericShortKey w = b829.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass829 : (mixedCheck b829 || distinguishes numericPairs b829) = true := by
  rw [show mixedCheck b829 = true from (numericMixedCheck_eq b829).symm.trans (by decide +kernel : numericMixedCheck b829 = true), Bool.true_or]

def b830 : Bucket := ([1477, 331, 749], [[9, 7, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs830 : b830.2.all (fun w => decide (numericShortKey w = b830.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass830 : (mixedCheck b830 || distinguishes numericPairs b830) = true := by
  rw [show mixedCheck b830 = true from (numericMixedCheck_eq b830).symm.trans (by decide +kernel : numericMixedCheck b830 = true), Bool.true_or]

def b831 : Bucket := ([1480, 290, 708], [[4, 4, 4, 4, 4, 3, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs831 : b831.2.all (fun w => decide (numericShortKey w = b831.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass831 : (mixedCheck b831 || distinguishes numericPairs b831) = true := by
  rw [show mixedCheck b831 = true from (numericMixedCheck_eq b831).symm.trans (by decide +kernel : numericMixedCheck b831 = true), Bool.true_or]

def b832 : Bucket := ([1482, 342, 780], [[13, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs832 : b832.2.all (fun w => decide (numericShortKey w = b832.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass832 : (mixedCheck b832 || distinguishes numericPairs b832) = true := by
  rw [show mixedCheck b832 = true from (numericMixedCheck_eq b832).symm.trans (by decide +kernel : numericMixedCheck b832 = true), Bool.true_or]

def b833 : Bucket := ([1483, 284, 690], [[4, 4, 4, 3, 3, 3, 3, 3, 3, 2, 2, 1, 1]])

private theorem hs833 : b833.2.all (fun w => decide (numericShortKey w = b833.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass833 : (mixedCheck b833 || distinguishes numericPairs b833) = true := by
  rw [show mixedCheck b833 = true from (numericMixedCheck_eq b833).symm.trans (by decide +kernel : numericMixedCheck b833 = true), Bool.true_or]

def b834 : Bucket := ([1483, 289, 697], [[4, 4, 3, 3, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs834 : b834.2.all (fun w => decide (numericShortKey w = b834.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass834 : (mixedCheck b834 || distinguishes numericPairs b834) = true := by
  rw [show mixedCheck b834 = true from (numericMixedCheck_eq b834).symm.trans (by decide +kernel : numericMixedCheck b834 = true), Bool.true_or]

def b835 : Bucket := ([1484, 307, 710], [[5, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs835 : b835.2.all (fun w => decide (numericShortKey w = b835.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass835 : (mixedCheck b835 || distinguishes numericPairs b835) = true := by
  rw [show mixedCheck b835 = true from (numericMixedCheck_eq b835).symm.trans (by decide +kernel : numericMixedCheck b835 = true), Bool.true_or]

def b836 : Bucket := ([1485, 294, 727], [[4, 4, 4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs836 : b836.2.all (fun w => decide (numericShortKey w = b836.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass836 : (mixedCheck b836 || distinguishes numericPairs b836) = true := by
  rw [show mixedCheck b836 = true from (numericMixedCheck_eq b836).symm.trans (by decide +kernel : numericMixedCheck b836 = true), Bool.true_or]

def b837 : Bucket := ([1485, 309, 769], [[8, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs837 : b837.2.all (fun w => decide (numericShortKey w = b837.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass837 : (mixedCheck b837 || distinguishes numericPairs b837) = true := by
  rw [show mixedCheck b837 = true from (numericMixedCheck_eq b837).symm.trans (by decide +kernel : numericMixedCheck b837 = true), Bool.true_or]

def b838 : Bucket := ([1485, 313, 750], [[4, 4, 4, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs838 : b838.2.all (fun w => decide (numericShortKey w = b838.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass838 : (mixedCheck b838 || distinguishes numericPairs b838) = true := by
  rw [show mixedCheck b838 = true from (numericMixedCheck_eq b838).symm.trans (by decide +kernel : numericMixedCheck b838 = true), Bool.true_or]

def b839 : Bucket := ([1486, 298, 723], [[5, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs839 : b839.2.all (fun w => decide (numericShortKey w = b839.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass839 : (mixedCheck b839 || distinguishes numericPairs b839) = true := by
  rw [show mixedCheck b839 = true from (numericMixedCheck_eq b839).symm.trans (by decide +kernel : numericMixedCheck b839 = true), Bool.true_or]

def b840 : Bucket := ([1490, 276, 682], [[6, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 1]])

private theorem hs840 : b840.2.all (fun w => decide (numericShortKey w = b840.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass840 : (mixedCheck b840 || distinguishes numericPairs b840) = true := by
  rw [show mixedCheck b840 = true from (numericMixedCheck_eq b840).symm.trans (by decide +kernel : numericMixedCheck b840 = true), Bool.true_or]

def b841 : Bucket := ([1490, 312, 700], [[6, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs841 : b841.2.all (fun w => decide (numericShortKey w = b841.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass841 : (mixedCheck b841 || distinguishes numericPairs b841) = true := by
  rw [show mixedCheck b841 = true from (numericMixedCheck_eq b841).symm.trans (by decide +kernel : numericMixedCheck b841 = true), Bool.true_or]

def b842 : Bucket := ([1492, 303, 733], [[4, 4, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs842 : b842.2.all (fun w => decide (numericShortKey w = b842.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass842 : (mixedCheck b842 || distinguishes numericPairs b842) = true := by
  rw [show mixedCheck b842 = true from (numericMixedCheck_eq b842).symm.trans (by decide +kernel : numericMixedCheck b842 = true), Bool.true_or]

def b843 : Bucket := ([1492, 303, 756], [[9, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs843 : b843.2.all (fun w => decide (numericShortKey w = b843.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass843 : (mixedCheck b843 || distinguishes numericPairs b843) = true := by
  rw [show mixedCheck b843 = true from (numericMixedCheck_eq b843).symm.trans (by decide +kernel : numericMixedCheck b843 = true), Bool.true_or]

def b844 : Bucket := ([1494, 297, 726], [[5, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs844 : b844.2.all (fun w => decide (numericShortKey w = b844.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass844 : (mixedCheck b844 || distinguishes numericPairs b844) = true := by
  rw [show mixedCheck b844 = true from (numericMixedCheck_eq b844).symm.trans (by decide +kernel : numericMixedCheck b844 = true), Bool.true_or]

def b845 : Bucket := ([1494, 307, 682], [[6, 6, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs845 : b845.2.all (fun w => decide (numericShortKey w = b845.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass845 : (mixedCheck b845 || distinguishes numericPairs b845) = true := by
  rw [show mixedCheck b845 = true from (numericMixedCheck_eq b845).symm.trans (by decide +kernel : numericMixedCheck b845 = true), Bool.true_or]

def b846 : Bucket := ([1495, 287, 696], [[4, 4, 4, 3, 3, 3, 3, 3, 2, 2, 2, 2, 1]])

private theorem hs846 : b846.2.all (fun w => decide (numericShortKey w = b846.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass846 : (mixedCheck b846 || distinguishes numericPairs b846) = true := by
  rw [show mixedCheck b846 = true from (numericMixedCheck_eq b846).symm.trans (by decide +kernel : numericMixedCheck b846 = true), Bool.true_or]

def b847 : Bucket := ([1495, 312, 740], [[4, 4, 4, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs847 : b847.2.all (fun w => decide (numericShortKey w = b847.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass847 : (mixedCheck b847 || distinguishes numericPairs b847) = true := by
  rw [show mixedCheck b847 = true from (numericMixedCheck_eq b847).symm.trans (by decide +kernel : numericMixedCheck b847 = true), Bool.true_or]

def b848 : Bucket := ([1498, 296, 710], [[4, 4, 4, 4, 4, 4, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs848 : b848.2.all (fun w => decide (numericShortKey w = b848.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass848 : (mixedCheck b848 || distinguishes numericPairs b848) = true := by
  rw [show mixedCheck b848 = true from (numericMixedCheck_eq b848).symm.trans (by decide +kernel : numericMixedCheck b848 = true), Bool.true_or]

def b849 : Bucket := ([1500, 282, 693], [[5, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs849 : b849.2.all (fun w => decide (numericShortKey w = b849.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass849 : (mixedCheck b849 || distinguishes numericPairs b849) = true := by
  rw [show mixedCheck b849 = true from (numericMixedCheck_eq b849).symm.trans (by decide +kernel : numericMixedCheck b849 = true), Bool.true_or]

def b850 : Bucket := ([1500, 294, 714], [[4, 4, 4, 4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs850 : b850.2.all (fun w => decide (numericShortKey w = b850.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass850 : (mixedCheck b850 || distinguishes numericPairs b850) = true := by
  rw [show mixedCheck b850 = true from (numericMixedCheck_eq b850).symm.trans (by decide +kernel : numericMixedCheck b850 = true), Bool.true_or]

def b851 : Bucket := ([1500, 314, 760], [[4, 4, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs851 : b851.2.all (fun w => decide (numericShortKey w = b851.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass851 : (mixedCheck b851 || distinguishes numericPairs b851) = true := by
  rw [show mixedCheck b851 = true from (numericMixedCheck_eq b851).symm.trans (by decide +kernel : numericMixedCheck b851 = true), Bool.true_or]

def b852 : Bucket := ([1501, 288, 726], [[6, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs852 : b852.2.all (fun w => decide (numericShortKey w = b852.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass852 : (mixedCheck b852 || distinguishes numericPairs b852) = true := by
  rw [show mixedCheck b852 = true from (numericMixedCheck_eq b852).symm.trans (by decide +kernel : numericMixedCheck b852 = true), Bool.true_or]

def b853 : Bucket := ([1503, 263, 600], [[6, 6, 5, 5, 5, 5, 4]])

private theorem hs853 : b853.2.all (fun w => decide (numericShortKey w = b853.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass853 : (mixedCheck b853 || distinguishes numericPairs b853) = true := by
  rw [show mixedCheck b853 = true from (numericMixedCheck_eq b853).symm.trans (by decide +kernel : numericMixedCheck b853 = true), Bool.true_or]

def b854 : Bucket := ([1503, 281, 705], [[7, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2]])

private theorem hs854 : b854.2.all (fun w => decide (numericShortKey w = b854.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass854 : (mixedCheck b854 || distinguishes numericPairs b854) = true := by
  rw [show mixedCheck b854 = true from (numericMixedCheck_eq b854).symm.trans (by decide +kernel : numericMixedCheck b854 = true), Bool.true_or]

def b855 : Bucket := ([1503, 342, 794], [[13, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs855 : b855.2.all (fun w => decide (numericShortKey w = b855.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass855 : (mixedCheck b855 || distinguishes numericPairs b855) = true := by
  rw [show mixedCheck b855 = true from (numericMixedCheck_eq b855).symm.trans (by decide +kernel : numericMixedCheck b855 = true), Bool.true_or]

def b856 : Bucket := ([1505, 293, 717], [[4, 4, 4, 4, 4, 4, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs856 : b856.2.all (fun w => decide (numericShortKey w = b856.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass856 : (mixedCheck b856 || distinguishes numericPairs b856) = true := by
  rw [show mixedCheck b856 = true from (numericMixedCheck_eq b856).symm.trans (by decide +kernel : numericMixedCheck b856 = true), Bool.true_or]

def b857 : Bucket := ([1505, 305, 698], [[6, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs857 : b857.2.all (fun w => decide (numericShortKey w = b857.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass857 : (mixedCheck b857 || distinguishes numericPairs b857) = true := by
  rw [show mixedCheck b857 = true from (numericMixedCheck_eq b857).symm.trans (by decide +kernel : numericMixedCheck b857 = true), Bool.true_or]

def b858 : Bucket := ([1505, 324, 814], [[9, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs858 : b858.2.all (fun w => decide (numericShortKey w = b858.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass858 : (mixedCheck b858 || distinguishes numericPairs b858) = true := by
  rw [show mixedCheck b858 = true from (numericMixedCheck_eq b858).symm.trans (by decide +kernel : numericMixedCheck b858 = true), Bool.true_or]

def b859 : Bucket := ([1505, 326, 781], [[10, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs859 : b859.2.all (fun w => decide (numericShortKey w = b859.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass859 : (mixedCheck b859 || distinguishes numericPairs b859) = true := by
  rw [show mixedCheck b859 = true from (numericMixedCheck_eq b859).symm.trans (by decide +kernel : numericMixedCheck b859 = true), Bool.true_or]

def b860 : Bucket := ([1506, 300, 773], [[7, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs860 : b860.2.all (fun w => decide (numericShortKey w = b860.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass860 : (mixedCheck b860 || distinguishes numericPairs b860) = true := by
  rw [show mixedCheck b860 = true from (numericMixedCheck_eq b860).symm.trans (by decide +kernel : numericMixedCheck b860 = true), Bool.true_or]

def b861 : Bucket := ([1507, 282, 696], [[6, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2]])

private theorem hs861 : b861.2.all (fun w => decide (numericShortKey w = b861.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass861 : (mixedCheck b861 || distinguishes numericPairs b861) = true := by
  rw [show mixedCheck b861 = true from (numericMixedCheck_eq b861).symm.trans (by decide +kernel : numericMixedCheck b861 = true), Bool.true_or]

def b862 : Bucket := ([1507, 289, 708], [[4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs862 : b862.2.all (fun w => decide (numericShortKey w = b862.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass862 : (mixedCheck b862 || distinguishes numericPairs b862) = true := by
  rw [show mixedCheck b862 = true from (numericMixedCheck_eq b862).symm.trans (by decide +kernel : numericMixedCheck b862 = true), Bool.true_or]

def b863 : Bucket := ([1507, 297, 736], [[4, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs863 : b863.2.all (fun w => decide (numericShortKey w = b863.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass863 : (mixedCheck b863 || distinguishes numericPairs b863) = true := by
  rw [show mixedCheck b863 = true from (numericMixedCheck_eq b863).symm.trans (by decide +kernel : numericMixedCheck b863 = true), Bool.true_or]

def b864 : Bucket := ([1510, 304, 760], [[4, 4, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs864 : b864.2.all (fun w => decide (numericShortKey w = b864.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass864 : (mixedCheck b864 || distinguishes numericPairs b864) = true := by
  rw [show mixedCheck b864 = true from (numericMixedCheck_eq b864).symm.trans (by decide +kernel : numericMixedCheck b864 = true), Bool.true_or]

def b865 : Bucket := ([1511, 310, 738], [[4, 4, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs865 : b865.2.all (fun w => decide (numericShortKey w = b865.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass865 : (mixedCheck b865 || distinguishes numericPairs b865) = true := by
  rw [show mixedCheck b865 = true from (numericMixedCheck_eq b865).symm.trans (by decide +kernel : numericMixedCheck b865 = true), Bool.true_or]

def b866 : Bucket := ([1512, 300, 730], [[4, 4, 4, 4, 4, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs866 : b866.2.all (fun w => decide (numericShortKey w = b866.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass866 : (mixedCheck b866 || distinguishes numericPairs b866) = true := by
  rw [show mixedCheck b866 = true from (numericMixedCheck_eq b866).symm.trans (by decide +kernel : numericMixedCheck b866 = true), Bool.true_or]

def b867 : Bucket := ([1513, 264, 617], [[5, 5, 4, 4, 4, 4, 4, 4, 2]])

private theorem hs867 : b867.2.all (fun w => decide (numericShortKey w = b867.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass867 : (mixedCheck b867 || distinguishes numericPairs b867) = true := by
  rw [show mixedCheck b867 = true from (numericMixedCheck_eq b867).symm.trans (by decide +kernel : numericMixedCheck b867 = true), Bool.true_or]

def b868 : Bucket := ([1515, 309, 752], [[4, 4, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs868 : b868.2.all (fun w => decide (numericShortKey w = b868.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass868 : (mixedCheck b868 || distinguishes numericPairs b868) = true := by
  rw [show mixedCheck b868 = true from (numericMixedCheck_eq b868).symm.trans (by decide +kernel : numericMixedCheck b868 = true), Bool.true_or]

def b869 : Bucket := ([1517, 291, 721], [[4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs869 : b869.2.all (fun w => decide (numericShortKey w = b869.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass869 : (mixedCheck b869 || distinguishes numericPairs b869) = true := by
  rw [show mixedCheck b869 = true from (numericMixedCheck_eq b869).symm.trans (by decide +kernel : numericMixedCheck b869 = true), Bool.true_or]

def b870 : Bucket := ([1519, 296, 716], [[4, 4, 4, 4, 4, 3, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs870 : b870.2.all (fun w => decide (numericShortKey w = b870.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass870 : (mixedCheck b870 || distinguishes numericPairs b870) = true := by
  rw [show mixedCheck b870 = true from (numericMixedCheck_eq b870).symm.trans (by decide +kernel : numericMixedCheck b870 = true), Bool.true_or]

def b871 : Bucket := ([1521, 303, 721], [[5, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs871 : b871.2.all (fun w => decide (numericShortKey w = b871.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass871 : (mixedCheck b871 || distinguishes numericPairs b871) = true := by
  rw [show mixedCheck b871 = true from (numericMixedCheck_eq b871).symm.trans (by decide +kernel : numericMixedCheck b871 = true), Bool.true_or]

def b872 : Bucket := ([1522, 306, 736], [[4, 4, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs872 : b872.2.all (fun w => decide (numericShortKey w = b872.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass872 : (mixedCheck b872 || distinguishes numericPairs b872) = true := by
  rw [show mixedCheck b872 = true from (numericMixedCheck_eq b872).symm.trans (by decide +kernel : numericMixedCheck b872 = true), Bool.true_or]

def b873 : Bucket := ([1525, 269, 624], [[5, 5, 4, 4, 4, 4, 4, 3, 3]])

private theorem hs873 : b873.2.all (fun w => decide (numericShortKey w = b873.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass873 : (mixedCheck b873 || distinguishes numericPairs b873) = true := by
  rw [show mixedCheck b873 = true from (numericMixedCheck_eq b873).symm.trans (by decide +kernel : numericMixedCheck b873 = true), Bool.true_or]

def b874 : Bucket := ([1525, 315, 764], [[4, 4, 4, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs874 : b874.2.all (fun w => decide (numericShortKey w = b874.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass874 : (mixedCheck b874 || distinguishes numericPairs b874) = true := by
  rw [show mixedCheck b874 = true from (numericMixedCheck_eq b874).symm.trans (by decide +kernel : numericMixedCheck b874 = true), Bool.true_or]

def b875 : Bucket := ([1526, 286, 701], [[5, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs875 : b875.2.all (fun w => decide (numericShortKey w = b875.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass875 : (mixedCheck b875 || distinguishes numericPairs b875) = true := by
  rw [show mixedCheck b875 = true from (numericMixedCheck_eq b875).symm.trans (by decide +kernel : numericMixedCheck b875 = true), Bool.true_or]

def b876 : Bucket := ([1527, 285, 701], [[5, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs876 : b876.2.all (fun w => decide (numericShortKey w = b876.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass876 : (mixedCheck b876 || distinguishes numericPairs b876) = true := by
  rw [show mixedCheck b876 = true from (numericMixedCheck_eq b876).symm.trans (by decide +kernel : numericMixedCheck b876 = true), Bool.true_or]

def b877 : Bucket := ([1527, 348, 806], [[14, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs877 : b877.2.all (fun w => decide (numericShortKey w = b877.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass877 : (mixedCheck b877 || distinguishes numericPairs b877) = true := by
  rw [show mixedCheck b877 = true from (numericMixedCheck_eq b877).symm.trans (by decide +kernel : numericMixedCheck b877 = true), Bool.true_or]

def b878 : Bucket := ([1529, 316, 756], [[4, 4, 4, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs878 : b878.2.all (fun w => decide (numericShortKey w = b878.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass878 : (mixedCheck b878 || distinguishes numericPairs b878) = true := by
  rw [show mixedCheck b878 = true from (numericMixedCheck_eq b878).symm.trans (by decide +kernel : numericMixedCheck b878 = true), Bool.true_or]

def b879 : Bucket := ([1530, 303, 702], [[5, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs879 : b879.2.all (fun w => decide (numericShortKey w = b879.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass879 : (mixedCheck b879 || distinguishes numericPairs b879) = true := by
  rw [show mixedCheck b879 = true from (numericMixedCheck_eq b879).symm.trans (by decide +kernel : numericMixedCheck b879 = true), Bool.true_or]

def b880 : Bucket := ([1530, 315, 753], [[4, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs880 : b880.2.all (fun w => decide (numericShortKey w = b880.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass880 : (mixedCheck b880 || distinguishes numericPairs b880) = true := by
  rw [show mixedCheck b880 = true from (numericMixedCheck_eq b880).symm.trans (by decide +kernel : numericMixedCheck b880 = true), Bool.true_or]

def b881 : Bucket := ([1531, 307, 727], [[5, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs881 : b881.2.all (fun w => decide (numericShortKey w = b881.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass881 : (mixedCheck b881 || distinguishes numericPairs b881) = true := by
  rw [show mixedCheck b881 = true from (numericMixedCheck_eq b881).symm.trans (by decide +kernel : numericMixedCheck b881 = true), Bool.true_or]

def b882 : Bucket := ([1531, 314, 751], [[9, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs882 : b882.2.all (fun w => decide (numericShortKey w = b882.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass882 : (mixedCheck b882 || distinguishes numericPairs b882) = true := by
  rw [show mixedCheck b882 = true from (numericMixedCheck_eq b882).symm.trans (by decide +kernel : numericMixedCheck b882 = true), Bool.true_or]

def b883 : Bucket := ([1532, 308, 736], [[4, 4, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs883 : b883.2.all (fun w => decide (numericShortKey w = b883.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass883 : (mixedCheck b883 || distinguishes numericPairs b883) = true := by
  rw [show mixedCheck b883 = true from (numericMixedCheck_eq b883).symm.trans (by decide +kernel : numericMixedCheck b883 = true), Bool.true_or]

def b884 : Bucket := ([1533, 304, 752], [[4, 4, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs884 : b884.2.all (fun w => decide (numericShortKey w = b884.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass884 : (mixedCheck b884 || distinguishes numericPairs b884) = true := by
  rw [show mixedCheck b884 = true from (numericMixedCheck_eq b884).symm.trans (by decide +kernel : numericMixedCheck b884 = true), Bool.true_or]

def b885 : Bucket := ([1538, 302, 753], [[4, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs885 : b885.2.all (fun w => decide (numericShortKey w = b885.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass885 : (mixedCheck b885 || distinguishes numericPairs b885) = true := by
  rw [show mixedCheck b885 = true from (numericMixedCheck_eq b885).symm.trans (by decide +kernel : numericMixedCheck b885 = true), Bool.true_or]

def b886 : Bucket := ([1539, 306, 752], [[6, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs886 : b886.2.all (fun w => decide (numericShortKey w = b886.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass886 : (mixedCheck b886 || distinguishes numericPairs b886) = true := by
  rw [show mixedCheck b886 = true from (numericMixedCheck_eq b886).symm.trans (by decide +kernel : numericMixedCheck b886 = true), Bool.true_or]

def b887 : Bucket := ([1539, 313, 752], [[4, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs887 : b887.2.all (fun w => decide (numericShortKey w = b887.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass887 : (mixedCheck b887 || distinguishes numericPairs b887) = true := by
  rw [show mixedCheck b887 = true from (numericMixedCheck_eq b887).symm.trans (by decide +kernel : numericMixedCheck b887 = true), Bool.true_or]

def b888 : Bucket := ([1541, 310, 798], [[7, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs888 : b888.2.all (fun w => decide (numericShortKey w = b888.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass888 : (mixedCheck b888 || distinguishes numericPairs b888) = true := by
  rw [show mixedCheck b888 = true from (numericMixedCheck_eq b888).symm.trans (by decide +kernel : numericMixedCheck b888 = true), Bool.true_or]

def b889 : Bucket := ([1542, 348, 816], [[14, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs889 : b889.2.all (fun w => decide (numericShortKey w = b889.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass889 : (mixedCheck b889 || distinguishes numericPairs b889) = true := by
  rw [show mixedCheck b889 = true from (numericMixedCheck_eq b889).symm.trans (by decide +kernel : numericMixedCheck b889 = true), Bool.true_or]

def b890 : Bucket := ([1543, 302, 754], [[6, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs890 : b890.2.all (fun w => decide (numericShortKey w = b890.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass890 : (mixedCheck b890 || distinguishes numericPairs b890) = true := by
  rw [show mixedCheck b890 = true from (numericMixedCheck_eq b890).symm.trans (by decide +kernel : numericMixedCheck b890 = true), Bool.true_or]

def b891 : Bucket := ([1545, 290, 723], [[4, 4, 4, 4, 3, 3, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs891 : b891.2.all (fun w => decide (numericShortKey w = b891.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass891 : (mixedCheck b891 || distinguishes numericPairs b891) = true := by
  rw [show mixedCheck b891 = true from (numericMixedCheck_eq b891).symm.trans (by decide +kernel : numericMixedCheck b891 = true), Bool.true_or]

def b892 : Bucket := ([1545, 308, 685], [[5, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs892 : b892.2.all (fun w => decide (numericShortKey w = b892.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass892 : (mixedCheck b892 || distinguishes numericPairs b892) = true := by
  rw [show mixedCheck b892 = true from (numericMixedCheck_eq b892).symm.trans (by decide +kernel : numericMixedCheck b892 = true), Bool.true_or]

def b893 : Bucket := ([1546, 298, 698], [[7, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs893 : b893.2.all (fun w => decide (numericShortKey w = b893.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass893 : (mixedCheck b893 || distinguishes numericPairs b893) = true := by
  rw [show mixedCheck b893 = true from (numericMixedCheck_eq b893).symm.trans (by decide +kernel : numericMixedCheck b893 = true), Bool.true_or]

def b894 : Bucket := ([1547, 294, 748], [[6, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs894 : b894.2.all (fun w => decide (numericShortKey w = b894.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass894 : (mixedCheck b894 || distinguishes numericPairs b894) = true := by
  rw [show mixedCheck b894 = true from (numericMixedCheck_eq b894).symm.trans (by decide +kernel : numericMixedCheck b894 = true), Bool.true_or]

def b895 : Bucket := ([1547, 301, 683], [[5, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs895 : b895.2.all (fun w => decide (numericShortKey w = b895.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass895 : (mixedCheck b895 || distinguishes numericPairs b895) = true := by
  rw [show mixedCheck b895 = true from (numericMixedCheck_eq b895).symm.trans (by decide +kernel : numericMixedCheck b895 = true), Bool.true_or]

def chunk06 : List Bucket := [b768, b769, b770, b771, b772, b773, b774, b775, b776, b777, b778, b779, b780, b781, b782, b783, b784, b785, b786, b787, b788, b789, b790, b791, b792, b793, b794, b795, b796, b797, b798, b799, b800, b801, b802, b803, b804, b805, b806, b807, b808, b809, b810, b811, b812, b813, b814, b815, b816, b817, b818, b819, b820, b821, b822, b823, b824, b825, b826, b827, b828, b829, b830, b831, b832, b833, b834, b835, b836, b837, b838, b839, b840, b841, b842, b843, b844, b845, b846, b847, b848, b849, b850, b851, b852, b853, b854, b855, b856, b857, b858, b859, b860, b861, b862, b863, b864, b865, b866, b867, b868, b869, b870, b871, b872, b873, b874, b875, b876, b877, b878, b879, b880, b881, b882, b883, b884, b885, b886, b887, b888, b889, b890, b891, b892, b893, b894, b895]

theorem chunk06_checks : chunk06.all (fun g => mixedCheck g || distinguishes numericPairs g) = true := by
  simp only [chunk06, List.all_cons, List.all_nil, Bool.true_and, pass768, pass769, pass770, pass771, pass772, pass773, pass774, pass775, pass776, pass777, pass778, pass779, pass780, pass781, pass782, pass783, pass784, pass785, pass786, pass787, pass788, pass789, pass790, pass791, pass792, pass793, pass794, pass795, pass796, pass797, pass798, pass799, pass800, pass801, pass802, pass803, pass804, pass805, pass806, pass807, pass808, pass809, pass810, pass811, pass812, pass813, pass814, pass815, pass816, pass817, pass818, pass819, pass820, pass821, pass822, pass823, pass824, pass825, pass826, pass827, pass828, pass829, pass830, pass831, pass832, pass833, pass834, pass835, pass836, pass837, pass838, pass839, pass840, pass841, pass842, pass843, pass844, pass845, pass846, pass847, pass848, pass849, pass850, pass851, pass852, pass853, pass854, pass855, pass856, pass857, pass858, pass859, pass860, pass861, pass862, pass863, pass864, pass865, pass866, pass867, pass868, pass869, pass870, pass871, pass872, pass873, pass874, pass875, pass876, pass877, pass878, pass879, pass880, pass881, pass882, pass883, pass884, pass885, pass886, pass887, pass888, pass889, pass890, pass891, pass892, pass893, pass894, pass895]

theorem chunk06_keys : chunk06.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk06, List.all_cons, List.all_nil, Bool.true_and, hs768, hs769, hs770, hs771, hs772, hs773, hs774, hs775, hs776, hs777, hs778, hs779, hs780, hs781, hs782, hs783, hs784, hs785, hs786, hs787, hs788, hs789, hs790, hs791, hs792, hs793, hs794, hs795, hs796, hs797, hs798, hs799, hs800, hs801, hs802, hs803, hs804, hs805, hs806, hs807, hs808, hs809, hs810, hs811, hs812, hs813, hs814, hs815, hs816, hs817, hs818, hs819, hs820, hs821, hs822, hs823, hs824, hs825, hs826, hs827, hs828, hs829, hs830, hs831, hs832, hs833, hs834, hs835, hs836, hs837, hs838, hs839, hs840, hs841, hs842, hs843, hs844, hs845, hs846, hs847, hs848, hs849, hs850, hs851, hs852, hs853, hs854, hs855, hs856, hs857, hs858, hs859, hs860, hs861, hs862, hs863, hs864, hs865, hs866, hs867, hs868, hs869, hs870, hs871, hs872, hs873, hs874, hs875, hs876, hs877, hs878, hs879, hs880, hs881, hs882, hs883, hs884, hs885, hs886, hs887, hs888, hs889, hs890, hs891, hs892, hs893, hs894, hs895]

end AllDiagrams.NumericCompact36
