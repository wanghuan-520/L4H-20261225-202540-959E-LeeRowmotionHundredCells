import Area38Feature

import ListCornerPeriodComparison

import MemoKey

namespace AllDiagrams.NumericCompact38

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b4736 : Bucket := ([3989, 390, 1391], [[6, 6, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4736 : b4736.2.all (fun w => decide (numericShortKey w = b4736.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4736 : (mixedCheck b4736 || distinguishes numericPairs b4736) = true := by
  rw [show mixedCheck b4736 = true from (numericMixedCheck_eq b4736).symm.trans (by decide +kernel : numericMixedCheck b4736 = true), Bool.true_or]

private theorem pass4736 : (mixedCheck b4736 || distinguishes numericPairs b4736 || distinguishes area38Feature b4736) = true := by
  rw [baseline4736, Bool.true_or]

def b4737 : Bucket := ([3990, 348, 1142], [[8, 6, 6, 6, 6, 2, 2, 2], [8, 8, 5, 5, 5, 5, 1, 1]])

private theorem hs4737 : b4737.2.all (fun w => decide (numericShortKey w = b4737.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4737 : (mixedCheck b4737 || distinguishes numericPairs b4737) = true := by
  rw [show mixedCheck b4737 = true from (numericMixedCheck_eq b4737).symm.trans (by decide +kernel : numericMixedCheck b4737 = true), Bool.true_or]

private theorem pass4737 : (mixedCheck b4737 || distinguishes numericPairs b4737 || distinguishes area38Feature b4737) = true := by
  rw [baseline4737, Bool.true_or]

def b4738 : Bucket := ([3990, 378, 1333], [[6, 5, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs4738 : b4738.2.all (fun w => decide (numericShortKey w = b4738.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4738 : (mixedCheck b4738 || distinguishes numericPairs b4738) = true := by
  rw [show mixedCheck b4738 = true from (numericMixedCheck_eq b4738).symm.trans (by decide +kernel : numericMixedCheck b4738 = true), Bool.true_or]

private theorem pass4738 : (mixedCheck b4738 || distinguishes numericPairs b4738 || distinguishes area38Feature b4738) = true := by
  rw [baseline4738, Bool.true_or]

def b4739 : Bucket := ([3990, 390, 1360], [[8, 5, 5, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4739 : b4739.2.all (fun w => decide (numericShortKey w = b4739.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4739 : (mixedCheck b4739 || distinguishes numericPairs b4739) = true := by
  rw [show mixedCheck b4739 = true from (numericMixedCheck_eq b4739).symm.trans (by decide +kernel : numericMixedCheck b4739 = true), Bool.true_or]

private theorem pass4739 : (mixedCheck b4739 || distinguishes numericPairs b4739 || distinguishes area38Feature b4739) = true := by
  rw [baseline4739, Bool.true_or]

def b4740 : Bucket := ([3990, 391, 1400], [[9, 9, 6, 6, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4740 : b4740.2.all (fun w => decide (numericShortKey w = b4740.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4740 : (mixedCheck b4740 || distinguishes numericPairs b4740) = true := by
  rw [show mixedCheck b4740 = true from (numericMixedCheck_eq b4740).symm.trans (by decide +kernel : numericMixedCheck b4740 = true), Bool.true_or]

private theorem pass4740 : (mixedCheck b4740 || distinguishes numericPairs b4740 || distinguishes area38Feature b4740) = true := by
  rw [baseline4740, Bool.true_or]

def b4741 : Bucket := ([3990, 395, 1324], [[7, 6, 5, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4741 : b4741.2.all (fun w => decide (numericShortKey w = b4741.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4741 : (mixedCheck b4741 || distinguishes numericPairs b4741) = true := by
  rw [show mixedCheck b4741 = true from (numericMixedCheck_eq b4741).symm.trans (by decide +kernel : numericMixedCheck b4741 = true), Bool.true_or]

private theorem pass4741 : (mixedCheck b4741 || distinguishes numericPairs b4741 || distinguishes area38Feature b4741) = true := by
  rw [baseline4741, Bool.true_or]

def b4742 : Bucket := ([3991, 363, 1212], [[7, 7, 4, 3, 3, 3, 3, 3, 3, 2]])

private theorem hs4742 : b4742.2.all (fun w => decide (numericShortKey w = b4742.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4742 : (mixedCheck b4742 || distinguishes numericPairs b4742) = true := by
  rw [show mixedCheck b4742 = true from (numericMixedCheck_eq b4742).symm.trans (by decide +kernel : numericMixedCheck b4742 = true), Bool.true_or]

private theorem pass4742 : (mixedCheck b4742 || distinguishes numericPairs b4742 || distinguishes area38Feature b4742) = true := by
  rw [baseline4742, Bool.true_or]

def b4743 : Bucket := ([3991, 366, 1270], [[7, 6, 3, 3, 3, 3, 3, 3, 3, 2, 1, 1]])

private theorem hs4743 : b4743.2.all (fun w => decide (numericShortKey w = b4743.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4743 : (mixedCheck b4743 || distinguishes numericPairs b4743) = true := by
  rw [show mixedCheck b4743 = true from (numericMixedCheck_eq b4743).symm.trans (by decide +kernel : numericMixedCheck b4743 = true), Bool.true_or]

private theorem pass4743 : (mixedCheck b4743 || distinguishes numericPairs b4743 || distinguishes area38Feature b4743) = true := by
  rw [baseline4743, Bool.true_or]

def b4744 : Bucket := ([3991, 377, 1306], [[6, 6, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs4744 : b4744.2.all (fun w => decide (numericShortKey w = b4744.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4744 : (mixedCheck b4744 || distinguishes numericPairs b4744) = true := by
  rw [show mixedCheck b4744 = true from (numericMixedCheck_eq b4744).symm.trans (by decide +kernel : numericMixedCheck b4744 = true), Bool.true_or]

private theorem pass4744 : (mixedCheck b4744 || distinguishes numericPairs b4744 || distinguishes area38Feature b4744) = true := by
  rw [baseline4744, Bool.true_or]

def b4745 : Bucket := ([3991, 427, 1635], [[14, 7, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4745 : b4745.2.all (fun w => decide (numericShortKey w = b4745.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4745 : (mixedCheck b4745 || distinguishes numericPairs b4745) = true := by
  rw [show mixedCheck b4745 = true from (numericMixedCheck_eq b4745).symm.trans (by decide +kernel : numericMixedCheck b4745 = true), Bool.true_or]

private theorem pass4745 : (mixedCheck b4745 || distinguishes numericPairs b4745 || distinguishes area38Feature b4745) = true := by
  rw [baseline4745, Bool.true_or]

def b4746 : Bucket := ([3992, 353, 1163], [[6, 6, 5, 4, 4, 3, 3, 3, 3, 1]])

private theorem hs4746 : b4746.2.all (fun w => decide (numericShortKey w = b4746.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4746 : (mixedCheck b4746 || distinguishes numericPairs b4746) = true := by
  rw [show mixedCheck b4746 = true from (numericMixedCheck_eq b4746).symm.trans (by decide +kernel : numericMixedCheck b4746 = true), Bool.true_or]

private theorem pass4746 : (mixedCheck b4746 || distinguishes numericPairs b4746 || distinguishes area38Feature b4746) = true := by
  rw [baseline4746, Bool.true_or]

def b4747 : Bucket := ([3992, 366, 1213], [[6, 5, 5, 4, 4, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs4747 : b4747.2.all (fun w => decide (numericShortKey w = b4747.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4747 : (mixedCheck b4747 || distinguishes numericPairs b4747) = true := by
  rw [show mixedCheck b4747 = true from (numericMixedCheck_eq b4747).symm.trans (by decide +kernel : numericMixedCheck b4747 = true), Bool.true_or]

private theorem pass4747 : (mixedCheck b4747 || distinguishes numericPairs b4747 || distinguishes area38Feature b4747) = true := by
  rw [baseline4747, Bool.true_or]

def b4748 : Bucket := ([3992, 372, 1244], [[6, 6, 6, 4, 4, 2, 2, 2, 2, 2, 2]])

private theorem hs4748 : b4748.2.all (fun w => decide (numericShortKey w = b4748.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4748 : (mixedCheck b4748 || distinguishes numericPairs b4748) = true := by
  rw [show mixedCheck b4748 = true from (numericMixedCheck_eq b4748).symm.trans (by decide +kernel : numericMixedCheck b4748 = true), Bool.true_or]

private theorem pass4748 : (mixedCheck b4748 || distinguishes numericPairs b4748 || distinguishes area38Feature b4748) = true := by
  rw [baseline4748, Bool.true_or]

def b4749 : Bucket := ([3993, 351, 1168], [[7, 7, 6, 6, 5, 4, 1, 1, 1]])

private theorem hs4749 : b4749.2.all (fun w => decide (numericShortKey w = b4749.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4749 : (mixedCheck b4749 || distinguishes numericPairs b4749) = true := by
  rw [show mixedCheck b4749 = true from (numericMixedCheck_eq b4749).symm.trans (by decide +kernel : numericMixedCheck b4749 = true), Bool.true_or]

private theorem pass4749 : (mixedCheck b4749 || distinguishes numericPairs b4749 || distinguishes area38Feature b4749) = true := by
  rw [baseline4749, Bool.true_or]

def b4750 : Bucket := ([3993, 396, 1412], [[8, 4, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4750 : b4750.2.all (fun w => decide (numericShortKey w = b4750.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4750 : (mixedCheck b4750 || distinguishes numericPairs b4750) = true := by
  rw [show mixedCheck b4750 = true from (numericMixedCheck_eq b4750).symm.trans (by decide +kernel : numericMixedCheck b4750 = true), Bool.true_or]

private theorem pass4750 : (mixedCheck b4750 || distinguishes numericPairs b4750 || distinguishes area38Feature b4750) = true := by
  rw [baseline4750, Bool.true_or]

def b4751 : Bucket := ([3995, 362, 1205], [[6, 5, 4, 4, 3, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs4751 : b4751.2.all (fun w => decide (numericShortKey w = b4751.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4751 : (mixedCheck b4751 || distinguishes numericPairs b4751) = true := by
  rw [show mixedCheck b4751 = true from (numericMixedCheck_eq b4751).symm.trans (by decide +kernel : numericMixedCheck b4751 = true), Bool.true_or]

private theorem pass4751 : (mixedCheck b4751 || distinguishes numericPairs b4751 || distinguishes area38Feature b4751) = true := by
  rw [baseline4751, Bool.true_or]

def b4752 : Bucket := ([3995, 371, 1285], [[7, 6, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2]])

private theorem hs4752 : b4752.2.all (fun w => decide (numericShortKey w = b4752.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4752 : (mixedCheck b4752 || distinguishes numericPairs b4752) = true := by
  rw [show mixedCheck b4752 = true from (numericMixedCheck_eq b4752).symm.trans (by decide +kernel : numericMixedCheck b4752 = true), Bool.true_or]

private theorem pass4752 : (mixedCheck b4752 || distinguishes numericPairs b4752 || distinguishes area38Feature b4752) = true := by
  rw [baseline4752, Bool.true_or]

def b4753 : Bucket := ([3995, 409, 1456], [[9, 7, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4753 : b4753.2.all (fun w => decide (numericShortKey w = b4753.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4753 : (mixedCheck b4753 || distinguishes numericPairs b4753) = true := by
  rw [show mixedCheck b4753 = true from (numericMixedCheck_eq b4753).symm.trans (by decide +kernel : numericMixedCheck b4753 = true), Bool.true_or]

private theorem pass4753 : (mixedCheck b4753 || distinguishes numericPairs b4753 || distinguishes area38Feature b4753) = true := by
  rw [baseline4753, Bool.true_or]

def b4754 : Bucket := ([3995, 410, 1418], [[10, 10, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4754 : b4754.2.all (fun w => decide (numericShortKey w = b4754.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4754 : (mixedCheck b4754 || distinguishes numericPairs b4754) = true := by
  rw [show mixedCheck b4754 = true from (numericMixedCheck_eq b4754).symm.trans (by decide +kernel : numericMixedCheck b4754 = true), Bool.true_or]

private theorem pass4754 : (mixedCheck b4754 || distinguishes numericPairs b4754 || distinguishes area38Feature b4754) = true := by
  rw [baseline4754, Bool.true_or]

def b4755 : Bucket := ([3995, 411, 1434], [[10, 8, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4755 : b4755.2.all (fun w => decide (numericShortKey w = b4755.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4755 : (mixedCheck b4755 || distinguishes numericPairs b4755) = true := by
  rw [show mixedCheck b4755 = true from (numericMixedCheck_eq b4755).symm.trans (by decide +kernel : numericMixedCheck b4755 = true), Bool.true_or]

private theorem pass4755 : (mixedCheck b4755 || distinguishes numericPairs b4755 || distinguishes area38Feature b4755) = true := by
  rw [baseline4755, Bool.true_or]

def b4756 : Bucket := ([3996, 350, 1159], [[6, 6, 5, 5, 4, 4, 4, 2, 1, 1]])

private theorem hs4756 : b4756.2.all (fun w => decide (numericShortKey w = b4756.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4756 : (mixedCheck b4756 || distinguishes numericPairs b4756) = true := by
  rw [show mixedCheck b4756 = true from (numericMixedCheck_eq b4756).symm.trans (by decide +kernel : numericMixedCheck b4756 = true), Bool.true_or]

private theorem pass4756 : (mixedCheck b4756 || distinguishes numericPairs b4756 || distinguishes area38Feature b4756) = true := by
  rw [baseline4756, Bool.true_or]

def b4757 : Bucket := ([3996, 373, 1316], [[9, 4, 4, 4, 4, 4, 3, 2, 2, 2]])

private theorem hs4757 : b4757.2.all (fun w => decide (numericShortKey w = b4757.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4757 : (mixedCheck b4757 || distinguishes numericPairs b4757) = true := by
  rw [show mixedCheck b4757 = true from (numericMixedCheck_eq b4757).symm.trans (by decide +kernel : numericMixedCheck b4757 = true), Bool.true_or]

private theorem pass4757 : (mixedCheck b4757 || distinguishes numericPairs b4757 || distinguishes area38Feature b4757) = true := by
  rw [baseline4757, Bool.true_or]

def b4758 : Bucket := ([3996, 376, 1334], [[9, 4, 3, 3, 3, 3, 3, 3, 2, 2, 2, 1]])

private theorem hs4758 : b4758.2.all (fun w => decide (numericShortKey w = b4758.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4758 : (mixedCheck b4758 || distinguishes numericPairs b4758) = true := by
  rw [show mixedCheck b4758 = true from (numericMixedCheck_eq b4758).symm.trans (by decide +kernel : numericMixedCheck b4758 = true), Bool.true_or]

private theorem pass4758 : (mixedCheck b4758 || distinguishes numericPairs b4758 || distinguishes area38Feature b4758) = true := by
  rw [baseline4758, Bool.true_or]

def b4759 : Bucket := ([3996, 409, 1494], [[11, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4759 : b4759.2.all (fun w => decide (numericShortKey w = b4759.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4759 : (mixedCheck b4759 || distinguishes numericPairs b4759) = true := by
  rw [show mixedCheck b4759 = true from (numericMixedCheck_eq b4759).symm.trans (by decide +kernel : numericMixedCheck b4759 = true), Bool.true_or]

private theorem pass4759 : (mixedCheck b4759 || distinguishes numericPairs b4759 || distinguishes area38Feature b4759) = true := by
  rw [baseline4759, Bool.true_or]

def b4760 : Bucket := ([3997, 349, 1156], [[7, 6, 6, 6, 6, 3, 1, 1, 1, 1]])

private theorem hs4760 : b4760.2.all (fun w => decide (numericShortKey w = b4760.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4760 : (mixedCheck b4760 || distinguishes numericPairs b4760) = true := by
  rw [show mixedCheck b4760 = true from (numericMixedCheck_eq b4760).symm.trans (by decide +kernel : numericMixedCheck b4760 = true), Bool.true_or]

private theorem pass4760 : (mixedCheck b4760 || distinguishes numericPairs b4760 || distinguishes area38Feature b4760) = true := by
  rw [baseline4760, Bool.true_or]

def b4761 : Bucket := ([3997, 356, 1180], [[6, 6, 5, 5, 5, 4, 2, 2, 2, 1]])

private theorem hs4761 : b4761.2.all (fun w => decide (numericShortKey w = b4761.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4761 : (mixedCheck b4761 || distinguishes numericPairs b4761) = true := by
  rw [show mixedCheck b4761 = true from (numericMixedCheck_eq b4761).symm.trans (by decide +kernel : numericMixedCheck b4761 = true), Bool.true_or]

private theorem pass4761 : (mixedCheck b4761 || distinguishes numericPairs b4761 || distinguishes area38Feature b4761) = true := by
  rw [baseline4761, Bool.true_or]

def b4762 : Bucket := ([3997, 367, 1273], [[7, 4, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs4762 : b4762.2.all (fun w => decide (numericShortKey w = b4762.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4762 : (mixedCheck b4762 || distinguishes numericPairs b4762) = true := by
  rw [show mixedCheck b4762 = true from (numericMixedCheck_eq b4762).symm.trans (by decide +kernel : numericMixedCheck b4762 = true), Bool.true_or]

private theorem pass4762 : (mixedCheck b4762 || distinguishes numericPairs b4762 || distinguishes area38Feature b4762) = true := by
  rw [baseline4762, Bool.true_or]

def b4763 : Bucket := ([3998, 406, 1419], [[11, 11, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4763 : b4763.2.all (fun w => decide (numericShortKey w = b4763.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4763 : (mixedCheck b4763 || distinguishes numericPairs b4763) = true := by
  rw [show mixedCheck b4763 = true from (numericMixedCheck_eq b4763).symm.trans (by decide +kernel : numericMixedCheck b4763 = true), Bool.true_or]

private theorem pass4763 : (mixedCheck b4763 || distinguishes numericPairs b4763 || distinguishes area38Feature b4763) = true := by
  rw [baseline4763, Bool.true_or]

def b4764 : Bucket := ([3999, 352, 1165], [[6, 5, 4, 4, 4, 4, 3, 3, 2, 2, 1]])

private theorem hs4764 : b4764.2.all (fun w => decide (numericShortKey w = b4764.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4764 : (mixedCheck b4764 || distinguishes numericPairs b4764) = true := by
  rw [show mixedCheck b4764 = true from (numericMixedCheck_eq b4764).symm.trans (by decide +kernel : numericMixedCheck b4764 = true), Bool.true_or]

private theorem pass4764 : (mixedCheck b4764 || distinguishes numericPairs b4764 || distinguishes area38Feature b4764) = true := by
  rw [baseline4764, Bool.true_or]

def b4765 : Bucket := ([3999, 360, 1206], [[6, 5, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs4765 : b4765.2.all (fun w => decide (numericShortKey w = b4765.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4765 : (mixedCheck b4765 || distinguishes numericPairs b4765) = true := by
  rw [show mixedCheck b4765 = true from (numericMixedCheck_eq b4765).symm.trans (by decide +kernel : numericMixedCheck b4765 = true), Bool.true_or]

private theorem pass4765 : (mixedCheck b4765 || distinguishes numericPairs b4765 || distinguishes area38Feature b4765) = true := by
  rw [baseline4765, Bool.true_or]

def b4766 : Bucket := ([3999, 402, 1381], [[8, 7, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4766 : b4766.2.all (fun w => decide (numericShortKey w = b4766.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4766 : (mixedCheck b4766 || distinguishes numericPairs b4766) = true := by
  rw [show mixedCheck b4766 = true from (numericMixedCheck_eq b4766).symm.trans (by decide +kernel : numericMixedCheck b4766 = true), Bool.true_or]

private theorem pass4766 : (mixedCheck b4766 || distinguishes numericPairs b4766 || distinguishes area38Feature b4766) = true := by
  rw [baseline4766, Bool.true_or]

def b4767 : Bucket := ([4000, 365, 1255], [[7, 4, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2]])

private theorem hs4767 : b4767.2.all (fun w => decide (numericShortKey w = b4767.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4767 : (mixedCheck b4767 || distinguishes numericPairs b4767) = true := by
  rw [show mixedCheck b4767 = true from (numericMixedCheck_eq b4767).symm.trans (by decide +kernel : numericMixedCheck b4767 = true), Bool.true_or]

private theorem pass4767 : (mixedCheck b4767 || distinguishes numericPairs b4767 || distinguishes area38Feature b4767) = true := by
  rw [baseline4767, Bool.true_or]

def b4768 : Bucket := ([4000, 384, 1322], [[6, 6, 6, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs4768 : b4768.2.all (fun w => decide (numericShortKey w = b4768.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4768 : (mixedCheck b4768 || distinguishes numericPairs b4768) = true := by
  rw [show mixedCheck b4768 = true from (numericMixedCheck_eq b4768).symm.trans (by decide +kernel : numericMixedCheck b4768 = true), Bool.true_or]

private theorem pass4768 : (mixedCheck b4768 || distinguishes numericPairs b4768 || distinguishes area38Feature b4768) = true := by
  rw [baseline4768, Bool.true_or]

def b4769 : Bucket := ([4000, 392, 1396], [[8, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4769 : b4769.2.all (fun w => decide (numericShortKey w = b4769.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4769 : (mixedCheck b4769 || distinguishes numericPairs b4769) = true := by
  rw [show mixedCheck b4769 = true from (numericMixedCheck_eq b4769).symm.trans (by decide +kernel : numericMixedCheck b4769 = true), Bool.true_or]

private theorem pass4769 : (mixedCheck b4769 || distinguishes numericPairs b4769 || distinguishes area38Feature b4769) = true := by
  rw [baseline4769, Bool.true_or]

def b4770 : Bucket := ([4001, 357, 1199], [[6, 6, 4, 4, 3, 3, 3, 3, 3, 2, 1]])

private theorem hs4770 : b4770.2.all (fun w => decide (numericShortKey w = b4770.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4770 : (mixedCheck b4770 || distinguishes numericPairs b4770) = true := by
  rw [show mixedCheck b4770 = true from (numericMixedCheck_eq b4770).symm.trans (by decide +kernel : numericMixedCheck b4770 = true), Bool.true_or]

private theorem pass4770 : (mixedCheck b4770 || distinguishes numericPairs b4770 || distinguishes area38Feature b4770) = true := by
  rw [baseline4770, Bool.true_or]

def b4771 : Bucket := ([4001, 421, 1529], [[14, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4771 : b4771.2.all (fun w => decide (numericShortKey w = b4771.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4771 : (mixedCheck b4771 || distinguishes numericPairs b4771) = true := by
  rw [show mixedCheck b4771 = true from (numericMixedCheck_eq b4771).symm.trans (by decide +kernel : numericMixedCheck b4771 = true), Bool.true_or]

private theorem pass4771 : (mixedCheck b4771 || distinguishes numericPairs b4771 || distinguishes area38Feature b4771) = true := by
  rw [baseline4771, Bool.true_or]

def b4772 : Bucket := ([4002, 360, 1187], [[6, 5, 5, 4, 4, 4, 2, 2, 2, 2, 2]])

private theorem hs4772 : b4772.2.all (fun w => decide (numericShortKey w = b4772.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4772 : (mixedCheck b4772 || distinguishes numericPairs b4772) = true := by
  rw [show mixedCheck b4772 = true from (numericMixedCheck_eq b4772).symm.trans (by decide +kernel : numericMixedCheck b4772 = true), Bool.true_or]

private theorem pass4772 : (mixedCheck b4772 || distinguishes numericPairs b4772 || distinguishes area38Feature b4772) = true := by
  rw [baseline4772, Bool.true_or]

def b4773 : Bucket := ([4003, 423, 1531], [[15, 6, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4773 : b4773.2.all (fun w => decide (numericShortKey w = b4773.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4773 : (mixedCheck b4773 || distinguishes numericPairs b4773) = true := by
  rw [show mixedCheck b4773 = true from (numericMixedCheck_eq b4773).symm.trans (by decide +kernel : numericMixedCheck b4773 = true), Bool.true_or]

private theorem pass4773 : (mixedCheck b4773 || distinguishes numericPairs b4773 || distinguishes area38Feature b4773) = true := by
  rw [baseline4773, Bool.true_or]

def b4774 : Bucket := ([4004, 417, 1546], [[11, 5, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4774 : b4774.2.all (fun w => decide (numericShortKey w = b4774.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4774 : (mixedCheck b4774 || distinguishes numericPairs b4774) = true := by
  rw [show mixedCheck b4774 = true from (numericMixedCheck_eq b4774).symm.trans (by decide +kernel : numericMixedCheck b4774 = true), Bool.true_or]

private theorem pass4774 : (mixedCheck b4774 || distinguishes numericPairs b4774 || distinguishes area38Feature b4774) = true := by
  rw [baseline4774, Bool.true_or]

def b4775 : Bucket := ([4005, 374, 1317], [[8, 4, 4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs4775 : b4775.2.all (fun w => decide (numericShortKey w = b4775.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4775 : (mixedCheck b4775 || distinguishes numericPairs b4775) = true := by
  rw [show mixedCheck b4775 = true from (numericMixedCheck_eq b4775).symm.trans (by decide +kernel : numericMixedCheck b4775 = true), Bool.true_or]

private theorem pass4775 : (mixedCheck b4775 || distinguishes numericPairs b4775 || distinguishes area38Feature b4775) = true := by
  rw [baseline4775, Bool.true_or]

def b4776 : Bucket := ([4005, 387, 1366], [[7, 4, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4776 : b4776.2.all (fun w => decide (numericShortKey w = b4776.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4776 : (mixedCheck b4776 || distinguishes numericPairs b4776) = true := by
  rw [show mixedCheck b4776 = true from (numericMixedCheck_eq b4776).symm.trans (by decide +kernel : numericMixedCheck b4776 = true), Bool.true_or]

private theorem pass4776 : (mixedCheck b4776 || distinguishes numericPairs b4776 || distinguishes area38Feature b4776) = true := by
  rw [baseline4776, Bool.true_or]

def b4777 : Bucket := ([4005, 396, 1370], [[8, 8, 8, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4777 : b4777.2.all (fun w => decide (numericShortKey w = b4777.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4777 : (mixedCheck b4777 || distinguishes numericPairs b4777) = true := by
  rw [show mixedCheck b4777 = true from (numericMixedCheck_eq b4777).symm.trans (by decide +kernel : numericMixedCheck b4777 = true), Bool.true_or]

private theorem pass4777 : (mixedCheck b4777 || distinguishes numericPairs b4777 || distinguishes area38Feature b4777) = true := by
  rw [baseline4777, Bool.true_or]

def b4778 : Bucket := ([4005, 396, 1395], [[8, 8, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs4778 : b4778.2.all (fun w => decide (numericShortKey w = b4778.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4778 : (mixedCheck b4778 || distinguishes numericPairs b4778) = true := by
  rw [show mixedCheck b4778 = true from (numericMixedCheck_eq b4778).symm.trans (by decide +kernel : numericMixedCheck b4778 = true), Bool.true_or]

private theorem pass4778 : (mixedCheck b4778 || distinguishes numericPairs b4778 || distinguishes area38Feature b4778) = true := by
  rw [baseline4778, Bool.true_or]

def b4779 : Bucket := ([4005, 397, 1378], [[9, 8, 8, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4779 : b4779.2.all (fun w => decide (numericShortKey w = b4779.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4779 : (mixedCheck b4779 || distinguishes numericPairs b4779) = true := by
  rw [show mixedCheck b4779 = true from (numericMixedCheck_eq b4779).symm.trans (by decide +kernel : numericMixedCheck b4779 = true), Bool.true_or]

private theorem pass4779 : (mixedCheck b4779 || distinguishes numericPairs b4779 || distinguishes area38Feature b4779) = true := by
  rw [baseline4779, Bool.true_or]

def b4780 : Bucket := ([4005, 409, 1432], [[9, 8, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4780 : b4780.2.all (fun w => decide (numericShortKey w = b4780.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4780 : (mixedCheck b4780 || distinguishes numericPairs b4780) = true := by
  rw [show mixedCheck b4780 = true from (numericMixedCheck_eq b4780).symm.trans (by decide +kernel : numericMixedCheck b4780 = true), Bool.true_or]

private theorem pass4780 : (mixedCheck b4780 || distinguishes numericPairs b4780 || distinguishes area38Feature b4780) = true := by
  rw [baseline4780, Bool.true_or]

def b4781 : Bucket := ([4006, 427, 1640], [[14, 6, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4781 : b4781.2.all (fun w => decide (numericShortKey w = b4781.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4781 : (mixedCheck b4781 || distinguishes numericPairs b4781) = true := by
  rw [show mixedCheck b4781 = true from (numericMixedCheck_eq b4781).symm.trans (by decide +kernel : numericMixedCheck b4781 = true), Bool.true_or]

private theorem pass4781 : (mixedCheck b4781 || distinguishes numericPairs b4781 || distinguishes area38Feature b4781) = true := by
  rw [baseline4781, Bool.true_or]

def b4782 : Bucket := ([4007, 397, 1408], [[8, 4, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4782 : b4782.2.all (fun w => decide (numericShortKey w = b4782.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4782 : (mixedCheck b4782 || distinguishes numericPairs b4782) = true := by
  rw [show mixedCheck b4782 = true from (numericMixedCheck_eq b4782).symm.trans (by decide +kernel : numericMixedCheck b4782 = true), Bool.true_or]

private theorem pass4782 : (mixedCheck b4782 || distinguishes numericPairs b4782 || distinguishes area38Feature b4782) = true := by
  rw [baseline4782, Bool.true_or]

def b4783 : Bucket := ([4007, 398, 1361], [[7, 6, 6, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4783 : b4783.2.all (fun w => decide (numericShortKey w = b4783.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4783 : (mixedCheck b4783 || distinguishes numericPairs b4783) = true := by
  rw [show mixedCheck b4783 = true from (numericMixedCheck_eq b4783).symm.trans (by decide +kernel : numericMixedCheck b4783 = true), Bool.true_or]

private theorem pass4783 : (mixedCheck b4783 || distinguishes numericPairs b4783 || distinguishes area38Feature b4783) = true := by
  rw [baseline4783, Bool.true_or]

def b4784 : Bucket := ([4008, 390, 1386], [[9, 9, 8, 4, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4784 : b4784.2.all (fun w => decide (numericShortKey w = b4784.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4784 : (mixedCheck b4784 || distinguishes numericPairs b4784) = true := by
  rw [show mixedCheck b4784 = true from (numericMixedCheck_eq b4784).symm.trans (by decide +kernel : numericMixedCheck b4784 = true), Bool.true_or]

private theorem pass4784 : (mixedCheck b4784 || distinguishes numericPairs b4784 || distinguishes area38Feature b4784) = true := by
  rw [baseline4784, Bool.true_or]

def b4785 : Bucket := ([4010, 368, 1288], [[7, 4, 4, 4, 4, 4, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs4785 : b4785.2.all (fun w => decide (numericShortKey w = b4785.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4785 : (mixedCheck b4785 || distinguishes numericPairs b4785) = true := by
  rw [show mixedCheck b4785 = true from (numericMixedCheck_eq b4785).symm.trans (by decide +kernel : numericMixedCheck b4785 = true), Bool.true_or]

private theorem pass4785 : (mixedCheck b4785 || distinguishes numericPairs b4785 || distinguishes area38Feature b4785) = true := by
  rw [baseline4785, Bool.true_or]

def b4786 : Bucket := ([4011, 346, 1157], [[8, 5, 5, 5, 5, 5, 3, 1, 1]])

private theorem hs4786 : b4786.2.all (fun w => decide (numericShortKey w = b4786.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4786 : (mixedCheck b4786 || distinguishes numericPairs b4786) = true := by
  rw [show mixedCheck b4786 = true from (numericMixedCheck_eq b4786).symm.trans (by decide +kernel : numericMixedCheck b4786 = true), Bool.true_or]

private theorem pass4786 : (mixedCheck b4786 || distinguishes numericPairs b4786 || distinguishes area38Feature b4786) = true := by
  rw [baseline4786, Bool.true_or]

def b4787 : Bucket := ([4011, 369, 1299], [[9, 4, 4, 4, 4, 4, 3, 3, 2, 1]])

private theorem hs4787 : b4787.2.all (fun w => decide (numericShortKey w = b4787.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4787 : (mixedCheck b4787 || distinguishes numericPairs b4787) = true := by
  rw [show mixedCheck b4787 = true from (numericMixedCheck_eq b4787).symm.trans (by decide +kernel : numericMixedCheck b4787 = true), Bool.true_or]

private theorem pass4787 : (mixedCheck b4787 || distinguishes numericPairs b4787 || distinguishes area38Feature b4787) = true := by
  rw [baseline4787, Bool.true_or]

def b4788 : Bucket := ([4011, 387, 1348], [[7, 7, 5, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4788 : b4788.2.all (fun w => decide (numericShortKey w = b4788.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4788 : (mixedCheck b4788 || distinguishes numericPairs b4788) = true := by
  rw [show mixedCheck b4788 = true from (numericMixedCheck_eq b4788).symm.trans (by decide +kernel : numericMixedCheck b4788 = true), Bool.true_or]

private theorem pass4788 : (mixedCheck b4788 || distinguishes numericPairs b4788 || distinguishes area38Feature b4788) = true := by
  rw [baseline4788, Bool.true_or]

def b4789 : Bucket := ([4011, 394, 1393], [[8, 4, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4789 : b4789.2.all (fun w => decide (numericShortKey w = b4789.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4789 : (mixedCheck b4789 || distinguishes numericPairs b4789) = true := by
  rw [show mixedCheck b4789 = true from (numericMixedCheck_eq b4789).symm.trans (by decide +kernel : numericMixedCheck b4789 = true), Bool.true_or]

private theorem pass4789 : (mixedCheck b4789 || distinguishes numericPairs b4789 || distinguishes area38Feature b4789) = true := by
  rw [baseline4789, Bool.true_or]

def b4790 : Bucket := ([4013, 370, 1274], [[6, 4, 4, 4, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs4790 : b4790.2.all (fun w => decide (numericShortKey w = b4790.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4790 : (mixedCheck b4790 || distinguishes numericPairs b4790) = true := by
  rw [show mixedCheck b4790 = true from (numericMixedCheck_eq b4790).symm.trans (by decide +kernel : numericMixedCheck b4790 = true), Bool.true_or]

private theorem pass4790 : (mixedCheck b4790 || distinguishes numericPairs b4790 || distinguishes area38Feature b4790) = true := by
  rw [baseline4790, Bool.true_or]

def b4791 : Bucket := ([4013, 376, 1318], [[6, 4, 4, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs4791 : b4791.2.all (fun w => decide (numericShortKey w = b4791.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4791 : (mixedCheck b4791 || distinguishes numericPairs b4791) = true := by
  rw [show mixedCheck b4791 = true from (numericMixedCheck_eq b4791).symm.trans (by decide +kernel : numericMixedCheck b4791 = true), Bool.true_or]

private theorem pass4791 : (mixedCheck b4791 || distinguishes numericPairs b4791 || distinguishes area38Feature b4791) = true := by
  rw [baseline4791, Bool.true_or]

def b4792 : Bucket := ([4013, 380, 1305], [[6, 6, 5, 5, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs4792 : b4792.2.all (fun w => decide (numericShortKey w = b4792.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4792 : (mixedCheck b4792 || distinguishes numericPairs b4792) = true := by
  rw [show mixedCheck b4792 = true from (numericMixedCheck_eq b4792).symm.trans (by decide +kernel : numericMixedCheck b4792 = true), Bool.true_or]

private theorem pass4792 : (mixedCheck b4792 || distinguishes numericPairs b4792 || distinguishes area38Feature b4792) = true := by
  rw [baseline4792, Bool.true_or]

def b4793 : Bucket := ([4014, 348, 1161], [[7, 5, 4, 3, 3, 3, 3, 3, 3, 3, 1]])

private theorem hs4793 : b4793.2.all (fun w => decide (numericShortKey w = b4793.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4793 : (mixedCheck b4793 || distinguishes numericPairs b4793) = true := by
  rw [show mixedCheck b4793 = true from (numericMixedCheck_eq b4793).symm.trans (by decide +kernel : numericMixedCheck b4793 = true), Bool.true_or]

private theorem pass4793 : (mixedCheck b4793 || distinguishes numericPairs b4793 || distinguishes area38Feature b4793) = true := by
  rw [baseline4793, Bool.true_or]

def b4794 : Bucket := ([4014, 395, 1358], [[8, 5, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4794 : b4794.2.all (fun w => decide (numericShortKey w = b4794.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4794 : (mixedCheck b4794 || distinguishes numericPairs b4794) = true := by
  rw [show mixedCheck b4794 = true from (numericMixedCheck_eq b4794).symm.trans (by decide +kernel : numericMixedCheck b4794 = true), Bool.true_or]

private theorem pass4794 : (mixedCheck b4794 || distinguishes numericPairs b4794 || distinguishes area38Feature b4794) = true := by
  rw [baseline4794, Bool.true_or]

def b4795 : Bucket := ([4015, 349, 1140], [[7, 7, 6, 5, 5, 4, 3, 1]])

private theorem hs4795 : b4795.2.all (fun w => decide (numericShortKey w = b4795.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4795 : (mixedCheck b4795 || distinguishes numericPairs b4795) = true := by
  rw [show mixedCheck b4795 = true from (numericMixedCheck_eq b4795).symm.trans (by decide +kernel : numericMixedCheck b4795 = true), Bool.true_or]

private theorem pass4795 : (mixedCheck b4795 || distinguishes numericPairs b4795 || distinguishes area38Feature b4795) = true := by
  rw [baseline4795, Bool.true_or]

def b4796 : Bucket := ([4015, 378, 1302], [[9, 9, 9, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs4796 : b4796.2.all (fun w => decide (numericShortKey w = b4796.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4796 : (mixedCheck b4796 || distinguishes numericPairs b4796) = true := by
  rw [show mixedCheck b4796 = true from (numericMixedCheck_eq b4796).symm.trans (by decide +kernel : numericMixedCheck b4796 = true), Bool.true_or]

private theorem pass4796 : (mixedCheck b4796 || distinguishes numericPairs b4796 || distinguishes area38Feature b4796) = true := by
  rw [baseline4796, Bool.true_or]

def b4797 : Bucket := ([4016, 361, 1200], [[6, 6, 5, 5, 4, 4, 2, 2, 2, 2]])

private theorem hs4797 : b4797.2.all (fun w => decide (numericShortKey w = b4797.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4797 : (mixedCheck b4797 || distinguishes numericPairs b4797) = true := by
  rw [show mixedCheck b4797 = true from (numericMixedCheck_eq b4797).symm.trans (by decide +kernel : numericMixedCheck b4797 = true), Bool.true_or]

private theorem pass4797 : (mixedCheck b4797 || distinguishes numericPairs b4797 || distinguishes area38Feature b4797) = true := by
  rw [baseline4797, Bool.true_or]

def b4798 : Bucket := ([4016, 366, 1230], [[6, 5, 5, 5, 5, 4, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs4798 : b4798.2.all (fun w => decide (numericShortKey w = b4798.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4798 : (mixedCheck b4798 || distinguishes numericPairs b4798) = true := by
  rw [show mixedCheck b4798 = true from (numericMixedCheck_eq b4798).symm.trans (by decide +kernel : numericMixedCheck b4798 = true), Bool.true_or]

private theorem pass4798 : (mixedCheck b4798 || distinguishes numericPairs b4798 || distinguishes area38Feature b4798) = true := by
  rw [baseline4798, Bool.true_or]

def b4799 : Bucket := ([4016, 381, 1358], [[6, 6, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs4799 : b4799.2.all (fun w => decide (numericShortKey w = b4799.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4799 : (mixedCheck b4799 || distinguishes numericPairs b4799) = true := by
  rw [show mixedCheck b4799 = true from (numericMixedCheck_eq b4799).symm.trans (by decide +kernel : numericMixedCheck b4799 = true), Bool.true_or]

private theorem pass4799 : (mixedCheck b4799 || distinguishes numericPairs b4799 || distinguishes area38Feature b4799) = true := by
  rw [baseline4799, Bool.true_or]

def b4800 : Bucket := ([4016, 404, 1484], [[10, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4800 : b4800.2.all (fun w => decide (numericShortKey w = b4800.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4800 : (mixedCheck b4800 || distinguishes numericPairs b4800) = true := by
  rw [show mixedCheck b4800 = true from (numericMixedCheck_eq b4800).symm.trans (by decide +kernel : numericMixedCheck b4800 = true), Bool.true_or]

private theorem pass4800 : (mixedCheck b4800 || distinguishes numericPairs b4800 || distinguishes area38Feature b4800) = true := by
  rw [baseline4800, Bool.true_or]

def b4801 : Bucket := ([4017, 358, 1209], [[6, 6, 5, 5, 5, 4, 3, 1, 1, 1, 1]])

private theorem hs4801 : b4801.2.all (fun w => decide (numericShortKey w = b4801.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4801 : (mixedCheck b4801 || distinguishes numericPairs b4801) = true := by
  rw [show mixedCheck b4801 = true from (numericMixedCheck_eq b4801).symm.trans (by decide +kernel : numericMixedCheck b4801 = true), Bool.true_or]

private theorem pass4801 : (mixedCheck b4801 || distinguishes numericPairs b4801 || distinguishes area38Feature b4801) = true := by
  rw [baseline4801, Bool.true_or]

def b4802 : Bucket := ([4017, 384, 1344], [[7, 7, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs4802 : b4802.2.all (fun w => decide (numericShortKey w = b4802.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4802 : (mixedCheck b4802 || distinguishes numericPairs b4802) = true := by
  rw [show mixedCheck b4802 = true from (numericMixedCheck_eq b4802).symm.trans (by decide +kernel : numericMixedCheck b4802 = true), Bool.true_or]

private theorem pass4802 : (mixedCheck b4802 || distinguishes numericPairs b4802 || distinguishes area38Feature b4802) = true := by
  rw [baseline4802, Bool.true_or]

def b4803 : Bucket := ([4018, 349, 1165], [[7, 6, 6, 5, 5, 5, 1, 1, 1, 1]])

private theorem hs4803 : b4803.2.all (fun w => decide (numericShortKey w = b4803.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4803 : (mixedCheck b4803 || distinguishes numericPairs b4803) = true := by
  rw [show mixedCheck b4803 = true from (numericMixedCheck_eq b4803).symm.trans (by decide +kernel : numericMixedCheck b4803 = true), Bool.true_or]

private theorem pass4803 : (mixedCheck b4803 || distinguishes numericPairs b4803 || distinguishes area38Feature b4803) = true := by
  rw [baseline4803, Bool.true_or]

def b4804 : Bucket := ([4018, 372, 1319], [[8, 4, 3, 3, 3, 3, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs4804 : b4804.2.all (fun w => decide (numericShortKey w = b4804.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4804 : (mixedCheck b4804 || distinguishes numericPairs b4804) = true := by
  rw [show mixedCheck b4804 = true from (numericMixedCheck_eq b4804).symm.trans (by decide +kernel : numericMixedCheck b4804 = true), Bool.true_or]

private theorem pass4804 : (mixedCheck b4804 || distinguishes numericPairs b4804 || distinguishes area38Feature b4804) = true := by
  rw [baseline4804, Bool.true_or]

def b4805 : Bucket := ([4018, 384, 1340], [[7, 4, 4, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4805 : b4805.2.all (fun w => decide (numericShortKey w = b4805.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4805 : (mixedCheck b4805 || distinguishes numericPairs b4805) = true := by
  rw [show mixedCheck b4805 = true from (numericMixedCheck_eq b4805).symm.trans (by decide +kernel : numericMixedCheck b4805 = true), Bool.true_or]

private theorem pass4805 : (mixedCheck b4805 || distinguishes numericPairs b4805 || distinguishes area38Feature b4805) = true := by
  rw [baseline4805, Bool.true_or]

def b4806 : Bucket := ([4018, 415, 1494], [[11, 6, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4806 : b4806.2.all (fun w => decide (numericShortKey w = b4806.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4806 : (mixedCheck b4806 || distinguishes numericPairs b4806) = true := by
  rw [show mixedCheck b4806 = true from (numericMixedCheck_eq b4806).symm.trans (by decide +kernel : numericMixedCheck b4806 = true), Bool.true_or]

private theorem pass4806 : (mixedCheck b4806 || distinguishes numericPairs b4806 || distinguishes area38Feature b4806) = true := by
  rw [baseline4806, Bool.true_or]

def b4807 : Bucket := ([4018, 424, 1630], [[12, 7, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4807 : b4807.2.all (fun w => decide (numericShortKey w = b4807.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4807 : (mixedCheck b4807 || distinguishes numericPairs b4807) = true := by
  rw [show mixedCheck b4807 = true from (numericMixedCheck_eq b4807).symm.trans (by decide +kernel : numericMixedCheck b4807 = true), Bool.true_or]

private theorem pass4807 : (mixedCheck b4807 || distinguishes numericPairs b4807 || distinguishes area38Feature b4807) = true := by
  rw [baseline4807, Bool.true_or]

def b4808 : Bucket := ([4020, 354, 1182], [[7, 7, 7, 6, 5, 3, 1, 1, 1]])

private theorem hs4808 : b4808.2.all (fun w => decide (numericShortKey w = b4808.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4808 : (mixedCheck b4808 || distinguishes numericPairs b4808) = true := by
  rw [show mixedCheck b4808 = true from (numericMixedCheck_eq b4808).symm.trans (by decide +kernel : numericMixedCheck b4808 = true), Bool.true_or]

private theorem pass4808 : (mixedCheck b4808 || distinguishes numericPairs b4808 || distinguishes area38Feature b4808) = true := by
  rw [baseline4808, Bool.true_or]

def b4809 : Bucket := ([4020, 356, 1195], [[8, 8, 8, 7, 2, 2, 1, 1, 1]])

private theorem hs4809 : b4809.2.all (fun w => decide (numericShortKey w = b4809.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4809 : (mixedCheck b4809 || distinguishes numericPairs b4809) = true := by
  rw [show mixedCheck b4809 = true from (numericMixedCheck_eq b4809).symm.trans (by decide +kernel : numericMixedCheck b4809 = true), Bool.true_or]

private theorem pass4809 : (mixedCheck b4809 || distinguishes numericPairs b4809 || distinguishes area38Feature b4809) = true := by
  rw [baseline4809, Bool.true_or]

def b4810 : Bucket := ([4020, 393, 1410], [[8, 5, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4810 : b4810.2.all (fun w => decide (numericShortKey w = b4810.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4810 : (mixedCheck b4810 || distinguishes numericPairs b4810) = true := by
  rw [show mixedCheck b4810 = true from (numericMixedCheck_eq b4810).symm.trans (by decide +kernel : numericMixedCheck b4810 = true), Bool.true_or]

private theorem pass4810 : (mixedCheck b4810 || distinguishes numericPairs b4810 || distinguishes area38Feature b4810) = true := by
  rw [baseline4810, Bool.true_or]

def b4811 : Bucket := ([4021, 352, 1169], [[6, 6, 5, 4, 4, 4, 4, 2, 2, 1]])

private theorem hs4811 : b4811.2.all (fun w => decide (numericShortKey w = b4811.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4811 : (mixedCheck b4811 || distinguishes numericPairs b4811) = true := by
  rw [show mixedCheck b4811 = true from (numericMixedCheck_eq b4811).symm.trans (by decide +kernel : numericMixedCheck b4811 = true), Bool.true_or]

private theorem pass4811 : (mixedCheck b4811 || distinguishes numericPairs b4811 || distinguishes area38Feature b4811) = true := by
  rw [baseline4811, Bool.true_or]

def b4812 : Bucket := ([4021, 391, 1351], [[8, 8, 7, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs4812 : b4812.2.all (fun w => decide (numericShortKey w = b4812.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4812 : (mixedCheck b4812 || distinguishes numericPairs b4812) = true := by
  rw [show mixedCheck b4812 = true from (numericMixedCheck_eq b4812).symm.trans (by decide +kernel : numericMixedCheck b4812 = true), Bool.true_or]

private theorem pass4812 : (mixedCheck b4812 || distinguishes numericPairs b4812 || distinguishes area38Feature b4812) = true := by
  rw [baseline4812, Bool.true_or]

def b4813 : Bucket := ([4023, 366, 1242], [[6, 6, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2]])

private theorem hs4813 : b4813.2.all (fun w => decide (numericShortKey w = b4813.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4813 : (mixedCheck b4813 || distinguishes numericPairs b4813) = true := by
  rw [show mixedCheck b4813 = true from (numericMixedCheck_eq b4813).symm.trans (by decide +kernel : numericMixedCheck b4813 = true), Bool.true_or]

private theorem pass4813 : (mixedCheck b4813 || distinguishes numericPairs b4813 || distinguishes area38Feature b4813) = true := by
  rw [baseline4813, Bool.true_or]

def b4814 : Bucket := ([4023, 381, 1341], [[6, 5, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4814 : b4814.2.all (fun w => decide (numericShortKey w = b4814.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4814 : (mixedCheck b4814 || distinguishes numericPairs b4814) = true := by
  rw [show mixedCheck b4814 = true from (numericMixedCheck_eq b4814).symm.trans (by decide +kernel : numericMixedCheck b4814 = true), Bool.true_or]

private theorem pass4814 : (mixedCheck b4814 || distinguishes numericPairs b4814 || distinguishes area38Feature b4814) = true := by
  rw [baseline4814, Bool.true_or]

def b4815 : Bucket := ([4024, 382, 1314], [[6, 6, 6, 4, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs4815 : b4815.2.all (fun w => decide (numericShortKey w = b4815.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4815 : (mixedCheck b4815 || distinguishes numericPairs b4815) = true := by
  rw [show mixedCheck b4815 = true from (numericMixedCheck_eq b4815).symm.trans (by decide +kernel : numericMixedCheck b4815 = true), Bool.true_or]

private theorem pass4815 : (mixedCheck b4815 || distinguishes numericPairs b4815 || distinguishes area38Feature b4815) = true := by
  rw [baseline4815, Bool.true_or]

def b4816 : Bucket := ([4024, 382, 1351], [[6, 5, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4816 : b4816.2.all (fun w => decide (numericShortKey w = b4816.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4816 : (mixedCheck b4816 || distinguishes numericPairs b4816) = true := by
  rw [show mixedCheck b4816 = true from (numericMixedCheck_eq b4816).symm.trans (by decide +kernel : numericMixedCheck b4816 = true), Bool.true_or]

private theorem pass4816 : (mixedCheck b4816 || distinguishes numericPairs b4816 || distinguishes area38Feature b4816) = true := by
  rw [baseline4816, Bool.true_or]

def b4817 : Bucket := ([4025, 367, 1222], [[6, 5, 5, 5, 5, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs4817 : b4817.2.all (fun w => decide (numericShortKey w = b4817.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4817 : (mixedCheck b4817 || distinguishes numericPairs b4817) = true := by
  rw [show mixedCheck b4817 = true from (numericMixedCheck_eq b4817).symm.trans (by decide +kernel : numericMixedCheck b4817 = true), Bool.true_or]

private theorem pass4817 : (mixedCheck b4817 || distinguishes numericPairs b4817 || distinguishes area38Feature b4817) = true := by
  rw [baseline4817, Bool.true_or]

def b4818 : Bucket := ([4025, 381, 1322], [[6, 4, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4818 : b4818.2.all (fun w => decide (numericShortKey w = b4818.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4818 : (mixedCheck b4818 || distinguishes numericPairs b4818) = true := by
  rw [show mixedCheck b4818 = true from (numericMixedCheck_eq b4818).symm.trans (by decide +kernel : numericMixedCheck b4818 = true), Bool.true_or]

private theorem pass4818 : (mixedCheck b4818 || distinguishes numericPairs b4818 || distinguishes area38Feature b4818) = true := by
  rw [baseline4818, Bool.true_or]

def b4819 : Bucket := ([4025, 384, 1331], [[6, 6, 6, 5, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs4819 : b4819.2.all (fun w => decide (numericShortKey w = b4819.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4819 : (mixedCheck b4819 || distinguishes numericPairs b4819) = true := by
  rw [show mixedCheck b4819 = true from (numericMixedCheck_eq b4819).symm.trans (by decide +kernel : numericMixedCheck b4819 = true), Bool.true_or]

private theorem pass4819 : (mixedCheck b4819 || distinguishes numericPairs b4819 || distinguishes area38Feature b4819) = true := by
  rw [baseline4819, Bool.true_or]

def b4820 : Bucket := ([4025, 391, 1404], [[8, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4820 : b4820.2.all (fun w => decide (numericShortKey w = b4820.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4820 : (mixedCheck b4820 || distinguishes numericPairs b4820) = true := by
  rw [show mixedCheck b4820 = true from (numericMixedCheck_eq b4820).symm.trans (by decide +kernel : numericMixedCheck b4820 = true), Bool.true_or]

private theorem pass4820 : (mixedCheck b4820 || distinguishes numericPairs b4820 || distinguishes area38Feature b4820) = true := by
  rw [baseline4820, Bool.true_or]

def b4821 : Bucket := ([4025, 397, 1400], [[12, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2], [12, 12, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4821 : b4821.2.all (fun w => decide (numericShortKey w = b4821.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4821 : (mixedCheck b4821 || distinguishes numericPairs b4821) = true := by
  rw [show mixedCheck b4821 = true from (numericMixedCheck_eq b4821).symm.trans (by decide +kernel : numericMixedCheck b4821 = true), Bool.true_or]

private theorem pass4821 : (mixedCheck b4821 || distinguishes numericPairs b4821 || distinguishes area38Feature b4821) = true := by
  rw [baseline4821, Bool.true_or]

def b4822 : Bucket := ([4026, 384, 1329], [[6, 6, 5, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4822 : b4822.2.all (fun w => decide (numericShortKey w = b4822.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4822 : (mixedCheck b4822 || distinguishes numericPairs b4822) = true := by
  rw [show mixedCheck b4822 = true from (numericMixedCheck_eq b4822).symm.trans (by decide +kernel : numericMixedCheck b4822 = true), Bool.true_or]

private theorem pass4822 : (mixedCheck b4822 || distinguishes numericPairs b4822 || distinguishes area38Feature b4822) = true := by
  rw [baseline4822, Bool.true_or]

def b4823 : Bucket := ([4026, 423, 1538], [[15, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4823 : b4823.2.all (fun w => decide (numericShortKey w = b4823.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4823 : (mixedCheck b4823 || distinguishes numericPairs b4823) = true := by
  rw [show mixedCheck b4823 = true from (numericMixedCheck_eq b4823).symm.trans (by decide +kernel : numericMixedCheck b4823 = true), Bool.true_or]

private theorem pass4823 : (mixedCheck b4823 || distinguishes numericPairs b4823 || distinguishes area38Feature b4823) = true := by
  rw [baseline4823, Bool.true_or]

def b4824 : Bucket := ([4027, 378, 1303], [[6, 6, 5, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs4824 : b4824.2.all (fun w => decide (numericShortKey w = b4824.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4824 : (mixedCheck b4824 || distinguishes numericPairs b4824) = true := by
  rw [show mixedCheck b4824 = true from (numericMixedCheck_eq b4824).symm.trans (by decide +kernel : numericMixedCheck b4824 = true), Bool.true_or]

private theorem pass4824 : (mixedCheck b4824 || distinguishes numericPairs b4824 || distinguishes area38Feature b4824) = true := by
  rw [baseline4824, Bool.true_or]

def b4825 : Bucket := ([4027, 386, 1382], [[6, 6, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4825 : b4825.2.all (fun w => decide (numericShortKey w = b4825.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4825 : (mixedCheck b4825 || distinguishes numericPairs b4825) = true := by
  rw [show mixedCheck b4825 = true from (numericMixedCheck_eq b4825).symm.trans (by decide +kernel : numericMixedCheck b4825 = true), Bool.true_or]

private theorem pass4825 : (mixedCheck b4825 || distinguishes numericPairs b4825 || distinguishes area38Feature b4825) = true := by
  rw [baseline4825, Bool.true_or]

def b4826 : Bucket := ([4030, 363, 1268], [[8, 4, 4, 4, 4, 4, 4, 2, 2, 1, 1]])

private theorem hs4826 : b4826.2.all (fun w => decide (numericShortKey w = b4826.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4826 : (mixedCheck b4826 || distinguishes numericPairs b4826) = true := by
  rw [show mixedCheck b4826 = true from (numericMixedCheck_eq b4826).symm.trans (by decide +kernel : numericMixedCheck b4826 = true), Bool.true_or]

private theorem pass4826 : (mixedCheck b4826 || distinguishes numericPairs b4826 || distinguishes area38Feature b4826) = true := by
  rw [baseline4826, Bool.true_or]

def b4827 : Bucket := ([4030, 391, 1391], [[7, 4, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4827 : b4827.2.all (fun w => decide (numericShortKey w = b4827.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4827 : (mixedCheck b4827 || distinguishes numericPairs b4827) = true := by
  rw [show mixedCheck b4827 = true from (numericMixedCheck_eq b4827).symm.trans (by decide +kernel : numericMixedCheck b4827 = true), Bool.true_or]

private theorem pass4827 : (mixedCheck b4827 || distinguishes numericPairs b4827 || distinguishes area38Feature b4827) = true := by
  rw [baseline4827, Bool.true_or]

def b4828 : Bucket := ([4030, 396, 1365], [[7, 6, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4828 : b4828.2.all (fun w => decide (numericShortKey w = b4828.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4828 : (mixedCheck b4828 || distinguishes numericPairs b4828) = true := by
  rw [show mixedCheck b4828 = true from (numericMixedCheck_eq b4828).symm.trans (by decide +kernel : numericMixedCheck b4828 = true), Bool.true_or]

private theorem pass4828 : (mixedCheck b4828 || distinguishes numericPairs b4828 || distinguishes area38Feature b4828) = true := by
  rw [baseline4828, Bool.true_or]

def b4829 : Bucket := ([4030, 402, 1488], [[9, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4829 : b4829.2.all (fun w => decide (numericShortKey w = b4829.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4829 : (mixedCheck b4829 || distinguishes numericPairs b4829) = true := by
  rw [show mixedCheck b4829 = true from (numericMixedCheck_eq b4829).symm.trans (by decide +kernel : numericMixedCheck b4829 = true), Bool.true_or]

private theorem pass4829 : (mixedCheck b4829 || distinguishes numericPairs b4829 || distinguishes area38Feature b4829) = true := by
  rw [baseline4829, Bool.true_or]

def b4830 : Bucket := ([4030, 411, 1471], [[9, 8, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4830 : b4830.2.all (fun w => decide (numericShortKey w = b4830.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4830 : (mixedCheck b4830 || distinguishes numericPairs b4830) = true := by
  rw [show mixedCheck b4830 = true from (numericMixedCheck_eq b4830).symm.trans (by decide +kernel : numericMixedCheck b4830 = true), Bool.true_or]

private theorem pass4830 : (mixedCheck b4830 || distinguishes numericPairs b4830 || distinguishes area38Feature b4830) = true := by
  rw [baseline4830, Bool.true_or]

def b4831 : Bucket := ([4030, 418, 1498], [[12, 8, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4831 : b4831.2.all (fun w => decide (numericShortKey w = b4831.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4831 : (mixedCheck b4831 || distinguishes numericPairs b4831) = true := by
  rw [show mixedCheck b4831 = true from (numericMixedCheck_eq b4831).symm.trans (by decide +kernel : numericMixedCheck b4831 = true), Bool.true_or]

private theorem pass4831 : (mixedCheck b4831 || distinguishes numericPairs b4831 || distinguishes area38Feature b4831) = true := by
  rw [baseline4831, Bool.true_or]

def b4832 : Bucket := ([4031, 398, 1463], [[10, 4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs4832 : b4832.2.all (fun w => decide (numericShortKey w = b4832.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4832 : (mixedCheck b4832 || distinguishes numericPairs b4832) = true := by
  rw [show mixedCheck b4832 = true from (numericMixedCheck_eq b4832).symm.trans (by decide +kernel : numericMixedCheck b4832 = true), Bool.true_or]

private theorem pass4832 : (mixedCheck b4832 || distinguishes numericPairs b4832 || distinguishes area38Feature b4832) = true := by
  rw [baseline4832, Bool.true_or]

def b4833 : Bucket := ([4031, 403, 1429], [[7, 7, 6, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4833 : b4833.2.all (fun w => decide (numericShortKey w = b4833.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4833 : (mixedCheck b4833 || distinguishes numericPairs b4833) = true := by
  rw [show mixedCheck b4833 = true from (numericMixedCheck_eq b4833).symm.trans (by decide +kernel : numericMixedCheck b4833 = true), Bool.true_or]

private theorem pass4833 : (mixedCheck b4833 || distinguishes numericPairs b4833 || distinguishes area38Feature b4833) = true := by
  rw [baseline4833, Bool.true_or]

def b4834 : Bucket := ([4031, 409, 1439], [[10, 10, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4834 : b4834.2.all (fun w => decide (numericShortKey w = b4834.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4834 : (mixedCheck b4834 || distinguishes numericPairs b4834) = true := by
  rw [show mixedCheck b4834 = true from (numericMixedCheck_eq b4834).symm.trans (by decide +kernel : numericMixedCheck b4834 = true), Bool.true_or]

private theorem pass4834 : (mixedCheck b4834 || distinguishes numericPairs b4834 || distinguishes area38Feature b4834) = true := by
  rw [baseline4834, Bool.true_or]

def b4835 : Bucket := ([4032, 353, 1192], [[7, 7, 5, 5, 5, 5, 1, 1, 1, 1]])

private theorem hs4835 : b4835.2.all (fun w => decide (numericShortKey w = b4835.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4835 : (mixedCheck b4835 || distinguishes numericPairs b4835) = true := by
  rw [show mixedCheck b4835 = true from (numericMixedCheck_eq b4835).symm.trans (by decide +kernel : numericMixedCheck b4835 = true), Bool.true_or]

private theorem pass4835 : (mixedCheck b4835 || distinguishes numericPairs b4835 || distinguishes area38Feature b4835) = true := by
  rw [baseline4835, Bool.true_or]

def b4836 : Bucket := ([4032, 361, 1223], [[6, 6, 6, 5, 5, 4, 2, 1, 1, 1, 1]])

private theorem hs4836 : b4836.2.all (fun w => decide (numericShortKey w = b4836.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4836 : (mixedCheck b4836 || distinguishes numericPairs b4836) = true := by
  rw [show mixedCheck b4836 = true from (numericMixedCheck_eq b4836).symm.trans (by decide +kernel : numericMixedCheck b4836 = true), Bool.true_or]

private theorem pass4836 : (mixedCheck b4836 || distinguishes numericPairs b4836 || distinguishes area38Feature b4836) = true := by
  rw [baseline4836, Bool.true_or]

def b4837 : Bucket := ([4032, 362, 1222], [[6, 6, 4, 4, 3, 3, 3, 3, 2, 2, 2]])

private theorem hs4837 : b4837.2.all (fun w => decide (numericShortKey w = b4837.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4837 : (mixedCheck b4837 || distinguishes numericPairs b4837) = true := by
  rw [show mixedCheck b4837 = true from (numericMixedCheck_eq b4837).symm.trans (by decide +kernel : numericMixedCheck b4837 = true), Bool.true_or]

private theorem pass4837 : (mixedCheck b4837 || distinguishes numericPairs b4837 || distinguishes area38Feature b4837) = true := by
  rw [baseline4837, Bool.true_or]

def b4838 : Bucket := ([4032, 373, 1320], [[9, 4, 4, 4, 4, 3, 3, 3, 2, 2]])

private theorem hs4838 : b4838.2.all (fun w => decide (numericShortKey w = b4838.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4838 : (mixedCheck b4838 || distinguishes numericPairs b4838) = true := by
  rw [show mixedCheck b4838 = true from (numericMixedCheck_eq b4838).symm.trans (by decide +kernel : numericMixedCheck b4838 = true), Bool.true_or]

private theorem pass4838 : (mixedCheck b4838 || distinguishes numericPairs b4838 || distinguishes area38Feature b4838) = true := by
  rw [baseline4838, Bool.true_or]

def b4839 : Bucket := ([4032, 388, 1367], [[7, 4, 4, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4839 : b4839.2.all (fun w => decide (numericShortKey w = b4839.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4839 : (mixedCheck b4839 || distinguishes numericPairs b4839) = true := by
  rw [show mixedCheck b4839 = true from (numericMixedCheck_eq b4839).symm.trans (by decide +kernel : numericMixedCheck b4839 = true), Bool.true_or]

private theorem pass4839 : (mixedCheck b4839 || distinguishes numericPairs b4839 || distinguishes area38Feature b4839) = true := by
  rw [baseline4839, Bool.true_or]

def b4840 : Bucket := ([4033, 413, 1477], [[12, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4840 : b4840.2.all (fun w => decide (numericShortKey w = b4840.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4840 : (mixedCheck b4840 || distinguishes numericPairs b4840) = true := by
  rw [show mixedCheck b4840 = true from (numericMixedCheck_eq b4840).symm.trans (by decide +kernel : numericMixedCheck b4840 = true), Bool.true_or]

private theorem pass4840 : (mixedCheck b4840 || distinguishes numericPairs b4840 || distinguishes area38Feature b4840) = true := by
  rw [baseline4840, Bool.true_or]

def b4841 : Bucket := ([4034, 348, 1166], [[8, 5, 5, 5, 5, 4, 4, 1, 1]])

private theorem hs4841 : b4841.2.all (fun w => decide (numericShortKey w = b4841.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4841 : (mixedCheck b4841 || distinguishes numericPairs b4841) = true := by
  rw [show mixedCheck b4841 = true from (numericMixedCheck_eq b4841).symm.trans (by decide +kernel : numericMixedCheck b4841 = true), Bool.true_or]

private theorem pass4841 : (mixedCheck b4841 || distinguishes numericPairs b4841 || distinguishes area38Feature b4841) = true := by
  rw [baseline4841, Bool.true_or]

def b4842 : Bucket := ([4035, 357, 1178], [[7, 7, 7, 5, 5, 3, 2, 2]])

private theorem hs4842 : b4842.2.all (fun w => decide (numericShortKey w = b4842.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4842 : (mixedCheck b4842 || distinguishes numericPairs b4842) = true := by
  rw [show mixedCheck b4842 = true from (numericMixedCheck_eq b4842).symm.trans (by decide +kernel : numericMixedCheck b4842 = true), Bool.true_or]

private theorem pass4842 : (mixedCheck b4842 || distinguishes numericPairs b4842 || distinguishes area38Feature b4842) = true := by
  rw [baseline4842, Bool.true_or]

def b4843 : Bucket := ([4035, 360, 1246], [[7, 4, 4, 4, 3, 3, 3, 3, 3, 2, 1, 1]])

private theorem hs4843 : b4843.2.all (fun w => decide (numericShortKey w = b4843.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4843 : (mixedCheck b4843 || distinguishes numericPairs b4843) = true := by
  rw [show mixedCheck b4843 = true from (numericMixedCheck_eq b4843).symm.trans (by decide +kernel : numericMixedCheck b4843 = true), Bool.true_or]

private theorem pass4843 : (mixedCheck b4843 || distinguishes numericPairs b4843 || distinguishes area38Feature b4843) = true := by
  rw [baseline4843, Bool.true_or]

def b4844 : Bucket := ([4035, 374, 1295], [[6, 5, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs4844 : b4844.2.all (fun w => decide (numericShortKey w = b4844.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4844 : (mixedCheck b4844 || distinguishes numericPairs b4844) = true := by
  rw [show mixedCheck b4844 = true from (numericMixedCheck_eq b4844).symm.trans (by decide +kernel : numericMixedCheck b4844 = true), Bool.true_or]

private theorem pass4844 : (mixedCheck b4844 || distinguishes numericPairs b4844 || distinguishes area38Feature b4844) = true := by
  rw [baseline4844, Bool.true_or]

def b4845 : Bucket := ([4035, 378, 1308], [[8, 6, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs4845 : b4845.2.all (fun w => decide (numericShortKey w = b4845.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4845 : (mixedCheck b4845 || distinguishes numericPairs b4845) = true := by
  rw [show mixedCheck b4845 = true from (numericMixedCheck_eq b4845).symm.trans (by decide +kernel : numericMixedCheck b4845 = true), Bool.true_or]

private theorem pass4845 : (mixedCheck b4845 || distinguishes numericPairs b4845 || distinguishes area38Feature b4845) = true := by
  rw [baseline4845, Bool.true_or]

def b4846 : Bucket := ([4035, 388, 1379], [[9, 8, 8, 5, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4846 : b4846.2.all (fun w => decide (numericShortKey w = b4846.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4846 : (mixedCheck b4846 || distinguishes numericPairs b4846) = true := by
  rw [show mixedCheck b4846 = true from (numericMixedCheck_eq b4846).symm.trans (by decide +kernel : numericMixedCheck b4846 = true), Bool.true_or]

private theorem pass4846 : (mixedCheck b4846 || distinguishes numericPairs b4846 || distinguishes area38Feature b4846) = true := by
  rw [baseline4846, Bool.true_or]

def b4847 : Bucket := ([4035, 404, 1432], [[10, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4847 : b4847.2.all (fun w => decide (numericShortKey w = b4847.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4847 : (mixedCheck b4847 || distinguishes numericPairs b4847) = true := by
  rw [show mixedCheck b4847 = true from (numericMixedCheck_eq b4847).symm.trans (by decide +kernel : numericMixedCheck b4847 = true), Bool.true_or]

private theorem pass4847 : (mixedCheck b4847 || distinguishes numericPairs b4847 || distinguishes area38Feature b4847) = true := by
  rw [baseline4847, Bool.true_or]

def b4848 : Bucket := ([4036, 357, 1214], [[8, 8, 7, 7, 4, 1, 1, 1, 1]])

private theorem hs4848 : b4848.2.all (fun w => decide (numericShortKey w = b4848.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4848 : (mixedCheck b4848 || distinguishes numericPairs b4848) = true := by
  rw [show mixedCheck b4848 = true from (numericMixedCheck_eq b4848).symm.trans (by decide +kernel : numericMixedCheck b4848 = true), Bool.true_or]

private theorem pass4848 : (mixedCheck b4848 || distinguishes numericPairs b4848 || distinguishes area38Feature b4848) = true := by
  rw [baseline4848, Bool.true_or]

def b4849 : Bucket := ([4036, 417, 1492], [[12, 9, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4849 : b4849.2.all (fun w => decide (numericShortKey w = b4849.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4849 : (mixedCheck b4849 || distinguishes numericPairs b4849) = true := by
  rw [show mixedCheck b4849 = true from (numericMixedCheck_eq b4849).symm.trans (by decide +kernel : numericMixedCheck b4849 = true), Bool.true_or]

private theorem pass4849 : (mixedCheck b4849 || distinguishes numericPairs b4849 || distinguishes area38Feature b4849) = true := by
  rw [baseline4849, Bool.true_or]

def b4850 : Bucket := ([4037, 356, 1202], [[6, 6, 4, 4, 4, 4, 4, 2, 2, 1, 1]])

private theorem hs4850 : b4850.2.all (fun w => decide (numericShortKey w = b4850.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4850 : (mixedCheck b4850 || distinguishes numericPairs b4850) = true := by
  rw [show mixedCheck b4850 = true from (numericMixedCheck_eq b4850).symm.trans (by decide +kernel : numericMixedCheck b4850 = true), Bool.true_or]

private theorem pass4850 : (mixedCheck b4850 || distinguishes numericPairs b4850 || distinguishes area38Feature b4850) = true := by
  rw [baseline4850, Bool.true_or]

def b4851 : Bucket := ([4037, 393, 1358], [[6, 6, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4851 : b4851.2.all (fun w => decide (numericShortKey w = b4851.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4851 : (mixedCheck b4851 || distinguishes numericPairs b4851) = true := by
  rw [show mixedCheck b4851 = true from (numericMixedCheck_eq b4851).symm.trans (by decide +kernel : numericMixedCheck b4851 = true), Bool.true_or]

private theorem pass4851 : (mixedCheck b4851 || distinguishes numericPairs b4851 || distinguishes area38Feature b4851) = true := by
  rw [baseline4851, Bool.true_or]

def b4852 : Bucket := ([4038, 357, 1184], [[6, 5, 5, 5, 5, 4, 2, 2, 2, 1, 1]])

private theorem hs4852 : b4852.2.all (fun w => decide (numericShortKey w = b4852.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4852 : (mixedCheck b4852 || distinguishes numericPairs b4852) = true := by
  rw [show mixedCheck b4852 = true from (numericMixedCheck_eq b4852).symm.trans (by decide +kernel : numericMixedCheck b4852 = true), Bool.true_or]

private theorem pass4852 : (mixedCheck b4852 || distinguishes numericPairs b4852 || distinguishes area38Feature b4852) = true := by
  rw [baseline4852, Bool.true_or]

def b4853 : Bucket := ([4040, 367, 1228], [[6, 6, 5, 5, 5, 2, 2, 2, 2, 2, 1]])

private theorem hs4853 : b4853.2.all (fun w => decide (numericShortKey w = b4853.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4853 : (mixedCheck b4853 || distinguishes numericPairs b4853) = true := by
  rw [show mixedCheck b4853 = true from (numericMixedCheck_eq b4853).symm.trans (by decide +kernel : numericMixedCheck b4853 = true), Bool.true_or]

private theorem pass4853 : (mixedCheck b4853 || distinguishes numericPairs b4853 || distinguishes area38Feature b4853) = true := by
  rw [baseline4853, Bool.true_or]

def b4854 : Bucket := ([4041, 382, 1367], [[6, 6, 3, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs4854 : b4854.2.all (fun w => decide (numericShortKey w = b4854.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4854 : (mixedCheck b4854 || distinguishes numericPairs b4854) = true := by
  rw [show mixedCheck b4854 = true from (numericMixedCheck_eq b4854).symm.trans (by decide +kernel : numericMixedCheck b4854 = true), Bool.true_or]

private theorem pass4854 : (mixedCheck b4854 || distinguishes numericPairs b4854 || distinguishes area38Feature b4854) = true := by
  rw [baseline4854, Bool.true_or]

def b4855 : Bucket := ([4041, 383, 1357], [[7, 6, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs4855 : b4855.2.all (fun w => decide (numericShortKey w = b4855.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4855 : (mixedCheck b4855 || distinguishes numericPairs b4855) = true := by
  rw [show mixedCheck b4855 = true from (numericMixedCheck_eq b4855).symm.trans (by decide +kernel : numericMixedCheck b4855 = true), Bool.true_or]

private theorem pass4855 : (mixedCheck b4855 || distinguishes numericPairs b4855 || distinguishes area38Feature b4855) = true := by
  rw [baseline4855, Bool.true_or]

def b4856 : Bucket := ([4041, 384, 1325], [[6, 5, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4856 : b4856.2.all (fun w => decide (numericShortKey w = b4856.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4856 : (mixedCheck b4856 || distinguishes numericPairs b4856) = true := by
  rw [show mixedCheck b4856 = true from (numericMixedCheck_eq b4856).symm.trans (by decide +kernel : numericMixedCheck b4856 = true), Bool.true_or]

private theorem pass4856 : (mixedCheck b4856 || distinguishes numericPairs b4856 || distinguishes area38Feature b4856) = true := by
  rw [baseline4856, Bool.true_or]

def b4857 : Bucket := ([4041, 388, 1337], [[6, 6, 6, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4857 : b4857.2.all (fun w => decide (numericShortKey w = b4857.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4857 : (mixedCheck b4857 || distinguishes numericPairs b4857) = true := by
  rw [show mixedCheck b4857 = true from (numericMixedCheck_eq b4857).symm.trans (by decide +kernel : numericMixedCheck b4857 = true), Bool.true_or]

private theorem pass4857 : (mixedCheck b4857 || distinguishes numericPairs b4857 || distinguishes area38Feature b4857) = true := by
  rw [baseline4857, Bool.true_or]

def b4858 : Bucket := ([4041, 417, 1516], [[11, 9, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4858 : b4858.2.all (fun w => decide (numericShortKey w = b4858.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4858 : (mixedCheck b4858 || distinguishes numericPairs b4858) = true := by
  rw [show mixedCheck b4858 = true from (numericMixedCheck_eq b4858).symm.trans (by decide +kernel : numericMixedCheck b4858 = true), Bool.true_or]

private theorem pass4858 : (mixedCheck b4858 || distinguishes numericPairs b4858 || distinguishes area38Feature b4858) = true := by
  rw [baseline4858, Bool.true_or]

def b4859 : Bucket := ([4042, 361, 1231], [[6, 6, 4, 3, 3, 3, 3, 3, 3, 2, 1, 1]])

private theorem hs4859 : b4859.2.all (fun w => decide (numericShortKey w = b4859.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4859 : (mixedCheck b4859 || distinguishes numericPairs b4859) = true := by
  rw [show mixedCheck b4859 = true from (numericMixedCheck_eq b4859).symm.trans (by decide +kernel : numericMixedCheck b4859 = true), Bool.true_or]

private theorem pass4859 : (mixedCheck b4859 || distinguishes numericPairs b4859 || distinguishes area38Feature b4859) = true := by
  rw [baseline4859, Bool.true_or]

def b4860 : Bucket := ([4042, 397, 1431], [[8, 4, 4, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4860 : b4860.2.all (fun w => decide (numericShortKey w = b4860.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4860 : (mixedCheck b4860 || distinguishes numericPairs b4860) = true := by
  rw [show mixedCheck b4860 = true from (numericMixedCheck_eq b4860).symm.trans (by decide +kernel : numericMixedCheck b4860 = true), Bool.true_or]

private theorem pass4860 : (mixedCheck b4860 || distinguishes numericPairs b4860 || distinguishes area38Feature b4860) = true := by
  rw [baseline4860, Bool.true_or]

def b4861 : Bucket := ([4043, 380, 1335], [[6, 4, 4, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4861 : b4861.2.all (fun w => decide (numericShortKey w = b4861.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4861 : (mixedCheck b4861 || distinguishes numericPairs b4861) = true := by
  rw [show mixedCheck b4861 = true from (numericMixedCheck_eq b4861).symm.trans (by decide +kernel : numericMixedCheck b4861 = true), Bool.true_or]

private theorem pass4861 : (mixedCheck b4861 || distinguishes numericPairs b4861 || distinguishes area38Feature b4861) = true := by
  rw [baseline4861, Bool.true_or]

def b4862 : Bucket := ([4043, 388, 1393], [[6, 6, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4862 : b4862.2.all (fun w => decide (numericShortKey w = b4862.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4862 : (mixedCheck b4862 || distinguishes numericPairs b4862) = true := by
  rw [show mixedCheck b4862 = true from (numericMixedCheck_eq b4862).symm.trans (by decide +kernel : numericMixedCheck b4862 = true), Bool.true_or]

private theorem pass4862 : (mixedCheck b4862 || distinguishes numericPairs b4862 || distinguishes area38Feature b4862) = true := by
  rw [baseline4862, Bool.true_or]

def b4863 : Bucket := ([4045, 381, 1372], [[8, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs4863 : b4863.2.all (fun w => decide (numericShortKey w = b4863.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4863 : (mixedCheck b4863 || distinguishes numericPairs b4863) = true := by
  rw [show mixedCheck b4863 = true from (numericMixedCheck_eq b4863).symm.trans (by decide +kernel : numericMixedCheck b4863 = true), Bool.true_or]

private theorem pass4863 : (mixedCheck b4863 || distinguishes numericPairs b4863 || distinguishes area38Feature b4863) = true := by
  rw [baseline4863, Bool.true_or]

def chunk37 : List Bucket := [b4736, b4737, b4738, b4739, b4740, b4741, b4742, b4743, b4744, b4745, b4746, b4747, b4748, b4749, b4750, b4751, b4752, b4753, b4754, b4755, b4756, b4757, b4758, b4759, b4760, b4761, b4762, b4763, b4764, b4765, b4766, b4767, b4768, b4769, b4770, b4771, b4772, b4773, b4774, b4775, b4776, b4777, b4778, b4779, b4780, b4781, b4782, b4783, b4784, b4785, b4786, b4787, b4788, b4789, b4790, b4791, b4792, b4793, b4794, b4795, b4796, b4797, b4798, b4799, b4800, b4801, b4802, b4803, b4804, b4805, b4806, b4807, b4808, b4809, b4810, b4811, b4812, b4813, b4814, b4815, b4816, b4817, b4818, b4819, b4820, b4821, b4822, b4823, b4824, b4825, b4826, b4827, b4828, b4829, b4830, b4831, b4832, b4833, b4834, b4835, b4836, b4837, b4838, b4839, b4840, b4841, b4842, b4843, b4844, b4845, b4846, b4847, b4848, b4849, b4850, b4851, b4852, b4853, b4854, b4855, b4856, b4857, b4858, b4859, b4860, b4861, b4862, b4863]

theorem chunk37_checks : chunk37.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes area38Feature g) = true := by
  simp only [chunk37, List.all_cons, List.all_nil, Bool.true_and, pass4736, pass4737, pass4738, pass4739, pass4740, pass4741, pass4742, pass4743, pass4744, pass4745, pass4746, pass4747, pass4748, pass4749, pass4750, pass4751, pass4752, pass4753, pass4754, pass4755, pass4756, pass4757, pass4758, pass4759, pass4760, pass4761, pass4762, pass4763, pass4764, pass4765, pass4766, pass4767, pass4768, pass4769, pass4770, pass4771, pass4772, pass4773, pass4774, pass4775, pass4776, pass4777, pass4778, pass4779, pass4780, pass4781, pass4782, pass4783, pass4784, pass4785, pass4786, pass4787, pass4788, pass4789, pass4790, pass4791, pass4792, pass4793, pass4794, pass4795, pass4796, pass4797, pass4798, pass4799, pass4800, pass4801, pass4802, pass4803, pass4804, pass4805, pass4806, pass4807, pass4808, pass4809, pass4810, pass4811, pass4812, pass4813, pass4814, pass4815, pass4816, pass4817, pass4818, pass4819, pass4820, pass4821, pass4822, pass4823, pass4824, pass4825, pass4826, pass4827, pass4828, pass4829, pass4830, pass4831, pass4832, pass4833, pass4834, pass4835, pass4836, pass4837, pass4838, pass4839, pass4840, pass4841, pass4842, pass4843, pass4844, pass4845, pass4846, pass4847, pass4848, pass4849, pass4850, pass4851, pass4852, pass4853, pass4854, pass4855, pass4856, pass4857, pass4858, pass4859, pass4860, pass4861, pass4862, pass4863]

theorem chunk37_keys : chunk37.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk37, List.all_cons, List.all_nil, Bool.true_and, hs4736, hs4737, hs4738, hs4739, hs4740, hs4741, hs4742, hs4743, hs4744, hs4745, hs4746, hs4747, hs4748, hs4749, hs4750, hs4751, hs4752, hs4753, hs4754, hs4755, hs4756, hs4757, hs4758, hs4759, hs4760, hs4761, hs4762, hs4763, hs4764, hs4765, hs4766, hs4767, hs4768, hs4769, hs4770, hs4771, hs4772, hs4773, hs4774, hs4775, hs4776, hs4777, hs4778, hs4779, hs4780, hs4781, hs4782, hs4783, hs4784, hs4785, hs4786, hs4787, hs4788, hs4789, hs4790, hs4791, hs4792, hs4793, hs4794, hs4795, hs4796, hs4797, hs4798, hs4799, hs4800, hs4801, hs4802, hs4803, hs4804, hs4805, hs4806, hs4807, hs4808, hs4809, hs4810, hs4811, hs4812, hs4813, hs4814, hs4815, hs4816, hs4817, hs4818, hs4819, hs4820, hs4821, hs4822, hs4823, hs4824, hs4825, hs4826, hs4827, hs4828, hs4829, hs4830, hs4831, hs4832, hs4833, hs4834, hs4835, hs4836, hs4837, hs4838, hs4839, hs4840, hs4841, hs4842, hs4843, hs4844, hs4845, hs4846, hs4847, hs4848, hs4849, hs4850, hs4851, hs4852, hs4853, hs4854, hs4855, hs4856, hs4857, hs4858, hs4859, hs4860, hs4861, hs4862, hs4863]

end AllDiagrams.NumericCompact38
