import ReturnFeature

import ListCornerPeriodComparison

import MemoKey

namespace AllDiagrams.NumericCompact37

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b9728 : Bucket := ([6258, 369, 1410], [[8, 6, 5, 5, 3, 3, 3, 2, 1, 1]])

private theorem hs9728 : b9728.2.all (fun w => decide (numericShortKey w = b9728.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9728 : (mixedCheck b9728 || distinguishes numericPairs b9728) = true := by
  rw [show mixedCheck b9728 = true from (numericMixedCheck_eq b9728).symm.trans (by decide +kernel : numericMixedCheck b9728 = true), Bool.true_or]

private theorem pass9728 : (mixedCheck b9728 || distinguishes numericPairs b9728 || distinguishes (singletonReturnSignature [32]) b9728) = true := by
  rw [baseline9728, Bool.true_or]

def b9729 : Bucket := ([6258, 378, 1460], [[8, 8, 5, 5, 3, 2, 2, 2, 1, 1]])

private theorem hs9729 : b9729.2.all (fun w => decide (numericShortKey w = b9729.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9729 : (mixedCheck b9729 || distinguishes numericPairs b9729) = true := by
  rw [show mixedCheck b9729 = true from (numericMixedCheck_eq b9729).symm.trans (by decide +kernel : numericMixedCheck b9729 = true), Bool.true_or]

private theorem pass9729 : (mixedCheck b9729 || distinguishes numericPairs b9729 || distinguishes (singletonReturnSignature [32]) b9729) = true := by
  rw [baseline9729, Bool.true_or]

def b9730 : Bucket := ([6258, 389, 1565], [[9, 7, 4, 4, 4, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs9730 : b9730.2.all (fun w => decide (numericShortKey w = b9730.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9730 : (mixedCheck b9730 || distinguishes numericPairs b9730) = true := by
  rw [show mixedCheck b9730 = true from (numericMixedCheck_eq b9730).symm.trans (by decide +kernel : numericMixedCheck b9730 = true), Bool.true_or]

private theorem pass9730 : (mixedCheck b9730 || distinguishes numericPairs b9730 || distinguishes (singletonReturnSignature [32]) b9730) = true := by
  rw [baseline9730, Bool.true_or]

def b9731 : Bucket := ([6260, 380, 1460], [[8, 8, 5, 4, 3, 2, 2, 2, 2, 1]])

private theorem hs9731 : b9731.2.all (fun w => decide (numericShortKey w = b9731.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9731 : (mixedCheck b9731 || distinguishes numericPairs b9731) = true := by
  rw [show mixedCheck b9731 = true from (numericMixedCheck_eq b9731).symm.trans (by decide +kernel : numericMixedCheck b9731 = true), Bool.true_or]

private theorem pass9731 : (mixedCheck b9731 || distinguishes numericPairs b9731 || distinguishes (singletonReturnSignature [32]) b9731) = true := by
  rw [baseline9731, Bool.true_or]

def b9732 : Bucket := ([6261, 383, 1508], [[10, 6, 4, 3, 3, 3, 3, 2, 2, 1], [10, 9, 7, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs9732 : b9732.2.all (fun w => decide (numericShortKey w = b9732.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9732 : (mixedCheck b9732 || distinguishes numericPairs b9732) = true := by
  rw [show mixedCheck b9732 = true from (numericMixedCheck_eq b9732).symm.trans (by decide +kernel : numericMixedCheck b9732 = true), Bool.true_or]

private theorem pass9732 : (mixedCheck b9732 || distinguishes numericPairs b9732 || distinguishes (singletonReturnSignature [32]) b9732) = true := by
  rw [baseline9732, Bool.true_or]

def b9733 : Bucket := ([6261, 388, 1546], [[8, 5, 5, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9733 : b9733.2.all (fun w => decide (numericShortKey w = b9733.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9733 : (mixedCheck b9733 || distinguishes numericPairs b9733) = true := by
  rw [show mixedCheck b9733 = true from (numericMixedCheck_eq b9733).symm.trans (by decide +kernel : numericMixedCheck b9733 = true), Bool.true_or]

private theorem pass9733 : (mixedCheck b9733 || distinguishes numericPairs b9733 || distinguishes (singletonReturnSignature [32]) b9733) = true := by
  rw [baseline9733, Bool.true_or]

def b9734 : Bucket := ([6263, 409, 1691], [[12, 5, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9734 : b9734.2.all (fun w => decide (numericShortKey w = b9734.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9734 : (mixedCheck b9734 || distinguishes numericPairs b9734) = true := by
  rw [show mixedCheck b9734 = true from (numericMixedCheck_eq b9734).symm.trans (by decide +kernel : numericMixedCheck b9734 = true), Bool.true_or]

private theorem pass9734 : (mixedCheck b9734 || distinguishes numericPairs b9734 || distinguishes (singletonReturnSignature [32]) b9734) = true := by
  rw [baseline9734, Bool.true_or]

def b9735 : Bucket := ([6264, 407, 1695], [[11, 7, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9735 : b9735.2.all (fun w => decide (numericShortKey w = b9735.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9735 : (mixedCheck b9735 || distinguishes numericPairs b9735) = true := by
  rw [show mixedCheck b9735 = true from (numericMixedCheck_eq b9735).symm.trans (by decide +kernel : numericMixedCheck b9735 = true), Bool.true_or]

private theorem pass9735 : (mixedCheck b9735 || distinguishes numericPairs b9735 || distinguishes (singletonReturnSignature [32]) b9735) = true := by
  rw [baseline9735, Bool.true_or]

def b9736 : Bucket := ([6266, 384, 1524], [[10, 6, 6, 3, 3, 3, 3, 1, 1, 1], [10, 7, 7, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs9736 : b9736.2.all (fun w => decide (numericShortKey w = b9736.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9736 : (mixedCheck b9736 || distinguishes numericPairs b9736) = true := by
  rw [show mixedCheck b9736 = true from (numericMixedCheck_eq b9736).symm.trans (by decide +kernel : numericMixedCheck b9736 = true), Bool.true_or]

private theorem pass9736 : (mixedCheck b9736 || distinguishes numericPairs b9736 || distinguishes (singletonReturnSignature [32]) b9736) = true := by
  rw [baseline9736, Bool.true_or]

def b9737 : Bucket := ([6266, 389, 1550], [[10, 9, 6, 4, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9737 : b9737.2.all (fun w => decide (numericShortKey w = b9737.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9737 : (mixedCheck b9737 || distinguishes numericPairs b9737) = true := by
  rw [show mixedCheck b9737 = true from (numericMixedCheck_eq b9737).symm.trans (by decide +kernel : numericMixedCheck b9737 = true), Bool.true_or]

private theorem pass9737 : (mixedCheck b9737 || distinguishes numericPairs b9737 || distinguishes (singletonReturnSignature [32]) b9737) = true := by
  rw [baseline9737, Bool.true_or]

def b9738 : Bucket := ([6267, 388, 1562], [[10, 7, 6, 4, 4, 1, 1, 1, 1, 1, 1]])

private theorem hs9738 : b9738.2.all (fun w => decide (numericShortKey w = b9738.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9738 : (mixedCheck b9738 || distinguishes numericPairs b9738) = true := by
  rw [show mixedCheck b9738 = true from (numericMixedCheck_eq b9738).symm.trans (by decide +kernel : numericMixedCheck b9738 = true), Bool.true_or]

private theorem pass9738 : (mixedCheck b9738 || distinguishes numericPairs b9738 || distinguishes (singletonReturnSignature [32]) b9738) = true := by
  rw [baseline9738, Bool.true_or]

def b9739 : Bucket := ([6269, 376, 1454], [[8, 8, 6, 4, 4, 2, 2, 1, 1, 1]])

private theorem hs9739 : b9739.2.all (fun w => decide (numericShortKey w = b9739.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9739 : (mixedCheck b9739 || distinguishes numericPairs b9739) = true := by
  rw [show mixedCheck b9739 = true from (numericMixedCheck_eq b9739).symm.trans (by decide +kernel : numericMixedCheck b9739 = true), Bool.true_or]

private theorem pass9739 : (mixedCheck b9739 || distinguishes numericPairs b9739 || distinguishes (singletonReturnSignature [32]) b9739) = true := by
  rw [baseline9739, Bool.true_or]

def b9740 : Bucket := ([6269, 406, 1688], [[12, 6, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1], [12, 8, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9740 : b9740.2.all (fun w => decide (numericShortKey w = b9740.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9740 : (mixedCheck b9740 || distinguishes numericPairs b9740) = true := by
  rw [show mixedCheck b9740 = true from (numericMixedCheck_eq b9740).symm.trans (by decide +kernel : numericMixedCheck b9740 = true), Bool.true_or]

private theorem pass9740 : (mixedCheck b9740 || distinguishes numericPairs b9740 || distinguishes (singletonReturnSignature [32]) b9740) = true := by
  rw [baseline9740, Bool.true_or]

def b9741 : Bucket := ([6270, 373, 1434], [[9, 6, 5, 4, 4, 3, 2, 2, 2], [9, 9, 6, 5, 3, 2, 1, 1, 1]])

private theorem hs9741 : b9741.2.all (fun w => decide (numericShortKey w = b9741.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9741 : (mixedCheck b9741 || distinguishes numericPairs b9741) = true := by
  rw [show mixedCheck b9741 = true from (numericMixedCheck_eq b9741).symm.trans (by decide +kernel : numericMixedCheck b9741 = true), Bool.true_or]

private theorem pass9741 : (mixedCheck b9741 || distinguishes numericPairs b9741 || distinguishes (singletonReturnSignature [32]) b9741) = true := by
  rw [baseline9741, Bool.true_or]

def b9742 : Bucket := ([6272, 404, 1672], [[11, 8, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs9742 : b9742.2.all (fun w => decide (numericShortKey w = b9742.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9742 : (mixedCheck b9742 || distinguishes numericPairs b9742) = true := by
  rw [show mixedCheck b9742 = true from (numericMixedCheck_eq b9742).symm.trans (by decide +kernel : numericMixedCheck b9742 = true), Bool.true_or]

private theorem pass9742 : (mixedCheck b9742 || distinguishes numericPairs b9742 || distinguishes (singletonReturnSignature [32]) b9742) = true := by
  rw [baseline9742, Bool.true_or]

def b9743 : Bucket := ([6273, 391, 1571], [[11, 5, 4, 3, 3, 3, 3, 2, 1, 1, 1], [11, 8, 7, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9743 : b9743.2.all (fun w => decide (numericShortKey w = b9743.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9743 : (mixedCheck b9743 || distinguishes numericPairs b9743) = true := by
  rw [show mixedCheck b9743 = true from (numericMixedCheck_eq b9743).symm.trans (by decide +kernel : numericMixedCheck b9743 = true), Bool.true_or]

private theorem pass9743 : (mixedCheck b9743 || distinguishes numericPairs b9743 || distinguishes (singletonReturnSignature [32]) b9743) = true := by
  rw [baseline9743, Bool.true_or]

def b9744 : Bucket := ([6273, 402, 1658], [[10, 5, 5, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9744 : b9744.2.all (fun w => decide (numericShortKey w = b9744.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9744 : (mixedCheck b9744 || distinguishes numericPairs b9744) = true := by
  rw [show mixedCheck b9744 = true from (numericMixedCheck_eq b9744).symm.trans (by decide +kernel : numericMixedCheck b9744 = true), Bool.true_or]

private theorem pass9744 : (mixedCheck b9744 || distinguishes numericPairs b9744 || distinguishes (singletonReturnSignature [32]) b9744) = true := by
  rw [baseline9744, Bool.true_or]

def b9745 : Bucket := ([6275, 382, 1500], [[9, 7, 4, 4, 4, 2, 2, 2, 2, 1]])

private theorem hs9745 : b9745.2.all (fun w => decide (numericShortKey w = b9745.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9745 : (mixedCheck b9745 || distinguishes numericPairs b9745) = true := by
  rw [show mixedCheck b9745 = true from (numericMixedCheck_eq b9745).symm.trans (by decide +kernel : numericMixedCheck b9745 = true), Bool.true_or]

private theorem pass9745 : (mixedCheck b9745 || distinguishes numericPairs b9745 || distinguishes (singletonReturnSignature [32]) b9745) = true := by
  rw [baseline9745, Bool.true_or]

def b9746 : Bucket := ([6276, 373, 1446], [[9, 6, 6, 6, 3, 2, 2, 1, 1, 1]])

private theorem hs9746 : b9746.2.all (fun w => decide (numericShortKey w = b9746.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9746 : (mixedCheck b9746 || distinguishes numericPairs b9746) = true := by
  rw [show mixedCheck b9746 = true from (numericMixedCheck_eq b9746).symm.trans (by decide +kernel : numericMixedCheck b9746 = true), Bool.true_or]

private theorem pass9746 : (mixedCheck b9746 || distinguishes numericPairs b9746 || distinguishes (singletonReturnSignature [32]) b9746) = true := by
  rw [baseline9746, Bool.true_or]

def b9747 : Bucket := ([6276, 388, 1523], [[10, 7, 4, 3, 3, 2, 2, 2, 2, 2], [10, 10, 5, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs9747 : b9747.2.all (fun w => decide (numericShortKey w = b9747.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9747 : (mixedCheck b9747 || distinguishes numericPairs b9747) = true := by
  rw [show mixedCheck b9747 = true from (numericMixedCheck_eq b9747).symm.trans (by decide +kernel : numericMixedCheck b9747 = true), Bool.true_or]

private theorem pass9747 : (mixedCheck b9747 || distinguishes numericPairs b9747 || distinguishes (singletonReturnSignature [32]) b9747) = true := by
  rw [baseline9747, Bool.true_or]

def b9748 : Bucket := ([6276, 388, 1536], [[9, 9, 6, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs9748 : b9748.2.all (fun w => decide (numericShortKey w = b9748.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9748 : (mixedCheck b9748 || distinguishes numericPairs b9748) = true := by
  rw [show mixedCheck b9748 = true from (numericMixedCheck_eq b9748).symm.trans (by decide +kernel : numericMixedCheck b9748 = true), Bool.true_or]

private theorem pass9748 : (mixedCheck b9748 || distinguishes numericPairs b9748 || distinguishes (singletonReturnSignature [32]) b9748) = true := by
  rw [baseline9748, Bool.true_or]

def b9749 : Bucket := ([6278, 378, 1462], [[8, 8, 5, 4, 4, 2, 2, 2, 1, 1]])

private theorem hs9749 : b9749.2.all (fun w => decide (numericShortKey w = b9749.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9749 : (mixedCheck b9749 || distinguishes numericPairs b9749) = true := by
  rw [show mixedCheck b9749 = true from (numericMixedCheck_eq b9749).symm.trans (by decide +kernel : numericMixedCheck b9749 = true), Bool.true_or]

private theorem pass9749 : (mixedCheck b9749 || distinguishes numericPairs b9749 || distinguishes (singletonReturnSignature [32]) b9749) = true := by
  rw [baseline9749, Bool.true_or]

def b9750 : Bucket := ([6279, 376, 1454], [[8, 8, 5, 5, 3, 3, 2, 1, 1, 1]])

private theorem hs9750 : b9750.2.all (fun w => decide (numericShortKey w = b9750.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9750 : (mixedCheck b9750 || distinguishes numericPairs b9750) = true := by
  rw [show mixedCheck b9750 = true from (numericMixedCheck_eq b9750).symm.trans (by decide +kernel : numericMixedCheck b9750 = true), Bool.true_or]

private theorem pass9750 : (mixedCheck b9750 || distinguishes numericPairs b9750 || distinguishes (singletonReturnSignature [32]) b9750) = true := by
  rw [baseline9750, Bool.true_or]

def b9751 : Bucket := ([6279, 378, 1489], [[8, 5, 5, 4, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs9751 : b9751.2.all (fun w => decide (numericShortKey w = b9751.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9751 : (mixedCheck b9751 || distinguishes numericPairs b9751) = true := by
  rw [show mixedCheck b9751 = true from (numericMixedCheck_eq b9751).symm.trans (by decide +kernel : numericMixedCheck b9751 = true), Bool.true_or]

private theorem pass9751 : (mixedCheck b9751 || distinguishes numericPairs b9751 || distinguishes (singletonReturnSignature [32]) b9751) = true := by
  rw [baseline9751, Bool.true_or]

def b9752 : Bucket := ([6279, 388, 1541], [[10, 6, 6, 4, 2, 2, 2, 2, 2, 1], [10, 9, 4, 4, 3, 3, 1, 1, 1, 1]])

private theorem hs9752 : b9752.2.all (fun w => decide (numericShortKey w = b9752.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9752 : (mixedCheck b9752 || distinguishes numericPairs b9752) = true := by
  rw [show mixedCheck b9752 = true from (numericMixedCheck_eq b9752).symm.trans (by decide +kernel : numericMixedCheck b9752 = true), Bool.true_or]

private theorem pass9752 : (mixedCheck b9752 || distinguishes numericPairs b9752 || distinguishes (singletonReturnSignature [32]) b9752) = true := by
  rw [baseline9752, Bool.true_or]

def b9753 : Bucket := ([6279, 393, 1567], [[8, 8, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9753 : b9753.2.all (fun w => decide (numericShortKey w = b9753.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9753 : (mixedCheck b9753 || distinguishes numericPairs b9753) = true := by
  rw [show mixedCheck b9753 = true from (numericMixedCheck_eq b9753).symm.trans (by decide +kernel : numericMixedCheck b9753 = true), Bool.true_or]

private theorem pass9753 : (mixedCheck b9753 || distinguishes numericPairs b9753 || distinguishes (singletonReturnSignature [32]) b9753) = true := by
  rw [baseline9753, Bool.true_or]

def b9754 : Bucket := ([6280, 387, 1530], [[9, 9, 6, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs9754 : b9754.2.all (fun w => decide (numericShortKey w = b9754.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9754 : (mixedCheck b9754 || distinguishes numericPairs b9754) = true := by
  rw [show mixedCheck b9754 = true from (numericMixedCheck_eq b9754).symm.trans (by decide +kernel : numericMixedCheck b9754 = true), Bool.true_or]

private theorem pass9754 : (mixedCheck b9754 || distinguishes numericPairs b9754 || distinguishes (singletonReturnSignature [32]) b9754) = true := by
  rw [baseline9754, Bool.true_or]

def b9755 : Bucket := ([6280, 391, 1541], [[9, 9, 5, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs9755 : b9755.2.all (fun w => decide (numericShortKey w = b9755.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9755 : (mixedCheck b9755 || distinguishes numericPairs b9755) = true := by
  rw [show mixedCheck b9755 = true from (numericMixedCheck_eq b9755).symm.trans (by decide +kernel : numericMixedCheck b9755 = true), Bool.true_or]

private theorem pass9755 : (mixedCheck b9755 || distinguishes numericPairs b9755 || distinguishes (singletonReturnSignature [32]) b9755) = true := by
  rw [baseline9755, Bool.true_or]

def b9756 : Bucket := ([6281, 408, 1697], [[12, 6, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9756 : b9756.2.all (fun w => decide (numericShortKey w = b9756.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9756 : (mixedCheck b9756 || distinguishes numericPairs b9756) = true := by
  rw [show mixedCheck b9756 = true from (numericMixedCheck_eq b9756).symm.trans (by decide +kernel : numericMixedCheck b9756 = true), Bool.true_or]

private theorem pass9756 : (mixedCheck b9756 || distinguishes numericPairs b9756 || distinguishes (singletonReturnSignature [32]) b9756) = true := by
  rw [baseline9756, Bool.true_or]

def b9757 : Bucket := ([6282, 384, 1507], [[8, 8, 4, 4, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs9757 : b9757.2.all (fun w => decide (numericShortKey w = b9757.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9757 : (mixedCheck b9757 || distinguishes numericPairs b9757) = true := by
  rw [show mixedCheck b9757 = true from (numericMixedCheck_eq b9757).symm.trans (by decide +kernel : numericMixedCheck b9757 = true), Bool.true_or]

private theorem pass9757 : (mixedCheck b9757 || distinguishes numericPairs b9757 || distinguishes (singletonReturnSignature [32]) b9757) = true := by
  rw [baseline9757, Bool.true_or]

def b9758 : Bucket := ([6282, 388, 1557], [[9, 5, 4, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs9758 : b9758.2.all (fun w => decide (numericShortKey w = b9758.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9758 : (mixedCheck b9758 || distinguishes numericPairs b9758) = true := by
  rw [show mixedCheck b9758 = true from (numericMixedCheck_eq b9758).symm.trans (by decide +kernel : numericMixedCheck b9758 = true), Bool.true_or]

private theorem pass9758 : (mixedCheck b9758 || distinguishes numericPairs b9758 || distinguishes (singletonReturnSignature [32]) b9758) = true := by
  rw [baseline9758, Bool.true_or]

def b9759 : Bucket := ([6282, 390, 1571], [[10, 8, 5, 4, 4, 1, 1, 1, 1, 1, 1]])

private theorem hs9759 : b9759.2.all (fun w => decide (numericShortKey w = b9759.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9759 : (mixedCheck b9759 || distinguishes numericPairs b9759) = true := by
  rw [show mixedCheck b9759 = true from (numericMixedCheck_eq b9759).symm.trans (by decide +kernel : numericMixedCheck b9759 = true), Bool.true_or]

private theorem pass9759 : (mixedCheck b9759 || distinguishes numericPairs b9759 || distinguishes (singletonReturnSignature [32]) b9759) = true := by
  rw [baseline9759, Bool.true_or]

def b9760 : Bucket := ([6284, 391, 1553], [[8, 7, 5, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs9760 : b9760.2.all (fun w => decide (numericShortKey w = b9760.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9760 : (mixedCheck b9760 || distinguishes numericPairs b9760) = true := by
  rw [show mixedCheck b9760 = true from (numericMixedCheck_eq b9760).symm.trans (by decide +kernel : numericMixedCheck b9760 = true), Bool.true_or]

private theorem pass9760 : (mixedCheck b9760 || distinguishes numericPairs b9760 || distinguishes (singletonReturnSignature [32]) b9760) = true := by
  rw [baseline9760, Bool.true_or]

def b9761 : Bucket := ([6286, 386, 1518], [[7, 7, 5, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs9761 : b9761.2.all (fun w => decide (numericShortKey w = b9761.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9761 : (mixedCheck b9761 || distinguishes numericPairs b9761) = true := by
  rw [show mixedCheck b9761 = true from (numericMixedCheck_eq b9761).symm.trans (by decide +kernel : numericMixedCheck b9761 = true), Bool.true_or]

private theorem pass9761 : (mixedCheck b9761 || distinguishes numericPairs b9761 || distinguishes (singletonReturnSignature [32]) b9761) = true := by
  rw [baseline9761, Bool.true_or]

def b9762 : Bucket := ([6288, 392, 1557], [[8, 6, 6, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9762 : b9762.2.all (fun w => decide (numericShortKey w = b9762.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9762 : (mixedCheck b9762 || distinguishes numericPairs b9762) = true := by
  rw [show mixedCheck b9762 = true from (numericMixedCheck_eq b9762).symm.trans (by decide +kernel : numericMixedCheck b9762 = true), Bool.true_or]

private theorem pass9762 : (mixedCheck b9762 || distinguishes numericPairs b9762 || distinguishes (singletonReturnSignature [32]) b9762) = true := by
  rw [baseline9762, Bool.true_or]

def b9763 : Bucket := ([6288, 410, 1697], [[13, 5, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1], [13, 6, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9763 : b9763.2.all (fun w => decide (numericShortKey w = b9763.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9763 : (mixedCheck b9763 || distinguishes numericPairs b9763) = true := by
  rw [show mixedCheck b9763 = true from (numericMixedCheck_eq b9763).symm.trans (by decide +kernel : numericMixedCheck b9763 = true), Bool.true_or]

private theorem pass9763 : (mixedCheck b9763 || distinguishes numericPairs b9763 || distinguishes (singletonReturnSignature [32]) b9763) = true := by
  rw [baseline9763, Bool.true_or]

def b9764 : Bucket := ([6289, 374, 1452], [[8, 6, 5, 5, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs9764 : b9764.2.all (fun w => decide (numericShortKey w = b9764.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9764 : (mixedCheck b9764 || distinguishes numericPairs b9764) = true := by
  rw [show mixedCheck b9764 = true from (numericMixedCheck_eq b9764).symm.trans (by decide +kernel : numericMixedCheck b9764 = true), Bool.true_or]

private theorem pass9764 : (mixedCheck b9764 || distinguishes numericPairs b9764 || distinguishes (singletonReturnSignature [32]) b9764) = true := by
  rw [baseline9764, Bool.true_or]

def b9765 : Bucket := ([6290, 390, 1549], [[8, 6, 5, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9765 : b9765.2.all (fun w => decide (numericShortKey w = b9765.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9765 : (mixedCheck b9765 || distinguishes numericPairs b9765) = true := by
  rw [show mixedCheck b9765 = true from (numericMixedCheck_eq b9765).symm.trans (by decide +kernel : numericMixedCheck b9765 = true), Bool.true_or]

private theorem pass9765 : (mixedCheck b9765 || distinguishes numericPairs b9765 || distinguishes (singletonReturnSignature [32]) b9765) = true := by
  rw [baseline9765, Bool.true_or]

def b9766 : Bucket := ([6292, 364, 1372], [[8, 7, 6, 5, 4, 3, 2, 1, 1]])

private theorem hs9766 : b9766.2.all (fun w => decide (numericShortKey w = b9766.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9766 : (mixedCheck b9766 || distinguishes numericPairs b9766) = true := by
  rw [show mixedCheck b9766 = true from (numericMixedCheck_eq b9766).symm.trans (by decide +kernel : numericMixedCheck b9766 = true), Bool.true_or]

private theorem pass9766 : (mixedCheck b9766 || distinguishes numericPairs b9766 || distinguishes (singletonReturnSignature [32]) b9766) = true := by
  rw [baseline9766, Bool.true_or]

def b9767 : Bucket := ([6293, 383, 1491], [[8, 7, 6, 3, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs9767 : b9767.2.all (fun w => decide (numericShortKey w = b9767.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9767 : (mixedCheck b9767 || distinguishes numericPairs b9767) = true := by
  rw [show mixedCheck b9767 = true from (numericMixedCheck_eq b9767).symm.trans (by decide +kernel : numericMixedCheck b9767 = true), Bool.true_or]

private theorem pass9767 : (mixedCheck b9767 || distinguishes numericPairs b9767 || distinguishes (singletonReturnSignature [32]) b9767) = true := by
  rw [baseline9767, Bool.true_or]

def b9768 : Bucket := ([6293, 396, 1606], [[10, 8, 6, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9768 : b9768.2.all (fun w => decide (numericShortKey w = b9768.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9768 : (mixedCheck b9768 || distinguishes numericPairs b9768) = true := by
  rw [show mixedCheck b9768 = true from (numericMixedCheck_eq b9768).symm.trans (by decide +kernel : numericMixedCheck b9768 = true), Bool.true_or]

private theorem pass9768 : (mixedCheck b9768 || distinguishes numericPairs b9768 || distinguishes (singletonReturnSignature [32]) b9768) = true := by
  rw [baseline9768, Bool.true_or]

def b9769 : Bucket := ([6293, 399, 1642], [[11, 6, 6, 4, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9769 : b9769.2.all (fun w => decide (numericShortKey w = b9769.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9769 : (mixedCheck b9769 || distinguishes numericPairs b9769) = true := by
  rw [show mixedCheck b9769 = true from (numericMixedCheck_eq b9769).symm.trans (by decide +kernel : numericMixedCheck b9769 = true), Bool.true_or]

private theorem pass9769 : (mixedCheck b9769 || distinguishes numericPairs b9769 || distinguishes (singletonReturnSignature [32]) b9769) = true := by
  rw [baseline9769, Bool.true_or]

def b9770 : Bucket := ([6294, 389, 1551], [[8, 7, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9770 : b9770.2.all (fun w => decide (numericShortKey w = b9770.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9770 : (mixedCheck b9770 || distinguishes numericPairs b9770) = true := by
  rw [show mixedCheck b9770 = true from (numericMixedCheck_eq b9770).symm.trans (by decide +kernel : numericMixedCheck b9770 = true), Bool.true_or]

private theorem pass9770 : (mixedCheck b9770 || distinguishes numericPairs b9770 || distinguishes (singletonReturnSignature [32]) b9770) = true := by
  rw [baseline9770, Bool.true_or]

def b9771 : Bucket := ([6294, 401, 1654], [[10, 5, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9771 : b9771.2.all (fun w => decide (numericShortKey w = b9771.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9771 : (mixedCheck b9771 || distinguishes numericPairs b9771) = true := by
  rw [show mixedCheck b9771 = true from (numericMixedCheck_eq b9771).symm.trans (by decide +kernel : numericMixedCheck b9771 = true), Bool.true_or]

private theorem pass9771 : (mixedCheck b9771 || distinguishes numericPairs b9771 || distinguishes (singletonReturnSignature [32]) b9771) = true := by
  rw [baseline9771, Bool.true_or]

def b9772 : Bucket := ([6294, 405, 1688], [[11, 6, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs9772 : b9772.2.all (fun w => decide (numericShortKey w = b9772.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9772 : (mixedCheck b9772 || distinguishes numericPairs b9772) = true := by
  rw [show mixedCheck b9772 = true from (numericMixedCheck_eq b9772).symm.trans (by decide +kernel : numericMixedCheck b9772 = true), Bool.true_or]

private theorem pass9772 : (mixedCheck b9772 || distinguishes numericPairs b9772 || distinguishes (singletonReturnSignature [32]) b9772) = true := by
  rw [baseline9772, Bool.true_or]

def b9773 : Bucket := ([6295, 371, 1419], [[8, 6, 6, 4, 3, 3, 3, 2, 1, 1]])

private theorem hs9773 : b9773.2.all (fun w => decide (numericShortKey w = b9773.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9773 : (mixedCheck b9773 || distinguishes numericPairs b9773) = true := by
  rw [show mixedCheck b9773 = true from (numericMixedCheck_eq b9773).symm.trans (by decide +kernel : numericMixedCheck b9773 = true), Bool.true_or]

private theorem pass9773 : (mixedCheck b9773 || distinguishes numericPairs b9773 || distinguishes (singletonReturnSignature [32]) b9773) = true := by
  rw [baseline9773, Bool.true_or]

def b9774 : Bucket := ([6295, 385, 1545], [[9, 5, 5, 4, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs9774 : b9774.2.all (fun w => decide (numericShortKey w = b9774.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9774 : (mixedCheck b9774 || distinguishes numericPairs b9774) = true := by
  rw [show mixedCheck b9774 = true from (numericMixedCheck_eq b9774).symm.trans (by decide +kernel : numericMixedCheck b9774 = true), Bool.true_or]

private theorem pass9774 : (mixedCheck b9774 || distinguishes numericPairs b9774 || distinguishes (singletonReturnSignature [32]) b9774) = true := by
  rw [baseline9774, Bool.true_or]

def b9775 : Bucket := ([6295, 407, 1680], [[11, 5, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9775 : b9775.2.all (fun w => decide (numericShortKey w = b9775.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9775 : (mixedCheck b9775 || distinguishes numericPairs b9775) = true := by
  rw [show mixedCheck b9775 = true from (numericMixedCheck_eq b9775).symm.trans (by decide +kernel : numericMixedCheck b9775 = true), Bool.true_or]

private theorem pass9775 : (mixedCheck b9775 || distinguishes numericPairs b9775 || distinguishes (singletonReturnSignature [32]) b9775) = true := by
  rw [baseline9775, Bool.true_or]

def b9776 : Bucket := ([6295, 410, 1689], [[12, 7, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9776 : b9776.2.all (fun w => decide (numericShortKey w = b9776.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9776 : (mixedCheck b9776 || distinguishes numericPairs b9776) = true := by
  rw [show mixedCheck b9776 = true from (numericMixedCheck_eq b9776).symm.trans (by decide +kernel : numericMixedCheck b9776 = true), Bool.true_or]

private theorem pass9776 : (mixedCheck b9776 || distinguishes numericPairs b9776 || distinguishes (singletonReturnSignature [32]) b9776) = true := by
  rw [baseline9776, Bool.true_or]

def b9777 : Bucket := ([6297, 399, 1635], [[10, 5, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs9777 : b9777.2.all (fun w => decide (numericShortKey w = b9777.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9777 : (mixedCheck b9777 || distinguishes numericPairs b9777) = true := by
  rw [show mixedCheck b9777 = true from (numericMixedCheck_eq b9777).symm.trans (by decide +kernel : numericMixedCheck b9777 = true), Bool.true_or]

private theorem pass9777 : (mixedCheck b9777 || distinguishes numericPairs b9777 || distinguishes (singletonReturnSignature [32]) b9777) = true := by
  rw [baseline9777, Bool.true_or]

def b9778 : Bucket := ([6297, 403, 1647], [[12, 5, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1], [12, 9, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9778 : b9778.2.all (fun w => decide (numericShortKey w = b9778.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9778 : (mixedCheck b9778 || distinguishes numericPairs b9778) = true := by
  rw [show mixedCheck b9778 = true from (numericMixedCheck_eq b9778).symm.trans (by decide +kernel : numericMixedCheck b9778 = true), Bool.true_or]

private theorem pass9778 : (mixedCheck b9778 || distinguishes numericPairs b9778 || distinguishes (singletonReturnSignature [32]) b9778) = true := by
  rw [baseline9778, Bool.true_or]

def b9779 : Bucket := ([6298, 386, 1521], [[10, 6, 4, 4, 3, 2, 2, 2, 2, 2], [10, 10, 5, 4, 2, 2, 1, 1, 1, 1]])

private theorem hs9779 : b9779.2.all (fun w => decide (numericShortKey w = b9779.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9779 : (mixedCheck b9779 || distinguishes numericPairs b9779) = true := by
  rw [show mixedCheck b9779 = true from (numericMixedCheck_eq b9779).symm.trans (by decide +kernel : numericMixedCheck b9779 = true), Bool.true_or]

private theorem pass9779 : (mixedCheck b9779 || distinguishes numericPairs b9779 || distinguishes (singletonReturnSignature [32]) b9779) = true := by
  rw [baseline9779, Bool.true_or]

def b9780 : Bucket := ([6299, 376, 1443], [[8, 7, 5, 5, 3, 2, 2, 2, 2, 1]])

private theorem hs9780 : b9780.2.all (fun w => decide (numericShortKey w = b9780.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9780 : (mixedCheck b9780 || distinguishes numericPairs b9780) = true := by
  rw [show mixedCheck b9780 = true from (numericMixedCheck_eq b9780).symm.trans (by decide +kernel : numericMixedCheck b9780 = true), Bool.true_or]

private theorem pass9780 : (mixedCheck b9780 || distinguishes numericPairs b9780 || distinguishes (singletonReturnSignature [32]) b9780) = true := by
  rw [baseline9780, Bool.true_or]

def b9781 : Bucket := ([6299, 384, 1512], [[9, 8, 5, 5, 2, 2, 2, 2, 1, 1]])

private theorem hs9781 : b9781.2.all (fun w => decide (numericShortKey w = b9781.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9781 : (mixedCheck b9781 || distinguishes numericPairs b9781) = true := by
  rw [show mixedCheck b9781 = true from (numericMixedCheck_eq b9781).symm.trans (by decide +kernel : numericMixedCheck b9781 = true), Bool.true_or]

private theorem pass9781 : (mixedCheck b9781 || distinguishes numericPairs b9781 || distinguishes (singletonReturnSignature [32]) b9781) = true := by
  rw [baseline9781, Bool.true_or]

def b9782 : Bucket := ([6299, 406, 1684], [[11, 5, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9782 : b9782.2.all (fun w => decide (numericShortKey w = b9782.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9782 : (mixedCheck b9782 || distinguishes numericPairs b9782) = true := by
  rw [show mixedCheck b9782 = true from (numericMixedCheck_eq b9782).symm.trans (by decide +kernel : numericMixedCheck b9782 = true), Bool.true_or]

private theorem pass9782 : (mixedCheck b9782 || distinguishes numericPairs b9782 || distinguishes (singletonReturnSignature [32]) b9782) = true := by
  rw [baseline9782, Bool.true_or]

def b9783 : Bucket := ([6299, 408, 1692], [[12, 7, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9783 : b9783.2.all (fun w => decide (numericShortKey w = b9783.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9783 : (mixedCheck b9783 || distinguishes numericPairs b9783) = true := by
  rw [show mixedCheck b9783 = true from (numericMixedCheck_eq b9783).symm.trans (by decide +kernel : numericMixedCheck b9783 = true), Bool.true_or]

private theorem pass9783 : (mixedCheck b9783 || distinguishes numericPairs b9783 || distinguishes (singletonReturnSignature [32]) b9783) = true := by
  rw [baseline9783, Bool.true_or]

def b9784 : Bucket := ([6300, 385, 1518], [[9, 8, 7, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs9784 : b9784.2.all (fun w => decide (numericShortKey w = b9784.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9784 : (mixedCheck b9784 || distinguishes numericPairs b9784) = true := by
  rw [show mixedCheck b9784 = true from (numericMixedCheck_eq b9784).symm.trans (by decide +kernel : numericMixedCheck b9784 = true), Bool.true_or]

private theorem pass9784 : (mixedCheck b9784 || distinguishes numericPairs b9784 || distinguishes (singletonReturnSignature [32]) b9784) = true := by
  rw [baseline9784, Bool.true_or]

def b9785 : Bucket := ([6300, 387, 1548], [[8, 5, 4, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs9785 : b9785.2.all (fun w => decide (numericShortKey w = b9785.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9785 : (mixedCheck b9785 || distinguishes numericPairs b9785) = true := by
  rw [show mixedCheck b9785 = true from (numericMixedCheck_eq b9785).symm.trans (by decide +kernel : numericMixedCheck b9785 = true), Bool.true_or]

private theorem pass9785 : (mixedCheck b9785 || distinguishes numericPairs b9785 || distinguishes (singletonReturnSignature [32]) b9785) = true := by
  rw [baseline9785, Bool.true_or]

def b9786 : Bucket := ([6300, 405, 1679], [[11, 7, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9786 : b9786.2.all (fun w => decide (numericShortKey w = b9786.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9786 : (mixedCheck b9786 || distinguishes numericPairs b9786) = true := by
  rw [show mixedCheck b9786 = true from (numericMixedCheck_eq b9786).symm.trans (by decide +kernel : numericMixedCheck b9786 = true), Bool.true_or]

private theorem pass9786 : (mixedCheck b9786 || distinguishes numericPairs b9786 || distinguishes (singletonReturnSignature [32]) b9786) = true := by
  rw [baseline9786, Bool.true_or]

def b9787 : Bucket := ([6301, 386, 1542], [[10, 6, 6, 5, 2, 2, 2, 2, 1, 1], [10, 8, 4, 4, 4, 3, 1, 1, 1, 1]])

private theorem hs9787 : b9787.2.all (fun w => decide (numericShortKey w = b9787.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9787 : (mixedCheck b9787 || distinguishes numericPairs b9787) = true := by
  rw [show mixedCheck b9787 = true from (numericMixedCheck_eq b9787).symm.trans (by decide +kernel : numericMixedCheck b9787 = true), Bool.true_or]

private theorem pass9787 : (mixedCheck b9787 || distinguishes numericPairs b9787 || distinguishes (singletonReturnSignature [32]) b9787) = true := by
  rw [baseline9787, Bool.true_or]

def b9788 : Bucket := ([6301, 390, 1579], [[10, 5, 4, 4, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs9788 : b9788.2.all (fun w => decide (numericShortKey w = b9788.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9788 : (mixedCheck b9788 || distinguishes numericPairs b9788) = true := by
  rw [show mixedCheck b9788 = true from (numericMixedCheck_eq b9788).symm.trans (by decide +kernel : numericMixedCheck b9788 = true), Bool.true_or]

private theorem pass9788 : (mixedCheck b9788 || distinguishes numericPairs b9788 || distinguishes (singletonReturnSignature [32]) b9788) = true := by
  rw [baseline9788, Bool.true_or]

def b9789 : Bucket := ([6302, 377, 1451], [[9, 7, 5, 5, 3, 2, 2, 2, 2], [9, 9, 5, 4, 4, 2, 2, 1, 1]])

private theorem hs9789 : b9789.2.all (fun w => decide (numericShortKey w = b9789.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9789 : (mixedCheck b9789 || distinguishes numericPairs b9789) = true := by
  rw [show mixedCheck b9789 = true from (numericMixedCheck_eq b9789).symm.trans (by decide +kernel : numericMixedCheck b9789 = true), Bool.true_or]

private theorem pass9789 : (mixedCheck b9789 || distinguishes numericPairs b9789 || distinguishes (singletonReturnSignature [32]) b9789) = true := by
  rw [baseline9789, Bool.true_or]

def b9790 : Bucket := ([6302, 393, 1573], [[8, 7, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9790 : b9790.2.all (fun w => decide (numericShortKey w = b9790.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9790 : (mixedCheck b9790 || distinguishes numericPairs b9790) = true := by
  rw [show mixedCheck b9790 = true from (numericMixedCheck_eq b9790).symm.trans (by decide +kernel : numericMixedCheck b9790 = true), Bool.true_or]

private theorem pass9790 : (mixedCheck b9790 || distinguishes numericPairs b9790 || distinguishes (singletonReturnSignature [32]) b9790) = true := by
  rw [baseline9790, Bool.true_or]

def b9791 : Bucket := ([6302, 396, 1584], [[8, 7, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9791 : b9791.2.all (fun w => decide (numericShortKey w = b9791.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9791 : (mixedCheck b9791 || distinguishes numericPairs b9791) = true := by
  rw [show mixedCheck b9791 = true from (numericMixedCheck_eq b9791).symm.trans (by decide +kernel : numericMixedCheck b9791 = true), Bool.true_or]

private theorem pass9791 : (mixedCheck b9791 || distinguishes numericPairs b9791 || distinguishes (singletonReturnSignature [32]) b9791) = true := by
  rw [baseline9791, Bool.true_or]

def b9792 : Bucket := ([6303, 401, 1634], [[10, 8, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9792 : b9792.2.all (fun w => decide (numericShortKey w = b9792.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9792 : (mixedCheck b9792 || distinguishes numericPairs b9792) = true := by
  rw [show mixedCheck b9792 = true from (numericMixedCheck_eq b9792).symm.trans (by decide +kernel : numericMixedCheck b9792 = true), Bool.true_or]

private theorem pass9792 : (mixedCheck b9792 || distinguishes numericPairs b9792 || distinguishes (singletonReturnSignature [32]) b9792) = true := by
  rw [baseline9792, Bool.true_or]

def b9793 : Bucket := ([6303, 402, 1653], [[10, 5, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9793 : b9793.2.all (fun w => decide (numericShortKey w = b9793.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9793 : (mixedCheck b9793 || distinguishes numericPairs b9793) = true := by
  rw [show mixedCheck b9793 = true from (numericMixedCheck_eq b9793).symm.trans (by decide +kernel : numericMixedCheck b9793 = true), Bool.true_or]

private theorem pass9793 : (mixedCheck b9793 || distinguishes numericPairs b9793 || distinguishes (singletonReturnSignature [32]) b9793) = true := by
  rw [baseline9793, Bool.true_or]

def b9794 : Bucket := ([6305, 375, 1431], [[8, 7, 7, 4, 3, 2, 2, 2, 1, 1]])

private theorem hs9794 : b9794.2.all (fun w => decide (numericShortKey w = b9794.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9794 : (mixedCheck b9794 || distinguishes numericPairs b9794) = true := by
  rw [show mixedCheck b9794 = true from (numericMixedCheck_eq b9794).symm.trans (by decide +kernel : numericMixedCheck b9794 = true), Bool.true_or]

private theorem pass9794 : (mixedCheck b9794 || distinguishes numericPairs b9794 || distinguishes (singletonReturnSignature [32]) b9794) = true := by
  rw [baseline9794, Bool.true_or]

def b9795 : Bucket := ([6305, 393, 1565], [[9, 9, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9795 : b9795.2.all (fun w => decide (numericShortKey w = b9795.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9795 : (mixedCheck b9795 || distinguishes numericPairs b9795) = true := by
  rw [show mixedCheck b9795 = true from (numericMixedCheck_eq b9795).symm.trans (by decide +kernel : numericMixedCheck b9795 = true), Bool.true_or]

private theorem pass9795 : (mixedCheck b9795 || distinguishes numericPairs b9795 || distinguishes (singletonReturnSignature [32]) b9795) = true := by
  rw [baseline9795, Bool.true_or]

def b9796 : Bucket := ([6308, 394, 1601], [[10, 7, 5, 4, 4, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9796 : b9796.2.all (fun w => decide (numericShortKey w = b9796.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9796 : (mixedCheck b9796 || distinguishes numericPairs b9796) = true := by
  rw [show mixedCheck b9796 = true from (numericMixedCheck_eq b9796).symm.trans (by decide +kernel : numericMixedCheck b9796 = true), Bool.true_or]

private theorem pass9796 : (mixedCheck b9796 || distinguishes numericPairs b9796 || distinguishes (singletonReturnSignature [32]) b9796) = true := by
  rw [baseline9796, Bool.true_or]

def b9797 : Bucket := ([6309, 389, 1544], [[8, 8, 5, 3, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs9797 : b9797.2.all (fun w => decide (numericShortKey w = b9797.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9797 : (mixedCheck b9797 || distinguishes numericPairs b9797) = true := by
  rw [show mixedCheck b9797 = true from (numericMixedCheck_eq b9797).symm.trans (by decide +kernel : numericMixedCheck b9797 = true), Bool.true_or]

private theorem pass9797 : (mixedCheck b9797 || distinguishes numericPairs b9797 || distinguishes (singletonReturnSignature [32]) b9797) = true := by
  rw [baseline9797, Bool.true_or]

def b9798 : Bucket := ([6309, 391, 1560], [[9, 6, 6, 3, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs9798 : b9798.2.all (fun w => decide (numericShortKey w = b9798.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9798 : (mixedCheck b9798 || distinguishes numericPairs b9798) = true := by
  rw [show mixedCheck b9798 = true from (numericMixedCheck_eq b9798).symm.trans (by decide +kernel : numericMixedCheck b9798 = true), Bool.true_or]

private theorem pass9798 : (mixedCheck b9798 || distinguishes numericPairs b9798 || distinguishes (singletonReturnSignature [32]) b9798) = true := by
  rw [baseline9798, Bool.true_or]

def b9799 : Bucket := ([6309, 405, 1671], [[11, 5, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9799 : b9799.2.all (fun w => decide (numericShortKey w = b9799.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9799 : (mixedCheck b9799 || distinguishes numericPairs b9799) = true := by
  rw [show mixedCheck b9799 = true from (numericMixedCheck_eq b9799).symm.trans (by decide +kernel : numericMixedCheck b9799 = true), Bool.true_or]

private theorem pass9799 : (mixedCheck b9799 || distinguishes numericPairs b9799 || distinguishes (singletonReturnSignature [32]) b9799) = true := by
  rw [baseline9799, Bool.true_or]

def b9800 : Bucket := ([6311, 381, 1487], [[9, 9, 5, 4, 4, 2, 1, 1, 1, 1]])

private theorem hs9800 : b9800.2.all (fun w => decide (numericShortKey w = b9800.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9800 : (mixedCheck b9800 || distinguishes numericPairs b9800) = true := by
  rw [show mixedCheck b9800 = true from (numericMixedCheck_eq b9800).symm.trans (by decide +kernel : numericMixedCheck b9800 = true), Bool.true_or]

private theorem pass9800 : (mixedCheck b9800 || distinguishes numericPairs b9800 || distinguishes (singletonReturnSignature [32]) b9800) = true := by
  rw [baseline9800, Bool.true_or]

def b9801 : Bucket := ([6311, 391, 1568], [[9, 6, 4, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs9801 : b9801.2.all (fun w => decide (numericShortKey w = b9801.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9801 : (mixedCheck b9801 || distinguishes numericPairs b9801) = true := by
  rw [show mixedCheck b9801 = true from (numericMixedCheck_eq b9801).symm.trans (by decide +kernel : numericMixedCheck b9801 = true), Bool.true_or]

private theorem pass9801 : (mixedCheck b9801 || distinguishes numericPairs b9801 || distinguishes (singletonReturnSignature [32]) b9801) = true := by
  rw [baseline9801, Bool.true_or]

def b9802 : Bucket := ([6311, 395, 1580], [[11, 6, 4, 3, 2, 2, 2, 2, 2, 2, 1], [11, 10, 4, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs9802 : b9802.2.all (fun w => decide (numericShortKey w = b9802.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9802 : (mixedCheck b9802 || distinguishes numericPairs b9802) = true := by
  rw [show mixedCheck b9802 = true from (numericMixedCheck_eq b9802).symm.trans (by decide +kernel : numericMixedCheck b9802 = true), Bool.true_or]

private theorem pass9802 : (mixedCheck b9802 || distinguishes numericPairs b9802 || distinguishes (singletonReturnSignature [32]) b9802) = true := by
  rw [baseline9802, Bool.true_or]

def b9803 : Bucket := ([6314, 373, 1425], [[8, 7, 7, 4, 3, 3, 2, 1, 1, 1]])

private theorem hs9803 : b9803.2.all (fun w => decide (numericShortKey w = b9803.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9803 : (mixedCheck b9803 || distinguishes numericPairs b9803) = true := by
  rw [show mixedCheck b9803 = true from (numericMixedCheck_eq b9803).symm.trans (by decide +kernel : numericMixedCheck b9803 = true), Bool.true_or]

private theorem pass9803 : (mixedCheck b9803 || distinguishes numericPairs b9803 || distinguishes (singletonReturnSignature [32]) b9803) = true := by
  rw [baseline9803, Bool.true_or]

def b9804 : Bucket := ([6314, 407, 1701], [[11, 7, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9804 : b9804.2.all (fun w => decide (numericShortKey w = b9804.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9804 : (mixedCheck b9804 || distinguishes numericPairs b9804) = true := by
  rw [show mixedCheck b9804 = true from (numericMixedCheck_eq b9804).symm.trans (by decide +kernel : numericMixedCheck b9804 = true), Bool.true_or]

private theorem pass9804 : (mixedCheck b9804 || distinguishes numericPairs b9804 || distinguishes (singletonReturnSignature [32]) b9804) = true := by
  rw [baseline9804, Bool.true_or]

def b9805 : Bucket := ([6315, 386, 1550], [[9, 5, 5, 5, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs9805 : b9805.2.all (fun w => decide (numericShortKey w = b9805.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9805 : (mixedCheck b9805 || distinguishes numericPairs b9805) = true := by
  rw [show mixedCheck b9805 = true from (numericMixedCheck_eq b9805).symm.trans (by decide +kernel : numericMixedCheck b9805 = true), Bool.true_or]

private theorem pass9805 : (mixedCheck b9805 || distinguishes numericPairs b9805 || distinguishes (singletonReturnSignature [32]) b9805) = true := by
  rw [baseline9805, Bool.true_or]

def b9806 : Bucket := ([6316, 383, 1512], [[8, 7, 5, 4, 4, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs9806 : b9806.2.all (fun w => decide (numericShortKey w = b9806.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9806 : (mixedCheck b9806 || distinguishes numericPairs b9806) = true := by
  rw [show mixedCheck b9806 = true from (numericMixedCheck_eq b9806).symm.trans (by decide +kernel : numericMixedCheck b9806 = true), Bool.true_or]

private theorem pass9806 : (mixedCheck b9806 || distinguishes numericPairs b9806 || distinguishes (singletonReturnSignature [32]) b9806) = true := by
  rw [baseline9806, Bool.true_or]

def b9807 : Bucket := ([6317, 385, 1515], [[8, 6, 6, 3, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs9807 : b9807.2.all (fun w => decide (numericShortKey w = b9807.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9807 : (mixedCheck b9807 || distinguishes numericPairs b9807) = true := by
  rw [show mixedCheck b9807 = true from (numericMixedCheck_eq b9807).symm.trans (by decide +kernel : numericMixedCheck b9807 = true), Bool.true_or]

private theorem pass9807 : (mixedCheck b9807 || distinguishes numericPairs b9807 || distinguishes (singletonReturnSignature [32]) b9807) = true := by
  rw [baseline9807, Bool.true_or]

def b9808 : Bucket := ([6317, 400, 1619], [[9, 6, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9808 : b9808.2.all (fun w => decide (numericShortKey w = b9808.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9808 : (mixedCheck b9808 || distinguishes numericPairs b9808) = true := by
  rw [show mixedCheck b9808 = true from (numericMixedCheck_eq b9808).symm.trans (by decide +kernel : numericMixedCheck b9808 = true), Bool.true_or]

private theorem pass9808 : (mixedCheck b9808 || distinguishes numericPairs b9808 || distinguishes (singletonReturnSignature [32]) b9808) = true := by
  rw [baseline9808, Bool.true_or]

def b9809 : Bucket := ([6318, 380, 1484], [[9, 7, 7, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs9809 : b9809.2.all (fun w => decide (numericShortKey w = b9809.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9809 : (mixedCheck b9809 || distinguishes numericPairs b9809) = true := by
  rw [show mixedCheck b9809 = true from (numericMixedCheck_eq b9809).symm.trans (by decide +kernel : numericMixedCheck b9809 = true), Bool.true_or]

private theorem pass9809 : (mixedCheck b9809 || distinguishes numericPairs b9809 || distinguishes (singletonReturnSignature [32]) b9809) = true := by
  rw [baseline9809, Bool.true_or]

def b9810 : Bucket := ([6319, 372, 1425], [[8, 6, 5, 5, 3, 3, 2, 2, 2, 1]])

private theorem hs9810 : b9810.2.all (fun w => decide (numericShortKey w = b9810.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9810 : (mixedCheck b9810 || distinguishes numericPairs b9810) = true := by
  rw [show mixedCheck b9810 = true from (numericMixedCheck_eq b9810).symm.trans (by decide +kernel : numericMixedCheck b9810 = true), Bool.true_or]

private theorem pass9810 : (mixedCheck b9810 || distinguishes numericPairs b9810 || distinguishes (singletonReturnSignature [32]) b9810) = true := by
  rw [baseline9810, Bool.true_or]

def b9811 : Bucket := ([6320, 377, 1455], [[9, 7, 5, 4, 4, 2, 2, 2, 2], [9, 9, 5, 5, 3, 2, 2, 1, 1]])

private theorem hs9811 : b9811.2.all (fun w => decide (numericShortKey w = b9811.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9811 : (mixedCheck b9811 || distinguishes numericPairs b9811) = true := by
  rw [show mixedCheck b9811 = true from (numericMixedCheck_eq b9811).symm.trans (by decide +kernel : numericMixedCheck b9811 = true), Bool.true_or]

private theorem pass9811 : (mixedCheck b9811 || distinguishes numericPairs b9811 || distinguishes (singletonReturnSignature [32]) b9811) = true := by
  rw [baseline9811, Bool.true_or]

def b9812 : Bucket := ([6320, 391, 1577], [[9, 5, 5, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9812 : b9812.2.all (fun w => decide (numericShortKey w = b9812.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9812 : (mixedCheck b9812 || distinguishes numericPairs b9812) = true := by
  rw [show mixedCheck b9812 = true from (numericMixedCheck_eq b9812).symm.trans (by decide +kernel : numericMixedCheck b9812 = true), Bool.true_or]

private theorem pass9812 : (mixedCheck b9812 || distinguishes numericPairs b9812 || distinguishes (singletonReturnSignature [32]) b9812) = true := by
  rw [baseline9812, Bool.true_or]

def b9813 : Bucket := ([6321, 402, 1660], [[10, 5, 5, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9813 : b9813.2.all (fun w => decide (numericShortKey w = b9813.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9813 : (mixedCheck b9813 || distinguishes numericPairs b9813) = true := by
  rw [show mixedCheck b9813 = true from (numericMixedCheck_eq b9813).symm.trans (by decide +kernel : numericMixedCheck b9813 = true), Bool.true_or]

private theorem pass9813 : (mixedCheck b9813 || distinguishes numericPairs b9813 || distinguishes (singletonReturnSignature [32]) b9813) = true := by
  rw [baseline9813, Bool.true_or]

def b9814 : Bucket := ([6321, 404, 1653], [[10, 6, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9814 : b9814.2.all (fun w => decide (numericShortKey w = b9814.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9814 : (mixedCheck b9814 || distinguishes numericPairs b9814) = true := by
  rw [show mixedCheck b9814 = true from (numericMixedCheck_eq b9814).symm.trans (by decide +kernel : numericMixedCheck b9814 = true), Bool.true_or]

private theorem pass9814 : (mixedCheck b9814 || distinguishes numericPairs b9814 || distinguishes (singletonReturnSignature [32]) b9814) = true := by
  rw [baseline9814, Bool.true_or]

def b9815 : Bucket := ([6321, 408, 1701], [[12, 5, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9815 : b9815.2.all (fun w => decide (numericShortKey w = b9815.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9815 : (mixedCheck b9815 || distinguishes numericPairs b9815) = true := by
  rw [show mixedCheck b9815 = true from (numericMixedCheck_eq b9815).symm.trans (by decide +kernel : numericMixedCheck b9815 = true), Bool.true_or]

private theorem pass9815 : (mixedCheck b9815 || distinguishes numericPairs b9815 || distinguishes (singletonReturnSignature [32]) b9815) = true := by
  rw [baseline9815, Bool.true_or]

def b9816 : Bucket := ([6323, 389, 1546], [[9, 6, 5, 3, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs9816 : b9816.2.all (fun w => decide (numericShortKey w = b9816.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9816 : (mixedCheck b9816 || distinguishes numericPairs b9816) = true := by
  rw [show mixedCheck b9816 = true from (numericMixedCheck_eq b9816).symm.trans (by decide +kernel : numericMixedCheck b9816 = true), Bool.true_or]

private theorem pass9816 : (mixedCheck b9816 || distinguishes numericPairs b9816 || distinguishes (singletonReturnSignature [32]) b9816) = true := by
  rw [baseline9816, Bool.true_or]

def b9817 : Bucket := ([6323, 391, 1541], [[9, 9, 4, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs9817 : b9817.2.all (fun w => decide (numericShortKey w = b9817.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9817 : (mixedCheck b9817 || distinguishes numericPairs b9817) = true := by
  rw [show mixedCheck b9817 = true from (numericMixedCheck_eq b9817).symm.trans (by decide +kernel : numericMixedCheck b9817 = true), Bool.true_or]

private theorem pass9817 : (mixedCheck b9817 || distinguishes numericPairs b9817 || distinguishes (singletonReturnSignature [32]) b9817) = true := by
  rw [baseline9817, Bool.true_or]

def b9818 : Bucket := ([6324, 388, 1536], [[9, 7, 7, 4, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9818 : b9818.2.all (fun w => decide (numericShortKey w = b9818.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9818 : (mixedCheck b9818 || distinguishes numericPairs b9818) = true := by
  rw [show mixedCheck b9818 = true from (numericMixedCheck_eq b9818).symm.trans (by decide +kernel : numericMixedCheck b9818 = true), Bool.true_or]

private theorem pass9818 : (mixedCheck b9818 || distinguishes numericPairs b9818 || distinguishes (singletonReturnSignature [32]) b9818) = true := by
  rw [baseline9818, Bool.true_or]

def b9819 : Bucket := ([6325, 382, 1511], [[8, 6, 4, 4, 4, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs9819 : b9819.2.all (fun w => decide (numericShortKey w = b9819.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9819 : (mixedCheck b9819 || distinguishes numericPairs b9819) = true := by
  rw [show mixedCheck b9819 = true from (numericMixedCheck_eq b9819).symm.trans (by decide +kernel : numericMixedCheck b9819 = true), Bool.true_or]

private theorem pass9819 : (mixedCheck b9819 || distinguishes numericPairs b9819 || distinguishes (singletonReturnSignature [32]) b9819) = true := by
  rw [baseline9819, Bool.true_or]

def b9820 : Bucket := ([6325, 392, 1555], [[10, 7, 4, 3, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs9820 : b9820.2.all (fun w => decide (numericShortKey w = b9820.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9820 : (mixedCheck b9820 || distinguishes numericPairs b9820) = true := by
  rw [show mixedCheck b9820 = true from (numericMixedCheck_eq b9820).symm.trans (by decide +kernel : numericMixedCheck b9820 = true), Bool.true_or]

private theorem pass9820 : (mixedCheck b9820 || distinguishes numericPairs b9820 || distinguishes (singletonReturnSignature [32]) b9820) = true := by
  rw [baseline9820, Bool.true_or]

def b9821 : Bucket := ([6327, 397, 1599], [[9, 6, 6, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9821 : b9821.2.all (fun w => decide (numericShortKey w = b9821.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9821 : (mixedCheck b9821 || distinguishes numericPairs b9821) = true := by
  rw [show mixedCheck b9821 = true from (numericMixedCheck_eq b9821).symm.trans (by decide +kernel : numericMixedCheck b9821 = true), Bool.true_or]

private theorem pass9821 : (mixedCheck b9821 || distinguishes numericPairs b9821 || distinguishes (singletonReturnSignature [32]) b9821) = true := by
  rw [baseline9821, Bool.true_or]

def b9822 : Bucket := ([6328, 383, 1503], [[8, 7, 6, 4, 4, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9822 : b9822.2.all (fun w => decide (numericShortKey w = b9822.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9822 : (mixedCheck b9822 || distinguishes numericPairs b9822) = true := by
  rw [show mixedCheck b9822 = true from (numericMixedCheck_eq b9822).symm.trans (by decide +kernel : numericMixedCheck b9822 = true), Bool.true_or]

private theorem pass9822 : (mixedCheck b9822 || distinguishes numericPairs b9822 || distinguishes (singletonReturnSignature [32]) b9822) = true := by
  rw [baseline9822, Bool.true_or]

def b9823 : Bucket := ([6329, 391, 1573], [[10, 5, 4, 3, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs9823 : b9823.2.all (fun w => decide (numericShortKey w = b9823.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9823 : (mixedCheck b9823 || distinguishes numericPairs b9823) = true := by
  rw [show mixedCheck b9823 = true from (numericMixedCheck_eq b9823).symm.trans (by decide +kernel : numericMixedCheck b9823 = true), Bool.true_or]

private theorem pass9823 : (mixedCheck b9823 || distinguishes numericPairs b9823 || distinguishes (singletonReturnSignature [32]) b9823) = true := by
  rw [baseline9823, Bool.true_or]

def b9824 : Bucket := ([6329, 400, 1610], [[9, 8, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9824 : b9824.2.all (fun w => decide (numericShortKey w = b9824.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9824 : (mixedCheck b9824 || distinguishes numericPairs b9824) = true := by
  rw [show mixedCheck b9824 = true from (numericMixedCheck_eq b9824).symm.trans (by decide +kernel : numericMixedCheck b9824 = true), Bool.true_or]

private theorem pass9824 : (mixedCheck b9824 || distinguishes numericPairs b9824 || distinguishes (singletonReturnSignature [32]) b9824) = true := by
  rw [baseline9824, Bool.true_or]

def b9825 : Bucket := ([6330, 384, 1528], [[8, 6, 4, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs9825 : b9825.2.all (fun w => decide (numericShortKey w = b9825.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9825 : (mixedCheck b9825 || distinguishes numericPairs b9825) = true := by
  rw [show mixedCheck b9825 = true from (numericMixedCheck_eq b9825).symm.trans (by decide +kernel : numericMixedCheck b9825 = true), Bool.true_or]

private theorem pass9825 : (mixedCheck b9825 || distinguishes numericPairs b9825 || distinguishes (singletonReturnSignature [32]) b9825) = true := by
  rw [baseline9825, Bool.true_or]

def b9826 : Bucket := ([6330, 402, 1630], [[10, 7, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9826 : b9826.2.all (fun w => decide (numericShortKey w = b9826.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9826 : (mixedCheck b9826 || distinguishes numericPairs b9826) = true := by
  rw [show mixedCheck b9826 = true from (numericMixedCheck_eq b9826).symm.trans (by decide +kernel : numericMixedCheck b9826 = true), Bool.true_or]

private theorem pass9826 : (mixedCheck b9826 || distinguishes numericPairs b9826 || distinguishes (singletonReturnSignature [32]) b9826) = true := by
  rw [baseline9826, Bool.true_or]

def b9827 : Bucket := ([6331, 386, 1511], [[9, 8, 5, 4, 2, 2, 2, 2, 2, 1]])

private theorem hs9827 : b9827.2.all (fun w => decide (numericShortKey w = b9827.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9827 : (mixedCheck b9827 || distinguishes numericPairs b9827) = true := by
  rw [show mixedCheck b9827 = true from (numericMixedCheck_eq b9827).symm.trans (by decide +kernel : numericMixedCheck b9827 = true), Bool.true_or]

private theorem pass9827 : (mixedCheck b9827 || distinguishes numericPairs b9827 || distinguishes (singletonReturnSignature [32]) b9827) = true := by
  rw [baseline9827, Bool.true_or]

def b9828 : Bucket := ([6333, 384, 1513], [[9, 8, 7, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs9828 : b9828.2.all (fun w => decide (numericShortKey w = b9828.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9828 : (mixedCheck b9828 || distinguishes numericPairs b9828) = true := by
  rw [show mixedCheck b9828 = true from (numericMixedCheck_eq b9828).symm.trans (by decide +kernel : numericMixedCheck b9828 = true), Bool.true_or]

private theorem pass9828 : (mixedCheck b9828 || distinguishes numericPairs b9828 || distinguishes (singletonReturnSignature [32]) b9828) = true := by
  rw [baseline9828, Bool.true_or]

def b9829 : Bucket := ([6333, 402, 1661], [[11, 8, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9829 : b9829.2.all (fun w => decide (numericShortKey w = b9829.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9829 : (mixedCheck b9829 || distinguishes numericPairs b9829) = true := by
  rw [show mixedCheck b9829 = true from (numericMixedCheck_eq b9829).symm.trans (by decide +kernel : numericMixedCheck b9829 = true), Bool.true_or]

private theorem pass9829 : (mixedCheck b9829 || distinguishes numericPairs b9829 || distinguishes (singletonReturnSignature [32]) b9829) = true := by
  rw [baseline9829, Bool.true_or]

def b9830 : Bucket := ([6334, 376, 1462], [[8, 6, 6, 4, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs9830 : b9830.2.all (fun w => decide (numericShortKey w = b9830.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9830 : (mixedCheck b9830 || distinguishes numericPairs b9830) = true := by
  rw [show mixedCheck b9830 = true from (numericMixedCheck_eq b9830).symm.trans (by decide +kernel : numericMixedCheck b9830 = true), Bool.true_or]

private theorem pass9830 : (mixedCheck b9830 || distinguishes numericPairs b9830 || distinguishes (singletonReturnSignature [32]) b9830) = true := by
  rw [baseline9830, Bool.true_or]

def b9831 : Bucket := ([6334, 387, 1536], [[9, 6, 6, 4, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs9831 : b9831.2.all (fun w => decide (numericShortKey w = b9831.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9831 : (mixedCheck b9831 || distinguishes numericPairs b9831) = true := by
  rw [show mixedCheck b9831 = true from (numericMixedCheck_eq b9831).symm.trans (by decide +kernel : numericMixedCheck b9831 = true), Bool.true_or]

private theorem pass9831 : (mixedCheck b9831 || distinguishes numericPairs b9831 || distinguishes (singletonReturnSignature [32]) b9831) = true := by
  rw [baseline9831, Bool.true_or]

def b9832 : Bucket := ([6336, 368, 1410], [[8, 6, 6, 5, 4, 3, 2, 1, 1, 1]])

private theorem hs9832 : b9832.2.all (fun w => decide (numericShortKey w = b9832.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9832 : (mixedCheck b9832 || distinguishes numericPairs b9832) = true := by
  rw [show mixedCheck b9832 = true from (numericMixedCheck_eq b9832).symm.trans (by decide +kernel : numericMixedCheck b9832 = true), Bool.true_or]

private theorem pass9832 : (mixedCheck b9832 || distinguishes numericPairs b9832 || distinguishes (singletonReturnSignature [32]) b9832) = true := by
  rw [baseline9832, Bool.true_or]

def b9833 : Bucket := ([6336, 376, 1449], [[8, 7, 5, 4, 4, 2, 2, 2, 2, 1]])

private theorem hs9833 : b9833.2.all (fun w => decide (numericShortKey w = b9833.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9833 : (mixedCheck b9833 || distinguishes numericPairs b9833) = true := by
  rw [show mixedCheck b9833 = true from (numericMixedCheck_eq b9833).symm.trans (by decide +kernel : numericMixedCheck b9833 = true), Bool.true_or]

private theorem pass9833 : (mixedCheck b9833 || distinguishes numericPairs b9833 || distinguishes (singletonReturnSignature [32]) b9833) = true := by
  rw [baseline9833, Bool.true_or]

def b9834 : Bucket := ([6336, 382, 1494], [[9, 8, 5, 3, 3, 3, 3, 1, 1, 1]])

private theorem hs9834 : b9834.2.all (fun w => decide (numericShortKey w = b9834.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9834 : (mixedCheck b9834 || distinguishes numericPairs b9834) = true := by
  rw [show mixedCheck b9834 = true from (numericMixedCheck_eq b9834).symm.trans (by decide +kernel : numericMixedCheck b9834 = true), Bool.true_or]

private theorem pass9834 : (mixedCheck b9834 || distinguishes numericPairs b9834 || distinguishes (singletonReturnSignature [32]) b9834) = true := by
  rw [baseline9834, Bool.true_or]

def b9835 : Bucket := ([6337, 385, 1514], [[8, 8, 5, 3, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs9835 : b9835.2.all (fun w => decide (numericShortKey w = b9835.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9835 : (mixedCheck b9835 || distinguishes numericPairs b9835) = true := by
  rw [show mixedCheck b9835 = true from (numericMixedCheck_eq b9835).symm.trans (by decide +kernel : numericMixedCheck b9835 = true), Bool.true_or]

private theorem pass9835 : (mixedCheck b9835 || distinguishes numericPairs b9835 || distinguishes (singletonReturnSignature [32]) b9835) = true := by
  rw [baseline9835, Bool.true_or]

def b9836 : Bucket := ([6338, 380, 1488], [[9, 7, 6, 3, 3, 3, 3, 1, 1, 1]])

private theorem hs9836 : b9836.2.all (fun w => decide (numericShortKey w = b9836.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9836 : (mixedCheck b9836 || distinguishes numericPairs b9836) = true := by
  rw [show mixedCheck b9836 = true from (numericMixedCheck_eq b9836).symm.trans (by decide +kernel : numericMixedCheck b9836 = true), Bool.true_or]

private theorem pass9836 : (mixedCheck b9836 || distinguishes numericPairs b9836 || distinguishes (singletonReturnSignature [32]) b9836) = true := by
  rw [baseline9836, Bool.true_or]

def b9837 : Bucket := ([6339, 382, 1517], [[10, 5, 5, 4, 3, 3, 3, 2, 1, 1], [10, 8, 7, 4, 3, 1, 1, 1, 1, 1]])

private theorem hs9837 : b9837.2.all (fun w => decide (numericShortKey w = b9837.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9837 : (mixedCheck b9837 || distinguishes numericPairs b9837) = true := by
  rw [show mixedCheck b9837 = true from (numericMixedCheck_eq b9837).symm.trans (by decide +kernel : numericMixedCheck b9837 = true), Bool.true_or]

private theorem pass9837 : (mixedCheck b9837 || distinguishes numericPairs b9837 || distinguishes (singletonReturnSignature [32]) b9837) = true := by
  rw [baseline9837, Bool.true_or]

def b9838 : Bucket := ([6339, 389, 1544], [[9, 7, 7, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9838 : b9838.2.all (fun w => decide (numericShortKey w = b9838.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9838 : (mixedCheck b9838 || distinguishes numericPairs b9838) = true := by
  rw [show mixedCheck b9838 = true from (numericMixedCheck_eq b9838).symm.trans (by decide +kernel : numericMixedCheck b9838 = true), Bool.true_or]

private theorem pass9838 : (mixedCheck b9838 || distinguishes numericPairs b9838 || distinguishes (singletonReturnSignature [32]) b9838) = true := by
  rw [baseline9838, Bool.true_or]

def b9839 : Bucket := ([6342, 390, 1546], [[9, 7, 7, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs9839 : b9839.2.all (fun w => decide (numericShortKey w = b9839.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9839 : (mixedCheck b9839 || distinguishes numericPairs b9839) = true := by
  rw [show mixedCheck b9839 = true from (numericMixedCheck_eq b9839).symm.trans (by decide +kernel : numericMixedCheck b9839 = true), Bool.true_or]

private theorem pass9839 : (mixedCheck b9839 || distinguishes numericPairs b9839 || distinguishes (singletonReturnSignature [32]) b9839) = true := by
  rw [baseline9839, Bool.true_or]

def b9840 : Bucket := ([6345, 375, 1463], [[8, 6, 4, 4, 3, 3, 3, 2, 2, 1, 1]])

private theorem hs9840 : b9840.2.all (fun w => decide (numericShortKey w = b9840.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9840 : (mixedCheck b9840 || distinguishes numericPairs b9840) = true := by
  rw [show mixedCheck b9840 = true from (numericMixedCheck_eq b9840).symm.trans (by decide +kernel : numericMixedCheck b9840 = true), Bool.true_or]

private theorem pass9840 : (mixedCheck b9840 || distinguishes numericPairs b9840 || distinguishes (singletonReturnSignature [32]) b9840) = true := by
  rw [baseline9840, Bool.true_or]

def b9841 : Bucket := ([6345, 385, 1528], [[8, 6, 4, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs9841 : b9841.2.all (fun w => decide (numericShortKey w = b9841.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9841 : (mixedCheck b9841 || distinguishes numericPairs b9841) = true := by
  rw [show mixedCheck b9841 = true from (numericMixedCheck_eq b9841).symm.trans (by decide +kernel : numericMixedCheck b9841 = true), Bool.true_or]

private theorem pass9841 : (mixedCheck b9841 || distinguishes numericPairs b9841 || distinguishes (singletonReturnSignature [32]) b9841) = true := by
  rw [baseline9841, Bool.true_or]

def b9842 : Bucket := ([6345, 394, 1569], [[9, 8, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs9842 : b9842.2.all (fun w => decide (numericShortKey w = b9842.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9842 : (mixedCheck b9842 || distinguishes numericPairs b9842) = true := by
  rw [show mixedCheck b9842 = true from (numericMixedCheck_eq b9842).symm.trans (by decide +kernel : numericMixedCheck b9842 = true), Bool.true_or]

private theorem pass9842 : (mixedCheck b9842 || distinguishes numericPairs b9842 || distinguishes (singletonReturnSignature [32]) b9842) = true := by
  rw [baseline9842, Bool.true_or]

def b9843 : Bucket := ([6345, 398, 1611], [[10, 9, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9843 : b9843.2.all (fun w => decide (numericShortKey w = b9843.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9843 : (mixedCheck b9843 || distinguishes numericPairs b9843) = true := by
  rw [show mixedCheck b9843 = true from (numericMixedCheck_eq b9843).symm.trans (by decide +kernel : numericMixedCheck b9843 = true), Bool.true_or]

private theorem pass9843 : (mixedCheck b9843 || distinguishes numericPairs b9843 || distinguishes (singletonReturnSignature [32]) b9843) = true := by
  rw [baseline9843, Bool.true_or]

def b9844 : Bucket := ([6345, 407, 1693], [[11, 5, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9844 : b9844.2.all (fun w => decide (numericShortKey w = b9844.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9844 : (mixedCheck b9844 || distinguishes numericPairs b9844) = true := by
  rw [show mixedCheck b9844 = true from (numericMixedCheck_eq b9844).symm.trans (by decide +kernel : numericMixedCheck b9844 = true), Bool.true_or]

private theorem pass9844 : (mixedCheck b9844 || distinguishes numericPairs b9844 || distinguishes (singletonReturnSignature [32]) b9844) = true := by
  rw [baseline9844, Bool.true_or]

def b9845 : Bucket := ([6346, 377, 1474], [[9, 6, 4, 4, 3, 3, 3, 2, 2, 1]])

private theorem hs9845 : b9845.2.all (fun w => decide (numericShortKey w = b9845.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9845 : (mixedCheck b9845 || distinguishes numericPairs b9845) = true := by
  rw [show mixedCheck b9845 = true from (numericMixedCheck_eq b9845).symm.trans (by decide +kernel : numericMixedCheck b9845 = true), Bool.true_or]

private theorem pass9845 : (mixedCheck b9845 || distinguishes numericPairs b9845 || distinguishes (singletonReturnSignature [32]) b9845) = true := by
  rw [baseline9845, Bool.true_or]

def b9846 : Bucket := ([6346, 391, 1556], [[10, 6, 5, 3, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs9846 : b9846.2.all (fun w => decide (numericShortKey w = b9846.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9846 : (mixedCheck b9846 || distinguishes numericPairs b9846) = true := by
  rw [show mixedCheck b9846 = true from (numericMixedCheck_eq b9846).symm.trans (by decide +kernel : numericMixedCheck b9846 = true), Bool.true_or]

private theorem pass9846 : (mixedCheck b9846 || distinguishes numericPairs b9846 || distinguishes (singletonReturnSignature [32]) b9846) = true := by
  rw [baseline9846, Bool.true_or]

def b9847 : Bucket := ([6347, 393, 1555], [[8, 6, 5, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9847 : b9847.2.all (fun w => decide (numericShortKey w = b9847.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9847 : (mixedCheck b9847 || distinguishes numericPairs b9847) = true := by
  rw [show mixedCheck b9847 = true from (numericMixedCheck_eq b9847).symm.trans (by decide +kernel : numericMixedCheck b9847 = true), Bool.true_or]

private theorem pass9847 : (mixedCheck b9847 || distinguishes numericPairs b9847 || distinguishes (singletonReturnSignature [32]) b9847) = true := by
  rw [baseline9847, Bool.true_or]

def b9848 : Bucket := ([6347, 396, 1609], [[9, 6, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9848 : b9848.2.all (fun w => decide (numericShortKey w = b9848.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9848 : (mixedCheck b9848 || distinguishes numericPairs b9848) = true := by
  rw [show mixedCheck b9848 = true from (numericMixedCheck_eq b9848).symm.trans (by decide +kernel : numericMixedCheck b9848 = true), Bool.true_or]

private theorem pass9848 : (mixedCheck b9848 || distinguishes numericPairs b9848 || distinguishes (singletonReturnSignature [32]) b9848) = true := by
  rw [baseline9848, Bool.true_or]

def b9849 : Bucket := ([6349, 371, 1437], [[8, 6, 5, 4, 4, 4, 2, 1, 1, 1, 1]])

private theorem hs9849 : b9849.2.all (fun w => decide (numericShortKey w = b9849.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9849 : (mixedCheck b9849 || distinguishes numericPairs b9849) = true := by
  rw [show mixedCheck b9849 = true from (numericMixedCheck_eq b9849).symm.trans (by decide +kernel : numericMixedCheck b9849 = true), Bool.true_or]

private theorem pass9849 : (mixedCheck b9849 || distinguishes numericPairs b9849 || distinguishes (singletonReturnSignature [32]) b9849) = true := by
  rw [baseline9849, Bool.true_or]

def b9850 : Bucket := ([6350, 381, 1492], [[9, 9, 5, 5, 3, 2, 1, 1, 1, 1]])

private theorem hs9850 : b9850.2.all (fun w => decide (numericShortKey w = b9850.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9850 : (mixedCheck b9850 || distinguishes numericPairs b9850) = true := by
  rw [show mixedCheck b9850 = true from (numericMixedCheck_eq b9850).symm.trans (by decide +kernel : numericMixedCheck b9850 = true), Bool.true_or]

private theorem pass9850 : (mixedCheck b9850 || distinguishes numericPairs b9850 || distinguishes (singletonReturnSignature [32]) b9850) = true := by
  rw [baseline9850, Bool.true_or]

def b9851 : Bucket := ([6351, 375, 1468], [[9, 6, 4, 4, 4, 3, 3, 2, 1, 1]])

private theorem hs9851 : b9851.2.all (fun w => decide (numericShortKey w = b9851.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9851 : (mixedCheck b9851 || distinguishes numericPairs b9851) = true := by
  rw [show mixedCheck b9851 = true from (numericMixedCheck_eq b9851).symm.trans (by decide +kernel : numericMixedCheck b9851 = true), Bool.true_or]

private theorem pass9851 : (mixedCheck b9851 || distinguishes numericPairs b9851 || distinguishes (singletonReturnSignature [32]) b9851) = true := by
  rw [baseline9851, Bool.true_or]

def b9852 : Bucket := ([6351, 387, 1526], [[10, 6, 5, 3, 3, 2, 2, 2, 2, 2], [10, 10, 5, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs9852 : b9852.2.all (fun w => decide (numericShortKey w = b9852.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9852 : (mixedCheck b9852 || distinguishes numericPairs b9852) = true := by
  rw [show mixedCheck b9852 = true from (numericMixedCheck_eq b9852).symm.trans (by decide +kernel : numericMixedCheck b9852 = true), Bool.true_or]

private theorem pass9852 : (mixedCheck b9852 || distinguishes numericPairs b9852 || distinguishes (singletonReturnSignature [32]) b9852) = true := by
  rw [baseline9852, Bool.true_or]

def b9853 : Bucket := ([6353, 384, 1515], [[9, 8, 4, 4, 4, 2, 2, 2, 1, 1]])

private theorem hs9853 : b9853.2.all (fun w => decide (numericShortKey w = b9853.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9853 : (mixedCheck b9853 || distinguishes numericPairs b9853) = true := by
  rw [show mixedCheck b9853 = true from (numericMixedCheck_eq b9853).symm.trans (by decide +kernel : numericMixedCheck b9853 = true), Bool.true_or]

private theorem pass9853 : (mixedCheck b9853 || distinguishes numericPairs b9853 || distinguishes (singletonReturnSignature [32]) b9853) = true := by
  rw [baseline9853, Bool.true_or]

def b9854 : Bucket := ([6355, 384, 1511], [[9, 9, 6, 4, 2, 2, 2, 1, 1, 1]])

private theorem hs9854 : b9854.2.all (fun w => decide (numericShortKey w = b9854.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9854 : (mixedCheck b9854 || distinguishes numericPairs b9854) = true := by
  rw [show mixedCheck b9854 = true from (numericMixedCheck_eq b9854).symm.trans (by decide +kernel : numericMixedCheck b9854 = true), Bool.true_or]

private theorem pass9854 : (mixedCheck b9854 || distinguishes numericPairs b9854 || distinguishes (singletonReturnSignature [32]) b9854) = true := by
  rw [baseline9854, Bool.true_or]

def b9855 : Bucket := ([6355, 399, 1649], [[11, 5, 5, 4, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs9855 : b9855.2.all (fun w => decide (numericShortKey w = b9855.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9855 : (mixedCheck b9855 || distinguishes numericPairs b9855) = true := by
  rw [show mixedCheck b9855 = true from (numericMixedCheck_eq b9855).symm.trans (by decide +kernel : numericMixedCheck b9855 = true), Bool.true_or]

private theorem pass9855 : (mixedCheck b9855 || distinguishes numericPairs b9855 || distinguishes (singletonReturnSignature [32]) b9855) = true := by
  rw [baseline9855, Bool.true_or]

def chunk76 : List Bucket := [b9728, b9729, b9730, b9731, b9732, b9733, b9734, b9735, b9736, b9737, b9738, b9739, b9740, b9741, b9742, b9743, b9744, b9745, b9746, b9747, b9748, b9749, b9750, b9751, b9752, b9753, b9754, b9755, b9756, b9757, b9758, b9759, b9760, b9761, b9762, b9763, b9764, b9765, b9766, b9767, b9768, b9769, b9770, b9771, b9772, b9773, b9774, b9775, b9776, b9777, b9778, b9779, b9780, b9781, b9782, b9783, b9784, b9785, b9786, b9787, b9788, b9789, b9790, b9791, b9792, b9793, b9794, b9795, b9796, b9797, b9798, b9799, b9800, b9801, b9802, b9803, b9804, b9805, b9806, b9807, b9808, b9809, b9810, b9811, b9812, b9813, b9814, b9815, b9816, b9817, b9818, b9819, b9820, b9821, b9822, b9823, b9824, b9825, b9826, b9827, b9828, b9829, b9830, b9831, b9832, b9833, b9834, b9835, b9836, b9837, b9838, b9839, b9840, b9841, b9842, b9843, b9844, b9845, b9846, b9847, b9848, b9849, b9850, b9851, b9852, b9853, b9854, b9855]

theorem chunk76_checks : chunk76.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnSignature [32]) g) = true := by
  simp only [chunk76, List.all_cons, List.all_nil, Bool.true_and, pass9728, pass9729, pass9730, pass9731, pass9732, pass9733, pass9734, pass9735, pass9736, pass9737, pass9738, pass9739, pass9740, pass9741, pass9742, pass9743, pass9744, pass9745, pass9746, pass9747, pass9748, pass9749, pass9750, pass9751, pass9752, pass9753, pass9754, pass9755, pass9756, pass9757, pass9758, pass9759, pass9760, pass9761, pass9762, pass9763, pass9764, pass9765, pass9766, pass9767, pass9768, pass9769, pass9770, pass9771, pass9772, pass9773, pass9774, pass9775, pass9776, pass9777, pass9778, pass9779, pass9780, pass9781, pass9782, pass9783, pass9784, pass9785, pass9786, pass9787, pass9788, pass9789, pass9790, pass9791, pass9792, pass9793, pass9794, pass9795, pass9796, pass9797, pass9798, pass9799, pass9800, pass9801, pass9802, pass9803, pass9804, pass9805, pass9806, pass9807, pass9808, pass9809, pass9810, pass9811, pass9812, pass9813, pass9814, pass9815, pass9816, pass9817, pass9818, pass9819, pass9820, pass9821, pass9822, pass9823, pass9824, pass9825, pass9826, pass9827, pass9828, pass9829, pass9830, pass9831, pass9832, pass9833, pass9834, pass9835, pass9836, pass9837, pass9838, pass9839, pass9840, pass9841, pass9842, pass9843, pass9844, pass9845, pass9846, pass9847, pass9848, pass9849, pass9850, pass9851, pass9852, pass9853, pass9854, pass9855]

theorem chunk76_keys : chunk76.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk76, List.all_cons, List.all_nil, Bool.true_and, hs9728, hs9729, hs9730, hs9731, hs9732, hs9733, hs9734, hs9735, hs9736, hs9737, hs9738, hs9739, hs9740, hs9741, hs9742, hs9743, hs9744, hs9745, hs9746, hs9747, hs9748, hs9749, hs9750, hs9751, hs9752, hs9753, hs9754, hs9755, hs9756, hs9757, hs9758, hs9759, hs9760, hs9761, hs9762, hs9763, hs9764, hs9765, hs9766, hs9767, hs9768, hs9769, hs9770, hs9771, hs9772, hs9773, hs9774, hs9775, hs9776, hs9777, hs9778, hs9779, hs9780, hs9781, hs9782, hs9783, hs9784, hs9785, hs9786, hs9787, hs9788, hs9789, hs9790, hs9791, hs9792, hs9793, hs9794, hs9795, hs9796, hs9797, hs9798, hs9799, hs9800, hs9801, hs9802, hs9803, hs9804, hs9805, hs9806, hs9807, hs9808, hs9809, hs9810, hs9811, hs9812, hs9813, hs9814, hs9815, hs9816, hs9817, hs9818, hs9819, hs9820, hs9821, hs9822, hs9823, hs9824, hs9825, hs9826, hs9827, hs9828, hs9829, hs9830, hs9831, hs9832, hs9833, hs9834, hs9835, hs9836, hs9837, hs9838, hs9839, hs9840, hs9841, hs9842, hs9843, hs9844, hs9845, hs9846, hs9847, hs9848, hs9849, hs9850, hs9851, hs9852, hs9853, hs9854, hs9855]

end AllDiagrams.NumericCompact37
