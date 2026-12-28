import ReturnFeature

import ListCornerPeriodComparison

import MemoKey

namespace AllDiagrams.NumericCompact37

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b5760 : Bucket := ([4281, 376, 1364], [[10, 10, 7, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs5760 : b5760.2.all (fun w => decide (numericShortKey w = b5760.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5760 : (mixedCheck b5760 || distinguishes numericPairs b5760) = true := by
  rw [show mixedCheck b5760 = true from (numericMixedCheck_eq b5760).symm.trans (by decide +kernel : numericMixedCheck b5760 = true), Bool.true_or]

private theorem pass5760 : (mixedCheck b5760 || distinguishes numericPairs b5760 || distinguishes (singletonReturnSignature [32]) b5760) = true := by
  rw [baseline5760, Bool.true_or]

def b5761 : Bucket := ([4281, 382, 1381], [[8, 8, 4, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs5761 : b5761.2.all (fun w => decide (numericShortKey w = b5761.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5761 : (mixedCheck b5761 || distinguishes numericPairs b5761) = true := by
  rw [show mixedCheck b5761 = true from (numericMixedCheck_eq b5761).symm.trans (by decide +kernel : numericMixedCheck b5761 = true), Bool.true_or]

private theorem pass5761 : (mixedCheck b5761 || distinguishes numericPairs b5761 || distinguishes (singletonReturnSignature [32]) b5761) = true := by
  rw [baseline5761, Bool.true_or]

def b5762 : Bucket := ([4282, 365, 1298], [[8, 6, 6, 6, 4, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5762 : b5762.2.all (fun w => decide (numericShortKey w = b5762.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5762 : (mixedCheck b5762 || distinguishes numericPairs b5762) = true := by
  rw [show mixedCheck b5762 = true from (numericMixedCheck_eq b5762).symm.trans (by decide +kernel : numericMixedCheck b5762 = true), Bool.true_or]

private theorem pass5762 : (mixedCheck b5762 || distinguishes numericPairs b5762 || distinguishes (singletonReturnSignature [32]) b5762) = true := by
  rw [baseline5762, Bool.true_or]

def b5763 : Bucket := ([4283, 366, 1291], [[6, 5, 4, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5763 : b5763.2.all (fun w => decide (numericShortKey w = b5763.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5763 : (mixedCheck b5763 || distinguishes numericPairs b5763) = true := by
  rw [show mixedCheck b5763 = true from (numericMixedCheck_eq b5763).symm.trans (by decide +kernel : numericMixedCheck b5763 = true), Bool.true_or]

private theorem pass5763 : (mixedCheck b5763 || distinguishes numericPairs b5763 || distinguishes (singletonReturnSignature [32]) b5763) = true := by
  rw [baseline5763, Bool.true_or]

def b5764 : Bucket := ([4284, 376, 1396], [[11, 5, 5, 5, 5, 1, 1, 1, 1, 1, 1]])

private theorem hs5764 : b5764.2.all (fun w => decide (numericShortKey w = b5764.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5764 : (mixedCheck b5764 || distinguishes numericPairs b5764) = true := by
  rw [show mixedCheck b5764 = true from (numericMixedCheck_eq b5764).symm.trans (by decide +kernel : numericMixedCheck b5764 = true), Bool.true_or]

private theorem pass5764 : (mixedCheck b5764 || distinguishes numericPairs b5764 || distinguishes (singletonReturnSignature [32]) b5764) = true := by
  rw [baseline5764, Bool.true_or]

def b5765 : Bucket := ([4284, 388, 1396], [[8, 7, 6, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5765 : b5765.2.all (fun w => decide (numericShortKey w = b5765.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5765 : (mixedCheck b5765 || distinguishes numericPairs b5765) = true := by
  rw [show mixedCheck b5765 = true from (numericMixedCheck_eq b5765).symm.trans (by decide +kernel : numericMixedCheck b5765 = true), Bool.true_or]

private theorem pass5765 : (mixedCheck b5765 || distinguishes numericPairs b5765 || distinguishes (singletonReturnSignature [32]) b5765) = true := by
  rw [baseline5765, Bool.true_or]

def b5766 : Bucket := ([4284, 388, 1432], [[8, 7, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5766 : b5766.2.all (fun w => decide (numericShortKey w = b5766.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5766 : (mixedCheck b5766 || distinguishes numericPairs b5766) = true := by
  rw [show mixedCheck b5766 = true from (numericMixedCheck_eq b5766).symm.trans (by decide +kernel : numericMixedCheck b5766 = true), Bool.true_or]

private theorem pass5766 : (mixedCheck b5766 || distinguishes numericPairs b5766 || distinguishes (singletonReturnSignature [32]) b5766) = true := by
  rw [baseline5766, Bool.true_or]

def b5767 : Bucket := ([4285, 354, 1214], [[6, 5, 5, 4, 3, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs5767 : b5767.2.all (fun w => decide (numericShortKey w = b5767.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5767 : (mixedCheck b5767 || distinguishes numericPairs b5767) = true := by
  rw [show mixedCheck b5767 = true from (numericMixedCheck_eq b5767).symm.trans (by decide +kernel : numericMixedCheck b5767 = true), Bool.true_or]

private theorem pass5767 : (mixedCheck b5767 || distinguishes numericPairs b5767 || distinguishes (singletonReturnSignature [32]) b5767) = true := by
  rw [baseline5767, Bool.true_or]

def b5768 : Bucket := ([4285, 357, 1230], [[7, 7, 6, 3, 3, 3, 3, 3, 1, 1]])

private theorem hs5768 : b5768.2.all (fun w => decide (numericShortKey w = b5768.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5768 : (mixedCheck b5768 || distinguishes numericPairs b5768) = true := by
  rw [show mixedCheck b5768 = true from (numericMixedCheck_eq b5768).symm.trans (by decide +kernel : numericMixedCheck b5768 = true), Bool.true_or]

private theorem pass5768 : (mixedCheck b5768 || distinguishes numericPairs b5768 || distinguishes (singletonReturnSignature [32]) b5768) = true := by
  rw [baseline5768, Bool.true_or]

def b5769 : Bucket := ([4285, 368, 1346], [[8, 4, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs5769 : b5769.2.all (fun w => decide (numericShortKey w = b5769.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5769 : (mixedCheck b5769 || distinguishes numericPairs b5769) = true := by
  rw [show mixedCheck b5769 = true from (numericMixedCheck_eq b5769).symm.trans (by decide +kernel : numericMixedCheck b5769 = true), Bool.true_or]

private theorem pass5769 : (mixedCheck b5769 || distinguishes numericPairs b5769 || distinguishes (singletonReturnSignature [32]) b5769) = true := by
  rw [baseline5769, Bool.true_or]

def b5770 : Bucket := ([4286, 349, 1181], [[7, 7, 5, 5, 3, 3, 3, 3, 1]])

private theorem hs5770 : b5770.2.all (fun w => decide (numericShortKey w = b5770.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5770 : (mixedCheck b5770 || distinguishes numericPairs b5770) = true := by
  rw [show mixedCheck b5770 = true from (numericMixedCheck_eq b5770).symm.trans (by decide +kernel : numericMixedCheck b5770 = true), Bool.true_or]

private theorem pass5770 : (mixedCheck b5770 || distinguishes numericPairs b5770 || distinguishes (singletonReturnSignature [32]) b5770) = true := by
  rw [baseline5770, Bool.true_or]

def b5771 : Bucket := ([4286, 360, 1245], [[6, 6, 5, 4, 3, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs5771 : b5771.2.all (fun w => decide (numericShortKey w = b5771.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5771 : (mixedCheck b5771 || distinguishes numericPairs b5771) = true := by
  rw [show mixedCheck b5771 = true from (numericMixedCheck_eq b5771).symm.trans (by decide +kernel : numericMixedCheck b5771 = true), Bool.true_or]

private theorem pass5771 : (mixedCheck b5771 || distinguishes numericPairs b5771 || distinguishes (singletonReturnSignature [32]) b5771) = true := by
  rw [baseline5771, Bool.true_or]

def b5772 : Bucket := ([4286, 378, 1396], [[10, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs5772 : b5772.2.all (fun w => decide (numericShortKey w = b5772.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5772 : (mixedCheck b5772 || distinguishes numericPairs b5772) = true := by
  rw [show mixedCheck b5772 = true from (numericMixedCheck_eq b5772).symm.trans (by decide +kernel : numericMixedCheck b5772 = true), Bool.true_or]

private theorem pass5772 : (mixedCheck b5772 || distinguishes numericPairs b5772 || distinguishes (singletonReturnSignature [32]) b5772) = true := by
  rw [baseline5772, Bool.true_or]

def b5773 : Bucket := ([4287, 354, 1239], [[6, 6, 4, 4, 3, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs5773 : b5773.2.all (fun w => decide (numericShortKey w = b5773.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5773 : (mixedCheck b5773 || distinguishes numericPairs b5773) = true := by
  rw [show mixedCheck b5773 = true from (numericMixedCheck_eq b5773).symm.trans (by decide +kernel : numericMixedCheck b5773 = true), Bool.true_or]

private theorem pass5773 : (mixedCheck b5773 || distinguishes numericPairs b5773 || distinguishes (singletonReturnSignature [32]) b5773) = true := by
  rw [baseline5773, Bool.true_or]

def b5774 : Bucket := ([4287, 356, 1223], [[6, 5, 5, 5, 3, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs5774 : b5774.2.all (fun w => decide (numericShortKey w = b5774.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5774 : (mixedCheck b5774 || distinguishes numericPairs b5774) = true := by
  rw [show mixedCheck b5774 = true from (numericMixedCheck_eq b5774).symm.trans (by decide +kernel : numericMixedCheck b5774 = true), Bool.true_or]

private theorem pass5774 : (mixedCheck b5774 || distinguishes numericPairs b5774 || distinguishes (singletonReturnSignature [32]) b5774) = true := by
  rw [baseline5774, Bool.true_or]

def b5775 : Bucket := ([4287, 358, 1257], [[6, 5, 5, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs5775 : b5775.2.all (fun w => decide (numericShortKey w = b5775.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5775 : (mixedCheck b5775 || distinguishes numericPairs b5775) = true := by
  rw [show mixedCheck b5775 = true from (numericMixedCheck_eq b5775).symm.trans (by decide +kernel : numericMixedCheck b5775 = true), Bool.true_or]

private theorem pass5775 : (mixedCheck b5775 || distinguishes numericPairs b5775 || distinguishes (singletonReturnSignature [32]) b5775) = true := by
  rw [baseline5775, Bool.true_or]

def b5776 : Bucket := ([4288, 380, 1418], [[9, 4, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5776 : b5776.2.all (fun w => decide (numericShortKey w = b5776.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5776 : (mixedCheck b5776 || distinguishes numericPairs b5776) = true := by
  rw [show mixedCheck b5776 = true from (numericMixedCheck_eq b5776).symm.trans (by decide +kernel : numericMixedCheck b5776 = true), Bool.true_or]

private theorem pass5776 : (mixedCheck b5776 || distinguishes numericPairs b5776 || distinguishes (singletonReturnSignature [32]) b5776) = true := by
  rw [baseline5776, Bool.true_or]

def b5777 : Bucket := ([4288, 395, 1490], [[11, 6, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5777 : b5777.2.all (fun w => decide (numericShortKey w = b5777.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5777 : (mixedCheck b5777 || distinguishes numericPairs b5777) = true := by
  rw [show mixedCheck b5777 = true from (numericMixedCheck_eq b5777).symm.trans (by decide +kernel : numericMixedCheck b5777 = true), Bool.true_or]

private theorem pass5777 : (mixedCheck b5777 || distinguishes numericPairs b5777 || distinguishes (singletonReturnSignature [32]) b5777) = true := by
  rw [baseline5777, Bool.true_or]

def b5778 : Bucket := ([4289, 364, 1289], [[6, 6, 4, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs5778 : b5778.2.all (fun w => decide (numericShortKey w = b5778.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5778 : (mixedCheck b5778 || distinguishes numericPairs b5778) = true := by
  rw [show mixedCheck b5778 = true from (numericMixedCheck_eq b5778).symm.trans (by decide +kernel : numericMixedCheck b5778 = true), Bool.true_or]

private theorem pass5778 : (mixedCheck b5778 || distinguishes numericPairs b5778 || distinguishes (singletonReturnSignature [32]) b5778) = true := by
  rw [baseline5778, Bool.true_or]

def b5779 : Bucket := ([4289, 367, 1301], [[6, 5, 5, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5779 : b5779.2.all (fun w => decide (numericShortKey w = b5779.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5779 : (mixedCheck b5779 || distinguishes numericPairs b5779) = true := by
  rw [show mixedCheck b5779 = true from (numericMixedCheck_eq b5779).symm.trans (by decide +kernel : numericMixedCheck b5779 = true), Bool.true_or]

private theorem pass5779 : (mixedCheck b5779 || distinguishes numericPairs b5779 || distinguishes (singletonReturnSignature [32]) b5779) = true := by
  rw [baseline5779, Bool.true_or]

def b5780 : Bucket := ([4289, 370, 1319], [[9, 6, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs5780 : b5780.2.all (fun w => decide (numericShortKey w = b5780.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5780 : (mixedCheck b5780 || distinguishes numericPairs b5780) = true := by
  rw [show mixedCheck b5780 = true from (numericMixedCheck_eq b5780).symm.trans (by decide +kernel : numericMixedCheck b5780 = true), Bool.true_or]

private theorem pass5780 : (mixedCheck b5780 || distinguishes numericPairs b5780 || distinguishes (singletonReturnSignature [32]) b5780) = true := by
  rw [baseline5780, Bool.true_or]

def b5781 : Bucket := ([4290, 352, 1207], [[8, 8, 5, 5, 5, 2, 2, 2]])

private theorem hs5781 : b5781.2.all (fun w => decide (numericShortKey w = b5781.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5781 : (mixedCheck b5781 || distinguishes numericPairs b5781) = true := by
  rw [show mixedCheck b5781 = true from (numericMixedCheck_eq b5781).symm.trans (by decide +kernel : numericMixedCheck b5781 = true), Bool.true_or]

private theorem pass5781 : (mixedCheck b5781 || distinguishes numericPairs b5781 || distinguishes (singletonReturnSignature [32]) b5781) = true := by
  rw [baseline5781, Bool.true_or]

def b5782 : Bucket := ([4290, 360, 1260], [[6, 6, 6, 5, 4, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs5782 : b5782.2.all (fun w => decide (numericShortKey w = b5782.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5782 : (mixedCheck b5782 || distinguishes numericPairs b5782) = true := by
  rw [show mixedCheck b5782 = true from (numericMixedCheck_eq b5782).symm.trans (by decide +kernel : numericMixedCheck b5782 = true), Bool.true_or]

private theorem pass5782 : (mixedCheck b5782 || distinguishes numericPairs b5782 || distinguishes (singletonReturnSignature [32]) b5782) = true := by
  rw [baseline5782, Bool.true_or]

def b5783 : Bucket := ([4291, 361, 1276], [[6, 5, 4, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs5783 : b5783.2.all (fun w => decide (numericShortKey w = b5783.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5783 : (mixedCheck b5783 || distinguishes numericPairs b5783) = true := by
  rw [show mixedCheck b5783 = true from (numericMixedCheck_eq b5783).symm.trans (by decide +kernel : numericMixedCheck b5783 = true), Bool.true_or]

private theorem pass5783 : (mixedCheck b5783 || distinguishes numericPairs b5783 || distinguishes (singletonReturnSignature [32]) b5783) = true := by
  rw [baseline5783, Bool.true_or]

def b5784 : Bucket := ([4291, 373, 1358], [[10, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2]])

private theorem hs5784 : b5784.2.all (fun w => decide (numericShortKey w = b5784.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5784 : (mixedCheck b5784 || distinguishes numericPairs b5784) = true := by
  rw [show mixedCheck b5784 = true from (numericMixedCheck_eq b5784).symm.trans (by decide +kernel : numericMixedCheck b5784 = true), Bool.true_or]

private theorem pass5784 : (mixedCheck b5784 || distinguishes numericPairs b5784 || distinguishes (singletonReturnSignature [32]) b5784) = true := by
  rw [baseline5784, Bool.true_or]

def b5785 : Bucket := ([4291, 374, 1326], [[7, 5, 4, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5785 : b5785.2.all (fun w => decide (numericShortKey w = b5785.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5785 : (mixedCheck b5785 || distinguishes numericPairs b5785) = true := by
  rw [show mixedCheck b5785 = true from (numericMixedCheck_eq b5785).symm.trans (by decide +kernel : numericMixedCheck b5785 = true), Bool.true_or]

private theorem pass5785 : (mixedCheck b5785 || distinguishes numericPairs b5785 || distinguishes (singletonReturnSignature [32]) b5785) = true := by
  rw [baseline5785, Bool.true_or]

def b5786 : Bucket := ([4291, 388, 1399], [[9, 5, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5786 : b5786.2.all (fun w => decide (numericShortKey w = b5786.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5786 : (mixedCheck b5786 || distinguishes numericPairs b5786) = true := by
  rw [show mixedCheck b5786 = true from (numericMixedCheck_eq b5786).symm.trans (by decide +kernel : numericMixedCheck b5786 = true), Bool.true_or]

private theorem pass5786 : (mixedCheck b5786 || distinguishes numericPairs b5786 || distinguishes (singletonReturnSignature [32]) b5786) = true := by
  rw [baseline5786, Bool.true_or]

def b5787 : Bucket := ([4292, 369, 1296], [[6, 5, 4, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5787 : b5787.2.all (fun w => decide (numericShortKey w = b5787.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5787 : (mixedCheck b5787 || distinguishes numericPairs b5787) = true := by
  rw [show mixedCheck b5787 = true from (numericMixedCheck_eq b5787).symm.trans (by decide +kernel : numericMixedCheck b5787 = true), Bool.true_or]

private theorem pass5787 : (mixedCheck b5787 || distinguishes numericPairs b5787 || distinguishes (singletonReturnSignature [32]) b5787) = true := by
  rw [baseline5787, Bool.true_or]

def b5788 : Bucket := ([4292, 375, 1335], [[7, 7, 7, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5788 : b5788.2.all (fun w => decide (numericShortKey w = b5788.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5788 : (mixedCheck b5788 || distinguishes numericPairs b5788) = true := by
  rw [show mixedCheck b5788 = true from (numericMixedCheck_eq b5788).symm.trans (by decide +kernel : numericMixedCheck b5788 = true), Bool.true_or]

private theorem pass5788 : (mixedCheck b5788 || distinguishes numericPairs b5788 || distinguishes (singletonReturnSignature [32]) b5788) = true := by
  rw [baseline5788, Bool.true_or]

def b5789 : Bucket := ([4292, 385, 1418], [[10, 10, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5789 : b5789.2.all (fun w => decide (numericShortKey w = b5789.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5789 : (mixedCheck b5789 || distinguishes numericPairs b5789) = true := by
  rw [show mixedCheck b5789 = true from (numericMixedCheck_eq b5789).symm.trans (by decide +kernel : numericMixedCheck b5789 = true), Bool.true_or]

private theorem pass5789 : (mixedCheck b5789 || distinguishes numericPairs b5789 || distinguishes (singletonReturnSignature [32]) b5789) = true := by
  rw [baseline5789, Bool.true_or]

def b5790 : Bucket := ([4292, 387, 1419], [[9, 5, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5790 : b5790.2.all (fun w => decide (numericShortKey w = b5790.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5790 : (mixedCheck b5790 || distinguishes numericPairs b5790) = true := by
  rw [show mixedCheck b5790 = true from (numericMixedCheck_eq b5790).symm.trans (by decide +kernel : numericMixedCheck b5790 = true), Bool.true_or]

private theorem pass5790 : (mixedCheck b5790 || distinguishes numericPairs b5790 || distinguishes (singletonReturnSignature [32]) b5790) = true := by
  rw [baseline5790, Bool.true_or]

def b5791 : Bucket := ([4293, 355, 1219], [[8, 6, 6, 3, 3, 3, 3, 3, 2]])

private theorem hs5791 : b5791.2.all (fun w => decide (numericShortKey w = b5791.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5791 : (mixedCheck b5791 || distinguishes numericPairs b5791) = true := by
  rw [show mixedCheck b5791 = true from (numericMixedCheck_eq b5791).symm.trans (by decide +kernel : numericMixedCheck b5791 = true), Bool.true_or]

private theorem pass5791 : (mixedCheck b5791 || distinguishes numericPairs b5791 || distinguishes (singletonReturnSignature [32]) b5791) = true := by
  rw [baseline5791, Bool.true_or]

def b5792 : Bucket := ([4293, 367, 1312], [[9, 7, 3, 3, 3, 3, 3, 3, 2, 1]])

private theorem hs5792 : b5792.2.all (fun w => decide (numericShortKey w = b5792.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5792 : (mixedCheck b5792 || distinguishes numericPairs b5792) = true := by
  rw [show mixedCheck b5792 = true from (numericMixedCheck_eq b5792).symm.trans (by decide +kernel : numericMixedCheck b5792 = true), Bool.true_or]

private theorem pass5792 : (mixedCheck b5792 || distinguishes numericPairs b5792 || distinguishes (singletonReturnSignature [32]) b5792) = true := by
  rw [baseline5792, Bool.true_or]

def b5793 : Bucket := ([4293, 376, 1393], [[8, 4, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5793 : b5793.2.all (fun w => decide (numericShortKey w = b5793.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5793 : (mixedCheck b5793 || distinguishes numericPairs b5793) = true := by
  rw [show mixedCheck b5793 = true from (numericMixedCheck_eq b5793).symm.trans (by decide +kernel : numericMixedCheck b5793 = true), Bool.true_or]

private theorem pass5793 : (mixedCheck b5793 || distinguishes numericPairs b5793 || distinguishes (singletonReturnSignature [32]) b5793) = true := by
  rw [baseline5793, Bool.true_or]

def b5794 : Bucket := ([4294, 378, 1358], [[8, 7, 6, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs5794 : b5794.2.all (fun w => decide (numericShortKey w = b5794.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5794 : (mixedCheck b5794 || distinguishes numericPairs b5794) = true := by
  rw [show mixedCheck b5794 = true from (numericMixedCheck_eq b5794).symm.trans (by decide +kernel : numericMixedCheck b5794 = true), Bool.true_or]

private theorem pass5794 : (mixedCheck b5794 || distinguishes numericPairs b5794 || distinguishes (singletonReturnSignature [32]) b5794) = true := by
  rw [baseline5794, Bool.true_or]

def b5795 : Bucket := ([4295, 370, 1337], [[7, 4, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5795 : b5795.2.all (fun w => decide (numericShortKey w = b5795.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5795 : (mixedCheck b5795 || distinguishes numericPairs b5795) = true := by
  rw [show mixedCheck b5795 = true from (numericMixedCheck_eq b5795).symm.trans (by decide +kernel : numericMixedCheck b5795 = true), Bool.true_or]

private theorem pass5795 : (mixedCheck b5795 || distinguishes numericPairs b5795 || distinguishes (singletonReturnSignature [32]) b5795) = true := by
  rw [baseline5795, Bool.true_or]

def b5796 : Bucket := ([4296, 345, 1175], [[7, 6, 6, 6, 5, 2, 2, 1, 1, 1]])

private theorem hs5796 : b5796.2.all (fun w => decide (numericShortKey w = b5796.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5796 : (mixedCheck b5796 || distinguishes numericPairs b5796) = true := by
  rw [show mixedCheck b5796 = true from (numericMixedCheck_eq b5796).symm.trans (by decide +kernel : numericMixedCheck b5796 = true), Bool.true_or]

private theorem pass5796 : (mixedCheck b5796 || distinguishes numericPairs b5796 || distinguishes (singletonReturnSignature [32]) b5796) = true := by
  rw [baseline5796, Bool.true_or]

def b5797 : Bucket := ([4297, 402, 1524], [[12, 5, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5797 : b5797.2.all (fun w => decide (numericShortKey w = b5797.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5797 : (mixedCheck b5797 || distinguishes numericPairs b5797) = true := by
  rw [show mixedCheck b5797 = true from (numericMixedCheck_eq b5797).symm.trans (by decide +kernel : numericMixedCheck b5797 = true), Bool.true_or]

private theorem pass5797 : (mixedCheck b5797 || distinguishes numericPairs b5797 || distinguishes (singletonReturnSignature [32]) b5797) = true := by
  rw [baseline5797, Bool.true_or]

def b5798 : Bucket := ([4298, 357, 1219], [[7, 5, 5, 5, 3, 2, 2, 2, 2, 2, 2]])

private theorem hs5798 : b5798.2.all (fun w => decide (numericShortKey w = b5798.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5798 : (mixedCheck b5798 || distinguishes numericPairs b5798) = true := by
  rw [show mixedCheck b5798 = true from (numericMixedCheck_eq b5798).symm.trans (by decide +kernel : numericMixedCheck b5798 = true), Bool.true_or]

private theorem pass5798 : (mixedCheck b5798 || distinguishes numericPairs b5798 || distinguishes (singletonReturnSignature [32]) b5798) = true := by
  rw [baseline5798, Bool.true_or]

def b5799 : Bucket := ([4299, 357, 1259], [[8, 8, 7, 6, 3, 1, 1, 1, 1, 1]])

private theorem hs5799 : b5799.2.all (fun w => decide (numericShortKey w = b5799.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5799 : (mixedCheck b5799 || distinguishes numericPairs b5799) = true := by
  rw [show mixedCheck b5799 = true from (numericMixedCheck_eq b5799).symm.trans (by decide +kernel : numericMixedCheck b5799 = true), Bool.true_or]

private theorem pass5799 : (mixedCheck b5799 || distinguishes numericPairs b5799 || distinguishes (singletonReturnSignature [32]) b5799) = true := by
  rw [baseline5799, Bool.true_or]

def b5800 : Bucket := ([4299, 359, 1245], [[6, 5, 5, 4, 3, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs5800 : b5800.2.all (fun w => decide (numericShortKey w = b5800.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5800 : (mixedCheck b5800 || distinguishes numericPairs b5800) = true := by
  rw [show mixedCheck b5800 = true from (numericMixedCheck_eq b5800).symm.trans (by decide +kernel : numericMixedCheck b5800 = true), Bool.true_or]

private theorem pass5800 : (mixedCheck b5800 || distinguishes numericPairs b5800 || distinguishes (singletonReturnSignature [32]) b5800) = true := by
  rw [baseline5800, Bool.true_or]

def b5801 : Bucket := ([4299, 364, 1272], [[6, 6, 6, 5, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs5801 : b5801.2.all (fun w => decide (numericShortKey w = b5801.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5801 : (mixedCheck b5801 || distinguishes numericPairs b5801) = true := by
  rw [show mixedCheck b5801 = true from (numericMixedCheck_eq b5801).symm.trans (by decide +kernel : numericMixedCheck b5801 = true), Bool.true_or]

private theorem pass5801 : (mixedCheck b5801 || distinguishes numericPairs b5801 || distinguishes (singletonReturnSignature [32]) b5801) = true := by
  rw [baseline5801, Bool.true_or]

def b5802 : Bucket := ([4300, 348, 1179], [[7, 6, 6, 4, 4, 4, 2, 2, 2]])

private theorem hs5802 : b5802.2.all (fun w => decide (numericShortKey w = b5802.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5802 : (mixedCheck b5802 || distinguishes numericPairs b5802) = true := by
  rw [show mixedCheck b5802 = true from (numericMixedCheck_eq b5802).symm.trans (by decide +kernel : numericMixedCheck b5802 = true), Bool.true_or]

private theorem pass5802 : (mixedCheck b5802 || distinguishes numericPairs b5802 || distinguishes (singletonReturnSignature [32]) b5802) = true := by
  rw [baseline5802, Bool.true_or]

def b5803 : Bucket := ([4300, 354, 1193], [[8, 8, 5, 4, 3, 3, 3, 3], [8, 8, 8, 4, 3, 2, 2, 2]])

private theorem hs5803 : b5803.2.all (fun w => decide (numericShortKey w = b5803.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5803 : (mixedCheck b5803 || distinguishes numericPairs b5803) = true := by
  rw [show mixedCheck b5803 = true from (numericMixedCheck_eq b5803).symm.trans (by decide +kernel : numericMixedCheck b5803 = true), Bool.true_or]

private theorem pass5803 : (mixedCheck b5803 || distinguishes numericPairs b5803 || distinguishes (singletonReturnSignature [32]) b5803) = true := by
  rw [baseline5803, Bool.true_or]

def b5804 : Bucket := ([4301, 349, 1206], [[6, 6, 5, 4, 4, 4, 3, 2, 1, 1, 1]])

private theorem hs5804 : b5804.2.all (fun w => decide (numericShortKey w = b5804.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5804 : (mixedCheck b5804 || distinguishes numericPairs b5804) = true := by
  rw [show mixedCheck b5804 = true from (numericMixedCheck_eq b5804).symm.trans (by decide +kernel : numericMixedCheck b5804 = true), Bool.true_or]

private theorem pass5804 : (mixedCheck b5804 || distinguishes numericPairs b5804 || distinguishes (singletonReturnSignature [32]) b5804) = true := by
  rw [baseline5804, Bool.true_or]

def b5805 : Bucket := ([4301, 354, 1264], [[9, 5, 5, 5, 5, 4, 1, 1, 1, 1]])

private theorem hs5805 : b5805.2.all (fun w => decide (numericShortKey w = b5805.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5805 : (mixedCheck b5805 || distinguishes numericPairs b5805) = true := by
  rw [show mixedCheck b5805 = true from (numericMixedCheck_eq b5805).symm.trans (by decide +kernel : numericMixedCheck b5805 = true), Bool.true_or]

private theorem pass5805 : (mixedCheck b5805 || distinguishes numericPairs b5805 || distinguishes (singletonReturnSignature [32]) b5805) = true := by
  rw [baseline5805, Bool.true_or]

def b5806 : Bucket := ([4302, 349, 1209], [[7, 5, 5, 5, 5, 3, 3, 1, 1, 1, 1]])

private theorem hs5806 : b5806.2.all (fun w => decide (numericShortKey w = b5806.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5806 : (mixedCheck b5806 || distinguishes numericPairs b5806) = true := by
  rw [show mixedCheck b5806 = true from (numericMixedCheck_eq b5806).symm.trans (by decide +kernel : numericMixedCheck b5806 = true), Bool.true_or]

private theorem pass5806 : (mixedCheck b5806 || distinguishes numericPairs b5806 || distinguishes (singletonReturnSignature [32]) b5806) = true := by
  rw [baseline5806, Bool.true_or]

def b5807 : Bucket := ([4302, 371, 1319], [[6, 6, 4, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5807 : b5807.2.all (fun w => decide (numericShortKey w = b5807.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5807 : (mixedCheck b5807 || distinguishes numericPairs b5807) = true := by
  rw [show mixedCheck b5807 = true from (numericMixedCheck_eq b5807).symm.trans (by decide +kernel : numericMixedCheck b5807 = true), Bool.true_or]

private theorem pass5807 : (mixedCheck b5807 || distinguishes numericPairs b5807 || distinguishes (singletonReturnSignature [32]) b5807) = true := by
  rw [baseline5807, Bool.true_or]

def b5808 : Bucket := ([4302, 376, 1347], [[9, 8, 8, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs5808 : b5808.2.all (fun w => decide (numericShortKey w = b5808.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5808 : (mixedCheck b5808 || distinguishes numericPairs b5808) = true := by
  rw [show mixedCheck b5808 = true from (numericMixedCheck_eq b5808).symm.trans (by decide +kernel : numericMixedCheck b5808 = true), Bool.true_or]

private theorem pass5808 : (mixedCheck b5808 || distinguishes numericPairs b5808 || distinguishes (singletonReturnSignature [32]) b5808) = true := by
  rw [baseline5808, Bool.true_or]

def b5809 : Bucket := ([4304, 362, 1307], [[7, 4, 4, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs5809 : b5809.2.all (fun w => decide (numericShortKey w = b5809.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5809 : (mixedCheck b5809 || distinguishes numericPairs b5809) = true := by
  rw [show mixedCheck b5809 = true from (numericMixedCheck_eq b5809).symm.trans (by decide +kernel : numericMixedCheck b5809 = true), Bool.true_or]

private theorem pass5809 : (mixedCheck b5809 || distinguishes numericPairs b5809 || distinguishes (singletonReturnSignature [32]) b5809) = true := by
  rw [baseline5809, Bool.true_or]

def b5810 : Bucket := ([4305, 339, 1139], [[8, 6, 6, 6, 4, 4, 2, 1], [8, 7, 6, 6, 4, 4, 1, 1]])

private theorem hs5810 : b5810.2.all (fun w => decide (numericShortKey w = b5810.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5810 : (mixedCheck b5810 || distinguishes numericPairs b5810) = true := by
  rw [show mixedCheck b5810 = true from (numericMixedCheck_eq b5810).symm.trans (by decide +kernel : numericMixedCheck b5810 = true), Bool.true_or]

private theorem pass5810 : (mixedCheck b5810 || distinguishes numericPairs b5810 || distinguishes (singletonReturnSignature [32]) b5810) = true := by
  rw [baseline5810, Bool.true_or]

def b5811 : Bucket := ([4305, 350, 1206], [[6, 5, 4, 4, 4, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs5811 : b5811.2.all (fun w => decide (numericShortKey w = b5811.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5811 : (mixedCheck b5811 || distinguishes numericPairs b5811) = true := by
  rw [show mixedCheck b5811 = true from (numericMixedCheck_eq b5811).symm.trans (by decide +kernel : numericMixedCheck b5811 = true), Bool.true_or]

private theorem pass5811 : (mixedCheck b5811 || distinguishes numericPairs b5811 || distinguishes (singletonReturnSignature [32]) b5811) = true := by
  rw [baseline5811, Bool.true_or]

def b5812 : Bucket := ([4305, 351, 1211], [[6, 6, 5, 4, 3, 3, 3, 3, 2, 1, 1]])

private theorem hs5812 : b5812.2.all (fun w => decide (numericShortKey w = b5812.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5812 : (mixedCheck b5812 || distinguishes numericPairs b5812) = true := by
  rw [show mixedCheck b5812 = true from (numericMixedCheck_eq b5812).symm.trans (by decide +kernel : numericMixedCheck b5812 = true), Bool.true_or]

private theorem pass5812 : (mixedCheck b5812 || distinguishes numericPairs b5812 || distinguishes (singletonReturnSignature [32]) b5812) = true := by
  rw [baseline5812, Bool.true_or]

def b5813 : Bucket := ([4305, 360, 1272], [[7, 5, 4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs5813 : b5813.2.all (fun w => decide (numericShortKey w = b5813.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5813 : (mixedCheck b5813 || distinguishes numericPairs b5813) = true := by
  rw [show mixedCheck b5813 = true from (numericMixedCheck_eq b5813).symm.trans (by decide +kernel : numericMixedCheck b5813 = true), Bool.true_or]

private theorem pass5813 : (mixedCheck b5813 || distinguishes numericPairs b5813 || distinguishes (singletonReturnSignature [32]) b5813) = true := by
  rw [baseline5813, Bool.true_or]

def b5814 : Bucket := ([4305, 373, 1329], [[6, 6, 6, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs5814 : b5814.2.all (fun w => decide (numericShortKey w = b5814.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5814 : (mixedCheck b5814 || distinguishes numericPairs b5814) = true := by
  rw [show mixedCheck b5814 = true from (numericMixedCheck_eq b5814).symm.trans (by decide +kernel : numericMixedCheck b5814 = true), Bool.true_or]

private theorem pass5814 : (mixedCheck b5814 || distinguishes numericPairs b5814 || distinguishes (singletonReturnSignature [32]) b5814) = true := by
  rw [baseline5814, Bool.true_or]

def b5815 : Bucket := ([4305, 379, 1376], [[8, 6, 6, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs5815 : b5815.2.all (fun w => decide (numericShortKey w = b5815.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5815 : (mixedCheck b5815 || distinguishes numericPairs b5815) = true := by
  rw [show mixedCheck b5815 = true from (numericMixedCheck_eq b5815).symm.trans (by decide +kernel : numericMixedCheck b5815 = true), Bool.true_or]

private theorem pass5815 : (mixedCheck b5815 || distinguishes numericPairs b5815 || distinguishes (singletonReturnSignature [32]) b5815) = true := by
  rw [baseline5815, Bool.true_or]

def b5816 : Bucket := ([4305, 380, 1341], [[7, 6, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5816 : b5816.2.all (fun w => decide (numericShortKey w = b5816.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5816 : (mixedCheck b5816 || distinguishes numericPairs b5816) = true := by
  rw [show mixedCheck b5816 = true from (numericMixedCheck_eq b5816).symm.trans (by decide +kernel : numericMixedCheck b5816 = true), Bool.true_or]

private theorem pass5816 : (mixedCheck b5816 || distinguishes numericPairs b5816 || distinguishes (singletonReturnSignature [32]) b5816) = true := by
  rw [baseline5816, Bool.true_or]

def b5817 : Bucket := ([4305, 384, 1370], [[7, 7, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5817 : b5817.2.all (fun w => decide (numericShortKey w = b5817.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5817 : (mixedCheck b5817 || distinguishes numericPairs b5817) = true := by
  rw [show mixedCheck b5817 = true from (numericMixedCheck_eq b5817).symm.trans (by decide +kernel : numericMixedCheck b5817 = true), Bool.true_or]

private theorem pass5817 : (mixedCheck b5817 || distinguishes numericPairs b5817 || distinguishes (singletonReturnSignature [32]) b5817) = true := by
  rw [baseline5817, Bool.true_or]

def b5818 : Bucket := ([4306, 351, 1206], [[7, 6, 4, 4, 4, 4, 2, 2, 2, 2]])

private theorem hs5818 : b5818.2.all (fun w => decide (numericShortKey w = b5818.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5818 : (mixedCheck b5818 || distinguishes numericPairs b5818) = true := by
  rw [show mixedCheck b5818 = true from (numericMixedCheck_eq b5818).symm.trans (by decide +kernel : numericMixedCheck b5818 = true), Bool.true_or]

private theorem pass5818 : (mixedCheck b5818 || distinguishes numericPairs b5818 || distinguishes (singletonReturnSignature [32]) b5818) = true := by
  rw [baseline5818, Bool.true_or]

def b5819 : Bucket := ([4306, 385, 1403], [[8, 6, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5819 : b5819.2.all (fun w => decide (numericShortKey w = b5819.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5819 : (mixedCheck b5819 || distinguishes numericPairs b5819) = true := by
  rw [show mixedCheck b5819 = true from (numericMixedCheck_eq b5819).symm.trans (by decide +kernel : numericMixedCheck b5819 = true), Bool.true_or]

private theorem pass5819 : (mixedCheck b5819 || distinguishes numericPairs b5819 || distinguishes (singletonReturnSignature [32]) b5819) = true := by
  rw [baseline5819, Bool.true_or]

def b5820 : Bucket := ([4307, 356, 1243], [[6, 5, 5, 4, 3, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs5820 : b5820.2.all (fun w => decide (numericShortKey w = b5820.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5820 : (mixedCheck b5820 || distinguishes numericPairs b5820) = true := by
  rw [show mixedCheck b5820 = true from (numericMixedCheck_eq b5820).symm.trans (by decide +kernel : numericMixedCheck b5820 = true), Bool.true_or]

private theorem pass5820 : (mixedCheck b5820 || distinguishes numericPairs b5820 || distinguishes (singletonReturnSignature [32]) b5820) = true := by
  rw [baseline5820, Bool.true_or]

def b5821 : Bucket := ([4308, 344, 1181], [[7, 6, 4, 4, 4, 4, 3, 3, 1, 1]])

private theorem hs5821 : b5821.2.all (fun w => decide (numericShortKey w = b5821.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5821 : (mixedCheck b5821 || distinguishes numericPairs b5821) = true := by
  rw [show mixedCheck b5821 = true from (numericMixedCheck_eq b5821).symm.trans (by decide +kernel : numericMixedCheck b5821 = true), Bool.true_or]

private theorem pass5821 : (mixedCheck b5821 || distinguishes numericPairs b5821 || distinguishes (singletonReturnSignature [32]) b5821) = true := by
  rw [baseline5821, Bool.true_or]

def b5822 : Bucket := ([4308, 352, 1215], [[6, 5, 5, 4, 4, 4, 2, 2, 2, 1, 1, 1]])

private theorem hs5822 : b5822.2.all (fun w => decide (numericShortKey w = b5822.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5822 : (mixedCheck b5822 || distinguishes numericPairs b5822) = true := by
  rw [show mixedCheck b5822 = true from (numericMixedCheck_eq b5822).symm.trans (by decide +kernel : numericMixedCheck b5822 = true), Bool.true_or]

private theorem pass5822 : (mixedCheck b5822 || distinguishes numericPairs b5822 || distinguishes (singletonReturnSignature [32]) b5822) = true := by
  rw [baseline5822, Bool.true_or]

def b5823 : Bucket := ([4308, 364, 1267], [[6, 6, 6, 4, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs5823 : b5823.2.all (fun w => decide (numericShortKey w = b5823.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5823 : (mixedCheck b5823 || distinguishes numericPairs b5823) = true := by
  rw [show mixedCheck b5823 = true from (numericMixedCheck_eq b5823).symm.trans (by decide +kernel : numericMixedCheck b5823 = true), Bool.true_or]

private theorem pass5823 : (mixedCheck b5823 || distinguishes numericPairs b5823 || distinguishes (singletonReturnSignature [32]) b5823) = true := by
  rw [baseline5823, Bool.true_or]

def b5824 : Bucket := ([4309, 339, 1141], [[7, 6, 5, 5, 5, 4, 2, 2, 1]])

private theorem hs5824 : b5824.2.all (fun w => decide (numericShortKey w = b5824.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5824 : (mixedCheck b5824 || distinguishes numericPairs b5824) = true := by
  rw [show mixedCheck b5824 = true from (numericMixedCheck_eq b5824).symm.trans (by decide +kernel : numericMixedCheck b5824 = true), Bool.true_or]

private theorem pass5824 : (mixedCheck b5824 || distinguishes numericPairs b5824 || distinguishes (singletonReturnSignature [32]) b5824) = true := by
  rw [baseline5824, Bool.true_or]

def b5825 : Bucket := ([4309, 384, 1432], [[8, 5, 5, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5825 : b5825.2.all (fun w => decide (numericShortKey w = b5825.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5825 : (mixedCheck b5825 || distinguishes numericPairs b5825) = true := by
  rw [show mixedCheck b5825 = true from (numericMixedCheck_eq b5825).symm.trans (by decide +kernel : numericMixedCheck b5825 = true), Bool.true_or]

private theorem pass5825 : (mixedCheck b5825 || distinguishes numericPairs b5825 || distinguishes (singletonReturnSignature [32]) b5825) = true := by
  rw [baseline5825, Bool.true_or]

def b5826 : Bucket := ([4310, 381, 1329], [[7, 6, 6, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5826 : b5826.2.all (fun w => decide (numericShortKey w = b5826.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5826 : (mixedCheck b5826 || distinguishes numericPairs b5826) = true := by
  rw [show mixedCheck b5826 = true from (numericMixedCheck_eq b5826).symm.trans (by decide +kernel : numericMixedCheck b5826 = true), Bool.true_or]

private theorem pass5826 : (mixedCheck b5826 || distinguishes numericPairs b5826 || distinguishes (singletonReturnSignature [32]) b5826) = true := by
  rw [baseline5826, Bool.true_or]

def b5827 : Bucket := ([4311, 343, 1163], [[8, 6, 5, 5, 5, 3, 3, 2], [8, 8, 7, 5, 5, 2, 1, 1]])

private theorem hs5827 : b5827.2.all (fun w => decide (numericShortKey w = b5827.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5827 : (mixedCheck b5827 || distinguishes numericPairs b5827) = true := by
  rw [show mixedCheck b5827 = true from (numericMixedCheck_eq b5827).symm.trans (by decide +kernel : numericMixedCheck b5827 = true), Bool.true_or]

private theorem pass5827 : (mixedCheck b5827 || distinguishes numericPairs b5827 || distinguishes (singletonReturnSignature [32]) b5827) = true := by
  rw [baseline5827, Bool.true_or]

def b5828 : Bucket := ([4311, 375, 1358], [[8, 6, 5, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs5828 : b5828.2.all (fun w => decide (numericShortKey w = b5828.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5828 : (mixedCheck b5828 || distinguishes numericPairs b5828) = true := by
  rw [show mixedCheck b5828 = true from (numericMixedCheck_eq b5828).symm.trans (by decide +kernel : numericMixedCheck b5828 = true), Bool.true_or]

private theorem pass5828 : (mixedCheck b5828 || distinguishes numericPairs b5828 || distinguishes (singletonReturnSignature [32]) b5828) = true := by
  rw [baseline5828, Bool.true_or]

def b5829 : Bucket := ([4312, 338, 1138], [[8, 6, 6, 6, 5, 3, 2, 1], [8, 7, 6, 5, 5, 4, 1, 1]])

private theorem hs5829 : b5829.2.all (fun w => decide (numericShortKey w = b5829.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5829 : (mixedCheck b5829 || distinguishes numericPairs b5829) = true := by
  rw [show mixedCheck b5829 = true from (numericMixedCheck_eq b5829).symm.trans (by decide +kernel : numericMixedCheck b5829 = true), Bool.true_or]

private theorem pass5829 : (mixedCheck b5829 || distinguishes numericPairs b5829 || distinguishes (singletonReturnSignature [32]) b5829) = true := by
  rw [baseline5829, Bool.true_or]

def b5830 : Bucket := ([4312, 347, 1182], [[7, 5, 5, 5, 5, 3, 2, 2, 2, 1]])

private theorem hs5830 : b5830.2.all (fun w => decide (numericShortKey w = b5830.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5830 : (mixedCheck b5830 || distinguishes numericPairs b5830) = true := by
  rw [show mixedCheck b5830 = true from (numericMixedCheck_eq b5830).symm.trans (by decide +kernel : numericMixedCheck b5830 = true), Bool.true_or]

private theorem pass5830 : (mixedCheck b5830 || distinguishes numericPairs b5830 || distinguishes (singletonReturnSignature [32]) b5830) = true := by
  rw [baseline5830, Bool.true_or]

def b5831 : Bucket := ([4313, 381, 1346], [[10, 9, 4, 2, 2, 2, 2, 2, 2, 2], [10, 10, 3, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs5831 : b5831.2.all (fun w => decide (numericShortKey w = b5831.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5831 : (mixedCheck b5831 || distinguishes numericPairs b5831) = true := by
  rw [show mixedCheck b5831 = true from (numericMixedCheck_eq b5831).symm.trans (by decide +kernel : numericMixedCheck b5831 = true), Bool.true_or]

private theorem pass5831 : (mixedCheck b5831 || distinguishes numericPairs b5831 || distinguishes (singletonReturnSignature [32]) b5831) = true := by
  rw [baseline5831, Bool.true_or]

def b5832 : Bucket := ([4313, 389, 1438], [[9, 6, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5832 : b5832.2.all (fun w => decide (numericShortKey w = b5832.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5832 : (mixedCheck b5832 || distinguishes numericPairs b5832) = true := by
  rw [show mixedCheck b5832 = true from (numericMixedCheck_eq b5832).symm.trans (by decide +kernel : numericMixedCheck b5832 = true), Bool.true_or]

private theorem pass5832 : (mixedCheck b5832 || distinguishes numericPairs b5832 || distinguishes (singletonReturnSignature [32]) b5832) = true := by
  rw [baseline5832, Bool.true_or]

def b5833 : Bucket := ([4314, 350, 1214], [[8, 5, 5, 5, 4, 4, 2, 2, 2]])

private theorem hs5833 : b5833.2.all (fun w => decide (numericShortKey w = b5833.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5833 : (mixedCheck b5833 || distinguishes numericPairs b5833) = true := by
  rw [show mixedCheck b5833 = true from (numericMixedCheck_eq b5833).symm.trans (by decide +kernel : numericMixedCheck b5833 = true), Bool.true_or]

private theorem pass5833 : (mixedCheck b5833 || distinguishes numericPairs b5833 || distinguishes (singletonReturnSignature [32]) b5833) = true := by
  rw [baseline5833, Bool.true_or]

def b5834 : Bucket := ([4314, 358, 1245], [[7, 7, 7, 6, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs5834 : b5834.2.all (fun w => decide (numericShortKey w = b5834.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5834 : (mixedCheck b5834 || distinguishes numericPairs b5834) = true := by
  rw [show mixedCheck b5834 = true from (numericMixedCheck_eq b5834).symm.trans (by decide +kernel : numericMixedCheck b5834 = true), Bool.true_or]

private theorem pass5834 : (mixedCheck b5834 || distinguishes numericPairs b5834 || distinguishes (singletonReturnSignature [32]) b5834) = true := by
  rw [baseline5834, Bool.true_or]

def b5835 : Bucket := ([4314, 384, 1387], [[8, 7, 7, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5835 : b5835.2.all (fun w => decide (numericShortKey w = b5835.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5835 : (mixedCheck b5835 || distinguishes numericPairs b5835) = true := by
  rw [show mixedCheck b5835 = true from (numericMixedCheck_eq b5835).symm.trans (by decide +kernel : numericMixedCheck b5835 = true), Bool.true_or]

private theorem pass5835 : (mixedCheck b5835 || distinguishes numericPairs b5835 || distinguishes (singletonReturnSignature [32]) b5835) = true := by
  rw [baseline5835, Bool.true_or]

def b5836 : Bucket := ([4314, 388, 1444], [[9, 5, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5836 : b5836.2.all (fun w => decide (numericShortKey w = b5836.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5836 : (mixedCheck b5836 || distinguishes numericPairs b5836) = true := by
  rw [show mixedCheck b5836 = true from (numericMixedCheck_eq b5836).symm.trans (by decide +kernel : numericMixedCheck b5836 = true), Bool.true_or]

private theorem pass5836 : (mixedCheck b5836 || distinguishes numericPairs b5836 || distinguishes (singletonReturnSignature [32]) b5836) = true := by
  rw [baseline5836, Bool.true_or]

def b5837 : Bucket := ([4314, 393, 1450], [[10, 6, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5837 : b5837.2.all (fun w => decide (numericShortKey w = b5837.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5837 : (mixedCheck b5837 || distinguishes numericPairs b5837) = true := by
  rw [show mixedCheck b5837 = true from (numericMixedCheck_eq b5837).symm.trans (by decide +kernel : numericMixedCheck b5837 = true), Bool.true_or]

private theorem pass5837 : (mixedCheck b5837 || distinguishes numericPairs b5837 || distinguishes (singletonReturnSignature [32]) b5837) = true := by
  rw [baseline5837, Bool.true_or]

def b5838 : Bucket := ([4315, 344, 1174], [[7, 5, 5, 5, 5, 3, 3, 2, 1, 1]])

private theorem hs5838 : b5838.2.all (fun w => decide (numericShortKey w = b5838.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5838 : (mixedCheck b5838 || distinguishes numericPairs b5838) = true := by
  rw [show mixedCheck b5838 = true from (numericMixedCheck_eq b5838).symm.trans (by decide +kernel : numericMixedCheck b5838 = true), Bool.true_or]

private theorem pass5838 : (mixedCheck b5838 || distinguishes numericPairs b5838 || distinguishes (singletonReturnSignature [32]) b5838) = true := by
  rw [baseline5838, Bool.true_or]

def b5839 : Bucket := ([4315, 362, 1273], [[6, 5, 4, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs5839 : b5839.2.all (fun w => decide (numericShortKey w = b5839.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5839 : (mixedCheck b5839 || distinguishes numericPairs b5839) = true := by
  rw [show mixedCheck b5839 = true from (numericMixedCheck_eq b5839).symm.trans (by decide +kernel : numericMixedCheck b5839 = true), Bool.true_or]

private theorem pass5839 : (mixedCheck b5839 || distinguishes numericPairs b5839 || distinguishes (singletonReturnSignature [32]) b5839) = true := by
  rw [baseline5839, Bool.true_or]

def b5840 : Bucket := ([4316, 367, 1296], [[6, 6, 6, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs5840 : b5840.2.all (fun w => decide (numericShortKey w = b5840.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5840 : (mixedCheck b5840 || distinguishes numericPairs b5840) = true := by
  rw [show mixedCheck b5840 = true from (numericMixedCheck_eq b5840).symm.trans (by decide +kernel : numericMixedCheck b5840 = true), Bool.true_or]

private theorem pass5840 : (mixedCheck b5840 || distinguishes numericPairs b5840 || distinguishes (singletonReturnSignature [32]) b5840) = true := by
  rw [baseline5840, Bool.true_or]

def b5841 : Bucket := ([4316, 391, 1423], [[10, 10, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs5841 : b5841.2.all (fun w => decide (numericShortKey w = b5841.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5841 : (mixedCheck b5841 || distinguishes numericPairs b5841) = true := by
  rw [show mixedCheck b5841 = true from (numericMixedCheck_eq b5841).symm.trans (by decide +kernel : numericMixedCheck b5841 = true), Bool.true_or]

private theorem pass5841 : (mixedCheck b5841 || distinguishes numericPairs b5841 || distinguishes (singletonReturnSignature [32]) b5841) = true := by
  rw [baseline5841, Bool.true_or]

def b5842 : Bucket := ([4316, 391, 1478], [[10, 4, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5842 : b5842.2.all (fun w => decide (numericShortKey w = b5842.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5842 : (mixedCheck b5842 || distinguishes numericPairs b5842) = true := by
  rw [show mixedCheck b5842 = true from (numericMixedCheck_eq b5842).symm.trans (by decide +kernel : numericMixedCheck b5842 = true), Bool.true_or]

private theorem pass5842 : (mixedCheck b5842 || distinguishes numericPairs b5842 || distinguishes (singletonReturnSignature [32]) b5842) = true := by
  rw [baseline5842, Bool.true_or]

def b5843 : Bucket := ([4316, 398, 1493], [[11, 6, 6, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5843 : b5843.2.all (fun w => decide (numericShortKey w = b5843.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5843 : (mixedCheck b5843 || distinguishes numericPairs b5843) = true := by
  rw [show mixedCheck b5843 = true from (numericMixedCheck_eq b5843).symm.trans (by decide +kernel : numericMixedCheck b5843 = true), Bool.true_or]

private theorem pass5843 : (mixedCheck b5843 || distinguishes numericPairs b5843 || distinguishes (singletonReturnSignature [32]) b5843) = true := by
  rw [baseline5843, Bool.true_or]

def b5844 : Bucket := ([4317, 364, 1320], [[7, 5, 3, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs5844 : b5844.2.all (fun w => decide (numericShortKey w = b5844.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5844 : (mixedCheck b5844 || distinguishes numericPairs b5844) = true := by
  rw [show mixedCheck b5844 = true from (numericMixedCheck_eq b5844).symm.trans (by decide +kernel : numericMixedCheck b5844 = true), Bool.true_or]

private theorem pass5844 : (mixedCheck b5844 || distinguishes numericPairs b5844 || distinguishes (singletonReturnSignature [32]) b5844) = true := by
  rw [baseline5844, Bool.true_or]

def b5845 : Bucket := ([4319, 355, 1245], [[8, 5, 5, 3, 3, 3, 3, 3, 2, 2]])

private theorem hs5845 : b5845.2.all (fun w => decide (numericShortKey w = b5845.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5845 : (mixedCheck b5845 || distinguishes numericPairs b5845) = true := by
  rw [show mixedCheck b5845 = true from (numericMixedCheck_eq b5845).symm.trans (by decide +kernel : numericMixedCheck b5845 = true), Bool.true_or]

private theorem pass5845 : (mixedCheck b5845 || distinguishes numericPairs b5845 || distinguishes (singletonReturnSignature [32]) b5845) = true := by
  rw [baseline5845, Bool.true_or]

def b5846 : Bucket := ([4319, 361, 1269], [[6, 6, 5, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs5846 : b5846.2.all (fun w => decide (numericShortKey w = b5846.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5846 : (mixedCheck b5846 || distinguishes numericPairs b5846) = true := by
  rw [show mixedCheck b5846 = true from (numericMixedCheck_eq b5846).symm.trans (by decide +kernel : numericMixedCheck b5846 = true), Bool.true_or]

private theorem pass5846 : (mixedCheck b5846 || distinguishes numericPairs b5846 || distinguishes (singletonReturnSignature [32]) b5846) = true := by
  rw [baseline5846, Bool.true_or]

def b5847 : Bucket := ([4319, 369, 1302], [[6, 6, 5, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5847 : b5847.2.all (fun w => decide (numericShortKey w = b5847.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5847 : (mixedCheck b5847 || distinguishes numericPairs b5847) = true := by
  rw [show mixedCheck b5847 = true from (numericMixedCheck_eq b5847).symm.trans (by decide +kernel : numericMixedCheck b5847 = true), Bool.true_or]

private theorem pass5847 : (mixedCheck b5847 || distinguishes numericPairs b5847 || distinguishes (singletonReturnSignature [32]) b5847) = true := by
  rw [baseline5847, Bool.true_or]

def b5848 : Bucket := ([4319, 374, 1387], [[9, 4, 4, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs5848 : b5848.2.all (fun w => decide (numericShortKey w = b5848.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5848 : (mixedCheck b5848 || distinguishes numericPairs b5848) = true := by
  rw [show mixedCheck b5848 = true from (numericMixedCheck_eq b5848).symm.trans (by decide +kernel : numericMixedCheck b5848 = true), Bool.true_or]

private theorem pass5848 : (mixedCheck b5848 || distinguishes numericPairs b5848 || distinguishes (singletonReturnSignature [32]) b5848) = true := by
  rw [baseline5848, Bool.true_or]

def b5849 : Bucket := ([4319, 381, 1398], [[8, 4, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5849 : b5849.2.all (fun w => decide (numericShortKey w = b5849.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5849 : (mixedCheck b5849 || distinguishes numericPairs b5849) = true := by
  rw [show mixedCheck b5849 = true from (numericMixedCheck_eq b5849).symm.trans (by decide +kernel : numericMixedCheck b5849 = true), Bool.true_or]

private theorem pass5849 : (mixedCheck b5849 || distinguishes numericPairs b5849 || distinguishes (singletonReturnSignature [32]) b5849) = true := by
  rw [baseline5849, Bool.true_or]

def b5850 : Bucket := ([4320, 366, 1270], [[7, 7, 5, 4, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs5850 : b5850.2.all (fun w => decide (numericShortKey w = b5850.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5850 : (mixedCheck b5850 || distinguishes numericPairs b5850) = true := by
  rw [show mixedCheck b5850 = true from (numericMixedCheck_eq b5850).symm.trans (by decide +kernel : numericMixedCheck b5850 = true), Bool.true_or]

private theorem pass5850 : (mixedCheck b5850 || distinguishes numericPairs b5850 || distinguishes (singletonReturnSignature [32]) b5850) = true := by
  rw [baseline5850, Bool.true_or]

def b5851 : Bucket := ([4320, 385, 1408], [[8, 8, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5851 : b5851.2.all (fun w => decide (numericShortKey w = b5851.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5851 : (mixedCheck b5851 || distinguishes numericPairs b5851) = true := by
  rw [show mixedCheck b5851 = true from (numericMixedCheck_eq b5851).symm.trans (by decide +kernel : numericMixedCheck b5851 = true), Bool.true_or]

private theorem pass5851 : (mixedCheck b5851 || distinguishes numericPairs b5851 || distinguishes (singletonReturnSignature [32]) b5851) = true := by
  rw [baseline5851, Bool.true_or]

def b5852 : Bucket := ([4320, 389, 1396], [[8, 8, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5852 : b5852.2.all (fun w => decide (numericShortKey w = b5852.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5852 : (mixedCheck b5852 || distinguishes numericPairs b5852) = true := by
  rw [show mixedCheck b5852 = true from (numericMixedCheck_eq b5852).symm.trans (by decide +kernel : numericMixedCheck b5852 = true), Bool.true_or]

private theorem pass5852 : (mixedCheck b5852 || distinguishes numericPairs b5852 || distinguishes (singletonReturnSignature [32]) b5852) = true := by
  rw [baseline5852, Bool.true_or]

def b5853 : Bucket := ([4321, 381, 1348], [[10, 9, 3, 3, 2, 2, 2, 2, 2, 2], [10, 10, 4, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs5853 : b5853.2.all (fun w => decide (numericShortKey w = b5853.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5853 : (mixedCheck b5853 || distinguishes numericPairs b5853) = true := by
  rw [show mixedCheck b5853 = true from (numericMixedCheck_eq b5853).symm.trans (by decide +kernel : numericMixedCheck b5853 = true), Bool.true_or]

private theorem pass5853 : (mixedCheck b5853 || distinguishes numericPairs b5853 || distinguishes (singletonReturnSignature [32]) b5853) = true := by
  rw [baseline5853, Bool.true_or]

def b5854 : Bucket := ([4322, 352, 1218], [[6, 6, 5, 4, 4, 4, 2, 2, 2, 1, 1]])

private theorem hs5854 : b5854.2.all (fun w => decide (numericShortKey w = b5854.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5854 : (mixedCheck b5854 || distinguishes numericPairs b5854) = true := by
  rw [show mixedCheck b5854 = true from (numericMixedCheck_eq b5854).symm.trans (by decide +kernel : numericMixedCheck b5854 = true), Bool.true_or]

private theorem pass5854 : (mixedCheck b5854 || distinguishes numericPairs b5854 || distinguishes (singletonReturnSignature [32]) b5854) = true := by
  rw [baseline5854, Bool.true_or]

def b5855 : Bucket := ([4322, 353, 1220], [[6, 5, 5, 5, 4, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs5855 : b5855.2.all (fun w => decide (numericShortKey w = b5855.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5855 : (mixedCheck b5855 || distinguishes numericPairs b5855) = true := by
  rw [show mixedCheck b5855 = true from (numericMixedCheck_eq b5855).symm.trans (by decide +kernel : numericMixedCheck b5855 = true), Bool.true_or]

private theorem pass5855 : (mixedCheck b5855 || distinguishes numericPairs b5855 || distinguishes (singletonReturnSignature [32]) b5855) = true := by
  rw [baseline5855, Bool.true_or]

def b5856 : Bucket := ([4322, 355, 1233], [[6, 6, 6, 4, 4, 3, 3, 2, 1, 1, 1]])

private theorem hs5856 : b5856.2.all (fun w => decide (numericShortKey w = b5856.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5856 : (mixedCheck b5856 || distinguishes numericPairs b5856) = true := by
  rw [show mixedCheck b5856 = true from (numericMixedCheck_eq b5856).symm.trans (by decide +kernel : numericMixedCheck b5856 = true), Bool.true_or]

private theorem pass5856 : (mixedCheck b5856 || distinguishes numericPairs b5856 || distinguishes (singletonReturnSignature [32]) b5856) = true := by
  rw [baseline5856, Bool.true_or]

def b5857 : Bucket := ([4323, 364, 1281], [[6, 6, 6, 4, 4, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs5857 : b5857.2.all (fun w => decide (numericShortKey w = b5857.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5857 : (mixedCheck b5857 || distinguishes numericPairs b5857) = true := by
  rw [show mixedCheck b5857 = true from (numericMixedCheck_eq b5857).symm.trans (by decide +kernel : numericMixedCheck b5857 = true), Bool.true_or]

private theorem pass5857 : (mixedCheck b5857 || distinguishes numericPairs b5857 || distinguishes (singletonReturnSignature [32]) b5857) = true := by
  rw [baseline5857, Bool.true_or]

def b5858 : Bucket := ([4323, 379, 1408], [[8, 5, 4, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs5858 : b5858.2.all (fun w => decide (numericShortKey w = b5858.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5858 : (mixedCheck b5858 || distinguishes numericPairs b5858) = true := by
  rw [show mixedCheck b5858 = true from (numericMixedCheck_eq b5858).symm.trans (by decide +kernel : numericMixedCheck b5858 = true), Bool.true_or]

private theorem pass5858 : (mixedCheck b5858 || distinguishes numericPairs b5858 || distinguishes (singletonReturnSignature [32]) b5858) = true := by
  rw [baseline5858, Bool.true_or]

def b5859 : Bucket := ([4323, 391, 1408], [[10, 10, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5859 : b5859.2.all (fun w => decide (numericShortKey w = b5859.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5859 : (mixedCheck b5859 || distinguishes numericPairs b5859) = true := by
  rw [show mixedCheck b5859 = true from (numericMixedCheck_eq b5859).symm.trans (by decide +kernel : numericMixedCheck b5859 = true), Bool.true_or]

private theorem pass5859 : (mixedCheck b5859 || distinguishes numericPairs b5859 || distinguishes (singletonReturnSignature [32]) b5859) = true := by
  rw [baseline5859, Bool.true_or]

def b5860 : Bucket := ([4323, 400, 1494], [[12, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5860 : b5860.2.all (fun w => decide (numericShortKey w = b5860.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5860 : (mixedCheck b5860 || distinguishes numericPairs b5860) = true := by
  rw [show mixedCheck b5860 = true from (numericMixedCheck_eq b5860).symm.trans (by decide +kernel : numericMixedCheck b5860 = true), Bool.true_or]

private theorem pass5860 : (mixedCheck b5860 || distinguishes numericPairs b5860 || distinguishes (singletonReturnSignature [32]) b5860) = true := by
  rw [baseline5860, Bool.true_or]

def b5861 : Bucket := ([4324, 369, 1339], [[7, 4, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5861 : b5861.2.all (fun w => decide (numericShortKey w = b5861.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5861 : (mixedCheck b5861 || distinguishes numericPairs b5861) = true := by
  rw [show mixedCheck b5861 = true from (numericMixedCheck_eq b5861).symm.trans (by decide +kernel : numericMixedCheck b5861 = true), Bool.true_or]

private theorem pass5861 : (mixedCheck b5861 || distinguishes numericPairs b5861 || distinguishes (singletonReturnSignature [32]) b5861) = true := by
  rw [baseline5861, Bool.true_or]

def b5862 : Bucket := ([4324, 373, 1361], [[7, 4, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5862 : b5862.2.all (fun w => decide (numericShortKey w = b5862.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5862 : (mixedCheck b5862 || distinguishes numericPairs b5862) = true := by
  rw [show mixedCheck b5862 = true from (numericMixedCheck_eq b5862).symm.trans (by decide +kernel : numericMixedCheck b5862 = true), Bool.true_or]

private theorem pass5862 : (mixedCheck b5862 || distinguishes numericPairs b5862 || distinguishes (singletonReturnSignature [32]) b5862) = true := by
  rw [baseline5862, Bool.true_or]

def b5863 : Bucket := ([4325, 366, 1264], [[7, 6, 6, 3, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs5863 : b5863.2.all (fun w => decide (numericShortKey w = b5863.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5863 : (mixedCheck b5863 || distinguishes numericPairs b5863) = true := by
  rw [show mixedCheck b5863 = true from (numericMixedCheck_eq b5863).symm.trans (by decide +kernel : numericMixedCheck b5863 = true), Bool.true_or]

private theorem pass5863 : (mixedCheck b5863 || distinguishes numericPairs b5863 || distinguishes (singletonReturnSignature [32]) b5863) = true := by
  rw [baseline5863, Bool.true_or]

def b5864 : Bucket := ([4325, 382, 1391], [[8, 8, 6, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs5864 : b5864.2.all (fun w => decide (numericShortKey w = b5864.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5864 : (mixedCheck b5864 || distinguishes numericPairs b5864) = true := by
  rw [show mixedCheck b5864 = true from (numericMixedCheck_eq b5864).symm.trans (by decide +kernel : numericMixedCheck b5864 = true), Bool.true_or]

private theorem pass5864 : (mixedCheck b5864 || distinguishes numericPairs b5864 || distinguishes (singletonReturnSignature [32]) b5864) = true := by
  rw [baseline5864, Bool.true_or]

def b5865 : Bucket := ([4326, 358, 1271], [[8, 8, 6, 6, 4, 1, 1, 1, 1, 1]])

private theorem hs5865 : b5865.2.all (fun w => decide (numericShortKey w = b5865.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5865 : (mixedCheck b5865 || distinguishes numericPairs b5865) = true := by
  rw [show mixedCheck b5865 = true from (numericMixedCheck_eq b5865).symm.trans (by decide +kernel : numericMixedCheck b5865 = true), Bool.true_or]

private theorem pass5865 : (mixedCheck b5865 || distinguishes numericPairs b5865 || distinguishes (singletonReturnSignature [32]) b5865) = true := by
  rw [baseline5865, Bool.true_or]

def b5866 : Bucket := ([4326, 367, 1341], [[8, 4, 4, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs5866 : b5866.2.all (fun w => decide (numericShortKey w = b5866.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5866 : (mixedCheck b5866 || distinguishes numericPairs b5866) = true := by
  rw [show mixedCheck b5866 = true from (numericMixedCheck_eq b5866).symm.trans (by decide +kernel : numericMixedCheck b5866 = true), Bool.true_or]

private theorem pass5866 : (mixedCheck b5866 || distinguishes numericPairs b5866 || distinguishes (singletonReturnSignature [32]) b5866) = true := by
  rw [baseline5866, Bool.true_or]

def b5867 : Bucket := ([4326, 369, 1316], [[8, 6, 5, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5867 : b5867.2.all (fun w => decide (numericShortKey w = b5867.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5867 : (mixedCheck b5867 || distinguishes numericPairs b5867) = true := by
  rw [show mixedCheck b5867 = true from (numericMixedCheck_eq b5867).symm.trans (by decide +kernel : numericMixedCheck b5867 = true), Bool.true_or]

private theorem pass5867 : (mixedCheck b5867 || distinguishes numericPairs b5867 || distinguishes (singletonReturnSignature [32]) b5867) = true := by
  rw [baseline5867, Bool.true_or]

def b5868 : Bucket := ([4326, 371, 1337], [[9, 7, 3, 3, 3, 3, 3, 2, 2, 2]])

private theorem hs5868 : b5868.2.all (fun w => decide (numericShortKey w = b5868.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5868 : (mixedCheck b5868 || distinguishes numericPairs b5868) = true := by
  rw [show mixedCheck b5868 = true from (numericMixedCheck_eq b5868).symm.trans (by decide +kernel : numericMixedCheck b5868 = true), Bool.true_or]

private theorem pass5868 : (mixedCheck b5868 || distinguishes numericPairs b5868 || distinguishes (singletonReturnSignature [32]) b5868) = true := by
  rw [baseline5868, Bool.true_or]

def b5869 : Bucket := ([4326, 375, 1366], [[7, 5, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5869 : b5869.2.all (fun w => decide (numericShortKey w = b5869.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5869 : (mixedCheck b5869 || distinguishes numericPairs b5869) = true := by
  rw [show mixedCheck b5869 = true from (numericMixedCheck_eq b5869).symm.trans (by decide +kernel : numericMixedCheck b5869 = true), Bool.true_or]

private theorem pass5869 : (mixedCheck b5869 || distinguishes numericPairs b5869 || distinguishes (singletonReturnSignature [32]) b5869) = true := by
  rw [baseline5869, Bool.true_or]

def b5870 : Bucket := ([4326, 382, 1406], [[8, 8, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs5870 : b5870.2.all (fun w => decide (numericShortKey w = b5870.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5870 : (mixedCheck b5870 || distinguishes numericPairs b5870) = true := by
  rw [show mixedCheck b5870 = true from (numericMixedCheck_eq b5870).symm.trans (by decide +kernel : numericMixedCheck b5870 = true), Bool.true_or]

private theorem pass5870 : (mixedCheck b5870 || distinguishes numericPairs b5870 || distinguishes (singletonReturnSignature [32]) b5870) = true := by
  rw [baseline5870, Bool.true_or]

def b5871 : Bucket := ([4327, 345, 1195], [[7, 5, 4, 4, 4, 4, 3, 3, 1, 1, 1]])

private theorem hs5871 : b5871.2.all (fun w => decide (numericShortKey w = b5871.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5871 : (mixedCheck b5871 || distinguishes numericPairs b5871) = true := by
  rw [show mixedCheck b5871 = true from (numericMixedCheck_eq b5871).symm.trans (by decide +kernel : numericMixedCheck b5871 = true), Bool.true_or]

private theorem pass5871 : (mixedCheck b5871 || distinguishes numericPairs b5871 || distinguishes (singletonReturnSignature [32]) b5871) = true := by
  rw [baseline5871, Bool.true_or]

def b5872 : Bucket := ([4327, 357, 1237], [[6, 6, 6, 4, 3, 3, 3, 2, 2, 1, 1]])

private theorem hs5872 : b5872.2.all (fun w => decide (numericShortKey w = b5872.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5872 : (mixedCheck b5872 || distinguishes numericPairs b5872) = true := by
  rw [show mixedCheck b5872 = true from (numericMixedCheck_eq b5872).symm.trans (by decide +kernel : numericMixedCheck b5872 = true), Bool.true_or]

private theorem pass5872 : (mixedCheck b5872 || distinguishes numericPairs b5872 || distinguishes (singletonReturnSignature [32]) b5872) = true := by
  rw [baseline5872, Bool.true_or]

def b5873 : Bucket := ([4327, 388, 1417], [[9, 5, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5873 : b5873.2.all (fun w => decide (numericShortKey w = b5873.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5873 : (mixedCheck b5873 || distinguishes numericPairs b5873) = true := by
  rw [show mixedCheck b5873 = true from (numericMixedCheck_eq b5873).symm.trans (by decide +kernel : numericMixedCheck b5873 = true), Bool.true_or]

private theorem pass5873 : (mixedCheck b5873 || distinguishes numericPairs b5873 || distinguishes (singletonReturnSignature [32]) b5873) = true := by
  rw [baseline5873, Bool.true_or]

def b5874 : Bucket := ([4327, 395, 1457], [[11, 9, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5874 : b5874.2.all (fun w => decide (numericShortKey w = b5874.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5874 : (mixedCheck b5874 || distinguishes numericPairs b5874) = true := by
  rw [show mixedCheck b5874 = true from (numericMixedCheck_eq b5874).symm.trans (by decide +kernel : numericMixedCheck b5874 = true), Bool.true_or]

private theorem pass5874 : (mixedCheck b5874 || distinguishes numericPairs b5874 || distinguishes (singletonReturnSignature [32]) b5874) = true := by
  rw [baseline5874, Bool.true_or]

def b5875 : Bucket := ([4328, 352, 1227], [[7, 5, 5, 3, 3, 3, 3, 3, 2, 2, 1]])

private theorem hs5875 : b5875.2.all (fun w => decide (numericShortKey w = b5875.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5875 : (mixedCheck b5875 || distinguishes numericPairs b5875) = true := by
  rw [show mixedCheck b5875 = true from (numericMixedCheck_eq b5875).symm.trans (by decide +kernel : numericMixedCheck b5875 = true), Bool.true_or]

private theorem pass5875 : (mixedCheck b5875 || distinguishes numericPairs b5875 || distinguishes (singletonReturnSignature [32]) b5875) = true := by
  rw [baseline5875, Bool.true_or]

def b5876 : Bucket := ([4329, 346, 1179], [[8, 6, 6, 4, 4, 4, 3, 2], [8, 8, 7, 6, 3, 3, 1, 1]])

private theorem hs5876 : b5876.2.all (fun w => decide (numericShortKey w = b5876.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5876 : (mixedCheck b5876 || distinguishes numericPairs b5876) = true := by
  rw [show mixedCheck b5876 = true from (numericMixedCheck_eq b5876).symm.trans (by decide +kernel : numericMixedCheck b5876 = true), Bool.true_or]

private theorem pass5876 : (mixedCheck b5876 || distinguishes numericPairs b5876 || distinguishes (singletonReturnSignature [32]) b5876) = true := by
  rw [baseline5876, Bool.true_or]

def b5877 : Bucket := ([4329, 379, 1397], [[8, 5, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5877 : b5877.2.all (fun w => decide (numericShortKey w = b5877.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5877 : (mixedCheck b5877 || distinguishes numericPairs b5877) = true := by
  rw [show mixedCheck b5877 = true from (numericMixedCheck_eq b5877).symm.trans (by decide +kernel : numericMixedCheck b5877 = true), Bool.true_or]

private theorem pass5877 : (mixedCheck b5877 || distinguishes numericPairs b5877 || distinguishes (singletonReturnSignature [32]) b5877) = true := by
  rw [baseline5877, Bool.true_or]

def b5878 : Bucket := ([4330, 341, 1150], [[7, 6, 6, 5, 4, 4, 3, 1, 1]])

private theorem hs5878 : b5878.2.all (fun w => decide (numericShortKey w = b5878.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5878 : (mixedCheck b5878 || distinguishes numericPairs b5878) = true := by
  rw [show mixedCheck b5878 = true from (numericMixedCheck_eq b5878).symm.trans (by decide +kernel : numericMixedCheck b5878 = true), Bool.true_or]

private theorem pass5878 : (mixedCheck b5878 || distinguishes numericPairs b5878 || distinguishes (singletonReturnSignature [32]) b5878) = true := by
  rw [baseline5878, Bool.true_or]

def b5879 : Bucket := ([4330, 345, 1163], [[7, 6, 5, 5, 5, 3, 2, 2, 2]])

private theorem hs5879 : b5879.2.all (fun w => decide (numericShortKey w = b5879.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5879 : (mixedCheck b5879 || distinguishes numericPairs b5879) = true := by
  rw [show mixedCheck b5879 = true from (numericMixedCheck_eq b5879).symm.trans (by decide +kernel : numericMixedCheck b5879 = true), Bool.true_or]

private theorem pass5879 : (mixedCheck b5879 || distinguishes numericPairs b5879 || distinguishes (singletonReturnSignature [32]) b5879) = true := by
  rw [baseline5879, Bool.true_or]

def b5880 : Bucket := ([4330, 357, 1212], [[7, 7, 7, 4, 3, 3, 2, 2, 2]])

private theorem hs5880 : b5880.2.all (fun w => decide (numericShortKey w = b5880.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5880 : (mixedCheck b5880 || distinguishes numericPairs b5880) = true := by
  rw [show mixedCheck b5880 = true from (numericMixedCheck_eq b5880).symm.trans (by decide +kernel : numericMixedCheck b5880 = true), Bool.true_or]

private theorem pass5880 : (mixedCheck b5880 || distinguishes numericPairs b5880 || distinguishes (singletonReturnSignature [32]) b5880) = true := by
  rw [baseline5880, Bool.true_or]

def b5881 : Bucket := ([4330, 396, 1494], [[11, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5881 : b5881.2.all (fun w => decide (numericShortKey w = b5881.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5881 : (mixedCheck b5881 || distinguishes numericPairs b5881) = true := by
  rw [show mixedCheck b5881 = true from (numericMixedCheck_eq b5881).symm.trans (by decide +kernel : numericMixedCheck b5881 = true), Bool.true_or]

private theorem pass5881 : (mixedCheck b5881 || distinguishes numericPairs b5881 || distinguishes (singletonReturnSignature [32]) b5881) = true := by
  rw [baseline5881, Bool.true_or]

def b5882 : Bucket := ([4331, 362, 1260], [[6, 6, 5, 5, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs5882 : b5882.2.all (fun w => decide (numericShortKey w = b5882.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5882 : (mixedCheck b5882 || distinguishes numericPairs b5882) = true := by
  rw [show mixedCheck b5882 = true from (numericMixedCheck_eq b5882).symm.trans (by decide +kernel : numericMixedCheck b5882 = true), Bool.true_or]

private theorem pass5882 : (mixedCheck b5882 || distinguishes numericPairs b5882 || distinguishes (singletonReturnSignature [32]) b5882) = true := by
  rw [baseline5882, Bool.true_or]

def b5883 : Bucket := ([4331, 393, 1434], [[10, 6, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5883 : b5883.2.all (fun w => decide (numericShortKey w = b5883.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5883 : (mixedCheck b5883 || distinguishes numericPairs b5883) = true := by
  rw [show mixedCheck b5883 = true from (numericMixedCheck_eq b5883).symm.trans (by decide +kernel : numericMixedCheck b5883 = true), Bool.true_or]

private theorem pass5883 : (mixedCheck b5883 || distinguishes numericPairs b5883 || distinguishes (singletonReturnSignature [32]) b5883) = true := by
  rw [baseline5883, Bool.true_or]

def b5884 : Bucket := ([4332, 360, 1295], [[7, 4, 4, 4, 3, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs5884 : b5884.2.all (fun w => decide (numericShortKey w = b5884.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5884 : (mixedCheck b5884 || distinguishes numericPairs b5884) = true := by
  rw [show mixedCheck b5884 = true from (numericMixedCheck_eq b5884).symm.trans (by decide +kernel : numericMixedCheck b5884 = true), Bool.true_or]

private theorem pass5884 : (mixedCheck b5884 || distinguishes numericPairs b5884 || distinguishes (singletonReturnSignature [32]) b5884) = true := by
  rw [baseline5884, Bool.true_or]

def b5885 : Bucket := ([4332, 366, 1328], [[7, 6, 3, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs5885 : b5885.2.all (fun w => decide (numericShortKey w = b5885.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5885 : (mixedCheck b5885 || distinguishes numericPairs b5885) = true := by
  rw [show mixedCheck b5885 = true from (numericMixedCheck_eq b5885).symm.trans (by decide +kernel : numericMixedCheck b5885 = true), Bool.true_or]

private theorem pass5885 : (mixedCheck b5885 || distinguishes numericPairs b5885 || distinguishes (singletonReturnSignature [32]) b5885) = true := by
  rw [baseline5885, Bool.true_or]

def b5886 : Bucket := ([4332, 380, 1390], [[11, 4, 4, 3, 3, 2, 2, 2, 2, 2, 2], [11, 11, 5, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5886 : b5886.2.all (fun w => decide (numericShortKey w = b5886.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5886 : (mixedCheck b5886 || distinguishes numericPairs b5886) = true := by
  rw [show mixedCheck b5886 = true from (numericMixedCheck_eq b5886).symm.trans (by decide +kernel : numericMixedCheck b5886 = true), Bool.true_or]

private theorem pass5886 : (mixedCheck b5886 || distinguishes numericPairs b5886 || distinguishes (singletonReturnSignature [32]) b5886) = true := by
  rw [baseline5886, Bool.true_or]

def b5887 : Bucket := ([4333, 364, 1261], [[7, 6, 6, 5, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs5887 : b5887.2.all (fun w => decide (numericShortKey w = b5887.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5887 : (mixedCheck b5887 || distinguishes numericPairs b5887) = true := by
  rw [show mixedCheck b5887 = true from (numericMixedCheck_eq b5887).symm.trans (by decide +kernel : numericMixedCheck b5887 = true), Bool.true_or]

private theorem pass5887 : (mixedCheck b5887 || distinguishes numericPairs b5887 || distinguishes (singletonReturnSignature [32]) b5887) = true := by
  rw [baseline5887, Bool.true_or]

def chunk45 : List Bucket := [b5760, b5761, b5762, b5763, b5764, b5765, b5766, b5767, b5768, b5769, b5770, b5771, b5772, b5773, b5774, b5775, b5776, b5777, b5778, b5779, b5780, b5781, b5782, b5783, b5784, b5785, b5786, b5787, b5788, b5789, b5790, b5791, b5792, b5793, b5794, b5795, b5796, b5797, b5798, b5799, b5800, b5801, b5802, b5803, b5804, b5805, b5806, b5807, b5808, b5809, b5810, b5811, b5812, b5813, b5814, b5815, b5816, b5817, b5818, b5819, b5820, b5821, b5822, b5823, b5824, b5825, b5826, b5827, b5828, b5829, b5830, b5831, b5832, b5833, b5834, b5835, b5836, b5837, b5838, b5839, b5840, b5841, b5842, b5843, b5844, b5845, b5846, b5847, b5848, b5849, b5850, b5851, b5852, b5853, b5854, b5855, b5856, b5857, b5858, b5859, b5860, b5861, b5862, b5863, b5864, b5865, b5866, b5867, b5868, b5869, b5870, b5871, b5872, b5873, b5874, b5875, b5876, b5877, b5878, b5879, b5880, b5881, b5882, b5883, b5884, b5885, b5886, b5887]

theorem chunk45_checks : chunk45.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnSignature [32]) g) = true := by
  simp only [chunk45, List.all_cons, List.all_nil, Bool.true_and, pass5760, pass5761, pass5762, pass5763, pass5764, pass5765, pass5766, pass5767, pass5768, pass5769, pass5770, pass5771, pass5772, pass5773, pass5774, pass5775, pass5776, pass5777, pass5778, pass5779, pass5780, pass5781, pass5782, pass5783, pass5784, pass5785, pass5786, pass5787, pass5788, pass5789, pass5790, pass5791, pass5792, pass5793, pass5794, pass5795, pass5796, pass5797, pass5798, pass5799, pass5800, pass5801, pass5802, pass5803, pass5804, pass5805, pass5806, pass5807, pass5808, pass5809, pass5810, pass5811, pass5812, pass5813, pass5814, pass5815, pass5816, pass5817, pass5818, pass5819, pass5820, pass5821, pass5822, pass5823, pass5824, pass5825, pass5826, pass5827, pass5828, pass5829, pass5830, pass5831, pass5832, pass5833, pass5834, pass5835, pass5836, pass5837, pass5838, pass5839, pass5840, pass5841, pass5842, pass5843, pass5844, pass5845, pass5846, pass5847, pass5848, pass5849, pass5850, pass5851, pass5852, pass5853, pass5854, pass5855, pass5856, pass5857, pass5858, pass5859, pass5860, pass5861, pass5862, pass5863, pass5864, pass5865, pass5866, pass5867, pass5868, pass5869, pass5870, pass5871, pass5872, pass5873, pass5874, pass5875, pass5876, pass5877, pass5878, pass5879, pass5880, pass5881, pass5882, pass5883, pass5884, pass5885, pass5886, pass5887]

theorem chunk45_keys : chunk45.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk45, List.all_cons, List.all_nil, Bool.true_and, hs5760, hs5761, hs5762, hs5763, hs5764, hs5765, hs5766, hs5767, hs5768, hs5769, hs5770, hs5771, hs5772, hs5773, hs5774, hs5775, hs5776, hs5777, hs5778, hs5779, hs5780, hs5781, hs5782, hs5783, hs5784, hs5785, hs5786, hs5787, hs5788, hs5789, hs5790, hs5791, hs5792, hs5793, hs5794, hs5795, hs5796, hs5797, hs5798, hs5799, hs5800, hs5801, hs5802, hs5803, hs5804, hs5805, hs5806, hs5807, hs5808, hs5809, hs5810, hs5811, hs5812, hs5813, hs5814, hs5815, hs5816, hs5817, hs5818, hs5819, hs5820, hs5821, hs5822, hs5823, hs5824, hs5825, hs5826, hs5827, hs5828, hs5829, hs5830, hs5831, hs5832, hs5833, hs5834, hs5835, hs5836, hs5837, hs5838, hs5839, hs5840, hs5841, hs5842, hs5843, hs5844, hs5845, hs5846, hs5847, hs5848, hs5849, hs5850, hs5851, hs5852, hs5853, hs5854, hs5855, hs5856, hs5857, hs5858, hs5859, hs5860, hs5861, hs5862, hs5863, hs5864, hs5865, hs5866, hs5867, hs5868, hs5869, hs5870, hs5871, hs5872, hs5873, hs5874, hs5875, hs5876, hs5877, hs5878, hs5879, hs5880, hs5881, hs5882, hs5883, hs5884, hs5885, hs5886, hs5887]

end AllDiagrams.NumericCompact37
