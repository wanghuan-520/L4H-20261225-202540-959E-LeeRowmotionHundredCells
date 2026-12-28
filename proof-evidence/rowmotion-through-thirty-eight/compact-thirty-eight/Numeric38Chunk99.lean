import Area38Feature

import ListCornerPeriodComparison

import MemoKey

namespace AllDiagrams.NumericCompact38

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b12672 : Bucket := ([8332, 426, 1839], [[10, 8, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12672 : b12672.2.all (fun w => decide (numericShortKey w = b12672.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12672 : (mixedCheck b12672 || distinguishes numericPairs b12672) = true := by
  rw [show mixedCheck b12672 = true from (numericMixedCheck_eq b12672).symm.trans (by decide +kernel : numericMixedCheck b12672 = true), Bool.true_or]

private theorem pass12672 : (mixedCheck b12672 || distinguishes numericPairs b12672 || distinguishes area38Feature b12672) = true := by
  rw [baseline12672, Bool.true_or]

def b12673 : Bucket := ([8339, 423, 1834], [[10, 6, 5, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12673 : b12673.2.all (fun w => decide (numericShortKey w = b12673.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12673 : (mixedCheck b12673 || distinguishes numericPairs b12673) = true := by
  rw [show mixedCheck b12673 = true from (numericMixedCheck_eq b12673).symm.trans (by decide +kernel : numericMixedCheck b12673 = true), Bool.true_or]

private theorem pass12673 : (mixedCheck b12673 || distinguishes numericPairs b12673 || distinguishes area38Feature b12673) = true := by
  rw [baseline12673, Bool.true_or]

def b12674 : Bucket := ([8344, 414, 1750], [[10, 8, 4, 4, 3, 3, 2, 2, 1, 1], [10, 8, 6, 4, 2, 2, 2, 2, 1, 1]])

private theorem hs12674 : b12674.2.all (fun w => decide (numericShortKey w = b12674.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12674 : (mixedCheck b12674 || distinguishes numericPairs b12674) = true := by
  rw [show mixedCheck b12674 = true from (numericMixedCheck_eq b12674).symm.trans (by decide +kernel : numericMixedCheck b12674 = true), Bool.true_or]

private theorem pass12674 : (mixedCheck b12674 || distinguishes numericPairs b12674 || distinguishes area38Feature b12674) = true := by
  rw [baseline12674, Bool.true_or]

def b12675 : Bucket := ([8349, 414, 1764], [[9, 6, 5, 3, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs12675 : b12675.2.all (fun w => decide (numericShortKey w = b12675.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12675 : (mixedCheck b12675 || distinguishes numericPairs b12675) = true := by
  rw [show mixedCheck b12675 = true from (numericMixedCheck_eq b12675).symm.trans (by decide +kernel : numericMixedCheck b12675 = true), Bool.true_or]

private theorem pass12675 : (mixedCheck b12675 || distinguishes numericPairs b12675 || distinguishes area38Feature b12675) = true := by
  rw [baseline12675, Bool.true_or]

def b12676 : Bucket := ([8357, 412, 1735], [[8, 6, 5, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs12676 : b12676.2.all (fun w => decide (numericShortKey w = b12676.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12676 : (mixedCheck b12676 || distinguishes numericPairs b12676) = true := by
  rw [show mixedCheck b12676 = true from (numericMixedCheck_eq b12676).symm.trans (by decide +kernel : numericMixedCheck b12676 = true), Bool.true_or]

private theorem pass12676 : (mixedCheck b12676 || distinguishes numericPairs b12676 || distinguishes area38Feature b12676) = true := by
  rw [baseline12676, Bool.true_or]

def b12677 : Bucket := ([8357, 423, 1820], [[10, 7, 5, 3, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs12677 : b12677.2.all (fun w => decide (numericShortKey w = b12677.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12677 : (mixedCheck b12677 || distinguishes numericPairs b12677) = true := by
  rw [show mixedCheck b12677 = true from (numericMixedCheck_eq b12677).symm.trans (by decide +kernel : numericMixedCheck b12677 = true), Bool.true_or]

private theorem pass12677 : (mixedCheck b12677 || distinguishes numericPairs b12677 || distinguishes area38Feature b12677) = true := by
  rw [baseline12677, Bool.true_or]

def b12678 : Bucket := ([8358, 426, 1844], [[10, 7, 6, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12678 : b12678.2.all (fun w => decide (numericShortKey w = b12678.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12678 : (mixedCheck b12678 || distinguishes numericPairs b12678) = true := by
  rw [show mixedCheck b12678 = true from (numericMixedCheck_eq b12678).symm.trans (by decide +kernel : numericMixedCheck b12678 = true), Bool.true_or]

private theorem pass12678 : (mixedCheck b12678 || distinguishes numericPairs b12678 || distinguishes area38Feature b12678) = true := by
  rw [baseline12678, Bool.true_or]

def b12679 : Bucket := ([8358, 434, 1908], [[11, 7, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12679 : b12679.2.all (fun w => decide (numericShortKey w = b12679.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12679 : (mixedCheck b12679 || distinguishes numericPairs b12679) = true := by
  rw [show mixedCheck b12679 = true from (numericMixedCheck_eq b12679).symm.trans (by decide +kernel : numericMixedCheck b12679 = true), Bool.true_or]

private theorem pass12679 : (mixedCheck b12679 || distinguishes numericPairs b12679 || distinguishes area38Feature b12679) = true := by
  rw [baseline12679, Bool.true_or]

def b12680 : Bucket := ([8360, 414, 1738], [[9, 9, 5, 4, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs12680 : b12680.2.all (fun w => decide (numericShortKey w = b12680.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12680 : (mixedCheck b12680 || distinguishes numericPairs b12680) = true := by
  rw [show mixedCheck b12680 = true from (numericMixedCheck_eq b12680).symm.trans (by decide +kernel : numericMixedCheck b12680 = true), Bool.true_or]

private theorem pass12680 : (mixedCheck b12680 || distinguishes numericPairs b12680 || distinguishes area38Feature b12680) = true := by
  rw [baseline12680, Bool.true_or]

def b12681 : Bucket := ([8360, 421, 1820], [[10, 7, 5, 5, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12681 : b12681.2.all (fun w => decide (numericShortKey w = b12681.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12681 : (mixedCheck b12681 || distinguishes numericPairs b12681) = true := by
  rw [show mixedCheck b12681 = true from (numericMixedCheck_eq b12681).symm.trans (by decide +kernel : numericMixedCheck b12681 = true), Bool.true_or]

private theorem pass12681 : (mixedCheck b12681 || distinguishes numericPairs b12681 || distinguishes area38Feature b12681) = true := by
  rw [baseline12681, Bool.true_or]

def b12682 : Bucket := ([8362, 403, 1668], [[8, 7, 5, 4, 4, 3, 2, 2, 1, 1, 1]])

private theorem hs12682 : b12682.2.all (fun w => decide (numericShortKey w = b12682.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12682 : (mixedCheck b12682 || distinguishes numericPairs b12682) = true := by
  rw [show mixedCheck b12682 = true from (numericMixedCheck_eq b12682).symm.trans (by decide +kernel : numericMixedCheck b12682 = true), Bool.true_or]

private theorem pass12682 : (mixedCheck b12682 || distinguishes numericPairs b12682 || distinguishes area38Feature b12682) = true := by
  rw [baseline12682, Bool.true_or]

def b12683 : Bucket := ([8362, 404, 1691], [[9, 6, 5, 5, 4, 3, 2, 1, 1, 1, 1]])

private theorem hs12683 : b12683.2.all (fun w => decide (numericShortKey w = b12683.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12683 : (mixedCheck b12683 || distinguishes numericPairs b12683) = true := by
  rw [show mixedCheck b12683 = true from (numericMixedCheck_eq b12683).symm.trans (by decide +kernel : numericMixedCheck b12683 = true), Bool.true_or]

private theorem pass12683 : (mixedCheck b12683 || distinguishes numericPairs b12683 || distinguishes area38Feature b12683) = true := by
  rw [baseline12683, Bool.true_or]

def b12684 : Bucket := ([8362, 413, 1764], [[10, 6, 4, 4, 4, 3, 2, 2, 1, 1, 1]])

private theorem hs12684 : b12684.2.all (fun w => decide (numericShortKey w = b12684.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12684 : (mixedCheck b12684 || distinguishes numericPairs b12684) = true := by
  rw [show mixedCheck b12684 = true from (numericMixedCheck_eq b12684).symm.trans (by decide +kernel : numericMixedCheck b12684 = true), Bool.true_or]

private theorem pass12684 : (mixedCheck b12684 || distinguishes numericPairs b12684 || distinguishes area38Feature b12684) = true := by
  rw [baseline12684, Bool.true_or]

def b12685 : Bucket := ([8362, 429, 1882], [[11, 8, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12685 : b12685.2.all (fun w => decide (numericShortKey w = b12685.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12685 : (mixedCheck b12685 || distinguishes numericPairs b12685) = true := by
  rw [show mixedCheck b12685 = true from (numericMixedCheck_eq b12685).symm.trans (by decide +kernel : numericMixedCheck b12685 = true), Bool.true_or]

private theorem pass12685 : (mixedCheck b12685 || distinguishes numericPairs b12685 || distinguishes area38Feature b12685) = true := by
  rw [baseline12685, Bool.true_or]

def b12686 : Bucket := ([8366, 407, 1682], [[9, 7, 6, 4, 3, 2, 2, 2, 2, 1]])

private theorem hs12686 : b12686.2.all (fun w => decide (numericShortKey w = b12686.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12686 : (mixedCheck b12686 || distinguishes numericPairs b12686) = true := by
  rw [show mixedCheck b12686 = true from (numericMixedCheck_eq b12686).symm.trans (by decide +kernel : numericMixedCheck b12686 = true), Bool.true_or]

private theorem pass12686 : (mixedCheck b12686 || distinguishes numericPairs b12686 || distinguishes area38Feature b12686) = true := by
  rw [baseline12686, Bool.true_or]

def b12687 : Bucket := ([8366, 421, 1793], [[9, 8, 5, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12687 : b12687.2.all (fun w => decide (numericShortKey w = b12687.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12687 : (mixedCheck b12687 || distinguishes numericPairs b12687) = true := by
  rw [show mixedCheck b12687 = true from (numericMixedCheck_eq b12687).symm.trans (by decide +kernel : numericMixedCheck b12687 = true), Bool.true_or]

private theorem pass12687 : (mixedCheck b12687 || distinguishes numericPairs b12687 || distinguishes area38Feature b12687) = true := by
  rw [baseline12687, Bool.true_or]

def b12688 : Bucket := ([8376, 405, 1675], [[8, 7, 6, 4, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs12688 : b12688.2.all (fun w => decide (numericShortKey w = b12688.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12688 : (mixedCheck b12688 || distinguishes numericPairs b12688) = true := by
  rw [show mixedCheck b12688 = true from (numericMixedCheck_eq b12688).symm.trans (by decide +kernel : numericMixedCheck b12688 = true), Bool.true_or]

private theorem pass12688 : (mixedCheck b12688 || distinguishes numericPairs b12688 || distinguishes area38Feature b12688) = true := by
  rw [baseline12688, Bool.true_or]

def b12689 : Bucket := ([8378, 411, 1720], [[8, 7, 5, 4, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs12689 : b12689.2.all (fun w => decide (numericShortKey w = b12689.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12689 : (mixedCheck b12689 || distinguishes numericPairs b12689) = true := by
  rw [show mixedCheck b12689 = true from (numericMixedCheck_eq b12689).symm.trans (by decide +kernel : numericMixedCheck b12689 = true), Bool.true_or]

private theorem pass12689 : (mixedCheck b12689 || distinguishes numericPairs b12689 || distinguishes area38Feature b12689) = true := by
  rw [baseline12689, Bool.true_or]

def b12690 : Bucket := ([8379, 411, 1743], [[9, 6, 5, 4, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs12690 : b12690.2.all (fun w => decide (numericShortKey w = b12690.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12690 : (mixedCheck b12690 || distinguishes numericPairs b12690) = true := by
  rw [show mixedCheck b12690 = true from (numericMixedCheck_eq b12690).symm.trans (by decide +kernel : numericMixedCheck b12690 = true), Bool.true_or]

private theorem pass12690 : (mixedCheck b12690 || distinguishes numericPairs b12690 || distinguishes area38Feature b12690) = true := by
  rw [baseline12690, Bool.true_or]

def b12691 : Bucket := ([8381, 419, 1805], [[10, 6, 4, 3, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs12691 : b12691.2.all (fun w => decide (numericShortKey w = b12691.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12691 : (mixedCheck b12691 || distinguishes numericPairs b12691) = true := by
  rw [show mixedCheck b12691 = true from (numericMixedCheck_eq b12691).symm.trans (by decide +kernel : numericMixedCheck b12691 = true), Bool.true_or]

private theorem pass12691 : (mixedCheck b12691 || distinguishes numericPairs b12691 || distinguishes area38Feature b12691) = true := by
  rw [baseline12691, Bool.true_or]

def b12692 : Bucket := ([8382, 405, 1684], [[9, 8, 6, 4, 4, 2, 2, 1, 1, 1]])

private theorem hs12692 : b12692.2.all (fun w => decide (numericShortKey w = b12692.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12692 : (mixedCheck b12692 || distinguishes numericPairs b12692) = true := by
  rw [show mixedCheck b12692 = true from (numericMixedCheck_eq b12692).symm.trans (by decide +kernel : numericMixedCheck b12692 = true), Bool.true_or]

private theorem pass12692 : (mixedCheck b12692 || distinguishes numericPairs b12692 || distinguishes area38Feature b12692) = true := by
  rw [baseline12692, Bool.true_or]

def b12693 : Bucket := ([8382, 417, 1792], [[10, 7, 4, 4, 4, 2, 2, 2, 1, 1, 1]])

private theorem hs12693 : b12693.2.all (fun w => decide (numericShortKey w = b12693.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12693 : (mixedCheck b12693 || distinguishes numericPairs b12693) = true := by
  rw [show mixedCheck b12693 = true from (numericMixedCheck_eq b12693).symm.trans (by decide +kernel : numericMixedCheck b12693 = true), Bool.true_or]

private theorem pass12693 : (mixedCheck b12693 || distinguishes numericPairs b12693 || distinguishes area38Feature b12693) = true := by
  rw [baseline12693, Bool.true_or]

def b12694 : Bucket := ([8383, 429, 1865], [[10, 7, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12694 : b12694.2.all (fun w => decide (numericShortKey w = b12694.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12694 : (mixedCheck b12694 || distinguishes numericPairs b12694) = true := by
  rw [show mixedCheck b12694 = true from (numericMixedCheck_eq b12694).symm.trans (by decide +kernel : numericMixedCheck b12694 = true), Bool.true_or]

private theorem pass12694 : (mixedCheck b12694 || distinguishes numericPairs b12694 || distinguishes area38Feature b12694) = true := by
  rw [baseline12694, Bool.true_or]

def b12695 : Bucket := ([8385, 419, 1792], [[10, 7, 5, 4, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs12695 : b12695.2.all (fun w => decide (numericShortKey w = b12695.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12695 : (mixedCheck b12695 || distinguishes numericPairs b12695) = true := by
  rw [show mixedCheck b12695 = true from (numericMixedCheck_eq b12695).symm.trans (by decide +kernel : numericMixedCheck b12695 = true), Bool.true_or]

private theorem pass12695 : (mixedCheck b12695 || distinguishes numericPairs b12695 || distinguishes area38Feature b12695) = true := by
  rw [baseline12695, Bool.true_or]

def b12696 : Bucket := ([8385, 421, 1803], [[9, 7, 6, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12696 : b12696.2.all (fun w => decide (numericShortKey w = b12696.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12696 : (mixedCheck b12696 || distinguishes numericPairs b12696) = true := by
  rw [show mixedCheck b12696 = true from (numericMixedCheck_eq b12696).symm.trans (by decide +kernel : numericMixedCheck b12696 = true), Bool.true_or]

private theorem pass12696 : (mixedCheck b12696 || distinguishes numericPairs b12696 || distinguishes area38Feature b12696) = true := by
  rw [baseline12696, Bool.true_or]

def b12697 : Bucket := ([8385, 423, 1824], [[10, 7, 6, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs12697 : b12697.2.all (fun w => decide (numericShortKey w = b12697.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12697 : (mixedCheck b12697 || distinguishes numericPairs b12697) = true := by
  rw [show mixedCheck b12697 = true from (numericMixedCheck_eq b12697).symm.trans (by decide +kernel : numericMixedCheck b12697 = true), Bool.true_or]

private theorem pass12697 : (mixedCheck b12697 || distinguishes numericPairs b12697 || distinguishes area38Feature b12697) = true := by
  rw [baseline12697, Bool.true_or]

def b12698 : Bucket := ([8387, 420, 1808], [[9, 7, 4, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12698 : b12698.2.all (fun w => decide (numericShortKey w = b12698.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12698 : (mixedCheck b12698 || distinguishes numericPairs b12698) = true := by
  rw [show mixedCheck b12698 = true from (numericMixedCheck_eq b12698).symm.trans (by decide +kernel : numericMixedCheck b12698 = true), Bool.true_or]

private theorem pass12698 : (mixedCheck b12698 || distinguishes numericPairs b12698 || distinguishes area38Feature b12698) = true := by
  rw [baseline12698, Bool.true_or]

def b12699 : Bucket := ([8387, 424, 1826], [[11, 7, 5, 3, 2, 2, 2, 2, 2, 1, 1], [11, 9, 4, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs12699 : b12699.2.all (fun w => decide (numericShortKey w = b12699.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12699 : (mixedCheck b12699 || distinguishes numericPairs b12699) = true := by
  rw [show mixedCheck b12699 = true from (numericMixedCheck_eq b12699).symm.trans (by decide +kernel : numericMixedCheck b12699 = true), Bool.true_or]

private theorem pass12699 : (mixedCheck b12699 || distinguishes numericPairs b12699 || distinguishes area38Feature b12699) = true := by
  rw [baseline12699, Bool.true_or]

def b12700 : Bucket := ([8388, 432, 1891], [[11, 8, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12700 : b12700.2.all (fun w => decide (numericShortKey w = b12700.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12700 : (mixedCheck b12700 || distinguishes numericPairs b12700) = true := by
  rw [show mixedCheck b12700 = true from (numericMixedCheck_eq b12700).symm.trans (by decide +kernel : numericMixedCheck b12700 = true), Bool.true_or]

private theorem pass12700 : (mixedCheck b12700 || distinguishes numericPairs b12700 || distinguishes area38Feature b12700) = true := by
  rw [baseline12700, Bool.true_or]

def b12701 : Bucket := ([8390, 418, 1797], [[9, 6, 4, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs12701 : b12701.2.all (fun w => decide (numericShortKey w = b12701.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12701 : (mixedCheck b12701 || distinguishes numericPairs b12701) = true := by
  rw [show mixedCheck b12701 = true from (numericMixedCheck_eq b12701).symm.trans (by decide +kernel : numericMixedCheck b12701 = true), Bool.true_or]

private theorem pass12701 : (mixedCheck b12701 || distinguishes numericPairs b12701 || distinguishes area38Feature b12701) = true := by
  rw [baseline12701, Bool.true_or]

def b12702 : Bucket := ([8393, 434, 1918], [[12, 6, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12702 : b12702.2.all (fun w => decide (numericShortKey w = b12702.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12702 : (mixedCheck b12702 || distinguishes numericPairs b12702) = true := by
  rw [show mixedCheck b12702 = true from (numericMixedCheck_eq b12702).symm.trans (by decide +kernel : numericMixedCheck b12702 = true), Bool.true_or]

private theorem pass12702 : (mixedCheck b12702 || distinguishes numericPairs b12702 || distinguishes area38Feature b12702) = true := by
  rw [baseline12702, Bool.true_or]

def b12703 : Bucket := ([8394, 415, 1780], [[10, 7, 4, 4, 4, 3, 2, 1, 1, 1, 1]])

private theorem hs12703 : b12703.2.all (fun w => decide (numericShortKey w = b12703.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12703 : (mixedCheck b12703 || distinguishes numericPairs b12703) = true := by
  rw [show mixedCheck b12703 = true from (numericMixedCheck_eq b12703).symm.trans (by decide +kernel : numericMixedCheck b12703 = true), Bool.true_or]

private theorem pass12703 : (mixedCheck b12703 || distinguishes numericPairs b12703 || distinguishes area38Feature b12703) = true := by
  rw [baseline12703, Bool.true_or]

def b12704 : Bucket := ([8396, 416, 1763], [[8, 6, 5, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12704 : b12704.2.all (fun w => decide (numericShortKey w = b12704.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12704 : (mixedCheck b12704 || distinguishes numericPairs b12704) = true := by
  rw [show mixedCheck b12704 = true from (numericMixedCheck_eq b12704).symm.trans (by decide +kernel : numericMixedCheck b12704 = true), Bool.true_or]

private theorem pass12704 : (mixedCheck b12704 || distinguishes numericPairs b12704 || distinguishes area38Feature b12704) = true := by
  rw [baseline12704, Bool.true_or]

def b12705 : Bucket := ([8396, 423, 1814], [[9, 8, 5, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12705 : b12705.2.all (fun w => decide (numericShortKey w = b12705.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12705 : (mixedCheck b12705 || distinguishes numericPairs b12705) = true := by
  rw [show mixedCheck b12705 = true from (numericMixedCheck_eq b12705).symm.trans (by decide +kernel : numericMixedCheck b12705 = true), Bool.true_or]

private theorem pass12705 : (mixedCheck b12705 || distinguishes numericPairs b12705 || distinguishes area38Feature b12705) = true := by
  rw [baseline12705, Bool.true_or]

def b12706 : Bucket := ([8397, 414, 1747], [[8, 7, 5, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12706 : b12706.2.all (fun w => decide (numericShortKey w = b12706.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12706 : (mixedCheck b12706 || distinguishes numericPairs b12706) = true := by
  rw [show mixedCheck b12706 = true from (numericMixedCheck_eq b12706).symm.trans (by decide +kernel : numericMixedCheck b12706 = true), Bool.true_or]

private theorem pass12706 : (mixedCheck b12706 || distinguishes numericPairs b12706 || distinguishes area38Feature b12706) = true := by
  rw [baseline12706, Bool.true_or]

def b12707 : Bucket := ([8397, 429, 1868], [[11, 8, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs12707 : b12707.2.all (fun w => decide (numericShortKey w = b12707.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12707 : (mixedCheck b12707 || distinguishes numericPairs b12707) = true := by
  rw [show mixedCheck b12707 = true from (numericMixedCheck_eq b12707).symm.trans (by decide +kernel : numericMixedCheck b12707 = true), Bool.true_or]

private theorem pass12707 : (mixedCheck b12707 || distinguishes numericPairs b12707 || distinguishes area38Feature b12707) = true := by
  rw [baseline12707, Bool.true_or]

def b12708 : Bucket := ([8402, 422, 1818], [[9, 7, 5, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12708 : b12708.2.all (fun w => decide (numericShortKey w = b12708.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12708 : (mixedCheck b12708 || distinguishes numericPairs b12708) = true := by
  rw [show mixedCheck b12708 = true from (numericMixedCheck_eq b12708).symm.trans (by decide +kernel : numericMixedCheck b12708 = true), Bool.true_or]

private theorem pass12708 : (mixedCheck b12708 || distinguishes numericPairs b12708 || distinguishes area38Feature b12708) = true := by
  rw [baseline12708, Bool.true_or]

def b12709 : Bucket := ([8403, 412, 1755], [[10, 7, 5, 5, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs12709 : b12709.2.all (fun w => decide (numericShortKey w = b12709.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12709 : (mixedCheck b12709 || distinguishes numericPairs b12709) = true := by
  rw [show mixedCheck b12709 = true from (numericMixedCheck_eq b12709).symm.trans (by decide +kernel : numericMixedCheck b12709 = true), Bool.true_or]

private theorem pass12709 : (mixedCheck b12709 || distinguishes numericPairs b12709 || distinguishes area38Feature b12709) = true := by
  rw [baseline12709, Bool.true_or]

def b12710 : Bucket := ([8405, 411, 1719], [[8, 7, 6, 4, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs12710 : b12710.2.all (fun w => decide (numericShortKey w = b12710.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12710 : (mixedCheck b12710 || distinguishes numericPairs b12710) = true := by
  rw [show mixedCheck b12710 = true from (numericMixedCheck_eq b12710).symm.trans (by decide +kernel : numericMixedCheck b12710 = true), Bool.true_or]

private theorem pass12710 : (mixedCheck b12710 || distinguishes numericPairs b12710 || distinguishes area38Feature b12710) = true := by
  rw [baseline12710, Bool.true_or]

def b12711 : Bucket := ([8405, 417, 1781], [[9, 7, 4, 4, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs12711 : b12711.2.all (fun w => decide (numericShortKey w = b12711.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12711 : (mixedCheck b12711 || distinguishes numericPairs b12711) = true := by
  rw [show mixedCheck b12711 = true from (numericMixedCheck_eq b12711).symm.trans (by decide +kernel : numericMixedCheck b12711 = true), Bool.true_or]

private theorem pass12711 : (mixedCheck b12711 || distinguishes numericPairs b12711 || distinguishes area38Feature b12711) = true := by
  rw [baseline12711, Bool.true_or]

def b12712 : Bucket := ([8406, 407, 1716], [[10, 6, 6, 4, 4, 3, 2, 1, 1, 1], [10, 7, 6, 5, 3, 3, 1, 1, 1, 1]])

private theorem hs12712 : b12712.2.all (fun w => decide (numericShortKey w = b12712.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12712 : (mixedCheck b12712 || distinguishes numericPairs b12712) = true := by
  rw [show mixedCheck b12712 = true from (numericMixedCheck_eq b12712).symm.trans (by decide +kernel : numericMixedCheck b12712 = true), Bool.true_or]

private theorem pass12712 : (mixedCheck b12712 || distinguishes numericPairs b12712 || distinguishes area38Feature b12712) = true := by
  rw [baseline12712, Bool.true_or]

def b12713 : Bucket := ([8412, 432, 1909], [[11, 7, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12713 : b12713.2.all (fun w => decide (numericShortKey w = b12713.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12713 : (mixedCheck b12713 || distinguishes numericPairs b12713) = true := by
  rw [show mixedCheck b12713 = true from (numericMixedCheck_eq b12713).symm.trans (by decide +kernel : numericMixedCheck b12713 = true), Bool.true_or]

private theorem pass12713 : (mixedCheck b12713 || distinguishes numericPairs b12713 || distinguishes area38Feature b12713) = true := by
  rw [baseline12713, Bool.true_or]

def b12714 : Bucket := ([8414, 419, 1801], [[9, 6, 5, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs12714 : b12714.2.all (fun w => decide (numericShortKey w = b12714.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12714 : (mixedCheck b12714 || distinguishes numericPairs b12714) = true := by
  rw [show mixedCheck b12714 = true from (numericMixedCheck_eq b12714).symm.trans (by decide +kernel : numericMixedCheck b12714 = true), Bool.true_or]

private theorem pass12714 : (mixedCheck b12714 || distinguishes numericPairs b12714 || distinguishes area38Feature b12714) = true := by
  rw [baseline12714, Bool.true_or]

def b12715 : Bucket := ([8417, 423, 1809], [[9, 7, 5, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12715 : b12715.2.all (fun w => decide (numericShortKey w = b12715.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12715 : (mixedCheck b12715 || distinguishes numericPairs b12715) = true := by
  rw [show mixedCheck b12715 = true from (numericMixedCheck_eq b12715).symm.trans (by decide +kernel : numericMixedCheck b12715 = true), Bool.true_or]

private theorem pass12715 : (mixedCheck b12715 || distinguishes numericPairs b12715 || distinguishes area38Feature b12715) = true := by
  rw [baseline12715, Bool.true_or]

def b12716 : Bucket := ([8421, 416, 1779], [[10, 6, 5, 3, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs12716 : b12716.2.all (fun w => decide (numericShortKey w = b12716.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12716 : (mixedCheck b12716 || distinguishes numericPairs b12716) = true := by
  rw [show mixedCheck b12716 = true from (numericMixedCheck_eq b12716).symm.trans (by decide +kernel : numericMixedCheck b12716 = true), Bool.true_or]

private theorem pass12716 : (mixedCheck b12716 || distinguishes numericPairs b12716 || distinguishes area38Feature b12716) = true := by
  rw [baseline12716, Bool.true_or]

def b12717 : Bucket := ([8422, 405, 1691], [[8, 6, 5, 4, 4, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs12717 : b12717.2.all (fun w => decide (numericShortKey w = b12717.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12717 : (mixedCheck b12717 || distinguishes numericPairs b12717) = true := by
  rw [show mixedCheck b12717 = true from (numericMixedCheck_eq b12717).symm.trans (by decide +kernel : numericMixedCheck b12717 = true), Bool.true_or]

private theorem pass12717 : (mixedCheck b12717 || distinguishes numericPairs b12717 || distinguishes area38Feature b12717) = true := by
  rw [baseline12717, Bool.true_or]

def b12718 : Bucket := ([8423, 423, 1822], [[10, 8, 6, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12718 : b12718.2.all (fun w => decide (numericShortKey w = b12718.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12718 : (mixedCheck b12718 || distinguishes numericPairs b12718) = true := by
  rw [show mixedCheck b12718 = true from (numericMixedCheck_eq b12718).symm.trans (by decide +kernel : numericMixedCheck b12718 = true), Bool.true_or]

private theorem pass12718 : (mixedCheck b12718 || distinguishes numericPairs b12718 || distinguishes area38Feature b12718) = true := by
  rw [baseline12718, Bool.true_or]

def b12719 : Bucket := ([8426, 421, 1826], [[10, 7, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12719 : b12719.2.all (fun w => decide (numericShortKey w = b12719.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12719 : (mixedCheck b12719 || distinguishes numericPairs b12719) = true := by
  rw [show mixedCheck b12719 = true from (numericMixedCheck_eq b12719).symm.trans (by decide +kernel : numericMixedCheck b12719 = true), Bool.true_or]

private theorem pass12719 : (mixedCheck b12719 || distinguishes numericPairs b12719 || distinguishes area38Feature b12719) = true := by
  rw [baseline12719, Bool.true_or]

def b12720 : Bucket := ([8427, 413, 1750], [[10, 7, 6, 3, 3, 3, 2, 2, 1, 1], [10, 8, 6, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs12720 : b12720.2.all (fun w => decide (numericShortKey w = b12720.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12720 : (mixedCheck b12720 || distinguishes numericPairs b12720) = true := by
  rw [show mixedCheck b12720 = true from (numericMixedCheck_eq b12720).symm.trans (by decide +kernel : numericMixedCheck b12720 = true), Bool.true_or]

private theorem pass12720 : (mixedCheck b12720 || distinguishes numericPairs b12720 || distinguishes area38Feature b12720) = true := by
  rw [baseline12720, Bool.true_or]

def b12721 : Bucket := ([8435, 421, 1810], [[10, 8, 6, 4, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12721 : b12721.2.all (fun w => decide (numericShortKey w = b12721.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12721 : (mixedCheck b12721 || distinguishes numericPairs b12721) = true := by
  rw [show mixedCheck b12721 = true from (numericMixedCheck_eq b12721).symm.trans (by decide +kernel : numericMixedCheck b12721 = true), Bool.true_or]

private theorem pass12721 : (mixedCheck b12721 || distinguishes numericPairs b12721 || distinguishes area38Feature b12721) = true := by
  rw [baseline12721, Bool.true_or]

def b12722 : Bucket := ([8435, 422, 1819], [[10, 8, 6, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12722 : b12722.2.all (fun w => decide (numericShortKey w = b12722.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12722 : (mixedCheck b12722 || distinguishes numericPairs b12722) = true := by
  rw [show mixedCheck b12722 = true from (numericMixedCheck_eq b12722).symm.trans (by decide +kernel : numericMixedCheck b12722 = true), Bool.true_or]

private theorem pass12722 : (mixedCheck b12722 || distinguishes numericPairs b12722 || distinguishes area38Feature b12722) = true := by
  rw [baseline12722, Bool.true_or]

def b12723 : Bucket := ([8438, 423, 1838], [[11, 6, 5, 5, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12723 : b12723.2.all (fun w => decide (numericShortKey w = b12723.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12723 : (mixedCheck b12723 || distinguishes numericPairs b12723) = true := by
  rw [show mixedCheck b12723 = true from (numericMixedCheck_eq b12723).symm.trans (by decide +kernel : numericMixedCheck b12723 = true), Bool.true_or]

private theorem pass12723 : (mixedCheck b12723 || distinguishes numericPairs b12723 || distinguishes area38Feature b12723) = true := by
  rw [baseline12723, Bool.true_or]

def b12724 : Bucket := ([8441, 414, 1773], [[10, 7, 5, 5, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs12724 : b12724.2.all (fun w => decide (numericShortKey w = b12724.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12724 : (mixedCheck b12724 || distinguishes numericPairs b12724) = true := by
  rw [show mixedCheck b12724 = true from (numericMixedCheck_eq b12724).symm.trans (by decide +kernel : numericMixedCheck b12724 = true), Bool.true_or]

private theorem pass12724 : (mixedCheck b12724 || distinguishes numericPairs b12724 || distinguishes area38Feature b12724) = true := by
  rw [baseline12724, Bool.true_or]

def b12725 : Bucket := ([8441, 422, 1829], [[10, 6, 6, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs12725 : b12725.2.all (fun w => decide (numericShortKey w = b12725.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12725 : (mixedCheck b12725 || distinguishes numericPairs b12725) = true := by
  rw [show mixedCheck b12725 = true from (numericMixedCheck_eq b12725).symm.trans (by decide +kernel : numericMixedCheck b12725 = true), Bool.true_or]

private theorem pass12725 : (mixedCheck b12725 || distinguishes numericPairs b12725 || distinguishes area38Feature b12725) = true := by
  rw [baseline12725, Bool.true_or]

def b12726 : Bucket := ([8441, 423, 1839], [[11, 6, 5, 4, 4, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12726 : b12726.2.all (fun w => decide (numericShortKey w = b12726.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12726 : (mixedCheck b12726 || distinguishes numericPairs b12726) = true := by
  rw [show mixedCheck b12726 = true from (numericMixedCheck_eq b12726).symm.trans (by decide +kernel : numericMixedCheck b12726 = true), Bool.true_or]

private theorem pass12726 : (mixedCheck b12726 || distinguishes numericPairs b12726 || distinguishes area38Feature b12726) = true := by
  rw [baseline12726, Bool.true_or]

def b12727 : Bucket := ([8442, 429, 1885], [[11, 6, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12727 : b12727.2.all (fun w => decide (numericShortKey w = b12727.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12727 : (mixedCheck b12727 || distinguishes numericPairs b12727) = true := by
  rw [show mixedCheck b12727 = true from (numericMixedCheck_eq b12727).symm.trans (by decide +kernel : numericMixedCheck b12727 = true), Bool.true_or]

private theorem pass12727 : (mixedCheck b12727 || distinguishes numericPairs b12727 || distinguishes area38Feature b12727) = true := by
  rw [baseline12727, Bool.true_or]

def b12728 : Bucket := ([8443, 429, 1888], [[11, 7, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs12728 : b12728.2.all (fun w => decide (numericShortKey w = b12728.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12728 : (mixedCheck b12728 || distinguishes numericPairs b12728) = true := by
  rw [show mixedCheck b12728 = true from (numericMixedCheck_eq b12728).symm.trans (by decide +kernel : numericMixedCheck b12728 = true), Bool.true_or]

private theorem pass12728 : (mixedCheck b12728 || distinguishes numericPairs b12728 || distinguishes area38Feature b12728) = true := by
  rw [baseline12728, Bool.true_or]

def b12729 : Bucket := ([8444, 401, 1663], [[9, 7, 6, 5, 4, 2, 2, 1, 1, 1]])

private theorem hs12729 : b12729.2.all (fun w => decide (numericShortKey w = b12729.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12729 : (mixedCheck b12729 || distinguishes numericPairs b12729) = true := by
  rw [show mixedCheck b12729 = true from (numericMixedCheck_eq b12729).symm.trans (by decide +kernel : numericMixedCheck b12729 = true), Bool.true_or]

private theorem pass12729 : (mixedCheck b12729 || distinguishes numericPairs b12729 || distinguishes area38Feature b12729) = true := by
  rw [baseline12729, Bool.true_or]

def b12730 : Bucket := ([8444, 422, 1827], [[9, 6, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12730 : b12730.2.all (fun w => decide (numericShortKey w = b12730.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12730 : (mixedCheck b12730 || distinguishes numericPairs b12730) = true := by
  rw [show mixedCheck b12730 = true from (numericMixedCheck_eq b12730).symm.trans (by decide +kernel : numericMixedCheck b12730 = true), Bool.true_or]

private theorem pass12730 : (mixedCheck b12730 || distinguishes numericPairs b12730 || distinguishes area38Feature b12730) = true := by
  rw [baseline12730, Bool.true_or]

def b12731 : Bucket := ([8446, 405, 1686], [[9, 7, 6, 4, 4, 2, 2, 2, 1, 1]])

private theorem hs12731 : b12731.2.all (fun w => decide (numericShortKey w = b12731.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12731 : (mixedCheck b12731 || distinguishes numericPairs b12731) = true := by
  rw [show mixedCheck b12731 = true from (numericMixedCheck_eq b12731).symm.trans (by decide +kernel : numericMixedCheck b12731 = true), Bool.true_or]

private theorem pass12731 : (mixedCheck b12731 || distinguishes numericPairs b12731 || distinguishes area38Feature b12731) = true := by
  rw [baseline12731, Bool.true_or]

def b12732 : Bucket := ([8446, 405, 1702], [[10, 6, 5, 5, 4, 3, 2, 1, 1, 1], [10, 7, 6, 5, 4, 2, 1, 1, 1, 1]])

private theorem hs12732 : b12732.2.all (fun w => decide (numericShortKey w = b12732.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12732 : (mixedCheck b12732 || distinguishes numericPairs b12732) = true := by
  rw [show mixedCheck b12732 = true from (numericMixedCheck_eq b12732).symm.trans (by decide +kernel : numericMixedCheck b12732 = true), Bool.true_or]

private theorem pass12732 : (mixedCheck b12732 || distinguishes numericPairs b12732 || distinguishes area38Feature b12732) = true := by
  rw [baseline12732, Bool.true_or]

def b12733 : Bucket := ([8447, 435, 1925], [[12, 7, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12733 : b12733.2.all (fun w => decide (numericShortKey w = b12733.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12733 : (mixedCheck b12733 || distinguishes numericPairs b12733) = true := by
  rw [show mixedCheck b12733 = true from (numericMixedCheck_eq b12733).symm.trans (by decide +kernel : numericMixedCheck b12733 = true), Bool.true_or]

private theorem pass12733 : (mixedCheck b12733 || distinguishes numericPairs b12733 || distinguishes area38Feature b12733) = true := by
  rw [baseline12733, Bool.true_or]

def b12734 : Bucket := ([8452, 423, 1838], [[11, 6, 6, 3, 3, 2, 2, 2, 1, 1, 1], [11, 8, 5, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs12734 : b12734.2.all (fun w => decide (numericShortKey w = b12734.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12734 : (mixedCheck b12734 || distinguishes numericPairs b12734) = true := by
  rw [show mixedCheck b12734 = true from (numericMixedCheck_eq b12734).symm.trans (by decide +kernel : numericMixedCheck b12734 = true), Bool.true_or]

private theorem pass12734 : (mixedCheck b12734 || distinguishes numericPairs b12734 || distinguishes area38Feature b12734) = true := by
  rw [baseline12734, Bool.true_or]

def b12735 : Bucket := ([8454, 413, 1762], [[9, 6, 4, 4, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs12735 : b12735.2.all (fun w => decide (numericShortKey w = b12735.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12735 : (mixedCheck b12735 || distinguishes numericPairs b12735) = true := by
  rw [show mixedCheck b12735 = true from (numericMixedCheck_eq b12735).symm.trans (by decide +kernel : numericMixedCheck b12735 = true), Bool.true_or]

private theorem pass12735 : (mixedCheck b12735 || distinguishes numericPairs b12735 || distinguishes area38Feature b12735) = true := by
  rw [baseline12735, Bool.true_or]

def b12736 : Bucket := ([8463, 427, 1852], [[10, 8, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12736 : b12736.2.all (fun w => decide (numericShortKey w = b12736.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12736 : (mixedCheck b12736 || distinguishes numericPairs b12736) = true := by
  rw [show mixedCheck b12736 = true from (numericMixedCheck_eq b12736).symm.trans (by decide +kernel : numericMixedCheck b12736 = true), Bool.true_or]

private theorem pass12736 : (mixedCheck b12736 || distinguishes numericPairs b12736 || distinguishes area38Feature b12736) = true := by
  rw [baseline12736, Bool.true_or]

def b12737 : Bucket := ([8471, 416, 1763], [[9, 8, 6, 4, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12737 : b12737.2.all (fun w => decide (numericShortKey w = b12737.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12737 : (mixedCheck b12737 || distinguishes numericPairs b12737) = true := by
  rw [show mixedCheck b12737 = true from (numericMixedCheck_eq b12737).symm.trans (by decide +kernel : numericMixedCheck b12737 = true), Bool.true_or]

private theorem pass12737 : (mixedCheck b12737 || distinguishes numericPairs b12737 || distinguishes area38Feature b12737) = true := by
  rw [baseline12737, Bool.true_or]

def b12738 : Bucket := ([8472, 405, 1684], [[9, 8, 5, 4, 4, 3, 2, 1, 1, 1]])

private theorem hs12738 : b12738.2.all (fun w => decide (numericShortKey w = b12738.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12738 : (mixedCheck b12738 || distinguishes numericPairs b12738) = true := by
  rw [show mixedCheck b12738 = true from (numericMixedCheck_eq b12738).symm.trans (by decide +kernel : numericMixedCheck b12738 = true), Bool.true_or]

private theorem pass12738 : (mixedCheck b12738 || distinguishes numericPairs b12738 || distinguishes area38Feature b12738) = true := by
  rw [baseline12738, Bool.true_or]

def b12739 : Bucket := ([8472, 430, 1890], [[12, 6, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1], [12, 7, 6, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12739 : b12739.2.all (fun w => decide (numericShortKey w = b12739.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12739 : (mixedCheck b12739 || distinguishes numericPairs b12739) = true := by
  rw [show mixedCheck b12739 = true from (numericMixedCheck_eq b12739).symm.trans (by decide +kernel : numericMixedCheck b12739 = true), Bool.true_or]

private theorem pass12739 : (mixedCheck b12739 || distinguishes numericPairs b12739 || distinguishes area38Feature b12739) = true := by
  rw [baseline12739, Bool.true_or]

def b12740 : Bucket := ([8478, 427, 1874], [[11, 7, 5, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs12740 : b12740.2.all (fun w => decide (numericShortKey w = b12740.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12740 : (mixedCheck b12740 || distinguishes numericPairs b12740) = true := by
  rw [show mixedCheck b12740 = true from (numericMixedCheck_eq b12740).symm.trans (by decide +kernel : numericMixedCheck b12740 = true), Bool.true_or]

private theorem pass12740 : (mixedCheck b12740 || distinguishes numericPairs b12740 || distinguishes area38Feature b12740) = true := by
  rw [baseline12740, Bool.true_or]

def b12741 : Bucket := ([8480, 409, 1712], [[9, 7, 7, 4, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs12741 : b12741.2.all (fun w => decide (numericShortKey w = b12741.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12741 : (mixedCheck b12741 || distinguishes numericPairs b12741) = true := by
  rw [show mixedCheck b12741 = true from (numericMixedCheck_eq b12741).symm.trans (by decide +kernel : numericMixedCheck b12741 = true), Bool.true_or]

private theorem pass12741 : (mixedCheck b12741 || distinguishes numericPairs b12741 || distinguishes area38Feature b12741) = true := by
  rw [baseline12741, Bool.true_or]

def b12742 : Bucket := ([8480, 417, 1781], [[9, 6, 5, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12742 : b12742.2.all (fun w => decide (numericShortKey w = b12742.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12742 : (mixedCheck b12742 || distinguishes numericPairs b12742) = true := by
  rw [show mixedCheck b12742 = true from (numericMixedCheck_eq b12742).symm.trans (by decide +kernel : numericMixedCheck b12742 = true), Bool.true_or]

private theorem pass12742 : (mixedCheck b12742 || distinguishes numericPairs b12742 || distinguishes area38Feature b12742) = true := by
  rw [baseline12742, Bool.true_or]

def b12743 : Bucket := ([8480, 419, 1784], [[9, 7, 6, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12743 : b12743.2.all (fun w => decide (numericShortKey w = b12743.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12743 : (mixedCheck b12743 || distinguishes numericPairs b12743) = true := by
  rw [show mixedCheck b12743 = true from (numericMixedCheck_eq b12743).symm.trans (by decide +kernel : numericMixedCheck b12743 = true), Bool.true_or]

private theorem pass12743 : (mixedCheck b12743 || distinguishes numericPairs b12743 || distinguishes area38Feature b12743) = true := by
  rw [baseline12743, Bool.true_or]

def b12744 : Bucket := ([8483, 423, 1832], [[9, 6, 5, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12744 : b12744.2.all (fun w => decide (numericShortKey w = b12744.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12744 : (mixedCheck b12744 || distinguishes numericPairs b12744) = true := by
  rw [show mixedCheck b12744 = true from (numericMixedCheck_eq b12744).symm.trans (by decide +kernel : numericMixedCheck b12744 = true), Bool.true_or]

private theorem pass12744 : (mixedCheck b12744 || distinguishes numericPairs b12744 || distinguishes area38Feature b12744) = true := by
  rw [baseline12744, Bool.true_or]

def b12745 : Bucket := ([8486, 426, 1853], [[11, 8, 6, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12745 : b12745.2.all (fun w => decide (numericShortKey w = b12745.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12745 : (mixedCheck b12745 || distinguishes numericPairs b12745) = true := by
  rw [show mixedCheck b12745 = true from (numericMixedCheck_eq b12745).symm.trans (by decide +kernel : numericMixedCheck b12745 = true), Bool.true_or]

private theorem pass12745 : (mixedCheck b12745 || distinguishes numericPairs b12745 || distinguishes area38Feature b12745) = true := by
  rw [baseline12745, Bool.true_or]

def b12746 : Bucket := ([8488, 431, 1899], [[11, 6, 5, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12746 : b12746.2.all (fun w => decide (numericShortKey w = b12746.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12746 : (mixedCheck b12746 || distinguishes numericPairs b12746) = true := by
  rw [show mixedCheck b12746 = true from (numericMixedCheck_eq b12746).symm.trans (by decide +kernel : numericMixedCheck b12746 = true), Bool.true_or]

private theorem pass12746 : (mixedCheck b12746 || distinguishes numericPairs b12746 || distinguishes area38Feature b12746) = true := by
  rw [baseline12746, Bool.true_or]

def b12747 : Bucket := ([8489, 421, 1815], [[9, 7, 5, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12747 : b12747.2.all (fun w => decide (numericShortKey w = b12747.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12747 : (mixedCheck b12747 || distinguishes numericPairs b12747) = true := by
  rw [show mixedCheck b12747 = true from (numericMixedCheck_eq b12747).symm.trans (by decide +kernel : numericMixedCheck b12747 = true), Bool.true_or]

private theorem pass12747 : (mixedCheck b12747 || distinguishes numericPairs b12747 || distinguishes area38Feature b12747) = true := by
  rw [baseline12747, Bool.true_or]

def b12748 : Bucket := ([8489, 435, 1928], [[12, 6, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12748 : b12748.2.all (fun w => decide (numericShortKey w = b12748.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12748 : (mixedCheck b12748 || distinguishes numericPairs b12748) = true := by
  rw [show mixedCheck b12748 = true from (numericMixedCheck_eq b12748).symm.trans (by decide +kernel : numericMixedCheck b12748 = true), Bool.true_or]

private theorem pass12748 : (mixedCheck b12748 || distinguishes numericPairs b12748 || distinguishes area38Feature b12748) = true := by
  rw [baseline12748, Bool.true_or]

def b12749 : Bucket := ([8490, 426, 1859], [[10, 7, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12749 : b12749.2.all (fun w => decide (numericShortKey w = b12749.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12749 : (mixedCheck b12749 || distinguishes numericPairs b12749) = true := by
  rw [show mixedCheck b12749 = true from (numericMixedCheck_eq b12749).symm.trans (by decide +kernel : numericMixedCheck b12749 = true), Bool.true_or]

private theorem pass12749 : (mixedCheck b12749 || distinguishes numericPairs b12749 || distinguishes area38Feature b12749) = true := by
  rw [baseline12749, Bool.true_or]

def b12750 : Bucket := ([8491, 413, 1755], [[10, 7, 7, 4, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs12750 : b12750.2.all (fun w => decide (numericShortKey w = b12750.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12750 : (mixedCheck b12750 || distinguishes numericPairs b12750) = true := by
  rw [show mixedCheck b12750 = true from (numericMixedCheck_eq b12750).symm.trans (by decide +kernel : numericMixedCheck b12750 = true), Bool.true_or]

private theorem pass12750 : (mixedCheck b12750 || distinguishes numericPairs b12750 || distinguishes area38Feature b12750) = true := by
  rw [baseline12750, Bool.true_or]

def b12751 : Bucket := ([8491, 415, 1775], [[10, 6, 4, 4, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs12751 : b12751.2.all (fun w => decide (numericShortKey w = b12751.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12751 : (mixedCheck b12751 || distinguishes numericPairs b12751) = true := by
  rw [show mixedCheck b12751 = true from (numericMixedCheck_eq b12751).symm.trans (by decide +kernel : numericMixedCheck b12751 = true), Bool.true_or]

private theorem pass12751 : (mixedCheck b12751 || distinguishes numericPairs b12751 || distinguishes area38Feature b12751) = true := by
  rw [baseline12751, Bool.true_or]

def b12752 : Bucket := ([8492, 427, 1855], [[10, 6, 5, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12752 : b12752.2.all (fun w => decide (numericShortKey w = b12752.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12752 : (mixedCheck b12752 || distinguishes numericPairs b12752) = true := by
  rw [show mixedCheck b12752 = true from (numericMixedCheck_eq b12752).symm.trans (by decide +kernel : numericMixedCheck b12752 = true), Bool.true_or]

private theorem pass12752 : (mixedCheck b12752 || distinguishes numericPairs b12752 || distinguishes area38Feature b12752) = true := by
  rw [baseline12752, Bool.true_or]

def b12753 : Bucket := ([8494, 430, 1877], [[10, 7, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12753 : b12753.2.all (fun w => decide (numericShortKey w = b12753.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12753 : (mixedCheck b12753 || distinguishes numericPairs b12753) = true := by
  rw [show mixedCheck b12753 = true from (numericMixedCheck_eq b12753).symm.trans (by decide +kernel : numericMixedCheck b12753 = true), Bool.true_or]

private theorem pass12753 : (mixedCheck b12753 || distinguishes numericPairs b12753 || distinguishes area38Feature b12753) = true := by
  rw [baseline12753, Bool.true_or]

def b12754 : Bucket := ([8495, 424, 1846], [[10, 6, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs12754 : b12754.2.all (fun w => decide (numericShortKey w = b12754.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12754 : (mixedCheck b12754 || distinguishes numericPairs b12754) = true := by
  rw [show mixedCheck b12754 = true from (numericMixedCheck_eq b12754).symm.trans (by decide +kernel : numericMixedCheck b12754 = true), Bool.true_or]

private theorem pass12754 : (mixedCheck b12754 || distinguishes numericPairs b12754 || distinguishes area38Feature b12754) = true := by
  rw [baseline12754, Bool.true_or]

def b12755 : Bucket := ([8498, 401, 1666], [[9, 7, 5, 5, 4, 3, 2, 1, 1, 1]])

private theorem hs12755 : b12755.2.all (fun w => decide (numericShortKey w = b12755.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12755 : (mixedCheck b12755 || distinguishes numericPairs b12755) = true := by
  rw [show mixedCheck b12755 = true from (numericMixedCheck_eq b12755).symm.trans (by decide +kernel : numericMixedCheck b12755 = true), Bool.true_or]

private theorem pass12755 : (mixedCheck b12755 || distinguishes numericPairs b12755 || distinguishes area38Feature b12755) = true := by
  rw [baseline12755, Bool.true_or]

def b12756 : Bucket := ([8499, 428, 1862], [[10, 8, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12756 : b12756.2.all (fun w => decide (numericShortKey w = b12756.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12756 : (mixedCheck b12756 || distinguishes numericPairs b12756) = true := by
  rw [show mixedCheck b12756 = true from (numericMixedCheck_eq b12756).symm.trans (by decide +kernel : numericMixedCheck b12756 = true), Bool.true_or]

private theorem pass12756 : (mixedCheck b12756 || distinguishes numericPairs b12756 || distinguishes area38Feature b12756) = true := by
  rw [baseline12756, Bool.true_or]

def b12757 : Bucket := ([8501, 426, 1864], [[10, 6, 5, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12757 : b12757.2.all (fun w => decide (numericShortKey w = b12757.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12757 : (mixedCheck b12757 || distinguishes numericPairs b12757) = true := by
  rw [show mixedCheck b12757 = true from (numericMixedCheck_eq b12757).symm.trans (by decide +kernel : numericMixedCheck b12757 = true), Bool.true_or]

private theorem pass12757 : (mixedCheck b12757 || distinguishes numericPairs b12757 || distinguishes area38Feature b12757) = true := by
  rw [baseline12757, Bool.true_or]

def b12758 : Bucket := ([8505, 432, 1905], [[12, 6, 5, 3, 2, 2, 2, 2, 1, 1, 1, 1], [12, 8, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12758 : b12758.2.all (fun w => decide (numericShortKey w = b12758.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12758 : (mixedCheck b12758 || distinguishes numericPairs b12758) = true := by
  rw [show mixedCheck b12758 = true from (numericMixedCheck_eq b12758).symm.trans (by decide +kernel : numericMixedCheck b12758 = true), Bool.true_or]

private theorem pass12758 : (mixedCheck b12758 || distinguishes numericPairs b12758 || distinguishes area38Feature b12758) = true := by
  rw [baseline12758, Bool.true_or]

def b12759 : Bucket := ([8506, 407, 1704], [[8, 6, 5, 4, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs12759 : b12759.2.all (fun w => decide (numericShortKey w = b12759.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12759 : (mixedCheck b12759 || distinguishes numericPairs b12759) = true := by
  rw [show mixedCheck b12759 = true from (numericMixedCheck_eq b12759).symm.trans (by decide +kernel : numericMixedCheck b12759 = true), Bool.true_or]

private theorem pass12759 : (mixedCheck b12759 || distinguishes numericPairs b12759 || distinguishes area38Feature b12759) = true := by
  rw [baseline12759, Bool.true_or]

def b12760 : Bucket := ([8509, 431, 1885], [[11, 8, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12760 : b12760.2.all (fun w => decide (numericShortKey w = b12760.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12760 : (mixedCheck b12760 || distinguishes numericPairs b12760) = true := by
  rw [show mixedCheck b12760 = true from (numericMixedCheck_eq b12760).symm.trans (by decide +kernel : numericMixedCheck b12760 = true), Bool.true_or]

private theorem pass12760 : (mixedCheck b12760 || distinguishes numericPairs b12760 || distinguishes area38Feature b12760) = true := by
  rw [baseline12760, Bool.true_or]

def b12761 : Bucket := ([8511, 412, 1760], [[10, 6, 5, 5, 4, 2, 2, 1, 1, 1, 1]])

private theorem hs12761 : b12761.2.all (fun w => decide (numericShortKey w = b12761.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12761 : (mixedCheck b12761 || distinguishes numericPairs b12761) = true := by
  rw [show mixedCheck b12761 = true from (numericMixedCheck_eq b12761).symm.trans (by decide +kernel : numericMixedCheck b12761 = true), Bool.true_or]

private theorem pass12761 : (mixedCheck b12761 || distinguishes numericPairs b12761 || distinguishes area38Feature b12761) = true := by
  rw [baseline12761, Bool.true_or]

def b12762 : Bucket := ([8520, 422, 1825], [[11, 6, 4, 4, 3, 2, 2, 2, 2, 1, 1], [11, 9, 5, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12762 : b12762.2.all (fun w => decide (numericShortKey w = b12762.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12762 : (mixedCheck b12762 || distinguishes numericPairs b12762) = true := by
  rw [show mixedCheck b12762 = true from (numericMixedCheck_eq b12762).symm.trans (by decide +kernel : numericMixedCheck b12762 = true), Bool.true_or]

private theorem pass12762 : (mixedCheck b12762 || distinguishes numericPairs b12762 || distinguishes area38Feature b12762) = true := by
  rw [baseline12762, Bool.true_or]

def b12763 : Bucket := ([8529, 418, 1787], [[9, 7, 6, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs12763 : b12763.2.all (fun w => decide (numericShortKey w = b12763.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12763 : (mixedCheck b12763 || distinguishes numericPairs b12763) = true := by
  rw [show mixedCheck b12763 = true from (numericMixedCheck_eq b12763).symm.trans (by decide +kernel : numericMixedCheck b12763 = true), Bool.true_or]

private theorem pass12763 : (mixedCheck b12763 || distinguishes numericPairs b12763 || distinguishes area38Feature b12763) = true := by
  rw [baseline12763, Bool.true_or]

def b12764 : Bucket := ([8529, 428, 1860], [[10, 8, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12764 : b12764.2.all (fun w => decide (numericShortKey w = b12764.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12764 : (mixedCheck b12764 || distinguishes numericPairs b12764) = true := by
  rw [show mixedCheck b12764 = true from (numericMixedCheck_eq b12764).symm.trans (by decide +kernel : numericMixedCheck b12764 = true), Bool.true_or]

private theorem pass12764 : (mixedCheck b12764 || distinguishes numericPairs b12764 || distinguishes area38Feature b12764) = true := by
  rw [baseline12764, Bool.true_or]

def b12765 : Bucket := ([8530, 432, 1903], [[11, 7, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12765 : b12765.2.all (fun w => decide (numericShortKey w = b12765.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12765 : (mixedCheck b12765 || distinguishes numericPairs b12765) = true := by
  rw [show mixedCheck b12765 = true from (numericMixedCheck_eq b12765).symm.trans (by decide +kernel : numericMixedCheck b12765 = true), Bool.true_or]

private theorem pass12765 : (mixedCheck b12765 || distinguishes numericPairs b12765 || distinguishes area38Feature b12765) = true := by
  rw [baseline12765, Bool.true_or]

def b12766 : Bucket := ([8531, 425, 1837], [[9, 7, 5, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12766 : b12766.2.all (fun w => decide (numericShortKey w = b12766.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12766 : (mixedCheck b12766 || distinguishes numericPairs b12766) = true := by
  rw [show mixedCheck b12766 = true from (numericMixedCheck_eq b12766).symm.trans (by decide +kernel : numericMixedCheck b12766 = true), Bool.true_or]

private theorem pass12766 : (mixedCheck b12766 || distinguishes numericPairs b12766 || distinguishes area38Feature b12766) = true := by
  rw [baseline12766, Bool.true_or]

def b12767 : Bucket := ([8534, 408, 1722], [[9, 7, 5, 5, 4, 2, 2, 1, 1, 1, 1]])

private theorem hs12767 : b12767.2.all (fun w => decide (numericShortKey w = b12767.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12767 : (mixedCheck b12767 || distinguishes numericPairs b12767) = true := by
  rw [show mixedCheck b12767 = true from (numericMixedCheck_eq b12767).symm.trans (by decide +kernel : numericMixedCheck b12767 = true), Bool.true_or]

private theorem pass12767 : (mixedCheck b12767 || distinguishes numericPairs b12767 || distinguishes area38Feature b12767) = true := by
  rw [baseline12767, Bool.true_or]

def b12768 : Bucket := ([8534, 414, 1776], [[10, 6, 6, 4, 4, 2, 2, 1, 1, 1, 1]])

private theorem hs12768 : b12768.2.all (fun w => decide (numericShortKey w = b12768.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12768 : (mixedCheck b12768 || distinguishes numericPairs b12768) = true := by
  rw [show mixedCheck b12768 = true from (numericMixedCheck_eq b12768).symm.trans (by decide +kernel : numericMixedCheck b12768 = true), Bool.true_or]

private theorem pass12768 : (mixedCheck b12768 || distinguishes numericPairs b12768 || distinguishes area38Feature b12768) = true := by
  rw [baseline12768, Bool.true_or]

def b12769 : Bucket := ([8534, 417, 1787], [[9, 6, 5, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12769 : b12769.2.all (fun w => decide (numericShortKey w = b12769.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12769 : (mixedCheck b12769 || distinguishes numericPairs b12769) = true := by
  rw [show mixedCheck b12769 = true from (numericMixedCheck_eq b12769).symm.trans (by decide +kernel : numericMixedCheck b12769 = true), Bool.true_or]

private theorem pass12769 : (mixedCheck b12769 || distinguishes numericPairs b12769 || distinguishes area38Feature b12769) = true := by
  rw [baseline12769, Bool.true_or]

def b12770 : Bucket := ([8535, 412, 1753], [[9, 6, 5, 5, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs12770 : b12770.2.all (fun w => decide (numericShortKey w = b12770.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12770 : (mixedCheck b12770 || distinguishes numericPairs b12770) = true := by
  rw [show mixedCheck b12770 = true from (numericMixedCheck_eq b12770).symm.trans (by decide +kernel : numericMixedCheck b12770 = true), Bool.true_or]

private theorem pass12770 : (mixedCheck b12770 || distinguishes numericPairs b12770 || distinguishes area38Feature b12770) = true := by
  rw [baseline12770, Bool.true_or]

def b12771 : Bucket := ([8535, 420, 1797], [[9, 8, 5, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs12771 : b12771.2.all (fun w => decide (numericShortKey w = b12771.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12771 : (mixedCheck b12771 || distinguishes numericPairs b12771) = true := by
  rw [show mixedCheck b12771 = true from (numericMixedCheck_eq b12771).symm.trans (by decide +kernel : numericMixedCheck b12771 = true), Bool.true_or]

private theorem pass12771 : (mixedCheck b12771 || distinguishes numericPairs b12771 || distinguishes area38Feature b12771) = true := by
  rw [baseline12771, Bool.true_or]

def b12772 : Bucket := ([8537, 424, 1840], [[11, 7, 6, 3, 2, 2, 2, 2, 1, 1, 1], [11, 8, 4, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs12772 : b12772.2.all (fun w => decide (numericShortKey w = b12772.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12772 : (mixedCheck b12772 || distinguishes numericPairs b12772) = true := by
  rw [show mixedCheck b12772 = true from (numericMixedCheck_eq b12772).symm.trans (by decide +kernel : numericMixedCheck b12772 = true), Bool.true_or]

private theorem pass12772 : (mixedCheck b12772 || distinguishes numericPairs b12772 || distinguishes area38Feature b12772) = true := by
  rw [baseline12772, Bool.true_or]

def b12773 : Bucket := ([8540, 419, 1810], [[9, 6, 5, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12773 : b12773.2.all (fun w => decide (numericShortKey w = b12773.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12773 : (mixedCheck b12773 || distinguishes numericPairs b12773) = true := by
  rw [show mixedCheck b12773 = true from (numericMixedCheck_eq b12773).symm.trans (by decide +kernel : numericMixedCheck b12773 = true), Bool.true_or]

private theorem pass12773 : (mixedCheck b12773 || distinguishes numericPairs b12773 || distinguishes area38Feature b12773) = true := by
  rw [baseline12773, Bool.true_or]

def b12774 : Bucket := ([8540, 431, 1901], [[11, 7, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12774 : b12774.2.all (fun w => decide (numericShortKey w = b12774.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12774 : (mixedCheck b12774 || distinguishes numericPairs b12774) = true := by
  rw [show mixedCheck b12774 = true from (numericMixedCheck_eq b12774).symm.trans (by decide +kernel : numericMixedCheck b12774 = true), Bool.true_or]

private theorem pass12774 : (mixedCheck b12774 || distinguishes numericPairs b12774 || distinguishes area38Feature b12774) = true := by
  rw [baseline12774, Bool.true_or]

def b12775 : Bucket := ([8540, 433, 1913], [[11, 6, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12775 : b12775.2.all (fun w => decide (numericShortKey w = b12775.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12775 : (mixedCheck b12775 || distinguishes numericPairs b12775) = true := by
  rw [show mixedCheck b12775 = true from (numericMixedCheck_eq b12775).symm.trans (by decide +kernel : numericMixedCheck b12775 = true), Bool.true_or]

private theorem pass12775 : (mixedCheck b12775 || distinguishes numericPairs b12775 || distinguishes area38Feature b12775) = true := by
  rw [baseline12775, Bool.true_or]

def b12776 : Bucket := ([8543, 427, 1876], [[11, 6, 6, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12776 : b12776.2.all (fun w => decide (numericShortKey w = b12776.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12776 : (mixedCheck b12776 || distinguishes numericPairs b12776) = true := by
  rw [show mixedCheck b12776 = true from (numericMixedCheck_eq b12776).symm.trans (by decide +kernel : numericMixedCheck b12776 = true), Bool.true_or]

private theorem pass12776 : (mixedCheck b12776 || distinguishes numericPairs b12776 || distinguishes area38Feature b12776) = true := by
  rw [baseline12776, Bool.true_or]

def b12777 : Bucket := ([8544, 414, 1775], [[10, 7, 5, 4, 4, 3, 1, 1, 1, 1, 1]])

private theorem hs12777 : b12777.2.all (fun w => decide (numericShortKey w = b12777.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12777 : (mixedCheck b12777 || distinguishes numericPairs b12777) = true := by
  rw [show mixedCheck b12777 = true from (numericMixedCheck_eq b12777).symm.trans (by decide +kernel : numericMixedCheck b12777 = true), Bool.true_or]

private theorem pass12777 : (mixedCheck b12777 || distinguishes numericPairs b12777 || distinguishes area38Feature b12777) = true := by
  rw [baseline12777, Bool.true_or]

def b12778 : Bucket := ([8545, 428, 1878], [[11, 8, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12778 : b12778.2.all (fun w => decide (numericShortKey w = b12778.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12778 : (mixedCheck b12778 || distinguishes numericPairs b12778) = true := by
  rw [show mixedCheck b12778 = true from (numericMixedCheck_eq b12778).symm.trans (by decide +kernel : numericMixedCheck b12778 = true), Bool.true_or]

private theorem pass12778 : (mixedCheck b12778 || distinguishes numericPairs b12778 || distinguishes area38Feature b12778) = true := by
  rw [baseline12778, Bool.true_or]

def b12779 : Bucket := ([8546, 433, 1924], [[12, 7, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12779 : b12779.2.all (fun w => decide (numericShortKey w = b12779.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12779 : (mixedCheck b12779 || distinguishes numericPairs b12779) = true := by
  rw [show mixedCheck b12779 = true from (numericMixedCheck_eq b12779).symm.trans (by decide +kernel : numericMixedCheck b12779 = true), Bool.true_or]

private theorem pass12779 : (mixedCheck b12779 || distinguishes numericPairs b12779 || distinguishes area38Feature b12779) = true := by
  rw [baseline12779, Bool.true_or]

def b12780 : Bucket := ([8551, 426, 1858], [[11, 6, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs12780 : b12780.2.all (fun w => decide (numericShortKey w = b12780.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12780 : (mixedCheck b12780 || distinguishes numericPairs b12780) = true := by
  rw [show mixedCheck b12780 = true from (numericMixedCheck_eq b12780).symm.trans (by decide +kernel : numericMixedCheck b12780 = true), Bool.true_or]

private theorem pass12780 : (mixedCheck b12780 || distinguishes numericPairs b12780 || distinguishes area38Feature b12780) = true := by
  rw [baseline12780, Bool.true_or]

def b12781 : Bucket := ([8553, 415, 1761], [[10, 8, 5, 3, 3, 3, 2, 2, 1, 1], [10, 8, 6, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs12781 : b12781.2.all (fun w => decide (numericShortKey w = b12781.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12781 : (mixedCheck b12781 || distinguishes numericPairs b12781) = true := by
  rw [show mixedCheck b12781 = true from (numericMixedCheck_eq b12781).symm.trans (by decide +kernel : numericMixedCheck b12781 = true), Bool.true_or]

private theorem pass12781 : (mixedCheck b12781 || distinguishes numericPairs b12781 || distinguishes area38Feature b12781) = true := by
  rw [baseline12781, Bool.true_or]

def b12782 : Bucket := ([8553, 425, 1839], [[10, 8, 5, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs12782 : b12782.2.all (fun w => decide (numericShortKey w = b12782.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12782 : (mixedCheck b12782 || distinguishes numericPairs b12782) = true := by
  rw [show mixedCheck b12782 = true from (numericMixedCheck_eq b12782).symm.trans (by decide +kernel : numericMixedCheck b12782 = true), Bool.true_or]

private theorem pass12782 : (mixedCheck b12782 || distinguishes numericPairs b12782 || distinguishes area38Feature b12782) = true := by
  rw [baseline12782, Bool.true_or]

def b12783 : Bucket := ([8562, 404, 1678], [[9, 7, 5, 4, 3, 3, 3, 2, 1, 1]])

private theorem hs12783 : b12783.2.all (fun w => decide (numericShortKey w = b12783.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12783 : (mixedCheck b12783 || distinguishes numericPairs b12783) = true := by
  rw [show mixedCheck b12783 = true from (numericMixedCheck_eq b12783).symm.trans (by decide +kernel : numericMixedCheck b12783 = true), Bool.true_or]

private theorem pass12783 : (mixedCheck b12783 || distinguishes numericPairs b12783 || distinguishes area38Feature b12783) = true := by
  rw [baseline12783, Bool.true_or]

def b12784 : Bucket := ([8562, 424, 1834], [[11, 7, 4, 3, 3, 2, 2, 2, 2, 1, 1], [11, 9, 5, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs12784 : b12784.2.all (fun w => decide (numericShortKey w = b12784.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12784 : (mixedCheck b12784 || distinguishes numericPairs b12784) = true := by
  rw [show mixedCheck b12784 = true from (numericMixedCheck_eq b12784).symm.trans (by decide +kernel : numericMixedCheck b12784 = true), Bool.true_or]

private theorem pass12784 : (mixedCheck b12784 || distinguishes numericPairs b12784 || distinguishes area38Feature b12784) = true := by
  rw [baseline12784, Bool.true_or]

def b12785 : Bucket := ([8569, 420, 1798], [[10, 9, 5, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs12785 : b12785.2.all (fun w => decide (numericShortKey w = b12785.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12785 : (mixedCheck b12785 || distinguishes numericPairs b12785) = true := by
  rw [show mixedCheck b12785 = true from (numericMixedCheck_eq b12785).symm.trans (by decide +kernel : numericMixedCheck b12785 = true), Bool.true_or]

private theorem pass12785 : (mixedCheck b12785 || distinguishes numericPairs b12785 || distinguishes area38Feature b12785) = true := by
  rw [baseline12785, Bool.true_or]

def b12786 : Bucket := ([8575, 428, 1879], [[10, 6, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12786 : b12786.2.all (fun w => decide (numericShortKey w = b12786.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12786 : (mixedCheck b12786 || distinguishes numericPairs b12786) = true := by
  rw [show mixedCheck b12786 = true from (numericMixedCheck_eq b12786).symm.trans (by decide +kernel : numericMixedCheck b12786 = true), Bool.true_or]

private theorem pass12786 : (mixedCheck b12786 || distinguishes numericPairs b12786 || distinguishes area38Feature b12786) = true := by
  rw [baseline12786, Bool.true_or]

def b12787 : Bucket := ([8576, 428, 1877], [[10, 6, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12787 : b12787.2.all (fun w => decide (numericShortKey w = b12787.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12787 : (mixedCheck b12787 || distinguishes numericPairs b12787) = true := by
  rw [show mixedCheck b12787 = true from (numericMixedCheck_eq b12787).symm.trans (by decide +kernel : numericMixedCheck b12787 = true), Bool.true_or]

private theorem pass12787 : (mixedCheck b12787 || distinguishes numericPairs b12787 || distinguishes area38Feature b12787) = true := by
  rw [baseline12787, Bool.true_or]

def b12788 : Bucket := ([8578, 422, 1840], [[11, 7, 4, 4, 4, 2, 2, 1, 1, 1, 1], [11, 7, 5, 5, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs12788 : b12788.2.all (fun w => decide (numericShortKey w = b12788.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12788 : (mixedCheck b12788 || distinguishes numericPairs b12788) = true := by
  rw [show mixedCheck b12788 = true from (numericMixedCheck_eq b12788).symm.trans (by decide +kernel : numericMixedCheck b12788 = true), Bool.true_or]

private theorem pass12788 : (mixedCheck b12788 || distinguishes numericPairs b12788 || distinguishes area38Feature b12788) = true := by
  rw [baseline12788, Bool.true_or]

def b12789 : Bucket := ([8578, 430, 1885], [[10, 7, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12789 : b12789.2.all (fun w => decide (numericShortKey w = b12789.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12789 : (mixedCheck b12789 || distinguishes numericPairs b12789) = true := by
  rw [show mixedCheck b12789 = true from (numericMixedCheck_eq b12789).symm.trans (by decide +kernel : numericMixedCheck b12789 = true), Bool.true_or]

private theorem pass12789 : (mixedCheck b12789 || distinguishes numericPairs b12789 || distinguishes area38Feature b12789) = true := by
  rw [baseline12789, Bool.true_or]

def b12790 : Bucket := ([8579, 418, 1788], [[9, 7, 5, 3, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs12790 : b12790.2.all (fun w => decide (numericShortKey w = b12790.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12790 : (mixedCheck b12790 || distinguishes numericPairs b12790) = true := by
  rw [show mixedCheck b12790 = true from (numericMixedCheck_eq b12790).symm.trans (by decide +kernel : numericMixedCheck b12790 = true), Bool.true_or]

private theorem pass12790 : (mixedCheck b12790 || distinguishes numericPairs b12790 || distinguishes area38Feature b12790) = true := by
  rw [baseline12790, Bool.true_or]

def b12791 : Bucket := ([8584, 424, 1853], [[10, 6, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12791 : b12791.2.all (fun w => decide (numericShortKey w = b12791.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12791 : (mixedCheck b12791 || distinguishes numericPairs b12791) = true := by
  rw [show mixedCheck b12791 = true from (numericMixedCheck_eq b12791).symm.trans (by decide +kernel : numericMixedCheck b12791 = true), Bool.true_or]

private theorem pass12791 : (mixedCheck b12791 || distinguishes numericPairs b12791 || distinguishes area38Feature b12791) = true := by
  rw [baseline12791, Bool.true_or]

def b12792 : Bucket := ([8588, 405, 1688], [[9, 8, 6, 5, 3, 2, 2, 1, 1, 1]])

private theorem hs12792 : b12792.2.all (fun w => decide (numericShortKey w = b12792.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12792 : (mixedCheck b12792 || distinguishes numericPairs b12792) = true := by
  rw [show mixedCheck b12792 = true from (numericMixedCheck_eq b12792).symm.trans (by decide +kernel : numericMixedCheck b12792 = true), Bool.true_or]

private theorem pass12792 : (mixedCheck b12792 || distinguishes numericPairs b12792 || distinguishes area38Feature b12792) = true := by
  rw [baseline12792, Bool.true_or]

def b12793 : Bucket := ([8594, 408, 1718], [[10, 6, 5, 4, 3, 3, 3, 2, 1, 1], [10, 8, 7, 4, 3, 2, 1, 1, 1, 1]])

private theorem hs12793 : b12793.2.all (fun w => decide (numericShortKey w = b12793.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12793 : (mixedCheck b12793 || distinguishes numericPairs b12793) = true := by
  rw [show mixedCheck b12793 = true from (numericMixedCheck_eq b12793).symm.trans (by decide +kernel : numericMixedCheck b12793 = true), Bool.true_or]

private theorem pass12793 : (mixedCheck b12793 || distinguishes numericPairs b12793 || distinguishes area38Feature b12793) = true := by
  rw [baseline12793, Bool.true_or]

def b12794 : Bucket := ([8594, 436, 1936], [[12, 7, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12794 : b12794.2.all (fun w => decide (numericShortKey w = b12794.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12794 : (mixedCheck b12794 || distinguishes numericPairs b12794) = true := by
  rw [show mixedCheck b12794 = true from (numericMixedCheck_eq b12794).symm.trans (by decide +kernel : numericMixedCheck b12794 = true), Bool.true_or]

private theorem pass12794 : (mixedCheck b12794 || distinguishes numericPairs b12794 || distinguishes area38Feature b12794) = true := by
  rw [baseline12794, Bool.true_or]

def b12795 : Bucket := ([8596, 419, 1805], [[10, 8, 4, 4, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs12795 : b12795.2.all (fun w => decide (numericShortKey w = b12795.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12795 : (mixedCheck b12795 || distinguishes numericPairs b12795) = true := by
  rw [show mixedCheck b12795 = true from (numericMixedCheck_eq b12795).symm.trans (by decide +kernel : numericMixedCheck b12795 = true), Bool.true_or]

private theorem pass12795 : (mixedCheck b12795 || distinguishes numericPairs b12795 || distinguishes area38Feature b12795) = true := by
  rw [baseline12795, Bool.true_or]

def b12796 : Bucket := ([8597, 405, 1686], [[9, 7, 6, 5, 3, 2, 2, 2, 1, 1]])

private theorem hs12796 : b12796.2.all (fun w => decide (numericShortKey w = b12796.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12796 : (mixedCheck b12796 || distinguishes numericPairs b12796) = true := by
  rw [show mixedCheck b12796 = true from (numericMixedCheck_eq b12796).symm.trans (by decide +kernel : numericMixedCheck b12796 = true), Bool.true_or]

private theorem pass12796 : (mixedCheck b12796 || distinguishes numericPairs b12796 || distinguishes area38Feature b12796) = true := by
  rw [baseline12796, Bool.true_or]

def b12797 : Bucket := ([8597, 423, 1832], [[10, 7, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs12797 : b12797.2.all (fun w => decide (numericShortKey w = b12797.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12797 : (mixedCheck b12797 || distinguishes numericPairs b12797) = true := by
  rw [show mixedCheck b12797 = true from (numericMixedCheck_eq b12797).symm.trans (by decide +kernel : numericMixedCheck b12797 = true), Bool.true_or]

private theorem pass12797 : (mixedCheck b12797 || distinguishes numericPairs b12797 || distinguishes area38Feature b12797) = true := by
  rw [baseline12797, Bool.true_or]

def b12798 : Bucket := ([8601, 433, 1912], [[12, 7, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1], [12, 8, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12798 : b12798.2.all (fun w => decide (numericShortKey w = b12798.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12798 : (mixedCheck b12798 || distinguishes numericPairs b12798) = true := by
  rw [show mixedCheck b12798 = true from (numericMixedCheck_eq b12798).symm.trans (by decide +kernel : numericMixedCheck b12798 = true), Bool.true_or]

private theorem pass12798 : (mixedCheck b12798 || distinguishes numericPairs b12798 || distinguishes area38Feature b12798) = true := by
  rw [baseline12798, Bool.true_or]

def b12799 : Bucket := ([8602, 412, 1744], [[9, 8, 5, 4, 4, 2, 2, 1, 1, 1, 1]])

private theorem hs12799 : b12799.2.all (fun w => decide (numericShortKey w = b12799.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12799 : (mixedCheck b12799 || distinguishes numericPairs b12799) = true := by
  rw [show mixedCheck b12799 = true from (numericMixedCheck_eq b12799).symm.trans (by decide +kernel : numericMixedCheck b12799 = true), Bool.true_or]

private theorem pass12799 : (mixedCheck b12799 || distinguishes numericPairs b12799 || distinguishes area38Feature b12799) = true := by
  rw [baseline12799, Bool.true_or]

def chunk99 : List Bucket := [b12672, b12673, b12674, b12675, b12676, b12677, b12678, b12679, b12680, b12681, b12682, b12683, b12684, b12685, b12686, b12687, b12688, b12689, b12690, b12691, b12692, b12693, b12694, b12695, b12696, b12697, b12698, b12699, b12700, b12701, b12702, b12703, b12704, b12705, b12706, b12707, b12708, b12709, b12710, b12711, b12712, b12713, b12714, b12715, b12716, b12717, b12718, b12719, b12720, b12721, b12722, b12723, b12724, b12725, b12726, b12727, b12728, b12729, b12730, b12731, b12732, b12733, b12734, b12735, b12736, b12737, b12738, b12739, b12740, b12741, b12742, b12743, b12744, b12745, b12746, b12747, b12748, b12749, b12750, b12751, b12752, b12753, b12754, b12755, b12756, b12757, b12758, b12759, b12760, b12761, b12762, b12763, b12764, b12765, b12766, b12767, b12768, b12769, b12770, b12771, b12772, b12773, b12774, b12775, b12776, b12777, b12778, b12779, b12780, b12781, b12782, b12783, b12784, b12785, b12786, b12787, b12788, b12789, b12790, b12791, b12792, b12793, b12794, b12795, b12796, b12797, b12798, b12799]

theorem chunk99_checks : chunk99.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes area38Feature g) = true := by
  simp only [chunk99, List.all_cons, List.all_nil, Bool.true_and, pass12672, pass12673, pass12674, pass12675, pass12676, pass12677, pass12678, pass12679, pass12680, pass12681, pass12682, pass12683, pass12684, pass12685, pass12686, pass12687, pass12688, pass12689, pass12690, pass12691, pass12692, pass12693, pass12694, pass12695, pass12696, pass12697, pass12698, pass12699, pass12700, pass12701, pass12702, pass12703, pass12704, pass12705, pass12706, pass12707, pass12708, pass12709, pass12710, pass12711, pass12712, pass12713, pass12714, pass12715, pass12716, pass12717, pass12718, pass12719, pass12720, pass12721, pass12722, pass12723, pass12724, pass12725, pass12726, pass12727, pass12728, pass12729, pass12730, pass12731, pass12732, pass12733, pass12734, pass12735, pass12736, pass12737, pass12738, pass12739, pass12740, pass12741, pass12742, pass12743, pass12744, pass12745, pass12746, pass12747, pass12748, pass12749, pass12750, pass12751, pass12752, pass12753, pass12754, pass12755, pass12756, pass12757, pass12758, pass12759, pass12760, pass12761, pass12762, pass12763, pass12764, pass12765, pass12766, pass12767, pass12768, pass12769, pass12770, pass12771, pass12772, pass12773, pass12774, pass12775, pass12776, pass12777, pass12778, pass12779, pass12780, pass12781, pass12782, pass12783, pass12784, pass12785, pass12786, pass12787, pass12788, pass12789, pass12790, pass12791, pass12792, pass12793, pass12794, pass12795, pass12796, pass12797, pass12798, pass12799]

theorem chunk99_keys : chunk99.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk99, List.all_cons, List.all_nil, Bool.true_and, hs12672, hs12673, hs12674, hs12675, hs12676, hs12677, hs12678, hs12679, hs12680, hs12681, hs12682, hs12683, hs12684, hs12685, hs12686, hs12687, hs12688, hs12689, hs12690, hs12691, hs12692, hs12693, hs12694, hs12695, hs12696, hs12697, hs12698, hs12699, hs12700, hs12701, hs12702, hs12703, hs12704, hs12705, hs12706, hs12707, hs12708, hs12709, hs12710, hs12711, hs12712, hs12713, hs12714, hs12715, hs12716, hs12717, hs12718, hs12719, hs12720, hs12721, hs12722, hs12723, hs12724, hs12725, hs12726, hs12727, hs12728, hs12729, hs12730, hs12731, hs12732, hs12733, hs12734, hs12735, hs12736, hs12737, hs12738, hs12739, hs12740, hs12741, hs12742, hs12743, hs12744, hs12745, hs12746, hs12747, hs12748, hs12749, hs12750, hs12751, hs12752, hs12753, hs12754, hs12755, hs12756, hs12757, hs12758, hs12759, hs12760, hs12761, hs12762, hs12763, hs12764, hs12765, hs12766, hs12767, hs12768, hs12769, hs12770, hs12771, hs12772, hs12773, hs12774, hs12775, hs12776, hs12777, hs12778, hs12779, hs12780, hs12781, hs12782, hs12783, hs12784, hs12785, hs12786, hs12787, hs12788, hs12789, hs12790, hs12791, hs12792, hs12793, hs12794, hs12795, hs12796, hs12797, hs12798, hs12799]

end AllDiagrams.NumericCompact38
