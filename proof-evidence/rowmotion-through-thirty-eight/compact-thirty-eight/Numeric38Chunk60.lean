import Area38Feature

import ListCornerPeriodComparison

import MemoKey

namespace AllDiagrams.NumericCompact38

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b7680 : Bucket := ([5240, 382, 1398], [[8, 7, 4, 3, 3, 3, 3, 3, 2, 2]])

private theorem hs7680 : b7680.2.all (fun w => decide (numericShortKey w = b7680.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7680 : (mixedCheck b7680 || distinguishes numericPairs b7680) = true := by
  rw [show mixedCheck b7680 = true from (numericMixedCheck_eq b7680).symm.trans (by decide +kernel : numericMixedCheck b7680 = true), Bool.true_or]

private theorem pass7680 : (mixedCheck b7680 || distinguishes numericPairs b7680 || distinguishes area38Feature b7680) = true := by
  rw [baseline7680, Bool.true_or]

def b7681 : Bucket := ([5240, 398, 1548], [[9, 4, 4, 4, 3, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs7681 : b7681.2.all (fun w => decide (numericShortKey w = b7681.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7681 : (mixedCheck b7681 || distinguishes numericPairs b7681) = true := by
  rw [show mixedCheck b7681 = true from (numericMixedCheck_eq b7681).symm.trans (by decide +kernel : numericMixedCheck b7681 = true), Bool.true_or]

private theorem pass7681 : (mixedCheck b7681 || distinguishes numericPairs b7681 || distinguishes area38Feature b7681) = true := by
  rw [baseline7681, Bool.true_or]

def b7682 : Bucket := ([5240, 412, 1624], [[9, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7682 : b7682.2.all (fun w => decide (numericShortKey w = b7682.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7682 : (mixedCheck b7682 || distinguishes numericPairs b7682) = true := by
  rw [show mixedCheck b7682 = true from (numericMixedCheck_eq b7682).symm.trans (by decide +kernel : numericMixedCheck b7682 = true), Bool.true_or]

private theorem pass7682 : (mixedCheck b7682 || distinguishes numericPairs b7682 || distinguishes area38Feature b7682) = true := by
  rw [baseline7682, Bool.true_or]

def b7683 : Bucket := ([5240, 412, 1632], [[11, 9, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7683 : b7683.2.all (fun w => decide (numericShortKey w = b7683.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7683 : (mixedCheck b7683 || distinguishes numericPairs b7683) = true := by
  rw [show mixedCheck b7683 = true from (numericMixedCheck_eq b7683).symm.trans (by decide +kernel : numericMixedCheck b7683 = true), Bool.true_or]

private theorem pass7683 : (mixedCheck b7683 || distinguishes numericPairs b7683 || distinguishes area38Feature b7683) = true := by
  rw [baseline7683, Bool.true_or]

def b7684 : Bucket := ([5240, 417, 1607], [[9, 9, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7684 : b7684.2.all (fun w => decide (numericShortKey w = b7684.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7684 : (mixedCheck b7684 || distinguishes numericPairs b7684) = true := by
  rw [show mixedCheck b7684 = true from (numericMixedCheck_eq b7684).symm.trans (by decide +kernel : numericMixedCheck b7684 = true), Bool.true_or]

private theorem pass7684 : (mixedCheck b7684 || distinguishes numericPairs b7684 || distinguishes area38Feature b7684) = true := by
  rw [baseline7684, Bool.true_or]

def b7685 : Bucket := ([5241, 368, 1321], [[7, 6, 6, 5, 5, 3, 3, 1, 1, 1]])

private theorem hs7685 : b7685.2.all (fun w => decide (numericShortKey w = b7685.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7685 : (mixedCheck b7685 || distinguishes numericPairs b7685) = true := by
  rw [show mixedCheck b7685 = true from (numericMixedCheck_eq b7685).symm.trans (by decide +kernel : numericMixedCheck b7685 = true), Bool.true_or]

private theorem pass7685 : (mixedCheck b7685 || distinguishes numericPairs b7685 || distinguishes area38Feature b7685) = true := by
  rw [baseline7685, Bool.true_or]

def b7686 : Bucket := ([5241, 387, 1416], [[8, 8, 6, 3, 3, 3, 3, 2, 2]])

private theorem hs7686 : b7686.2.all (fun w => decide (numericShortKey w = b7686.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7686 : (mixedCheck b7686 || distinguishes numericPairs b7686) = true := by
  rw [show mixedCheck b7686 = true from (numericMixedCheck_eq b7686).symm.trans (by decide +kernel : numericMixedCheck b7686 = true), Bool.true_or]

private theorem pass7686 : (mixedCheck b7686 || distinguishes numericPairs b7686 || distinguishes area38Feature b7686) = true := by
  rw [baseline7686, Bool.true_or]

def b7687 : Bucket := ([5241, 392, 1475], [[8, 7, 7, 5, 4, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7687 : b7687.2.all (fun w => decide (numericShortKey w = b7687.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7687 : (mixedCheck b7687 || distinguishes numericPairs b7687) = true := by
  rw [show mixedCheck b7687 = true from (numericMixedCheck_eq b7687).symm.trans (by decide +kernel : numericMixedCheck b7687 = true), Bool.true_or]

private theorem pass7687 : (mixedCheck b7687 || distinguishes numericPairs b7687 || distinguishes area38Feature b7687) = true := by
  rw [baseline7687, Bool.true_or]

def b7688 : Bucket := ([5241, 394, 1504], [[9, 7, 3, 3, 3, 3, 3, 3, 2, 1, 1]])

private theorem hs7688 : b7688.2.all (fun w => decide (numericShortKey w = b7688.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7688 : (mixedCheck b7688 || distinguishes numericPairs b7688) = true := by
  rw [show mixedCheck b7688 = true from (numericMixedCheck_eq b7688).symm.trans (by decide +kernel : numericMixedCheck b7688 = true), Bool.true_or]

private theorem pass7688 : (mixedCheck b7688 || distinguishes numericPairs b7688 || distinguishes area38Feature b7688) = true := by
  rw [baseline7688, Bool.true_or]

def b7689 : Bucket := ([5241, 405, 1573], [[8, 5, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7689 : b7689.2.all (fun w => decide (numericShortKey w = b7689.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7689 : (mixedCheck b7689 || distinguishes numericPairs b7689) = true := by
  rw [show mixedCheck b7689 = true from (numericMixedCheck_eq b7689).symm.trans (by decide +kernel : numericMixedCheck b7689 = true), Bool.true_or]

private theorem pass7689 : (mixedCheck b7689 || distinguishes numericPairs b7689 || distinguishes area38Feature b7689) = true := by
  rw [baseline7689, Bool.true_or]

def b7690 : Bucket := ([5241, 426, 1690], [[12, 5, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7690 : b7690.2.all (fun w => decide (numericShortKey w = b7690.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7690 : (mixedCheck b7690 || distinguishes numericPairs b7690) = true := by
  rw [show mixedCheck b7690 = true from (numericMixedCheck_eq b7690).symm.trans (by decide +kernel : numericMixedCheck b7690 = true), Bool.true_or]

private theorem pass7690 : (mixedCheck b7690 || distinguishes numericPairs b7690 || distinguishes area38Feature b7690) = true := by
  rw [baseline7690, Bool.true_or]

def b7691 : Bucket := ([5243, 387, 1411], [[9, 8, 4, 3, 3, 3, 3, 3, 2], [9, 9, 8, 3, 2, 2, 2, 2, 1]])

private theorem hs7691 : b7691.2.all (fun w => decide (numericShortKey w = b7691.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7691 : (mixedCheck b7691 || distinguishes numericPairs b7691) = true := by
  rw [show mixedCheck b7691 = true from (numericMixedCheck_eq b7691).symm.trans (by decide +kernel : numericMixedCheck b7691 = true), Bool.true_or]

private theorem pass7691 : (mixedCheck b7691 || distinguishes numericPairs b7691 || distinguishes area38Feature b7691) = true := by
  rw [baseline7691, Bool.true_or]

def b7692 : Bucket := ([5243, 392, 1509], [[8, 6, 3, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs7692 : b7692.2.all (fun w => decide (numericShortKey w = b7692.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7692 : (mixedCheck b7692 || distinguishes numericPairs b7692) = true := by
  rw [show mixedCheck b7692 = true from (numericMixedCheck_eq b7692).symm.trans (by decide +kernel : numericMixedCheck b7692 = true), Bool.true_or]

private theorem pass7692 : (mixedCheck b7692 || distinguishes numericPairs b7692 || distinguishes area38Feature b7692) = true := by
  rw [baseline7692, Bool.true_or]

def b7693 : Bucket := ([5243, 393, 1467], [[6, 6, 5, 5, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs7693 : b7693.2.all (fun w => decide (numericShortKey w = b7693.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7693 : (mixedCheck b7693 || distinguishes numericPairs b7693) = true := by
  rw [show mixedCheck b7693 = true from (numericMixedCheck_eq b7693).symm.trans (by decide +kernel : numericMixedCheck b7693 = true), Bool.true_or]

private theorem pass7693 : (mixedCheck b7693 || distinguishes numericPairs b7693 || distinguishes area38Feature b7693) = true := by
  rw [baseline7693, Bool.true_or]

def b7694 : Bucket := ([5243, 418, 1663], [[12, 5, 5, 2, 2, 2, 2, 2, 2, 2, 1, 1], [12, 10, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7694 : b7694.2.all (fun w => decide (numericShortKey w = b7694.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7694 : (mixedCheck b7694 || distinguishes numericPairs b7694) = true := by
  rw [show mixedCheck b7694 = true from (numericMixedCheck_eq b7694).symm.trans (by decide +kernel : numericMixedCheck b7694 = true), Bool.true_or]

private theorem pass7694 : (mixedCheck b7694 || distinguishes numericPairs b7694 || distinguishes area38Feature b7694) = true := by
  rw [baseline7694, Bool.true_or]

def b7695 : Bucket := ([5244, 381, 1396], [[6, 5, 5, 4, 4, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs7695 : b7695.2.all (fun w => decide (numericShortKey w = b7695.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7695 : (mixedCheck b7695 || distinguishes numericPairs b7695) = true := by
  rw [show mixedCheck b7695 = true from (numericMixedCheck_eq b7695).symm.trans (by decide +kernel : numericMixedCheck b7695 = true), Bool.true_or]

private theorem pass7695 : (mixedCheck b7695 || distinguishes numericPairs b7695 || distinguishes area38Feature b7695) = true := by
  rw [baseline7695, Bool.true_or]

def b7696 : Bucket := ([5244, 402, 1540], [[8, 8, 5, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7696 : b7696.2.all (fun w => decide (numericShortKey w = b7696.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7696 : (mixedCheck b7696 || distinguishes numericPairs b7696) = true := by
  rw [show mixedCheck b7696 = true from (numericMixedCheck_eq b7696).symm.trans (by decide +kernel : numericMixedCheck b7696 = true), Bool.true_or]

private theorem pass7696 : (mixedCheck b7696 || distinguishes numericPairs b7696 || distinguishes area38Feature b7696) = true := by
  rw [baseline7696, Bool.true_or]

def b7697 : Bucket := ([5244, 423, 1654], [[11, 9, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7697 : b7697.2.all (fun w => decide (numericShortKey w = b7697.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7697 : (mixedCheck b7697 || distinguishes numericPairs b7697) = true := by
  rw [show mixedCheck b7697 = true from (numericMixedCheck_eq b7697).symm.trans (by decide +kernel : numericMixedCheck b7697 = true), Bool.true_or]

private theorem pass7697 : (mixedCheck b7697 || distinguishes numericPairs b7697 || distinguishes area38Feature b7697) = true := by
  rw [baseline7697, Bool.true_or]

def b7698 : Bucket := ([5246, 394, 1472], [[7, 7, 5, 5, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs7698 : b7698.2.all (fun w => decide (numericShortKey w = b7698.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7698 : (mixedCheck b7698 || distinguishes numericPairs b7698) = true := by
  rw [show mixedCheck b7698 = true from (numericMixedCheck_eq b7698).symm.trans (by decide +kernel : numericMixedCheck b7698 = true), Bool.true_or]

private theorem pass7698 : (mixedCheck b7698 || distinguishes numericPairs b7698 || distinguishes area38Feature b7698) = true := by
  rw [baseline7698, Bool.true_or]

def b7699 : Bucket := ([5246, 418, 1609], [[11, 10, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7699 : b7699.2.all (fun w => decide (numericShortKey w = b7699.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7699 : (mixedCheck b7699 || distinguishes numericPairs b7699) = true := by
  rw [show mixedCheck b7699 = true from (numericMixedCheck_eq b7699).symm.trans (by decide +kernel : numericMixedCheck b7699 = true), Bool.true_or]

private theorem pass7699 : (mixedCheck b7699 || distinguishes numericPairs b7699 || distinguishes area38Feature b7699) = true := by
  rw [baseline7699, Bool.true_or]

def b7700 : Bucket := ([5247, 420, 1621], [[10, 7, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7700 : b7700.2.all (fun w => decide (numericShortKey w = b7700.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7700 : (mixedCheck b7700 || distinguishes numericPairs b7700) = true := by
  rw [show mixedCheck b7700 = true from (numericMixedCheck_eq b7700).symm.trans (by decide +kernel : numericMixedCheck b7700 = true), Bool.true_or]

private theorem pass7700 : (mixedCheck b7700 || distinguishes numericPairs b7700 || distinguishes area38Feature b7700) = true := by
  rw [baseline7700, Bool.true_or]

def b7701 : Bucket := ([5247, 420, 1660], [[11, 5, 5, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7701 : b7701.2.all (fun w => decide (numericShortKey w = b7701.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7701 : (mixedCheck b7701 || distinguishes numericPairs b7701) = true := by
  rw [show mixedCheck b7701 = true from (numericMixedCheck_eq b7701).symm.trans (by decide +kernel : numericMixedCheck b7701 = true), Bool.true_or]

private theorem pass7701 : (mixedCheck b7701 || distinguishes numericPairs b7701 || distinguishes area38Feature b7701) = true := by
  rw [baseline7701, Bool.true_or]

def b7702 : Bucket := ([5248, 368, 1335], [[7, 6, 5, 4, 4, 4, 4, 1, 1, 1, 1]])

private theorem hs7702 : b7702.2.all (fun w => decide (numericShortKey w = b7702.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7702 : (mixedCheck b7702 || distinguishes numericPairs b7702) = true := by
  rw [show mixedCheck b7702 = true from (numericMixedCheck_eq b7702).symm.trans (by decide +kernel : numericMixedCheck b7702 = true), Bool.true_or]

private theorem pass7702 : (mixedCheck b7702 || distinguishes numericPairs b7702 || distinguishes area38Feature b7702) = true := by
  rw [baseline7702, Bool.true_or]

def b7703 : Bucket := ([5248, 408, 1535], [[7, 7, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7703 : b7703.2.all (fun w => decide (numericShortKey w = b7703.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7703 : (mixedCheck b7703 || distinguishes numericPairs b7703) = true := by
  rw [show mixedCheck b7703 = true from (numericMixedCheck_eq b7703).symm.trans (by decide +kernel : numericMixedCheck b7703 = true), Bool.true_or]

private theorem pass7703 : (mixedCheck b7703 || distinguishes numericPairs b7703 || distinguishes area38Feature b7703) = true := by
  rw [baseline7703, Bool.true_or]

def b7704 : Bucket := ([5248, 415, 1612], [[11, 8, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs7704 : b7704.2.all (fun w => decide (numericShortKey w = b7704.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7704 : (mixedCheck b7704 || distinguishes numericPairs b7704) = true := by
  rw [show mixedCheck b7704 = true from (numericMixedCheck_eq b7704).symm.trans (by decide +kernel : numericMixedCheck b7704 = true), Bool.true_or]

private theorem pass7704 : (mixedCheck b7704 || distinguishes numericPairs b7704 || distinguishes area38Feature b7704) = true := by
  rw [baseline7704, Bool.true_or]

def b7705 : Bucket := ([5248, 425, 1702], [[12, 5, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7705 : b7705.2.all (fun w => decide (numericShortKey w = b7705.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7705 : (mixedCheck b7705 || distinguishes numericPairs b7705) = true := by
  rw [show mixedCheck b7705 = true from (numericMixedCheck_eq b7705).symm.trans (by decide +kernel : numericMixedCheck b7705 = true), Bool.true_or]

private theorem pass7705 : (mixedCheck b7705 || distinguishes numericPairs b7705 || distinguishes area38Feature b7705) = true := by
  rw [baseline7705, Bool.true_or]

def b7706 : Bucket := ([5249, 381, 1409], [[6, 5, 4, 4, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs7706 : b7706.2.all (fun w => decide (numericShortKey w = b7706.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7706 : (mixedCheck b7706 || distinguishes numericPairs b7706) = true := by
  rw [show mixedCheck b7706 = true from (numericMixedCheck_eq b7706).symm.trans (by decide +kernel : numericMixedCheck b7706 = true), Bool.true_or]

private theorem pass7706 : (mixedCheck b7706 || distinguishes numericPairs b7706 || distinguishes area38Feature b7706) = true := by
  rw [baseline7706, Bool.true_or]

def b7707 : Bucket := ([5249, 396, 1487], [[6, 6, 5, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7707 : b7707.2.all (fun w => decide (numericShortKey w = b7707.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7707 : (mixedCheck b7707 || distinguishes numericPairs b7707) = true := by
  rw [show mixedCheck b7707 = true from (numericMixedCheck_eq b7707).symm.trans (by decide +kernel : numericMixedCheck b7707 = true), Bool.true_or]

private theorem pass7707 : (mixedCheck b7707 || distinguishes numericPairs b7707 || distinguishes area38Feature b7707) = true := by
  rw [baseline7707, Bool.true_or]

def b7708 : Bucket := ([5249, 399, 1508], [[8, 7, 7, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7708 : b7708.2.all (fun w => decide (numericShortKey w = b7708.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7708 : (mixedCheck b7708 || distinguishes numericPairs b7708) = true := by
  rw [show mixedCheck b7708 = true from (numericMixedCheck_eq b7708).symm.trans (by decide +kernel : numericMixedCheck b7708 = true), Bool.true_or]

private theorem pass7708 : (mixedCheck b7708 || distinguishes numericPairs b7708 || distinguishes area38Feature b7708) = true := by
  rw [baseline7708, Bool.true_or]

def b7709 : Bucket := ([5249, 410, 1590], [[9, 9, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7709 : b7709.2.all (fun w => decide (numericShortKey w = b7709.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7709 : (mixedCheck b7709 || distinguishes numericPairs b7709) = true := by
  rw [show mixedCheck b7709 = true from (numericMixedCheck_eq b7709).symm.trans (by decide +kernel : numericMixedCheck b7709 = true), Bool.true_or]

private theorem pass7709 : (mixedCheck b7709 || distinguishes numericPairs b7709 || distinguishes area38Feature b7709) = true := by
  rw [baseline7709, Bool.true_or]

def b7710 : Bucket := ([5250, 369, 1328], [[8, 6, 6, 6, 5, 2, 2, 2, 1]])

private theorem hs7710 : b7710.2.all (fun w => decide (numericShortKey w = b7710.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7710 : (mixedCheck b7710 || distinguishes numericPairs b7710) = true := by
  rw [show mixedCheck b7710 = true from (numericMixedCheck_eq b7710).symm.trans (by decide +kernel : numericMixedCheck b7710 = true), Bool.true_or]

private theorem pass7710 : (mixedCheck b7710 || distinguishes numericPairs b7710 || distinguishes area38Feature b7710) = true := by
  rw [baseline7710, Bool.true_or]

def b7711 : Bucket := ([5250, 378, 1371], [[7, 7, 7, 4, 4, 3, 3, 1, 1, 1]])

private theorem hs7711 : b7711.2.all (fun w => decide (numericShortKey w = b7711.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7711 : (mixedCheck b7711 || distinguishes numericPairs b7711) = true := by
  rw [show mixedCheck b7711 = true from (numericMixedCheck_eq b7711).symm.trans (by decide +kernel : numericMixedCheck b7711 = true), Bool.true_or]

private theorem pass7711 : (mixedCheck b7711 || distinguishes numericPairs b7711 || distinguishes area38Feature b7711) = true := by
  rw [baseline7711, Bool.true_or]

def b7712 : Bucket := ([5250, 416, 1630], [[10, 8, 6, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7712 : b7712.2.all (fun w => decide (numericShortKey w = b7712.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7712 : (mixedCheck b7712 || distinguishes numericPairs b7712) = true := by
  rw [show mixedCheck b7712 = true from (numericMixedCheck_eq b7712).symm.trans (by decide +kernel : numericMixedCheck b7712 = true), Bool.true_or]

private theorem pass7712 : (mixedCheck b7712 || distinguishes numericPairs b7712 || distinguishes area38Feature b7712) = true := by
  rw [baseline7712, Bool.true_or]

def b7713 : Bucket := ([5250, 418, 1661], [[12, 7, 7, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7713 : b7713.2.all (fun w => decide (numericShortKey w = b7713.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7713 : (mixedCheck b7713 || distinguishes numericPairs b7713) = true := by
  rw [show mixedCheck b7713 = true from (numericMixedCheck_eq b7713).symm.trans (by decide +kernel : numericMixedCheck b7713 = true), Bool.true_or]

private theorem pass7713 : (mixedCheck b7713 || distinguishes numericPairs b7713 || distinguishes area38Feature b7713) = true := by
  rw [baseline7713, Bool.true_or]

def b7714 : Bucket := ([5250, 422, 1689], [[11, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7714 : b7714.2.all (fun w => decide (numericShortKey w = b7714.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7714 : (mixedCheck b7714 || distinguishes numericPairs b7714) = true := by
  rw [show mixedCheck b7714 = true from (numericMixedCheck_eq b7714).symm.trans (by decide +kernel : numericMixedCheck b7714 = true), Bool.true_or]

private theorem pass7714 : (mixedCheck b7714 || distinguishes numericPairs b7714 || distinguishes area38Feature b7714) = true := by
  rw [baseline7714, Bool.true_or]

def b7715 : Bucket := ([5251, 392, 1516], [[8, 4, 4, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs7715 : b7715.2.all (fun w => decide (numericShortKey w = b7715.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7715 : (mixedCheck b7715 || distinguishes numericPairs b7715) = true := by
  rw [show mixedCheck b7715 = true from (numericMixedCheck_eq b7715).symm.trans (by decide +kernel : numericMixedCheck b7715 = true), Bool.true_or]

private theorem pass7715 : (mixedCheck b7715 || distinguishes numericPairs b7715 || distinguishes area38Feature b7715) = true := by
  rw [baseline7715, Bool.true_or]

def b7716 : Bucket := ([5251, 422, 1662], [[11, 7, 6, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7716 : b7716.2.all (fun w => decide (numericShortKey w = b7716.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7716 : (mixedCheck b7716 || distinguishes numericPairs b7716) = true := by
  rw [show mixedCheck b7716 = true from (numericMixedCheck_eq b7716).symm.trans (by decide +kernel : numericMixedCheck b7716 = true), Bool.true_or]

private theorem pass7716 : (mixedCheck b7716 || distinguishes numericPairs b7716 || distinguishes area38Feature b7716) = true := by
  rw [baseline7716, Bool.true_or]

def b7717 : Bucket := ([5251, 426, 1672], [[12, 6, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7717 : b7717.2.all (fun w => decide (numericShortKey w = b7717.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7717 : (mixedCheck b7717 || distinguishes numericPairs b7717) = true := by
  rw [show mixedCheck b7717 = true from (numericMixedCheck_eq b7717).symm.trans (by decide +kernel : numericMixedCheck b7717 = true), Bool.true_or]

private theorem pass7717 : (mixedCheck b7717 || distinguishes numericPairs b7717 || distinguishes area38Feature b7717) = true := by
  rw [baseline7717, Bool.true_or]

def b7718 : Bucket := ([5252, 369, 1337], [[8, 8, 6, 6, 5, 2, 1, 1, 1]])

private theorem hs7718 : b7718.2.all (fun w => decide (numericShortKey w = b7718.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7718 : (mixedCheck b7718 || distinguishes numericPairs b7718) = true := by
  rw [show mixedCheck b7718 = true from (numericMixedCheck_eq b7718).symm.trans (by decide +kernel : numericMixedCheck b7718 = true), Bool.true_or]

private theorem pass7718 : (mixedCheck b7718 || distinguishes numericPairs b7718 || distinguishes area38Feature b7718) = true := by
  rw [baseline7718, Bool.true_or]

def b7719 : Bucket := ([5252, 408, 1543], [[10, 9, 3, 3, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs7719 : b7719.2.all (fun w => decide (numericShortKey w = b7719.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7719 : (mixedCheck b7719 || distinguishes numericPairs b7719) = true := by
  rw [show mixedCheck b7719 = true from (numericMixedCheck_eq b7719).symm.trans (by decide +kernel : numericMixedCheck b7719 = true), Bool.true_or]

private theorem pass7719 : (mixedCheck b7719 || distinguishes numericPairs b7719 || distinguishes area38Feature b7719) = true := by
  rw [baseline7719, Bool.true_or]

def b7720 : Bucket := ([5253, 361, 1288], [[8, 6, 5, 5, 4, 4, 4, 1, 1]])

private theorem hs7720 : b7720.2.all (fun w => decide (numericShortKey w = b7720.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7720 : (mixedCheck b7720 || distinguishes numericPairs b7720) = true := by
  rw [show mixedCheck b7720 = true from (numericMixedCheck_eq b7720).symm.trans (by decide +kernel : numericMixedCheck b7720 = true), Bool.true_or]

private theorem pass7720 : (mixedCheck b7720 || distinguishes numericPairs b7720 || distinguishes area38Feature b7720) = true := by
  rw [baseline7720, Bool.true_or]

def b7721 : Bucket := ([5253, 375, 1356], [[8, 8, 8, 5, 3, 3, 1, 1, 1]])

private theorem hs7721 : b7721.2.all (fun w => decide (numericShortKey w = b7721.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7721 : (mixedCheck b7721 || distinguishes numericPairs b7721) = true := by
  rw [show mixedCheck b7721 = true from (numericMixedCheck_eq b7721).symm.trans (by decide +kernel : numericMixedCheck b7721 = true), Bool.true_or]

private theorem pass7721 : (mixedCheck b7721 || distinguishes numericPairs b7721 || distinguishes area38Feature b7721) = true := by
  rw [baseline7721, Bool.true_or]

def b7722 : Bucket := ([5253, 407, 1535], [[8, 6, 5, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7722 : b7722.2.all (fun w => decide (numericShortKey w = b7722.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7722 : (mixedCheck b7722 || distinguishes numericPairs b7722) = true := by
  rw [show mixedCheck b7722 = true from (numericMixedCheck_eq b7722).symm.trans (by decide +kernel : numericMixedCheck b7722 = true), Bool.true_or]

private theorem pass7722 : (mixedCheck b7722 || distinguishes numericPairs b7722 || distinguishes area38Feature b7722) = true := by
  rw [baseline7722, Bool.true_or]

def b7723 : Bucket := ([5254, 372, 1352], [[7, 7, 5, 5, 5, 3, 3, 1, 1, 1]])

private theorem hs7723 : b7723.2.all (fun w => decide (numericShortKey w = b7723.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7723 : (mixedCheck b7723 || distinguishes numericPairs b7723) = true := by
  rw [show mixedCheck b7723 = true from (numericMixedCheck_eq b7723).symm.trans (by decide +kernel : numericMixedCheck b7723 = true), Bool.true_or]

private theorem pass7723 : (mixedCheck b7723 || distinguishes numericPairs b7723 || distinguishes area38Feature b7723) = true := by
  rw [baseline7723, Bool.true_or]

def b7724 : Bucket := ([5254, 409, 1584], [[8, 6, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7724 : b7724.2.all (fun w => decide (numericShortKey w = b7724.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7724 : (mixedCheck b7724 || distinguishes numericPairs b7724) = true := by
  rw [show mixedCheck b7724 = true from (numericMixedCheck_eq b7724).symm.trans (by decide +kernel : numericMixedCheck b7724 = true), Bool.true_or]

private theorem pass7724 : (mixedCheck b7724 || distinguishes numericPairs b7724 || distinguishes area38Feature b7724) = true := by
  rw [baseline7724, Bool.true_or]

def b7725 : Bucket := ([5255, 397, 1498], [[6, 6, 4, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7725 : b7725.2.all (fun w => decide (numericShortKey w = b7725.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7725 : (mixedCheck b7725 || distinguishes numericPairs b7725) = true := by
  rw [show mixedCheck b7725 = true from (numericMixedCheck_eq b7725).symm.trans (by decide +kernel : numericMixedCheck b7725 = true), Bool.true_or]

private theorem pass7725 : (mixedCheck b7725 || distinguishes numericPairs b7725 || distinguishes area38Feature b7725) = true := by
  rw [baseline7725, Bool.true_or]

def b7726 : Bucket := ([5255, 400, 1556], [[8, 4, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7726 : b7726.2.all (fun w => decide (numericShortKey w = b7726.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7726 : (mixedCheck b7726 || distinguishes numericPairs b7726) = true := by
  rw [show mixedCheck b7726 = true from (numericMixedCheck_eq b7726).symm.trans (by decide +kernel : numericMixedCheck b7726 = true), Bool.true_or]

private theorem pass7726 : (mixedCheck b7726 || distinguishes numericPairs b7726 || distinguishes area38Feature b7726) = true := by
  rw [baseline7726, Bool.true_or]

def b7727 : Bucket := ([5255, 422, 1695], [[12, 9, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7727 : b7727.2.all (fun w => decide (numericShortKey w = b7727.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7727 : (mixedCheck b7727 || distinguishes numericPairs b7727) = true := by
  rw [show mixedCheck b7727 = true from (numericMixedCheck_eq b7727).symm.trans (by decide +kernel : numericMixedCheck b7727 = true), Bool.true_or]

private theorem pass7727 : (mixedCheck b7727 || distinguishes numericPairs b7727 || distinguishes area38Feature b7727) = true := by
  rw [baseline7727, Bool.true_or]

def b7728 : Bucket := ([5255, 428, 1733], [[13, 6, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7728 : b7728.2.all (fun w => decide (numericShortKey w = b7728.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7728 : (mixedCheck b7728 || distinguishes numericPairs b7728) = true := by
  rw [show mixedCheck b7728 = true from (numericMixedCheck_eq b7728).symm.trans (by decide +kernel : numericMixedCheck b7728 = true), Bool.true_or]

private theorem pass7728 : (mixedCheck b7728 || distinguishes numericPairs b7728 || distinguishes area38Feature b7728) = true := by
  rw [baseline7728, Bool.true_or]

def b7729 : Bucket := ([5256, 422, 1655], [[11, 5, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7729 : b7729.2.all (fun w => decide (numericShortKey w = b7729.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7729 : (mixedCheck b7729 || distinguishes numericPairs b7729) = true := by
  rw [show mixedCheck b7729 = true from (numericMixedCheck_eq b7729).symm.trans (by decide +kernel : numericMixedCheck b7729 = true), Bool.true_or]

private theorem pass7729 : (mixedCheck b7729 || distinguishes numericPairs b7729 || distinguishes area38Feature b7729) = true := by
  rw [baseline7729, Bool.true_or]

def b7730 : Bucket := ([5257, 411, 1640], [[10, 4, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs7730 : b7730.2.all (fun w => decide (numericShortKey w = b7730.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7730 : (mixedCheck b7730 || distinguishes numericPairs b7730) = true := by
  rw [show mixedCheck b7730 = true from (numericMixedCheck_eq b7730).symm.trans (by decide +kernel : numericMixedCheck b7730 = true), Bool.true_or]

private theorem pass7730 : (mixedCheck b7730 || distinguishes numericPairs b7730 || distinguishes area38Feature b7730) = true := by
  rw [baseline7730, Bool.true_or]

def b7731 : Bucket := ([5258, 376, 1366], [[7, 5, 5, 4, 3, 3, 3, 2, 2, 2, 2]])

private theorem hs7731 : b7731.2.all (fun w => decide (numericShortKey w = b7731.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7731 : (mixedCheck b7731 || distinguishes numericPairs b7731) = true := by
  rw [show mixedCheck b7731 = true from (numericMixedCheck_eq b7731).symm.trans (by decide +kernel : numericMixedCheck b7731 = true), Bool.true_or]

private theorem pass7731 : (mixedCheck b7731 || distinguishes numericPairs b7731 || distinguishes area38Feature b7731) = true := by
  rw [baseline7731, Bool.true_or]

def b7732 : Bucket := ([5259, 405, 1530], [[8, 6, 6, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7732 : b7732.2.all (fun w => decide (numericShortKey w = b7732.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7732 : (mixedCheck b7732 || distinguishes numericPairs b7732) = true := by
  rw [show mixedCheck b7732 = true from (numericMixedCheck_eq b7732).symm.trans (by decide +kernel : numericMixedCheck b7732 = true), Bool.true_or]

private theorem pass7732 : (mixedCheck b7732 || distinguishes numericPairs b7732 || distinguishes area38Feature b7732) = true := by
  rw [baseline7732, Bool.true_or]

def b7733 : Bucket := ([5259, 415, 1651], [[11, 7, 6, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7733 : b7733.2.all (fun w => decide (numericShortKey w = b7733.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7733 : (mixedCheck b7733 || distinguishes numericPairs b7733) = true := by
  rw [show mixedCheck b7733 = true from (numericMixedCheck_eq b7733).symm.trans (by decide +kernel : numericMixedCheck b7733 = true), Bool.true_or]

private theorem pass7733 : (mixedCheck b7733 || distinguishes numericPairs b7733 || distinguishes area38Feature b7733) = true := by
  rw [baseline7733, Bool.true_or]

def b7734 : Bucket := ([5261, 381, 1402], [[7, 5, 4, 4, 3, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs7734 : b7734.2.all (fun w => decide (numericShortKey w = b7734.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7734 : (mixedCheck b7734 || distinguishes numericPairs b7734) = true := by
  rw [show mixedCheck b7734 = true from (numericMixedCheck_eq b7734).symm.trans (by decide +kernel : numericMixedCheck b7734 = true), Bool.true_or]

private theorem pass7734 : (mixedCheck b7734 || distinguishes numericPairs b7734 || distinguishes area38Feature b7734) = true := by
  rw [baseline7734, Bool.true_or]

def b7735 : Bucket := ([5261, 411, 1587], [[12, 5, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1], [12, 11, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7735 : b7735.2.all (fun w => decide (numericShortKey w = b7735.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7735 : (mixedCheck b7735 || distinguishes numericPairs b7735) = true := by
  rw [show mixedCheck b7735 = true from (numericMixedCheck_eq b7735).symm.trans (by decide +kernel : numericMixedCheck b7735 = true), Bool.true_or]

private theorem pass7735 : (mixedCheck b7735 || distinguishes numericPairs b7735 || distinguishes area38Feature b7735) = true := by
  rw [baseline7735, Bool.true_or]

def b7736 : Bucket := ([5262, 382, 1393], [[7, 6, 4, 4, 3, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs7736 : b7736.2.all (fun w => decide (numericShortKey w = b7736.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7736 : (mixedCheck b7736 || distinguishes numericPairs b7736) = true := by
  rw [show mixedCheck b7736 = true from (numericMixedCheck_eq b7736).symm.trans (by decide +kernel : numericMixedCheck b7736 = true), Bool.true_or]

private theorem pass7736 : (mixedCheck b7736 || distinguishes numericPairs b7736 || distinguishes area38Feature b7736) = true := by
  rw [baseline7736, Bool.true_or]

def b7737 : Bucket := ([5262, 402, 1508], [[7, 7, 7, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7737 : b7737.2.all (fun w => decide (numericShortKey w = b7737.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7737 : (mixedCheck b7737 || distinguishes numericPairs b7737) = true := by
  rw [show mixedCheck b7737 = true from (numericMixedCheck_eq b7737).symm.trans (by decide +kernel : numericMixedCheck b7737 = true), Bool.true_or]

private theorem pass7737 : (mixedCheck b7737 || distinguishes numericPairs b7737 || distinguishes area38Feature b7737) = true := by
  rw [baseline7737, Bool.true_or]

def b7738 : Bucket := ([5263, 374, 1362], [[7, 5, 5, 5, 3, 3, 3, 3, 2, 1, 1]])

private theorem hs7738 : b7738.2.all (fun w => decide (numericShortKey w = b7738.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7738 : (mixedCheck b7738 || distinguishes numericPairs b7738) = true := by
  rw [show mixedCheck b7738 = true from (numericMixedCheck_eq b7738).symm.trans (by decide +kernel : numericMixedCheck b7738 = true), Bool.true_or]

private theorem pass7738 : (mixedCheck b7738 || distinguishes numericPairs b7738 || distinguishes area38Feature b7738) = true := by
  rw [baseline7738, Bool.true_or]

def b7739 : Bucket := ([5263, 387, 1421], [[7, 7, 5, 3, 3, 3, 2, 2, 2, 2, 2]])

private theorem hs7739 : b7739.2.all (fun w => decide (numericShortKey w = b7739.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7739 : (mixedCheck b7739 || distinguishes numericPairs b7739) = true := by
  rw [show mixedCheck b7739 = true from (numericMixedCheck_eq b7739).symm.trans (by decide +kernel : numericMixedCheck b7739 = true), Bool.true_or]

private theorem pass7739 : (mixedCheck b7739 || distinguishes numericPairs b7739 || distinguishes area38Feature b7739) = true := by
  rw [baseline7739, Bool.true_or]

def b7740 : Bucket := ([5263, 423, 1693], [[12, 5, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs7740 : b7740.2.all (fun w => decide (numericShortKey w = b7740.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7740 : (mixedCheck b7740 || distinguishes numericPairs b7740) = true := by
  rw [show mixedCheck b7740 = true from (numericMixedCheck_eq b7740).symm.trans (by decide +kernel : numericMixedCheck b7740 = true), Bool.true_or]

private theorem pass7740 : (mixedCheck b7740 || distinguishes numericPairs b7740 || distinguishes area38Feature b7740) = true := by
  rw [baseline7740, Bool.true_or]

def b7741 : Bucket := ([5263, 428, 1723], [[12, 5, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7741 : b7741.2.all (fun w => decide (numericShortKey w = b7741.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7741 : (mixedCheck b7741 || distinguishes numericPairs b7741) = true := by
  rw [show mixedCheck b7741 = true from (numericMixedCheck_eq b7741).symm.trans (by decide +kernel : numericMixedCheck b7741 = true), Bool.true_or]

private theorem pass7741 : (mixedCheck b7741 || distinguishes numericPairs b7741 || distinguishes area38Feature b7741) = true := by
  rw [baseline7741, Bool.true_or]

def b7742 : Bucket := ([5264, 378, 1397], [[9, 5, 5, 4, 4, 3, 3, 3, 2], [9, 9, 8, 5, 3, 1, 1, 1, 1]])

private theorem hs7742 : b7742.2.all (fun w => decide (numericShortKey w = b7742.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7742 : (mixedCheck b7742 || distinguishes numericPairs b7742) = true := by
  rw [show mixedCheck b7742 = true from (numericMixedCheck_eq b7742).symm.trans (by decide +kernel : numericMixedCheck b7742 = true), Bool.true_or]

private theorem pass7742 : (mixedCheck b7742 || distinguishes numericPairs b7742 || distinguishes area38Feature b7742) = true := by
  rw [baseline7742, Bool.true_or]

def b7743 : Bucket := ([5265, 393, 1450], [[8, 8, 5, 5, 2, 2, 2, 2, 2, 2]])

private theorem hs7743 : b7743.2.all (fun w => decide (numericShortKey w = b7743.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7743 : (mixedCheck b7743 || distinguishes numericPairs b7743) = true := by
  rw [show mixedCheck b7743 = true from (numericMixedCheck_eq b7743).symm.trans (by decide +kernel : numericMixedCheck b7743 = true), Bool.true_or]

private theorem pass7743 : (mixedCheck b7743 || distinguishes numericPairs b7743 || distinguishes area38Feature b7743) = true := by
  rw [baseline7743, Bool.true_or]

def b7744 : Bucket := ([5265, 396, 1503], [[6, 6, 5, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs7744 : b7744.2.all (fun w => decide (numericShortKey w = b7744.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7744 : (mixedCheck b7744 || distinguishes numericPairs b7744) = true := by
  rw [show mixedCheck b7744 = true from (numericMixedCheck_eq b7744).symm.trans (by decide +kernel : numericMixedCheck b7744 = true), Bool.true_or]

private theorem pass7744 : (mixedCheck b7744 || distinguishes numericPairs b7744 || distinguishes area38Feature b7744) = true := by
  rw [baseline7744, Bool.true_or]

def b7745 : Bucket := ([5265, 399, 1498], [[7, 5, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7745 : b7745.2.all (fun w => decide (numericShortKey w = b7745.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7745 : (mixedCheck b7745 || distinguishes numericPairs b7745) = true := by
  rw [show mixedCheck b7745 = true from (numericMixedCheck_eq b7745).symm.trans (by decide +kernel : numericMixedCheck b7745 = true), Bool.true_or]

private theorem pass7745 : (mixedCheck b7745 || distinguishes numericPairs b7745 || distinguishes area38Feature b7745) = true := by
  rw [baseline7745, Bool.true_or]

def b7746 : Bucket := ([5265, 403, 1576], [[8, 4, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7746 : b7746.2.all (fun w => decide (numericShortKey w = b7746.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7746 : (mixedCheck b7746 || distinguishes numericPairs b7746) = true := by
  rw [show mixedCheck b7746 = true from (numericMixedCheck_eq b7746).symm.trans (by decide +kernel : numericMixedCheck b7746 = true), Bool.true_or]

private theorem pass7746 : (mixedCheck b7746 || distinguishes numericPairs b7746 || distinguishes area38Feature b7746) = true := by
  rw [baseline7746, Bool.true_or]

def b7747 : Bucket := ([5265, 425, 1695], [[13, 5, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs7747 : b7747.2.all (fun w => decide (numericShortKey w = b7747.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7747 : (mixedCheck b7747 || distinguishes numericPairs b7747) = true := by
  rw [show mixedCheck b7747 = true from (numericMixedCheck_eq b7747).symm.trans (by decide +kernel : numericMixedCheck b7747 = true), Bool.true_or]

private theorem pass7747 : (mixedCheck b7747 || distinguishes numericPairs b7747 || distinguishes area38Feature b7747) = true := by
  rw [baseline7747, Bool.true_or]

def b7748 : Bucket := ([5266, 404, 1563], [[9, 6, 5, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs7748 : b7748.2.all (fun w => decide (numericShortKey w = b7748.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7748 : (mixedCheck b7748 || distinguishes numericPairs b7748) = true := by
  rw [show mixedCheck b7748 = true from (numericMixedCheck_eq b7748).symm.trans (by decide +kernel : numericMixedCheck b7748 = true), Bool.true_or]

private theorem pass7748 : (mixedCheck b7748 || distinguishes numericPairs b7748 || distinguishes area38Feature b7748) = true := by
  rw [baseline7748, Bool.true_or]

def b7749 : Bucket := ([5267, 380, 1397], [[6, 5, 5, 4, 3, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs7749 : b7749.2.all (fun w => decide (numericShortKey w = b7749.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7749 : (mixedCheck b7749 || distinguishes numericPairs b7749) = true := by
  rw [show mixedCheck b7749 = true from (numericMixedCheck_eq b7749).symm.trans (by decide +kernel : numericMixedCheck b7749 = true), Bool.true_or]

private theorem pass7749 : (mixedCheck b7749 || distinguishes numericPairs b7749 || distinguishes area38Feature b7749) = true := by
  rw [baseline7749, Bool.true_or]

def b7750 : Bucket := ([5267, 420, 1687], [[11, 4, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7750 : b7750.2.all (fun w => decide (numericShortKey w = b7750.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7750 : (mixedCheck b7750 || distinguishes numericPairs b7750) = true := by
  rw [show mixedCheck b7750 = true from (numericMixedCheck_eq b7750).symm.trans (by decide +kernel : numericMixedCheck b7750 = true), Bool.true_or]

private theorem pass7750 : (mixedCheck b7750 || distinguishes numericPairs b7750 || distinguishes area38Feature b7750) = true := by
  rw [baseline7750, Bool.true_or]

def b7751 : Bucket := ([5267, 422, 1692], [[11, 5, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7751 : b7751.2.all (fun w => decide (numericShortKey w = b7751.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7751 : (mixedCheck b7751 || distinguishes numericPairs b7751) = true := by
  rw [show mixedCheck b7751 = true from (numericMixedCheck_eq b7751).symm.trans (by decide +kernel : numericMixedCheck b7751 = true), Bool.true_or]

private theorem pass7751 : (mixedCheck b7751 || distinguishes numericPairs b7751 || distinguishes area38Feature b7751) = true := by
  rw [baseline7751, Bool.true_or]

def b7752 : Bucket := ([5267, 426, 1708], [[11, 7, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7752 : b7752.2.all (fun w => decide (numericShortKey w = b7752.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7752 : (mixedCheck b7752 || distinguishes numericPairs b7752) = true := by
  rw [show mixedCheck b7752 = true from (numericMixedCheck_eq b7752).symm.trans (by decide +kernel : numericMixedCheck b7752 = true), Bool.true_or]

private theorem pass7752 : (mixedCheck b7752 || distinguishes numericPairs b7752 || distinguishes area38Feature b7752) = true := by
  rw [baseline7752, Bool.true_or]

def b7753 : Bucket := ([5267, 426, 1727], [[12, 4, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7753 : b7753.2.all (fun w => decide (numericShortKey w = b7753.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7753 : (mixedCheck b7753 || distinguishes numericPairs b7753) = true := by
  rw [show mixedCheck b7753 = true from (numericMixedCheck_eq b7753).symm.trans (by decide +kernel : numericMixedCheck b7753 = true), Bool.true_or]

private theorem pass7753 : (mixedCheck b7753 || distinguishes numericPairs b7753 || distinguishes area38Feature b7753) = true := by
  rw [baseline7753, Bool.true_or]

def b7754 : Bucket := ([5268, 372, 1355], [[7, 5, 5, 5, 4, 3, 3, 3, 1, 1, 1]])

private theorem hs7754 : b7754.2.all (fun w => decide (numericShortKey w = b7754.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7754 : (mixedCheck b7754 || distinguishes numericPairs b7754) = true := by
  rw [show mixedCheck b7754 = true from (numericMixedCheck_eq b7754).symm.trans (by decide +kernel : numericMixedCheck b7754 = true), Bool.true_or]

private theorem pass7754 : (mixedCheck b7754 || distinguishes numericPairs b7754 || distinguishes area38Feature b7754) = true := by
  rw [baseline7754, Bool.true_or]

def b7755 : Bucket := ([5268, 377, 1366], [[7, 5, 5, 4, 4, 3, 2, 2, 2, 2, 2]])

private theorem hs7755 : b7755.2.all (fun w => decide (numericShortKey w = b7755.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7755 : (mixedCheck b7755 || distinguishes numericPairs b7755) = true := by
  rw [show mixedCheck b7755 = true from (numericMixedCheck_eq b7755).symm.trans (by decide +kernel : numericMixedCheck b7755 = true), Bool.true_or]

private theorem pass7755 : (mixedCheck b7755 || distinguishes numericPairs b7755 || distinguishes area38Feature b7755) = true := by
  rw [baseline7755, Bool.true_or]

def b7756 : Bucket := ([5268, 395, 1534], [[9, 4, 4, 4, 4, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs7756 : b7756.2.all (fun w => decide (numericShortKey w = b7756.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7756 : (mixedCheck b7756 || distinguishes numericPairs b7756) = true := by
  rw [show mixedCheck b7756 = true from (numericMixedCheck_eq b7756).symm.trans (by decide +kernel : numericMixedCheck b7756 = true), Bool.true_or]

private theorem pass7756 : (mixedCheck b7756 || distinguishes numericPairs b7756 || distinguishes area38Feature b7756) = true := by
  rw [baseline7756, Bool.true_or]

def b7757 : Bucket := ([5269, 406, 1520], [[8, 7, 6, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7757 : b7757.2.all (fun w => decide (numericShortKey w = b7757.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7757 : (mixedCheck b7757 || distinguishes numericPairs b7757) = true := by
  rw [show mixedCheck b7757 = true from (numericMixedCheck_eq b7757).symm.trans (by decide +kernel : numericMixedCheck b7757 = true), Bool.true_or]

private theorem pass7757 : (mixedCheck b7757 || distinguishes numericPairs b7757 || distinguishes area38Feature b7757) = true := by
  rw [baseline7757, Bool.true_or]

def b7758 : Bucket := ([5270, 399, 1528], [[8, 7, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs7758 : b7758.2.all (fun w => decide (numericShortKey w = b7758.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7758 : (mixedCheck b7758 || distinguishes numericPairs b7758) = true := by
  rw [show mixedCheck b7758 = true from (numericMixedCheck_eq b7758).symm.trans (by decide +kernel : numericMixedCheck b7758 = true), Bool.true_or]

private theorem pass7758 : (mixedCheck b7758 || distinguishes numericPairs b7758 || distinguishes area38Feature b7758) = true := by
  rw [baseline7758, Bool.true_or]

def b7759 : Bucket := ([5270, 422, 1680], [[13, 4, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1], [13, 9, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7759 : b7759.2.all (fun w => decide (numericShortKey w = b7759.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7759 : (mixedCheck b7759 || distinguishes numericPairs b7759) = true := by
  rw [show mixedCheck b7759 = true from (numericMixedCheck_eq b7759).symm.trans (by decide +kernel : numericMixedCheck b7759 = true), Bool.true_or]

private theorem pass7759 : (mixedCheck b7759 || distinguishes numericPairs b7759 || distinguishes area38Feature b7759) = true := by
  rw [baseline7759, Bool.true_or]

def b7760 : Bucket := ([5271, 405, 1543], [[10, 7, 5, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs7760 : b7760.2.all (fun w => decide (numericShortKey w = b7760.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7760 : (mixedCheck b7760 || distinguishes numericPairs b7760) = true := by
  rw [show mixedCheck b7760 = true from (numericMixedCheck_eq b7760).symm.trans (by decide +kernel : numericMixedCheck b7760 = true), Bool.true_or]

private theorem pass7760 : (mixedCheck b7760 || distinguishes numericPairs b7760 || distinguishes area38Feature b7760) = true := by
  rw [baseline7760, Bool.true_or]

def b7761 : Bucket := ([5271, 418, 1679], [[11, 4, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7761 : b7761.2.all (fun w => decide (numericShortKey w = b7761.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7761 : (mixedCheck b7761 || distinguishes numericPairs b7761) = true := by
  rw [show mixedCheck b7761 = true from (numericMixedCheck_eq b7761).symm.trans (by decide +kernel : numericMixedCheck b7761 = true), Bool.true_or]

private theorem pass7761 : (mixedCheck b7761 || distinguishes numericPairs b7761 || distinguishes area38Feature b7761) = true := by
  rw [baseline7761, Bool.true_or]

def b7762 : Bucket := ([5271, 420, 1672], [[11, 5, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7762 : b7762.2.all (fun w => decide (numericShortKey w = b7762.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7762 : (mixedCheck b7762 || distinguishes numericPairs b7762) = true := by
  rw [show mixedCheck b7762 = true from (numericMixedCheck_eq b7762).symm.trans (by decide +kernel : numericMixedCheck b7762 = true), Bool.true_or]

private theorem pass7762 : (mixedCheck b7762 || distinguishes numericPairs b7762 || distinguishes area38Feature b7762) = true := by
  rw [baseline7762, Bool.true_or]

def b7763 : Bucket := ([5271, 430, 1735], [[14, 4, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1], [14, 6, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7763 : b7763.2.all (fun w => decide (numericShortKey w = b7763.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7763 : (mixedCheck b7763 || distinguishes numericPairs b7763) = true := by
  rw [show mixedCheck b7763 = true from (numericMixedCheck_eq b7763).symm.trans (by decide +kernel : numericMixedCheck b7763 = true), Bool.true_or]

private theorem pass7763 : (mixedCheck b7763 || distinguishes numericPairs b7763 || distinguishes area38Feature b7763) = true := by
  rw [baseline7763, Bool.true_or]

def b7764 : Bucket := ([5273, 386, 1411], [[8, 8, 4, 3, 3, 3, 3, 3, 2, 1]])

private theorem hs7764 : b7764.2.all (fun w => decide (numericShortKey w = b7764.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7764 : (mixedCheck b7764 || distinguishes numericPairs b7764) = true := by
  rw [show mixedCheck b7764 = true from (numericMixedCheck_eq b7764).symm.trans (by decide +kernel : numericMixedCheck b7764 = true), Bool.true_or]

private theorem pass7764 : (mixedCheck b7764 || distinguishes numericPairs b7764 || distinguishes area38Feature b7764) = true := by
  rw [baseline7764, Bool.true_or]

def b7765 : Bucket := ([5274, 403, 1536], [[10, 8, 7, 2, 2, 2, 2, 2, 2, 1], [10, 9, 3, 3, 3, 3, 3, 2, 1, 1]])

private theorem hs7765 : b7765.2.all (fun w => decide (numericShortKey w = b7765.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7765 : (mixedCheck b7765 || distinguishes numericPairs b7765) = true := by
  rw [show mixedCheck b7765 = true from (numericMixedCheck_eq b7765).symm.trans (by decide +kernel : numericMixedCheck b7765 = true), Bool.true_or]

private theorem pass7765 : (mixedCheck b7765 || distinguishes numericPairs b7765 || distinguishes area38Feature b7765) = true := by
  rw [baseline7765, Bool.true_or]

def b7766 : Bucket := ([5274, 406, 1559], [[9, 7, 7, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs7766 : b7766.2.all (fun w => decide (numericShortKey w = b7766.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7766 : (mixedCheck b7766 || distinguishes numericPairs b7766) = true := by
  rw [show mixedCheck b7766 = true from (numericMixedCheck_eq b7766).symm.trans (by decide +kernel : numericMixedCheck b7766 = true), Bool.true_or]

private theorem pass7766 : (mixedCheck b7766 || distinguishes numericPairs b7766 || distinguishes area38Feature b7766) = true := by
  rw [baseline7766, Bool.true_or]

def b7767 : Bucket := ([5275, 383, 1386], [[7, 7, 7, 5, 3, 2, 2, 2, 2, 1]])

private theorem hs7767 : b7767.2.all (fun w => decide (numericShortKey w = b7767.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7767 : (mixedCheck b7767 || distinguishes numericPairs b7767) = true := by
  rw [show mixedCheck b7767 = true from (numericMixedCheck_eq b7767).symm.trans (by decide +kernel : numericMixedCheck b7767 = true), Bool.true_or]

private theorem pass7767 : (mixedCheck b7767 || distinguishes numericPairs b7767 || distinguishes area38Feature b7767) = true := by
  rw [baseline7767, Bool.true_or]

def b7768 : Bucket := ([5275, 396, 1510], [[7, 5, 4, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7768 : b7768.2.all (fun w => decide (numericShortKey w = b7768.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7768 : (mixedCheck b7768 || distinguishes numericPairs b7768) = true := by
  rw [show mixedCheck b7768 = true from (numericMixedCheck_eq b7768).symm.trans (by decide +kernel : numericMixedCheck b7768 = true), Bool.true_or]

private theorem pass7768 : (mixedCheck b7768 || distinguishes numericPairs b7768 || distinguishes area38Feature b7768) = true := by
  rw [baseline7768, Bool.true_or]

def b7769 : Bucket := ([5275, 417, 1662], [[12, 4, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs7769 : b7769.2.all (fun w => decide (numericShortKey w = b7769.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7769 : (mixedCheck b7769 || distinguishes numericPairs b7769) = true := by
  rw [show mixedCheck b7769 = true from (numericMixedCheck_eq b7769).symm.trans (by decide +kernel : numericMixedCheck b7769 = true), Bool.true_or]

private theorem pass7769 : (mixedCheck b7769 || distinguishes numericPairs b7769 || distinguishes area38Feature b7769) = true := by
  rw [baseline7769, Bool.true_or]

def b7770 : Bucket := ([5276, 405, 1547], [[9, 9, 3, 3, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs7770 : b7770.2.all (fun w => decide (numericShortKey w = b7770.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7770 : (mixedCheck b7770 || distinguishes numericPairs b7770) = true := by
  rw [show mixedCheck b7770 = true from (numericMixedCheck_eq b7770).symm.trans (by decide +kernel : numericMixedCheck b7770 = true), Bool.true_or]

private theorem pass7770 : (mixedCheck b7770 || distinguishes numericPairs b7770 || distinguishes area38Feature b7770) = true := by
  rw [baseline7770, Bool.true_or]

def b7771 : Bucket := ([5276, 429, 1733], [[13, 4, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7771 : b7771.2.all (fun w => decide (numericShortKey w = b7771.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7771 : (mixedCheck b7771 || distinguishes numericPairs b7771) = true := by
  rw [show mixedCheck b7771 = true from (numericMixedCheck_eq b7771).symm.trans (by decide +kernel : numericMixedCheck b7771 = true), Bool.true_or]

private theorem pass7771 : (mixedCheck b7771 || distinguishes numericPairs b7771 || distinguishes area38Feature b7771) = true := by
  rw [baseline7771, Bool.true_or]

def b7772 : Bucket := ([5277, 390, 1445], [[6, 5, 5, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7772 : b7772.2.all (fun w => decide (numericShortKey w = b7772.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7772 : (mixedCheck b7772 || distinguishes numericPairs b7772) = true := by
  rw [show mixedCheck b7772 = true from (numericMixedCheck_eq b7772).symm.trans (by decide +kernel : numericMixedCheck b7772 = true), Bool.true_or]

private theorem pass7772 : (mixedCheck b7772 || distinguishes numericPairs b7772 || distinguishes area38Feature b7772) = true := by
  rw [baseline7772, Bool.true_or]

def b7773 : Bucket := ([5277, 414, 1643], [[10, 6, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs7773 : b7773.2.all (fun w => decide (numericShortKey w = b7773.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7773 : (mixedCheck b7773 || distinguishes numericPairs b7773) = true := by
  rw [show mixedCheck b7773 = true from (numericMixedCheck_eq b7773).symm.trans (by decide +kernel : numericMixedCheck b7773 = true), Bool.true_or]

private theorem pass7773 : (mixedCheck b7773 || distinguishes numericPairs b7773 || distinguishes area38Feature b7773) = true := by
  rw [baseline7773, Bool.true_or]

def b7774 : Bucket := ([5278, 375, 1384], [[9, 5, 5, 5, 5, 3, 3, 2, 1], [9, 8, 7, 5, 5, 1, 1, 1, 1]])

private theorem hs7774 : b7774.2.all (fun w => decide (numericShortKey w = b7774.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7774 : (mixedCheck b7774 || distinguishes numericPairs b7774) = true := by
  rw [show mixedCheck b7774 = true from (numericMixedCheck_eq b7774).symm.trans (by decide +kernel : numericMixedCheck b7774 = true), Bool.true_or]

private theorem pass7774 : (mixedCheck b7774 || distinguishes numericPairs b7774 || distinguishes area38Feature b7774) = true := by
  rw [baseline7774, Bool.true_or]

def b7775 : Bucket := ([5278, 384, 1388], [[7, 7, 6, 5, 3, 2, 2, 2, 2, 2]])

private theorem hs7775 : b7775.2.all (fun w => decide (numericShortKey w = b7775.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7775 : (mixedCheck b7775 || distinguishes numericPairs b7775) = true := by
  rw [show mixedCheck b7775 = true from (numericMixedCheck_eq b7775).symm.trans (by decide +kernel : numericMixedCheck b7775 = true), Bool.true_or]

private theorem pass7775 : (mixedCheck b7775 || distinguishes numericPairs b7775 || distinguishes area38Feature b7775) = true := by
  rw [baseline7775, Bool.true_or]

def b7776 : Bucket := ([5278, 385, 1424], [[7, 5, 5, 5, 5, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs7776 : b7776.2.all (fun w => decide (numericShortKey w = b7776.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7776 : (mixedCheck b7776 || distinguishes numericPairs b7776) = true := by
  rw [show mixedCheck b7776 = true from (numericMixedCheck_eq b7776).symm.trans (by decide +kernel : numericMixedCheck b7776 = true), Bool.true_or]

private theorem pass7776 : (mixedCheck b7776 || distinguishes numericPairs b7776 || distinguishes area38Feature b7776) = true := by
  rw [baseline7776, Bool.true_or]

def b7777 : Bucket := ([5278, 408, 1589], [[9, 6, 6, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs7777 : b7777.2.all (fun w => decide (numericShortKey w = b7777.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7777 : (mixedCheck b7777 || distinguishes numericPairs b7777) = true := by
  rw [show mixedCheck b7777 = true from (numericMixedCheck_eq b7777).symm.trans (by decide +kernel : numericMixedCheck b7777 = true), Bool.true_or]

private theorem pass7777 : (mixedCheck b7777 || distinguishes numericPairs b7777 || distinguishes area38Feature b7777) = true := by
  rw [baseline7777, Bool.true_or]

def b7778 : Bucket := ([5278, 410, 1607], [[8, 6, 5, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7778 : b7778.2.all (fun w => decide (numericShortKey w = b7778.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7778 : (mixedCheck b7778 || distinguishes numericPairs b7778) = true := by
  rw [show mixedCheck b7778 = true from (numericMixedCheck_eq b7778).symm.trans (by decide +kernel : numericMixedCheck b7778 = true), Bool.true_or]

private theorem pass7778 : (mixedCheck b7778 || distinguishes numericPairs b7778 || distinguishes area38Feature b7778) = true := by
  rw [baseline7778, Bool.true_or]

def b7779 : Bucket := ([5279, 370, 1327], [[7, 7, 6, 5, 4, 4, 2, 2, 1]])

private theorem hs7779 : b7779.2.all (fun w => decide (numericShortKey w = b7779.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7779 : (mixedCheck b7779 || distinguishes numericPairs b7779) = true := by
  rw [show mixedCheck b7779 = true from (numericMixedCheck_eq b7779).symm.trans (by decide +kernel : numericMixedCheck b7779 = true), Bool.true_or]

private theorem pass7779 : (mixedCheck b7779 || distinguishes numericPairs b7779 || distinguishes area38Feature b7779) = true := by
  rw [baseline7779, Bool.true_or]

def b7780 : Bucket := ([5279, 391, 1436], [[8, 7, 4, 3, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs7780 : b7780.2.all (fun w => decide (numericShortKey w = b7780.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7780 : (mixedCheck b7780 || distinguishes numericPairs b7780) = true := by
  rw [show mixedCheck b7780 = true from (numericMixedCheck_eq b7780).symm.trans (by decide +kernel : numericMixedCheck b7780 = true), Bool.true_or]

private theorem pass7780 : (mixedCheck b7780 || distinguishes numericPairs b7780 || distinguishes area38Feature b7780) = true := by
  rw [baseline7780, Bool.true_or]

def b7781 : Bucket := ([5279, 402, 1511], [[7, 5, 5, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7781 : b7781.2.all (fun w => decide (numericShortKey w = b7781.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7781 : (mixedCheck b7781 || distinguishes numericPairs b7781) = true := by
  rw [show mixedCheck b7781 = true from (numericMixedCheck_eq b7781).symm.trans (by decide +kernel : numericMixedCheck b7781 = true), Bool.true_or]

private theorem pass7781 : (mixedCheck b7781 || distinguishes numericPairs b7781 || distinguishes area38Feature b7781) = true := by
  rw [baseline7781, Bool.true_or]

def b7782 : Bucket := ([5279, 412, 1621], [[11, 10, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7782 : b7782.2.all (fun w => decide (numericShortKey w = b7782.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7782 : (mixedCheck b7782 || distinguishes numericPairs b7782) = true := by
  rw [show mixedCheck b7782 = true from (numericMixedCheck_eq b7782).symm.trans (by decide +kernel : numericMixedCheck b7782 = true), Bool.true_or]

private theorem pass7782 : (mixedCheck b7782 || distinguishes numericPairs b7782 || distinguishes area38Feature b7782) = true := by
  rw [baseline7782, Bool.true_or]

def b7783 : Bucket := ([5279, 414, 1592], [[9, 6, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7783 : b7783.2.all (fun w => decide (numericShortKey w = b7783.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7783 : (mixedCheck b7783 || distinguishes numericPairs b7783) = true := by
  rw [show mixedCheck b7783 = true from (numericMixedCheck_eq b7783).symm.trans (by decide +kernel : numericMixedCheck b7783 = true), Bool.true_or]

private theorem pass7783 : (mixedCheck b7783 || distinguishes numericPairs b7783 || distinguishes area38Feature b7783) = true := by
  rw [baseline7783, Bool.true_or]

def b7784 : Bucket := ([5280, 421, 1662], [[10, 7, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7784 : b7784.2.all (fun w => decide (numericShortKey w = b7784.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7784 : (mixedCheck b7784 || distinguishes numericPairs b7784) = true := by
  rw [show mixedCheck b7784 = true from (numericMixedCheck_eq b7784).symm.trans (by decide +kernel : numericMixedCheck b7784 = true), Bool.true_or]

private theorem pass7784 : (mixedCheck b7784 || distinguishes numericPairs b7784 || distinguishes area38Feature b7784) = true := by
  rw [baseline7784, Bool.true_or]

def b7785 : Bucket := ([5281, 372, 1362], [[8, 6, 6, 6, 4, 4, 1, 1, 1, 1]])

private theorem hs7785 : b7785.2.all (fun w => decide (numericShortKey w = b7785.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7785 : (mixedCheck b7785 || distinguishes numericPairs b7785) = true := by
  rw [show mixedCheck b7785 = true from (numericMixedCheck_eq b7785).symm.trans (by decide +kernel : numericMixedCheck b7785 = true), Bool.true_or]

private theorem pass7785 : (mixedCheck b7785 || distinguishes numericPairs b7785 || distinguishes area38Feature b7785) = true := by
  rw [baseline7785, Bool.true_or]

def b7786 : Bucket := ([5281, 410, 1602], [[11, 10, 6, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7786 : b7786.2.all (fun w => decide (numericShortKey w = b7786.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7786 : (mixedCheck b7786 || distinguishes numericPairs b7786) = true := by
  rw [show mixedCheck b7786 = true from (numericMixedCheck_eq b7786).symm.trans (by decide +kernel : numericMixedCheck b7786 = true), Bool.true_or]

private theorem pass7786 : (mixedCheck b7786 || distinguishes numericPairs b7786 || distinguishes area38Feature b7786) = true := by
  rw [baseline7786, Bool.true_or]

def b7787 : Bucket := ([5283, 393, 1519], [[8, 5, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs7787 : b7787.2.all (fun w => decide (numericShortKey w = b7787.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7787 : (mixedCheck b7787 || distinguishes numericPairs b7787) = true := by
  rw [show mixedCheck b7787 = true from (numericMixedCheck_eq b7787).symm.trans (by decide +kernel : numericMixedCheck b7787 = true), Bool.true_or]

private theorem pass7787 : (mixedCheck b7787 || distinguishes numericPairs b7787 || distinguishes area38Feature b7787) = true := by
  rw [baseline7787, Bool.true_or]

def b7788 : Bucket := ([5283, 398, 1518], [[7, 5, 5, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs7788 : b7788.2.all (fun w => decide (numericShortKey w = b7788.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7788 : (mixedCheck b7788 || distinguishes numericPairs b7788) = true := by
  rw [show mixedCheck b7788 = true from (numericMixedCheck_eq b7788).symm.trans (by decide +kernel : numericMixedCheck b7788 = true), Bool.true_or]

private theorem pass7788 : (mixedCheck b7788 || distinguishes numericPairs b7788 || distinguishes area38Feature b7788) = true := by
  rw [baseline7788, Bool.true_or]

def b7789 : Bucket := ([5283, 420, 1649], [[12, 10, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7789 : b7789.2.all (fun w => decide (numericShortKey w = b7789.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7789 : (mixedCheck b7789 || distinguishes numericPairs b7789) = true := by
  rw [show mixedCheck b7789 = true from (numericMixedCheck_eq b7789).symm.trans (by decide +kernel : numericMixedCheck b7789 = true), Bool.true_or]

private theorem pass7789 : (mixedCheck b7789 || distinguishes numericPairs b7789 || distinguishes area38Feature b7789) = true := by
  rw [baseline7789, Bool.true_or]

def b7790 : Bucket := ([5284, 382, 1400], [[7, 7, 7, 6, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs7790 : b7790.2.all (fun w => decide (numericShortKey w = b7790.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7790 : (mixedCheck b7790 || distinguishes numericPairs b7790) = true := by
  rw [show mixedCheck b7790 = true from (numericMixedCheck_eq b7790).symm.trans (by decide +kernel : numericMixedCheck b7790 = true), Bool.true_or]

private theorem pass7790 : (mixedCheck b7790 || distinguishes numericPairs b7790 || distinguishes area38Feature b7790) = true := by
  rw [baseline7790, Bool.true_or]

def b7791 : Bucket := ([5284, 389, 1450], [[6, 6, 6, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs7791 : b7791.2.all (fun w => decide (numericShortKey w = b7791.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7791 : (mixedCheck b7791 || distinguishes numericPairs b7791) = true := by
  rw [show mixedCheck b7791 = true from (numericMixedCheck_eq b7791).symm.trans (by decide +kernel : numericMixedCheck b7791 = true), Bool.true_or]

private theorem pass7791 : (mixedCheck b7791 || distinguishes numericPairs b7791 || distinguishes area38Feature b7791) = true := by
  rw [baseline7791, Bool.true_or]

def b7792 : Bucket := ([5286, 371, 1362], [[8, 5, 5, 5, 5, 4, 2, 2, 1, 1]])

private theorem hs7792 : b7792.2.all (fun w => decide (numericShortKey w = b7792.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7792 : (mixedCheck b7792 || distinguishes numericPairs b7792) = true := by
  rw [show mixedCheck b7792 = true from (numericMixedCheck_eq b7792).symm.trans (by decide +kernel : numericMixedCheck b7792 = true), Bool.true_or]

private theorem pass7792 : (mixedCheck b7792 || distinguishes numericPairs b7792 || distinguishes area38Feature b7792) = true := by
  rw [baseline7792, Bool.true_or]

def b7793 : Bucket := ([5286, 374, 1357], [[7, 5, 5, 5, 5, 3, 2, 2, 2, 1, 1]])

private theorem hs7793 : b7793.2.all (fun w => decide (numericShortKey w = b7793.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7793 : (mixedCheck b7793 || distinguishes numericPairs b7793) = true := by
  rw [show mixedCheck b7793 = true from (numericMixedCheck_eq b7793).symm.trans (by decide +kernel : numericMixedCheck b7793 = true), Bool.true_or]

private theorem pass7793 : (mixedCheck b7793 || distinguishes numericPairs b7793 || distinguishes area38Feature b7793) = true := by
  rw [baseline7793, Bool.true_or]

def b7794 : Bucket := ([5286, 396, 1537], [[8, 5, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs7794 : b7794.2.all (fun w => decide (numericShortKey w = b7794.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7794 : (mixedCheck b7794 || distinguishes numericPairs b7794) = true := by
  rw [show mixedCheck b7794 = true from (numericMixedCheck_eq b7794).symm.trans (by decide +kernel : numericMixedCheck b7794 = true), Bool.true_or]

private theorem pass7794 : (mixedCheck b7794 || distinguishes numericPairs b7794 || distinguishes area38Feature b7794) = true := by
  rw [baseline7794, Bool.true_or]

def b7795 : Bucket := ([5286, 401, 1530], [[7, 5, 5, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7795 : b7795.2.all (fun w => decide (numericShortKey w = b7795.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7795 : (mixedCheck b7795 || distinguishes numericPairs b7795) = true := by
  rw [show mixedCheck b7795 = true from (numericMixedCheck_eq b7795).symm.trans (by decide +kernel : numericMixedCheck b7795 = true), Bool.true_or]

private theorem pass7795 : (mixedCheck b7795 || distinguishes numericPairs b7795 || distinguishes area38Feature b7795) = true := by
  rw [baseline7795, Bool.true_or]

def b7796 : Bucket := ([5287, 383, 1413], [[7, 5, 5, 5, 5, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs7796 : b7796.2.all (fun w => decide (numericShortKey w = b7796.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7796 : (mixedCheck b7796 || distinguishes numericPairs b7796) = true := by
  rw [show mixedCheck b7796 = true from (numericMixedCheck_eq b7796).symm.trans (by decide +kernel : numericMixedCheck b7796 = true), Bool.true_or]

private theorem pass7796 : (mixedCheck b7796 || distinguishes numericPairs b7796 || distinguishes area38Feature b7796) = true := by
  rw [baseline7796, Bool.true_or]

def b7797 : Bucket := ([5287, 386, 1437], [[6, 5, 4, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs7797 : b7797.2.all (fun w => decide (numericShortKey w = b7797.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7797 : (mixedCheck b7797 || distinguishes numericPairs b7797) = true := by
  rw [show mixedCheck b7797 = true from (numericMixedCheck_eq b7797).symm.trans (by decide +kernel : numericMixedCheck b7797 = true), Bool.true_or]

private theorem pass7797 : (mixedCheck b7797 || distinguishes numericPairs b7797 || distinguishes area38Feature b7797) = true := by
  rw [baseline7797, Bool.true_or]

def b7798 : Bucket := ([5287, 389, 1444], [[8, 6, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs7798 : b7798.2.all (fun w => decide (numericShortKey w = b7798.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7798 : (mixedCheck b7798 || distinguishes numericPairs b7798) = true := by
  rw [show mixedCheck b7798 = true from (numericMixedCheck_eq b7798).symm.trans (by decide +kernel : numericMixedCheck b7798 = true), Bool.true_or]

private theorem pass7798 : (mixedCheck b7798 || distinguishes numericPairs b7798 || distinguishes area38Feature b7798) = true := by
  rw [baseline7798, Bool.true_or]

def b7799 : Bucket := ([5287, 399, 1556], [[8, 4, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7799 : b7799.2.all (fun w => decide (numericShortKey w = b7799.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7799 : (mixedCheck b7799 || distinguishes numericPairs b7799) = true := by
  rw [show mixedCheck b7799 = true from (numericMixedCheck_eq b7799).symm.trans (by decide +kernel : numericMixedCheck b7799 = true), Bool.true_or]

private theorem pass7799 : (mixedCheck b7799 || distinguishes numericPairs b7799 || distinguishes area38Feature b7799) = true := by
  rw [baseline7799, Bool.true_or]

def b7800 : Bucket := ([5287, 400, 1565], [[8, 4, 4, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs7800 : b7800.2.all (fun w => decide (numericShortKey w = b7800.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7800 : (mixedCheck b7800 || distinguishes numericPairs b7800) = true := by
  rw [show mixedCheck b7800 = true from (numericMixedCheck_eq b7800).symm.trans (by decide +kernel : numericMixedCheck b7800 = true), Bool.true_or]

private theorem pass7800 : (mixedCheck b7800 || distinguishes numericPairs b7800 || distinguishes area38Feature b7800) = true := by
  rw [baseline7800, Bool.true_or]

def b7801 : Bucket := ([5288, 402, 1572], [[9, 5, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs7801 : b7801.2.all (fun w => decide (numericShortKey w = b7801.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7801 : (mixedCheck b7801 || distinguishes numericPairs b7801) = true := by
  rw [show mixedCheck b7801 = true from (numericMixedCheck_eq b7801).symm.trans (by decide +kernel : numericMixedCheck b7801 = true), Bool.true_or]

private theorem pass7801 : (mixedCheck b7801 || distinguishes numericPairs b7801 || distinguishes area38Feature b7801) = true := by
  rw [baseline7801, Bool.true_or]

def b7802 : Bucket := ([5290, 367, 1341], [[8, 5, 5, 4, 4, 4, 4, 2, 1, 1]])

private theorem hs7802 : b7802.2.all (fun w => decide (numericShortKey w = b7802.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7802 : (mixedCheck b7802 || distinguishes numericPairs b7802) = true := by
  rw [show mixedCheck b7802 = true from (numericMixedCheck_eq b7802).symm.trans (by decide +kernel : numericMixedCheck b7802 = true), Bool.true_or]

private theorem pass7802 : (mixedCheck b7802 || distinguishes numericPairs b7802 || distinguishes area38Feature b7802) = true := by
  rw [baseline7802, Bool.true_or]

def b7803 : Bucket := ([5290, 376, 1385], [[9, 5, 5, 5, 4, 3, 3, 3, 1], [9, 8, 8, 5, 4, 1, 1, 1, 1]])

private theorem hs7803 : b7803.2.all (fun w => decide (numericShortKey w = b7803.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7803 : (mixedCheck b7803 || distinguishes numericPairs b7803) = true := by
  rw [show mixedCheck b7803 = true from (numericMixedCheck_eq b7803).symm.trans (by decide +kernel : numericMixedCheck b7803 = true), Bool.true_or]

private theorem pass7803 : (mixedCheck b7803 || distinguishes numericPairs b7803 || distinguishes area38Feature b7803) = true := by
  rw [baseline7803, Bool.true_or]

def b7804 : Bucket := ([5290, 378, 1418], [[9, 5, 4, 4, 4, 4, 4, 1, 1, 1, 1]])

private theorem hs7804 : b7804.2.all (fun w => decide (numericShortKey w = b7804.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7804 : (mixedCheck b7804 || distinguishes numericPairs b7804) = true := by
  rw [show mixedCheck b7804 = true from (numericMixedCheck_eq b7804).symm.trans (by decide +kernel : numericMixedCheck b7804 = true), Bool.true_or]

private theorem pass7804 : (mixedCheck b7804 || distinguishes numericPairs b7804 || distinguishes area38Feature b7804) = true := by
  rw [baseline7804, Bool.true_or]

def b7805 : Bucket := ([5290, 417, 1650], [[9, 7, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7805 : b7805.2.all (fun w => decide (numericShortKey w = b7805.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7805 : (mixedCheck b7805 || distinguishes numericPairs b7805) = true := by
  rw [show mixedCheck b7805 = true from (numericMixedCheck_eq b7805).symm.trans (by decide +kernel : numericMixedCheck b7805 = true), Bool.true_or]

private theorem pass7805 : (mixedCheck b7805 || distinguishes numericPairs b7805 || distinguishes area38Feature b7805) = true := by
  rw [baseline7805, Bool.true_or]

def b7806 : Bucket := ([5290, 418, 1688], [[10, 4, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7806 : b7806.2.all (fun w => decide (numericShortKey w = b7806.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7806 : (mixedCheck b7806 || distinguishes numericPairs b7806) = true := by
  rw [show mixedCheck b7806 = true from (numericMixedCheck_eq b7806).symm.trans (by decide +kernel : numericMixedCheck b7806 = true), Bool.true_or]

private theorem pass7806 : (mixedCheck b7806 || distinguishes numericPairs b7806 || distinguishes area38Feature b7806) = true := by
  rw [baseline7806, Bool.true_or]

def b7807 : Bucket := ([5290, 426, 1720], [[12, 8, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7807 : b7807.2.all (fun w => decide (numericShortKey w = b7807.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7807 : (mixedCheck b7807 || distinguishes numericPairs b7807) = true := by
  rw [show mixedCheck b7807 = true from (numericMixedCheck_eq b7807).symm.trans (by decide +kernel : numericMixedCheck b7807 = true), Bool.true_or]

private theorem pass7807 : (mixedCheck b7807 || distinguishes numericPairs b7807 || distinguishes area38Feature b7807) = true := by
  rw [baseline7807, Bool.true_or]

def chunk60 : List Bucket := [b7680, b7681, b7682, b7683, b7684, b7685, b7686, b7687, b7688, b7689, b7690, b7691, b7692, b7693, b7694, b7695, b7696, b7697, b7698, b7699, b7700, b7701, b7702, b7703, b7704, b7705, b7706, b7707, b7708, b7709, b7710, b7711, b7712, b7713, b7714, b7715, b7716, b7717, b7718, b7719, b7720, b7721, b7722, b7723, b7724, b7725, b7726, b7727, b7728, b7729, b7730, b7731, b7732, b7733, b7734, b7735, b7736, b7737, b7738, b7739, b7740, b7741, b7742, b7743, b7744, b7745, b7746, b7747, b7748, b7749, b7750, b7751, b7752, b7753, b7754, b7755, b7756, b7757, b7758, b7759, b7760, b7761, b7762, b7763, b7764, b7765, b7766, b7767, b7768, b7769, b7770, b7771, b7772, b7773, b7774, b7775, b7776, b7777, b7778, b7779, b7780, b7781, b7782, b7783, b7784, b7785, b7786, b7787, b7788, b7789, b7790, b7791, b7792, b7793, b7794, b7795, b7796, b7797, b7798, b7799, b7800, b7801, b7802, b7803, b7804, b7805, b7806, b7807]

theorem chunk60_checks : chunk60.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes area38Feature g) = true := by
  simp only [chunk60, List.all_cons, List.all_nil, Bool.true_and, pass7680, pass7681, pass7682, pass7683, pass7684, pass7685, pass7686, pass7687, pass7688, pass7689, pass7690, pass7691, pass7692, pass7693, pass7694, pass7695, pass7696, pass7697, pass7698, pass7699, pass7700, pass7701, pass7702, pass7703, pass7704, pass7705, pass7706, pass7707, pass7708, pass7709, pass7710, pass7711, pass7712, pass7713, pass7714, pass7715, pass7716, pass7717, pass7718, pass7719, pass7720, pass7721, pass7722, pass7723, pass7724, pass7725, pass7726, pass7727, pass7728, pass7729, pass7730, pass7731, pass7732, pass7733, pass7734, pass7735, pass7736, pass7737, pass7738, pass7739, pass7740, pass7741, pass7742, pass7743, pass7744, pass7745, pass7746, pass7747, pass7748, pass7749, pass7750, pass7751, pass7752, pass7753, pass7754, pass7755, pass7756, pass7757, pass7758, pass7759, pass7760, pass7761, pass7762, pass7763, pass7764, pass7765, pass7766, pass7767, pass7768, pass7769, pass7770, pass7771, pass7772, pass7773, pass7774, pass7775, pass7776, pass7777, pass7778, pass7779, pass7780, pass7781, pass7782, pass7783, pass7784, pass7785, pass7786, pass7787, pass7788, pass7789, pass7790, pass7791, pass7792, pass7793, pass7794, pass7795, pass7796, pass7797, pass7798, pass7799, pass7800, pass7801, pass7802, pass7803, pass7804, pass7805, pass7806, pass7807]

theorem chunk60_keys : chunk60.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk60, List.all_cons, List.all_nil, Bool.true_and, hs7680, hs7681, hs7682, hs7683, hs7684, hs7685, hs7686, hs7687, hs7688, hs7689, hs7690, hs7691, hs7692, hs7693, hs7694, hs7695, hs7696, hs7697, hs7698, hs7699, hs7700, hs7701, hs7702, hs7703, hs7704, hs7705, hs7706, hs7707, hs7708, hs7709, hs7710, hs7711, hs7712, hs7713, hs7714, hs7715, hs7716, hs7717, hs7718, hs7719, hs7720, hs7721, hs7722, hs7723, hs7724, hs7725, hs7726, hs7727, hs7728, hs7729, hs7730, hs7731, hs7732, hs7733, hs7734, hs7735, hs7736, hs7737, hs7738, hs7739, hs7740, hs7741, hs7742, hs7743, hs7744, hs7745, hs7746, hs7747, hs7748, hs7749, hs7750, hs7751, hs7752, hs7753, hs7754, hs7755, hs7756, hs7757, hs7758, hs7759, hs7760, hs7761, hs7762, hs7763, hs7764, hs7765, hs7766, hs7767, hs7768, hs7769, hs7770, hs7771, hs7772, hs7773, hs7774, hs7775, hs7776, hs7777, hs7778, hs7779, hs7780, hs7781, hs7782, hs7783, hs7784, hs7785, hs7786, hs7787, hs7788, hs7789, hs7790, hs7791, hs7792, hs7793, hs7794, hs7795, hs7796, hs7797, hs7798, hs7799, hs7800, hs7801, hs7802, hs7803, hs7804, hs7805, hs7806, hs7807]

end AllDiagrams.NumericCompact38
