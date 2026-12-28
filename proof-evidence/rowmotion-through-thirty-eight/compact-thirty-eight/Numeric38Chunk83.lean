import Area38Feature

import ListCornerPeriodComparison

import MemoKey

namespace AllDiagrams.NumericCompact38

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b10624 : Bucket := ([6614, 392, 1512], [[8, 6, 6, 4, 3, 3, 2, 2, 2, 2]])

private theorem hs10624 : b10624.2.all (fun w => decide (numericShortKey w = b10624.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10624 : (mixedCheck b10624 || distinguishes numericPairs b10624) = true := by
  rw [show mixedCheck b10624 = true from (numericMixedCheck_eq b10624).symm.trans (by decide +kernel : numericMixedCheck b10624 = true), Bool.true_or]

private theorem pass10624 : (mixedCheck b10624 || distinguishes numericPairs b10624 || distinguishes area38Feature b10624) = true := by
  rw [baseline10624, Bool.true_or]

def b10625 : Bucket := ([6614, 408, 1625], [[8, 7, 7, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10625 : b10625.2.all (fun w => decide (numericShortKey w = b10625.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10625 : (mixedCheck b10625 || distinguishes numericPairs b10625) = true := by
  rw [show mixedCheck b10625 = true from (numericMixedCheck_eq b10625).symm.trans (by decide +kernel : numericMixedCheck b10625 = true), Bool.true_or]

private theorem pass10625 : (mixedCheck b10625 || distinguishes numericPairs b10625 || distinguishes area38Feature b10625) = true := by
  rw [baseline10625, Bool.true_or]

def b10626 : Bucket := ([6614, 433, 1848], [[12, 7, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10626 : b10626.2.all (fun w => decide (numericShortKey w = b10626.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10626 : (mixedCheck b10626 || distinguishes numericPairs b10626) = true := by
  rw [show mixedCheck b10626 = true from (numericMixedCheck_eq b10626).symm.trans (by decide +kernel : numericMixedCheck b10626 = true), Bool.true_or]

private theorem pass10626 : (mixedCheck b10626 || distinguishes numericPairs b10626 || distinguishes area38Feature b10626) = true := by
  rw [baseline10626, Bool.true_or]

def b10627 : Bucket := ([6615, 394, 1564], [[9, 6, 6, 6, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs10627 : b10627.2.all (fun w => decide (numericShortKey w = b10627.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10627 : (mixedCheck b10627 || distinguishes numericPairs b10627) = true := by
  rw [show mixedCheck b10627 = true from (numericMixedCheck_eq b10627).symm.trans (by decide +kernel : numericMixedCheck b10627 = true), Bool.true_or]

private theorem pass10627 : (mixedCheck b10627 || distinguishes numericPairs b10627 || distinguishes area38Feature b10627) = true := by
  rw [baseline10627, Bool.true_or]

def b10628 : Bucket := ([6615, 394, 1575], [[9, 6, 4, 4, 4, 4, 3, 1, 1, 1, 1]])

private theorem hs10628 : b10628.2.all (fun w => decide (numericShortKey w = b10628.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10628 : (mixedCheck b10628 || distinguishes numericPairs b10628) = true := by
  rw [show mixedCheck b10628 = true from (numericMixedCheck_eq b10628).symm.trans (by decide +kernel : numericMixedCheck b10628 = true), Bool.true_or]

private theorem pass10628 : (mixedCheck b10628 || distinguishes numericPairs b10628 || distinguishes area38Feature b10628) = true := by
  rw [baseline10628, Bool.true_or]

def b10629 : Bucket := ([6615, 396, 1548], [[9, 8, 8, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs10629 : b10629.2.all (fun w => decide (numericShortKey w = b10629.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10629 : (mixedCheck b10629 || distinguishes numericPairs b10629) = true := by
  rw [show mixedCheck b10629 = true from (numericMixedCheck_eq b10629).symm.trans (by decide +kernel : numericMixedCheck b10629 = true), Bool.true_or]

private theorem pass10629 : (mixedCheck b10629 || distinguishes numericPairs b10629 || distinguishes area38Feature b10629) = true := by
  rw [baseline10629, Bool.true_or]

def b10630 : Bucket := ([6615, 402, 1584], [[9, 9, 5, 3, 3, 3, 3, 1, 1, 1]])

private theorem hs10630 : b10630.2.all (fun w => decide (numericShortKey w = b10630.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10630 : (mixedCheck b10630 || distinguishes numericPairs b10630) = true := by
  rw [show mixedCheck b10630 = true from (numericMixedCheck_eq b10630).symm.trans (by decide +kernel : numericMixedCheck b10630 = true), Bool.true_or]

private theorem pass10630 : (mixedCheck b10630 || distinguishes numericPairs b10630 || distinguishes area38Feature b10630) = true := by
  rw [baseline10630, Bool.true_or]

def b10631 : Bucket := ([6615, 406, 1603], [[9, 9, 5, 4, 2, 2, 2, 2, 2, 1]])

private theorem hs10631 : b10631.2.all (fun w => decide (numericShortKey w = b10631.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10631 : (mixedCheck b10631 || distinguishes numericPairs b10631) = true := by
  rw [show mixedCheck b10631 = true from (numericMixedCheck_eq b10631).symm.trans (by decide +kernel : numericMixedCheck b10631 = true), Bool.true_or]

private theorem pass10631 : (mixedCheck b10631 || distinguishes numericPairs b10631 || distinguishes area38Feature b10631) = true := by
  rw [baseline10631, Bool.true_or]

def b10632 : Bucket := ([6615, 413, 1678], [[9, 9, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs10632 : b10632.2.all (fun w => decide (numericShortKey w = b10632.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10632 : (mixedCheck b10632 || distinguishes numericPairs b10632) = true := by
  rw [show mixedCheck b10632 = true from (numericMixedCheck_eq b10632).symm.trans (by decide +kernel : numericMixedCheck b10632 = true), Bool.true_or]

private theorem pass10632 : (mixedCheck b10632 || distinguishes numericPairs b10632 || distinguishes area38Feature b10632) = true := by
  rw [baseline10632, Bool.true_or]

def b10633 : Bucket := ([6615, 425, 1769], [[11, 6, 6, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10633 : b10633.2.all (fun w => decide (numericShortKey w = b10633.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10633 : (mixedCheck b10633 || distinguishes numericPairs b10633) = true := by
  rw [show mixedCheck b10633 = true from (numericMixedCheck_eq b10633).symm.trans (by decide +kernel : numericMixedCheck b10633 = true), Bool.true_or]

private theorem pass10633 : (mixedCheck b10633 || distinguishes numericPairs b10633 || distinguishes area38Feature b10633) = true := by
  rw [baseline10633, Bool.true_or]

def b10634 : Bucket := ([6615, 426, 1798], [[11, 6, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10634 : b10634.2.all (fun w => decide (numericShortKey w = b10634.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10634 : (mixedCheck b10634 || distinguishes numericPairs b10634) = true := by
  rw [show mixedCheck b10634 = true from (numericMixedCheck_eq b10634).symm.trans (by decide +kernel : numericMixedCheck b10634 = true), Bool.true_or]

private theorem pass10634 : (mixedCheck b10634 || distinguishes numericPairs b10634 || distinguishes area38Feature b10634) = true := by
  rw [baseline10634, Bool.true_or]

def b10635 : Bucket := ([6615, 435, 1827], [[14, 5, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], [14, 6, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10635 : b10635.2.all (fun w => decide (numericShortKey w = b10635.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10635 : (mixedCheck b10635 || distinguishes numericPairs b10635) = true := by
  rw [show mixedCheck b10635 = true from (numericMixedCheck_eq b10635).symm.trans (by decide +kernel : numericMixedCheck b10635 = true), Bool.true_or]

private theorem pass10635 : (mixedCheck b10635 || distinguishes numericPairs b10635 || distinguishes area38Feature b10635) = true := by
  rw [baseline10635, Bool.true_or]

def b10636 : Bucket := ([6618, 390, 1517], [[8, 8, 6, 6, 3, 2, 2, 1, 1, 1]])

private theorem hs10636 : b10636.2.all (fun w => decide (numericShortKey w = b10636.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10636 : (mixedCheck b10636 || distinguishes numericPairs b10636) = true := by
  rw [show mixedCheck b10636 = true from (numericMixedCheck_eq b10636).symm.trans (by decide +kernel : numericMixedCheck b10636 = true), Bool.true_or]

private theorem pass10636 : (mixedCheck b10636 || distinguishes numericPairs b10636 || distinguishes area38Feature b10636) = true := by
  rw [baseline10636, Bool.true_or]

def b10637 : Bucket := ([6618, 392, 1526], [[9, 6, 6, 4, 3, 3, 3, 2, 2], [9, 9, 7, 4, 3, 3, 1, 1, 1]])

private theorem hs10637 : b10637.2.all (fun w => decide (numericShortKey w = b10637.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10637 : (mixedCheck b10637 || distinguishes numericPairs b10637) = true := by
  rw [show mixedCheck b10637 = true from (numericMixedCheck_eq b10637).symm.trans (by decide +kernel : numericMixedCheck b10637 = true), Bool.true_or]

private theorem pass10637 : (mixedCheck b10637 || distinguishes numericPairs b10637 || distinguishes area38Feature b10637) = true := by
  rw [baseline10637, Bool.true_or]

def b10638 : Bucket := ([6618, 403, 1627], [[9, 5, 4, 4, 4, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs10638 : b10638.2.all (fun w => decide (numericShortKey w = b10638.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10638 : (mixedCheck b10638 || distinguishes numericPairs b10638) = true := by
  rw [show mixedCheck b10638 = true from (numericMixedCheck_eq b10638).symm.trans (by decide +kernel : numericMixedCheck b10638 = true), Bool.true_or]

private theorem pass10638 : (mixedCheck b10638 || distinguishes numericPairs b10638 || distinguishes area38Feature b10638) = true := by
  rw [baseline10638, Bool.true_or]

def b10639 : Bucket := ([6619, 394, 1550], [[8, 6, 5, 3, 3, 3, 3, 2, 2, 2, 1]])

private theorem hs10639 : b10639.2.all (fun w => decide (numericShortKey w = b10639.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10639 : (mixedCheck b10639 || distinguishes numericPairs b10639) = true := by
  rw [show mixedCheck b10639 = true from (numericMixedCheck_eq b10639).symm.trans (by decide +kernel : numericMixedCheck b10639 = true), Bool.true_or]

private theorem pass10639 : (mixedCheck b10639 || distinguishes numericPairs b10639 || distinguishes area38Feature b10639) = true := by
  rw [baseline10639, Bool.true_or]

def b10640 : Bucket := ([6619, 404, 1616], [[8, 6, 6, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10640 : b10640.2.all (fun w => decide (numericShortKey w = b10640.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10640 : (mixedCheck b10640 || distinguishes numericPairs b10640) = true := by
  rw [show mixedCheck b10640 = true from (numericMixedCheck_eq b10640).symm.trans (by decide +kernel : numericMixedCheck b10640 = true), Bool.true_or]

private theorem pass10640 : (mixedCheck b10640 || distinguishes numericPairs b10640 || distinguishes area38Feature b10640) = true := by
  rw [baseline10640, Bool.true_or]

def b10641 : Bucket := ([6620, 396, 1577], [[9, 5, 4, 4, 3, 3, 3, 2, 2, 2, 1]])

private theorem hs10641 : b10641.2.all (fun w => decide (numericShortKey w = b10641.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10641 : (mixedCheck b10641 || distinguishes numericPairs b10641) = true := by
  rw [show mixedCheck b10641 = true from (numericMixedCheck_eq b10641).symm.trans (by decide +kernel : numericMixedCheck b10641 = true), Bool.true_or]

private theorem pass10641 : (mixedCheck b10641 || distinguishes numericPairs b10641 || distinguishes area38Feature b10641) = true := by
  rw [baseline10641, Bool.true_or]

def b10642 : Bucket := ([6620, 396, 1584], [[9, 6, 6, 4, 4, 4, 1, 1, 1, 1, 1]])

private theorem hs10642 : b10642.2.all (fun w => decide (numericShortKey w = b10642.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10642 : (mixedCheck b10642 || distinguishes numericPairs b10642) = true := by
  rw [show mixedCheck b10642 = true from (numericMixedCheck_eq b10642).symm.trans (by decide +kernel : numericMixedCheck b10642 = true), Bool.true_or]

private theorem pass10642 : (mixedCheck b10642 || distinguishes numericPairs b10642 || distinguishes area38Feature b10642) = true := by
  rw [baseline10642, Bool.true_or]

def b10643 : Bucket := ([6620, 420, 1712], [[9, 6, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10643 : b10643.2.all (fun w => decide (numericShortKey w = b10643.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10643 : (mixedCheck b10643 || distinguishes numericPairs b10643) = true := by
  rw [show mixedCheck b10643 = true from (numericMixedCheck_eq b10643).symm.trans (by decide +kernel : numericMixedCheck b10643 = true), Bool.true_or]

private theorem pass10643 : (mixedCheck b10643 || distinguishes numericPairs b10643 || distinguishes area38Feature b10643) = true := by
  rw [baseline10643, Bool.true_or]

def b10644 : Bucket := ([6620, 426, 1792], [[11, 7, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs10644 : b10644.2.all (fun w => decide (numericShortKey w = b10644.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10644 : (mixedCheck b10644 || distinguishes numericPairs b10644) = true := by
  rw [show mixedCheck b10644 = true from (numericMixedCheck_eq b10644).symm.trans (by decide +kernel : numericMixedCheck b10644 = true), Bool.true_or]

private theorem pass10644 : (mixedCheck b10644 || distinguishes numericPairs b10644 || distinguishes area38Feature b10644) = true := by
  rw [baseline10644, Bool.true_or]

def b10645 : Bucket := ([6621, 395, 1558], [[9, 6, 4, 4, 3, 3, 3, 2, 2, 2]])

private theorem hs10645 : b10645.2.all (fun w => decide (numericShortKey w = b10645.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10645 : (mixedCheck b10645 || distinguishes numericPairs b10645) = true := by
  rw [show mixedCheck b10645 = true from (numericMixedCheck_eq b10645).symm.trans (by decide +kernel : numericMixedCheck b10645 = true), Bool.true_or]

private theorem pass10645 : (mixedCheck b10645 || distinguishes numericPairs b10645 || distinguishes area38Feature b10645) = true := by
  rw [baseline10645, Bool.true_or]

def b10646 : Bucket := ([6621, 404, 1632], [[9, 5, 4, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs10646 : b10646.2.all (fun w => decide (numericShortKey w = b10646.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10646 : (mixedCheck b10646 || distinguishes numericPairs b10646) = true := by
  rw [show mixedCheck b10646 = true from (numericMixedCheck_eq b10646).symm.trans (by decide +kernel : numericMixedCheck b10646 = true), Bool.true_or]

private theorem pass10646 : (mixedCheck b10646 || distinguishes numericPairs b10646 || distinguishes area38Feature b10646) = true := by
  rw [baseline10646, Bool.true_or]

def b10647 : Bucket := ([6622, 415, 1664], [[9, 7, 7, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10647 : b10647.2.all (fun w => decide (numericShortKey w = b10647.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10647 : (mixedCheck b10647 || distinguishes numericPairs b10647) = true := by
  rw [show mixedCheck b10647 = true from (numericMixedCheck_eq b10647).symm.trans (by decide +kernel : numericMixedCheck b10647 = true), Bool.true_or]

private theorem pass10647 : (mixedCheck b10647 || distinguishes numericPairs b10647 || distinguishes area38Feature b10647) = true := by
  rw [baseline10647, Bool.true_or]

def b10648 : Bucket := ([6622, 425, 1782], [[11, 8, 6, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10648 : b10648.2.all (fun w => decide (numericShortKey w = b10648.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10648 : (mixedCheck b10648 || distinguishes numericPairs b10648) = true := by
  rw [show mixedCheck b10648 = true from (numericMixedCheck_eq b10648).symm.trans (by decide +kernel : numericMixedCheck b10648 = true), Bool.true_or]

private theorem pass10648 : (mixedCheck b10648 || distinguishes numericPairs b10648 || distinguishes area38Feature b10648) = true := by
  rw [baseline10648, Bool.true_or]

def b10649 : Bucket := ([6623, 406, 1617], [[8, 6, 5, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10649 : b10649.2.all (fun w => decide (numericShortKey w = b10649.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10649 : (mixedCheck b10649 || distinguishes numericPairs b10649) = true := by
  rw [show mixedCheck b10649 = true from (numericMixedCheck_eq b10649).symm.trans (by decide +kernel : numericMixedCheck b10649 = true), Bool.true_or]

private theorem pass10649 : (mixedCheck b10649 || distinguishes numericPairs b10649 || distinguishes area38Feature b10649) = true := by
  rw [baseline10649, Bool.true_or]

def b10650 : Bucket := ([6623, 407, 1640], [[9, 6, 4, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs10650 : b10650.2.all (fun w => decide (numericShortKey w = b10650.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10650 : (mixedCheck b10650 || distinguishes numericPairs b10650) = true := by
  rw [show mixedCheck b10650 = true from (numericMixedCheck_eq b10650).symm.trans (by decide +kernel : numericMixedCheck b10650 = true), Bool.true_or]

private theorem pass10650 : (mixedCheck b10650 || distinguishes numericPairs b10650 || distinguishes area38Feature b10650) = true := by
  rw [baseline10650, Bool.true_or]

def b10651 : Bucket := ([6624, 382, 1474], [[8, 6, 6, 5, 4, 4, 2, 1, 1, 1]])

private theorem hs10651 : b10651.2.all (fun w => decide (numericShortKey w = b10651.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10651 : (mixedCheck b10651 || distinguishes numericPairs b10651) = true := by
  rw [show mixedCheck b10651 = true from (numericMixedCheck_eq b10651).symm.trans (by decide +kernel : numericMixedCheck b10651 = true), Bool.true_or]

private theorem pass10651 : (mixedCheck b10651 || distinguishes numericPairs b10651 || distinguishes area38Feature b10651) = true := by
  rw [baseline10651, Bool.true_or]

def b10652 : Bucket := ([6624, 390, 1520], [[7, 7, 5, 4, 4, 3, 3, 2, 1, 1, 1]])

private theorem hs10652 : b10652.2.all (fun w => decide (numericShortKey w = b10652.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10652 : (mixedCheck b10652 || distinguishes numericPairs b10652) = true := by
  rw [show mixedCheck b10652 = true from (numericMixedCheck_eq b10652).symm.trans (by decide +kernel : numericMixedCheck b10652 = true), Bool.true_or]

private theorem pass10652 : (mixedCheck b10652 || distinguishes numericPairs b10652 || distinguishes area38Feature b10652) = true := by
  rw [baseline10652, Bool.true_or]

def b10653 : Bucket := ([6624, 395, 1577], [[10, 6, 4, 4, 4, 4, 3, 1, 1, 1], [10, 7, 7, 6, 2, 2, 1, 1, 1, 1]])

private theorem hs10653 : b10653.2.all (fun w => decide (numericShortKey w = b10653.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10653 : (mixedCheck b10653 || distinguishes numericPairs b10653) = true := by
  rw [show mixedCheck b10653 = true from (numericMixedCheck_eq b10653).symm.trans (by decide +kernel : numericMixedCheck b10653 = true), Bool.true_or]

private theorem pass10653 : (mixedCheck b10653 || distinguishes numericPairs b10653 || distinguishes area38Feature b10653) = true := by
  rw [baseline10653, Bool.true_or]

def b10654 : Bucket := ([6624, 408, 1630], [[8, 6, 6, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10654 : b10654.2.all (fun w => decide (numericShortKey w = b10654.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10654 : (mixedCheck b10654 || distinguishes numericPairs b10654) = true := by
  rw [show mixedCheck b10654 = true from (numericMixedCheck_eq b10654).symm.trans (by decide +kernel : numericMixedCheck b10654 = true), Bool.true_or]

private theorem pass10654 : (mixedCheck b10654 || distinguishes numericPairs b10654 || distinguishes area38Feature b10654) = true := by
  rw [baseline10654, Bool.true_or]

def b10655 : Bucket := ([6625, 393, 1559], [[8, 5, 4, 4, 3, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs10655 : b10655.2.all (fun w => decide (numericShortKey w = b10655.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10655 : (mixedCheck b10655 || distinguishes numericPairs b10655) = true := by
  rw [show mixedCheck b10655 = true from (numericMixedCheck_eq b10655).symm.trans (by decide +kernel : numericMixedCheck b10655 = true), Bool.true_or]

private theorem pass10655 : (mixedCheck b10655 || distinguishes numericPairs b10655 || distinguishes area38Feature b10655) = true := by
  rw [baseline10655, Bool.true_or]

def b10656 : Bucket := ([6625, 413, 1686], [[8, 5, 5, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10656 : b10656.2.all (fun w => decide (numericShortKey w = b10656.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10656 : (mixedCheck b10656 || distinguishes numericPairs b10656) = true := by
  rw [show mixedCheck b10656 = true from (numericMixedCheck_eq b10656).symm.trans (by decide +kernel : numericMixedCheck b10656 = true), Bool.true_or]

private theorem pass10656 : (mixedCheck b10656 || distinguishes numericPairs b10656 || distinguishes area38Feature b10656) = true := by
  rw [baseline10656, Bool.true_or]

def b10657 : Bucket := ([6625, 418, 1694], [[8, 8, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10657 : b10657.2.all (fun w => decide (numericShortKey w = b10657.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10657 : (mixedCheck b10657 || distinguishes numericPairs b10657) = true := by
  rw [show mixedCheck b10657 = true from (numericMixedCheck_eq b10657).symm.trans (by decide +kernel : numericMixedCheck b10657 = true), Bool.true_or]

private theorem pass10657 : (mixedCheck b10657 || distinguishes numericPairs b10657 || distinguishes area38Feature b10657) = true := by
  rw [baseline10657, Bool.true_or]

def b10658 : Bucket := ([6625, 426, 1802], [[11, 5, 5, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10658 : b10658.2.all (fun w => decide (numericShortKey w = b10658.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10658 : (mixedCheck b10658 || distinguishes numericPairs b10658) = true := by
  rw [show mixedCheck b10658 = true from (numericMixedCheck_eq b10658).symm.trans (by decide +kernel : numericMixedCheck b10658 = true), Bool.true_or]

private theorem pass10658 : (mixedCheck b10658 || distinguishes numericPairs b10658 || distinguishes area38Feature b10658) = true := by
  rw [baseline10658, Bool.true_or]

def b10659 : Bucket := ([6625, 432, 1840], [[12, 6, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10659 : b10659.2.all (fun w => decide (numericShortKey w = b10659.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10659 : (mixedCheck b10659 || distinguishes numericPairs b10659) = true := by
  rw [show mixedCheck b10659 = true from (numericMixedCheck_eq b10659).symm.trans (by decide +kernel : numericMixedCheck b10659 = true), Bool.true_or]

private theorem pass10659 : (mixedCheck b10659 || distinguishes numericPairs b10659 || distinguishes area38Feature b10659) = true := by
  rw [baseline10659, Bool.true_or]

def b10660 : Bucket := ([6626, 393, 1535], [[8, 8, 7, 4, 4, 2, 2, 1, 1, 1]])

private theorem hs10660 : b10660.2.all (fun w => decide (numericShortKey w = b10660.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10660 : (mixedCheck b10660 || distinguishes numericPairs b10660) = true := by
  rw [show mixedCheck b10660 = true from (numericMixedCheck_eq b10660).symm.trans (by decide +kernel : numericMixedCheck b10660 = true), Bool.true_or]

private theorem pass10660 : (mixedCheck b10660 || distinguishes numericPairs b10660 || distinguishes area38Feature b10660) = true := by
  rw [baseline10660, Bool.true_or]

def b10661 : Bucket := ([6626, 395, 1539], [[7, 7, 6, 4, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs10661 : b10661.2.all (fun w => decide (numericShortKey w = b10661.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10661 : (mixedCheck b10661 || distinguishes numericPairs b10661) = true := by
  rw [show mixedCheck b10661 = true from (numericMixedCheck_eq b10661).symm.trans (by decide +kernel : numericMixedCheck b10661 = true), Bool.true_or]

private theorem pass10661 : (mixedCheck b10661 || distinguishes numericPairs b10661 || distinguishes area38Feature b10661) = true := by
  rw [baseline10661, Bool.true_or]

def b10662 : Bucket := ([6626, 431, 1822], [[11, 7, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10662 : b10662.2.all (fun w => decide (numericShortKey w = b10662.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10662 : (mixedCheck b10662 || distinguishes numericPairs b10662) = true := by
  rw [show mixedCheck b10662 = true from (numericMixedCheck_eq b10662).symm.trans (by decide +kernel : numericMixedCheck b10662 = true), Bool.true_or]

private theorem pass10662 : (mixedCheck b10662 || distinguishes numericPairs b10662 || distinguishes area38Feature b10662) = true := by
  rw [baseline10662, Bool.true_or]

def b10663 : Bucket := ([6627, 406, 1648], [[8, 5, 5, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs10663 : b10663.2.all (fun w => decide (numericShortKey w = b10663.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10663 : (mixedCheck b10663 || distinguishes numericPairs b10663) = true := by
  rw [show mixedCheck b10663 = true from (numericMixedCheck_eq b10663).symm.trans (by decide +kernel : numericMixedCheck b10663 = true), Bool.true_or]

private theorem pass10663 : (mixedCheck b10663 || distinguishes numericPairs b10663 || distinguishes area38Feature b10663) = true := by
  rw [baseline10663, Bool.true_or]

def b10664 : Bucket := ([6628, 401, 1599], [[7, 6, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10664 : b10664.2.all (fun w => decide (numericShortKey w = b10664.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10664 : (mixedCheck b10664 || distinguishes numericPairs b10664) = true := by
  rw [show mixedCheck b10664 = true from (numericMixedCheck_eq b10664).symm.trans (by decide +kernel : numericMixedCheck b10664 = true), Bool.true_or]

private theorem pass10664 : (mixedCheck b10664 || distinguishes numericPairs b10664 || distinguishes area38Feature b10664) = true := by
  rw [baseline10664, Bool.true_or]

def b10665 : Bucket := ([6629, 410, 1659], [[10, 10, 5, 4, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs10665 : b10665.2.all (fun w => decide (numericShortKey w = b10665.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10665 : (mixedCheck b10665 || distinguishes numericPairs b10665) = true := by
  rw [show mixedCheck b10665 = true from (numericMixedCheck_eq b10665).symm.trans (by decide +kernel : numericMixedCheck b10665 = true), Bool.true_or]

private theorem pass10665 : (mixedCheck b10665 || distinguishes numericPairs b10665 || distinguishes area38Feature b10665) = true := by
  rw [baseline10665, Bool.true_or]

def b10666 : Bucket := ([6629, 413, 1685], [[8, 6, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10666 : b10666.2.all (fun w => decide (numericShortKey w = b10666.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10666 : (mixedCheck b10666 || distinguishes numericPairs b10666) = true := by
  rw [show mixedCheck b10666 = true from (numericMixedCheck_eq b10666).symm.trans (by decide +kernel : numericMixedCheck b10666 = true), Bool.true_or]

private theorem pass10666 : (mixedCheck b10666 || distinguishes numericPairs b10666 || distinguishes area38Feature b10666) = true := by
  rw [baseline10666, Bool.true_or]

def b10667 : Bucket := ([6629, 415, 1684], [[8, 8, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10667 : b10667.2.all (fun w => decide (numericShortKey w = b10667.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10667 : (mixedCheck b10667 || distinguishes numericPairs b10667) = true := by
  rw [show mixedCheck b10667 = true from (numericMixedCheck_eq b10667).symm.trans (by decide +kernel : numericMixedCheck b10667 = true), Bool.true_or]

private theorem pass10667 : (mixedCheck b10667 || distinguishes numericPairs b10667 || distinguishes area38Feature b10667) = true := by
  rw [baseline10667, Bool.true_or]

def b10668 : Bucket := ([6630, 387, 1492], [[7, 6, 6, 5, 4, 3, 2, 2, 1, 1, 1]])

private theorem hs10668 : b10668.2.all (fun w => decide (numericShortKey w = b10668.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10668 : (mixedCheck b10668 || distinguishes numericPairs b10668) = true := by
  rw [show mixedCheck b10668 = true from (numericMixedCheck_eq b10668).symm.trans (by decide +kernel : numericMixedCheck b10668 = true), Bool.true_or]

private theorem pass10668 : (mixedCheck b10668 || distinguishes numericPairs b10668 || distinguishes area38Feature b10668) = true := by
  rw [baseline10668, Bool.true_or]

def b10669 : Bucket := ([6630, 403, 1614], [[7, 7, 4, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs10669 : b10669.2.all (fun w => decide (numericShortKey w = b10669.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10669 : (mixedCheck b10669 || distinguishes numericPairs b10669) = true := by
  rw [show mixedCheck b10669 = true from (numericMixedCheck_eq b10669).symm.trans (by decide +kernel : numericMixedCheck b10669 = true), Bool.true_or]

private theorem pass10669 : (mixedCheck b10669 || distinguishes numericPairs b10669 || distinguishes area38Feature b10669) = true := by
  rw [baseline10669, Bool.true_or]

def b10670 : Bucket := ([6630, 405, 1651], [[10, 5, 4, 4, 4, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs10670 : b10670.2.all (fun w => decide (numericShortKey w = b10670.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10670 : (mixedCheck b10670 || distinguishes numericPairs b10670) = true := by
  rw [show mixedCheck b10670 = true from (numericMixedCheck_eq b10670).symm.trans (by decide +kernel : numericMixedCheck b10670 = true), Bool.true_or]

private theorem pass10670 : (mixedCheck b10670 || distinguishes numericPairs b10670 || distinguishes area38Feature b10670) = true := by
  rw [baseline10670, Bool.true_or]

def b10671 : Bucket := ([6630, 407, 1634], [[7, 6, 5, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10671 : b10671.2.all (fun w => decide (numericShortKey w = b10671.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10671 : (mixedCheck b10671 || distinguishes numericPairs b10671) = true := by
  rw [show mixedCheck b10671 = true from (numericMixedCheck_eq b10671).symm.trans (by decide +kernel : numericMixedCheck b10671 = true), Bool.true_or]

private theorem pass10671 : (mixedCheck b10671 || distinguishes numericPairs b10671 || distinguishes area38Feature b10671) = true := by
  rw [baseline10671, Bool.true_or]

def b10672 : Bucket := ([6630, 416, 1727], [[9, 5, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10672 : b10672.2.all (fun w => decide (numericShortKey w = b10672.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10672 : (mixedCheck b10672 || distinguishes numericPairs b10672) = true := by
  rw [show mixedCheck b10672 = true from (numericMixedCheck_eq b10672).symm.trans (by decide +kernel : numericMixedCheck b10672 = true), Bool.true_or]

private theorem pass10672 : (mixedCheck b10672 || distinguishes numericPairs b10672 || distinguishes area38Feature b10672) = true := by
  rw [baseline10672, Bool.true_or]

def b10673 : Bucket := ([6630, 424, 1759], [[11, 9, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10673 : b10673.2.all (fun w => decide (numericShortKey w = b10673.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10673 : (mixedCheck b10673 || distinguishes numericPairs b10673) = true := by
  rw [show mixedCheck b10673 = true from (numericMixedCheck_eq b10673).symm.trans (by decide +kernel : numericMixedCheck b10673 = true), Bool.true_or]

private theorem pass10673 : (mixedCheck b10673 || distinguishes numericPairs b10673 || distinguishes area38Feature b10673) = true := by
  rw [baseline10673, Bool.true_or]

def b10674 : Bucket := ([6631, 404, 1598], [[7, 6, 6, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10674 : b10674.2.all (fun w => decide (numericShortKey w = b10674.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10674 : (mixedCheck b10674 || distinguishes numericPairs b10674) = true := by
  rw [show mixedCheck b10674 = true from (numericMixedCheck_eq b10674).symm.trans (by decide +kernel : numericMixedCheck b10674 = true), Bool.true_or]

private theorem pass10674 : (mixedCheck b10674 || distinguishes numericPairs b10674 || distinguishes area38Feature b10674) = true := by
  rw [baseline10674, Bool.true_or]

def b10675 : Bucket := ([6634, 385, 1470], [[8, 7, 6, 5, 3, 3, 3, 2, 1]])

private theorem hs10675 : b10675.2.all (fun w => decide (numericShortKey w = b10675.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10675 : (mixedCheck b10675 || distinguishes numericPairs b10675) = true := by
  rw [show mixedCheck b10675 = true from (numericMixedCheck_eq b10675).symm.trans (by decide +kernel : numericMixedCheck b10675 = true), Bool.true_or]

private theorem pass10675 : (mixedCheck b10675 || distinguishes numericPairs b10675 || distinguishes area38Feature b10675) = true := by
  rw [baseline10675, Bool.true_or]

def b10676 : Bucket := ([6634, 390, 1503], [[8, 7, 7, 4, 3, 3, 3, 1, 1, 1]])

private theorem hs10676 : b10676.2.all (fun w => decide (numericShortKey w = b10676.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10676 : (mixedCheck b10676 || distinguishes numericPairs b10676) = true := by
  rw [show mixedCheck b10676 = true from (numericMixedCheck_eq b10676).symm.trans (by decide +kernel : numericMixedCheck b10676 = true), Bool.true_or]

private theorem pass10676 : (mixedCheck b10676 || distinguishes numericPairs b10676 || distinguishes area38Feature b10676) = true := by
  rw [baseline10676, Bool.true_or]

def b10677 : Bucket := ([6634, 393, 1562], [[8, 5, 5, 4, 4, 4, 2, 2, 1, 1, 1, 1]])

private theorem hs10677 : b10677.2.all (fun w => decide (numericShortKey w = b10677.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10677 : (mixedCheck b10677 || distinguishes numericPairs b10677) = true := by
  rw [show mixedCheck b10677 = true from (numericMixedCheck_eq b10677).symm.trans (by decide +kernel : numericMixedCheck b10677 = true), Bool.true_or]

private theorem pass10677 : (mixedCheck b10677 || distinguishes numericPairs b10677 || distinguishes area38Feature b10677) = true := by
  rw [baseline10677, Bool.true_or]

def b10678 : Bucket := ([6634, 415, 1718], [[10, 5, 4, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs10678 : b10678.2.all (fun w => decide (numericShortKey w = b10678.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10678 : (mixedCheck b10678 || distinguishes numericPairs b10678) = true := by
  rw [show mixedCheck b10678 = true from (numericMixedCheck_eq b10678).symm.trans (by decide +kernel : numericMixedCheck b10678 = true), Bool.true_or]

private theorem pass10678 : (mixedCheck b10678 || distinguishes numericPairs b10678 || distinguishes area38Feature b10678) = true := by
  rw [baseline10678, Bool.true_or]

def b10679 : Bucket := ([6635, 401, 1571], [[8, 7, 6, 3, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs10679 : b10679.2.all (fun w => decide (numericShortKey w = b10679.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10679 : (mixedCheck b10679 || distinguishes numericPairs b10679) = true := by
  rw [show mixedCheck b10679 = true from (numericMixedCheck_eq b10679).symm.trans (by decide +kernel : numericMixedCheck b10679 = true), Bool.true_or]

private theorem pass10679 : (mixedCheck b10679 || distinguishes numericPairs b10679 || distinguishes area38Feature b10679) = true := by
  rw [baseline10679, Bool.true_or]

def b10680 : Bucket := ([6635, 427, 1795], [[12, 7, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1], [12, 9, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10680 : b10680.2.all (fun w => decide (numericShortKey w = b10680.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10680 : (mixedCheck b10680 || distinguishes numericPairs b10680) = true := by
  rw [show mixedCheck b10680 = true from (numericMixedCheck_eq b10680).symm.trans (by decide +kernel : numericMixedCheck b10680 = true), Bool.true_or]

private theorem pass10680 : (mixedCheck b10680 || distinguishes numericPairs b10680 || distinguishes area38Feature b10680) = true := by
  rw [baseline10680, Bool.true_or]

def b10681 : Bucket := ([6635, 427, 1815], [[11, 6, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10681 : b10681.2.all (fun w => decide (numericShortKey w = b10681.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10681 : (mixedCheck b10681 || distinguishes numericPairs b10681) = true := by
  rw [show mixedCheck b10681 = true from (numericMixedCheck_eq b10681).symm.trans (by decide +kernel : numericMixedCheck b10681 = true), Bool.true_or]

private theorem pass10681 : (mixedCheck b10681 || distinguishes numericPairs b10681 || distinguishes area38Feature b10681) = true := by
  rw [baseline10681, Bool.true_or]

def b10682 : Bucket := ([6635, 433, 1843], [[13, 6, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1], [13, 8, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10682 : b10682.2.all (fun w => decide (numericShortKey w = b10682.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10682 : (mixedCheck b10682 || distinguishes numericPairs b10682) = true := by
  rw [show mixedCheck b10682 = true from (numericMixedCheck_eq b10682).symm.trans (by decide +kernel : numericMixedCheck b10682 = true), Bool.true_or]

private theorem pass10682 : (mixedCheck b10682 || distinguishes numericPairs b10682 || distinguishes area38Feature b10682) = true := by
  rw [baseline10682, Bool.true_or]

def b10683 : Bucket := ([6636, 389, 1533], [[9, 6, 4, 4, 4, 4, 3, 2, 1, 1]])

private theorem hs10683 : b10683.2.all (fun w => decide (numericShortKey w = b10683.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10683 : (mixedCheck b10683 || distinguishes numericPairs b10683) = true := by
  rw [show mixedCheck b10683 = true from (numericMixedCheck_eq b10683).symm.trans (by decide +kernel : numericMixedCheck b10683 = true), Bool.true_or]

private theorem pass10683 : (mixedCheck b10683 || distinguishes numericPairs b10683 || distinguishes area38Feature b10683) = true := by
  rw [baseline10683, Bool.true_or]

def b10684 : Bucket := ([6636, 422, 1726], [[9, 7, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10684 : b10684.2.all (fun w => decide (numericShortKey w = b10684.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10684 : (mixedCheck b10684 || distinguishes numericPairs b10684) = true := by
  rw [show mixedCheck b10684 = true from (numericMixedCheck_eq b10684).symm.trans (by decide +kernel : numericMixedCheck b10684 = true), Bool.true_or]

private theorem pass10684 : (mixedCheck b10684 || distinguishes numericPairs b10684 || distinguishes area38Feature b10684) = true := by
  rw [baseline10684, Bool.true_or]

def b10685 : Bucket := ([6636, 429, 1819], [[11, 6, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10685 : b10685.2.all (fun w => decide (numericShortKey w = b10685.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10685 : (mixedCheck b10685 || distinguishes numericPairs b10685) = true := by
  rw [show mixedCheck b10685 = true from (numericMixedCheck_eq b10685).symm.trans (by decide +kernel : numericMixedCheck b10685 = true), Bool.true_or]

private theorem pass10685 : (mixedCheck b10685 || distinguishes numericPairs b10685 || distinguishes area38Feature b10685) = true := by
  rw [baseline10685, Bool.true_or]

def b10686 : Bucket := ([6636, 435, 1849], [[13, 7, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10686 : b10686.2.all (fun w => decide (numericShortKey w = b10686.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10686 : (mixedCheck b10686 || distinguishes numericPairs b10686) = true := by
  rw [show mixedCheck b10686 = true from (numericMixedCheck_eq b10686).symm.trans (by decide +kernel : numericMixedCheck b10686 = true), Bool.true_or]

private theorem pass10686 : (mixedCheck b10686 || distinguishes numericPairs b10686 || distinguishes area38Feature b10686) = true := by
  rw [baseline10686, Bool.true_or]

def b10687 : Bucket := ([6638, 393, 1565], [[9, 6, 5, 5, 5, 3, 1, 1, 1, 1, 1]])

private theorem hs10687 : b10687.2.all (fun w => decide (numericShortKey w = b10687.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10687 : (mixedCheck b10687 || distinguishes numericPairs b10687) = true := by
  rw [show mixedCheck b10687 = true from (numericMixedCheck_eq b10687).symm.trans (by decide +kernel : numericMixedCheck b10687 = true), Bool.true_or]

private theorem pass10687 : (mixedCheck b10687 || distinguishes numericPairs b10687 || distinguishes area38Feature b10687) = true := by
  rw [baseline10687, Bool.true_or]

def b10688 : Bucket := ([6638, 417, 1730], [[9, 5, 5, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10688 : b10688.2.all (fun w => decide (numericShortKey w = b10688.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10688 : (mixedCheck b10688 || distinguishes numericPairs b10688) = true := by
  rw [show mixedCheck b10688 = true from (numericMixedCheck_eq b10688).symm.trans (by decide +kernel : numericMixedCheck b10688 = true), Bool.true_or]

private theorem pass10688 : (mixedCheck b10688 || distinguishes numericPairs b10688 || distinguishes area38Feature b10688) = true := by
  rw [baseline10688, Bool.true_or]

def b10689 : Bucket := ([6638, 428, 1788], [[11, 5, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10689 : b10689.2.all (fun w => decide (numericShortKey w = b10689.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10689 : (mixedCheck b10689 || distinguishes numericPairs b10689) = true := by
  rw [show mixedCheck b10689 = true from (numericMixedCheck_eq b10689).symm.trans (by decide +kernel : numericMixedCheck b10689 = true), Bool.true_or]

private theorem pass10689 : (mixedCheck b10689 || distinguishes numericPairs b10689 || distinguishes area38Feature b10689) = true := by
  rw [baseline10689, Bool.true_or]

def b10690 : Bucket := ([6639, 389, 1526], [[8, 6, 4, 4, 3, 3, 3, 3, 2, 1, 1]])

private theorem hs10690 : b10690.2.all (fun w => decide (numericShortKey w = b10690.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10690 : (mixedCheck b10690 || distinguishes numericPairs b10690) = true := by
  rw [show mixedCheck b10690 = true from (numericMixedCheck_eq b10690).symm.trans (by decide +kernel : numericMixedCheck b10690 = true), Bool.true_or]

private theorem pass10690 : (mixedCheck b10690 || distinguishes numericPairs b10690 || distinguishes area38Feature b10690) = true := by
  rw [baseline10690, Bool.true_or]

def b10691 : Bucket := ([6639, 396, 1580], [[8, 5, 5, 5, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs10691 : b10691.2.all (fun w => decide (numericShortKey w = b10691.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10691 : (mixedCheck b10691 || distinguishes numericPairs b10691) = true := by
  rw [show mixedCheck b10691 = true from (numericMixedCheck_eq b10691).symm.trans (by decide +kernel : numericMixedCheck b10691 = true), Bool.true_or]

private theorem pass10691 : (mixedCheck b10691 || distinguishes numericPairs b10691 || distinguishes area38Feature b10691) = true := by
  rw [baseline10691, Bool.true_or]

def b10692 : Bucket := ([6639, 411, 1666], [[8, 8, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10692 : b10692.2.all (fun w => decide (numericShortKey w = b10692.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10692 : (mixedCheck b10692 || distinguishes numericPairs b10692) = true := by
  rw [show mixedCheck b10692 = true from (numericMixedCheck_eq b10692).symm.trans (by decide +kernel : numericMixedCheck b10692 = true), Bool.true_or]

private theorem pass10692 : (mixedCheck b10692 || distinguishes numericPairs b10692 || distinguishes area38Feature b10692) = true := by
  rw [baseline10692, Bool.true_or]

def b10693 : Bucket := ([6639, 415, 1689], [[10, 7, 7, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10693 : b10693.2.all (fun w => decide (numericShortKey w = b10693.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10693 : (mixedCheck b10693 || distinguishes numericPairs b10693) = true := by
  rw [show mixedCheck b10693 = true from (numericMixedCheck_eq b10693).symm.trans (by decide +kernel : numericMixedCheck b10693 = true), Bool.true_or]

private theorem pass10693 : (mixedCheck b10693 || distinguishes numericPairs b10693 || distinguishes area38Feature b10693) = true := by
  rw [baseline10693, Bool.true_or]

def b10694 : Bucket := ([6639, 418, 1716], [[9, 5, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10694 : b10694.2.all (fun w => decide (numericShortKey w = b10694.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10694 : (mixedCheck b10694 || distinguishes numericPairs b10694) = true := by
  rw [show mixedCheck b10694 = true from (numericMixedCheck_eq b10694).symm.trans (by decide +kernel : numericMixedCheck b10694 = true), Bool.true_or]

private theorem pass10694 : (mixedCheck b10694 || distinguishes numericPairs b10694 || distinguishes area38Feature b10694) = true := by
  rw [baseline10694, Bool.true_or]

def b10695 : Bucket := ([6640, 381, 1448], [[8, 7, 7, 5, 4, 3, 2, 1, 1]])

private theorem hs10695 : b10695.2.all (fun w => decide (numericShortKey w = b10695.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10695 : (mixedCheck b10695 || distinguishes numericPairs b10695) = true := by
  rw [show mixedCheck b10695 = true from (numericMixedCheck_eq b10695).symm.trans (by decide +kernel : numericMixedCheck b10695 = true), Bool.true_or]

private theorem pass10695 : (mixedCheck b10695 || distinguishes numericPairs b10695 || distinguishes area38Feature b10695) = true := by
  rw [baseline10695, Bool.true_or]

def b10696 : Bucket := ([6640, 398, 1569], [[7, 6, 5, 5, 4, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10696 : b10696.2.all (fun w => decide (numericShortKey w = b10696.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10696 : (mixedCheck b10696 || distinguishes numericPairs b10696) = true := by
  rw [show mixedCheck b10696 = true from (numericMixedCheck_eq b10696).symm.trans (by decide +kernel : numericMixedCheck b10696 = true), Bool.true_or]

private theorem pass10696 : (mixedCheck b10696 || distinguishes numericPairs b10696 || distinguishes area38Feature b10696) = true := by
  rw [baseline10696, Bool.true_or]

def b10697 : Bucket := ([6640, 416, 1674], [[8, 7, 6, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10697 : b10697.2.all (fun w => decide (numericShortKey w = b10697.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10697 : (mixedCheck b10697 || distinguishes numericPairs b10697) = true := by
  rw [show mixedCheck b10697 = true from (numericMixedCheck_eq b10697).symm.trans (by decide +kernel : numericMixedCheck b10697 = true), Bool.true_or]

private theorem pass10697 : (mixedCheck b10697 || distinguishes numericPairs b10697 || distinguishes area38Feature b10697) = true := by
  rw [baseline10697, Bool.true_or]

def b10698 : Bucket := ([6641, 396, 1565], [[9, 6, 4, 4, 4, 3, 2, 2, 2, 2]])

private theorem hs10698 : b10698.2.all (fun w => decide (numericShortKey w = b10698.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10698 : (mixedCheck b10698 || distinguishes numericPairs b10698) = true := by
  rw [show mixedCheck b10698 = true from (numericMixedCheck_eq b10698).symm.trans (by decide +kernel : numericMixedCheck b10698 = true), Bool.true_or]

private theorem pass10698 : (mixedCheck b10698 || distinguishes numericPairs b10698 || distinguishes area38Feature b10698) = true := by
  rw [baseline10698, Bool.true_or]

def b10699 : Bucket := ([6641, 401, 1622], [[8, 5, 5, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs10699 : b10699.2.all (fun w => decide (numericShortKey w = b10699.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10699 : (mixedCheck b10699 || distinguishes numericPairs b10699) = true := by
  rw [show mixedCheck b10699 = true from (numericMixedCheck_eq b10699).symm.trans (by decide +kernel : numericMixedCheck b10699 = true), Bool.true_or]

private theorem pass10699 : (mixedCheck b10699 || distinguishes numericPairs b10699 || distinguishes area38Feature b10699) = true := by
  rw [baseline10699, Bool.true_or]

def b10700 : Bucket := ([6641, 404, 1592], [[9, 8, 4, 4, 3, 2, 2, 2, 2, 2]])

private theorem hs10700 : b10700.2.all (fun w => decide (numericShortKey w = b10700.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10700 : (mixedCheck b10700 || distinguishes numericPairs b10700) = true := by
  rw [show mixedCheck b10700 = true from (numericMixedCheck_eq b10700).symm.trans (by decide +kernel : numericMixedCheck b10700 = true), Bool.true_or]

private theorem pass10700 : (mixedCheck b10700 || distinguishes numericPairs b10700 || distinguishes area38Feature b10700) = true := by
  rw [baseline10700, Bool.true_or]

def b10701 : Bucket := ([6643, 399, 1573], [[8, 6, 5, 3, 3, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs10701 : b10701.2.all (fun w => decide (numericShortKey w = b10701.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10701 : (mixedCheck b10701 || distinguishes numericPairs b10701) = true := by
  rw [show mixedCheck b10701 = true from (numericMixedCheck_eq b10701).symm.trans (by decide +kernel : numericMixedCheck b10701 = true), Bool.true_or]

private theorem pass10701 : (mixedCheck b10701 || distinguishes numericPairs b10701 || distinguishes area38Feature b10701) = true := by
  rw [baseline10701, Bool.true_or]

def b10702 : Bucket := ([6643, 434, 1840], [[13, 6, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10702 : b10702.2.all (fun w => decide (numericShortKey w = b10702.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10702 : (mixedCheck b10702 || distinguishes numericPairs b10702) = true := by
  rw [show mixedCheck b10702 = true from (numericMixedCheck_eq b10702).symm.trans (by decide +kernel : numericMixedCheck b10702 = true), Bool.true_or]

private theorem pass10702 : (mixedCheck b10702 || distinguishes numericPairs b10702 || distinguishes area38Feature b10702) = true := by
  rw [baseline10702, Bool.true_or]

def b10703 : Bucket := ([6644, 390, 1517], [[8, 8, 5, 4, 4, 4, 2, 1, 1, 1]])

private theorem hs10703 : b10703.2.all (fun w => decide (numericShortKey w = b10703.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10703 : (mixedCheck b10703 || distinguishes numericPairs b10703) = true := by
  rw [show mixedCheck b10703 = true from (numericMixedCheck_eq b10703).symm.trans (by decide +kernel : numericMixedCheck b10703 = true), Bool.true_or]

private theorem pass10703 : (mixedCheck b10703 || distinguishes numericPairs b10703 || distinguishes area38Feature b10703) = true := by
  rw [baseline10703, Bool.true_or]

def b10704 : Bucket := ([6644, 411, 1644], [[7, 7, 5, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10704 : b10704.2.all (fun w => decide (numericShortKey w = b10704.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10704 : (mixedCheck b10704 || distinguishes numericPairs b10704) = true := by
  rw [show mixedCheck b10704 = true from (numericMixedCheck_eq b10704).symm.trans (by decide +kernel : numericMixedCheck b10704 = true), Bool.true_or]

private theorem pass10704 : (mixedCheck b10704 || distinguishes numericPairs b10704 || distinguishes area38Feature b10704) = true := by
  rw [baseline10704, Bool.true_or]

def b10705 : Bucket := ([6645, 399, 1590], [[9, 8, 6, 6, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10705 : b10705.2.all (fun w => decide (numericShortKey w = b10705.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10705 : (mixedCheck b10705 || distinguishes numericPairs b10705) = true := by
  rw [show mixedCheck b10705 = true from (numericMixedCheck_eq b10705).symm.trans (by decide +kernel : numericMixedCheck b10705 = true), Bool.true_or]

private theorem pass10705 : (mixedCheck b10705 || distinguishes numericPairs b10705 || distinguishes area38Feature b10705) = true := by
  rw [baseline10705, Bool.true_or]

def b10706 : Bucket := ([6645, 403, 1640], [[9, 5, 5, 5, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs10706 : b10706.2.all (fun w => decide (numericShortKey w = b10706.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10706 : (mixedCheck b10706 || distinguishes numericPairs b10706) = true := by
  rw [show mixedCheck b10706 = true from (numericMixedCheck_eq b10706).symm.trans (by decide +kernel : numericMixedCheck b10706 = true), Bool.true_or]

private theorem pass10706 : (mixedCheck b10706 || distinguishes numericPairs b10706 || distinguishes area38Feature b10706) = true := by
  rw [baseline10706, Bool.true_or]

def b10707 : Bucket := ([6645, 420, 1723], [[10, 7, 5, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10707 : b10707.2.all (fun w => decide (numericShortKey w = b10707.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10707 : (mixedCheck b10707 || distinguishes numericPairs b10707) = true := by
  rw [show mixedCheck b10707 = true from (numericMixedCheck_eq b10707).symm.trans (by decide +kernel : numericMixedCheck b10707 = true), Bool.true_or]

private theorem pass10707 : (mixedCheck b10707 || distinguishes numericPairs b10707 || distinguishes area38Feature b10707) = true := by
  rw [baseline10707, Bool.true_or]

def b10708 : Bucket := ([6645, 421, 1746], [[10, 6, 6, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10708 : b10708.2.all (fun w => decide (numericShortKey w = b10708.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10708 : (mixedCheck b10708 || distinguishes numericPairs b10708) = true := by
  rw [show mixedCheck b10708 = true from (numericMixedCheck_eq b10708).symm.trans (by decide +kernel : numericMixedCheck b10708 = true), Bool.true_or]

private theorem pass10708 : (mixedCheck b10708 || distinguishes numericPairs b10708 || distinguishes area38Feature b10708) = true := by
  rw [baseline10708, Bool.true_or]

def b10709 : Bucket := ([6646, 429, 1801], [[11, 6, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10709 : b10709.2.all (fun w => decide (numericShortKey w = b10709.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10709 : (mixedCheck b10709 || distinguishes numericPairs b10709) = true := by
  rw [show mixedCheck b10709 = true from (numericMixedCheck_eq b10709).symm.trans (by decide +kernel : numericMixedCheck b10709 = true), Bool.true_or]

private theorem pass10709 : (mixedCheck b10709 || distinguishes numericPairs b10709 || distinguishes area38Feature b10709) = true := by
  rw [baseline10709, Bool.true_or]

def b10710 : Bucket := ([6647, 405, 1628], [[8, 8, 5, 5, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs10710 : b10710.2.all (fun w => decide (numericShortKey w = b10710.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10710 : (mixedCheck b10710 || distinguishes numericPairs b10710) = true := by
  rw [show mixedCheck b10710 = true from (numericMixedCheck_eq b10710).symm.trans (by decide +kernel : numericMixedCheck b10710 = true), Bool.true_or]

private theorem pass10710 : (mixedCheck b10710 || distinguishes numericPairs b10710 || distinguishes area38Feature b10710) = true := by
  rw [baseline10710, Bool.true_or]

def b10711 : Bucket := ([6647, 431, 1837], [[12, 8, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10711 : b10711.2.all (fun w => decide (numericShortKey w = b10711.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10711 : (mixedCheck b10711 || distinguishes numericPairs b10711) = true := by
  rw [show mixedCheck b10711 = true from (numericMixedCheck_eq b10711).symm.trans (by decide +kernel : numericMixedCheck b10711 = true), Bool.true_or]

private theorem pass10711 : (mixedCheck b10711 || distinguishes numericPairs b10711 || distinguishes area38Feature b10711) = true := by
  rw [baseline10711, Bool.true_or]

def b10712 : Bucket := ([6648, 396, 1564], [[9, 7, 6, 6, 2, 2, 2, 2, 1, 1]])

private theorem hs10712 : b10712.2.all (fun w => decide (numericShortKey w = b10712.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10712 : (mixedCheck b10712 || distinguishes numericPairs b10712) = true := by
  rw [show mixedCheck b10712 = true from (numericMixedCheck_eq b10712).symm.trans (by decide +kernel : numericMixedCheck b10712 = true), Bool.true_or]

private theorem pass10712 : (mixedCheck b10712 || distinguishes numericPairs b10712 || distinguishes area38Feature b10712) = true := by
  rw [baseline10712, Bool.true_or]

def b10713 : Bucket := ([6649, 397, 1559], [[8, 7, 6, 6, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10713 : b10713.2.all (fun w => decide (numericShortKey w = b10713.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10713 : (mixedCheck b10713 || distinguishes numericPairs b10713) = true := by
  rw [show mixedCheck b10713 = true from (numericMixedCheck_eq b10713).symm.trans (by decide +kernel : numericMixedCheck b10713 = true), Bool.true_or]

private theorem pass10713 : (mixedCheck b10713 || distinguishes numericPairs b10713 || distinguishes area38Feature b10713) = true := by
  rw [baseline10713, Bool.true_or]

def b10714 : Bucket := ([6649, 404, 1621], [[8, 6, 6, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10714 : b10714.2.all (fun w => decide (numericShortKey w = b10714.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10714 : (mixedCheck b10714 || distinguishes numericPairs b10714) = true := by
  rw [show mixedCheck b10714 = true from (numericMixedCheck_eq b10714).symm.trans (by decide +kernel : numericMixedCheck b10714 = true), Bool.true_or]

private theorem pass10714 : (mixedCheck b10714 || distinguishes numericPairs b10714 || distinguishes area38Feature b10714) = true := by
  rw [baseline10714, Bool.true_or]

def b10715 : Bucket := ([6650, 405, 1616], [[9, 6, 6, 4, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs10715 : b10715.2.all (fun w => decide (numericShortKey w = b10715.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10715 : (mixedCheck b10715 || distinguishes numericPairs b10715) = true := by
  rw [show mixedCheck b10715 = true from (numericMixedCheck_eq b10715).symm.trans (by decide +kernel : numericMixedCheck b10715 = true), Bool.true_or]

private theorem pass10715 : (mixedCheck b10715 || distinguishes numericPairs b10715 || distinguishes area38Feature b10715) = true := by
  rw [baseline10715, Bool.true_or]

def b10716 : Bucket := ([6650, 414, 1670], [[8, 6, 6, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10716 : b10716.2.all (fun w => decide (numericShortKey w = b10716.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10716 : (mixedCheck b10716 || distinguishes numericPairs b10716) = true := by
  rw [show mixedCheck b10716 = true from (numericMixedCheck_eq b10716).symm.trans (by decide +kernel : numericMixedCheck b10716 = true), Bool.true_or]

private theorem pass10716 : (mixedCheck b10716 || distinguishes numericPairs b10716 || distinguishes area38Feature b10716) = true := by
  rw [baseline10716, Bool.true_or]

def b10717 : Bucket := ([6650, 425, 1779], [[12, 6, 5, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10717 : b10717.2.all (fun w => decide (numericShortKey w = b10717.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10717 : (mixedCheck b10717 || distinguishes numericPairs b10717) = true := by
  rw [show mixedCheck b10717 = true from (numericMixedCheck_eq b10717).symm.trans (by decide +kernel : numericMixedCheck b10717 = true), Bool.true_or]

private theorem pass10717 : (mixedCheck b10717 || distinguishes numericPairs b10717 || distinguishes area38Feature b10717) = true := by
  rw [baseline10717, Bool.true_or]

def b10718 : Bucket := ([6651, 389, 1517], [[7, 6, 5, 4, 4, 4, 2, 2, 1, 1, 1, 1]])

private theorem hs10718 : b10718.2.all (fun w => decide (numericShortKey w = b10718.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10718 : (mixedCheck b10718 || distinguishes numericPairs b10718) = true := by
  rw [show mixedCheck b10718 = true from (numericMixedCheck_eq b10718).symm.trans (by decide +kernel : numericMixedCheck b10718 = true), Bool.true_or]

private theorem pass10718 : (mixedCheck b10718 || distinguishes numericPairs b10718 || distinguishes area38Feature b10718) = true := by
  rw [baseline10718, Bool.true_or]

def b10719 : Bucket := ([6651, 416, 1722], [[10, 5, 5, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs10719 : b10719.2.all (fun w => decide (numericShortKey w = b10719.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10719 : (mixedCheck b10719 || distinguishes numericPairs b10719) = true := by
  rw [show mixedCheck b10719 = true from (numericMixedCheck_eq b10719).symm.trans (by decide +kernel : numericMixedCheck b10719 = true), Bool.true_or]

private theorem pass10719 : (mixedCheck b10719 || distinguishes numericPairs b10719 || distinguishes area38Feature b10719) = true := by
  rw [baseline10719, Bool.true_or]

def b10720 : Bucket := ([6651, 425, 1776], [[10, 5, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10720 : b10720.2.all (fun w => decide (numericShortKey w = b10720.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10720 : (mixedCheck b10720 || distinguishes numericPairs b10720) = true := by
  rw [show mixedCheck b10720 = true from (numericMixedCheck_eq b10720).symm.trans (by decide +kernel : numericMixedCheck b10720 = true), Bool.true_or]

private theorem pass10720 : (mixedCheck b10720 || distinguishes numericPairs b10720 || distinguishes area38Feature b10720) = true := by
  rw [baseline10720, Bool.true_or]

def b10721 : Bucket := ([6651, 428, 1807], [[12, 6, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs10721 : b10721.2.all (fun w => decide (numericShortKey w = b10721.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10721 : (mixedCheck b10721 || distinguishes numericPairs b10721) = true := by
  rw [show mixedCheck b10721 = true from (numericMixedCheck_eq b10721).symm.trans (by decide +kernel : numericMixedCheck b10721 = true), Bool.true_or]

private theorem pass10721 : (mixedCheck b10721 || distinguishes numericPairs b10721 || distinguishes area38Feature b10721) = true := by
  rw [baseline10721, Bool.true_or]

def b10722 : Bucket := ([6652, 427, 1802], [[10, 7, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10722 : b10722.2.all (fun w => decide (numericShortKey w = b10722.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10722 : (mixedCheck b10722 || distinguishes numericPairs b10722) = true := by
  rw [show mixedCheck b10722 = true from (numericMixedCheck_eq b10722).symm.trans (by decide +kernel : numericMixedCheck b10722 = true), Bool.true_or]

private theorem pass10722 : (mixedCheck b10722 || distinguishes numericPairs b10722 || distinguishes area38Feature b10722) = true := by
  rw [baseline10722, Bool.true_or]

def b10723 : Bucket := ([6653, 401, 1577], [[9, 7, 7, 4, 2, 2, 2, 2, 2, 1]])

private theorem hs10723 : b10723.2.all (fun w => decide (numericShortKey w = b10723.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10723 : (mixedCheck b10723 || distinguishes numericPairs b10723) = true := by
  rw [show mixedCheck b10723 = true from (numericMixedCheck_eq b10723).symm.trans (by decide +kernel : numericMixedCheck b10723 = true), Bool.true_or]

private theorem pass10723 : (mixedCheck b10723 || distinguishes numericPairs b10723 || distinguishes area38Feature b10723) = true := by
  rw [baseline10723, Bool.true_or]

def b10724 : Bucket := ([6653, 424, 1775], [[10, 8, 5, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10724 : b10724.2.all (fun w => decide (numericShortKey w = b10724.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10724 : (mixedCheck b10724 || distinguishes numericPairs b10724) = true := by
  rw [show mixedCheck b10724 = true from (numericMixedCheck_eq b10724).symm.trans (by decide +kernel : numericMixedCheck b10724 = true), Bool.true_or]

private theorem pass10724 : (mixedCheck b10724 || distinguishes numericPairs b10724 || distinguishes area38Feature b10724) = true := by
  rw [baseline10724, Bool.true_or]

def b10725 : Bucket := ([6654, 433, 1852], [[12, 6, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10725 : b10725.2.all (fun w => decide (numericShortKey w = b10725.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10725 : (mixedCheck b10725 || distinguishes numericPairs b10725) = true := by
  rw [show mixedCheck b10725 = true from (numericMixedCheck_eq b10725).symm.trans (by decide +kernel : numericMixedCheck b10725 = true), Bool.true_or]

private theorem pass10725 : (mixedCheck b10725 || distinguishes numericPairs b10725 || distinguishes area38Feature b10725) = true := by
  rw [baseline10725, Bool.true_or]

def b10726 : Bucket := ([6655, 413, 1666], [[8, 8, 5, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs10726 : b10726.2.all (fun w => decide (numericShortKey w = b10726.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10726 : (mixedCheck b10726 || distinguishes numericPairs b10726) = true := by
  rw [show mixedCheck b10726 = true from (numericMixedCheck_eq b10726).symm.trans (by decide +kernel : numericMixedCheck b10726 = true), Bool.true_or]

private theorem pass10726 : (mixedCheck b10726 || distinguishes numericPairs b10726 || distinguishes area38Feature b10726) = true := by
  rw [baseline10726, Bool.true_or]

def b10727 : Bucket := ([6656, 419, 1739], [[10, 5, 5, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10727 : b10727.2.all (fun w => decide (numericShortKey w = b10727.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10727 : (mixedCheck b10727 || distinguishes numericPairs b10727) = true := by
  rw [show mixedCheck b10727 = true from (numericMixedCheck_eq b10727).symm.trans (by decide +kernel : numericMixedCheck b10727 = true), Bool.true_or]

private theorem pass10727 : (mixedCheck b10727 || distinguishes numericPairs b10727 || distinguishes area38Feature b10727) = true := by
  rw [baseline10727, Bool.true_or]

def b10728 : Bucket := ([6656, 420, 1716], [[9, 7, 5, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10728 : b10728.2.all (fun w => decide (numericShortKey w = b10728.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10728 : (mixedCheck b10728 || distinguishes numericPairs b10728) = true := by
  rw [show mixedCheck b10728 = true from (numericMixedCheck_eq b10728).symm.trans (by decide +kernel : numericMixedCheck b10728 = true), Bool.true_or]

private theorem pass10728 : (mixedCheck b10728 || distinguishes numericPairs b10728 || distinguishes area38Feature b10728) = true := by
  rw [baseline10728, Bool.true_or]

def b10729 : Bucket := ([6657, 408, 1673], [[11, 6, 4, 4, 4, 4, 1, 1, 1, 1, 1], [11, 6, 6, 6, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10729 : b10729.2.all (fun w => decide (numericShortKey w = b10729.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10729 : (mixedCheck b10729 || distinguishes numericPairs b10729) = true := by
  rw [show mixedCheck b10729 = true from (numericMixedCheck_eq b10729).symm.trans (by decide +kernel : numericMixedCheck b10729 = true), Bool.true_or]

private theorem pass10729 : (mixedCheck b10729 || distinguishes numericPairs b10729 || distinguishes area38Feature b10729) = true := by
  rw [baseline10729, Bool.true_or]

def b10730 : Bucket := ([6657, 413, 1691], [[10, 8, 7, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10730 : b10730.2.all (fun w => decide (numericShortKey w = b10730.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10730 : (mixedCheck b10730 || distinguishes numericPairs b10730) = true := by
  rw [show mixedCheck b10730 = true from (numericMixedCheck_eq b10730).symm.trans (by decide +kernel : numericMixedCheck b10730 = true), Bool.true_or]

private theorem pass10730 : (mixedCheck b10730 || distinguishes numericPairs b10730 || distinguishes area38Feature b10730) = true := by
  rw [baseline10730, Bool.true_or]

def b10731 : Bucket := ([6657, 420, 1753], [[11, 8, 3, 3, 3, 3, 2, 2, 1, 1, 1], [11, 8, 6, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs10731 : b10731.2.all (fun w => decide (numericShortKey w = b10731.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10731 : (mixedCheck b10731 || distinguishes numericPairs b10731) = true := by
  rw [show mixedCheck b10731 = true from (numericMixedCheck_eq b10731).symm.trans (by decide +kernel : numericMixedCheck b10731 = true), Bool.true_or]

private theorem pass10731 : (mixedCheck b10731 || distinguishes numericPairs b10731 || distinguishes area38Feature b10731) = true := by
  rw [baseline10731, Bool.true_or]

def b10732 : Bucket := ([6659, 405, 1610], [[8, 7, 7, 4, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs10732 : b10732.2.all (fun w => decide (numericShortKey w = b10732.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10732 : (mixedCheck b10732 || distinguishes numericPairs b10732) = true := by
  rw [show mixedCheck b10732 = true from (numericMixedCheck_eq b10732).symm.trans (by decide +kernel : numericMixedCheck b10732 = true), Bool.true_or]

private theorem pass10732 : (mixedCheck b10732 || distinguishes numericPairs b10732 || distinguishes area38Feature b10732) = true := by
  rw [baseline10732, Bool.true_or]

def b10733 : Bucket := ([6659, 417, 1694], [[9, 6, 5, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10733 : b10733.2.all (fun w => decide (numericShortKey w = b10733.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10733 : (mixedCheck b10733 || distinguishes numericPairs b10733) = true := by
  rw [show mixedCheck b10733 = true from (numericMixedCheck_eq b10733).symm.trans (by decide +kernel : numericMixedCheck b10733 = true), Bool.true_or]

private theorem pass10733 : (mixedCheck b10733 || distinguishes numericPairs b10733 || distinguishes area38Feature b10733) = true := by
  rw [baseline10733, Bool.true_or]

def b10734 : Bucket := ([6659, 429, 1811], [[12, 5, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10734 : b10734.2.all (fun w => decide (numericShortKey w = b10734.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10734 : (mixedCheck b10734 || distinguishes numericPairs b10734) = true := by
  rw [show mixedCheck b10734 = true from (numericMixedCheck_eq b10734).symm.trans (by decide +kernel : numericMixedCheck b10734 = true), Bool.true_or]

private theorem pass10734 : (mixedCheck b10734 || distinguishes numericPairs b10734 || distinguishes area38Feature b10734) = true := by
  rw [baseline10734, Bool.true_or]

def b10735 : Bucket := ([6659, 429, 1821], [[12, 7, 6, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10735 : b10735.2.all (fun w => decide (numericShortKey w = b10735.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10735 : (mixedCheck b10735 || distinguishes numericPairs b10735) = true := by
  rw [show mixedCheck b10735 = true from (numericMixedCheck_eq b10735).symm.trans (by decide +kernel : numericMixedCheck b10735 = true), Bool.true_or]

private theorem pass10735 : (mixedCheck b10735 || distinguishes numericPairs b10735 || distinguishes area38Feature b10735) = true := by
  rw [baseline10735, Bool.true_or]

def b10736 : Bucket := ([6660, 398, 1573], [[8, 6, 4, 4, 3, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs10736 : b10736.2.all (fun w => decide (numericShortKey w = b10736.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10736 : (mixedCheck b10736 || distinguishes numericPairs b10736) = true := by
  rw [show mixedCheck b10736 = true from (numericMixedCheck_eq b10736).symm.trans (by decide +kernel : numericMixedCheck b10736 = true), Bool.true_or]

private theorem pass10736 : (mixedCheck b10736 || distinguishes numericPairs b10736 || distinguishes area38Feature b10736) = true := by
  rw [baseline10736, Bool.true_or]

def b10737 : Bucket := ([6660, 405, 1623], [[9, 9, 7, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs10737 : b10737.2.all (fun w => decide (numericShortKey w = b10737.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10737 : (mixedCheck b10737 || distinguishes numericPairs b10737) = true := by
  rw [show mixedCheck b10737 = true from (numericMixedCheck_eq b10737).symm.trans (by decide +kernel : numericMixedCheck b10737 = true), Bool.true_or]

private theorem pass10737 : (mixedCheck b10737 || distinguishes numericPairs b10737 || distinguishes area38Feature b10737) = true := by
  rw [baseline10737, Bool.true_or]

def b10738 : Bucket := ([6660, 405, 1642], [[8, 5, 4, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10738 : b10738.2.all (fun w => decide (numericShortKey w = b10738.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10738 : (mixedCheck b10738 || distinguishes numericPairs b10738) = true := by
  rw [show mixedCheck b10738 = true from (numericMixedCheck_eq b10738).symm.trans (by decide +kernel : numericMixedCheck b10738 = true), Bool.true_or]

private theorem pass10738 : (mixedCheck b10738 || distinguishes numericPairs b10738 || distinguishes area38Feature b10738) = true := by
  rw [baseline10738, Bool.true_or]

def b10739 : Bucket := ([6660, 406, 1633], [[7, 6, 4, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10739 : b10739.2.all (fun w => decide (numericShortKey w = b10739.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10739 : (mixedCheck b10739 || distinguishes numericPairs b10739) = true := by
  rw [show mixedCheck b10739 = true from (numericMixedCheck_eq b10739).symm.trans (by decide +kernel : numericMixedCheck b10739 = true), Bool.true_or]

private theorem pass10739 : (mixedCheck b10739 || distinguishes numericPairs b10739 || distinguishes area38Feature b10739) = true := by
  rw [baseline10739, Bool.true_or]

def b10740 : Bucket := ([6661, 398, 1578], [[9, 6, 6, 3, 3, 3, 3, 2, 2, 1]])

private theorem hs10740 : b10740.2.all (fun w => decide (numericShortKey w = b10740.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10740 : (mixedCheck b10740 || distinguishes numericPairs b10740) = true := by
  rw [show mixedCheck b10740 = true from (numericMixedCheck_eq b10740).symm.trans (by decide +kernel : numericMixedCheck b10740 = true), Bool.true_or]

private theorem pass10740 : (mixedCheck b10740 || distinguishes numericPairs b10740 || distinguishes area38Feature b10740) = true := by
  rw [baseline10740, Bool.true_or]

def b10741 : Bucket := ([6661, 406, 1652], [[8, 5, 4, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10741 : b10741.2.all (fun w => decide (numericShortKey w = b10741.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10741 : (mixedCheck b10741 || distinguishes numericPairs b10741) = true := by
  rw [show mixedCheck b10741 = true from (numericMixedCheck_eq b10741).symm.trans (by decide +kernel : numericMixedCheck b10741 = true), Bool.true_or]

private theorem pass10741 : (mixedCheck b10741 || distinguishes numericPairs b10741 || distinguishes area38Feature b10741) = true := by
  rw [baseline10741, Bool.true_or]

def b10742 : Bucket := ([6661, 417, 1739], [[10, 7, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs10742 : b10742.2.all (fun w => decide (numericShortKey w = b10742.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10742 : (mixedCheck b10742 || distinguishes numericPairs b10742) = true := by
  rw [show mixedCheck b10742 = true from (numericMixedCheck_eq b10742).symm.trans (by decide +kernel : numericMixedCheck b10742 = true), Bool.true_or]

private theorem pass10742 : (mixedCheck b10742 || distinguishes numericPairs b10742 || distinguishes area38Feature b10742) = true := by
  rw [baseline10742, Bool.true_or]

def b10743 : Bucket := ([6661, 418, 1748], [[10, 5, 5, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10743 : b10743.2.all (fun w => decide (numericShortKey w = b10743.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10743 : (mixedCheck b10743 || distinguishes numericPairs b10743) = true := by
  rw [show mixedCheck b10743 = true from (numericMixedCheck_eq b10743).symm.trans (by decide +kernel : numericMixedCheck b10743 = true), Bool.true_or]

private theorem pass10743 : (mixedCheck b10743 || distinguishes numericPairs b10743 || distinguishes area38Feature b10743) = true := by
  rw [baseline10743, Bool.true_or]

def b10744 : Bucket := ([6664, 396, 1555], [[7, 6, 5, 5, 4, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10744 : b10744.2.all (fun w => decide (numericShortKey w = b10744.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10744 : (mixedCheck b10744 || distinguishes numericPairs b10744) = true := by
  rw [show mixedCheck b10744 = true from (numericMixedCheck_eq b10744).symm.trans (by decide +kernel : numericMixedCheck b10744 = true), Bool.true_or]

private theorem pass10744 : (mixedCheck b10744 || distinguishes numericPairs b10744 || distinguishes area38Feature b10744) = true := by
  rw [baseline10744, Bool.true_or]

def b10745 : Bucket := ([6665, 394, 1574], [[9, 6, 5, 5, 4, 4, 1, 1, 1, 1, 1]])

private theorem hs10745 : b10745.2.all (fun w => decide (numericShortKey w = b10745.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10745 : (mixedCheck b10745 || distinguishes numericPairs b10745) = true := by
  rw [show mixedCheck b10745 = true from (numericMixedCheck_eq b10745).symm.trans (by decide +kernel : numericMixedCheck b10745 = true), Bool.true_or]

private theorem pass10745 : (mixedCheck b10745 || distinguishes numericPairs b10745 || distinguishes area38Feature b10745) = true := by
  rw [baseline10745, Bool.true_or]

def b10746 : Bucket := ([6665, 411, 1664], [[9, 9, 5, 5, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10746 : b10746.2.all (fun w => decide (numericShortKey w = b10746.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10746 : (mixedCheck b10746 || distinguishes numericPairs b10746) = true := by
  rw [show mixedCheck b10746 = true from (numericMixedCheck_eq b10746).symm.trans (by decide +kernel : numericMixedCheck b10746 = true), Bool.true_or]

private theorem pass10746 : (mixedCheck b10746 || distinguishes numericPairs b10746 || distinguishes area38Feature b10746) = true := by
  rw [baseline10746, Bool.true_or]

def b10747 : Bucket := ([6666, 431, 1826], [[11, 7, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10747 : b10747.2.all (fun w => decide (numericShortKey w = b10747.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10747 : (mixedCheck b10747 || distinguishes numericPairs b10747) = true := by
  rw [show mixedCheck b10747 = true from (numericMixedCheck_eq b10747).symm.trans (by decide +kernel : numericMixedCheck b10747 = true), Bool.true_or]

private theorem pass10747 : (mixedCheck b10747 || distinguishes numericPairs b10747 || distinguishes area38Feature b10747) = true := by
  rw [baseline10747, Bool.true_or]

def b10748 : Bucket := ([6667, 385, 1493], [[8, 7, 5, 4, 4, 4, 3, 1, 1, 1]])

private theorem hs10748 : b10748.2.all (fun w => decide (numericShortKey w = b10748.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10748 : (mixedCheck b10748 || distinguishes numericPairs b10748) = true := by
  rw [show mixedCheck b10748 = true from (numericMixedCheck_eq b10748).symm.trans (by decide +kernel : numericMixedCheck b10748 = true), Bool.true_or]

private theorem pass10748 : (mixedCheck b10748 || distinguishes numericPairs b10748 || distinguishes area38Feature b10748) = true := by
  rw [baseline10748, Bool.true_or]

def b10749 : Bucket := ([6667, 400, 1611], [[10, 5, 4, 4, 3, 3, 3, 3, 1, 1, 1]])

private theorem hs10749 : b10749.2.all (fun w => decide (numericShortKey w = b10749.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10749 : (mixedCheck b10749 || distinguishes numericPairs b10749) = true := by
  rw [show mixedCheck b10749 = true from (numericMixedCheck_eq b10749).symm.trans (by decide +kernel : numericMixedCheck b10749 = true), Bool.true_or]

private theorem pass10749 : (mixedCheck b10749 || distinguishes numericPairs b10749 || distinguishes area38Feature b10749) = true := by
  rw [baseline10749, Bool.true_or]

def b10750 : Bucket := ([6667, 403, 1618], [[10, 5, 5, 4, 3, 3, 2, 2, 2, 2], [10, 10, 6, 4, 3, 1, 1, 1, 1, 1]])

private theorem hs10750 : b10750.2.all (fun w => decide (numericShortKey w = b10750.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10750 : (mixedCheck b10750 || distinguishes numericPairs b10750) = true := by
  rw [show mixedCheck b10750 = true from (numericMixedCheck_eq b10750).symm.trans (by decide +kernel : numericMixedCheck b10750 = true), Bool.true_or]

private theorem pass10750 : (mixedCheck b10750 || distinguishes numericPairs b10750 || distinguishes area38Feature b10750) = true := by
  rw [baseline10750, Bool.true_or]

def b10751 : Bucket := ([6668, 401, 1582], [[7, 7, 6, 4, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs10751 : b10751.2.all (fun w => decide (numericShortKey w = b10751.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10751 : (mixedCheck b10751 || distinguishes numericPairs b10751) = true := by
  rw [show mixedCheck b10751 = true from (numericMixedCheck_eq b10751).symm.trans (by decide +kernel : numericMixedCheck b10751 = true), Bool.true_or]

private theorem pass10751 : (mixedCheck b10751 || distinguishes numericPairs b10751 || distinguishes area38Feature b10751) = true := by
  rw [baseline10751, Bool.true_or]

def chunk83 : List Bucket := [b10624, b10625, b10626, b10627, b10628, b10629, b10630, b10631, b10632, b10633, b10634, b10635, b10636, b10637, b10638, b10639, b10640, b10641, b10642, b10643, b10644, b10645, b10646, b10647, b10648, b10649, b10650, b10651, b10652, b10653, b10654, b10655, b10656, b10657, b10658, b10659, b10660, b10661, b10662, b10663, b10664, b10665, b10666, b10667, b10668, b10669, b10670, b10671, b10672, b10673, b10674, b10675, b10676, b10677, b10678, b10679, b10680, b10681, b10682, b10683, b10684, b10685, b10686, b10687, b10688, b10689, b10690, b10691, b10692, b10693, b10694, b10695, b10696, b10697, b10698, b10699, b10700, b10701, b10702, b10703, b10704, b10705, b10706, b10707, b10708, b10709, b10710, b10711, b10712, b10713, b10714, b10715, b10716, b10717, b10718, b10719, b10720, b10721, b10722, b10723, b10724, b10725, b10726, b10727, b10728, b10729, b10730, b10731, b10732, b10733, b10734, b10735, b10736, b10737, b10738, b10739, b10740, b10741, b10742, b10743, b10744, b10745, b10746, b10747, b10748, b10749, b10750, b10751]

theorem chunk83_checks : chunk83.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes area38Feature g) = true := by
  simp only [chunk83, List.all_cons, List.all_nil, Bool.true_and, pass10624, pass10625, pass10626, pass10627, pass10628, pass10629, pass10630, pass10631, pass10632, pass10633, pass10634, pass10635, pass10636, pass10637, pass10638, pass10639, pass10640, pass10641, pass10642, pass10643, pass10644, pass10645, pass10646, pass10647, pass10648, pass10649, pass10650, pass10651, pass10652, pass10653, pass10654, pass10655, pass10656, pass10657, pass10658, pass10659, pass10660, pass10661, pass10662, pass10663, pass10664, pass10665, pass10666, pass10667, pass10668, pass10669, pass10670, pass10671, pass10672, pass10673, pass10674, pass10675, pass10676, pass10677, pass10678, pass10679, pass10680, pass10681, pass10682, pass10683, pass10684, pass10685, pass10686, pass10687, pass10688, pass10689, pass10690, pass10691, pass10692, pass10693, pass10694, pass10695, pass10696, pass10697, pass10698, pass10699, pass10700, pass10701, pass10702, pass10703, pass10704, pass10705, pass10706, pass10707, pass10708, pass10709, pass10710, pass10711, pass10712, pass10713, pass10714, pass10715, pass10716, pass10717, pass10718, pass10719, pass10720, pass10721, pass10722, pass10723, pass10724, pass10725, pass10726, pass10727, pass10728, pass10729, pass10730, pass10731, pass10732, pass10733, pass10734, pass10735, pass10736, pass10737, pass10738, pass10739, pass10740, pass10741, pass10742, pass10743, pass10744, pass10745, pass10746, pass10747, pass10748, pass10749, pass10750, pass10751]

theorem chunk83_keys : chunk83.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk83, List.all_cons, List.all_nil, Bool.true_and, hs10624, hs10625, hs10626, hs10627, hs10628, hs10629, hs10630, hs10631, hs10632, hs10633, hs10634, hs10635, hs10636, hs10637, hs10638, hs10639, hs10640, hs10641, hs10642, hs10643, hs10644, hs10645, hs10646, hs10647, hs10648, hs10649, hs10650, hs10651, hs10652, hs10653, hs10654, hs10655, hs10656, hs10657, hs10658, hs10659, hs10660, hs10661, hs10662, hs10663, hs10664, hs10665, hs10666, hs10667, hs10668, hs10669, hs10670, hs10671, hs10672, hs10673, hs10674, hs10675, hs10676, hs10677, hs10678, hs10679, hs10680, hs10681, hs10682, hs10683, hs10684, hs10685, hs10686, hs10687, hs10688, hs10689, hs10690, hs10691, hs10692, hs10693, hs10694, hs10695, hs10696, hs10697, hs10698, hs10699, hs10700, hs10701, hs10702, hs10703, hs10704, hs10705, hs10706, hs10707, hs10708, hs10709, hs10710, hs10711, hs10712, hs10713, hs10714, hs10715, hs10716, hs10717, hs10718, hs10719, hs10720, hs10721, hs10722, hs10723, hs10724, hs10725, hs10726, hs10727, hs10728, hs10729, hs10730, hs10731, hs10732, hs10733, hs10734, hs10735, hs10736, hs10737, hs10738, hs10739, hs10740, hs10741, hs10742, hs10743, hs10744, hs10745, hs10746, hs10747, hs10748, hs10749, hs10750, hs10751]

end AllDiagrams.NumericCompact38
