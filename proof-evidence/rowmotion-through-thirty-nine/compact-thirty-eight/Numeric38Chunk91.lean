import Area38Feature

import ListCornerPeriodComparison

import MemoKey

namespace AllDiagrams.NumericCompact38

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b11648 : Bucket := ([7252, 420, 1750], [[10, 8, 6, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11648 : b11648.2.all (fun w => decide (numericShortKey w = b11648.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11648 : (mixedCheck b11648 || distinguishes numericPairs b11648) = true := by
  rw [show mixedCheck b11648 = true from (numericMixedCheck_eq b11648).symm.trans (by decide +kernel : numericMixedCheck b11648 = true), Bool.true_or]

private theorem pass11648 : (mixedCheck b11648 || distinguishes numericPairs b11648 || distinguishes area38Feature b11648) = true := by
  rw [baseline11648, Bool.true_or]

def b11649 : Bucket := ([7253, 422, 1775], [[9, 6, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11649 : b11649.2.all (fun w => decide (numericShortKey w = b11649.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11649 : (mixedCheck b11649 || distinguishes numericPairs b11649) = true := by
  rw [show mixedCheck b11649 = true from (numericMixedCheck_eq b11649).symm.trans (by decide +kernel : numericMixedCheck b11649 = true), Bool.true_or]

private theorem pass11649 : (mixedCheck b11649 || distinguishes numericPairs b11649 || distinguishes area38Feature b11649) = true := by
  rw [baseline11649, Bool.true_or]

def b11650 : Bucket := ([7253, 428, 1793], [[10, 8, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11650 : b11650.2.all (fun w => decide (numericShortKey w = b11650.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11650 : (mixedCheck b11650 || distinguishes numericPairs b11650) = true := by
  rw [show mixedCheck b11650 = true from (numericMixedCheck_eq b11650).symm.trans (by decide +kernel : numericMixedCheck b11650 = true), Bool.true_or]

private theorem pass11650 : (mixedCheck b11650 || distinguishes numericPairs b11650 || distinguishes area38Feature b11650) = true := by
  rw [baseline11650, Bool.true_or]

def b11651 : Bucket := ([7254, 396, 1592], [[9, 7, 7, 5, 3, 3, 1, 1, 1, 1]])

private theorem hs11651 : b11651.2.all (fun w => decide (numericShortKey w = b11651.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11651 : (mixedCheck b11651 || distinguishes numericPairs b11651) = true := by
  rw [show mixedCheck b11651 = true from (numericMixedCheck_eq b11651).symm.trans (by decide +kernel : numericMixedCheck b11651 = true), Bool.true_or]

private theorem pass11651 : (mixedCheck b11651 || distinguishes numericPairs b11651 || distinguishes area38Feature b11651) = true := by
  rw [baseline11651, Bool.true_or]

def b11652 : Bucket := ([7254, 397, 1572], [[9, 7, 6, 5, 3, 2, 2, 2, 2], [9, 9, 5, 4, 4, 3, 2, 1, 1]])

private theorem hs11652 : b11652.2.all (fun w => decide (numericShortKey w = b11652.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11652 : (mixedCheck b11652 || distinguishes numericPairs b11652) = true := by
  rw [show mixedCheck b11652 = true from (numericMixedCheck_eq b11652).symm.trans (by decide +kernel : numericMixedCheck b11652 = true), Bool.true_or]

private theorem pass11652 : (mixedCheck b11652 || distinguishes numericPairs b11652 || distinguishes area38Feature b11652) = true := by
  rw [baseline11652, Bool.true_or]

def b11653 : Bucket := ([7254, 400, 1590], [[8, 8, 5, 4, 3, 3, 2, 2, 2, 1]])

private theorem hs11653 : b11653.2.all (fun w => decide (numericShortKey w = b11653.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11653 : (mixedCheck b11653 || distinguishes numericPairs b11653) = true := by
  rw [show mixedCheck b11653 = true from (numericMixedCheck_eq b11653).symm.trans (by decide +kernel : numericMixedCheck b11653 = true), Bool.true_or]

private theorem pass11653 : (mixedCheck b11653 || distinguishes numericPairs b11653 || distinguishes area38Feature b11653) = true := by
  rw [baseline11653, Bool.true_or]

def b11654 : Bucket := ([7254, 426, 1817], [[11, 7, 6, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11654 : b11654.2.all (fun w => decide (numericShortKey w = b11654.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11654 : (mixedCheck b11654 || distinguishes numericPairs b11654) = true := by
  rw [show mixedCheck b11654 = true from (numericMixedCheck_eq b11654).symm.trans (by decide +kernel : numericMixedCheck b11654 = true), Bool.true_or]

private theorem pass11654 : (mixedCheck b11654 || distinguishes numericPairs b11654 || distinguishes area38Feature b11654) = true := by
  rw [baseline11654, Bool.true_or]

def b11655 : Bucket := ([7255, 405, 1666], [[9, 5, 4, 4, 3, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs11655 : b11655.2.all (fun w => decide (numericShortKey w = b11655.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11655 : (mixedCheck b11655 || distinguishes numericPairs b11655) = true := by
  rw [show mixedCheck b11655 = true from (numericMixedCheck_eq b11655).symm.trans (by decide +kernel : numericMixedCheck b11655 = true), Bool.true_or]

private theorem pass11655 : (mixedCheck b11655 || distinguishes numericPairs b11655 || distinguishes area38Feature b11655) = true := by
  rw [baseline11655, Bool.true_or]

def b11656 : Bucket := ([7257, 420, 1771], [[11, 8, 5, 5, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11656 : b11656.2.all (fun w => decide (numericShortKey w = b11656.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11656 : (mixedCheck b11656 || distinguishes numericPairs b11656) = true := by
  rw [show mixedCheck b11656 = true from (numericMixedCheck_eq b11656).symm.trans (by decide +kernel : numericMixedCheck b11656 = true), Bool.true_or]

private theorem pass11656 : (mixedCheck b11656 || distinguishes numericPairs b11656 || distinguishes area38Feature b11656) = true := by
  rw [baseline11656, Bool.true_or]

def b11657 : Bucket := ([7259, 400, 1609], [[9, 9, 7, 4, 3, 2, 1, 1, 1, 1]])

private theorem hs11657 : b11657.2.all (fun w => decide (numericShortKey w = b11657.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11657 : (mixedCheck b11657 || distinguishes numericPairs b11657) = true := by
  rw [show mixedCheck b11657 = true from (numericMixedCheck_eq b11657).symm.trans (by decide +kernel : numericMixedCheck b11657 = true), Bool.true_or]

private theorem pass11657 : (mixedCheck b11657 || distinguishes numericPairs b11657 || distinguishes area38Feature b11657) = true := by
  rw [baseline11657, Bool.true_or]

def b11658 : Bucket := ([7259, 407, 1651], [[8, 7, 5, 3, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs11658 : b11658.2.all (fun w => decide (numericShortKey w = b11658.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11658 : (mixedCheck b11658 || distinguishes numericPairs b11658) = true := by
  rw [show mixedCheck b11658 = true from (numericMixedCheck_eq b11658).symm.trans (by decide +kernel : numericMixedCheck b11658 = true), Bool.true_or]

private theorem pass11658 : (mixedCheck b11658 || distinguishes numericPairs b11658 || distinguishes area38Feature b11658) = true := by
  rw [baseline11658, Bool.true_or]

def b11659 : Bucket := ([7261, 401, 1618], [[9, 9, 6, 4, 4, 2, 1, 1, 1, 1]])

private theorem hs11659 : b11659.2.all (fun w => decide (numericShortKey w = b11659.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11659 : (mixedCheck b11659 || distinguishes numericPairs b11659) = true := by
  rw [show mixedCheck b11659 = true from (numericMixedCheck_eq b11659).symm.trans (by decide +kernel : numericMixedCheck b11659 = true), Bool.true_or]

private theorem pass11659 : (mixedCheck b11659 || distinguishes numericPairs b11659 || distinguishes area38Feature b11659) = true := by
  rw [baseline11659, Bool.true_or]

def b11660 : Bucket := ([7261, 404, 1627], [[9, 8, 7, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs11660 : b11660.2.all (fun w => decide (numericShortKey w = b11660.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11660 : (mixedCheck b11660 || distinguishes numericPairs b11660) = true := by
  rw [show mixedCheck b11660 = true from (numericMixedCheck_eq b11660).symm.trans (by decide +kernel : numericMixedCheck b11660 = true), Bool.true_or]

private theorem pass11660 : (mixedCheck b11660 || distinguishes numericPairs b11660 || distinguishes area38Feature b11660) = true := by
  rw [baseline11660, Bool.true_or]

def b11661 : Bucket := ([7262, 400, 1621], [[8, 6, 5, 5, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs11661 : b11661.2.all (fun w => decide (numericShortKey w = b11661.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11661 : (mixedCheck b11661 || distinguishes numericPairs b11661) = true := by
  rw [show mixedCheck b11661 = true from (numericMixedCheck_eq b11661).symm.trans (by decide +kernel : numericMixedCheck b11661 = true), Bool.true_or]

private theorem pass11661 : (mixedCheck b11661 || distinguishes numericPairs b11661 || distinguishes area38Feature b11661) = true := by
  rw [baseline11661, Bool.true_or]

def b11662 : Bucket := ([7265, 395, 1556], [[8, 7, 7, 4, 3, 3, 2, 2, 1, 1]])

private theorem hs11662 : b11662.2.all (fun w => decide (numericShortKey w = b11662.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11662 : (mixedCheck b11662 || distinguishes numericPairs b11662) = true := by
  rw [show mixedCheck b11662 = true from (numericMixedCheck_eq b11662).symm.trans (by decide +kernel : numericMixedCheck b11662 = true), Bool.true_or]

private theorem pass11662 : (mixedCheck b11662 || distinguishes numericPairs b11662 || distinguishes area38Feature b11662) = true := by
  rw [baseline11662, Bool.true_or]

def b11663 : Bucket := ([7265, 407, 1676], [[8, 6, 4, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs11663 : b11663.2.all (fun w => decide (numericShortKey w = b11663.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11663 : (mixedCheck b11663 || distinguishes numericPairs b11663) = true := by
  rw [show mixedCheck b11663 = true from (numericMixedCheck_eq b11663).symm.trans (by decide +kernel : numericMixedCheck b11663 = true), Bool.true_or]

private theorem pass11663 : (mixedCheck b11663 || distinguishes numericPairs b11663 || distinguishes area38Feature b11663) = true := by
  rw [baseline11663, Bool.true_or]

def b11664 : Bucket := ([7265, 408, 1683], [[9, 5, 5, 4, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs11664 : b11664.2.all (fun w => decide (numericShortKey w = b11664.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11664 : (mixedCheck b11664 || distinguishes numericPairs b11664) = true := by
  rw [show mixedCheck b11664 = true from (numericMixedCheck_eq b11664).symm.trans (by decide +kernel : numericMixedCheck b11664 = true), Bool.true_or]

private theorem pass11664 : (mixedCheck b11664 || distinguishes numericPairs b11664 || distinguishes area38Feature b11664) = true := by
  rw [baseline11664, Bool.true_or]

def b11665 : Bucket := ([7265, 408, 1693], [[9, 5, 5, 4, 4, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs11665 : b11665.2.all (fun w => decide (numericShortKey w = b11665.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11665 : (mixedCheck b11665 || distinguishes numericPairs b11665) = true := by
  rw [show mixedCheck b11665 = true from (numericMixedCheck_eq b11665).symm.trans (by decide +kernel : numericMixedCheck b11665 = true), Bool.true_or]

private theorem pass11665 : (mixedCheck b11665 || distinguishes numericPairs b11665 || distinguishes area38Feature b11665) = true := by
  rw [baseline11665, Bool.true_or]

def b11666 : Bucket := ([7266, 403, 1627], [[9, 8, 4, 4, 3, 3, 3, 2, 1, 1]])

private theorem hs11666 : b11666.2.all (fun w => decide (numericShortKey w = b11666.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11666 : (mixedCheck b11666 || distinguishes numericPairs b11666) = true := by
  rw [show mixedCheck b11666 = true from (numericMixedCheck_eq b11666).symm.trans (by decide +kernel : numericMixedCheck b11666 = true), Bool.true_or]

private theorem pass11666 : (mixedCheck b11666 || distinguishes numericPairs b11666 || distinguishes area38Feature b11666) = true := by
  rw [baseline11666, Bool.true_or]

def b11667 : Bucket := ([7271, 404, 1640], [[9, 8, 6, 5, 2, 2, 2, 2, 1, 1]])

private theorem hs11667 : b11667.2.all (fun w => decide (numericShortKey w = b11667.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11667 : (mixedCheck b11667 || distinguishes numericPairs b11667) = true := by
  rw [show mixedCheck b11667 = true from (numericMixedCheck_eq b11667).symm.trans (by decide +kernel : numericMixedCheck b11667 = true), Bool.true_or]

private theorem pass11667 : (mixedCheck b11667 || distinguishes numericPairs b11667 || distinguishes area38Feature b11667) = true := by
  rw [baseline11667, Bool.true_or]

def b11668 : Bucket := ([7271, 406, 1666], [[10, 6, 6, 3, 3, 3, 3, 2, 1, 1], [10, 8, 7, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs11668 : b11668.2.all (fun w => decide (numericShortKey w = b11668.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11668 : (mixedCheck b11668 || distinguishes numericPairs b11668) = true := by
  rw [show mixedCheck b11668 = true from (numericMixedCheck_eq b11668).symm.trans (by decide +kernel : numericMixedCheck b11668 = true), Bool.true_or]

private theorem pass11668 : (mixedCheck b11668 || distinguishes numericPairs b11668 || distinguishes area38Feature b11668) = true := by
  rw [baseline11668, Bool.true_or]

def b11669 : Bucket := ([7271, 411, 1707], [[10, 7, 7, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs11669 : b11669.2.all (fun w => decide (numericShortKey w = b11669.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11669 : (mixedCheck b11669 || distinguishes numericPairs b11669) = true := by
  rw [show mixedCheck b11669 = true from (numericMixedCheck_eq b11669).symm.trans (by decide +kernel : numericMixedCheck b11669 = true), Bool.true_or]

private theorem pass11669 : (mixedCheck b11669 || distinguishes numericPairs b11669 || distinguishes area38Feature b11669) = true := by
  rw [baseline11669, Bool.true_or]

def b11670 : Bucket := ([7271, 423, 1769], [[9, 6, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11670 : b11670.2.all (fun w => decide (numericShortKey w = b11670.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11670 : (mixedCheck b11670 || distinguishes numericPairs b11670) = true := by
  rw [show mixedCheck b11670 = true from (numericMixedCheck_eq b11670).symm.trans (by decide +kernel : numericMixedCheck b11670 = true), Bool.true_or]

private theorem pass11670 : (mixedCheck b11670 || distinguishes numericPairs b11670 || distinguishes area38Feature b11670) = true := by
  rw [baseline11670, Bool.true_or]

def b11671 : Bucket := ([7272, 397, 1581], [[9, 7, 5, 5, 3, 3, 2, 2, 2], [9, 9, 6, 4, 4, 2, 2, 1, 1]])

private theorem hs11671 : b11671.2.all (fun w => decide (numericShortKey w = b11671.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11671 : (mixedCheck b11671 || distinguishes numericPairs b11671) = true := by
  rw [show mixedCheck b11671 = true from (numericMixedCheck_eq b11671).symm.trans (by decide +kernel : numericMixedCheck b11671 = true), Bool.true_or]

private theorem pass11671 : (mixedCheck b11671 || distinguishes numericPairs b11671 || distinguishes area38Feature b11671) = true := by
  rw [baseline11671, Bool.true_or]

def b11672 : Bucket := ([7272, 420, 1776], [[9, 5, 5, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11672 : b11672.2.all (fun w => decide (numericShortKey w = b11672.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11672 : (mixedCheck b11672 || distinguishes numericPairs b11672) = true := by
  rw [show mixedCheck b11672 = true from (numericMixedCheck_eq b11672).symm.trans (by decide +kernel : numericMixedCheck b11672 = true), Bool.true_or]

private theorem pass11672 : (mixedCheck b11672 || distinguishes numericPairs b11672 || distinguishes area38Feature b11672) = true := by
  rw [baseline11672, Bool.true_or]

def b11673 : Bucket := ([7273, 393, 1578], [[9, 6, 6, 4, 4, 4, 2, 1, 1, 1]])

private theorem hs11673 : b11673.2.all (fun w => decide (numericShortKey w = b11673.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11673 : (mixedCheck b11673 || distinguishes numericPairs b11673) = true := by
  rw [show mixedCheck b11673 = true from (numericMixedCheck_eq b11673).symm.trans (by decide +kernel : numericMixedCheck b11673 = true), Bool.true_or]

private theorem pass11673 : (mixedCheck b11673 || distinguishes numericPairs b11673 || distinguishes area38Feature b11673) = true := by
  rw [baseline11673, Bool.true_or]

def b11674 : Bucket := ([7273, 406, 1651], [[7, 7, 5, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs11674 : b11674.2.all (fun w => decide (numericShortKey w = b11674.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11674 : (mixedCheck b11674 || distinguishes numericPairs b11674) = true := by
  rw [show mixedCheck b11674 = true from (numericMixedCheck_eq b11674).symm.trans (by decide +kernel : numericMixedCheck b11674 = true), Bool.true_or]

private theorem pass11674 : (mixedCheck b11674 || distinguishes numericPairs b11674 || distinguishes area38Feature b11674) = true := by
  rw [baseline11674, Bool.true_or]

def b11675 : Bucket := ([7273, 409, 1692], [[10, 8, 7, 4, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs11675 : b11675.2.all (fun w => decide (numericShortKey w = b11675.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11675 : (mixedCheck b11675 || distinguishes numericPairs b11675) = true := by
  rw [show mixedCheck b11675 = true from (numericMixedCheck_eq b11675).symm.trans (by decide +kernel : numericMixedCheck b11675 = true), Bool.true_or]

private theorem pass11675 : (mixedCheck b11675 || distinguishes numericPairs b11675 || distinguishes area38Feature b11675) = true := by
  rw [baseline11675, Bool.true_or]

def b11676 : Bucket := ([7275, 413, 1699], [[10, 10, 5, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs11676 : b11676.2.all (fun w => decide (numericShortKey w = b11676.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11676 : (mixedCheck b11676 || distinguishes numericPairs b11676) = true := by
  rw [show mixedCheck b11676 = true from (numericMixedCheck_eq b11676).symm.trans (by decide +kernel : numericMixedCheck b11676 = true), Bool.true_or]

private theorem pass11676 : (mixedCheck b11676 || distinguishes numericPairs b11676 || distinguishes area38Feature b11676) = true := by
  rw [baseline11676, Bool.true_or]

def b11677 : Bucket := ([7275, 415, 1716], [[8, 8, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs11677 : b11677.2.all (fun w => decide (numericShortKey w = b11677.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11677 : (mixedCheck b11677 || distinguishes numericPairs b11677) = true := by
  rw [show mixedCheck b11677 = true from (numericMixedCheck_eq b11677).symm.trans (by decide +kernel : numericMixedCheck b11677 = true), Bool.true_or]

private theorem pass11677 : (mixedCheck b11677 || distinguishes numericPairs b11677 || distinguishes area38Feature b11677) = true := by
  rw [baseline11677, Bool.true_or]

def b11678 : Bucket := ([7275, 433, 1857], [[13, 5, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1], [13, 8, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11678 : b11678.2.all (fun w => decide (numericShortKey w = b11678.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11678 : (mixedCheck b11678 || distinguishes numericPairs b11678) = true := by
  rw [show mixedCheck b11678 = true from (numericMixedCheck_eq b11678).symm.trans (by decide +kernel : numericMixedCheck b11678 = true), Bool.true_or]

private theorem pass11678 : (mixedCheck b11678 || distinguishes numericPairs b11678 || distinguishes area38Feature b11678) = true := by
  rw [baseline11678, Bool.true_or]

def b11679 : Bucket := ([7277, 399, 1628], [[9, 6, 4, 4, 4, 4, 2, 2, 1, 1, 1]])

private theorem hs11679 : b11679.2.all (fun w => decide (numericShortKey w = b11679.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11679 : (mixedCheck b11679 || distinguishes numericPairs b11679) = true := by
  rw [show mixedCheck b11679 = true from (numericMixedCheck_eq b11679).symm.trans (by decide +kernel : numericMixedCheck b11679 = true), Bool.true_or]

private theorem pass11679 : (mixedCheck b11679 || distinguishes numericPairs b11679 || distinguishes area38Feature b11679) = true := by
  rw [baseline11679, Bool.true_or]

def b11680 : Bucket := ([7277, 407, 1661], [[10, 7, 4, 3, 3, 3, 3, 2, 2, 1], [10, 9, 7, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs11680 : b11680.2.all (fun w => decide (numericShortKey w = b11680.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11680 : (mixedCheck b11680 || distinguishes numericPairs b11680) = true := by
  rw [show mixedCheck b11680 = true from (numericMixedCheck_eq b11680).symm.trans (by decide +kernel : numericMixedCheck b11680 = true), Bool.true_or]

private theorem pass11680 : (mixedCheck b11680 || distinguishes numericPairs b11680 || distinguishes area38Feature b11680) = true := by
  rw [baseline11680, Bool.true_or]

def b11681 : Bucket := ([7277, 409, 1665], [[9, 7, 5, 4, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs11681 : b11681.2.all (fun w => decide (numericShortKey w = b11681.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11681 : (mixedCheck b11681 || distinguishes numericPairs b11681) = true := by
  rw [show mixedCheck b11681 = true from (numericMixedCheck_eq b11681).symm.trans (by decide +kernel : numericMixedCheck b11681 = true), Bool.true_or]

private theorem pass11681 : (mixedCheck b11681 || distinguishes numericPairs b11681 || distinguishes area38Feature b11681) = true := by
  rw [baseline11681, Bool.true_or]

def b11682 : Bucket := ([7278, 398, 1589], [[8, 7, 7, 5, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs11682 : b11682.2.all (fun w => decide (numericShortKey w = b11682.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11682 : (mixedCheck b11682 || distinguishes numericPairs b11682) = true := by
  rw [show mixedCheck b11682 = true from (numericMixedCheck_eq b11682).symm.trans (by decide +kernel : numericMixedCheck b11682 = true), Bool.true_or]

private theorem pass11682 : (mixedCheck b11682 || distinguishes numericPairs b11682 || distinguishes area38Feature b11682) = true := by
  rw [baseline11682, Bool.true_or]

def b11683 : Bucket := ([7280, 401, 1640], [[9, 5, 5, 4, 3, 3, 3, 2, 2, 1, 1]])

private theorem hs11683 : b11683.2.all (fun w => decide (numericShortKey w = b11683.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11683 : (mixedCheck b11683 || distinguishes numericPairs b11683) = true := by
  rw [show mixedCheck b11683 = true from (numericMixedCheck_eq b11683).symm.trans (by decide +kernel : numericMixedCheck b11683 = true), Bool.true_or]

private theorem pass11683 : (mixedCheck b11683 || distinguishes numericPairs b11683 || distinguishes area38Feature b11683) = true := by
  rw [baseline11683, Bool.true_or]

def b11684 : Bucket := ([7280, 410, 1697], [[8, 5, 5, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs11684 : b11684.2.all (fun w => decide (numericShortKey w = b11684.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11684 : (mixedCheck b11684 || distinguishes numericPairs b11684) = true := by
  rw [show mixedCheck b11684 = true from (numericMixedCheck_eq b11684).symm.trans (by decide +kernel : numericMixedCheck b11684 = true), Bool.true_or]

private theorem pass11684 : (mixedCheck b11684 || distinguishes numericPairs b11684 || distinguishes area38Feature b11684) = true := by
  rw [baseline11684, Bool.true_or]

def b11685 : Bucket := ([7281, 419, 1742], [[10, 7, 7, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11685 : b11685.2.all (fun w => decide (numericShortKey w = b11685.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11685 : (mixedCheck b11685 || distinguishes numericPairs b11685) = true := by
  rw [show mixedCheck b11685 = true from (numericMixedCheck_eq b11685).symm.trans (by decide +kernel : numericMixedCheck b11685 = true), Bool.true_or]

private theorem pass11685 : (mixedCheck b11685 || distinguishes numericPairs b11685 || distinguishes area38Feature b11685) = true := by
  rw [baseline11685, Bool.true_or]

def b11686 : Bucket := ([7281, 421, 1786], [[10, 6, 6, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11686 : b11686.2.all (fun w => decide (numericShortKey w = b11686.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11686 : (mixedCheck b11686 || distinguishes numericPairs b11686) = true := by
  rw [show mixedCheck b11686 = true from (numericMixedCheck_eq b11686).symm.trans (by decide +kernel : numericMixedCheck b11686 = true), Bool.true_or]

private theorem pass11686 : (mixedCheck b11686 || distinguishes numericPairs b11686 || distinguishes area38Feature b11686) = true := by
  rw [baseline11686, Bool.true_or]

def b11687 : Bucket := ([7281, 430, 1840], [[11, 7, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11687 : b11687.2.all (fun w => decide (numericShortKey w = b11687.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11687 : (mixedCheck b11687 || distinguishes numericPairs b11687) = true := by
  rw [show mixedCheck b11687 = true from (numericMixedCheck_eq b11687).symm.trans (by decide +kernel : numericMixedCheck b11687 = true), Bool.true_or]

private theorem pass11687 : (mixedCheck b11687 || distinguishes numericPairs b11687 || distinguishes area38Feature b11687) = true := by
  rw [baseline11687, Bool.true_or]

def b11688 : Bucket := ([7281, 431, 1867], [[12, 5, 5, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11688 : b11688.2.all (fun w => decide (numericShortKey w = b11688.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11688 : (mixedCheck b11688 || distinguishes numericPairs b11688) = true := by
  rw [show mixedCheck b11688 = true from (numericMixedCheck_eq b11688).symm.trans (by decide +kernel : numericMixedCheck b11688 = true), Bool.true_or]

private theorem pass11688 : (mixedCheck b11688 || distinguishes numericPairs b11688 || distinguishes area38Feature b11688) = true := by
  rw [baseline11688, Bool.true_or]

def b11689 : Bucket := ([7283, 390, 1559], [[9, 6, 5, 5, 5, 3, 2, 1, 1, 1]])

private theorem hs11689 : b11689.2.all (fun w => decide (numericShortKey w = b11689.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11689 : (mixedCheck b11689 || distinguishes numericPairs b11689) = true := by
  rw [show mixedCheck b11689 = true from (numericMixedCheck_eq b11689).symm.trans (by decide +kernel : numericMixedCheck b11689 = true), Bool.true_or]

private theorem pass11689 : (mixedCheck b11689 || distinguishes numericPairs b11689 || distinguishes area38Feature b11689) = true := by
  rw [baseline11689, Bool.true_or]

def b11690 : Bucket := ([7283, 417, 1708], [[8, 7, 5, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11690 : b11690.2.all (fun w => decide (numericShortKey w = b11690.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11690 : (mixedCheck b11690 || distinguishes numericPairs b11690) = true := by
  rw [show mixedCheck b11690 = true from (numericMixedCheck_eq b11690).symm.trans (by decide +kernel : numericMixedCheck b11690 = true), Bool.true_or]

private theorem pass11690 : (mixedCheck b11690 || distinguishes numericPairs b11690 || distinguishes area38Feature b11690) = true := by
  rw [baseline11690, Bool.true_or]

def b11691 : Bucket := ([7283, 431, 1861], [[12, 5, 5, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs11691 : b11691.2.all (fun w => decide (numericShortKey w = b11691.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11691 : (mixedCheck b11691 || distinguishes numericPairs b11691) = true := by
  rw [show mixedCheck b11691 = true from (numericMixedCheck_eq b11691).symm.trans (by decide +kernel : numericMixedCheck b11691 = true), Bool.true_or]

private theorem pass11691 : (mixedCheck b11691 || distinguishes numericPairs b11691 || distinguishes area38Feature b11691) = true := by
  rw [baseline11691, Bool.true_or]

def b11692 : Bucket := ([7284, 393, 1559], [[8, 7, 5, 5, 3, 3, 3, 2, 1, 1]])

private theorem hs11692 : b11692.2.all (fun w => decide (numericShortKey w = b11692.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11692 : (mixedCheck b11692 || distinguishes numericPairs b11692) = true := by
  rw [show mixedCheck b11692 = true from (numericMixedCheck_eq b11692).symm.trans (by decide +kernel : numericMixedCheck b11692 = true), Bool.true_or]

private theorem pass11692 : (mixedCheck b11692 || distinguishes numericPairs b11692 || distinguishes area38Feature b11692) = true := by
  rw [baseline11692, Bool.true_or]

def b11693 : Bucket := ([7284, 414, 1719], [[9, 8, 6, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs11693 : b11693.2.all (fun w => decide (numericShortKey w = b11693.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11693 : (mixedCheck b11693 || distinguishes numericPairs b11693) = true := by
  rw [show mixedCheck b11693 = true from (numericMixedCheck_eq b11693).symm.trans (by decide +kernel : numericMixedCheck b11693 = true), Bool.true_or]

private theorem pass11693 : (mixedCheck b11693 || distinguishes numericPairs b11693 || distinguishes area38Feature b11693) = true := by
  rw [baseline11693, Bool.true_or]

def b11694 : Bucket := ([7285, 411, 1684], [[9, 9, 4, 4, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs11694 : b11694.2.all (fun w => decide (numericShortKey w = b11694.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11694 : (mixedCheck b11694 || distinguishes numericPairs b11694) = true := by
  rw [show mixedCheck b11694 = true from (numericMixedCheck_eq b11694).symm.trans (by decide +kernel : numericMixedCheck b11694 = true), Bool.true_or]

private theorem pass11694 : (mixedCheck b11694 || distinguishes numericPairs b11694 || distinguishes area38Feature b11694) = true := by
  rw [baseline11694, Bool.true_or]

def b11695 : Bucket := ([7286, 420, 1766], [[9, 7, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11695 : b11695.2.all (fun w => decide (numericShortKey w = b11695.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11695 : (mixedCheck b11695 || distinguishes numericPairs b11695) = true := by
  rw [show mixedCheck b11695 = true from (numericMixedCheck_eq b11695).symm.trans (by decide +kernel : numericMixedCheck b11695 = true), Bool.true_or]

private theorem pass11695 : (mixedCheck b11695 || distinguishes numericPairs b11695 || distinguishes area38Feature b11695) = true := by
  rw [baseline11695, Bool.true_or]

def b11696 : Bucket := ([7287, 396, 1580], [[8, 8, 6, 5, 3, 3, 2, 1, 1, 1]])

private theorem hs11696 : b11696.2.all (fun w => decide (numericShortKey w = b11696.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11696 : (mixedCheck b11696 || distinguishes numericPairs b11696) = true := by
  rw [show mixedCheck b11696 = true from (numericMixedCheck_eq b11696).symm.trans (by decide +kernel : numericMixedCheck b11696 = true), Bool.true_or]

private theorem pass11696 : (mixedCheck b11696 || distinguishes numericPairs b11696 || distinguishes area38Feature b11696) = true := by
  rw [baseline11696, Bool.true_or]

def b11697 : Bucket := ([7287, 399, 1625], [[8, 6, 4, 4, 4, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs11697 : b11697.2.all (fun w => decide (numericShortKey w = b11697.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11697 : (mixedCheck b11697 || distinguishes numericPairs b11697) = true := by
  rw [show mixedCheck b11697 = true from (numericMixedCheck_eq b11697).symm.trans (by decide +kernel : numericMixedCheck b11697 = true), Bool.true_or]

private theorem pass11697 : (mixedCheck b11697 || distinguishes numericPairs b11697 || distinguishes area38Feature b11697) = true := by
  rw [baseline11697, Bool.true_or]

def b11698 : Bucket := ([7288, 431, 1843], [[11, 6, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11698 : b11698.2.all (fun w => decide (numericShortKey w = b11698.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11698 : (mixedCheck b11698 || distinguishes numericPairs b11698) = true := by
  rw [show mixedCheck b11698 = true from (numericMixedCheck_eq b11698).symm.trans (by decide +kernel : numericMixedCheck b11698 = true), Bool.true_or]

private theorem pass11698 : (mixedCheck b11698 || distinguishes numericPairs b11698 || distinguishes area38Feature b11698) = true := by
  rw [baseline11698, Bool.true_or]

def b11699 : Bucket := ([7289, 428, 1835], [[11, 5, 5, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11699 : b11699.2.all (fun w => decide (numericShortKey w = b11699.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11699 : (mixedCheck b11699 || distinguishes numericPairs b11699) = true := by
  rw [show mixedCheck b11699 = true from (numericMixedCheck_eq b11699).symm.trans (by decide +kernel : numericMixedCheck b11699 = true), Bool.true_or]

private theorem pass11699 : (mixedCheck b11699 || distinguishes numericPairs b11699 || distinguishes area38Feature b11699) = true := by
  rw [baseline11699, Bool.true_or]

def b11700 : Bucket := ([7290, 407, 1682], [[8, 5, 4, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs11700 : b11700.2.all (fun w => decide (numericShortKey w = b11700.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11700 : (mixedCheck b11700 || distinguishes numericPairs b11700) = true := by
  rw [show mixedCheck b11700 = true from (numericMixedCheck_eq b11700).symm.trans (by decide +kernel : numericMixedCheck b11700 = true), Bool.true_or]

private theorem pass11700 : (mixedCheck b11700 || distinguishes numericPairs b11700 || distinguishes area38Feature b11700) = true := by
  rw [baseline11700, Bool.true_or]

def b11701 : Bucket := ([7291, 415, 1727], [[10, 9, 4, 4, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs11701 : b11701.2.all (fun w => decide (numericShortKey w = b11701.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11701 : (mixedCheck b11701 || distinguishes numericPairs b11701) = true := by
  rw [show mixedCheck b11701 = true from (numericMixedCheck_eq b11701).symm.trans (by decide +kernel : numericMixedCheck b11701 = true), Bool.true_or]

private theorem pass11701 : (mixedCheck b11701 || distinguishes numericPairs b11701 || distinguishes area38Feature b11701) = true := by
  rw [baseline11701, Bool.true_or]

def b11702 : Bucket := ([7291, 415, 1747], [[10, 5, 4, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs11702 : b11702.2.all (fun w => decide (numericShortKey w = b11702.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11702 : (mixedCheck b11702 || distinguishes numericPairs b11702) = true := by
  rw [show mixedCheck b11702 = true from (numericMixedCheck_eq b11702).symm.trans (by decide +kernel : numericMixedCheck b11702 = true), Bool.true_or]

private theorem pass11702 : (mixedCheck b11702 || distinguishes numericPairs b11702 || distinguishes area38Feature b11702) = true := by
  rw [baseline11702, Bool.true_or]

def b11703 : Bucket := ([7292, 397, 1609], [[9, 6, 5, 5, 5, 2, 2, 1, 1, 1, 1]])

private theorem hs11703 : b11703.2.all (fun w => decide (numericShortKey w = b11703.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11703 : (mixedCheck b11703 || distinguishes numericPairs b11703) = true := by
  rw [show mixedCheck b11703 = true from (numericMixedCheck_eq b11703).symm.trans (by decide +kernel : numericMixedCheck b11703 = true), Bool.true_or]

private theorem pass11703 : (mixedCheck b11703 || distinguishes numericPairs b11703 || distinguishes area38Feature b11703) = true := by
  rw [baseline11703, Bool.true_or]

def b11704 : Bucket := ([7292, 414, 1718], [[9, 6, 5, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs11704 : b11704.2.all (fun w => decide (numericShortKey w = b11704.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11704 : (mixedCheck b11704 || distinguishes numericPairs b11704) = true := by
  rw [show mixedCheck b11704 = true from (numericMixedCheck_eq b11704).symm.trans (by decide +kernel : numericMixedCheck b11704 = true), Bool.true_or]

private theorem pass11704 : (mixedCheck b11704 || distinguishes numericPairs b11704 || distinguishes area38Feature b11704) = true := by
  rw [baseline11704, Bool.true_or]

def b11705 : Bucket := ([7294, 413, 1700], [[8, 7, 6, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs11705 : b11705.2.all (fun w => decide (numericShortKey w = b11705.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11705 : (mixedCheck b11705 || distinguishes numericPairs b11705) = true := by
  rw [show mixedCheck b11705 = true from (numericMixedCheck_eq b11705).symm.trans (by decide +kernel : numericMixedCheck b11705 = true), Bool.true_or]

private theorem pass11705 : (mixedCheck b11705 || distinguishes numericPairs b11705 || distinguishes area38Feature b11705) = true := by
  rw [baseline11705, Bool.true_or]

def b11706 : Bucket := ([7294, 422, 1784], [[10, 6, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11706 : b11706.2.all (fun w => decide (numericShortKey w = b11706.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11706 : (mixedCheck b11706 || distinguishes numericPairs b11706) = true := by
  rw [show mixedCheck b11706 = true from (numericMixedCheck_eq b11706).symm.trans (by decide +kernel : numericMixedCheck b11706 = true), Bool.true_or]

private theorem pass11706 : (mixedCheck b11706 || distinguishes numericPairs b11706 || distinguishes area38Feature b11706) = true := by
  rw [baseline11706, Bool.true_or]

def b11707 : Bucket := ([7295, 396, 1580], [[8, 8, 6, 4, 4, 3, 2, 1, 1, 1]])

private theorem hs11707 : b11707.2.all (fun w => decide (numericShortKey w = b11707.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11707 : (mixedCheck b11707 || distinguishes numericPairs b11707) = true := by
  rw [show mixedCheck b11707 = true from (numericMixedCheck_eq b11707).symm.trans (by decide +kernel : numericMixedCheck b11707 = true), Bool.true_or]

private theorem pass11707 : (mixedCheck b11707 || distinguishes numericPairs b11707 || distinguishes area38Feature b11707) = true := by
  rw [baseline11707, Bool.true_or]

def b11708 : Bucket := ([7296, 403, 1639], [[8, 6, 5, 3, 3, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs11708 : b11708.2.all (fun w => decide (numericShortKey w = b11708.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11708 : (mixedCheck b11708 || distinguishes numericPairs b11708) = true := by
  rw [show mixedCheck b11708 = true from (numericMixedCheck_eq b11708).symm.trans (by decide +kernel : numericMixedCheck b11708 = true), Bool.true_or]

private theorem pass11708 : (mixedCheck b11708 || distinguishes numericPairs b11708 || distinguishes area38Feature b11708) = true := by
  rw [baseline11708, Bool.true_or]

def b11709 : Bucket := ([7299, 411, 1702], [[8, 6, 4, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11709 : b11709.2.all (fun w => decide (numericShortKey w = b11709.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11709 : (mixedCheck b11709 || distinguishes numericPairs b11709) = true := by
  rw [show mixedCheck b11709 = true from (numericMixedCheck_eq b11709).symm.trans (by decide +kernel : numericMixedCheck b11709 = true), Bool.true_or]

private theorem pass11709 : (mixedCheck b11709 || distinguishes numericPairs b11709 || distinguishes area38Feature b11709) = true := by
  rw [baseline11709, Bool.true_or]

def b11710 : Bucket := ([7300, 407, 1659], [[9, 7, 4, 3, 3, 3, 2, 2, 2, 2, 1]])

private theorem hs11710 : b11710.2.all (fun w => decide (numericShortKey w = b11710.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11710 : (mixedCheck b11710 || distinguishes numericPairs b11710) = true := by
  rw [show mixedCheck b11710 = true from (numericMixedCheck_eq b11710).symm.trans (by decide +kernel : numericMixedCheck b11710 = true), Bool.true_or]

private theorem pass11710 : (mixedCheck b11710 || distinguishes numericPairs b11710 || distinguishes area38Feature b11710) = true := by
  rw [baseline11710, Bool.true_or]

def b11711 : Bucket := ([7300, 417, 1756], [[9, 5, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11711 : b11711.2.all (fun w => decide (numericShortKey w = b11711.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11711 : (mixedCheck b11711 || distinguishes numericPairs b11711) = true := by
  rw [show mixedCheck b11711 = true from (numericMixedCheck_eq b11711).symm.trans (by decide +kernel : numericMixedCheck b11711 = true), Bool.true_or]

private theorem pass11711 : (mixedCheck b11711 || distinguishes numericPairs b11711 || distinguishes area38Feature b11711) = true := by
  rw [baseline11711, Bool.true_or]

def b11712 : Bucket := ([7301, 394, 1580], [[9, 7, 7, 5, 4, 2, 1, 1, 1, 1]])

private theorem hs11712 : b11712.2.all (fun w => decide (numericShortKey w = b11712.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11712 : (mixedCheck b11712 || distinguishes numericPairs b11712) = true := by
  rw [show mixedCheck b11712 = true from (numericMixedCheck_eq b11712).symm.trans (by decide +kernel : numericMixedCheck b11712 = true), Bool.true_or]

private theorem pass11712 : (mixedCheck b11712 || distinguishes numericPairs b11712 || distinguishes area38Feature b11712) = true := by
  rw [baseline11712, Bool.true_or]

def b11713 : Bucket := ([7301, 420, 1760], [[11, 9, 6, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11713 : b11713.2.all (fun w => decide (numericShortKey w = b11713.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11713 : (mixedCheck b11713 || distinguishes numericPairs b11713) = true := by
  rw [show mixedCheck b11713 = true from (numericMixedCheck_eq b11713).symm.trans (by decide +kernel : numericMixedCheck b11713 = true), Bool.true_or]

private theorem pass11713 : (mixedCheck b11713 || distinguishes numericPairs b11713 || distinguishes area38Feature b11713) = true := by
  rw [baseline11713, Bool.true_or]

def b11714 : Bucket := ([7301, 426, 1820], [[10, 5, 5, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11714 : b11714.2.all (fun w => decide (numericShortKey w = b11714.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11714 : (mixedCheck b11714 || distinguishes numericPairs b11714) = true := by
  rw [show mixedCheck b11714 = true from (numericMixedCheck_eq b11714).symm.trans (by decide +kernel : numericMixedCheck b11714 = true), Bool.true_or]

private theorem pass11714 : (mixedCheck b11714 || distinguishes numericPairs b11714 || distinguishes area38Feature b11714) = true := by
  rw [baseline11714, Bool.true_or]

def b11715 : Bucket := ([7302, 405, 1673], [[9, 5, 4, 4, 4, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs11715 : b11715.2.all (fun w => decide (numericShortKey w = b11715.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11715 : (mixedCheck b11715 || distinguishes numericPairs b11715) = true := by
  rw [show mixedCheck b11715 = true from (numericMixedCheck_eq b11715).symm.trans (by decide +kernel : numericMixedCheck b11715 = true), Bool.true_or]

private theorem pass11715 : (mixedCheck b11715 || distinguishes numericPairs b11715 || distinguishes area38Feature b11715) = true := by
  rw [baseline11715, Bool.true_or]

def b11716 : Bucket := ([7302, 417, 1755], [[11, 5, 4, 3, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs11716 : b11716.2.all (fun w => decide (numericShortKey w = b11716.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11716 : (mixedCheck b11716 || distinguishes numericPairs b11716) = true := by
  rw [show mixedCheck b11716 = true from (numericMixedCheck_eq b11716).symm.trans (by decide +kernel : numericMixedCheck b11716 = true), Bool.true_or]

private theorem pass11716 : (mixedCheck b11716 || distinguishes numericPairs b11716 || distinguishes area38Feature b11716) = true := by
  rw [baseline11716, Bool.true_or]

def b11717 : Bucket := ([7303, 414, 1709], [[8, 6, 6, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11717 : b11717.2.all (fun w => decide (numericShortKey w = b11717.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11717 : (mixedCheck b11717 || distinguishes numericPairs b11717) = true := by
  rw [show mixedCheck b11717 = true from (numericMixedCheck_eq b11717).symm.trans (by decide +kernel : numericMixedCheck b11717 = true), Bool.true_or]

private theorem pass11717 : (mixedCheck b11717 || distinguishes numericPairs b11717 || distinguishes area38Feature b11717) = true := by
  rw [baseline11717, Bool.true_or]

def b11718 : Bucket := ([7304, 413, 1722], [[10, 5, 4, 4, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs11718 : b11718.2.all (fun w => decide (numericShortKey w = b11718.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11718 : (mixedCheck b11718 || distinguishes numericPairs b11718) = true := by
  rw [show mixedCheck b11718 = true from (numericMixedCheck_eq b11718).symm.trans (by decide +kernel : numericMixedCheck b11718 = true), Bool.true_or]

private theorem pass11718 : (mixedCheck b11718 || distinguishes numericPairs b11718 || distinguishes area38Feature b11718) = true := by
  rw [baseline11718, Bool.true_or]

def b11719 : Bucket := ([7305, 414, 1732], [[10, 7, 6, 5, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11719 : b11719.2.all (fun w => decide (numericShortKey w = b11719.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11719 : (mixedCheck b11719 || distinguishes numericPairs b11719) = true := by
  rw [show mixedCheck b11719 = true from (numericMixedCheck_eq b11719).symm.trans (by decide +kernel : numericMixedCheck b11719 = true), Bool.true_or]

private theorem pass11719 : (mixedCheck b11719 || distinguishes numericPairs b11719 || distinguishes area38Feature b11719) = true := by
  rw [baseline11719, Bool.true_or]

def b11720 : Bucket := ([7308, 412, 1697], [[8, 7, 6, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11720 : b11720.2.all (fun w => decide (numericShortKey w = b11720.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11720 : (mixedCheck b11720 || distinguishes numericPairs b11720) = true := by
  rw [show mixedCheck b11720 = true from (numericMixedCheck_eq b11720).symm.trans (by decide +kernel : numericMixedCheck b11720 = true), Bool.true_or]

private theorem pass11720 : (mixedCheck b11720 || distinguishes numericPairs b11720 || distinguishes area38Feature b11720) = true := by
  rw [baseline11720, Bool.true_or]

def b11721 : Bucket := ([7308, 417, 1758], [[9, 5, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11721 : b11721.2.all (fun w => decide (numericShortKey w = b11721.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11721 : (mixedCheck b11721 || distinguishes numericPairs b11721) = true := by
  rw [show mixedCheck b11721 = true from (numericMixedCheck_eq b11721).symm.trans (by decide +kernel : numericMixedCheck b11721 = true), Bool.true_or]

private theorem pass11721 : (mixedCheck b11721 || distinguishes numericPairs b11721 || distinguishes area38Feature b11721) = true := by
  rw [baseline11721, Bool.true_or]

def b11722 : Bucket := ([7308, 428, 1846], [[12, 5, 5, 4, 2, 2, 2, 2, 1, 1, 1, 1], [12, 8, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11722 : b11722.2.all (fun w => decide (numericShortKey w = b11722.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11722 : (mixedCheck b11722 || distinguishes numericPairs b11722) = true := by
  rw [show mixedCheck b11722 = true from (numericMixedCheck_eq b11722).symm.trans (by decide +kernel : numericMixedCheck b11722 = true), Bool.true_or]

private theorem pass11722 : (mixedCheck b11722 || distinguishes numericPairs b11722 || distinguishes area38Feature b11722) = true := by
  rw [baseline11722, Bool.true_or]

def b11723 : Bucket := ([7309, 398, 1604], [[8, 7, 5, 5, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs11723 : b11723.2.all (fun w => decide (numericShortKey w = b11723.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11723 : (mixedCheck b11723 || distinguishes numericPairs b11723) = true := by
  rw [show mixedCheck b11723 = true from (numericMixedCheck_eq b11723).symm.trans (by decide +kernel : numericMixedCheck b11723 = true), Bool.true_or]

private theorem pass11723 : (mixedCheck b11723 || distinguishes numericPairs b11723 || distinguishes area38Feature b11723) = true := by
  rw [baseline11723, Bool.true_or]

def b11724 : Bucket := ([7309, 416, 1755], [[10, 5, 4, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11724 : b11724.2.all (fun w => decide (numericShortKey w = b11724.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11724 : (mixedCheck b11724 || distinguishes numericPairs b11724) = true := by
  rw [show mixedCheck b11724 = true from (numericMixedCheck_eq b11724).symm.trans (by decide +kernel : numericMixedCheck b11724 = true), Bool.true_or]

private theorem pass11724 : (mixedCheck b11724 || distinguishes numericPairs b11724 || distinguishes area38Feature b11724) = true := by
  rw [baseline11724, Bool.true_or]

def b11725 : Bucket := ([7309, 422, 1764], [[9, 8, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11725 : b11725.2.all (fun w => decide (numericShortKey w = b11725.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11725 : (mixedCheck b11725 || distinguishes numericPairs b11725) = true := by
  rw [show mixedCheck b11725 = true from (numericMixedCheck_eq b11725).symm.trans (by decide +kernel : numericMixedCheck b11725 = true), Bool.true_or]

private theorem pass11725 : (mixedCheck b11725 || distinguishes numericPairs b11725 || distinguishes area38Feature b11725) = true := by
  rw [baseline11725, Bool.true_or]

def b11726 : Bucket := ([7309, 423, 1792], [[11, 9, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11726 : b11726.2.all (fun w => decide (numericShortKey w = b11726.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11726 : (mixedCheck b11726 || distinguishes numericPairs b11726) = true := by
  rw [show mixedCheck b11726 = true from (numericMixedCheck_eq b11726).symm.trans (by decide +kernel : numericMixedCheck b11726 = true), Bool.true_or]

private theorem pass11726 : (mixedCheck b11726 || distinguishes numericPairs b11726 || distinguishes area38Feature b11726) = true := by
  rw [baseline11726, Bool.true_or]

def b11727 : Bucket := ([7310, 394, 1560], [[9, 7, 7, 5, 3, 2, 2, 2, 1], [9, 8, 5, 4, 4, 3, 3, 1, 1]])

private theorem hs11727 : b11727.2.all (fun w => decide (numericShortKey w = b11727.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11727 : (mixedCheck b11727 || distinguishes numericPairs b11727) = true := by
  rw [show mixedCheck b11727 = true from (numericMixedCheck_eq b11727).symm.trans (by decide +kernel : numericMixedCheck b11727 = true), Bool.true_or]

private theorem pass11727 : (mixedCheck b11727 || distinguishes numericPairs b11727 || distinguishes area38Feature b11727) = true := by
  rw [baseline11727, Bool.true_or]

def b11728 : Bucket := ([7310, 414, 1710], [[9, 7, 6, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11728 : b11728.2.all (fun w => decide (numericShortKey w = b11728.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11728 : (mixedCheck b11728 || distinguishes numericPairs b11728) = true := by
  rw [show mixedCheck b11728 = true from (numericMixedCheck_eq b11728).symm.trans (by decide +kernel : numericMixedCheck b11728 = true), Bool.true_or]

private theorem pass11728 : (mixedCheck b11728 || distinguishes numericPairs b11728 || distinguishes area38Feature b11728) = true := by
  rw [baseline11728, Bool.true_or]

def b11729 : Bucket := ([7310, 418, 1734], [[8, 7, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11729 : b11729.2.all (fun w => decide (numericShortKey w = b11729.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11729 : (mixedCheck b11729 || distinguishes numericPairs b11729) = true := by
  rw [show mixedCheck b11729 = true from (numericMixedCheck_eq b11729).symm.trans (by decide +kernel : numericMixedCheck b11729 = true), Bool.true_or]

private theorem pass11729 : (mixedCheck b11729 || distinguishes numericPairs b11729 || distinguishes area38Feature b11729) = true := by
  rw [baseline11729, Bool.true_or]

def b11730 : Bucket := ([7311, 396, 1596], [[9, 6, 6, 5, 3, 3, 3, 1, 1, 1]])

private theorem hs11730 : b11730.2.all (fun w => decide (numericShortKey w = b11730.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11730 : (mixedCheck b11730 || distinguishes numericPairs b11730) = true := by
  rw [show mixedCheck b11730 = true from (numericMixedCheck_eq b11730).symm.trans (by decide +kernel : numericMixedCheck b11730 = true), Bool.true_or]

private theorem pass11730 : (mixedCheck b11730 || distinguishes numericPairs b11730 || distinguishes area38Feature b11730) = true := by
  rw [baseline11730, Bool.true_or]

def b11731 : Bucket := ([7311, 423, 1808], [[10, 5, 5, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11731 : b11731.2.all (fun w => decide (numericShortKey w = b11731.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11731 : (mixedCheck b11731 || distinguishes numericPairs b11731) = true := by
  rw [show mixedCheck b11731 = true from (numericMixedCheck_eq b11731).symm.trans (by decide +kernel : numericMixedCheck b11731 = true), Bool.true_or]

private theorem pass11731 : (mixedCheck b11731 || distinguishes numericPairs b11731 || distinguishes area38Feature b11731) = true := by
  rw [baseline11731, Bool.true_or]

def b11732 : Bucket := ([7311, 424, 1807], [[12, 5, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1], [12, 7, 5, 5, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11732 : b11732.2.all (fun w => decide (numericShortKey w = b11732.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11732 : (mixedCheck b11732 || distinguishes numericPairs b11732) = true := by
  rw [show mixedCheck b11732 = true from (numericMixedCheck_eq b11732).symm.trans (by decide +kernel : numericMixedCheck b11732 = true), Bool.true_or]

private theorem pass11732 : (mixedCheck b11732 || distinguishes numericPairs b11732 || distinguishes area38Feature b11732) = true := by
  rw [baseline11732, Bool.true_or]

def b11733 : Bucket := ([7312, 402, 1632], [[8, 6, 6, 4, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs11733 : b11733.2.all (fun w => decide (numericShortKey w = b11733.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11733 : (mixedCheck b11733 || distinguishes numericPairs b11733) = true := by
  rw [show mixedCheck b11733 = true from (numericMixedCheck_eq b11733).symm.trans (by decide +kernel : numericMixedCheck b11733 = true), Bool.true_or]

private theorem pass11733 : (mixedCheck b11733 || distinguishes numericPairs b11733 || distinguishes area38Feature b11733) = true := by
  rw [baseline11733, Bool.true_or]

def b11734 : Bucket := ([7312, 402, 1646], [[10, 7, 4, 4, 4, 4, 2, 1, 1, 1], [10, 7, 6, 6, 2, 2, 2, 1, 1, 1]])

private theorem hs11734 : b11734.2.all (fun w => decide (numericShortKey w = b11734.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11734 : (mixedCheck b11734 || distinguishes numericPairs b11734) = true := by
  rw [show mixedCheck b11734 = true from (numericMixedCheck_eq b11734).symm.trans (by decide +kernel : numericMixedCheck b11734 = true), Bool.true_or]

private theorem pass11734 : (mixedCheck b11734 || distinguishes numericPairs b11734 || distinguishes area38Feature b11734) = true := by
  rw [baseline11734, Bool.true_or]

def b11735 : Bucket := ([7313, 404, 1659], [[8, 5, 5, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs11735 : b11735.2.all (fun w => decide (numericShortKey w = b11735.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11735 : (mixedCheck b11735 || distinguishes numericPairs b11735) = true := by
  rw [show mixedCheck b11735 = true from (numericMixedCheck_eq b11735).symm.trans (by decide +kernel : numericMixedCheck b11735 = true), Bool.true_or]

private theorem pass11735 : (mixedCheck b11735 || distinguishes numericPairs b11735 || distinguishes area38Feature b11735) = true := by
  rw [baseline11735, Bool.true_or]

def b11736 : Bucket := ([7314, 410, 1684], [[8, 8, 4, 4, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs11736 : b11736.2.all (fun w => decide (numericShortKey w = b11736.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11736 : (mixedCheck b11736 || distinguishes numericPairs b11736) = true := by
  rw [show mixedCheck b11736 = true from (numericMixedCheck_eq b11736).symm.trans (by decide +kernel : numericMixedCheck b11736 = true), Bool.true_or]

private theorem pass11736 : (mixedCheck b11736 || distinguishes numericPairs b11736 || distinguishes area38Feature b11736) = true := by
  rw [baseline11736, Bool.true_or]

def b11737 : Bucket := ([7316, 400, 1611], [[7, 6, 5, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs11737 : b11737.2.all (fun w => decide (numericShortKey w = b11737.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11737 : (mixedCheck b11737 || distinguishes numericPairs b11737) = true := by
  rw [show mixedCheck b11737 = true from (numericMixedCheck_eq b11737).symm.trans (by decide +kernel : numericMixedCheck b11737 = true), Bool.true_or]

private theorem pass11737 : (mixedCheck b11737 || distinguishes numericPairs b11737 || distinguishes area38Feature b11737) = true := by
  rw [baseline11737, Bool.true_or]

def b11738 : Bucket := ([7316, 401, 1624], [[8, 6, 6, 5, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs11738 : b11738.2.all (fun w => decide (numericShortKey w = b11738.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11738 : (mixedCheck b11738 || distinguishes numericPairs b11738) = true := by
  rw [show mixedCheck b11738 = true from (numericMixedCheck_eq b11738).symm.trans (by decide +kernel : numericMixedCheck b11738 = true), Bool.true_or]

private theorem pass11738 : (mixedCheck b11738 || distinguishes numericPairs b11738 || distinguishes area38Feature b11738) = true := by
  rw [baseline11738, Bool.true_or]

def b11739 : Bucket := ([7317, 432, 1859], [[12, 5, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11739 : b11739.2.all (fun w => decide (numericShortKey w = b11739.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11739 : (mixedCheck b11739 || distinguishes numericPairs b11739) = true := by
  rw [show mixedCheck b11739 = true from (numericMixedCheck_eq b11739).symm.trans (by decide +kernel : numericMixedCheck b11739 = true), Bool.true_or]

private theorem pass11739 : (mixedCheck b11739 || distinguishes numericPairs b11739 || distinguishes area38Feature b11739) = true := by
  rw [baseline11739, Bool.true_or]

def b11740 : Bucket := ([7318, 401, 1622], [[9, 7, 4, 4, 3, 3, 3, 2, 2, 1]])

private theorem hs11740 : b11740.2.all (fun w => decide (numericShortKey w = b11740.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11740 : (mixedCheck b11740 || distinguishes numericPairs b11740) = true := by
  rw [show mixedCheck b11740 = true from (numericMixedCheck_eq b11740).symm.trans (by decide +kernel : numericMixedCheck b11740 = true), Bool.true_or]

private theorem pass11740 : (mixedCheck b11740 || distinguishes numericPairs b11740 || distinguishes area38Feature b11740) = true := by
  rw [baseline11740, Bool.true_or]

def b11741 : Bucket := ([7318, 402, 1625], [[9, 7, 5, 3, 3, 3, 3, 2, 2, 1]])

private theorem hs11741 : b11741.2.all (fun w => decide (numericShortKey w = b11741.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11741 : (mixedCheck b11741 || distinguishes numericPairs b11741) = true := by
  rw [show mixedCheck b11741 = true from (numericMixedCheck_eq b11741).symm.trans (by decide +kernel : numericMixedCheck b11741 = true), Bool.true_or]

private theorem pass11741 : (mixedCheck b11741 || distinguishes numericPairs b11741 || distinguishes area38Feature b11741) = true := by
  rw [baseline11741, Bool.true_or]

def b11742 : Bucket := ([7318, 414, 1715], [[8, 6, 4, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11742 : b11742.2.all (fun w => decide (numericShortKey w = b11742.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11742 : (mixedCheck b11742 || distinguishes numericPairs b11742) = true := by
  rw [show mixedCheck b11742 = true from (numericMixedCheck_eq b11742).symm.trans (by decide +kernel : numericMixedCheck b11742 = true), Bool.true_or]

private theorem pass11742 : (mixedCheck b11742 || distinguishes numericPairs b11742 || distinguishes area38Feature b11742) = true := by
  rw [baseline11742, Bool.true_or]

def b11743 : Bucket := ([7318, 417, 1757], [[11, 5, 5, 3, 3, 3, 2, 2, 2, 1, 1], [11, 9, 6, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs11743 : b11743.2.all (fun w => decide (numericShortKey w = b11743.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11743 : (mixedCheck b11743 || distinguishes numericPairs b11743) = true := by
  rw [show mixedCheck b11743 = true from (numericMixedCheck_eq b11743).symm.trans (by decide +kernel : numericMixedCheck b11743 = true), Bool.true_or]

private theorem pass11743 : (mixedCheck b11743 || distinguishes numericPairs b11743 || distinguishes area38Feature b11743) = true := by
  rw [baseline11743, Bool.true_or]

def b11744 : Bucket := ([7319, 413, 1706], [[8, 7, 5, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs11744 : b11744.2.all (fun w => decide (numericShortKey w = b11744.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11744 : (mixedCheck b11744 || distinguishes numericPairs b11744) = true := by
  rw [show mixedCheck b11744 = true from (numericMixedCheck_eq b11744).symm.trans (by decide +kernel : numericMixedCheck b11744 = true), Bool.true_or]

private theorem pass11744 : (mixedCheck b11744 || distinguishes numericPairs b11744 || distinguishes area38Feature b11744) = true := by
  rw [baseline11744, Bool.true_or]

def b11745 : Bucket := ([7319, 417, 1718], [[9, 9, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs11745 : b11745.2.all (fun w => decide (numericShortKey w = b11745.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11745 : (mixedCheck b11745 || distinguishes numericPairs b11745) = true := by
  rw [show mixedCheck b11745 = true from (numericMixedCheck_eq b11745).symm.trans (by decide +kernel : numericMixedCheck b11745 = true), Bool.true_or]

private theorem pass11745 : (mixedCheck b11745 || distinguishes numericPairs b11745 || distinguishes area38Feature b11745) = true := by
  rw [baseline11745, Bool.true_or]

def b11746 : Bucket := ([7319, 418, 1747], [[9, 6, 5, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11746 : b11746.2.all (fun w => decide (numericShortKey w = b11746.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11746 : (mixedCheck b11746 || distinguishes numericPairs b11746) = true := by
  rw [show mixedCheck b11746 = true from (numericMixedCheck_eq b11746).symm.trans (by decide +kernel : numericMixedCheck b11746 = true), Bool.true_or]

private theorem pass11746 : (mixedCheck b11746 || distinguishes numericPairs b11746 || distinguishes area38Feature b11746) = true := by
  rw [baseline11746, Bool.true_or]

def b11747 : Bucket := ([7320, 405, 1662], [[9, 6, 6, 3, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs11747 : b11747.2.all (fun w => decide (numericShortKey w = b11747.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11747 : (mixedCheck b11747 || distinguishes numericPairs b11747) = true := by
  rw [show mixedCheck b11747 = true from (numericMixedCheck_eq b11747).symm.trans (by decide +kernel : numericMixedCheck b11747 = true), Bool.true_or]

private theorem pass11747 : (mixedCheck b11747 || distinguishes numericPairs b11747 || distinguishes area38Feature b11747) = true := by
  rw [baseline11747, Bool.true_or]

def b11748 : Bucket := ([7320, 411, 1702], [[8, 7, 4, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs11748 : b11748.2.all (fun w => decide (numericShortKey w = b11748.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11748 : (mixedCheck b11748 || distinguishes numericPairs b11748) = true := by
  rw [show mixedCheck b11748 = true from (numericMixedCheck_eq b11748).symm.trans (by decide +kernel : numericMixedCheck b11748 = true), Bool.true_or]

private theorem pass11748 : (mixedCheck b11748 || distinguishes numericPairs b11748 || distinguishes area38Feature b11748) = true := by
  rw [baseline11748, Bool.true_or]

def b11749 : Bucket := ([7321, 415, 1706], [[10, 10, 5, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs11749 : b11749.2.all (fun w => decide (numericShortKey w = b11749.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11749 : (mixedCheck b11749 || distinguishes numericPairs b11749) = true := by
  rw [show mixedCheck b11749 = true from (numericMixedCheck_eq b11749).symm.trans (by decide +kernel : numericMixedCheck b11749 = true), Bool.true_or]

private theorem pass11749 : (mixedCheck b11749 || distinguishes numericPairs b11749 || distinguishes area38Feature b11749) = true := by
  rw [baseline11749, Bool.true_or]

def b11750 : Bucket := ([7322, 397, 1596], [[8, 6, 6, 5, 4, 2, 2, 2, 1, 1, 1]])

private theorem hs11750 : b11750.2.all (fun w => decide (numericShortKey w = b11750.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11750 : (mixedCheck b11750 || distinguishes numericPairs b11750) = true := by
  rw [show mixedCheck b11750 = true from (numericMixedCheck_eq b11750).symm.trans (by decide +kernel : numericMixedCheck b11750 = true), Bool.true_or]

private theorem pass11750 : (mixedCheck b11750 || distinguishes numericPairs b11750 || distinguishes area38Feature b11750) = true := by
  rw [baseline11750, Bool.true_or]

def b11751 : Bucket := ([7323, 406, 1670], [[9, 6, 6, 5, 4, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11751 : b11751.2.all (fun w => decide (numericShortKey w = b11751.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11751 : (mixedCheck b11751 || distinguishes numericPairs b11751) = true := by
  rw [show mixedCheck b11751 = true from (numericMixedCheck_eq b11751).symm.trans (by decide +kernel : numericMixedCheck b11751 = true), Bool.true_or]

private theorem pass11751 : (mixedCheck b11751 || distinguishes numericPairs b11751 || distinguishes area38Feature b11751) = true := by
  rw [baseline11751, Bool.true_or]

def b11752 : Bucket := ([7323, 416, 1748], [[10, 5, 4, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs11752 : b11752.2.all (fun w => decide (numericShortKey w = b11752.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11752 : (mixedCheck b11752 || distinguishes numericPairs b11752) = true := by
  rw [show mixedCheck b11752 = true from (numericMixedCheck_eq b11752).symm.trans (by decide +kernel : numericMixedCheck b11752 = true), Bool.true_or]

private theorem pass11752 : (mixedCheck b11752 || distinguishes numericPairs b11752 || distinguishes area38Feature b11752) = true := by
  rw [baseline11752, Bool.true_or]

def b11753 : Bucket := ([7323, 429, 1813], [[11, 8, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11753 : b11753.2.all (fun w => decide (numericShortKey w = b11753.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11753 : (mixedCheck b11753 || distinguishes numericPairs b11753) = true := by
  rw [show mixedCheck b11753 = true from (numericMixedCheck_eq b11753).symm.trans (by decide +kernel : numericMixedCheck b11753 = true), Bool.true_or]

private theorem pass11753 : (mixedCheck b11753 || distinguishes numericPairs b11753 || distinguishes area38Feature b11753) = true := by
  rw [baseline11753, Bool.true_or]

def b11754 : Bucket := ([7325, 428, 1815], [[10, 7, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11754 : b11754.2.all (fun w => decide (numericShortKey w = b11754.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11754 : (mixedCheck b11754 || distinguishes numericPairs b11754) = true := by
  rw [show mixedCheck b11754 = true from (numericMixedCheck_eq b11754).symm.trans (by decide +kernel : numericMixedCheck b11754 = true), Bool.true_or]

private theorem pass11754 : (mixedCheck b11754 || distinguishes numericPairs b11754 || distinguishes area38Feature b11754) = true := by
  rw [baseline11754, Bool.true_or]

def b11755 : Bucket := ([7326, 413, 1729], [[10, 8, 4, 4, 4, 3, 1, 1, 1, 1, 1]])

private theorem hs11755 : b11755.2.all (fun w => decide (numericShortKey w = b11755.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11755 : (mixedCheck b11755 || distinguishes numericPairs b11755) = true := by
  rw [show mixedCheck b11755 = true from (numericMixedCheck_eq b11755).symm.trans (by decide +kernel : numericMixedCheck b11755 = true), Bool.true_or]

private theorem pass11755 : (mixedCheck b11755 || distinguishes numericPairs b11755 || distinguishes area38Feature b11755) = true := by
  rw [baseline11755, Bool.true_or]

def b11756 : Bucket := ([7327, 409, 1680], [[9, 7, 5, 5, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs11756 : b11756.2.all (fun w => decide (numericShortKey w = b11756.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11756 : (mixedCheck b11756 || distinguishes numericPairs b11756) = true := by
  rw [show mixedCheck b11756 = true from (numericMixedCheck_eq b11756).symm.trans (by decide +kernel : numericMixedCheck b11756 = true), Bool.true_or]

private theorem pass11756 : (mixedCheck b11756 || distinguishes numericPairs b11756 || distinguishes area38Feature b11756) = true := by
  rw [baseline11756, Bool.true_or]

def b11757 : Bucket := ([7327, 420, 1760], [[9, 6, 6, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11757 : b11757.2.all (fun w => decide (numericShortKey w = b11757.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11757 : (mixedCheck b11757 || distinguishes numericPairs b11757) = true := by
  rw [show mixedCheck b11757 = true from (numericMixedCheck_eq b11757).symm.trans (by decide +kernel : numericMixedCheck b11757 = true), Bool.true_or]

private theorem pass11757 : (mixedCheck b11757 || distinguishes numericPairs b11757 || distinguishes area38Feature b11757) = true := by
  rw [baseline11757, Bool.true_or]

def b11758 : Bucket := ([7328, 408, 1667], [[9, 9, 5, 4, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs11758 : b11758.2.all (fun w => decide (numericShortKey w = b11758.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11758 : (mixedCheck b11758 || distinguishes numericPairs b11758) = true := by
  rw [show mixedCheck b11758 = true from (numericMixedCheck_eq b11758).symm.trans (by decide +kernel : numericMixedCheck b11758 = true), Bool.true_or]

private theorem pass11758 : (mixedCheck b11758 || distinguishes numericPairs b11758 || distinguishes area38Feature b11758) = true := by
  rw [baseline11758, Bool.true_or]

def b11759 : Bucket := ([7328, 411, 1694], [[9, 8, 6, 5, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11759 : b11759.2.all (fun w => decide (numericShortKey w = b11759.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11759 : (mixedCheck b11759 || distinguishes numericPairs b11759) = true := by
  rw [show mixedCheck b11759 = true from (numericMixedCheck_eq b11759).symm.trans (by decide +kernel : numericMixedCheck b11759 = true), Bool.true_or]

private theorem pass11759 : (mixedCheck b11759 || distinguishes numericPairs b11759 || distinguishes area38Feature b11759) = true := by
  rw [baseline11759, Bool.true_or]

def b11760 : Bucket := ([7329, 397, 1603], [[8, 6, 5, 4, 4, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs11760 : b11760.2.all (fun w => decide (numericShortKey w = b11760.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11760 : (mixedCheck b11760 || distinguishes numericPairs b11760) = true := by
  rw [show mixedCheck b11760 = true from (numericMixedCheck_eq b11760).symm.trans (by decide +kernel : numericMixedCheck b11760 = true), Bool.true_or]

private theorem pass11760 : (mixedCheck b11760 || distinguishes numericPairs b11760 || distinguishes area38Feature b11760) = true := by
  rw [baseline11760, Bool.true_or]

def b11761 : Bucket := ([7329, 423, 1804], [[11, 5, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11761 : b11761.2.all (fun w => decide (numericShortKey w = b11761.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11761 : (mixedCheck b11761 || distinguishes numericPairs b11761) = true := by
  rw [show mixedCheck b11761 = true from (numericMixedCheck_eq b11761).symm.trans (by decide +kernel : numericMixedCheck b11761 = true), Bool.true_or]

private theorem pass11761 : (mixedCheck b11761 || distinguishes numericPairs b11761 || distinguishes area38Feature b11761) = true := by
  rw [baseline11761, Bool.true_or]

def b11762 : Bucket := ([7330, 404, 1668], [[9, 5, 4, 4, 3, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs11762 : b11762.2.all (fun w => decide (numericShortKey w = b11762.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11762 : (mixedCheck b11762 || distinguishes numericPairs b11762) = true := by
  rw [show mixedCheck b11762 = true from (numericMixedCheck_eq b11762).symm.trans (by decide +kernel : numericMixedCheck b11762 = true), Bool.true_or]

private theorem pass11762 : (mixedCheck b11762 || distinguishes numericPairs b11762 || distinguishes area38Feature b11762) = true := by
  rw [baseline11762, Bool.true_or]

def b11763 : Bucket := ([7331, 411, 1697], [[9, 6, 5, 4, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs11763 : b11763.2.all (fun w => decide (numericShortKey w = b11763.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11763 : (mixedCheck b11763 || distinguishes numericPairs b11763) = true := by
  rw [show mixedCheck b11763 = true from (numericMixedCheck_eq b11763).symm.trans (by decide +kernel : numericMixedCheck b11763 = true), Bool.true_or]

private theorem pass11763 : (mixedCheck b11763 || distinguishes numericPairs b11763 || distinguishes area38Feature b11763) = true := by
  rw [baseline11763, Bool.true_or]

def b11764 : Bucket := ([7332, 397, 1588], [[9, 8, 5, 5, 4, 2, 2, 2, 1]])

private theorem hs11764 : b11764.2.all (fun w => decide (numericShortKey w = b11764.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11764 : (mixedCheck b11764 || distinguishes numericPairs b11764) = true := by
  rw [show mixedCheck b11764 = true from (numericMixedCheck_eq b11764).symm.trans (by decide +kernel : numericMixedCheck b11764 = true), Bool.true_or]

private theorem pass11764 : (mixedCheck b11764 || distinguishes numericPairs b11764 || distinguishes area38Feature b11764) = true := by
  rw [baseline11764, Bool.true_or]

def b11765 : Bucket := ([7332, 402, 1641], [[8, 6, 5, 3, 3, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs11765 : b11765.2.all (fun w => decide (numericShortKey w = b11765.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11765 : (mixedCheck b11765 || distinguishes numericPairs b11765) = true := by
  rw [show mixedCheck b11765 = true from (numericMixedCheck_eq b11765).symm.trans (by decide +kernel : numericMixedCheck b11765 = true), Bool.true_or]

private theorem pass11765 : (mixedCheck b11765 || distinguishes numericPairs b11765 || distinguishes area38Feature b11765) = true := by
  rw [baseline11765, Bool.true_or]

def b11766 : Bucket := ([7334, 416, 1715], [[8, 7, 6, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11766 : b11766.2.all (fun w => decide (numericShortKey w = b11766.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11766 : (mixedCheck b11766 || distinguishes numericPairs b11766) = true := by
  rw [show mixedCheck b11766 = true from (numericMixedCheck_eq b11766).symm.trans (by decide +kernel : numericMixedCheck b11766 = true), Bool.true_or]

private theorem pass11766 : (mixedCheck b11766 || distinguishes numericPairs b11766 || distinguishes area38Feature b11766) = true := by
  rw [baseline11766, Bool.true_or]

def b11767 : Bucket := ([7334, 418, 1740], [[8, 7, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11767 : b11767.2.all (fun w => decide (numericShortKey w = b11767.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11767 : (mixedCheck b11767 || distinguishes numericPairs b11767) = true := by
  rw [show mixedCheck b11767 = true from (numericMixedCheck_eq b11767).symm.trans (by decide +kernel : numericMixedCheck b11767 = true), Bool.true_or]

private theorem pass11767 : (mixedCheck b11767 || distinguishes numericPairs b11767 || distinguishes area38Feature b11767) = true := by
  rw [baseline11767, Bool.true_or]

def b11768 : Bucket := ([7337, 391, 1550], [[9, 7, 5, 4, 4, 4, 2, 2, 1], [9, 8, 6, 6, 3, 2, 2, 1, 1]])

private theorem hs11768 : b11768.2.all (fun w => decide (numericShortKey w = b11768.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11768 : (mixedCheck b11768 || distinguishes numericPairs b11768) = true := by
  rw [show mixedCheck b11768 = true from (numericMixedCheck_eq b11768).symm.trans (by decide +kernel : numericMixedCheck b11768 = true), Bool.true_or]

private theorem pass11768 : (mixedCheck b11768 || distinguishes numericPairs b11768 || distinguishes area38Feature b11768) = true := by
  rw [baseline11768, Bool.true_or]

def b11769 : Bucket := ([7338, 391, 1554], [[9, 6, 6, 5, 4, 3, 2, 2, 1], [9, 8, 6, 5, 4, 3, 1, 1, 1]])

private theorem hs11769 : b11769.2.all (fun w => decide (numericShortKey w = b11769.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11769 : (mixedCheck b11769 || distinguishes numericPairs b11769) = true := by
  rw [show mixedCheck b11769 = true from (numericMixedCheck_eq b11769).symm.trans (by decide +kernel : numericMixedCheck b11769 = true), Bool.true_or]

private theorem pass11769 : (mixedCheck b11769 || distinguishes numericPairs b11769 || distinguishes area38Feature b11769) = true := by
  rw [baseline11769, Bool.true_or]

def b11770 : Bucket := ([7338, 414, 1691], [[8, 7, 6, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11770 : b11770.2.all (fun w => decide (numericShortKey w = b11770.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11770 : (mixedCheck b11770 || distinguishes numericPairs b11770) = true := by
  rw [show mixedCheck b11770 = true from (numericMixedCheck_eq b11770).symm.trans (by decide +kernel : numericMixedCheck b11770 = true), Bool.true_or]

private theorem pass11770 : (mixedCheck b11770 || distinguishes numericPairs b11770 || distinguishes area38Feature b11770) = true := by
  rw [baseline11770, Bool.true_or]

def b11771 : Bucket := ([7338, 418, 1738], [[11, 6, 5, 3, 2, 2, 2, 2, 2, 2, 1], [11, 10, 4, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs11771 : b11771.2.all (fun w => decide (numericShortKey w = b11771.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11771 : (mixedCheck b11771 || distinguishes numericPairs b11771) = true := by
  rw [show mixedCheck b11771 = true from (numericMixedCheck_eq b11771).symm.trans (by decide +kernel : numericMixedCheck b11771 = true), Bool.true_or]

private theorem pass11771 : (mixedCheck b11771 || distinguishes numericPairs b11771 || distinguishes area38Feature b11771) = true := by
  rw [baseline11771, Bool.true_or]

def b11772 : Bucket := ([7339, 417, 1762], [[9, 5, 5, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs11772 : b11772.2.all (fun w => decide (numericShortKey w = b11772.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11772 : (mixedCheck b11772 || distinguishes numericPairs b11772) = true := by
  rw [show mixedCheck b11772 = true from (numericMixedCheck_eq b11772).symm.trans (by decide +kernel : numericMixedCheck b11772 = true), Bool.true_or]

private theorem pass11772 : (mixedCheck b11772 || distinguishes numericPairs b11772 || distinguishes area38Feature b11772) = true := by
  rw [baseline11772, Bool.true_or]

def b11773 : Bucket := ([7340, 408, 1676], [[9, 8, 4, 4, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs11773 : b11773.2.all (fun w => decide (numericShortKey w = b11773.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11773 : (mixedCheck b11773 || distinguishes numericPairs b11773) = true := by
  rw [show mixedCheck b11773 = true from (numericMixedCheck_eq b11773).symm.trans (by decide +kernel : numericMixedCheck b11773 = true), Bool.true_or]

private theorem pass11773 : (mixedCheck b11773 || distinguishes numericPairs b11773 || distinguishes area38Feature b11773) = true := by
  rw [baseline11773, Bool.true_or]

def b11774 : Bucket := ([7340, 413, 1728], [[9, 5, 5, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs11774 : b11774.2.all (fun w => decide (numericShortKey w = b11774.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11774 : (mixedCheck b11774 || distinguishes numericPairs b11774) = true := by
  rw [show mixedCheck b11774 = true from (numericMixedCheck_eq b11774).symm.trans (by decide +kernel : numericMixedCheck b11774 = true), Bool.true_or]

private theorem pass11774 : (mixedCheck b11774 || distinguishes numericPairs b11774 || distinguishes area38Feature b11774) = true := by
  rw [baseline11774, Bool.true_or]

def b11775 : Bucket := ([7340, 424, 1789], [[9, 7, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11775 : b11775.2.all (fun w => decide (numericShortKey w = b11775.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11775 : (mixedCheck b11775 || distinguishes numericPairs b11775) = true := by
  rw [show mixedCheck b11775 = true from (numericMixedCheck_eq b11775).symm.trans (by decide +kernel : numericMixedCheck b11775 = true), Bool.true_or]

private theorem pass11775 : (mixedCheck b11775 || distinguishes numericPairs b11775 || distinguishes area38Feature b11775) = true := by
  rw [baseline11775, Bool.true_or]

def chunk91 : List Bucket := [b11648, b11649, b11650, b11651, b11652, b11653, b11654, b11655, b11656, b11657, b11658, b11659, b11660, b11661, b11662, b11663, b11664, b11665, b11666, b11667, b11668, b11669, b11670, b11671, b11672, b11673, b11674, b11675, b11676, b11677, b11678, b11679, b11680, b11681, b11682, b11683, b11684, b11685, b11686, b11687, b11688, b11689, b11690, b11691, b11692, b11693, b11694, b11695, b11696, b11697, b11698, b11699, b11700, b11701, b11702, b11703, b11704, b11705, b11706, b11707, b11708, b11709, b11710, b11711, b11712, b11713, b11714, b11715, b11716, b11717, b11718, b11719, b11720, b11721, b11722, b11723, b11724, b11725, b11726, b11727, b11728, b11729, b11730, b11731, b11732, b11733, b11734, b11735, b11736, b11737, b11738, b11739, b11740, b11741, b11742, b11743, b11744, b11745, b11746, b11747, b11748, b11749, b11750, b11751, b11752, b11753, b11754, b11755, b11756, b11757, b11758, b11759, b11760, b11761, b11762, b11763, b11764, b11765, b11766, b11767, b11768, b11769, b11770, b11771, b11772, b11773, b11774, b11775]

theorem chunk91_checks : chunk91.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes area38Feature g) = true := by
  simp only [chunk91, List.all_cons, List.all_nil, Bool.true_and, pass11648, pass11649, pass11650, pass11651, pass11652, pass11653, pass11654, pass11655, pass11656, pass11657, pass11658, pass11659, pass11660, pass11661, pass11662, pass11663, pass11664, pass11665, pass11666, pass11667, pass11668, pass11669, pass11670, pass11671, pass11672, pass11673, pass11674, pass11675, pass11676, pass11677, pass11678, pass11679, pass11680, pass11681, pass11682, pass11683, pass11684, pass11685, pass11686, pass11687, pass11688, pass11689, pass11690, pass11691, pass11692, pass11693, pass11694, pass11695, pass11696, pass11697, pass11698, pass11699, pass11700, pass11701, pass11702, pass11703, pass11704, pass11705, pass11706, pass11707, pass11708, pass11709, pass11710, pass11711, pass11712, pass11713, pass11714, pass11715, pass11716, pass11717, pass11718, pass11719, pass11720, pass11721, pass11722, pass11723, pass11724, pass11725, pass11726, pass11727, pass11728, pass11729, pass11730, pass11731, pass11732, pass11733, pass11734, pass11735, pass11736, pass11737, pass11738, pass11739, pass11740, pass11741, pass11742, pass11743, pass11744, pass11745, pass11746, pass11747, pass11748, pass11749, pass11750, pass11751, pass11752, pass11753, pass11754, pass11755, pass11756, pass11757, pass11758, pass11759, pass11760, pass11761, pass11762, pass11763, pass11764, pass11765, pass11766, pass11767, pass11768, pass11769, pass11770, pass11771, pass11772, pass11773, pass11774, pass11775]

theorem chunk91_keys : chunk91.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk91, List.all_cons, List.all_nil, Bool.true_and, hs11648, hs11649, hs11650, hs11651, hs11652, hs11653, hs11654, hs11655, hs11656, hs11657, hs11658, hs11659, hs11660, hs11661, hs11662, hs11663, hs11664, hs11665, hs11666, hs11667, hs11668, hs11669, hs11670, hs11671, hs11672, hs11673, hs11674, hs11675, hs11676, hs11677, hs11678, hs11679, hs11680, hs11681, hs11682, hs11683, hs11684, hs11685, hs11686, hs11687, hs11688, hs11689, hs11690, hs11691, hs11692, hs11693, hs11694, hs11695, hs11696, hs11697, hs11698, hs11699, hs11700, hs11701, hs11702, hs11703, hs11704, hs11705, hs11706, hs11707, hs11708, hs11709, hs11710, hs11711, hs11712, hs11713, hs11714, hs11715, hs11716, hs11717, hs11718, hs11719, hs11720, hs11721, hs11722, hs11723, hs11724, hs11725, hs11726, hs11727, hs11728, hs11729, hs11730, hs11731, hs11732, hs11733, hs11734, hs11735, hs11736, hs11737, hs11738, hs11739, hs11740, hs11741, hs11742, hs11743, hs11744, hs11745, hs11746, hs11747, hs11748, hs11749, hs11750, hs11751, hs11752, hs11753, hs11754, hs11755, hs11756, hs11757, hs11758, hs11759, hs11760, hs11761, hs11762, hs11763, hs11764, hs11765, hs11766, hs11767, hs11768, hs11769, hs11770, hs11771, hs11772, hs11773, hs11774, hs11775]

end AllDiagrams.NumericCompact38
