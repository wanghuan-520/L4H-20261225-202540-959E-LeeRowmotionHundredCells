import Area38Feature

import ListCornerPeriodComparison

import MemoKey

namespace AllDiagrams.NumericCompact38

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b10752 : Bucket := ([6668, 411, 1668], [[9, 7, 6, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10752 : b10752.2.all (fun w => decide (numericShortKey w = b10752.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10752 : (mixedCheck b10752 || distinguishes numericPairs b10752) = true := by
  rw [show mixedCheck b10752 = true from (numericMixedCheck_eq b10752).symm.trans (by decide +kernel : numericMixedCheck b10752 = true), Bool.true_or]

private theorem pass10752 : (mixedCheck b10752 || distinguishes numericPairs b10752 || distinguishes area38Feature b10752) = true := by
  rw [baseline10752, Bool.true_or]

def b10753 : Bucket := ([6669, 434, 1842], [[13, 5, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10753 : b10753.2.all (fun w => decide (numericShortKey w = b10753.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10753 : (mixedCheck b10753 || distinguishes numericPairs b10753) = true := by
  rw [show mixedCheck b10753 = true from (numericMixedCheck_eq b10753).symm.trans (by decide +kernel : numericMixedCheck b10753 = true), Bool.true_or]

private theorem pass10753 : (mixedCheck b10753 || distinguishes numericPairs b10753 || distinguishes area38Feature b10753) = true := by
  rw [baseline10753, Bool.true_or]

def b10754 : Bucket := ([6670, 398, 1604], [[9, 5, 4, 4, 3, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs10754 : b10754.2.all (fun w => decide (numericShortKey w = b10754.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10754 : (mixedCheck b10754 || distinguishes numericPairs b10754) = true := by
  rw [show mixedCheck b10754 = true from (numericMixedCheck_eq b10754).symm.trans (by decide +kernel : numericMixedCheck b10754 = true), Bool.true_or]

private theorem pass10754 : (mixedCheck b10754 || distinguishes numericPairs b10754 || distinguishes area38Feature b10754) = true := by
  rw [baseline10754, Bool.true_or]

def b10755 : Bucket := ([6671, 402, 1628], [[10, 7, 6, 6, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs10755 : b10755.2.all (fun w => decide (numericShortKey w = b10755.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10755 : (mixedCheck b10755 || distinguishes numericPairs b10755) = true := by
  rw [show mixedCheck b10755 = true from (numericMixedCheck_eq b10755).symm.trans (by decide +kernel : numericMixedCheck b10755 = true), Bool.true_or]

private theorem pass10755 : (mixedCheck b10755 || distinguishes numericPairs b10755 || distinguishes area38Feature b10755) = true := by
  rw [baseline10755, Bool.true_or]

def b10756 : Bucket := ([6672, 429, 1804], [[11, 8, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10756 : b10756.2.all (fun w => decide (numericShortKey w = b10756.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10756 : (mixedCheck b10756 || distinguishes numericPairs b10756) = true := by
  rw [show mixedCheck b10756 = true from (numericMixedCheck_eq b10756).symm.trans (by decide +kernel : numericMixedCheck b10756 = true), Bool.true_or]

private theorem pass10756 : (mixedCheck b10756 || distinguishes numericPairs b10756 || distinguishes area38Feature b10756) = true := by
  rw [baseline10756, Bool.true_or]

def b10757 : Bucket := ([6673, 402, 1625], [[8, 5, 5, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs10757 : b10757.2.all (fun w => decide (numericShortKey w = b10757.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10757 : (mixedCheck b10757 || distinguishes numericPairs b10757) = true := by
  rw [show mixedCheck b10757 = true from (numericMixedCheck_eq b10757).symm.trans (by decide +kernel : numericMixedCheck b10757 = true), Bool.true_or]

private theorem pass10757 : (mixedCheck b10757 || distinguishes numericPairs b10757 || distinguishes area38Feature b10757) = true := by
  rw [baseline10757, Bool.true_or]

def b10758 : Bucket := ([6674, 404, 1608], [[8, 7, 7, 3, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs10758 : b10758.2.all (fun w => decide (numericShortKey w = b10758.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10758 : (mixedCheck b10758 || distinguishes numericPairs b10758) = true := by
  rw [show mixedCheck b10758 = true from (numericMixedCheck_eq b10758).symm.trans (by decide +kernel : numericMixedCheck b10758 = true), Bool.true_or]

private theorem pass10758 : (mixedCheck b10758 || distinguishes numericPairs b10758 || distinguishes area38Feature b10758) = true := by
  rw [baseline10758, Bool.true_or]

def b10759 : Bucket := ([6674, 430, 1816], [[11, 8, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10759 : b10759.2.all (fun w => decide (numericShortKey w = b10759.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10759 : (mixedCheck b10759 || distinguishes numericPairs b10759) = true := by
  rw [show mixedCheck b10759 = true from (numericMixedCheck_eq b10759).symm.trans (by decide +kernel : numericMixedCheck b10759 = true), Bool.true_or]

private theorem pass10759 : (mixedCheck b10759 || distinguishes numericPairs b10759 || distinguishes area38Feature b10759) = true := by
  rw [baseline10759, Bool.true_or]

def b10760 : Bucket := ([6675, 383, 1466], [[8, 7, 5, 5, 4, 3, 3, 2, 1]])

private theorem hs10760 : b10760.2.all (fun w => decide (numericShortKey w = b10760.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10760 : (mixedCheck b10760 || distinguishes numericPairs b10760) = true := by
  rw [show mixedCheck b10760 = true from (numericMixedCheck_eq b10760).symm.trans (by decide +kernel : numericMixedCheck b10760 = true), Bool.true_or]

private theorem pass10760 : (mixedCheck b10760 || distinguishes numericPairs b10760 || distinguishes area38Feature b10760) = true := by
  rw [baseline10760, Bool.true_or]

def b10761 : Bucket := ([6675, 421, 1735], [[12, 5, 4, 3, 2, 2, 2, 2, 2, 2, 1, 1], [12, 10, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10761 : b10761.2.all (fun w => decide (numericShortKey w = b10761.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10761 : (mixedCheck b10761 || distinguishes numericPairs b10761) = true := by
  rw [show mixedCheck b10761 = true from (numericMixedCheck_eq b10761).symm.trans (by decide +kernel : numericMixedCheck b10761 = true), Bool.true_or]

private theorem pass10761 : (mixedCheck b10761 || distinguishes numericPairs b10761 || distinguishes area38Feature b10761) = true := by
  rw [baseline10761, Bool.true_or]

def b10762 : Bucket := ([6676, 385, 1484], [[8, 6, 5, 4, 3, 3, 3, 3, 2, 1]])

private theorem hs10762 : b10762.2.all (fun w => decide (numericShortKey w = b10762.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10762 : (mixedCheck b10762 || distinguishes numericPairs b10762) = true := by
  rw [show mixedCheck b10762 = true from (numericMixedCheck_eq b10762).symm.trans (by decide +kernel : numericMixedCheck b10762 = true), Bool.true_or]

private theorem pass10762 : (mixedCheck b10762 || distinguishes numericPairs b10762 || distinguishes area38Feature b10762) = true := by
  rw [baseline10762, Bool.true_or]

def b10763 : Bucket := ([6676, 404, 1620], [[10, 6, 4, 4, 4, 2, 2, 2, 2, 2], [10, 10, 5, 5, 2, 2, 1, 1, 1, 1]])

private theorem hs10763 : b10763.2.all (fun w => decide (numericShortKey w = b10763.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10763 : (mixedCheck b10763 || distinguishes numericPairs b10763) = true := by
  rw [show mixedCheck b10763 = true from (numericMixedCheck_eq b10763).symm.trans (by decide +kernel : numericMixedCheck b10763 = true), Bool.true_or]

private theorem pass10763 : (mixedCheck b10763 || distinguishes numericPairs b10763 || distinguishes area38Feature b10763) = true := by
  rw [baseline10763, Bool.true_or]

def b10764 : Bucket := ([6677, 396, 1577], [[8, 6, 5, 3, 3, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs10764 : b10764.2.all (fun w => decide (numericShortKey w = b10764.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10764 : (mixedCheck b10764 || distinguishes numericPairs b10764) = true := by
  rw [show mixedCheck b10764 = true from (numericMixedCheck_eq b10764).symm.trans (by decide +kernel : numericMixedCheck b10764 = true), Bool.true_or]

private theorem pass10764 : (mixedCheck b10764 || distinguishes numericPairs b10764 || distinguishes area38Feature b10764) = true := by
  rw [baseline10764, Bool.true_or]

def b10765 : Bucket := ([6677, 400, 1613], [[9, 5, 4, 3, 3, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs10765 : b10765.2.all (fun w => decide (numericShortKey w = b10765.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10765 : (mixedCheck b10765 || distinguishes numericPairs b10765) = true := by
  rw [show mixedCheck b10765 = true from (numericMixedCheck_eq b10765).symm.trans (by decide +kernel : numericMixedCheck b10765 = true), Bool.true_or]

private theorem pass10765 : (mixedCheck b10765 || distinguishes numericPairs b10765 || distinguishes area38Feature b10765) = true := by
  rw [baseline10765, Bool.true_or]

def b10766 : Bucket := ([6677, 417, 1748], [[11, 5, 5, 5, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs10766 : b10766.2.all (fun w => decide (numericShortKey w = b10766.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10766 : (mixedCheck b10766 || distinguishes numericPairs b10766) = true := by
  rw [show mixedCheck b10766 = true from (numericMixedCheck_eq b10766).symm.trans (by decide +kernel : numericMixedCheck b10766 = true), Bool.true_or]

private theorem pass10766 : (mixedCheck b10766 || distinguishes numericPairs b10766 || distinguishes area38Feature b10766) = true := by
  rw [baseline10766, Bool.true_or]

def b10767 : Bucket := ([6677, 435, 1855], [[13, 6, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10767 : b10767.2.all (fun w => decide (numericShortKey w = b10767.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10767 : (mixedCheck b10767 || distinguishes numericPairs b10767) = true := by
  rw [show mixedCheck b10767 = true from (numericMixedCheck_eq b10767).symm.trans (by decide +kernel : numericMixedCheck b10767 = true), Bool.true_or]

private theorem pass10767 : (mixedCheck b10767 || distinguishes numericPairs b10767 || distinguishes area38Feature b10767) = true := by
  rw [baseline10767, Bool.true_or]

def b10768 : Bucket := ([6678, 399, 1589], [[8, 8, 6, 4, 4, 3, 1, 1, 1, 1, 1]])

private theorem hs10768 : b10768.2.all (fun w => decide (numericShortKey w = b10768.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10768 : (mixedCheck b10768 || distinguishes numericPairs b10768) = true := by
  rw [show mixedCheck b10768 = true from (numericMixedCheck_eq b10768).symm.trans (by decide +kernel : numericMixedCheck b10768 = true), Bool.true_or]

private theorem pass10768 : (mixedCheck b10768 || distinguishes numericPairs b10768 || distinguishes area38Feature b10768) = true := by
  rw [baseline10768, Bool.true_or]

def b10769 : Bucket := ([6678, 425, 1770], [[11, 9, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10769 : b10769.2.all (fun w => decide (numericShortKey w = b10769.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10769 : (mixedCheck b10769 || distinguishes numericPairs b10769) = true := by
  rw [show mixedCheck b10769 = true from (numericMixedCheck_eq b10769).symm.trans (by decide +kernel : numericMixedCheck b10769 = true), Bool.true_or]

private theorem pass10769 : (mixedCheck b10769 || distinguishes numericPairs b10769 || distinguishes area38Feature b10769) = true := by
  rw [baseline10769, Bool.true_or]

def b10770 : Bucket := ([6680, 406, 1605], [[9, 9, 4, 4, 3, 2, 2, 2, 2, 1]])

private theorem hs10770 : b10770.2.all (fun w => decide (numericShortKey w = b10770.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10770 : (mixedCheck b10770 || distinguishes numericPairs b10770) = true := by
  rw [show mixedCheck b10770 = true from (numericMixedCheck_eq b10770).symm.trans (by decide +kernel : numericMixedCheck b10770 = true), Bool.true_or]

private theorem pass10770 : (mixedCheck b10770 || distinguishes numericPairs b10770 || distinguishes area38Feature b10770) = true := by
  rw [baseline10770, Bool.true_or]

def b10771 : Bucket := ([6680, 430, 1815], [[13, 5, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1], [13, 6, 6, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10771 : b10771.2.all (fun w => decide (numericShortKey w = b10771.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10771 : (mixedCheck b10771 || distinguishes numericPairs b10771) = true := by
  rw [show mixedCheck b10771 = true from (numericMixedCheck_eq b10771).symm.trans (by decide +kernel : numericMixedCheck b10771 = true), Bool.true_or]

private theorem pass10771 : (mixedCheck b10771 || distinguishes numericPairs b10771 || distinguishes area38Feature b10771) = true := by
  rw [baseline10771, Bool.true_or]

def b10772 : Bucket := ([6681, 391, 1528], [[7, 7, 5, 5, 4, 3, 2, 2, 1, 1, 1]])

private theorem hs10772 : b10772.2.all (fun w => decide (numericShortKey w = b10772.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10772 : (mixedCheck b10772 || distinguishes numericPairs b10772) = true := by
  rw [show mixedCheck b10772 = true from (numericMixedCheck_eq b10772).symm.trans (by decide +kernel : numericMixedCheck b10772 = true), Bool.true_or]

private theorem pass10772 : (mixedCheck b10772 || distinguishes numericPairs b10772 || distinguishes area38Feature b10772) = true := by
  rw [baseline10772, Bool.true_or]

def b10773 : Bucket := ([6681, 397, 1578], [[7, 6, 4, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs10773 : b10773.2.all (fun w => decide (numericShortKey w = b10773.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10773 : (mixedCheck b10773 || distinguishes numericPairs b10773) = true := by
  rw [show mixedCheck b10773 = true from (numericMixedCheck_eq b10773).symm.trans (by decide +kernel : numericMixedCheck b10773 = true), Bool.true_or]

private theorem pass10773 : (mixedCheck b10773 || distinguishes numericPairs b10773 || distinguishes area38Feature b10773) = true := by
  rw [baseline10773, Bool.true_or]

def b10774 : Bucket := ([6681, 410, 1671], [[8, 5, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10774 : b10774.2.all (fun w => decide (numericShortKey w = b10774.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10774 : (mixedCheck b10774 || distinguishes numericPairs b10774) = true := by
  rw [show mixedCheck b10774 = true from (numericMixedCheck_eq b10774).symm.trans (by decide +kernel : numericMixedCheck b10774 = true), Bool.true_or]

private theorem pass10774 : (mixedCheck b10774 || distinguishes numericPairs b10774 || distinguishes area38Feature b10774) = true := by
  rw [baseline10774, Bool.true_or]

def b10775 : Bucket := ([6682, 389, 1506], [[8, 6, 5, 4, 3, 3, 3, 2, 2, 2]])

private theorem hs10775 : b10775.2.all (fun w => decide (numericShortKey w = b10775.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10775 : (mixedCheck b10775 || distinguishes numericPairs b10775) = true := by
  rw [show mixedCheck b10775 = true from (numericMixedCheck_eq b10775).symm.trans (by decide +kernel : numericMixedCheck b10775 = true), Bool.true_or]

private theorem pass10775 : (mixedCheck b10775 || distinguishes numericPairs b10775 || distinguishes area38Feature b10775) = true := by
  rw [baseline10775, Bool.true_or]

def b10776 : Bucket := ([6682, 394, 1562], [[8, 7, 4, 4, 4, 4, 2, 2, 1, 1, 1]])

private theorem hs10776 : b10776.2.all (fun w => decide (numericShortKey w = b10776.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10776 : (mixedCheck b10776 || distinguishes numericPairs b10776) = true := by
  rw [show mixedCheck b10776 = true from (numericMixedCheck_eq b10776).symm.trans (by decide +kernel : numericMixedCheck b10776 = true), Bool.true_or]

private theorem pass10776 : (mixedCheck b10776 || distinguishes numericPairs b10776 || distinguishes area38Feature b10776) = true := by
  rw [baseline10776, Bool.true_or]

def b10777 : Bucket := ([6683, 387, 1493], [[7, 6, 5, 5, 4, 3, 2, 2, 2, 1, 1]])

private theorem hs10777 : b10777.2.all (fun w => decide (numericShortKey w = b10777.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10777 : (mixedCheck b10777 || distinguishes numericPairs b10777) = true := by
  rw [show mixedCheck b10777 = true from (numericMixedCheck_eq b10777).symm.trans (by decide +kernel : numericMixedCheck b10777 = true), Bool.true_or]

private theorem pass10777 : (mixedCheck b10777 || distinguishes numericPairs b10777 || distinguishes area38Feature b10777) = true := by
  rw [baseline10777, Bool.true_or]

def b10778 : Bucket := ([6683, 418, 1701], [[10, 9, 6, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10778 : b10778.2.all (fun w => decide (numericShortKey w = b10778.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10778 : (mixedCheck b10778 || distinguishes numericPairs b10778) = true := by
  rw [show mixedCheck b10778 = true from (numericMixedCheck_eq b10778).symm.trans (by decide +kernel : numericMixedCheck b10778 = true), Bool.true_or]

private theorem pass10778 : (mixedCheck b10778 || distinguishes numericPairs b10778 || distinguishes area38Feature b10778) = true := by
  rw [baseline10778, Bool.true_or]

def b10779 : Bucket := ([6686, 430, 1806], [[11, 7, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10779 : b10779.2.all (fun w => decide (numericShortKey w = b10779.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10779 : (mixedCheck b10779 || distinguishes numericPairs b10779) = true := by
  rw [show mixedCheck b10779 = true from (numericMixedCheck_eq b10779).symm.trans (by decide +kernel : numericMixedCheck b10779 = true), Bool.true_or]

private theorem pass10779 : (mixedCheck b10779 || distinguishes numericPairs b10779 || distinguishes area38Feature b10779) = true := by
  rw [baseline10779, Bool.true_or]

def b10780 : Bucket := ([6687, 393, 1538], [[7, 7, 6, 4, 4, 3, 2, 2, 1, 1, 1]])

private theorem hs10780 : b10780.2.all (fun w => decide (numericShortKey w = b10780.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10780 : (mixedCheck b10780 || distinguishes numericPairs b10780) = true := by
  rw [show mixedCheck b10780 = true from (numericMixedCheck_eq b10780).symm.trans (by decide +kernel : numericMixedCheck b10780 = true), Bool.true_or]

private theorem pass10780 : (mixedCheck b10780 || distinguishes numericPairs b10780 || distinguishes area38Feature b10780) = true := by
  rw [baseline10780, Bool.true_or]

def b10781 : Bucket := ([6687, 402, 1610], [[8, 6, 5, 5, 4, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10781 : b10781.2.all (fun w => decide (numericShortKey w = b10781.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10781 : (mixedCheck b10781 || distinguishes numericPairs b10781) = true := by
  rw [show mixedCheck b10781 = true from (numericMixedCheck_eq b10781).symm.trans (by decide +kernel : numericMixedCheck b10781 = true), Bool.true_or]

private theorem pass10781 : (mixedCheck b10781 || distinguishes numericPairs b10781 || distinguishes area38Feature b10781) = true := by
  rw [baseline10781, Bool.true_or]

def b10782 : Bucket := ([6687, 428, 1816], [[12, 6, 6, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10782 : b10782.2.all (fun w => decide (numericShortKey w = b10782.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10782 : (mixedCheck b10782 || distinguishes numericPairs b10782) = true := by
  rw [show mixedCheck b10782 = true from (numericMixedCheck_eq b10782).symm.trans (by decide +kernel : numericMixedCheck b10782 = true), Bool.true_or]

private theorem pass10782 : (mixedCheck b10782 || distinguishes numericPairs b10782 || distinguishes area38Feature b10782) = true := by
  rw [baseline10782, Bool.true_or]

def b10783 : Bucket := ([6687, 429, 1775], [[11, 8, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10783 : b10783.2.all (fun w => decide (numericShortKey w = b10783.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10783 : (mixedCheck b10783 || distinguishes numericPairs b10783) = true := by
  rw [show mixedCheck b10783 = true from (numericMixedCheck_eq b10783).symm.trans (by decide +kernel : numericMixedCheck b10783 = true), Bool.true_or]

private theorem pass10783 : (mixedCheck b10783 || distinguishes numericPairs b10783 || distinguishes area38Feature b10783) = true := by
  rw [baseline10783, Bool.true_or]

def b10784 : Bucket := ([6688, 381, 1452], [[8, 7, 6, 5, 4, 3, 3, 1, 1]])

private theorem hs10784 : b10784.2.all (fun w => decide (numericShortKey w = b10784.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10784 : (mixedCheck b10784 || distinguishes numericPairs b10784) = true := by
  rw [show mixedCheck b10784 = true from (numericMixedCheck_eq b10784).symm.trans (by decide +kernel : numericMixedCheck b10784 = true), Bool.true_or]

private theorem pass10784 : (mixedCheck b10784 || distinguishes numericPairs b10784 || distinguishes area38Feature b10784) = true := by
  rw [baseline10784, Bool.true_or]

def b10785 : Bucket := ([6688, 397, 1576], [[7, 6, 4, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs10785 : b10785.2.all (fun w => decide (numericShortKey w = b10785.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10785 : (mixedCheck b10785 || distinguishes numericPairs b10785) = true := by
  rw [show mixedCheck b10785 = true from (numericMixedCheck_eq b10785).symm.trans (by decide +kernel : numericMixedCheck b10785 = true), Bool.true_or]

private theorem pass10785 : (mixedCheck b10785 || distinguishes numericPairs b10785 || distinguishes area38Feature b10785) = true := by
  rw [baseline10785, Bool.true_or]

def b10786 : Bucket := ([6688, 404, 1609], [[7, 7, 6, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10786 : b10786.2.all (fun w => decide (numericShortKey w = b10786.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10786 : (mixedCheck b10786 || distinguishes numericPairs b10786) = true := by
  rw [show mixedCheck b10786 = true from (numericMixedCheck_eq b10786).symm.trans (by decide +kernel : numericMixedCheck b10786 = true), Bool.true_or]

private theorem pass10786 : (mixedCheck b10786 || distinguishes numericPairs b10786 || distinguishes area38Feature b10786) = true := by
  rw [baseline10786, Bool.true_or]

def b10787 : Bucket := ([6688, 424, 1790], [[11, 8, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs10787 : b10787.2.all (fun w => decide (numericShortKey w = b10787.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10787 : (mixedCheck b10787 || distinguishes numericPairs b10787) = true := by
  rw [show mixedCheck b10787 = true from (numericMixedCheck_eq b10787).symm.trans (by decide +kernel : numericMixedCheck b10787 = true), Bool.true_or]

private theorem pass10787 : (mixedCheck b10787 || distinguishes numericPairs b10787 || distinguishes area38Feature b10787) = true := by
  rw [baseline10787, Bool.true_or]

def b10788 : Bucket := ([6689, 402, 1598], [[9, 9, 4, 4, 4, 3, 2, 1, 1, 1]])

private theorem hs10788 : b10788.2.all (fun w => decide (numericShortKey w = b10788.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10788 : (mixedCheck b10788 || distinguishes numericPairs b10788) = true := by
  rw [show mixedCheck b10788 = true from (numericMixedCheck_eq b10788).symm.trans (by decide +kernel : numericMixedCheck b10788 = true), Bool.true_or]

private theorem pass10788 : (mixedCheck b10788 || distinguishes numericPairs b10788 || distinguishes area38Feature b10788) = true := by
  rw [baseline10788, Bool.true_or]

def b10789 : Bucket := ([6689, 420, 1730], [[11, 7, 7, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10789 : b10789.2.all (fun w => decide (numericShortKey w = b10789.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10789 : (mixedCheck b10789 || distinguishes numericPairs b10789) = true := by
  rw [show mixedCheck b10789 = true from (numericMixedCheck_eq b10789).symm.trans (by decide +kernel : numericMixedCheck b10789 = true), Bool.true_or]

private theorem pass10789 : (mixedCheck b10789 || distinguishes numericPairs b10789 || distinguishes area38Feature b10789) = true := by
  rw [baseline10789, Bool.true_or]

def b10790 : Bucket := ([6690, 401, 1602], [[8, 6, 4, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs10790 : b10790.2.all (fun w => decide (numericShortKey w = b10790.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10790 : (mixedCheck b10790 || distinguishes numericPairs b10790) = true := by
  rw [show mixedCheck b10790 = true from (numericMixedCheck_eq b10790).symm.trans (by decide +kernel : numericMixedCheck b10790 = true), Bool.true_or]

private theorem pass10790 : (mixedCheck b10790 || distinguishes numericPairs b10790 || distinguishes area38Feature b10790) = true := by
  rw [baseline10790, Bool.true_or]

def b10791 : Bucket := ([6690, 426, 1798], [[10, 7, 5, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10791 : b10791.2.all (fun w => decide (numericShortKey w = b10791.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10791 : (mixedCheck b10791 || distinguishes numericPairs b10791) = true := by
  rw [show mixedCheck b10791 = true from (numericMixedCheck_eq b10791).symm.trans (by decide +kernel : numericMixedCheck b10791 = true), Bool.true_or]

private theorem pass10791 : (mixedCheck b10791 || distinguishes numericPairs b10791 || distinguishes area38Feature b10791) = true := by
  rw [baseline10791, Bool.true_or]

def b10792 : Bucket := ([6691, 406, 1610], [[9, 7, 7, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs10792 : b10792.2.all (fun w => decide (numericShortKey w = b10792.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10792 : (mixedCheck b10792 || distinguishes numericPairs b10792) = true := by
  rw [show mixedCheck b10792 = true from (numericMixedCheck_eq b10792).symm.trans (by decide +kernel : numericMixedCheck b10792 = true), Bool.true_or]

private theorem pass10792 : (mixedCheck b10792 || distinguishes numericPairs b10792 || distinguishes area38Feature b10792) = true := by
  rw [baseline10792, Bool.true_or]

def b10793 : Bucket := ([6692, 383, 1484], [[9, 6, 6, 6, 4, 3, 2, 1, 1], [9, 7, 6, 5, 4, 4, 1, 1, 1]])

private theorem hs10793 : b10793.2.all (fun w => decide (numericShortKey w = b10793.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10793 : (mixedCheck b10793 || distinguishes numericPairs b10793) = true := by
  rw [show mixedCheck b10793 = true from (numericMixedCheck_eq b10793).symm.trans (by decide +kernel : numericMixedCheck b10793 = true), Bool.true_or]

private theorem pass10793 : (mixedCheck b10793 || distinguishes numericPairs b10793 || distinguishes area38Feature b10793) = true := by
  rw [baseline10793, Bool.true_or]

def b10794 : Bucket := ([6692, 402, 1596], [[8, 7, 7, 4, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs10794 : b10794.2.all (fun w => decide (numericShortKey w = b10794.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10794 : (mixedCheck b10794 || distinguishes numericPairs b10794) = true := by
  rw [show mixedCheck b10794 = true from (numericMixedCheck_eq b10794).symm.trans (by decide +kernel : numericMixedCheck b10794 = true), Bool.true_or]

private theorem pass10794 : (mixedCheck b10794 || distinguishes numericPairs b10794 || distinguishes area38Feature b10794) = true := by
  rw [baseline10794, Bool.true_or]

def b10795 : Bucket := ([6692, 415, 1682], [[8, 6, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10795 : b10795.2.all (fun w => decide (numericShortKey w = b10795.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10795 : (mixedCheck b10795 || distinguishes numericPairs b10795) = true := by
  rw [show mixedCheck b10795 = true from (numericMixedCheck_eq b10795).symm.trans (by decide +kernel : numericMixedCheck b10795 = true), Bool.true_or]

private theorem pass10795 : (mixedCheck b10795 || distinguishes numericPairs b10795 || distinguishes area38Feature b10795) = true := by
  rw [baseline10795, Bool.true_or]

def b10796 : Bucket := ([6692, 430, 1815], [[11, 8, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10796 : b10796.2.all (fun w => decide (numericShortKey w = b10796.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10796 : (mixedCheck b10796 || distinguishes numericPairs b10796) = true := by
  rw [show mixedCheck b10796 = true from (numericMixedCheck_eq b10796).symm.trans (by decide +kernel : numericMixedCheck b10796 = true), Bool.true_or]

private theorem pass10796 : (mixedCheck b10796 || distinguishes numericPairs b10796 || distinguishes area38Feature b10796) = true := by
  rw [baseline10796, Bool.true_or]

def b10797 : Bucket := ([6694, 393, 1565], [[8, 5, 4, 4, 4, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs10797 : b10797.2.all (fun w => decide (numericShortKey w = b10797.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10797 : (mixedCheck b10797 || distinguishes numericPairs b10797) = true := by
  rw [show mixedCheck b10797 = true from (numericMixedCheck_eq b10797).symm.trans (by decide +kernel : numericMixedCheck b10797 = true), Bool.true_or]

private theorem pass10797 : (mixedCheck b10797 || distinguishes numericPairs b10797 || distinguishes area38Feature b10797) = true := by
  rw [baseline10797, Bool.true_or]

def b10798 : Bucket := ([6694, 415, 1730], [[10, 5, 5, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10798 : b10798.2.all (fun w => decide (numericShortKey w = b10798.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10798 : (mixedCheck b10798 || distinguishes numericPairs b10798) = true := by
  rw [show mixedCheck b10798 = true from (numericMixedCheck_eq b10798).symm.trans (by decide +kernel : numericMixedCheck b10798 = true), Bool.true_or]

private theorem pass10798 : (mixedCheck b10798 || distinguishes numericPairs b10798 || distinguishes area38Feature b10798) = true := by
  rw [baseline10798, Bool.true_or]

def b10799 : Bucket := ([6695, 392, 1535], [[7, 6, 5, 5, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs10799 : b10799.2.all (fun w => decide (numericShortKey w = b10799.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10799 : (mixedCheck b10799 || distinguishes numericPairs b10799) = true := by
  rw [show mixedCheck b10799 = true from (numericMixedCheck_eq b10799).symm.trans (by decide +kernel : numericMixedCheck b10799 = true), Bool.true_or]

private theorem pass10799 : (mixedCheck b10799 || distinguishes numericPairs b10799 || distinguishes area38Feature b10799) = true := by
  rw [baseline10799, Bool.true_or]

def b10800 : Bucket := ([6695, 394, 1543], [[7, 6, 6, 4, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs10800 : b10800.2.all (fun w => decide (numericShortKey w = b10800.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10800 : (mixedCheck b10800 || distinguishes numericPairs b10800) = true := by
  rw [show mixedCheck b10800 = true from (numericMixedCheck_eq b10800).symm.trans (by decide +kernel : numericMixedCheck b10800 = true), Bool.true_or]

private theorem pass10800 : (mixedCheck b10800 || distinguishes numericPairs b10800 || distinguishes area38Feature b10800) = true := by
  rw [baseline10800, Bool.true_or]

def b10801 : Bucket := ([6695, 419, 1714], [[9, 8, 5, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10801 : b10801.2.all (fun w => decide (numericShortKey w = b10801.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10801 : (mixedCheck b10801 || distinguishes numericPairs b10801) = true := by
  rw [show mixedCheck b10801 = true from (numericMixedCheck_eq b10801).symm.trans (by decide +kernel : numericMixedCheck b10801 = true), Bool.true_or]

private theorem pass10801 : (mixedCheck b10801 || distinguishes numericPairs b10801 || distinguishes area38Feature b10801) = true := by
  rw [baseline10801, Bool.true_or]

def b10802 : Bucket := ([6695, 431, 1830], [[12, 6, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10802 : b10802.2.all (fun w => decide (numericShortKey w = b10802.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10802 : (mixedCheck b10802 || distinguishes numericPairs b10802) = true := by
  rw [show mixedCheck b10802 = true from (numericMixedCheck_eq b10802).symm.trans (by decide +kernel : numericMixedCheck b10802 = true), Bool.true_or]

private theorem pass10802 : (mixedCheck b10802 || distinguishes numericPairs b10802 || distinguishes area38Feature b10802) = true := by
  rw [baseline10802, Bool.true_or]

def b10803 : Bucket := ([6696, 408, 1627], [[8, 6, 6, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10803 : b10803.2.all (fun w => decide (numericShortKey w = b10803.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10803 : (mixedCheck b10803 || distinguishes numericPairs b10803) = true := by
  rw [show mixedCheck b10803 = true from (numericMixedCheck_eq b10803).symm.trans (by decide +kernel : numericMixedCheck b10803 = true), Bool.true_or]

private theorem pass10803 : (mixedCheck b10803 || distinguishes numericPairs b10803 || distinguishes area38Feature b10803) = true := by
  rw [baseline10803, Bool.true_or]

def b10804 : Bucket := ([6696, 408, 1642], [[8, 6, 5, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10804 : b10804.2.all (fun w => decide (numericShortKey w = b10804.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10804 : (mixedCheck b10804 || distinguishes numericPairs b10804) = true := by
  rw [show mixedCheck b10804 = true from (numericMixedCheck_eq b10804).symm.trans (by decide +kernel : numericMixedCheck b10804 = true), Bool.true_or]

private theorem pass10804 : (mixedCheck b10804 || distinguishes numericPairs b10804 || distinguishes area38Feature b10804) = true := by
  rw [baseline10804, Bool.true_or]

def b10805 : Bucket := ([6698, 404, 1606], [[8, 8, 7, 4, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10805 : b10805.2.all (fun w => decide (numericShortKey w = b10805.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10805 : (mixedCheck b10805 || distinguishes numericPairs b10805) = true := by
  rw [show mixedCheck b10805 = true from (numericMixedCheck_eq b10805).symm.trans (by decide +kernel : numericMixedCheck b10805 = true), Bool.true_or]

private theorem pass10805 : (mixedCheck b10805 || distinguishes numericPairs b10805 || distinguishes area38Feature b10805) = true := by
  rw [baseline10805, Bool.true_or]

def b10806 : Bucket := ([6698, 413, 1674], [[8, 5, 5, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10806 : b10806.2.all (fun w => decide (numericShortKey w = b10806.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10806 : (mixedCheck b10806 || distinguishes numericPairs b10806) = true := by
  rw [show mixedCheck b10806 = true from (numericMixedCheck_eq b10806).symm.trans (by decide +kernel : numericMixedCheck b10806 = true), Bool.true_or]

private theorem pass10806 : (mixedCheck b10806 || distinguishes numericPairs b10806 || distinguishes area38Feature b10806) = true := by
  rw [baseline10806, Bool.true_or]

def b10807 : Bucket := ([6699, 409, 1646], [[9, 6, 6, 3, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs10807 : b10807.2.all (fun w => decide (numericShortKey w = b10807.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10807 : (mixedCheck b10807 || distinguishes numericPairs b10807) = true := by
  rw [show mixedCheck b10807 = true from (numericMixedCheck_eq b10807).symm.trans (by decide +kernel : numericMixedCheck b10807 = true), Bool.true_or]

private theorem pass10807 : (mixedCheck b10807 || distinguishes numericPairs b10807 || distinguishes area38Feature b10807) = true := by
  rw [baseline10807, Bool.true_or]

def b10808 : Bucket := ([6700, 395, 1580], [[9, 5, 5, 4, 3, 3, 3, 3, 1, 1, 1]])

private theorem hs10808 : b10808.2.all (fun w => decide (numericShortKey w = b10808.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10808 : (mixedCheck b10808 || distinguishes numericPairs b10808) = true := by
  rw [show mixedCheck b10808 = true from (numericMixedCheck_eq b10808).symm.trans (by decide +kernel : numericMixedCheck b10808 = true), Bool.true_or]

private theorem pass10808 : (mixedCheck b10808 || distinguishes numericPairs b10808 || distinguishes area38Feature b10808) = true := by
  rw [baseline10808, Bool.true_or]

def b10809 : Bucket := ([6702, 403, 1614], [[9, 7, 6, 6, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10809 : b10809.2.all (fun w => decide (numericShortKey w = b10809.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10809 : (mixedCheck b10809 || distinguishes numericPairs b10809) = true := by
  rw [show mixedCheck b10809 = true from (numericMixedCheck_eq b10809).symm.trans (by decide +kernel : numericMixedCheck b10809 = true), Bool.true_or]

private theorem pass10809 : (mixedCheck b10809 || distinguishes numericPairs b10809 || distinguishes area38Feature b10809) = true := by
  rw [baseline10809, Bool.true_or]

def b10810 : Bucket := ([6702, 423, 1786], [[11, 5, 5, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10810 : b10810.2.all (fun w => decide (numericShortKey w = b10810.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10810 : (mixedCheck b10810 || distinguishes numericPairs b10810) = true := by
  rw [show mixedCheck b10810 = true from (numericMixedCheck_eq b10810).symm.trans (by decide +kernel : numericMixedCheck b10810 = true), Bool.true_or]

private theorem pass10810 : (mixedCheck b10810 || distinguishes numericPairs b10810 || distinguishes area38Feature b10810) = true := by
  rw [baseline10810, Bool.true_or]

def b10811 : Bucket := ([6702, 425, 1786], [[12, 5, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10811 : b10811.2.all (fun w => decide (numericShortKey w = b10811.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10811 : (mixedCheck b10811 || distinguishes numericPairs b10811) = true := by
  rw [show mixedCheck b10811 = true from (numericMixedCheck_eq b10811).symm.trans (by decide +kernel : numericMixedCheck b10811 = true), Bool.true_or]

private theorem pass10811 : (mixedCheck b10811 || distinguishes numericPairs b10811 || distinguishes area38Feature b10811) = true := by
  rw [baseline10811, Bool.true_or]

def b10812 : Bucket := ([6703, 424, 1790], [[11, 7, 6, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs10812 : b10812.2.all (fun w => decide (numericShortKey w = b10812.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10812 : (mixedCheck b10812 || distinguishes numericPairs b10812) = true := by
  rw [show mixedCheck b10812 = true from (numericMixedCheck_eq b10812).symm.trans (by decide +kernel : numericMixedCheck b10812 = true), Bool.true_or]

private theorem pass10812 : (mixedCheck b10812 || distinguishes numericPairs b10812 || distinguishes area38Feature b10812) = true := by
  rw [baseline10812, Bool.true_or]

def b10813 : Bucket := ([6704, 424, 1783], [[11, 7, 5, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs10813 : b10813.2.all (fun w => decide (numericShortKey w = b10813.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10813 : (mixedCheck b10813 || distinguishes numericPairs b10813) = true := by
  rw [show mixedCheck b10813 = true from (numericMixedCheck_eq b10813).symm.trans (by decide +kernel : numericMixedCheck b10813 = true), Bool.true_or]

private theorem pass10813 : (mixedCheck b10813 || distinguishes numericPairs b10813 || distinguishes area38Feature b10813) = true := by
  rw [baseline10813, Bool.true_or]

def b10814 : Bucket := ([6705, 402, 1630], [[8, 5, 4, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10814 : b10814.2.all (fun w => decide (numericShortKey w = b10814.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10814 : (mixedCheck b10814 || distinguishes numericPairs b10814) = true := by
  rw [show mixedCheck b10814 = true from (numericMixedCheck_eq b10814).symm.trans (by decide +kernel : numericMixedCheck b10814 = true), Bool.true_or]

private theorem pass10814 : (mixedCheck b10814 || distinguishes numericPairs b10814 || distinguishes area38Feature b10814) = true := by
  rw [baseline10814, Bool.true_or]

def b10815 : Bucket := ([6706, 404, 1612], [[7, 7, 5, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10815 : b10815.2.all (fun w => decide (numericShortKey w = b10815.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10815 : (mixedCheck b10815 || distinguishes numericPairs b10815) = true := by
  rw [show mixedCheck b10815 = true from (numericMixedCheck_eq b10815).symm.trans (by decide +kernel : numericMixedCheck b10815 = true), Bool.true_or]

private theorem pass10815 : (mixedCheck b10815 || distinguishes numericPairs b10815 || distinguishes area38Feature b10815) = true := by
  rw [baseline10815, Bool.true_or]

def b10816 : Bucket := ([6707, 415, 1694], [[8, 7, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10816 : b10816.2.all (fun w => decide (numericShortKey w = b10816.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10816 : (mixedCheck b10816 || distinguishes numericPairs b10816) = true := by
  rw [show mixedCheck b10816 = true from (numericMixedCheck_eq b10816).symm.trans (by decide +kernel : numericMixedCheck b10816 = true), Bool.true_or]

private theorem pass10816 : (mixedCheck b10816 || distinguishes numericPairs b10816 || distinguishes area38Feature b10816) = true := by
  rw [baseline10816, Bool.true_or]

def b10817 : Bucket := ([6707, 421, 1712], [[9, 9, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10817 : b10817.2.all (fun w => decide (numericShortKey w = b10817.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10817 : (mixedCheck b10817 || distinguishes numericPairs b10817) = true := by
  rw [show mixedCheck b10817 = true from (numericMixedCheck_eq b10817).symm.trans (by decide +kernel : numericMixedCheck b10817 = true), Bool.true_or]

private theorem pass10817 : (mixedCheck b10817 || distinguishes numericPairs b10817 || distinguishes area38Feature b10817) = true := by
  rw [baseline10817, Bool.true_or]

def b10818 : Bucket := ([6708, 396, 1575], [[7, 6, 4, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs10818 : b10818.2.all (fun w => decide (numericShortKey w = b10818.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10818 : (mixedCheck b10818 || distinguishes numericPairs b10818) = true := by
  rw [show mixedCheck b10818 = true from (numericMixedCheck_eq b10818).symm.trans (by decide +kernel : numericMixedCheck b10818 = true), Bool.true_or]

private theorem pass10818 : (mixedCheck b10818 || distinguishes numericPairs b10818 || distinguishes area38Feature b10818) = true := by
  rw [baseline10818, Bool.true_or]

def b10819 : Bucket := ([6708, 410, 1656], [[10, 6, 4, 3, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs10819 : b10819.2.all (fun w => decide (numericShortKey w = b10819.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10819 : (mixedCheck b10819 || distinguishes numericPairs b10819) = true := by
  rw [show mixedCheck b10819 = true from (numericMixedCheck_eq b10819).symm.trans (by decide +kernel : numericMixedCheck b10819 = true), Bool.true_or]

private theorem pass10819 : (mixedCheck b10819 || distinguishes numericPairs b10819 || distinguishes area38Feature b10819) = true := by
  rw [baseline10819, Bool.true_or]

def b10820 : Bucket := ([6709, 404, 1609], [[9, 8, 5, 5, 2, 2, 2, 2, 2, 1]])

private theorem hs10820 : b10820.2.all (fun w => decide (numericShortKey w = b10820.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10820 : (mixedCheck b10820 || distinguishes numericPairs b10820) = true := by
  rw [show mixedCheck b10820 = true from (numericMixedCheck_eq b10820).symm.trans (by decide +kernel : numericMixedCheck b10820 = true), Bool.true_or]

private theorem pass10820 : (mixedCheck b10820 || distinguishes numericPairs b10820 || distinguishes area38Feature b10820) = true := by
  rw [baseline10820, Bool.true_or]

def b10821 : Bucket := ([6710, 434, 1863], [[13, 6, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1], [13, 7, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10821 : b10821.2.all (fun w => decide (numericShortKey w = b10821.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10821 : (mixedCheck b10821 || distinguishes numericPairs b10821) = true := by
  rw [show mixedCheck b10821 = true from (numericMixedCheck_eq b10821).symm.trans (by decide +kernel : numericMixedCheck b10821 = true), Bool.true_or]

private theorem pass10821 : (mixedCheck b10821 || distinguishes numericPairs b10821 || distinguishes area38Feature b10821) = true := by
  rw [baseline10821, Bool.true_or]

def b10822 : Bucket := ([6711, 400, 1614], [[10, 5, 5, 5, 3, 3, 3, 2, 1, 1], [10, 8, 7, 4, 4, 1, 1, 1, 1, 1]])

private theorem hs10822 : b10822.2.all (fun w => decide (numericShortKey w = b10822.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10822 : (mixedCheck b10822 || distinguishes numericPairs b10822) = true := by
  rw [show mixedCheck b10822 = true from (numericMixedCheck_eq b10822).symm.trans (by decide +kernel : numericMixedCheck b10822 = true), Bool.true_or]

private theorem pass10822 : (mixedCheck b10822 || distinguishes numericPairs b10822 || distinguishes area38Feature b10822) = true := by
  rw [baseline10822, Bool.true_or]

def b10823 : Bucket := ([6711, 406, 1641], [[10, 6, 6, 5, 2, 2, 2, 2, 2, 1], [10, 9, 4, 4, 4, 3, 1, 1, 1, 1]])

private theorem hs10823 : b10823.2.all (fun w => decide (numericShortKey w = b10823.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10823 : (mixedCheck b10823 || distinguishes numericPairs b10823) = true := by
  rw [show mixedCheck b10823 = true from (numericMixedCheck_eq b10823).symm.trans (by decide +kernel : numericMixedCheck b10823 = true), Bool.true_or]

private theorem pass10823 : (mixedCheck b10823 || distinguishes numericPairs b10823 || distinguishes area38Feature b10823) = true := by
  rw [baseline10823, Bool.true_or]

def b10824 : Bucket := ([6712, 399, 1612], [[9, 5, 4, 4, 4, 4, 2, 2, 1, 1, 1, 1]])

private theorem hs10824 : b10824.2.all (fun w => decide (numericShortKey w = b10824.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10824 : (mixedCheck b10824 || distinguishes numericPairs b10824) = true := by
  rw [show mixedCheck b10824 = true from (numericMixedCheck_eq b10824).symm.trans (by decide +kernel : numericMixedCheck b10824 = true), Bool.true_or]

private theorem pass10824 : (mixedCheck b10824 || distinguishes numericPairs b10824 || distinguishes area38Feature b10824) = true := by
  rw [baseline10824, Bool.true_or]

def b10825 : Bucket := ([6712, 400, 1578], [[8, 7, 7, 3, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs10825 : b10825.2.all (fun w => decide (numericShortKey w = b10825.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10825 : (mixedCheck b10825 || distinguishes numericPairs b10825) = true := by
  rw [show mixedCheck b10825 = true from (numericMixedCheck_eq b10825).symm.trans (by decide +kernel : numericMixedCheck b10825 = true), Bool.true_or]

private theorem pass10825 : (mixedCheck b10825 || distinguishes numericPairs b10825 || distinguishes area38Feature b10825) = true := by
  rw [baseline10825, Bool.true_or]

def b10826 : Bucket := ([6712, 404, 1619], [[9, 9, 7, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10826 : b10826.2.all (fun w => decide (numericShortKey w = b10826.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10826 : (mixedCheck b10826 || distinguishes numericPairs b10826) = true := by
  rw [show mixedCheck b10826 = true from (numericMixedCheck_eq b10826).symm.trans (by decide +kernel : numericMixedCheck b10826 = true), Bool.true_or]

private theorem pass10826 : (mixedCheck b10826 || distinguishes numericPairs b10826 || distinguishes area38Feature b10826) = true := by
  rw [baseline10826, Bool.true_or]

def b10827 : Bucket := ([6712, 407, 1643], [[8, 6, 5, 5, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs10827 : b10827.2.all (fun w => decide (numericShortKey w = b10827.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10827 : (mixedCheck b10827 || distinguishes numericPairs b10827) = true := by
  rw [show mixedCheck b10827 = true from (numericMixedCheck_eq b10827).symm.trans (by decide +kernel : numericMixedCheck b10827 = true), Bool.true_or]

private theorem pass10827 : (mixedCheck b10827 || distinguishes numericPairs b10827 || distinguishes area38Feature b10827) = true := by
  rw [baseline10827, Bool.true_or]

def b10828 : Bucket := ([6712, 418, 1693], [[8, 7, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10828 : b10828.2.all (fun w => decide (numericShortKey w = b10828.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10828 : (mixedCheck b10828 || distinguishes numericPairs b10828) = true := by
  rw [show mixedCheck b10828 = true from (numericMixedCheck_eq b10828).symm.trans (by decide +kernel : numericMixedCheck b10828 = true), Bool.true_or]

private theorem pass10828 : (mixedCheck b10828 || distinguishes numericPairs b10828 || distinguishes area38Feature b10828) = true := by
  rw [baseline10828, Bool.true_or]

def b10829 : Bucket := ([6713, 395, 1535], [[8, 6, 5, 4, 3, 2, 2, 2, 2, 2, 2]])

private theorem hs10829 : b10829.2.all (fun w => decide (numericShortKey w = b10829.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10829 : (mixedCheck b10829 || distinguishes numericPairs b10829) = true := by
  rw [show mixedCheck b10829 = true from (numericMixedCheck_eq b10829).symm.trans (by decide +kernel : numericMixedCheck b10829 = true), Bool.true_or]

private theorem pass10829 : (mixedCheck b10829 || distinguishes numericPairs b10829 || distinguishes area38Feature b10829) = true := by
  rw [baseline10829, Bool.true_or]

def b10830 : Bucket := ([6713, 410, 1677], [[8, 5, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10830 : b10830.2.all (fun w => decide (numericShortKey w = b10830.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10830 : (mixedCheck b10830 || distinguishes numericPairs b10830) = true := by
  rw [show mixedCheck b10830 = true from (numericMixedCheck_eq b10830).symm.trans (by decide +kernel : numericMixedCheck b10830 = true), Bool.true_or]

private theorem pass10830 : (mixedCheck b10830 || distinguishes numericPairs b10830 || distinguishes area38Feature b10830) = true := by
  rw [baseline10830, Bool.true_or]

def b10831 : Bucket := ([6713, 424, 1795], [[12, 5, 5, 5, 2, 2, 2, 1, 1, 1, 1, 1], [12, 7, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10831 : b10831.2.all (fun w => decide (numericShortKey w = b10831.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10831 : (mixedCheck b10831 || distinguishes numericPairs b10831) = true := by
  rw [show mixedCheck b10831 = true from (numericMixedCheck_eq b10831).symm.trans (by decide +kernel : numericMixedCheck b10831 = true), Bool.true_or]

private theorem pass10831 : (mixedCheck b10831 || distinguishes numericPairs b10831 || distinguishes area38Feature b10831) = true := by
  rw [baseline10831, Bool.true_or]

def b10832 : Bucket := ([6713, 425, 1751], [[10, 6, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10832 : b10832.2.all (fun w => decide (numericShortKey w = b10832.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10832 : (mixedCheck b10832 || distinguishes numericPairs b10832) = true := by
  rw [show mixedCheck b10832 = true from (numericMixedCheck_eq b10832).symm.trans (by decide +kernel : numericMixedCheck b10832 = true), Bool.true_or]

private theorem pass10832 : (mixedCheck b10832 || distinguishes numericPairs b10832 || distinguishes area38Feature b10832) = true := by
  rw [baseline10832, Bool.true_or]

def b10833 : Bucket := ([6714, 390, 1507], [[8, 8, 6, 5, 3, 3, 2, 2, 1]])

private theorem hs10833 : b10833.2.all (fun w => decide (numericShortKey w = b10833.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10833 : (mixedCheck b10833 || distinguishes numericPairs b10833) = true := by
  rw [show mixedCheck b10833 = true from (numericMixedCheck_eq b10833).symm.trans (by decide +kernel : numericMixedCheck b10833 = true), Bool.true_or]

private theorem pass10833 : (mixedCheck b10833 || distinguishes numericPairs b10833 || distinguishes area38Feature b10833) = true := by
  rw [baseline10833, Bool.true_or]

def b10834 : Bucket := ([6715, 382, 1482], [[9, 6, 6, 5, 5, 3, 2, 1, 1], [9, 7, 6, 5, 5, 3, 1, 1, 1]])

private theorem hs10834 : b10834.2.all (fun w => decide (numericShortKey w = b10834.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10834 : (mixedCheck b10834 || distinguishes numericPairs b10834) = true := by
  rw [show mixedCheck b10834 = true from (numericMixedCheck_eq b10834).symm.trans (by decide +kernel : numericMixedCheck b10834 = true), Bool.true_or]

private theorem pass10834 : (mixedCheck b10834 || distinguishes numericPairs b10834 || distinguishes area38Feature b10834) = true := by
  rw [baseline10834, Bool.true_or]

def b10835 : Bucket := ([6715, 413, 1696], [[8, 6, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10835 : b10835.2.all (fun w => decide (numericShortKey w = b10835.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10835 : (mixedCheck b10835 || distinguishes numericPairs b10835) = true := by
  rw [show mixedCheck b10835 = true from (numericMixedCheck_eq b10835).symm.trans (by decide +kernel : numericMixedCheck b10835 = true), Bool.true_or]

private theorem pass10835 : (mixedCheck b10835 || distinguishes numericPairs b10835 || distinguishes area38Feature b10835) = true := by
  rw [baseline10835, Bool.true_or]

def b10836 : Bucket := ([6715, 420, 1702], [[9, 9, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10836 : b10836.2.all (fun w => decide (numericShortKey w = b10836.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10836 : (mixedCheck b10836 || distinguishes numericPairs b10836) = true := by
  rw [show mixedCheck b10836 = true from (numericMixedCheck_eq b10836).symm.trans (by decide +kernel : numericMixedCheck b10836 = true), Bool.true_or]

private theorem pass10836 : (mixedCheck b10836 || distinguishes numericPairs b10836 || distinguishes area38Feature b10836) = true := by
  rw [baseline10836, Bool.true_or]

def b10837 : Bucket := ([6715, 431, 1845], [[12, 6, 5, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10837 : b10837.2.all (fun w => decide (numericShortKey w = b10837.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10837 : (mixedCheck b10837 || distinguishes numericPairs b10837) = true := by
  rw [show mixedCheck b10837 = true from (numericMixedCheck_eq b10837).symm.trans (by decide +kernel : numericMixedCheck b10837 = true), Bool.true_or]

private theorem pass10837 : (mixedCheck b10837 || distinguishes numericPairs b10837 || distinguishes area38Feature b10837) = true := by
  rw [baseline10837, Bool.true_or]

def b10838 : Bucket := ([6720, 408, 1622], [[10, 7, 6, 3, 2, 2, 2, 2, 2, 2], [10, 10, 4, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs10838 : b10838.2.all (fun w => decide (numericShortKey w = b10838.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10838 : (mixedCheck b10838 || distinguishes numericPairs b10838) = true := by
  rw [show mixedCheck b10838 = true from (numericMixedCheck_eq b10838).symm.trans (by decide +kernel : numericMixedCheck b10838 = true), Bool.true_or]

private theorem pass10838 : (mixedCheck b10838 || distinguishes numericPairs b10838 || distinguishes area38Feature b10838) = true := by
  rw [baseline10838, Bool.true_or]

def b10839 : Bucket := ([6720, 408, 1650], [[9, 9, 6, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs10839 : b10839.2.all (fun w => decide (numericShortKey w = b10839.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10839 : (mixedCheck b10839 || distinguishes numericPairs b10839) = true := by
  rw [show mixedCheck b10839 = true from (numericMixedCheck_eq b10839).symm.trans (by decide +kernel : numericMixedCheck b10839 = true), Bool.true_or]

private theorem pass10839 : (mixedCheck b10839 || distinguishes numericPairs b10839 || distinguishes area38Feature b10839) = true := by
  rw [baseline10839, Bool.true_or]

def b10840 : Bucket := ([6723, 398, 1601], [[8, 5, 4, 4, 4, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs10840 : b10840.2.all (fun w => decide (numericShortKey w = b10840.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10840 : (mixedCheck b10840 || distinguishes numericPairs b10840) = true := by
  rw [show mixedCheck b10840 = true from (numericMixedCheck_eq b10840).symm.trans (by decide +kernel : numericMixedCheck b10840 = true), Bool.true_or]

private theorem pass10840 : (mixedCheck b10840 || distinguishes numericPairs b10840 || distinguishes area38Feature b10840) = true := by
  rw [baseline10840, Bool.true_or]

def b10841 : Bucket := ([6723, 418, 1758], [[10, 6, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs10841 : b10841.2.all (fun w => decide (numericShortKey w = b10841.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10841 : (mixedCheck b10841 || distinguishes numericPairs b10841) = true := by
  rw [show mixedCheck b10841 = true from (numericMixedCheck_eq b10841).symm.trans (by decide +kernel : numericMixedCheck b10841 = true), Bool.true_or]

private theorem pass10841 : (mixedCheck b10841 || distinguishes numericPairs b10841 || distinguishes area38Feature b10841) = true := by
  rw [baseline10841, Bool.true_or]

def b10842 : Bucket := ([6723, 419, 1745], [[10, 5, 5, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10842 : b10842.2.all (fun w => decide (numericShortKey w = b10842.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10842 : (mixedCheck b10842 || distinguishes numericPairs b10842) = true := by
  rw [show mixedCheck b10842 = true from (numericMixedCheck_eq b10842).symm.trans (by decide +kernel : numericMixedCheck b10842 = true), Bool.true_or]

private theorem pass10842 : (mixedCheck b10842 || distinguishes numericPairs b10842 || distinguishes area38Feature b10842) = true := by
  rw [baseline10842, Bool.true_or]

def b10843 : Bucket := ([6724, 397, 1596], [[10, 5, 5, 4, 4, 4, 2, 2, 1, 1], [10, 8, 6, 6, 3, 1, 1, 1, 1, 1]])

private theorem hs10843 : b10843.2.all (fun w => decide (numericShortKey w = b10843.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10843 : (mixedCheck b10843 || distinguishes numericPairs b10843) = true := by
  rw [show mixedCheck b10843 = true from (numericMixedCheck_eq b10843).symm.trans (by decide +kernel : numericMixedCheck b10843 = true), Bool.true_or]

private theorem pass10843 : (mixedCheck b10843 || distinguishes numericPairs b10843 || distinguishes area38Feature b10843) = true := by
  rw [baseline10843, Bool.true_or]

def b10844 : Bucket := ([6724, 428, 1785], [[11, 6, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10844 : b10844.2.all (fun w => decide (numericShortKey w = b10844.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10844 : (mixedCheck b10844 || distinguishes numericPairs b10844) = true := by
  rw [show mixedCheck b10844 = true from (numericMixedCheck_eq b10844).symm.trans (by decide +kernel : numericMixedCheck b10844 = true), Bool.true_or]

private theorem pass10844 : (mixedCheck b10844 || distinguishes numericPairs b10844 || distinguishes area38Feature b10844) = true := by
  rw [baseline10844, Bool.true_or]

def b10845 : Bucket := ([6725, 400, 1597], [[7, 5, 5, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10845 : b10845.2.all (fun w => decide (numericShortKey w = b10845.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10845 : (mixedCheck b10845 || distinguishes numericPairs b10845) = true := by
  rw [show mixedCheck b10845 = true from (numericMixedCheck_eq b10845).symm.trans (by decide +kernel : numericMixedCheck b10845 = true), Bool.true_or]

private theorem pass10845 : (mixedCheck b10845 || distinguishes numericPairs b10845 || distinguishes area38Feature b10845) = true := by
  rw [baseline10845, Bool.true_or]

def b10846 : Bucket := ([6725, 411, 1643], [[8, 6, 5, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10846 : b10846.2.all (fun w => decide (numericShortKey w = b10846.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10846 : (mixedCheck b10846 || distinguishes numericPairs b10846) = true := by
  rw [show mixedCheck b10846 = true from (numericMixedCheck_eq b10846).symm.trans (by decide +kernel : numericMixedCheck b10846 = true), Bool.true_or]

private theorem pass10846 : (mixedCheck b10846 || distinguishes numericPairs b10846 || distinguishes area38Feature b10846) = true := by
  rw [baseline10846, Bool.true_or]

def b10847 : Bucket := ([6725, 427, 1799], [[12, 7, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1], [12, 9, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10847 : b10847.2.all (fun w => decide (numericShortKey w = b10847.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10847 : (mixedCheck b10847 || distinguishes numericPairs b10847) = true := by
  rw [show mixedCheck b10847 = true from (numericMixedCheck_eq b10847).symm.trans (by decide +kernel : numericMixedCheck b10847 = true), Bool.true_or]

private theorem pass10847 : (mixedCheck b10847 || distinguishes numericPairs b10847 || distinguishes area38Feature b10847) = true := by
  rw [baseline10847, Bool.true_or]

def b10848 : Bucket := ([6726, 409, 1657], [[8, 6, 5, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs10848 : b10848.2.all (fun w => decide (numericShortKey w = b10848.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10848 : (mixedCheck b10848 || distinguishes numericPairs b10848) = true := by
  rw [show mixedCheck b10848 = true from (numericMixedCheck_eq b10848).symm.trans (by decide +kernel : numericMixedCheck b10848 = true), Bool.true_or]

private theorem pass10848 : (mixedCheck b10848 || distinguishes numericPairs b10848 || distinguishes area38Feature b10848) = true := by
  rw [baseline10848, Bool.true_or]

def b10849 : Bucket := ([6728, 416, 1685], [[9, 9, 6, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10849 : b10849.2.all (fun w => decide (numericShortKey w = b10849.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10849 : (mixedCheck b10849 || distinguishes numericPairs b10849) = true := by
  rw [show mixedCheck b10849 = true from (numericMixedCheck_eq b10849).symm.trans (by decide +kernel : numericMixedCheck b10849 = true), Bool.true_or]

private theorem pass10849 : (mixedCheck b10849 || distinguishes numericPairs b10849 || distinguishes area38Feature b10849) = true := by
  rw [baseline10849, Bool.true_or]

def b10850 : Bucket := ([6729, 396, 1578], [[9, 6, 4, 3, 3, 3, 3, 3, 2, 1, 1]])

private theorem hs10850 : b10850.2.all (fun w => decide (numericShortKey w = b10850.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10850 : (mixedCheck b10850 || distinguishes numericPairs b10850) = true := by
  rw [show mixedCheck b10850 = true from (numericMixedCheck_eq b10850).symm.trans (by decide +kernel : numericMixedCheck b10850 = true), Bool.true_or]

private theorem pass10850 : (mixedCheck b10850 || distinguishes numericPairs b10850 || distinguishes area38Feature b10850) = true := by
  rw [baseline10850, Bool.true_or]

def b10851 : Bucket := ([6729, 399, 1590], [[8, 8, 6, 5, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs10851 : b10851.2.all (fun w => decide (numericShortKey w = b10851.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10851 : (mixedCheck b10851 || distinguishes numericPairs b10851) = true := by
  rw [show mixedCheck b10851 = true from (numericMixedCheck_eq b10851).symm.trans (by decide +kernel : numericMixedCheck b10851 = true), Bool.true_or]

private theorem pass10851 : (mixedCheck b10851 || distinguishes numericPairs b10851 || distinguishes area38Feature b10851) = true := by
  rw [baseline10851, Bool.true_or]

def b10852 : Bucket := ([6729, 404, 1634], [[10, 8, 7, 5, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10852 : b10852.2.all (fun w => decide (numericShortKey w = b10852.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10852 : (mixedCheck b10852 || distinguishes numericPairs b10852) = true := by
  rw [show mixedCheck b10852 = true from (numericMixedCheck_eq b10852).symm.trans (by decide +kernel : numericMixedCheck b10852 = true), Bool.true_or]

private theorem pass10852 : (mixedCheck b10852 || distinguishes numericPairs b10852 || distinguishes area38Feature b10852) = true := by
  rw [baseline10852, Bool.true_or]

def b10853 : Bucket := ([6729, 408, 1655], [[9, 8, 6, 5, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10853 : b10853.2.all (fun w => decide (numericShortKey w = b10853.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10853 : (mixedCheck b10853 || distinguishes numericPairs b10853) = true := by
  rw [show mixedCheck b10853 = true from (numericMixedCheck_eq b10853).symm.trans (by decide +kernel : numericMixedCheck b10853 = true), Bool.true_or]

private theorem pass10853 : (mixedCheck b10853 || distinguishes numericPairs b10853 || distinguishes area38Feature b10853) = true := by
  rw [baseline10853, Bool.true_or]

def b10854 : Bucket := ([6730, 398, 1559], [[8, 8, 5, 5, 3, 2, 2, 2, 2, 1]])

private theorem hs10854 : b10854.2.all (fun w => decide (numericShortKey w = b10854.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10854 : (mixedCheck b10854 || distinguishes numericPairs b10854) = true := by
  rw [show mixedCheck b10854 = true from (numericMixedCheck_eq b10854).symm.trans (by decide +kernel : numericMixedCheck b10854 = true), Bool.true_or]

private theorem pass10854 : (mixedCheck b10854 || distinguishes numericPairs b10854 || distinguishes area38Feature b10854) = true := by
  rw [baseline10854, Bool.true_or]

def b10855 : Bucket := ([6732, 387, 1509], [[9, 6, 6, 4, 4, 4, 2, 2, 1], [9, 8, 6, 6, 3, 3, 1, 1, 1]])

private theorem hs10855 : b10855.2.all (fun w => decide (numericShortKey w = b10855.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10855 : (mixedCheck b10855 || distinguishes numericPairs b10855) = true := by
  rw [show mixedCheck b10855 = true from (numericMixedCheck_eq b10855).symm.trans (by decide +kernel : numericMixedCheck b10855 = true), Bool.true_or]

private theorem pass10855 : (mixedCheck b10855 || distinguishes numericPairs b10855 || distinguishes area38Feature b10855) = true := by
  rw [baseline10855, Bool.true_or]

def b10856 : Bucket := ([6732, 390, 1540], [[8, 5, 5, 4, 4, 3, 3, 2, 2, 1, 1]])

private theorem hs10856 : b10856.2.all (fun w => decide (numericShortKey w = b10856.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10856 : (mixedCheck b10856 || distinguishes numericPairs b10856) = true := by
  rw [show mixedCheck b10856 = true from (numericMixedCheck_eq b10856).symm.trans (by decide +kernel : numericMixedCheck b10856 = true), Bool.true_or]

private theorem pass10856 : (mixedCheck b10856 || distinguishes numericPairs b10856 || distinguishes area38Feature b10856) = true := by
  rw [baseline10856, Bool.true_or]

def b10857 : Bucket := ([6732, 393, 1538], [[7, 7, 5, 4, 4, 3, 2, 2, 2, 1, 1]])

private theorem hs10857 : b10857.2.all (fun w => decide (numericShortKey w = b10857.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10857 : (mixedCheck b10857 || distinguishes numericPairs b10857) = true := by
  rw [show mixedCheck b10857 = true from (numericMixedCheck_eq b10857).symm.trans (by decide +kernel : numericMixedCheck b10857 = true), Bool.true_or]

private theorem pass10857 : (mixedCheck b10857 || distinguishes numericPairs b10857 || distinguishes area38Feature b10857) = true := by
  rw [baseline10857, Bool.true_or]

def b10858 : Bucket := ([6732, 401, 1625], [[10, 5, 4, 4, 4, 4, 2, 2, 1, 1, 1]])

private theorem hs10858 : b10858.2.all (fun w => decide (numericShortKey w = b10858.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10858 : (mixedCheck b10858 || distinguishes numericPairs b10858) = true := by
  rw [show mixedCheck b10858 = true from (numericMixedCheck_eq b10858).symm.trans (by decide +kernel : numericMixedCheck b10858 = true), Bool.true_or]

private theorem pass10858 : (mixedCheck b10858 || distinguishes numericPairs b10858 || distinguishes area38Feature b10858) = true := by
  rw [baseline10858, Bool.true_or]

def b10859 : Bucket := ([6732, 412, 1654], [[9, 8, 4, 3, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs10859 : b10859.2.all (fun w => decide (numericShortKey w = b10859.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10859 : (mixedCheck b10859 || distinguishes numericPairs b10859) = true := by
  rw [show mixedCheck b10859 = true from (numericMixedCheck_eq b10859).symm.trans (by decide +kernel : numericMixedCheck b10859 = true), Bool.true_or]

private theorem pass10859 : (mixedCheck b10859 || distinguishes numericPairs b10859 || distinguishes area38Feature b10859) = true := by
  rw [baseline10859, Bool.true_or]

def b10860 : Bucket := ([6732, 414, 1660], [[10, 10, 4, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs10860 : b10860.2.all (fun w => decide (numericShortKey w = b10860.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10860 : (mixedCheck b10860 || distinguishes numericPairs b10860) = true := by
  rw [show mixedCheck b10860 = true from (numericMixedCheck_eq b10860).symm.trans (by decide +kernel : numericMixedCheck b10860 = true), Bool.true_or]

private theorem pass10860 : (mixedCheck b10860 || distinguishes numericPairs b10860 || distinguishes area38Feature b10860) = true := by
  rw [baseline10860, Bool.true_or]

def b10861 : Bucket := ([6732, 420, 1768], [[11, 5, 5, 5, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs10861 : b10861.2.all (fun w => decide (numericShortKey w = b10861.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10861 : (mixedCheck b10861 || distinguishes numericPairs b10861) = true := by
  rw [show mixedCheck b10861 = true from (numericMixedCheck_eq b10861).symm.trans (by decide +kernel : numericMixedCheck b10861 = true), Bool.true_or]

private theorem pass10861 : (mixedCheck b10861 || distinguishes numericPairs b10861 || distinguishes area38Feature b10861) = true := by
  rw [baseline10861, Bool.true_or]

def b10862 : Bucket := ([6733, 420, 1766], [[11, 6, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs10862 : b10862.2.all (fun w => decide (numericShortKey w = b10862.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10862 : (mixedCheck b10862 || distinguishes numericPairs b10862) = true := by
  rw [show mixedCheck b10862 = true from (numericMixedCheck_eq b10862).symm.trans (by decide +kernel : numericMixedCheck b10862 = true), Bool.true_or]

private theorem pass10862 : (mixedCheck b10862 || distinguishes numericPairs b10862 || distinguishes area38Feature b10862) = true := by
  rw [baseline10862, Bool.true_or]

def b10863 : Bucket := ([6734, 399, 1598], [[9, 6, 5, 5, 5, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10863 : b10863.2.all (fun w => decide (numericShortKey w = b10863.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10863 : (mixedCheck b10863 || distinguishes numericPairs b10863) = true := by
  rw [show mixedCheck b10863 = true from (numericMixedCheck_eq b10863).symm.trans (by decide +kernel : numericMixedCheck b10863 = true), Bool.true_or]

private theorem pass10863 : (mixedCheck b10863 || distinguishes numericPairs b10863 || distinguishes area38Feature b10863) = true := by
  rw [baseline10863, Bool.true_or]

def b10864 : Bucket := ([6734, 429, 1832], [[12, 6, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10864 : b10864.2.all (fun w => decide (numericShortKey w = b10864.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10864 : (mixedCheck b10864 || distinguishes numericPairs b10864) = true := by
  rw [show mixedCheck b10864 = true from (numericMixedCheck_eq b10864).symm.trans (by decide +kernel : numericMixedCheck b10864 = true), Bool.true_or]

private theorem pass10864 : (mixedCheck b10864 || distinguishes numericPairs b10864 || distinguishes area38Feature b10864) = true := by
  rw [baseline10864, Bool.true_or]

def b10865 : Bucket := ([6735, 415, 1708], [[9, 5, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10865 : b10865.2.all (fun w => decide (numericShortKey w = b10865.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10865 : (mixedCheck b10865 || distinguishes numericPairs b10865) = true := by
  rw [show mixedCheck b10865 = true from (numericMixedCheck_eq b10865).symm.trans (by decide +kernel : numericMixedCheck b10865 = true), Bool.true_or]

private theorem pass10865 : (mixedCheck b10865 || distinguishes numericPairs b10865 || distinguishes area38Feature b10865) = true := by
  rw [baseline10865, Bool.true_or]

def b10866 : Bucket := ([6735, 417, 1722], [[9, 5, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10866 : b10866.2.all (fun w => decide (numericShortKey w = b10866.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10866 : (mixedCheck b10866 || distinguishes numericPairs b10866) = true := by
  rw [show mixedCheck b10866 = true from (numericMixedCheck_eq b10866).symm.trans (by decide +kernel : numericMixedCheck b10866 = true), Bool.true_or]

private theorem pass10866 : (mixedCheck b10866 || distinguishes numericPairs b10866 || distinguishes area38Feature b10866) = true := by
  rw [baseline10866, Bool.true_or]

def b10867 : Bucket := ([6735, 421, 1738], [[10, 9, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10867 : b10867.2.all (fun w => decide (numericShortKey w = b10867.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10867 : (mixedCheck b10867 || distinguishes numericPairs b10867) = true := by
  rw [show mixedCheck b10867 = true from (numericMixedCheck_eq b10867).symm.trans (by decide +kernel : numericMixedCheck b10867 = true), Bool.true_or]

private theorem pass10867 : (mixedCheck b10867 || distinguishes numericPairs b10867 || distinguishes area38Feature b10867) = true := by
  rw [baseline10867, Bool.true_or]

def b10868 : Bucket := ([6735, 425, 1740], [[10, 8, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10868 : b10868.2.all (fun w => decide (numericShortKey w = b10868.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10868 : (mixedCheck b10868 || distinguishes numericPairs b10868) = true := by
  rw [show mixedCheck b10868 = true from (numericMixedCheck_eq b10868).symm.trans (by decide +kernel : numericMixedCheck b10868 = true), Bool.true_or]

private theorem pass10868 : (mixedCheck b10868 || distinguishes numericPairs b10868 || distinguishes area38Feature b10868) = true := by
  rw [baseline10868, Bool.true_or]

def b10869 : Bucket := ([6736, 409, 1645], [[8, 7, 5, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs10869 : b10869.2.all (fun w => decide (numericShortKey w = b10869.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10869 : (mixedCheck b10869 || distinguishes numericPairs b10869) = true := by
  rw [show mixedCheck b10869 = true from (numericMixedCheck_eq b10869).symm.trans (by decide +kernel : numericMixedCheck b10869 = true), Bool.true_or]

private theorem pass10869 : (mixedCheck b10869 || distinguishes numericPairs b10869 || distinguishes area38Feature b10869) = true := by
  rw [baseline10869, Bool.true_or]

def b10870 : Bucket := ([6736, 430, 1833], [[11, 6, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10870 : b10870.2.all (fun w => decide (numericShortKey w = b10870.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10870 : (mixedCheck b10870 || distinguishes numericPairs b10870) = true := by
  rw [show mixedCheck b10870 = true from (numericMixedCheck_eq b10870).symm.trans (by decide +kernel : numericMixedCheck b10870 = true), Bool.true_or]

private theorem pass10870 : (mixedCheck b10870 || distinguishes numericPairs b10870 || distinguishes area38Feature b10870) = true := by
  rw [baseline10870, Bool.true_or]

def b10871 : Bucket := ([6737, 384, 1490], [[9, 6, 5, 5, 5, 3, 2, 2, 1], [9, 8, 6, 5, 5, 2, 1, 1, 1]])

private theorem hs10871 : b10871.2.all (fun w => decide (numericShortKey w = b10871.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10871 : (mixedCheck b10871 || distinguishes numericPairs b10871) = true := by
  rw [show mixedCheck b10871 = true from (numericMixedCheck_eq b10871).symm.trans (by decide +kernel : numericMixedCheck b10871 = true), Bool.true_or]

private theorem pass10871 : (mixedCheck b10871 || distinguishes numericPairs b10871 || distinguishes area38Feature b10871) = true := by
  rw [baseline10871, Bool.true_or]

def b10872 : Bucket := ([6737, 405, 1631], [[8, 8, 5, 4, 4, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs10872 : b10872.2.all (fun w => decide (numericShortKey w = b10872.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10872 : (mixedCheck b10872 || distinguishes numericPairs b10872) = true := by
  rw [show mixedCheck b10872 = true from (numericMixedCheck_eq b10872).symm.trans (by decide +kernel : numericMixedCheck b10872 = true), Bool.true_or]

private theorem pass10872 : (mixedCheck b10872 || distinguishes numericPairs b10872 || distinguishes area38Feature b10872) = true := by
  rw [baseline10872, Bool.true_or]

def b10873 : Bucket := ([6737, 424, 1763], [[10, 6, 5, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10873 : b10873.2.all (fun w => decide (numericShortKey w = b10873.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10873 : (mixedCheck b10873 || distinguishes numericPairs b10873) = true := by
  rw [show mixedCheck b10873 = true from (numericMixedCheck_eq b10873).symm.trans (by decide +kernel : numericMixedCheck b10873 = true), Bool.true_or]

private theorem pass10873 : (mixedCheck b10873 || distinguishes numericPairs b10873 || distinguishes area38Feature b10873) = true := by
  rw [baseline10873, Bool.true_or]

def b10874 : Bucket := ([6737, 428, 1823], [[12, 5, 5, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10874 : b10874.2.all (fun w => decide (numericShortKey w = b10874.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10874 : (mixedCheck b10874 || distinguishes numericPairs b10874) = true := by
  rw [show mixedCheck b10874 = true from (numericMixedCheck_eq b10874).symm.trans (by decide +kernel : numericMixedCheck b10874 = true), Bool.true_or]

private theorem pass10874 : (mixedCheck b10874 || distinguishes numericPairs b10874 || distinguishes area38Feature b10874) = true := by
  rw [baseline10874, Bool.true_or]

def b10875 : Bucket := ([6738, 432, 1812], [[12, 6, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10875 : b10875.2.all (fun w => decide (numericShortKey w = b10875.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10875 : (mixedCheck b10875 || distinguishes numericPairs b10875) = true := by
  rw [show mixedCheck b10875 = true from (numericMixedCheck_eq b10875).symm.trans (by decide +kernel : numericMixedCheck b10875 = true), Bool.true_or]

private theorem pass10875 : (mixedCheck b10875 || distinguishes numericPairs b10875 || distinguishes area38Feature b10875) = true := by
  rw [baseline10875, Bool.true_or]

def b10876 : Bucket := ([6739, 390, 1508], [[8, 8, 6, 4, 4, 3, 2, 2, 1]])

private theorem hs10876 : b10876.2.all (fun w => decide (numericShortKey w = b10876.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10876 : (mixedCheck b10876 || distinguishes numericPairs b10876) = true := by
  rw [show mixedCheck b10876 = true from (numericMixedCheck_eq b10876).symm.trans (by decide +kernel : numericMixedCheck b10876 = true), Bool.true_or]

private theorem pass10876 : (mixedCheck b10876 || distinguishes numericPairs b10876 || distinguishes area38Feature b10876) = true := by
  rw [baseline10876, Bool.true_or]

def b10877 : Bucket := ([6739, 391, 1531], [[8, 6, 6, 6, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs10877 : b10877.2.all (fun w => decide (numericShortKey w = b10877.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10877 : (mixedCheck b10877 || distinguishes numericPairs b10877) = true := by
  rw [show mixedCheck b10877 = true from (numericMixedCheck_eq b10877).symm.trans (by decide +kernel : numericMixedCheck b10877 = true), Bool.true_or]

private theorem pass10877 : (mixedCheck b10877 || distinguishes numericPairs b10877 || distinguishes area38Feature b10877) = true := by
  rw [baseline10877, Bool.true_or]

def b10878 : Bucket := ([6739, 402, 1604], [[7, 7, 5, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10878 : b10878.2.all (fun w => decide (numericShortKey w = b10878.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10878 : (mixedCheck b10878 || distinguishes numericPairs b10878) = true := by
  rw [show mixedCheck b10878 = true from (numericMixedCheck_eq b10878).symm.trans (by decide +kernel : numericMixedCheck b10878 = true), Bool.true_or]

private theorem pass10878 : (mixedCheck b10878 || distinguishes numericPairs b10878 || distinguishes area38Feature b10878) = true := by
  rw [baseline10878, Bool.true_or]

def b10879 : Bucket := ([6739, 406, 1640], [[8, 8, 4, 4, 4, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs10879 : b10879.2.all (fun w => decide (numericShortKey w = b10879.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10879 : (mixedCheck b10879 || distinguishes numericPairs b10879) = true := by
  rw [show mixedCheck b10879 = true from (numericMixedCheck_eq b10879).symm.trans (by decide +kernel : numericMixedCheck b10879 = true), Bool.true_or]

private theorem pass10879 : (mixedCheck b10879 || distinguishes numericPairs b10879 || distinguishes area38Feature b10879) = true := by
  rw [baseline10879, Bool.true_or]

def chunk84 : List Bucket := [b10752, b10753, b10754, b10755, b10756, b10757, b10758, b10759, b10760, b10761, b10762, b10763, b10764, b10765, b10766, b10767, b10768, b10769, b10770, b10771, b10772, b10773, b10774, b10775, b10776, b10777, b10778, b10779, b10780, b10781, b10782, b10783, b10784, b10785, b10786, b10787, b10788, b10789, b10790, b10791, b10792, b10793, b10794, b10795, b10796, b10797, b10798, b10799, b10800, b10801, b10802, b10803, b10804, b10805, b10806, b10807, b10808, b10809, b10810, b10811, b10812, b10813, b10814, b10815, b10816, b10817, b10818, b10819, b10820, b10821, b10822, b10823, b10824, b10825, b10826, b10827, b10828, b10829, b10830, b10831, b10832, b10833, b10834, b10835, b10836, b10837, b10838, b10839, b10840, b10841, b10842, b10843, b10844, b10845, b10846, b10847, b10848, b10849, b10850, b10851, b10852, b10853, b10854, b10855, b10856, b10857, b10858, b10859, b10860, b10861, b10862, b10863, b10864, b10865, b10866, b10867, b10868, b10869, b10870, b10871, b10872, b10873, b10874, b10875, b10876, b10877, b10878, b10879]

theorem chunk84_checks : chunk84.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes area38Feature g) = true := by
  simp only [chunk84, List.all_cons, List.all_nil, Bool.true_and, pass10752, pass10753, pass10754, pass10755, pass10756, pass10757, pass10758, pass10759, pass10760, pass10761, pass10762, pass10763, pass10764, pass10765, pass10766, pass10767, pass10768, pass10769, pass10770, pass10771, pass10772, pass10773, pass10774, pass10775, pass10776, pass10777, pass10778, pass10779, pass10780, pass10781, pass10782, pass10783, pass10784, pass10785, pass10786, pass10787, pass10788, pass10789, pass10790, pass10791, pass10792, pass10793, pass10794, pass10795, pass10796, pass10797, pass10798, pass10799, pass10800, pass10801, pass10802, pass10803, pass10804, pass10805, pass10806, pass10807, pass10808, pass10809, pass10810, pass10811, pass10812, pass10813, pass10814, pass10815, pass10816, pass10817, pass10818, pass10819, pass10820, pass10821, pass10822, pass10823, pass10824, pass10825, pass10826, pass10827, pass10828, pass10829, pass10830, pass10831, pass10832, pass10833, pass10834, pass10835, pass10836, pass10837, pass10838, pass10839, pass10840, pass10841, pass10842, pass10843, pass10844, pass10845, pass10846, pass10847, pass10848, pass10849, pass10850, pass10851, pass10852, pass10853, pass10854, pass10855, pass10856, pass10857, pass10858, pass10859, pass10860, pass10861, pass10862, pass10863, pass10864, pass10865, pass10866, pass10867, pass10868, pass10869, pass10870, pass10871, pass10872, pass10873, pass10874, pass10875, pass10876, pass10877, pass10878, pass10879]

theorem chunk84_keys : chunk84.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk84, List.all_cons, List.all_nil, Bool.true_and, hs10752, hs10753, hs10754, hs10755, hs10756, hs10757, hs10758, hs10759, hs10760, hs10761, hs10762, hs10763, hs10764, hs10765, hs10766, hs10767, hs10768, hs10769, hs10770, hs10771, hs10772, hs10773, hs10774, hs10775, hs10776, hs10777, hs10778, hs10779, hs10780, hs10781, hs10782, hs10783, hs10784, hs10785, hs10786, hs10787, hs10788, hs10789, hs10790, hs10791, hs10792, hs10793, hs10794, hs10795, hs10796, hs10797, hs10798, hs10799, hs10800, hs10801, hs10802, hs10803, hs10804, hs10805, hs10806, hs10807, hs10808, hs10809, hs10810, hs10811, hs10812, hs10813, hs10814, hs10815, hs10816, hs10817, hs10818, hs10819, hs10820, hs10821, hs10822, hs10823, hs10824, hs10825, hs10826, hs10827, hs10828, hs10829, hs10830, hs10831, hs10832, hs10833, hs10834, hs10835, hs10836, hs10837, hs10838, hs10839, hs10840, hs10841, hs10842, hs10843, hs10844, hs10845, hs10846, hs10847, hs10848, hs10849, hs10850, hs10851, hs10852, hs10853, hs10854, hs10855, hs10856, hs10857, hs10858, hs10859, hs10860, hs10861, hs10862, hs10863, hs10864, hs10865, hs10866, hs10867, hs10868, hs10869, hs10870, hs10871, hs10872, hs10873, hs10874, hs10875, hs10876, hs10877, hs10878, hs10879]

end AllDiagrams.NumericCompact38
