import ReturnFeature

import ListCornerPeriodComparison

import MemoKey

namespace AllDiagrams.NumericCompact37

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b10752 : Bucket := ([7665, 403, 1704], [[10, 7, 5, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs10752 : b10752.2.all (fun w => decide (numericShortKey w = b10752.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10752 : (mixedCheck b10752 || distinguishes numericPairs b10752) = true := by
  rw [show mixedCheck b10752 = true from (numericMixedCheck_eq b10752).symm.trans (by decide +kernel : numericMixedCheck b10752 = true), Bool.true_or]

private theorem pass10752 : (mixedCheck b10752 || distinguishes numericPairs b10752 || distinguishes (singletonReturnSignature [32]) b10752) = true := by
  rw [baseline10752, Bool.true_or]

def b10753 : Bucket := ([7667, 400, 1693], [[11, 6, 4, 4, 3, 3, 2, 1, 1, 1, 1], [11, 7, 6, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10753 : b10753.2.all (fun w => decide (numericShortKey w = b10753.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10753 : (mixedCheck b10753 || distinguishes numericPairs b10753) = true := by
  rw [show mixedCheck b10753 = true from (numericMixedCheck_eq b10753).symm.trans (by decide +kernel : numericMixedCheck b10753 = true), Bool.true_or]

private theorem pass10753 : (mixedCheck b10753 || distinguishes numericPairs b10753 || distinguishes (singletonReturnSignature [32]) b10753) = true := by
  rw [baseline10753, Bool.true_or]

def b10754 : Bucket := ([7667, 403, 1705], [[10, 6, 5, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10754 : b10754.2.all (fun w => decide (numericShortKey w = b10754.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10754 : (mixedCheck b10754 || distinguishes numericPairs b10754) = true := by
  rw [show mixedCheck b10754 = true from (numericMixedCheck_eq b10754).symm.trans (by decide +kernel : numericMixedCheck b10754 = true), Bool.true_or]

private theorem pass10754 : (mixedCheck b10754 || distinguishes numericPairs b10754 || distinguishes (singletonReturnSignature [32]) b10754) = true := by
  rw [baseline10754, Bool.true_or]

def b10755 : Bucket := ([7673, 406, 1739], [[11, 6, 5, 4, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10755 : b10755.2.all (fun w => decide (numericShortKey w = b10755.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10755 : (mixedCheck b10755 || distinguishes numericPairs b10755) = true := by
  rw [show mixedCheck b10755 = true from (numericMixedCheck_eq b10755).symm.trans (by decide +kernel : numericMixedCheck b10755 = true), Bool.true_or]

private theorem pass10755 : (mixedCheck b10755 || distinguishes numericPairs b10755 || distinguishes (singletonReturnSignature [32]) b10755) = true := by
  rw [baseline10755, Bool.true_or]

def b10756 : Bucket := ([7676, 387, 1594], [[10, 6, 5, 4, 4, 3, 2, 1, 1, 1], [10, 7, 6, 5, 3, 2, 1, 1, 1, 1]])

private theorem hs10756 : b10756.2.all (fun w => decide (numericShortKey w = b10756.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10756 : (mixedCheck b10756 || distinguishes numericPairs b10756) = true := by
  rw [show mixedCheck b10756 = true from (numericMixedCheck_eq b10756).symm.trans (by decide +kernel : numericMixedCheck b10756 = true), Bool.true_or]

private theorem pass10756 : (mixedCheck b10756 || distinguishes numericPairs b10756 || distinguishes (singletonReturnSignature [32]) b10756) = true := by
  rw [baseline10756, Bool.true_or]

def b10757 : Bucket := ([7677, 409, 1756], [[11, 6, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10757 : b10757.2.all (fun w => decide (numericShortKey w = b10757.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10757 : (mixedCheck b10757 || distinguishes numericPairs b10757) = true := by
  rw [show mixedCheck b10757 = true from (numericMixedCheck_eq b10757).symm.trans (by decide +kernel : numericMixedCheck b10757 = true), Bool.true_or]

private theorem pass10757 : (mixedCheck b10757 || distinguishes numericPairs b10757 || distinguishes (singletonReturnSignature [32]) b10757) = true := by
  rw [baseline10757, Bool.true_or]

def b10758 : Bucket := ([7682, 401, 1701], [[11, 6, 5, 3, 3, 3, 2, 1, 1, 1, 1], [11, 7, 6, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs10758 : b10758.2.all (fun w => decide (numericShortKey w = b10758.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10758 : (mixedCheck b10758 || distinguishes numericPairs b10758) = true := by
  rw [show mixedCheck b10758 = true from (numericMixedCheck_eq b10758).symm.trans (by decide +kernel : numericMixedCheck b10758 = true), Bool.true_or]

private theorem pass10758 : (mixedCheck b10758 || distinguishes numericPairs b10758 || distinguishes (singletonReturnSignature [32]) b10758) = true := by
  rw [baseline10758, Bool.true_or]

def b10759 : Bucket := ([7683, 399, 1677], [[10, 8, 4, 4, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs10759 : b10759.2.all (fun w => decide (numericShortKey w = b10759.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10759 : (mixedCheck b10759 || distinguishes numericPairs b10759) = true := by
  rw [show mixedCheck b10759 = true from (numericMixedCheck_eq b10759).symm.trans (by decide +kernel : numericMixedCheck b10759 = true), Bool.true_or]

private theorem pass10759 : (mixedCheck b10759 || distinguishes numericPairs b10759 || distinguishes (singletonReturnSignature [32]) b10759) = true := by
  rw [baseline10759, Bool.true_or]

def b10760 : Bucket := ([7696, 395, 1656], [[10, 6, 4, 4, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs10760 : b10760.2.all (fun w => decide (numericShortKey w = b10760.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10760 : (mixedCheck b10760 || distinguishes numericPairs b10760) = true := by
  rw [show mixedCheck b10760 = true from (numericMixedCheck_eq b10760).symm.trans (by decide +kernel : numericMixedCheck b10760 = true), Bool.true_or]

private theorem pass10760 : (mixedCheck b10760 || distinguishes numericPairs b10760 || distinguishes (singletonReturnSignature [32]) b10760) = true := by
  rw [baseline10760, Bool.true_or]

def b10761 : Bucket := ([7698, 394, 1646], [[10, 7, 5, 4, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs10761 : b10761.2.all (fun w => decide (numericShortKey w = b10761.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10761 : (mixedCheck b10761 || distinguishes numericPairs b10761) = true := by
  rw [show mixedCheck b10761 = true from (numericMixedCheck_eq b10761).symm.trans (by decide +kernel : numericMixedCheck b10761 = true), Bool.true_or]

private theorem pass10761 : (mixedCheck b10761 || distinguishes numericPairs b10761 || distinguishes (singletonReturnSignature [32]) b10761) = true := by
  rw [baseline10761, Bool.true_or]

def b10762 : Bucket := ([7698, 397, 1667], [[10, 7, 6, 4, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs10762 : b10762.2.all (fun w => decide (numericShortKey w = b10762.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10762 : (mixedCheck b10762 || distinguishes numericPairs b10762) = true := by
  rw [show mixedCheck b10762 = true from (numericMixedCheck_eq b10762).symm.trans (by decide +kernel : numericMixedCheck b10762 = true), Bool.true_or]

private theorem pass10762 : (mixedCheck b10762 || distinguishes numericPairs b10762 || distinguishes (singletonReturnSignature [32]) b10762) = true := by
  rw [baseline10762, Bool.true_or]

def b10763 : Bucket := ([7702, 404, 1722], [[10, 6, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10763 : b10763.2.all (fun w => decide (numericShortKey w = b10763.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10763 : (mixedCheck b10763 || distinguishes numericPairs b10763) = true := by
  rw [show mixedCheck b10763 = true from (numericMixedCheck_eq b10763).symm.trans (by decide +kernel : numericMixedCheck b10763 = true), Bool.true_or]

private theorem pass10763 : (mixedCheck b10763 || distinguishes numericPairs b10763 || distinguishes (singletonReturnSignature [32]) b10763) = true := by
  rw [baseline10763, Bool.true_or]

def b10764 : Bucket := ([7710, 406, 1730], [[10, 7, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10764 : b10764.2.all (fun w => decide (numericShortKey w = b10764.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10764 : (mixedCheck b10764 || distinguishes numericPairs b10764) = true := by
  rw [show mixedCheck b10764 = true from (numericMixedCheck_eq b10764).symm.trans (by decide +kernel : numericMixedCheck b10764 = true), Bool.true_or]

private theorem pass10764 : (mixedCheck b10764 || distinguishes numericPairs b10764 || distinguishes (singletonReturnSignature [32]) b10764) = true := by
  rw [baseline10764, Bool.true_or]

def b10765 : Bucket := ([7718, 410, 1763], [[12, 6, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1], [12, 7, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10765 : b10765.2.all (fun w => decide (numericShortKey w = b10765.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10765 : (mixedCheck b10765 || distinguishes numericPairs b10765) = true := by
  rw [show mixedCheck b10765 = true from (numericMixedCheck_eq b10765).symm.trans (by decide +kernel : numericMixedCheck b10765 = true), Bool.true_or]

private theorem pass10765 : (mixedCheck b10765 || distinguishes numericPairs b10765 || distinguishes (singletonReturnSignature [32]) b10765) = true := by
  rw [baseline10765, Bool.true_or]

def b10766 : Bucket := ([7727, 394, 1647], [[10, 7, 5, 5, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs10766 : b10766.2.all (fun w => decide (numericShortKey w = b10766.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10766 : (mixedCheck b10766 || distinguishes numericPairs b10766) = true := by
  rw [show mixedCheck b10766 = true from (numericMixedCheck_eq b10766).symm.trans (by decide +kernel : numericMixedCheck b10766 = true), Bool.true_or]

private theorem pass10766 : (mixedCheck b10766 || distinguishes numericPairs b10766 || distinguishes (singletonReturnSignature [32]) b10766) = true := by
  rw [baseline10766, Bool.true_or]

def b10767 : Bucket := ([7737, 387, 1578], [[9, 8, 6, 4, 3, 2, 2, 1, 1, 1]])

private theorem hs10767 : b10767.2.all (fun w => decide (numericShortKey w = b10767.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10767 : (mixedCheck b10767 || distinguishes numericPairs b10767) = true := by
  rw [show mixedCheck b10767 = true from (numericMixedCheck_eq b10767).symm.trans (by decide +kernel : numericMixedCheck b10767 = true), Bool.true_or]

private theorem pass10767 : (mixedCheck b10767 || distinguishes numericPairs b10767 || distinguishes (singletonReturnSignature [32]) b10767) = true := by
  rw [baseline10767, Bool.true_or]

def b10768 : Bucket := ([7755, 399, 1679], [[10, 8, 5, 4, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs10768 : b10768.2.all (fun w => decide (numericShortKey w = b10768.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10768 : (mixedCheck b10768 || distinguishes numericPairs b10768) = true := by
  rw [show mixedCheck b10768 = true from (numericMixedCheck_eq b10768).symm.trans (by decide +kernel : numericMixedCheck b10768 = true), Bool.true_or]

private theorem pass10768 : (mixedCheck b10768 || distinguishes numericPairs b10768 || distinguishes (singletonReturnSignature [32]) b10768) = true := by
  rw [baseline10768, Bool.true_or]

def b10769 : Bucket := ([7755, 399, 1681], [[10, 7, 5, 4, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs10769 : b10769.2.all (fun w => decide (numericShortKey w = b10769.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10769 : (mixedCheck b10769 || distinguishes numericPairs b10769) = true := by
  rw [show mixedCheck b10769 = true from (numericMixedCheck_eq b10769).symm.trans (by decide +kernel : numericMixedCheck b10769 = true), Bool.true_or]

private theorem pass10769 : (mixedCheck b10769 || distinguishes numericPairs b10769 || distinguishes (singletonReturnSignature [32]) b10769) = true := by
  rw [baseline10769, Bool.true_or]

def b10770 : Bucket := ([7756, 397, 1672], [[10, 7, 4, 4, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs10770 : b10770.2.all (fun w => decide (numericShortKey w = b10770.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10770 : (mixedCheck b10770 || distinguishes numericPairs b10770) = true := by
  rw [show mixedCheck b10770 = true from (numericMixedCheck_eq b10770).symm.trans (by decide +kernel : numericMixedCheck b10770 = true), Bool.true_or]

private theorem pass10770 : (mixedCheck b10770 || distinguishes numericPairs b10770 || distinguishes (singletonReturnSignature [32]) b10770) = true := by
  rw [baseline10770, Bool.true_or]

def b10771 : Bucket := ([7778, 390, 1612], [[9, 7, 5, 5, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs10771 : b10771.2.all (fun w => decide (numericShortKey w = b10771.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10771 : (mixedCheck b10771 || distinguishes numericPairs b10771) = true := by
  rw [show mixedCheck b10771 = true from (numericMixedCheck_eq b10771).symm.trans (by decide +kernel : numericMixedCheck b10771 = true), Bool.true_or]

private theorem pass10771 : (mixedCheck b10771 || distinguishes numericPairs b10771 || distinguishes (singletonReturnSignature [32]) b10771) = true := by
  rw [baseline10771, Bool.true_or]

def b10772 : Bucket := ([7778, 404, 1716], [[11, 7, 5, 3, 2, 2, 2, 2, 1, 1, 1], [11, 8, 4, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs10772 : b10772.2.all (fun w => decide (numericShortKey w = b10772.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10772 : (mixedCheck b10772 || distinguishes numericPairs b10772) = true := by
  rw [show mixedCheck b10772 = true from (numericMixedCheck_eq b10772).symm.trans (by decide +kernel : numericMixedCheck b10772 = true), Bool.true_or]

private theorem pass10772 : (mixedCheck b10772 || distinguishes numericPairs b10772 || distinguishes (singletonReturnSignature [32]) b10772) = true := by
  rw [baseline10772, Bool.true_or]

def b10773 : Bucket := ([7779, 406, 1737], [[11, 6, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs10773 : b10773.2.all (fun w => decide (numericShortKey w = b10773.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10773 : (mixedCheck b10773 || distinguishes numericPairs b10773) = true := by
  rw [show mixedCheck b10773 = true from (numericMixedCheck_eq b10773).symm.trans (by decide +kernel : numericMixedCheck b10773 = true), Bool.true_or]

private theorem pass10773 : (mixedCheck b10773 || distinguishes numericPairs b10773 || distinguishes (singletonReturnSignature [32]) b10773) = true := by
  rw [baseline10773, Bool.true_or]

def b10774 : Bucket := ([7780, 387, 1578], [[9, 7, 6, 4, 3, 2, 2, 2, 1, 1]])

private theorem hs10774 : b10774.2.all (fun w => decide (numericShortKey w = b10774.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10774 : (mixedCheck b10774 || distinguishes numericPairs b10774) = true := by
  rw [show mixedCheck b10774 = true from (numericMixedCheck_eq b10774).symm.trans (by decide +kernel : numericMixedCheck b10774 = true), Bool.true_or]

private theorem pass10774 : (mixedCheck b10774 || distinguishes numericPairs b10774 || distinguishes (singletonReturnSignature [32]) b10774) = true := by
  rw [baseline10774, Bool.true_or]

def b10775 : Bucket := ([7787, 398, 1669], [[9, 7, 5, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs10775 : b10775.2.all (fun w => decide (numericShortKey w = b10775.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10775 : (mixedCheck b10775 || distinguishes numericPairs b10775) = true := by
  rw [show mixedCheck b10775 = true from (numericMixedCheck_eq b10775).symm.trans (by decide +kernel : numericMixedCheck b10775 = true), Bool.true_or]

private theorem pass10775 : (mixedCheck b10775 || distinguishes numericPairs b10775 || distinguishes (singletonReturnSignature [32]) b10775) = true := by
  rw [baseline10775, Bool.true_or]

def b10776 : Bucket := ([7790, 390, 1614], [[9, 7, 5, 4, 4, 2, 2, 1, 1, 1, 1]])

private theorem hs10776 : b10776.2.all (fun w => decide (numericShortKey w = b10776.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10776 : (mixedCheck b10776 || distinguishes numericPairs b10776) = true := by
  rw [show mixedCheck b10776 = true from (numericMixedCheck_eq b10776).symm.trans (by decide +kernel : numericMixedCheck b10776 = true), Bool.true_or]

private theorem pass10776 : (mixedCheck b10776 || distinguishes numericPairs b10776 || distinguishes (singletonReturnSignature [32]) b10776) = true := by
  rw [baseline10776, Bool.true_or]

def b10777 : Bucket := ([7791, 394, 1650], [[10, 6, 5, 5, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs10777 : b10777.2.all (fun w => decide (numericShortKey w = b10777.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10777 : (mixedCheck b10777 || distinguishes numericPairs b10777) = true := by
  rw [show mixedCheck b10777 = true from (numericMixedCheck_eq b10777).symm.trans (by decide +kernel : numericMixedCheck b10777 = true), Bool.true_or]

private theorem pass10777 : (mixedCheck b10777 || distinguishes numericPairs b10777 || distinguishes (singletonReturnSignature [32]) b10777) = true := by
  rw [baseline10777, Bool.true_or]

def b10778 : Bucket := ([7791, 405, 1730], [[10, 6, 5, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10778 : b10778.2.all (fun w => decide (numericShortKey w = b10778.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10778 : (mixedCheck b10778 || distinguishes numericPairs b10778) = true := by
  rw [show mixedCheck b10778 = true from (numericMixedCheck_eq b10778).symm.trans (by decide +kernel : numericMixedCheck b10778 = true), Bool.true_or]

private theorem pass10778 : (mixedCheck b10778 || distinguishes numericPairs b10778 || distinguishes (singletonReturnSignature [32]) b10778) = true := by
  rw [baseline10778, Bool.true_or]

def b10779 : Bucket := ([7792, 385, 1570], [[9, 7, 6, 4, 3, 3, 2, 1, 1, 1]])

private theorem hs10779 : b10779.2.all (fun w => decide (numericShortKey w = b10779.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10779 : (mixedCheck b10779 || distinguishes numericPairs b10779) = true := by
  rw [show mixedCheck b10779 = true from (numericMixedCheck_eq b10779).symm.trans (by decide +kernel : numericMixedCheck b10779 = true), Bool.true_or]

private theorem pass10779 : (mixedCheck b10779 || distinguishes numericPairs b10779 || distinguishes (singletonReturnSignature [32]) b10779) = true := by
  rw [baseline10779, Bool.true_or]

def b10780 : Bucket := ([7796, 406, 1738], [[11, 7, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10780 : b10780.2.all (fun w => decide (numericShortKey w = b10780.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10780 : (mixedCheck b10780 || distinguishes numericPairs b10780) = true := by
  rw [show mixedCheck b10780 = true from (numericMixedCheck_eq b10780).symm.trans (by decide +kernel : numericMixedCheck b10780 = true), Bool.true_or]

private theorem pass10780 : (mixedCheck b10780 || distinguishes numericPairs b10780 || distinguishes (singletonReturnSignature [32]) b10780) = true := by
  rw [baseline10780, Bool.true_or]

def b10781 : Bucket := ([7815, 402, 1709], [[11, 6, 4, 4, 3, 2, 2, 2, 1, 1, 1], [11, 8, 5, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10781 : b10781.2.all (fun w => decide (numericShortKey w = b10781.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10781 : (mixedCheck b10781 || distinguishes numericPairs b10781) = true := by
  rw [show mixedCheck b10781 = true from (numericMixedCheck_eq b10781).symm.trans (by decide +kernel : numericMixedCheck b10781 = true), Bool.true_or]

private theorem pass10781 : (mixedCheck b10781 || distinguishes numericPairs b10781 || distinguishes (singletonReturnSignature [32]) b10781) = true := by
  rw [baseline10781, Bool.true_or]

def b10782 : Bucket := ([7817, 403, 1712], [[10, 7, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs10782 : b10782.2.all (fun w => decide (numericShortKey w = b10782.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10782 : (mixedCheck b10782 || distinguishes numericPairs b10782) = true := by
  rw [show mixedCheck b10782 = true from (numericMixedCheck_eq b10782).symm.trans (by decide +kernel : numericMixedCheck b10782 = true), Bool.true_or]

private theorem pass10782 : (mixedCheck b10782 || distinguishes numericPairs b10782 || distinguishes (singletonReturnSignature [32]) b10782) = true := by
  rw [baseline10782, Bool.true_or]

def b10783 : Bucket := ([7829, 394, 1653], [[10, 6, 5, 4, 4, 2, 2, 1, 1, 1, 1]])

private theorem hs10783 : b10783.2.all (fun w => decide (numericShortKey w = b10783.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10783 : (mixedCheck b10783 || distinguishes numericPairs b10783) = true := by
  rw [show mixedCheck b10783 = true from (numericMixedCheck_eq b10783).symm.trans (by decide +kernel : numericMixedCheck b10783 = true), Bool.true_or]

private theorem pass10783 : (mixedCheck b10783 || distinguishes numericPairs b10783 || distinguishes (singletonReturnSignature [32]) b10783) = true := by
  rw [baseline10783, Bool.true_or]

def b10784 : Bucket := ([7841, 396, 1666], [[10, 7, 5, 4, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs10784 : b10784.2.all (fun w => decide (numericShortKey w = b10784.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10784 : (mixedCheck b10784 || distinguishes numericPairs b10784) = true := by
  rw [show mixedCheck b10784 = true from (numericMixedCheck_eq b10784).symm.trans (by decide +kernel : numericMixedCheck b10784 = true), Bool.true_or]

private theorem pass10784 : (mixedCheck b10784 || distinguishes numericPairs b10784 || distinguishes (singletonReturnSignature [32]) b10784) = true := by
  rw [baseline10784, Bool.true_or]

def b10785 : Bucket := ([7843, 401, 1706], [[10, 6, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs10785 : b10785.2.all (fun w => decide (numericShortKey w = b10785.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10785 : (mixedCheck b10785 || distinguishes numericPairs b10785) = true := by
  rw [show mixedCheck b10785 = true from (numericMixedCheck_eq b10785).symm.trans (by decide +kernel : numericMixedCheck b10785 = true), Bool.true_or]

private theorem pass10785 : (mixedCheck b10785 || distinguishes numericPairs b10785 || distinguishes (singletonReturnSignature [32]) b10785) = true := by
  rw [baseline10785, Bool.true_or]

def b10786 : Bucket := ([7870, 398, 1678], [[10, 7, 6, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs10786 : b10786.2.all (fun w => decide (numericShortKey w = b10786.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10786 : (mixedCheck b10786 || distinguishes numericPairs b10786) = true := by
  rw [show mixedCheck b10786 = true from (numericMixedCheck_eq b10786).symm.trans (by decide +kernel : numericMixedCheck b10786 = true), Bool.true_or]

private theorem pass10786 : (mixedCheck b10786 || distinguishes numericPairs b10786 || distinguishes (singletonReturnSignature [32]) b10786) = true := by
  rw [baseline10786, Bool.true_or]

def b10787 : Bucket := ([7878, 404, 1720], [[11, 7, 4, 3, 3, 2, 2, 2, 1, 1, 1], [11, 8, 5, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs10787 : b10787.2.all (fun w => decide (numericShortKey w = b10787.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10787 : (mixedCheck b10787 || distinguishes numericPairs b10787) = true := by
  rw [show mixedCheck b10787 = true from (numericMixedCheck_eq b10787).symm.trans (by decide +kernel : numericMixedCheck b10787 = true), Bool.true_or]

private theorem pass10787 : (mixedCheck b10787 || distinguishes numericPairs b10787 || distinguishes (singletonReturnSignature [32]) b10787) = true := by
  rw [baseline10787, Bool.true_or]

def b10788 : Bucket := ([7885, 406, 1745], [[11, 6, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10788 : b10788.2.all (fun w => decide (numericShortKey w = b10788.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10788 : (mixedCheck b10788 || distinguishes numericPairs b10788) = true := by
  rw [show mixedCheck b10788 = true from (numericMixedCheck_eq b10788).symm.trans (by decide +kernel : numericMixedCheck b10788 = true), Bool.true_or]

private theorem pass10788 : (mixedCheck b10788 || distinguishes numericPairs b10788 || distinguishes (singletonReturnSignature [32]) b10788) = true := by
  rw [baseline10788, Bool.true_or]

def b10789 : Bucket := ([7896, 398, 1681], [[10, 7, 5, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs10789 : b10789.2.all (fun w => decide (numericShortKey w = b10789.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10789 : (mixedCheck b10789 || distinguishes numericPairs b10789) = true := by
  rw [show mixedCheck b10789 = true from (numericMixedCheck_eq b10789).symm.trans (by decide +kernel : numericMixedCheck b10789 = true), Bool.true_or]

private theorem pass10789 : (mixedCheck b10789 || distinguishes numericPairs b10789 || distinguishes (singletonReturnSignature [32]) b10789) = true := by
  rw [baseline10789, Bool.true_or]

def b10790 : Bucket := ([7898, 399, 1687], [[10, 7, 4, 4, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs10790 : b10790.2.all (fun w => decide (numericShortKey w = b10790.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10790 : (mixedCheck b10790 || distinguishes numericPairs b10790) = true := by
  rw [show mixedCheck b10790 = true from (numericMixedCheck_eq b10790).symm.trans (by decide +kernel : numericMixedCheck b10790 = true), Bool.true_or]

private theorem pass10790 : (mixedCheck b10790 || distinguishes numericPairs b10790 || distinguishes (singletonReturnSignature [32]) b10790) = true := by
  rw [baseline10790, Bool.true_or]

def b10791 : Bucket := ([7906, 403, 1718], [[11, 6, 5, 3, 3, 2, 2, 2, 1, 1, 1], [11, 8, 5, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs10791 : b10791.2.all (fun w => decide (numericShortKey w = b10791.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10791 : (mixedCheck b10791 || distinguishes numericPairs b10791) = true := by
  rw [show mixedCheck b10791 = true from (numericMixedCheck_eq b10791).symm.trans (by decide +kernel : numericMixedCheck b10791 = true), Bool.true_or]

private theorem pass10791 : (mixedCheck b10791 || distinguishes numericPairs b10791 || distinguishes (singletonReturnSignature [32]) b10791) = true := by
  rw [baseline10791, Bool.true_or]

def b10792 : Bucket := ([7910, 403, 1718], [[10, 7, 5, 4, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10792 : b10792.2.all (fun w => decide (numericShortKey w = b10792.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10792 : (mixedCheck b10792 || distinguishes numericPairs b10792) = true := by
  rw [show mixedCheck b10792 = true from (numericMixedCheck_eq b10792).symm.trans (by decide +kernel : numericMixedCheck b10792 = true), Bool.true_or]

private theorem pass10792 : (mixedCheck b10792 || distinguishes numericPairs b10792 || distinguishes (singletonReturnSignature [32]) b10792) = true := by
  rw [baseline10792, Bool.true_or]

def b10793 : Bucket := ([7911, 402, 1713], [[10, 6, 5, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs10793 : b10793.2.all (fun w => decide (numericShortKey w = b10793.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10793 : (mixedCheck b10793 || distinguishes numericPairs b10793) = true := by
  rw [show mixedCheck b10793 = true from (numericMixedCheck_eq b10793).symm.trans (by decide +kernel : numericMixedCheck b10793 = true), Bool.true_or]

private theorem pass10793 : (mixedCheck b10793 || distinguishes numericPairs b10793 || distinguishes (singletonReturnSignature [32]) b10793) = true := by
  rw [baseline10793, Bool.true_or]

def b10794 : Bucket := ([7922, 396, 1668], [[10, 6, 6, 4, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs10794 : b10794.2.all (fun w => decide (numericShortKey w = b10794.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10794 : (mixedCheck b10794 || distinguishes numericPairs b10794) = true := by
  rw [show mixedCheck b10794 = true from (numericMixedCheck_eq b10794).symm.trans (by decide +kernel : numericMixedCheck b10794 = true), Bool.true_or]

private theorem pass10794 : (mixedCheck b10794 || distinguishes numericPairs b10794 || distinguishes (singletonReturnSignature [32]) b10794) = true := by
  rw [baseline10794, Bool.true_or]

def b10795 : Bucket := ([7925, 407, 1750], [[11, 7, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10795 : b10795.2.all (fun w => decide (numericShortKey w = b10795.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10795 : (mixedCheck b10795 || distinguishes numericPairs b10795) = true := by
  rw [show mixedCheck b10795 = true from (numericMixedCheck_eq b10795).symm.trans (by decide +kernel : numericMixedCheck b10795 = true), Bool.true_or]

private theorem pass10795 : (mixedCheck b10795 || distinguishes numericPairs b10795 || distinguishes (singletonReturnSignature [32]) b10795) = true := by
  rw [baseline10795, Bool.true_or]

def b10796 : Bucket := ([7931, 405, 1735], [[11, 6, 5, 4, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10796 : b10796.2.all (fun w => decide (numericShortKey w = b10796.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10796 : (mixedCheck b10796 || distinguishes numericPairs b10796) = true := by
  rw [show mixedCheck b10796 = true from (numericMixedCheck_eq b10796).symm.trans (by decide +kernel : numericMixedCheck b10796 = true), Bool.true_or]

private theorem pass10796 : (mixedCheck b10796 || distinguishes numericPairs b10796 || distinguishes (singletonReturnSignature [32]) b10796) = true := by
  rw [baseline10796, Bool.true_or]

def b10797 : Bucket := ([7958, 399, 1682], [[9, 6, 5, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10797 : b10797.2.all (fun w => decide (numericShortKey w = b10797.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10797 : (mixedCheck b10797 || distinguishes numericPairs b10797) = true := by
  rw [show mixedCheck b10797 = true from (numericMixedCheck_eq b10797).symm.trans (by decide +kernel : numericMixedCheck b10797 = true), Bool.true_or]

private theorem pass10797 : (mixedCheck b10797 || distinguishes numericPairs b10797 || distinguishes (singletonReturnSignature [32]) b10797) = true := by
  rw [baseline10797, Bool.true_or]

def b10798 : Bucket := ([7958, 408, 1756], [[11, 7, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10798 : b10798.2.all (fun w => decide (numericShortKey w = b10798.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10798 : (mixedCheck b10798 || distinguishes numericPairs b10798) = true := by
  rw [show mixedCheck b10798 = true from (numericMixedCheck_eq b10798).symm.trans (by decide +kernel : numericMixedCheck b10798 = true), Bool.true_or]

private theorem pass10798 : (mixedCheck b10798 || distinguishes numericPairs b10798 || distinguishes (singletonReturnSignature [32]) b10798) = true := by
  rw [baseline10798, Bool.true_or]

def b10799 : Bucket := ([7959, 394, 1651], [[9, 6, 5, 4, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs10799 : b10799.2.all (fun w => decide (numericShortKey w = b10799.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10799 : (mixedCheck b10799 || distinguishes numericPairs b10799) = true := by
  rw [show mixedCheck b10799 = true from (numericMixedCheck_eq b10799).symm.trans (by decide +kernel : numericMixedCheck b10799 = true), Bool.true_or]

private theorem pass10799 : (mixedCheck b10799 || distinguishes numericPairs b10799 || distinguishes (singletonReturnSignature [32]) b10799) = true := by
  rw [baseline10799, Bool.true_or]

def b10800 : Bucket := ([7964, 403, 1722], [[10, 7, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10800 : b10800.2.all (fun w => decide (numericShortKey w = b10800.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10800 : (mixedCheck b10800 || distinguishes numericPairs b10800) = true := by
  rw [show mixedCheck b10800 = true from (numericMixedCheck_eq b10800).symm.trans (by decide +kernel : numericMixedCheck b10800 = true), Bool.true_or]

private theorem pass10800 : (mixedCheck b10800 || distinguishes numericPairs b10800 || distinguishes (singletonReturnSignature [32]) b10800) = true := by
  rw [baseline10800, Bool.true_or]

def b10801 : Bucket := ([7967, 387, 1587], [[9, 7, 5, 4, 3, 3, 2, 2, 1, 1]])

private theorem hs10801 : b10801.2.all (fun w => decide (numericShortKey w = b10801.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10801 : (mixedCheck b10801 || distinguishes numericPairs b10801) = true := by
  rw [show mixedCheck b10801 = true from (numericMixedCheck_eq b10801).symm.trans (by decide +kernel : numericMixedCheck b10801 = true), Bool.true_or]

private theorem pass10801 : (mixedCheck b10801 || distinguishes numericPairs b10801 || distinguishes (singletonReturnSignature [32]) b10801) = true := by
  rw [baseline10801, Bool.true_or]

def b10802 : Bucket := ([7979, 408, 1758], [[11, 7, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10802 : b10802.2.all (fun w => decide (numericShortKey w = b10802.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10802 : (mixedCheck b10802 || distinguishes numericPairs b10802) = true := by
  rw [show mixedCheck b10802 = true from (numericMixedCheck_eq b10802).symm.trans (by decide +kernel : numericMixedCheck b10802 = true), Bool.true_or]

private theorem pass10802 : (mixedCheck b10802 || distinguishes numericPairs b10802 || distinguishes (singletonReturnSignature [32]) b10802) = true := by
  rw [baseline10802, Bool.true_or]

def b10803 : Bucket := ([7990, 394, 1638], [[9, 8, 5, 4, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs10803 : b10803.2.all (fun w => decide (numericShortKey w = b10803.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10803 : (mixedCheck b10803 || distinguishes numericPairs b10803) = true := by
  rw [show mixedCheck b10803 = true from (numericMixedCheck_eq b10803).symm.trans (by decide +kernel : numericMixedCheck b10803 = true), Bool.true_or]

private theorem pass10803 : (mixedCheck b10803 || distinguishes numericPairs b10803 || distinguishes (singletonReturnSignature [32]) b10803) = true := by
  rw [baseline10803, Bool.true_or]

def b10804 : Bucket := ([7997, 407, 1755], [[11, 6, 5, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10804 : b10804.2.all (fun w => decide (numericShortKey w = b10804.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10804 : (mixedCheck b10804 || distinguishes numericPairs b10804) = true := by
  rw [show mixedCheck b10804 = true from (numericMixedCheck_eq b10804).symm.trans (by decide +kernel : numericMixedCheck b10804 = true), Bool.true_or]

private theorem pass10804 : (mixedCheck b10804 || distinguishes numericPairs b10804 || distinguishes (singletonReturnSignature [32]) b10804) = true := by
  rw [baseline10804, Bool.true_or]

def b10805 : Bucket := ([8005, 400, 1691], [[10, 8, 5, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs10805 : b10805.2.all (fun w => decide (numericShortKey w = b10805.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10805 : (mixedCheck b10805 || distinguishes numericPairs b10805) = true := by
  rw [show mixedCheck b10805 = true from (numericMixedCheck_eq b10805).symm.trans (by decide +kernel : numericMixedCheck b10805 = true), Bool.true_or]

private theorem pass10805 : (mixedCheck b10805 || distinguishes numericPairs b10805 || distinguishes (singletonReturnSignature [32]) b10805) = true := by
  rw [baseline10805, Bool.true_or]

def b10806 : Bucket := ([8006, 391, 1626], [[10, 6, 5, 4, 3, 3, 2, 2, 1, 1], [10, 8, 6, 4, 3, 2, 1, 1, 1, 1]])

private theorem hs10806 : b10806.2.all (fun w => decide (numericShortKey w = b10806.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10806 : (mixedCheck b10806 || distinguishes numericPairs b10806) = true := by
  rw [show mixedCheck b10806 = true from (numericMixedCheck_eq b10806).symm.trans (by decide +kernel : numericMixedCheck b10806 = true), Bool.true_or]

private theorem pass10806 : (mixedCheck b10806 || distinguishes numericPairs b10806 || distinguishes (singletonReturnSignature [32]) b10806) = true := by
  rw [baseline10806, Bool.true_or]

def b10807 : Bucket := ([8035, 391, 1631], [[10, 7, 5, 4, 4, 2, 2, 1, 1, 1], [10, 7, 5, 5, 3, 2, 2, 1, 1, 1]])

private theorem hs10807 : b10807.2.all (fun w => decide (numericShortKey w = b10807.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10807 : (mixedCheck b10807 || distinguishes numericPairs b10807) = true := by
  rw [show mixedCheck b10807 = true from (numericMixedCheck_eq b10807).symm.trans (by decide +kernel : numericMixedCheck b10807 = true), Bool.true_or]

private theorem pass10807 : (mixedCheck b10807 || distinguishes numericPairs b10807 || distinguishes (singletonReturnSignature [32]) b10807) = true := by
  rw [baseline10807, Bool.true_or]

def b10808 : Bucket := ([8054, 390, 1622], [[9, 6, 5, 4, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs10808 : b10808.2.all (fun w => decide (numericShortKey w = b10808.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10808 : (mixedCheck b10808 || distinguishes numericPairs b10808) = true := by
  rw [show mixedCheck b10808 = true from (numericMixedCheck_eq b10808).symm.trans (by decide +kernel : numericMixedCheck b10808 = true), Bool.true_or]

private theorem pass10808 : (mixedCheck b10808 || distinguishes numericPairs b10808 || distinguishes (singletonReturnSignature [32]) b10808) = true := by
  rw [baseline10808, Bool.true_or]

def b10809 : Bucket := ([8099, 396, 1669], [[10, 7, 6, 4, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs10809 : b10809.2.all (fun w => decide (numericShortKey w = b10809.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10809 : (mixedCheck b10809 || distinguishes numericPairs b10809) = true := by
  rw [show mixedCheck b10809 = true from (numericMixedCheck_eq b10809).symm.trans (by decide +kernel : numericMixedCheck b10809 = true), Bool.true_or]

private theorem pass10809 : (mixedCheck b10809 || distinguishes numericPairs b10809 || distinguishes (singletonReturnSignature [32]) b10809) = true := by
  rw [baseline10809, Bool.true_or]

def b10810 : Bucket := ([8110, 404, 1736], [[11, 7, 4, 4, 3, 2, 2, 1, 1, 1, 1], [11, 7, 5, 4, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs10810 : b10810.2.all (fun w => decide (numericShortKey w = b10810.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10810 : (mixedCheck b10810 || distinguishes numericPairs b10810) = true := by
  rw [show mixedCheck b10810 = true from (numericMixedCheck_eq b10810).symm.trans (by decide +kernel : numericMixedCheck b10810 = true), Bool.true_or]

private theorem pass10810 : (mixedCheck b10810 || distinguishes numericPairs b10810 || distinguishes (singletonReturnSignature [32]) b10810) = true := by
  rw [baseline10810, Bool.true_or]

def b10811 : Bucket := ([8111, 392, 1631], [[9, 7, 6, 4, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs10811 : b10811.2.all (fun w => decide (numericShortKey w = b10811.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10811 : (mixedCheck b10811 || distinguishes numericPairs b10811) = true := by
  rw [show mixedCheck b10811 = true from (numericMixedCheck_eq b10811).symm.trans (by decide +kernel : numericMixedCheck b10811 = true), Bool.true_or]

private theorem pass10811 : (mixedCheck b10811 || distinguishes numericPairs b10811 || distinguishes (singletonReturnSignature [32]) b10811) = true := by
  rw [baseline10811, Bool.true_or]

def b10812 : Bucket := ([8117, 398, 1680], [[10, 8, 5, 4, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs10812 : b10812.2.all (fun w => decide (numericShortKey w = b10812.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10812 : (mixedCheck b10812 || distinguishes numericPairs b10812) = true := by
  rw [show mixedCheck b10812 = true from (numericMixedCheck_eq b10812).symm.trans (by decide +kernel : numericMixedCheck b10812 = true), Bool.true_or]

private theorem pass10812 : (mixedCheck b10812 || distinguishes numericPairs b10812 || distinguishes (singletonReturnSignature [32]) b10812) = true := by
  rw [baseline10812, Bool.true_or]

def b10813 : Bucket := ([8119, 400, 1697], [[10, 7, 5, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs10813 : b10813.2.all (fun w => decide (numericShortKey w = b10813.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10813 : (mixedCheck b10813 || distinguishes numericPairs b10813) = true := by
  rw [show mixedCheck b10813 = true from (numericMixedCheck_eq b10813).symm.trans (by decide +kernel : numericMixedCheck b10813 = true), Bool.true_or]

private theorem pass10813 : (mixedCheck b10813 || distinguishes numericPairs b10813 || distinguishes (singletonReturnSignature [32]) b10813) = true := by
  rw [baseline10813, Bool.true_or]

def b10814 : Bucket := ([8129, 396, 1668], [[9, 6, 5, 4, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs10814 : b10814.2.all (fun w => decide (numericShortKey w = b10814.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10814 : (mixedCheck b10814 || distinguishes numericPairs b10814) = true := by
  rw [show mixedCheck b10814 = true from (numericMixedCheck_eq b10814).symm.trans (by decide +kernel : numericMixedCheck b10814 = true), Bool.true_or]

private theorem pass10814 : (mixedCheck b10814 || distinguishes numericPairs b10814 || distinguishes (singletonReturnSignature [32]) b10814) = true := by
  rw [baseline10814, Bool.true_or]

def b10815 : Bucket := ([8185, 392, 1637], [[9, 7, 5, 4, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs10815 : b10815.2.all (fun w => decide (numericShortKey w = b10815.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10815 : (mixedCheck b10815 || distinguishes numericPairs b10815) = true := by
  rw [show mixedCheck b10815 = true from (numericMixedCheck_eq b10815).symm.trans (by decide +kernel : numericMixedCheck b10815 = true), Bool.true_or]

private theorem pass10815 : (mixedCheck b10815 || distinguishes numericPairs b10815 || distinguishes (singletonReturnSignature [32]) b10815) = true := by
  rw [baseline10815, Bool.true_or]

def b10816 : Bucket := ([8207, 404, 1733], [[10, 7, 5, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10816 : b10816.2.all (fun w => decide (numericShortKey w = b10816.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10816 : (mixedCheck b10816 || distinguishes numericPairs b10816) = true := by
  rw [show mixedCheck b10816 = true from (numericMixedCheck_eq b10816).symm.trans (by decide +kernel : numericMixedCheck b10816 = true), Bool.true_or]

private theorem pass10816 : (mixedCheck b10816 || distinguishes numericPairs b10816 || distinguishes (singletonReturnSignature [32]) b10816) = true := by
  rw [baseline10816, Bool.true_or]

def b10817 : Bucket := ([8210, 402, 1715], [[10, 7, 5, 4, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10817 : b10817.2.all (fun w => decide (numericShortKey w = b10817.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10817 : (mixedCheck b10817 || distinguishes numericPairs b10817) = true := by
  rw [show mixedCheck b10817 = true from (numericMixedCheck_eq b10817).symm.trans (by decide +kernel : numericMixedCheck b10817 = true), Bool.true_or]

private theorem pass10817 : (mixedCheck b10817 || distinguishes numericPairs b10817 || distinguishes (singletonReturnSignature [32]) b10817) = true := by
  rw [baseline10817, Bool.true_or]

def b10818 : Bucket := ([8231, 396, 1677], [[10, 6, 5, 4, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs10818 : b10818.2.all (fun w => decide (numericShortKey w = b10818.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10818 : (mixedCheck b10818 || distinguishes numericPairs b10818) = true := by
  rw [show mixedCheck b10818 = true from (numericMixedCheck_eq b10818).symm.trans (by decide +kernel : numericMixedCheck b10818 = true), Bool.true_or]

private theorem pass10818 : (mixedCheck b10818 || distinguishes numericPairs b10818 || distinguishes (singletonReturnSignature [32]) b10818) = true := by
  rw [baseline10818, Bool.true_or]

def b10819 : Bucket := ([8282, 394, 1650], [[9, 7, 5, 4, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs10819 : b10819.2.all (fun w => decide (numericShortKey w = b10819.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10819 : (mixedCheck b10819 || distinguishes numericPairs b10819) = true := by
  rw [show mixedCheck b10819 = true from (numericMixedCheck_eq b10819).symm.trans (by decide +kernel : numericMixedCheck b10819 = true), Bool.true_or]

private theorem pass10819 : (mixedCheck b10819 || distinguishes numericPairs b10819 || distinguishes (singletonReturnSignature [32]) b10819) = true := by
  rw [baseline10819, Bool.true_or]

def b10820 : Bucket := ([8327, 398, 1683], [[9, 7, 5, 4, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10820 : b10820.2.all (fun w => decide (numericShortKey w = b10820.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10820 : (mixedCheck b10820 || distinguishes numericPairs b10820) = true := by
  rw [show mixedCheck b10820 = true from (numericMixedCheck_eq b10820).symm.trans (by decide +kernel : numericMixedCheck b10820 = true), Bool.true_or]

private theorem pass10820 : (mixedCheck b10820 || distinguishes numericPairs b10820 || distinguishes (singletonReturnSignature [32]) b10820) = true := by
  rw [baseline10820, Bool.true_or]

def b10821 : Bucket := ([8339, 398, 1691], [[10, 6, 5, 4, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs10821 : b10821.2.all (fun w => decide (numericShortKey w = b10821.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10821 : (mixedCheck b10821 || distinguishes numericPairs b10821) = true := by
  rw [show mixedCheck b10821 = true from (numericMixedCheck_eq b10821).symm.trans (by decide +kernel : numericMixedCheck b10821 = true), Bool.true_or]

private theorem pass10821 : (mixedCheck b10821 || distinguishes numericPairs b10821 || distinguishes (singletonReturnSignature [32]) b10821) = true := by
  rw [baseline10821, Bool.true_or]

def b10822 : Bucket := ([8388, 405, 1749], [[11, 7, 5, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs10822 : b10822.2.all (fun w => decide (numericShortKey w = b10822.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10822 : (mixedCheck b10822 || distinguishes numericPairs b10822) = true := by
  rw [show mixedCheck b10822 = true from (numericMixedCheck_eq b10822).symm.trans (by decide +kernel : numericMixedCheck b10822 = true), Bool.true_or]

private theorem pass10822 : (mixedCheck b10822 || distinguishes numericPairs b10822 || distinguishes (singletonReturnSignature [32]) b10822) = true := by
  rw [baseline10822, Bool.true_or]

def b10823 : Bucket := ([8390, 402, 1725], [[10, 6, 5, 4, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10823 : b10823.2.all (fun w => decide (numericShortKey w = b10823.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10823 : (mixedCheck b10823 || distinguishes numericPairs b10823) = true := by
  rw [show mixedCheck b10823 = true from (numericMixedCheck_eq b10823).symm.trans (by decide +kernel : numericMixedCheck b10823 = true), Bool.true_or]

private theorem pass10823 : (mixedCheck b10823 || distinguishes numericPairs b10823 || distinguishes (singletonReturnSignature [32]) b10823) = true := by
  rw [baseline10823, Bool.true_or]

def b10824 : Bucket := ([8416, 393, 1652], [[10, 7, 5, 4, 3, 3, 2, 1, 1, 1], [10, 7, 6, 4, 3, 2, 2, 1, 1, 1]])

private theorem hs10824 : b10824.2.all (fun w => decide (numericShortKey w = b10824.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10824 : (mixedCheck b10824 || distinguishes numericPairs b10824) = true := by
  rw [show mixedCheck b10824 = true from (numericMixedCheck_eq b10824).symm.trans (by decide +kernel : numericMixedCheck b10824 = true), Bool.true_or]

private theorem pass10824 : (mixedCheck b10824 || distinguishes numericPairs b10824 || distinguishes (singletonReturnSignature [32]) b10824) = true := by
  rw [baseline10824, Bool.true_or]

def b10825 : Bucket := ([8422, 395, 1662], [[10, 7, 5, 4, 3, 2, 2, 2, 1, 1], [10, 8, 5, 4, 3, 2, 2, 1, 1, 1]])

private theorem hs10825 : b10825.2.all (fun w => decide (numericShortKey w = b10825.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10825 : (mixedCheck b10825 || distinguishes numericPairs b10825) = true := by
  rw [show mixedCheck b10825 = true from (numericMixedCheck_eq b10825).symm.trans (by decide +kernel : numericMixedCheck b10825 = true), Bool.true_or]

private theorem pass10825 : (mixedCheck b10825 || distinguishes numericPairs b10825 || distinguishes (singletonReturnSignature [32]) b10825) = true := by
  rw [baseline10825, Bool.true_or]

def b10826 : Bucket := ([8474, 403, 1736], [[11, 6, 5, 4, 3, 2, 2, 1, 1, 1, 1], [11, 7, 5, 4, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs10826 : b10826.2.all (fun w => decide (numericShortKey w = b10826.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10826 : (mixedCheck b10826 || distinguishes numericPairs b10826) = true := by
  rw [show mixedCheck b10826 = true from (numericMixedCheck_eq b10826).symm.trans (by decide +kernel : numericMixedCheck b10826 = true), Bool.true_or]

private theorem pass10826 : (mixedCheck b10826 || distinguishes numericPairs b10826 || distinguishes (singletonReturnSignature [32]) b10826) = true := by
  rw [baseline10826, Bool.true_or]

def b10827 : Bucket := ([8787, 400, 1717], [[10, 7, 5, 4, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs10827 : b10827.2.all (fun w => decide (numericShortKey w = b10827.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10827 : (mixedCheck b10827 || distinguishes numericPairs b10827) = true := by
  rw [show mixedCheck b10827 = true from (numericMixedCheck_eq b10827).symm.trans (by decide +kernel : numericMixedCheck b10827 = true), Bool.true_or]

private theorem pass10827 : (mixedCheck b10827 || distinguishes numericPairs b10827 || distinguishes (singletonReturnSignature [32]) b10827) = true := by
  rw [baseline10827, Bool.true_or]

def chunk84 : List Bucket := [b10752, b10753, b10754, b10755, b10756, b10757, b10758, b10759, b10760, b10761, b10762, b10763, b10764, b10765, b10766, b10767, b10768, b10769, b10770, b10771, b10772, b10773, b10774, b10775, b10776, b10777, b10778, b10779, b10780, b10781, b10782, b10783, b10784, b10785, b10786, b10787, b10788, b10789, b10790, b10791, b10792, b10793, b10794, b10795, b10796, b10797, b10798, b10799, b10800, b10801, b10802, b10803, b10804, b10805, b10806, b10807, b10808, b10809, b10810, b10811, b10812, b10813, b10814, b10815, b10816, b10817, b10818, b10819, b10820, b10821, b10822, b10823, b10824, b10825, b10826, b10827]

theorem chunk84_checks : chunk84.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnSignature [32]) g) = true := by
  simp only [chunk84, List.all_cons, List.all_nil, Bool.true_and, pass10752, pass10753, pass10754, pass10755, pass10756, pass10757, pass10758, pass10759, pass10760, pass10761, pass10762, pass10763, pass10764, pass10765, pass10766, pass10767, pass10768, pass10769, pass10770, pass10771, pass10772, pass10773, pass10774, pass10775, pass10776, pass10777, pass10778, pass10779, pass10780, pass10781, pass10782, pass10783, pass10784, pass10785, pass10786, pass10787, pass10788, pass10789, pass10790, pass10791, pass10792, pass10793, pass10794, pass10795, pass10796, pass10797, pass10798, pass10799, pass10800, pass10801, pass10802, pass10803, pass10804, pass10805, pass10806, pass10807, pass10808, pass10809, pass10810, pass10811, pass10812, pass10813, pass10814, pass10815, pass10816, pass10817, pass10818, pass10819, pass10820, pass10821, pass10822, pass10823, pass10824, pass10825, pass10826, pass10827]

theorem chunk84_keys : chunk84.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk84, List.all_cons, List.all_nil, Bool.true_and, hs10752, hs10753, hs10754, hs10755, hs10756, hs10757, hs10758, hs10759, hs10760, hs10761, hs10762, hs10763, hs10764, hs10765, hs10766, hs10767, hs10768, hs10769, hs10770, hs10771, hs10772, hs10773, hs10774, hs10775, hs10776, hs10777, hs10778, hs10779, hs10780, hs10781, hs10782, hs10783, hs10784, hs10785, hs10786, hs10787, hs10788, hs10789, hs10790, hs10791, hs10792, hs10793, hs10794, hs10795, hs10796, hs10797, hs10798, hs10799, hs10800, hs10801, hs10802, hs10803, hs10804, hs10805, hs10806, hs10807, hs10808, hs10809, hs10810, hs10811, hs10812, hs10813, hs10814, hs10815, hs10816, hs10817, hs10818, hs10819, hs10820, hs10821, hs10822, hs10823, hs10824, hs10825, hs10826, hs10827]

end AllDiagrams.NumericCompact37
