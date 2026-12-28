import ReturnFeature

import ListCornerPeriodComparison

import MemoKey

namespace AllDiagrams.NumericCompact37

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b8832 : Bucket := ([5684, 377, 1424], [[8, 8, 4, 4, 3, 3, 2, 2, 2, 1]])

private theorem hs8832 : b8832.2.all (fun w => decide (numericShortKey w = b8832.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8832 : (mixedCheck b8832 || distinguishes numericPairs b8832) = true := by
  rw [show mixedCheck b8832 = true from (numericMixedCheck_eq b8832).symm.trans (by decide +kernel : numericMixedCheck b8832 = true), Bool.true_or]

private theorem pass8832 : (mixedCheck b8832 || distinguishes numericPairs b8832 || distinguishes (singletonReturnSignature [32]) b8832) = true := by
  rw [baseline8832, Bool.true_or]

def b8833 : Bucket := ([5685, 375, 1431], [[9, 5, 5, 4, 3, 3, 2, 2, 2, 2]])

private theorem hs8833 : b8833.2.all (fun w => decide (numericShortKey w = b8833.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8833 : (mixedCheck b8833 || distinguishes numericPairs b8833) = true := by
  rw [show mixedCheck b8833 = true from (numericMixedCheck_eq b8833).symm.trans (by decide +kernel : numericMixedCheck b8833 = true), Bool.true_or]

private theorem pass8833 : (mixedCheck b8833 || distinguishes numericPairs b8833 || distinguishes (singletonReturnSignature [32]) b8833) = true := by
  rw [baseline8833, Bool.true_or]

def b8834 : Bucket := ([5685, 379, 1452], [[7, 7, 5, 3, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs8834 : b8834.2.all (fun w => decide (numericShortKey w = b8834.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8834 : (mixedCheck b8834 || distinguishes numericPairs b8834) = true := by
  rw [show mixedCheck b8834 = true from (numericMixedCheck_eq b8834).symm.trans (by decide +kernel : numericMixedCheck b8834 = true), Bool.true_or]

private theorem pass8834 : (mixedCheck b8834 || distinguishes numericPairs b8834 || distinguishes (singletonReturnSignature [32]) b8834) = true := by
  rw [baseline8834, Bool.true_or]

def b8835 : Bucket := ([5685, 382, 1467], [[9, 6, 4, 3, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs8835 : b8835.2.all (fun w => decide (numericShortKey w = b8835.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8835 : (mixedCheck b8835 || distinguishes numericPairs b8835) = true := by
  rw [show mixedCheck b8835 = true from (numericMixedCheck_eq b8835).symm.trans (by decide +kernel : numericMixedCheck b8835 = true), Bool.true_or]

private theorem pass8835 : (mixedCheck b8835 || distinguishes numericPairs b8835 || distinguishes (singletonReturnSignature [32]) b8835) = true := by
  rw [baseline8835, Bool.true_or]

def b8836 : Bucket := ([5685, 382, 1471], [[8, 8, 5, 5, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs8836 : b8836.2.all (fun w => decide (numericShortKey w = b8836.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8836 : (mixedCheck b8836 || distinguishes numericPairs b8836) = true := by
  rw [show mixedCheck b8836 = true from (numericMixedCheck_eq b8836).symm.trans (by decide +kernel : numericMixedCheck b8836 = true), Bool.true_or]

private theorem pass8836 : (mixedCheck b8836 || distinguishes numericPairs b8836 || distinguishes (singletonReturnSignature [32]) b8836) = true := by
  rw [baseline8836, Bool.true_or]

def b8837 : Bucket := ([5686, 376, 1434], [[7, 7, 5, 4, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs8837 : b8837.2.all (fun w => decide (numericShortKey w = b8837.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8837 : (mixedCheck b8837 || distinguishes numericPairs b8837) = true := by
  rw [show mixedCheck b8837 = true from (numericMixedCheck_eq b8837).symm.trans (by decide +kernel : numericMixedCheck b8837 = true), Bool.true_or]

private theorem pass8837 : (mixedCheck b8837 || distinguishes numericPairs b8837 || distinguishes (singletonReturnSignature [32]) b8837) = true := by
  rw [baseline8837, Bool.true_or]

def b8838 : Bucket := ([5687, 366, 1376], [[8, 6, 4, 4, 4, 3, 3, 2, 2, 1]])

private theorem hs8838 : b8838.2.all (fun w => decide (numericShortKey w = b8838.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8838 : (mixedCheck b8838 || distinguishes numericPairs b8838) = true := by
  rw [show mixedCheck b8838 = true from (numericMixedCheck_eq b8838).symm.trans (by decide +kernel : numericMixedCheck b8838 = true), Bool.true_or]

private theorem pass8838 : (mixedCheck b8838 || distinguishes numericPairs b8838 || distinguishes (singletonReturnSignature [32]) b8838) = true := by
  rw [baseline8838, Bool.true_or]

def b8839 : Bucket := ([5687, 374, 1421], [[8, 6, 4, 4, 4, 2, 2, 2, 2, 2, 1]])

private theorem hs8839 : b8839.2.all (fun w => decide (numericShortKey w = b8839.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8839 : (mixedCheck b8839 || distinguishes numericPairs b8839) = true := by
  rw [show mixedCheck b8839 = true from (numericMixedCheck_eq b8839).symm.trans (by decide +kernel : numericMixedCheck b8839 = true), Bool.true_or]

private theorem pass8839 : (mixedCheck b8839 || distinguishes numericPairs b8839 || distinguishes (singletonReturnSignature [32]) b8839) = true := by
  rw [baseline8839, Bool.true_or]

def b8840 : Bucket := ([5687, 403, 1617], [[10, 8, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8840 : b8840.2.all (fun w => decide (numericShortKey w = b8840.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8840 : (mixedCheck b8840 || distinguishes numericPairs b8840) = true := by
  rw [show mixedCheck b8840 = true from (numericMixedCheck_eq b8840).symm.trans (by decide +kernel : numericMixedCheck b8840 = true), Bool.true_or]

private theorem pass8840 : (mixedCheck b8840 || distinguishes numericPairs b8840 || distinguishes (singletonReturnSignature [32]) b8840) = true := by
  rw [baseline8840, Bool.true_or]

def b8841 : Bucket := ([5687, 403, 1628], [[12, 6, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1], [12, 9, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8841 : b8841.2.all (fun w => decide (numericShortKey w = b8841.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8841 : (mixedCheck b8841 || distinguishes numericPairs b8841) = true := by
  rw [show mixedCheck b8841 = true from (numericMixedCheck_eq b8841).symm.trans (by decide +kernel : numericMixedCheck b8841 = true), Bool.true_or]

private theorem pass8841 : (mixedCheck b8841 || distinguishes numericPairs b8841 || distinguishes (singletonReturnSignature [32]) b8841) = true := by
  rw [baseline8841, Bool.true_or]

def b8842 : Bucket := ([5689, 390, 1524], [[8, 6, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8842 : b8842.2.all (fun w => decide (numericShortKey w = b8842.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8842 : (mixedCheck b8842 || distinguishes numericPairs b8842) = true := by
  rw [show mixedCheck b8842 = true from (numericMixedCheck_eq b8842).symm.trans (by decide +kernel : numericMixedCheck b8842 = true), Bool.true_or]

private theorem pass8842 : (mixedCheck b8842 || distinguishes numericPairs b8842 || distinguishes (singletonReturnSignature [32]) b8842) = true := by
  rw [baseline8842, Bool.true_or]

def b8843 : Bucket := ([5689, 393, 1534], [[10, 7, 7, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8843 : b8843.2.all (fun w => decide (numericShortKey w = b8843.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8843 : (mixedCheck b8843 || distinguishes numericPairs b8843) = true := by
  rw [show mixedCheck b8843 = true from (numericMixedCheck_eq b8843).symm.trans (by decide +kernel : numericMixedCheck b8843 = true), Bool.true_or]

private theorem pass8843 : (mixedCheck b8843 || distinguishes numericPairs b8843 || distinguishes (singletonReturnSignature [32]) b8843) = true := by
  rw [baseline8843, Bool.true_or]

def b8844 : Bucket := ([5689, 405, 1638], [[12, 8, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8844 : b8844.2.all (fun w => decide (numericShortKey w = b8844.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8844 : (mixedCheck b8844 || distinguishes numericPairs b8844) = true := by
  rw [show mixedCheck b8844 = true from (numericMixedCheck_eq b8844).symm.trans (by decide +kernel : numericMixedCheck b8844 = true), Bool.true_or]

private theorem pass8844 : (mixedCheck b8844 || distinguishes numericPairs b8844 || distinguishes (singletonReturnSignature [32]) b8844) = true := by
  rw [baseline8844, Bool.true_or]

def b8845 : Bucket := ([5690, 387, 1527], [[9, 5, 4, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs8845 : b8845.2.all (fun w => decide (numericShortKey w = b8845.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8845 : (mixedCheck b8845 || distinguishes numericPairs b8845) = true := by
  rw [show mixedCheck b8845 = true from (numericMixedCheck_eq b8845).symm.trans (by decide +kernel : numericMixedCheck b8845 = true), Bool.true_or]

private theorem pass8845 : (mixedCheck b8845 || distinguishes numericPairs b8845 || distinguishes (singletonReturnSignature [32]) b8845) = true := by
  rw [baseline8845, Bool.true_or]

def b8846 : Bucket := ([5690, 390, 1548], [[9, 5, 5, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs8846 : b8846.2.all (fun w => decide (numericShortKey w = b8846.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8846 : (mixedCheck b8846 || distinguishes numericPairs b8846) = true := by
  rw [show mixedCheck b8846 = true from (numericMixedCheck_eq b8846).symm.trans (by decide +kernel : numericMixedCheck b8846 = true), Bool.true_or]

private theorem pass8846 : (mixedCheck b8846 || distinguishes numericPairs b8846 || distinguishes (singletonReturnSignature [32]) b8846) = true := by
  rw [baseline8846, Bool.true_or]

def b8847 : Bucket := ([5691, 367, 1393], [[9, 6, 6, 6, 4, 2, 1, 1, 1, 1]])

private theorem hs8847 : b8847.2.all (fun w => decide (numericShortKey w = b8847.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8847 : (mixedCheck b8847 || distinguishes numericPairs b8847) = true := by
  rw [show mixedCheck b8847 = true from (numericMixedCheck_eq b8847).symm.trans (by decide +kernel : numericMixedCheck b8847 = true), Bool.true_or]

private theorem pass8847 : (mixedCheck b8847 || distinguishes numericPairs b8847 || distinguishes (singletonReturnSignature [32]) b8847) = true := by
  rw [baseline8847, Bool.true_or]

def b8848 : Bucket := ([5691, 373, 1409], [[9, 7, 4, 3, 3, 3, 3, 3, 1, 1]])

private theorem hs8848 : b8848.2.all (fun w => decide (numericShortKey w = b8848.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8848 : (mixedCheck b8848 || distinguishes numericPairs b8848) = true := by
  rw [show mixedCheck b8848 = true from (numericMixedCheck_eq b8848).symm.trans (by decide +kernel : numericMixedCheck b8848 = true), Bool.true_or]

private theorem pass8848 : (mixedCheck b8848 || distinguishes numericPairs b8848 || distinguishes (singletonReturnSignature [32]) b8848) = true := by
  rw [baseline8848, Bool.true_or]

def b8849 : Bucket := ([5691, 379, 1437], [[9, 6, 6, 3, 3, 2, 2, 2, 2, 2]])

private theorem hs8849 : b8849.2.all (fun w => decide (numericShortKey w = b8849.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8849 : (mixedCheck b8849 || distinguishes numericPairs b8849) = true := by
  rw [show mixedCheck b8849 = true from (numericMixedCheck_eq b8849).symm.trans (by decide +kernel : numericMixedCheck b8849 = true), Bool.true_or]

private theorem pass8849 : (mixedCheck b8849 || distinguishes numericPairs b8849 || distinguishes (singletonReturnSignature [32]) b8849) = true := by
  rw [baseline8849, Bool.true_or]

def b8850 : Bucket := ([5691, 387, 1501], [[10, 10, 5, 4, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8850 : b8850.2.all (fun w => decide (numericShortKey w = b8850.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8850 : (mixedCheck b8850 || distinguishes numericPairs b8850) = true := by
  rw [show mixedCheck b8850 = true from (numericMixedCheck_eq b8850).symm.trans (by decide +kernel : numericMixedCheck b8850 = true), Bool.true_or]

private theorem pass8850 : (mixedCheck b8850 || distinguishes numericPairs b8850 || distinguishes (singletonReturnSignature [32]) b8850) = true := by
  rw [baseline8850, Bool.true_or]

def b8851 : Bucket := ([5691, 391, 1527], [[8, 6, 5, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8851 : b8851.2.all (fun w => decide (numericShortKey w = b8851.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8851 : (mixedCheck b8851 || distinguishes numericPairs b8851) = true := by
  rw [show mixedCheck b8851 = true from (numericMixedCheck_eq b8851).symm.trans (by decide +kernel : numericMixedCheck b8851 = true), Bool.true_or]

private theorem pass8851 : (mixedCheck b8851 || distinguishes numericPairs b8851 || distinguishes (singletonReturnSignature [32]) b8851) = true := by
  rw [baseline8851, Bool.true_or]

def b8852 : Bucket := ([5691, 399, 1600], [[10, 5, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8852 : b8852.2.all (fun w => decide (numericShortKey w = b8852.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8852 : (mixedCheck b8852 || distinguishes numericPairs b8852) = true := by
  rw [show mixedCheck b8852 = true from (numericMixedCheck_eq b8852).symm.trans (by decide +kernel : numericMixedCheck b8852 = true), Bool.true_or]

private theorem pass8852 : (mixedCheck b8852 || distinguishes numericPairs b8852 || distinguishes (singletonReturnSignature [32]) b8852) = true := by
  rw [baseline8852, Bool.true_or]

def b8853 : Bucket := ([5691, 403, 1619], [[10, 8, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8853 : b8853.2.all (fun w => decide (numericShortKey w = b8853.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8853 : (mixedCheck b8853 || distinguishes numericPairs b8853) = true := by
  rw [show mixedCheck b8853 = true from (numericMixedCheck_eq b8853).symm.trans (by decide +kernel : numericMixedCheck b8853 = true), Bool.true_or]

private theorem pass8853 : (mixedCheck b8853 || distinguishes numericPairs b8853 || distinguishes (singletonReturnSignature [32]) b8853) = true := by
  rw [baseline8853, Bool.true_or]

def b8854 : Bucket := ([5692, 363, 1352], [[7, 6, 5, 4, 4, 4, 2, 2, 1, 1, 1]])

private theorem hs8854 : b8854.2.all (fun w => decide (numericShortKey w = b8854.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8854 : (mixedCheck b8854 || distinguishes numericPairs b8854) = true := by
  rw [show mixedCheck b8854 = true from (numericMixedCheck_eq b8854).symm.trans (by decide +kernel : numericMixedCheck b8854 = true), Bool.true_or]

private theorem pass8854 : (mixedCheck b8854 || distinguishes numericPairs b8854 || distinguishes (singletonReturnSignature [32]) b8854) = true := by
  rw [baseline8854, Bool.true_or]

def b8855 : Bucket := ([5692, 377, 1446], [[7, 6, 5, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs8855 : b8855.2.all (fun w => decide (numericShortKey w = b8855.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8855 : (mixedCheck b8855 || distinguishes numericPairs b8855) = true := by
  rw [show mixedCheck b8855 = true from (numericMixedCheck_eq b8855).symm.trans (by decide +kernel : numericMixedCheck b8855 = true), Bool.true_or]

private theorem pass8855 : (mixedCheck b8855 || distinguishes numericPairs b8855 || distinguishes (singletonReturnSignature [32]) b8855) = true := by
  rw [baseline8855, Bool.true_or]

def b8856 : Bucket := ([5692, 392, 1566], [[10, 5, 4, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8856 : b8856.2.all (fun w => decide (numericShortKey w = b8856.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8856 : (mixedCheck b8856 || distinguishes numericPairs b8856) = true := by
  rw [show mixedCheck b8856 = true from (numericMixedCheck_eq b8856).symm.trans (by decide +kernel : numericMixedCheck b8856 = true), Bool.true_or]

private theorem pass8856 : (mixedCheck b8856 || distinguishes numericPairs b8856 || distinguishes (singletonReturnSignature [32]) b8856) = true := by
  rw [baseline8856, Bool.true_or]

def b8857 : Bucket := ([5692, 395, 1568], [[10, 9, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8857 : b8857.2.all (fun w => decide (numericShortKey w = b8857.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8857 : (mixedCheck b8857 || distinguishes numericPairs b8857) = true := by
  rw [show mixedCheck b8857 = true from (numericMixedCheck_eq b8857).symm.trans (by decide +kernel : numericMixedCheck b8857 = true), Bool.true_or]

private theorem pass8857 : (mixedCheck b8857 || distinguishes numericPairs b8857 || distinguishes (singletonReturnSignature [32]) b8857) = true := by
  rw [baseline8857, Bool.true_or]

def b8858 : Bucket := ([5693, 384, 1451], [[9, 9, 4, 3, 3, 2, 2, 2, 2, 1]])

private theorem hs8858 : b8858.2.all (fun w => decide (numericShortKey w = b8858.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8858 : (mixedCheck b8858 || distinguishes numericPairs b8858) = true := by
  rw [show mixedCheck b8858 = true from (numericMixedCheck_eq b8858).symm.trans (by decide +kernel : numericMixedCheck b8858 = true), Bool.true_or]

private theorem pass8858 : (mixedCheck b8858 || distinguishes numericPairs b8858 || distinguishes (singletonReturnSignature [32]) b8858) = true := by
  rw [baseline8858, Bool.true_or]

def b8859 : Bucket := ([5693, 390, 1553], [[10, 6, 6, 4, 4, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8859 : b8859.2.all (fun w => decide (numericShortKey w = b8859.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8859 : (mixedCheck b8859 || distinguishes numericPairs b8859) = true := by
  rw [show mixedCheck b8859 = true from (numericMixedCheck_eq b8859).symm.trans (by decide +kernel : numericMixedCheck b8859 = true), Bool.true_or]

private theorem pass8859 : (mixedCheck b8859 || distinguishes numericPairs b8859 || distinguishes (singletonReturnSignature [32]) b8859) = true := by
  rw [baseline8859, Bool.true_or]

def b8860 : Bucket := ([5694, 372, 1420], [[8, 7, 4, 4, 4, 4, 2, 1, 1, 1, 1]])

private theorem hs8860 : b8860.2.all (fun w => decide (numericShortKey w = b8860.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8860 : (mixedCheck b8860 || distinguishes numericPairs b8860) = true := by
  rw [show mixedCheck b8860 = true from (numericMixedCheck_eq b8860).symm.trans (by decide +kernel : numericMixedCheck b8860 = true), Bool.true_or]

private theorem pass8860 : (mixedCheck b8860 || distinguishes numericPairs b8860 || distinguishes (singletonReturnSignature [32]) b8860) = true := by
  rw [baseline8860, Bool.true_or]

def b8861 : Bucket := ([5694, 380, 1450], [[8, 8, 7, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs8861 : b8861.2.all (fun w => decide (numericShortKey w = b8861.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8861 : (mixedCheck b8861 || distinguishes numericPairs b8861) = true := by
  rw [show mixedCheck b8861 = true from (numericMixedCheck_eq b8861).symm.trans (by decide +kernel : numericMixedCheck b8861 = true), Bool.true_or]

private theorem pass8861 : (mixedCheck b8861 || distinguishes numericPairs b8861 || distinguishes (singletonReturnSignature [32]) b8861) = true := by
  rw [baseline8861, Bool.true_or]

def b8862 : Bucket := ([5694, 383, 1473], [[7, 5, 5, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8862 : b8862.2.all (fun w => decide (numericShortKey w = b8862.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8862 : (mixedCheck b8862 || distinguishes numericPairs b8862) = true := by
  rw [show mixedCheck b8862 = true from (numericMixedCheck_eq b8862).symm.trans (by decide +kernel : numericMixedCheck b8862 = true), Bool.true_or]

private theorem pass8862 : (mixedCheck b8862 || distinguishes numericPairs b8862 || distinguishes (singletonReturnSignature [32]) b8862) = true := by
  rw [baseline8862, Bool.true_or]

def b8863 : Bucket := ([5694, 399, 1618], [[11, 5, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs8863 : b8863.2.all (fun w => decide (numericShortKey w = b8863.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8863 : (mixedCheck b8863 || distinguishes numericPairs b8863) = true := by
  rw [show mixedCheck b8863 = true from (numericMixedCheck_eq b8863).symm.trans (by decide +kernel : numericMixedCheck b8863 = true), Bool.true_or]

private theorem pass8863 : (mixedCheck b8863 || distinguishes numericPairs b8863 || distinguishes (singletonReturnSignature [32]) b8863) = true := by
  rw [baseline8863, Bool.true_or]

def b8864 : Bucket := ([5695, 366, 1391], [[9, 6, 5, 5, 5, 3, 1, 1, 1, 1]])

private theorem hs8864 : b8864.2.all (fun w => decide (numericShortKey w = b8864.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8864 : (mixedCheck b8864 || distinguishes numericPairs b8864) = true := by
  rw [show mixedCheck b8864 = true from (numericMixedCheck_eq b8864).symm.trans (by decide +kernel : numericMixedCheck b8864 = true), Bool.true_or]

private theorem pass8864 : (mixedCheck b8864 || distinguishes numericPairs b8864 || distinguishes (singletonReturnSignature [32]) b8864) = true := by
  rw [baseline8864, Bool.true_or]

def b8865 : Bucket := ([5695, 397, 1552], [[9, 6, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8865 : b8865.2.all (fun w => decide (numericShortKey w = b8865.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8865 : (mixedCheck b8865 || distinguishes numericPairs b8865) = true := by
  rw [show mixedCheck b8865 = true from (numericMixedCheck_eq b8865).symm.trans (by decide +kernel : numericMixedCheck b8865 = true), Bool.true_or]

private theorem pass8865 : (mixedCheck b8865 || distinguishes numericPairs b8865 || distinguishes (singletonReturnSignature [32]) b8865) = true := by
  rw [baseline8865, Bool.true_or]

def b8866 : Bucket := ([5695, 397, 1595], [[10, 8, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs8866 : b8866.2.all (fun w => decide (numericShortKey w = b8866.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8866 : (mixedCheck b8866 || distinguishes numericPairs b8866) = true := by
  rw [show mixedCheck b8866 = true from (numericMixedCheck_eq b8866).symm.trans (by decide +kernel : numericMixedCheck b8866 = true), Bool.true_or]

private theorem pass8866 : (mixedCheck b8866 || distinguishes numericPairs b8866 || distinguishes (singletonReturnSignature [32]) b8866) = true := by
  rw [baseline8866, Bool.true_or]

def b8867 : Bucket := ([5695, 399, 1603], [[10, 7, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs8867 : b8867.2.all (fun w => decide (numericShortKey w = b8867.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8867 : (mixedCheck b8867 || distinguishes numericPairs b8867) = true := by
  rw [show mixedCheck b8867 = true from (numericMixedCheck_eq b8867).symm.trans (by decide +kernel : numericMixedCheck b8867 = true), Bool.true_or]

private theorem pass8867 : (mixedCheck b8867 || distinguishes numericPairs b8867 || distinguishes (singletonReturnSignature [32]) b8867) = true := by
  rw [baseline8867, Bool.true_or]

def b8868 : Bucket := ([5696, 388, 1529], [[9, 5, 5, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs8868 : b8868.2.all (fun w => decide (numericShortKey w = b8868.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8868 : (mixedCheck b8868 || distinguishes numericPairs b8868) = true := by
  rw [show mixedCheck b8868 = true from (numericMixedCheck_eq b8868).symm.trans (by decide +kernel : numericMixedCheck b8868 = true), Bool.true_or]

private theorem pass8868 : (mixedCheck b8868 || distinguishes numericPairs b8868 || distinguishes (singletonReturnSignature [32]) b8868) = true := by
  rw [baseline8868, Bool.true_or]

def b8869 : Bucket := ([5697, 373, 1406], [[7, 6, 6, 5, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs8869 : b8869.2.all (fun w => decide (numericShortKey w = b8869.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8869 : (mixedCheck b8869 || distinguishes numericPairs b8869) = true := by
  rw [show mixedCheck b8869 = true from (numericMixedCheck_eq b8869).symm.trans (by decide +kernel : numericMixedCheck b8869 = true), Bool.true_or]

private theorem pass8869 : (mixedCheck b8869 || distinguishes numericPairs b8869 || distinguishes (singletonReturnSignature [32]) b8869) = true := by
  rw [baseline8869, Bool.true_or]

def b8870 : Bucket := ([5697, 373, 1429], [[8, 6, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs8870 : b8870.2.all (fun w => decide (numericShortKey w = b8870.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8870 : (mixedCheck b8870 || distinguishes numericPairs b8870) = true := by
  rw [show mixedCheck b8870 = true from (numericMixedCheck_eq b8870).symm.trans (by decide +kernel : numericMixedCheck b8870 = true), Bool.true_or]

private theorem pass8870 : (mixedCheck b8870 || distinguishes numericPairs b8870 || distinguishes (singletonReturnSignature [32]) b8870) = true := by
  rw [baseline8870, Bool.true_or]

def b8871 : Bucket := ([5698, 378, 1466], [[9, 7, 6, 5, 4, 1, 1, 1, 1, 1, 1]])

private theorem hs8871 : b8871.2.all (fun w => decide (numericShortKey w = b8871.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8871 : (mixedCheck b8871 || distinguishes numericPairs b8871) = true := by
  rw [show mixedCheck b8871 = true from (numericMixedCheck_eq b8871).symm.trans (by decide +kernel : numericMixedCheck b8871 = true), Bool.true_or]

private theorem pass8871 : (mixedCheck b8871 || distinguishes numericPairs b8871 || distinguishes (singletonReturnSignature [32]) b8871) = true := by
  rw [baseline8871, Bool.true_or]

def b8872 : Bucket := ([5699, 359, 1321], [[8, 6, 5, 5, 4, 3, 3, 2, 1]])

private theorem hs8872 : b8872.2.all (fun w => decide (numericShortKey w = b8872.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8872 : (mixedCheck b8872 || distinguishes numericPairs b8872) = true := by
  rw [show mixedCheck b8872 = true from (numericMixedCheck_eq b8872).symm.trans (by decide +kernel : numericMixedCheck b8872 = true), Bool.true_or]

private theorem pass8872 : (mixedCheck b8872 || distinguishes numericPairs b8872 || distinguishes (singletonReturnSignature [32]) b8872) = true := by
  rw [baseline8872, Bool.true_or]

def b8873 : Bucket := ([5699, 368, 1366], [[8, 7, 5, 5, 3, 3, 2, 2, 2]])

private theorem hs8873 : b8873.2.all (fun w => decide (numericShortKey w = b8873.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8873 : (mixedCheck b8873 || distinguishes numericPairs b8873) = true := by
  rw [show mixedCheck b8873 = true from (numericMixedCheck_eq b8873).symm.trans (by decide +kernel : numericMixedCheck b8873 = true), Bool.true_or]

private theorem pass8873 : (mixedCheck b8873 || distinguishes numericPairs b8873 || distinguishes (singletonReturnSignature [32]) b8873) = true := by
  rw [baseline8873, Bool.true_or]

def b8874 : Bucket := ([5699, 397, 1577], [[9, 5, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8874 : b8874.2.all (fun w => decide (numericShortKey w = b8874.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8874 : (mixedCheck b8874 || distinguishes numericPairs b8874) = true := by
  rw [show mixedCheck b8874 = true from (numericMixedCheck_eq b8874).symm.trans (by decide +kernel : numericMixedCheck b8874 = true), Bool.true_or]

private theorem pass8874 : (mixedCheck b8874 || distinguishes numericPairs b8874 || distinguishes (singletonReturnSignature [32]) b8874) = true := by
  rw [baseline8874, Bool.true_or]

def b8875 : Bucket := ([5700, 362, 1358], [[9, 6, 6, 5, 5, 2, 2, 1, 1], [9, 7, 5, 5, 5, 3, 1, 1, 1]])

private theorem hs8875 : b8875.2.all (fun w => decide (numericShortKey w = b8875.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8875 : (mixedCheck b8875 || distinguishes numericPairs b8875) = true := by
  rw [show mixedCheck b8875 = true from (numericMixedCheck_eq b8875).symm.trans (by decide +kernel : numericMixedCheck b8875 = true), Bool.true_or]

private theorem pass8875 : (mixedCheck b8875 || distinguishes numericPairs b8875 || distinguishes (singletonReturnSignature [32]) b8875) = true := by
  rw [baseline8875, Bool.true_or]

def b8876 : Bucket := ([5700, 375, 1423], [[8, 8, 4, 4, 4, 3, 2, 2, 1, 1]])

private theorem hs8876 : b8876.2.all (fun w => decide (numericShortKey w = b8876.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8876 : (mixedCheck b8876 || distinguishes numericPairs b8876) = true := by
  rw [show mixedCheck b8876 = true from (numericMixedCheck_eq b8876).symm.trans (by decide +kernel : numericMixedCheck b8876 = true), Bool.true_or]

private theorem pass8876 : (mixedCheck b8876 || distinguishes numericPairs b8876 || distinguishes (singletonReturnSignature [32]) b8876) = true := by
  rw [baseline8876, Bool.true_or]

def b8877 : Bucket := ([5702, 384, 1488], [[10, 9, 7, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8877 : b8877.2.all (fun w => decide (numericShortKey w = b8877.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8877 : (mixedCheck b8877 || distinguishes numericPairs b8877) = true := by
  rw [show mixedCheck b8877 = true from (numericMixedCheck_eq b8877).symm.trans (by decide +kernel : numericMixedCheck b8877 = true), Bool.true_or]

private theorem pass8877 : (mixedCheck b8877 || distinguishes numericPairs b8877 || distinguishes (singletonReturnSignature [32]) b8877) = true := by
  rw [baseline8877, Bool.true_or]

def b8878 : Bucket := ([5702, 404, 1630], [[10, 7, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8878 : b8878.2.all (fun w => decide (numericShortKey w = b8878.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8878 : (mixedCheck b8878 || distinguishes numericPairs b8878) = true := by
  rw [show mixedCheck b8878 = true from (numericMixedCheck_eq b8878).symm.trans (by decide +kernel : numericMixedCheck b8878 = true), Bool.true_or]

private theorem pass8878 : (mixedCheck b8878 || distinguishes numericPairs b8878 || distinguishes (singletonReturnSignature [32]) b8878) = true := by
  rw [baseline8878, Bool.true_or]

def b8879 : Bucket := ([5703, 369, 1366], [[8, 8, 5, 4, 3, 3, 3, 2, 1]])

private theorem hs8879 : b8879.2.all (fun w => decide (numericShortKey w = b8879.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8879 : (mixedCheck b8879 || distinguishes numericPairs b8879) = true := by
  rw [show mixedCheck b8879 = true from (numericMixedCheck_eq b8879).symm.trans (by decide +kernel : numericMixedCheck b8879 = true), Bool.true_or]

private theorem pass8879 : (mixedCheck b8879 || distinguishes numericPairs b8879 || distinguishes (singletonReturnSignature [32]) b8879) = true := by
  rw [baseline8879, Bool.true_or]

def b8880 : Bucket := ([5703, 386, 1470], [[9, 8, 4, 3, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs8880 : b8880.2.all (fun w => decide (numericShortKey w = b8880.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8880 : (mixedCheck b8880 || distinguishes numericPairs b8880) = true := by
  rw [show mixedCheck b8880 = true from (numericMixedCheck_eq b8880).symm.trans (by decide +kernel : numericMixedCheck b8880 = true), Bool.true_or]

private theorem pass8880 : (mixedCheck b8880 || distinguishes numericPairs b8880 || distinguishes (singletonReturnSignature [32]) b8880) = true := by
  rw [baseline8880, Bool.true_or]

def b8881 : Bucket := ([5703, 387, 1473], [[10, 8, 4, 3, 2, 2, 2, 2, 2, 2], [10, 10, 4, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs8881 : b8881.2.all (fun w => decide (numericShortKey w = b8881.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8881 : (mixedCheck b8881 || distinguishes numericPairs b8881) = true := by
  rw [show mixedCheck b8881 = true from (numericMixedCheck_eq b8881).symm.trans (by decide +kernel : numericMixedCheck b8881 = true), Bool.true_or]

private theorem pass8881 : (mixedCheck b8881 || distinguishes numericPairs b8881 || distinguishes (singletonReturnSignature [32]) b8881) = true := by
  rw [baseline8881, Bool.true_or]

def b8882 : Bucket := ([5704, 360, 1326], [[8, 7, 6, 4, 4, 4, 2, 1, 1]])

private theorem hs8882 : b8882.2.all (fun w => decide (numericShortKey w = b8882.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8882 : (mixedCheck b8882 || distinguishes numericPairs b8882) = true := by
  rw [show mixedCheck b8882 = true from (numericMixedCheck_eq b8882).symm.trans (by decide +kernel : numericMixedCheck b8882 = true), Bool.true_or]

private theorem pass8882 : (mixedCheck b8882 || distinguishes numericPairs b8882 || distinguishes (singletonReturnSignature [32]) b8882) = true := by
  rw [baseline8882, Bool.true_or]

def b8883 : Bucket := ([5705, 372, 1429], [[9, 5, 4, 4, 3, 3, 3, 3, 1, 1, 1]])

private theorem hs8883 : b8883.2.all (fun w => decide (numericShortKey w = b8883.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8883 : (mixedCheck b8883 || distinguishes numericPairs b8883) = true := by
  rw [show mixedCheck b8883 = true from (numericMixedCheck_eq b8883).symm.trans (by decide +kernel : numericMixedCheck b8883 = true), Bool.true_or]

private theorem pass8883 : (mixedCheck b8883 || distinguishes numericPairs b8883 || distinguishes (singletonReturnSignature [32]) b8883) = true := by
  rw [baseline8883, Bool.true_or]

def b8884 : Bucket := ([5705, 390, 1524], [[9, 9, 5, 4, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8884 : b8884.2.all (fun w => decide (numericShortKey w = b8884.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8884 : (mixedCheck b8884 || distinguishes numericPairs b8884) = true := by
  rw [show mixedCheck b8884 = true from (numericMixedCheck_eq b8884).symm.trans (by decide +kernel : numericMixedCheck b8884 = true), Bool.true_or]

private theorem pass8884 : (mixedCheck b8884 || distinguishes numericPairs b8884 || distinguishes (singletonReturnSignature [32]) b8884) = true := by
  rw [baseline8884, Bool.true_or]

def b8885 : Bucket := ([5705, 398, 1577], [[10, 6, 6, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8885 : b8885.2.all (fun w => decide (numericShortKey w = b8885.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8885 : (mixedCheck b8885 || distinguishes numericPairs b8885) = true := by
  rw [show mixedCheck b8885 = true from (numericMixedCheck_eq b8885).symm.trans (by decide +kernel : numericMixedCheck b8885 = true), Bool.true_or]

private theorem pass8885 : (mixedCheck b8885 || distinguishes numericPairs b8885 || distinguishes (singletonReturnSignature [32]) b8885) = true := by
  rw [baseline8885, Bool.true_or]

def b8886 : Bucket := ([5706, 364, 1356], [[8, 6, 6, 6, 3, 3, 2, 1, 1, 1]])

private theorem hs8886 : b8886.2.all (fun w => decide (numericShortKey w = b8886.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8886 : (mixedCheck b8886 || distinguishes numericPairs b8886) = true := by
  rw [show mixedCheck b8886 = true from (numericMixedCheck_eq b8886).symm.trans (by decide +kernel : numericMixedCheck b8886 = true), Bool.true_or]

private theorem pass8886 : (mixedCheck b8886 || distinguishes numericPairs b8886 || distinguishes (singletonReturnSignature [32]) b8886) = true := by
  rw [baseline8886, Bool.true_or]

def b8887 : Bucket := ([5709, 385, 1480], [[8, 7, 6, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8887 : b8887.2.all (fun w => decide (numericShortKey w = b8887.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8887 : (mixedCheck b8887 || distinguishes numericPairs b8887) = true := by
  rw [show mixedCheck b8887 = true from (numericMixedCheck_eq b8887).symm.trans (by decide +kernel : numericMixedCheck b8887 = true), Bool.true_or]

private theorem pass8887 : (mixedCheck b8887 || distinguishes numericPairs b8887 || distinguishes (singletonReturnSignature [32]) b8887) = true := by
  rw [baseline8887, Bool.true_or]

def b8888 : Bucket := ([5710, 387, 1532], [[9, 5, 5, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8888 : b8888.2.all (fun w => decide (numericShortKey w = b8888.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8888 : (mixedCheck b8888 || distinguishes numericPairs b8888) = true := by
  rw [show mixedCheck b8888 = true from (numericMixedCheck_eq b8888).symm.trans (by decide +kernel : numericMixedCheck b8888 = true), Bool.true_or]

private theorem pass8888 : (mixedCheck b8888 || distinguishes numericPairs b8888 || distinguishes (singletonReturnSignature [32]) b8888) = true := by
  rw [baseline8888, Bool.true_or]

def b8889 : Bucket := ([5710, 409, 1673], [[12, 6, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8889 : b8889.2.all (fun w => decide (numericShortKey w = b8889.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8889 : (mixedCheck b8889 || distinguishes numericPairs b8889) = true := by
  rw [show mixedCheck b8889 = true from (numericMixedCheck_eq b8889).symm.trans (by decide +kernel : numericMixedCheck b8889 = true), Bool.true_or]

private theorem pass8889 : (mixedCheck b8889 || distinguishes numericPairs b8889 || distinguishes (singletonReturnSignature [32]) b8889) = true := by
  rw [baseline8889, Bool.true_or]

def b8890 : Bucket := ([5712, 363, 1362], [[9, 6, 6, 6, 4, 2, 2, 1, 1], [9, 7, 5, 5, 4, 4, 1, 1, 1]])

private theorem hs8890 : b8890.2.all (fun w => decide (numericShortKey w = b8890.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8890 : (mixedCheck b8890 || distinguishes numericPairs b8890) = true := by
  rw [show mixedCheck b8890 = true from (numericMixedCheck_eq b8890).symm.trans (by decide +kernel : numericMixedCheck b8890 = true), Bool.true_or]

private theorem pass8890 : (mixedCheck b8890 || distinguishes numericPairs b8890 || distinguishes (singletonReturnSignature [32]) b8890) = true := by
  rw [baseline8890, Bool.true_or]

def b8891 : Bucket := ([5712, 367, 1374], [[9, 6, 6, 6, 3, 2, 2, 2, 1], [9, 8, 5, 4, 4, 4, 1, 1, 1]])

private theorem hs8891 : b8891.2.all (fun w => decide (numericShortKey w = b8891.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8891 : (mixedCheck b8891 || distinguishes numericPairs b8891) = true := by
  rw [show mixedCheck b8891 = true from (numericMixedCheck_eq b8891).symm.trans (by decide +kernel : numericMixedCheck b8891 = true), Bool.true_or]

private theorem pass8891 : (mixedCheck b8891 || distinguishes numericPairs b8891 || distinguishes (singletonReturnSignature [32]) b8891) = true := by
  rw [baseline8891, Bool.true_or]

def b8892 : Bucket := ([5712, 376, 1431], [[8, 6, 4, 3, 3, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs8892 : b8892.2.all (fun w => decide (numericShortKey w = b8892.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8892 : (mixedCheck b8892 || distinguishes numericPairs b8892) = true := by
  rw [show mixedCheck b8892 = true from (numericMixedCheck_eq b8892).symm.trans (by decide +kernel : numericMixedCheck b8892 = true), Bool.true_or]

private theorem pass8892 : (mixedCheck b8892 || distinguishes numericPairs b8892 || distinguishes (singletonReturnSignature [32]) b8892) = true := by
  rw [baseline8892, Bool.true_or]

def b8893 : Bucket := ([5713, 370, 1382], [[8, 8, 6, 4, 4, 2, 2, 2, 1]])

private theorem hs8893 : b8893.2.all (fun w => decide (numericShortKey w = b8893.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8893 : (mixedCheck b8893 || distinguishes numericPairs b8893) = true := by
  rw [show mixedCheck b8893 = true from (numericMixedCheck_eq b8893).symm.trans (by decide +kernel : numericMixedCheck b8893 = true), Bool.true_or]

private theorem pass8893 : (mixedCheck b8893 || distinguishes numericPairs b8893 || distinguishes (singletonReturnSignature [32]) b8893) = true := by
  rw [baseline8893, Bool.true_or]

def b8894 : Bucket := ([5715, 372, 1426], [[9, 5, 5, 5, 3, 3, 3, 2, 1, 1]])

private theorem hs8894 : b8894.2.all (fun w => decide (numericShortKey w = b8894.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8894 : (mixedCheck b8894 || distinguishes numericPairs b8894) = true := by
  rw [show mixedCheck b8894 = true from (numericMixedCheck_eq b8894).symm.trans (by decide +kernel : numericMixedCheck b8894 = true), Bool.true_or]

private theorem pass8894 : (mixedCheck b8894 || distinguishes numericPairs b8894 || distinguishes (singletonReturnSignature [32]) b8894) = true := by
  rw [baseline8894, Bool.true_or]

def b8895 : Bucket := ([5715, 393, 1526], [[8, 8, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8895 : b8895.2.all (fun w => decide (numericShortKey w = b8895.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8895 : (mixedCheck b8895 || distinguishes numericPairs b8895) = true := by
  rw [show mixedCheck b8895 = true from (numericMixedCheck_eq b8895).symm.trans (by decide +kernel : numericMixedCheck b8895 = true), Bool.true_or]

private theorem pass8895 : (mixedCheck b8895 || distinguishes numericPairs b8895 || distinguishes (singletonReturnSignature [32]) b8895) = true := by
  rw [baseline8895, Bool.true_or]

def b8896 : Bucket := ([5716, 367, 1398], [[9, 6, 5, 5, 4, 4, 1, 1, 1, 1]])

private theorem hs8896 : b8896.2.all (fun w => decide (numericShortKey w = b8896.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8896 : (mixedCheck b8896 || distinguishes numericPairs b8896) = true := by
  rw [show mixedCheck b8896 = true from (numericMixedCheck_eq b8896).symm.trans (by decide +kernel : numericMixedCheck b8896 = true), Bool.true_or]

private theorem pass8896 : (mixedCheck b8896 || distinguishes numericPairs b8896 || distinguishes (singletonReturnSignature [32]) b8896) = true := by
  rw [baseline8896, Bool.true_or]

def b8897 : Bucket := ([5717, 370, 1404], [[8, 6, 5, 3, 3, 3, 3, 3, 1, 1, 1]])

private theorem hs8897 : b8897.2.all (fun w => decide (numericShortKey w = b8897.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8897 : (mixedCheck b8897 || distinguishes numericPairs b8897) = true := by
  rw [show mixedCheck b8897 = true from (numericMixedCheck_eq b8897).symm.trans (by decide +kernel : numericMixedCheck b8897 = true), Bool.true_or]

private theorem pass8897 : (mixedCheck b8897 || distinguishes numericPairs b8897 || distinguishes (singletonReturnSignature [32]) b8897) = true := by
  rw [baseline8897, Bool.true_or]

def b8898 : Bucket := ([5719, 380, 1457], [[8, 8, 5, 3, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs8898 : b8898.2.all (fun w => decide (numericShortKey w = b8898.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8898 : (mixedCheck b8898 || distinguishes numericPairs b8898) = true := by
  rw [show mixedCheck b8898 = true from (numericMixedCheck_eq b8898).symm.trans (by decide +kernel : numericMixedCheck b8898 = true), Bool.true_or]

private theorem pass8898 : (mixedCheck b8898 || distinguishes numericPairs b8898 || distinguishes (singletonReturnSignature [32]) b8898) = true := by
  rw [baseline8898, Bool.true_or]

def b8899 : Bucket := ([5720, 383, 1481], [[7, 7, 4, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs8899 : b8899.2.all (fun w => decide (numericShortKey w = b8899.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8899 : (mixedCheck b8899 || distinguishes numericPairs b8899) = true := by
  rw [show mixedCheck b8899 = true from (numericMixedCheck_eq b8899).symm.trans (by decide +kernel : numericMixedCheck b8899 = true), Bool.true_or]

private theorem pass8899 : (mixedCheck b8899 || distinguishes numericPairs b8899 || distinguishes (singletonReturnSignature [32]) b8899) = true := by
  rw [baseline8899, Bool.true_or]

def b8900 : Bucket := ([5720, 399, 1615], [[11, 5, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs8900 : b8900.2.all (fun w => decide (numericShortKey w = b8900.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8900 : (mixedCheck b8900 || distinguishes numericPairs b8900) = true := by
  rw [show mixedCheck b8900 = true from (numericMixedCheck_eq b8900).symm.trans (by decide +kernel : numericMixedCheck b8900 = true), Bool.true_or]

private theorem pass8900 : (mixedCheck b8900 || distinguishes numericPairs b8900 || distinguishes (singletonReturnSignature [32]) b8900) = true := by
  rw [baseline8900, Bool.true_or]

def b8901 : Bucket := ([5720, 402, 1631], [[11, 6, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs8901 : b8901.2.all (fun w => decide (numericShortKey w = b8901.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8901 : (mixedCheck b8901 || distinguishes numericPairs b8901) = true := by
  rw [show mixedCheck b8901 = true from (numericMixedCheck_eq b8901).symm.trans (by decide +kernel : numericMixedCheck b8901 = true), Bool.true_or]

private theorem pass8901 : (mixedCheck b8901 || distinguishes numericPairs b8901 || distinguishes (singletonReturnSignature [32]) b8901) = true := by
  rw [baseline8901, Bool.true_or]

def b8902 : Bucket := ([5721, 378, 1472], [[10, 5, 5, 5, 3, 3, 3, 1, 1, 1], [10, 7, 7, 4, 4, 1, 1, 1, 1, 1]])

private theorem hs8902 : b8902.2.all (fun w => decide (numericShortKey w = b8902.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8902 : (mixedCheck b8902 || distinguishes numericPairs b8902) = true := by
  rw [show mixedCheck b8902 = true from (numericMixedCheck_eq b8902).symm.trans (by decide +kernel : numericMixedCheck b8902 = true), Bool.true_or]

private theorem pass8902 : (mixedCheck b8902 || distinguishes numericPairs b8902 || distinguishes (singletonReturnSignature [32]) b8902) = true := by
  rw [baseline8902, Bool.true_or]

def b8903 : Bucket := ([5721, 397, 1549], [[9, 7, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8903 : b8903.2.all (fun w => decide (numericShortKey w = b8903.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8903 : (mixedCheck b8903 || distinguishes numericPairs b8903) = true := by
  rw [show mixedCheck b8903 = true from (numericMixedCheck_eq b8903).symm.trans (by decide +kernel : numericMixedCheck b8903 = true), Bool.true_or]

private theorem pass8903 : (mixedCheck b8903 || distinguishes numericPairs b8903 || distinguishes (singletonReturnSignature [32]) b8903) = true := by
  rw [baseline8903, Bool.true_or]

def b8904 : Bucket := ([5722, 366, 1367], [[7, 6, 5, 5, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs8904 : b8904.2.all (fun w => decide (numericShortKey w = b8904.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8904 : (mixedCheck b8904 || distinguishes numericPairs b8904) = true := by
  rw [show mixedCheck b8904 = true from (numericMixedCheck_eq b8904).symm.trans (by decide +kernel : numericMixedCheck b8904 = true), Bool.true_or]

private theorem pass8904 : (mixedCheck b8904 || distinguishes numericPairs b8904 || distinguishes (singletonReturnSignature [32]) b8904) = true := by
  rw [baseline8904, Bool.true_or]

def b8905 : Bucket := ([5722, 389, 1506], [[8, 8, 6, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8905 : b8905.2.all (fun w => decide (numericShortKey w = b8905.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8905 : (mixedCheck b8905 || distinguishes numericPairs b8905) = true := by
  rw [show mixedCheck b8905 = true from (numericMixedCheck_eq b8905).symm.trans (by decide +kernel : numericMixedCheck b8905 = true), Bool.true_or]

private theorem pass8905 : (mixedCheck b8905 || distinguishes numericPairs b8905 || distinguishes (singletonReturnSignature [32]) b8905) = true := by
  rw [baseline8905, Bool.true_or]

def b8906 : Bucket := ([5722, 390, 1562], [[9, 6, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs8906 : b8906.2.all (fun w => decide (numericShortKey w = b8906.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8906 : (mixedCheck b8906 || distinguishes numericPairs b8906) = true := by
  rw [show mixedCheck b8906 = true from (numericMixedCheck_eq b8906).symm.trans (by decide +kernel : numericMixedCheck b8906 = true), Bool.true_or]

private theorem pass8906 : (mixedCheck b8906 || distinguishes numericPairs b8906 || distinguishes (singletonReturnSignature [32]) b8906) = true := by
  rw [baseline8906, Bool.true_or]

def b8907 : Bucket := ([5724, 368, 1374], [[7, 6, 6, 4, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs8907 : b8907.2.all (fun w => decide (numericShortKey w = b8907.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8907 : (mixedCheck b8907 || distinguishes numericPairs b8907) = true := by
  rw [show mixedCheck b8907 = true from (numericMixedCheck_eq b8907).symm.trans (by decide +kernel : numericMixedCheck b8907 = true), Bool.true_or]

private theorem pass8907 : (mixedCheck b8907 || distinguishes numericPairs b8907 || distinguishes (singletonReturnSignature [32]) b8907) = true := by
  rw [baseline8907, Bool.true_or]

def b8908 : Bucket := ([5725, 370, 1400], [[7, 6, 5, 4, 4, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs8908 : b8908.2.all (fun w => decide (numericShortKey w = b8908.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8908 : (mixedCheck b8908 || distinguishes numericPairs b8908) = true := by
  rw [show mixedCheck b8908 = true from (numericMixedCheck_eq b8908).symm.trans (by decide +kernel : numericMixedCheck b8908 = true), Bool.true_or]

private theorem pass8908 : (mixedCheck b8908 || distinguishes numericPairs b8908 || distinguishes (singletonReturnSignature [32]) b8908) = true := by
  rw [baseline8908, Bool.true_or]

def b8909 : Bucket := ([5725, 397, 1595], [[10, 7, 6, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs8909 : b8909.2.all (fun w => decide (numericShortKey w = b8909.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8909 : (mixedCheck b8909 || distinguishes numericPairs b8909) = true := by
  rw [show mixedCheck b8909 = true from (numericMixedCheck_eq b8909).symm.trans (by decide +kernel : numericMixedCheck b8909 = true), Bool.true_or]

private theorem pass8909 : (mixedCheck b8909 || distinguishes numericPairs b8909 || distinguishes (singletonReturnSignature [32]) b8909) = true := by
  rw [baseline8909, Bool.true_or]

def b8910 : Bucket := ([5725, 401, 1609], [[11, 9, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs8910 : b8910.2.all (fun w => decide (numericShortKey w = b8910.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8910 : (mixedCheck b8910 || distinguishes numericPairs b8910) = true := by
  rw [show mixedCheck b8910 = true from (numericMixedCheck_eq b8910).symm.trans (by decide +kernel : numericMixedCheck b8910 = true), Bool.true_or]

private theorem pass8910 : (mixedCheck b8910 || distinguishes numericPairs b8910 || distinguishes (singletonReturnSignature [32]) b8910) = true := by
  rw [baseline8910, Bool.true_or]

def b8911 : Bucket := ([5726, 381, 1488], [[10, 6, 6, 6, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs8911 : b8911.2.all (fun w => decide (numericShortKey w = b8911.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8911 : (mixedCheck b8911 || distinguishes numericPairs b8911) = true := by
  rw [show mixedCheck b8911 = true from (numericMixedCheck_eq b8911).symm.trans (by decide +kernel : numericMixedCheck b8911 = true), Bool.true_or]

private theorem pass8911 : (mixedCheck b8911 || distinguishes numericPairs b8911 || distinguishes (singletonReturnSignature [32]) b8911) = true := by
  rw [baseline8911, Bool.true_or]

def b8912 : Bucket := ([5726, 392, 1520], [[8, 6, 6, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8912 : b8912.2.all (fun w => decide (numericShortKey w = b8912.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8912 : (mixedCheck b8912 || distinguishes numericPairs b8912) = true := by
  rw [show mixedCheck b8912 = true from (numericMixedCheck_eq b8912).symm.trans (by decide +kernel : numericMixedCheck b8912 = true), Bool.true_or]

private theorem pass8912 : (mixedCheck b8912 || distinguishes numericPairs b8912 || distinguishes (singletonReturnSignature [32]) b8912) = true := by
  rw [baseline8912, Bool.true_or]

def b8913 : Bucket := ([5726, 402, 1636], [[10, 6, 5, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8913 : b8913.2.all (fun w => decide (numericShortKey w = b8913.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8913 : (mixedCheck b8913 || distinguishes numericPairs b8913) = true := by
  rw [show mixedCheck b8913 = true from (numericMixedCheck_eq b8913).symm.trans (by decide +kernel : numericMixedCheck b8913 = true), Bool.true_or]

private theorem pass8913 : (mixedCheck b8913 || distinguishes numericPairs b8913 || distinguishes (singletonReturnSignature [32]) b8913) = true := by
  rw [baseline8913, Bool.true_or]

def b8914 : Bucket := ([5727, 369, 1411], [[9, 5, 5, 4, 4, 4, 2, 2, 1, 1]])

private theorem hs8914 : b8914.2.all (fun w => decide (numericShortKey w = b8914.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8914 : (mixedCheck b8914 || distinguishes numericPairs b8914) = true := by
  rw [show mixedCheck b8914 = true from (numericMixedCheck_eq b8914).symm.trans (by decide +kernel : numericMixedCheck b8914 = true), Bool.true_or]

private theorem pass8914 : (mixedCheck b8914 || distinguishes numericPairs b8914 || distinguishes (singletonReturnSignature [32]) b8914) = true := by
  rw [baseline8914, Bool.true_or]

def b8915 : Bucket := ([5727, 382, 1490], [[10, 7, 7, 5, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8915 : b8915.2.all (fun w => decide (numericShortKey w = b8915.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8915 : (mixedCheck b8915 || distinguishes numericPairs b8915) = true := by
  rw [show mixedCheck b8915 = true from (numericMixedCheck_eq b8915).symm.trans (by decide +kernel : numericMixedCheck b8915 = true), Bool.true_or]

private theorem pass8915 : (mixedCheck b8915 || distinguishes numericPairs b8915 || distinguishes (singletonReturnSignature [32]) b8915) = true := by
  rw [baseline8915, Bool.true_or]

def b8916 : Bucket := ([5727, 389, 1529], [[8, 5, 5, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8916 : b8916.2.all (fun w => decide (numericShortKey w = b8916.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8916 : (mixedCheck b8916 || distinguishes numericPairs b8916) = true := by
  rw [show mixedCheck b8916 = true from (numericMixedCheck_eq b8916).symm.trans (by decide +kernel : numericMixedCheck b8916 = true), Bool.true_or]

private theorem pass8916 : (mixedCheck b8916 || distinguishes numericPairs b8916 || distinguishes (singletonReturnSignature [32]) b8916) = true := by
  rw [baseline8916, Bool.true_or]

def b8917 : Bucket := ([5728, 377, 1443], [[7, 6, 4, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs8917 : b8917.2.all (fun w => decide (numericShortKey w = b8917.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8917 : (mixedCheck b8917 || distinguishes numericPairs b8917) = true := by
  rw [show mixedCheck b8917 = true from (numericMixedCheck_eq b8917).symm.trans (by decide +kernel : numericMixedCheck b8917 = true), Bool.true_or]

private theorem pass8917 : (mixedCheck b8917 || distinguishes numericPairs b8917 || distinguishes (singletonReturnSignature [32]) b8917) = true := by
  rw [baseline8917, Bool.true_or]

def b8918 : Bucket := ([5729, 374, 1444], [[8, 5, 5, 4, 4, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs8918 : b8918.2.all (fun w => decide (numericShortKey w = b8918.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8918 : (mixedCheck b8918 || distinguishes numericPairs b8918) = true := by
  rw [show mixedCheck b8918 = true from (numericMixedCheck_eq b8918).symm.trans (by decide +kernel : numericMixedCheck b8918 = true), Bool.true_or]

private theorem pass8918 : (mixedCheck b8918 || distinguishes numericPairs b8918 || distinguishes (singletonReturnSignature [32]) b8918) = true := by
  rw [baseline8918, Bool.true_or]

def b8919 : Bucket := ([5729, 378, 1430], [[8, 8, 5, 3, 3, 3, 2, 2, 2, 1]])

private theorem hs8919 : b8919.2.all (fun w => decide (numericShortKey w = b8919.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8919 : (mixedCheck b8919 || distinguishes numericPairs b8919) = true := by
  rw [show mixedCheck b8919 = true from (numericMixedCheck_eq b8919).symm.trans (by decide +kernel : numericMixedCheck b8919 = true), Bool.true_or]

private theorem pass8919 : (mixedCheck b8919 || distinguishes numericPairs b8919 || distinguishes (singletonReturnSignature [32]) b8919) = true := by
  rw [baseline8919, Bool.true_or]

def b8920 : Bucket := ([5730, 374, 1421], [[9, 7, 4, 4, 4, 3, 2, 2, 2], [9, 9, 6, 5, 2, 2, 2, 1, 1]])

private theorem hs8920 : b8920.2.all (fun w => decide (numericShortKey w = b8920.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8920 : (mixedCheck b8920 || distinguishes numericPairs b8920) = true := by
  rw [show mixedCheck b8920 = true from (numericMixedCheck_eq b8920).symm.trans (by decide +kernel : numericMixedCheck b8920 = true), Bool.true_or]

private theorem pass8920 : (mixedCheck b8920 || distinguishes numericPairs b8920 || distinguishes (singletonReturnSignature [32]) b8920) = true := by
  rw [baseline8920, Bool.true_or]

def b8921 : Bucket := ([5730, 401, 1594], [[10, 8, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8921 : b8921.2.all (fun w => decide (numericShortKey w = b8921.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8921 : (mixedCheck b8921 || distinguishes numericPairs b8921) = true := by
  rw [show mixedCheck b8921 = true from (numericMixedCheck_eq b8921).symm.trans (by decide +kernel : numericMixedCheck b8921 = true), Bool.true_or]

private theorem pass8921 : (mixedCheck b8921 || distinguishes numericPairs b8921 || distinguishes (singletonReturnSignature [32]) b8921) = true := by
  rw [baseline8921, Bool.true_or]

def b8922 : Bucket := ([5731, 372, 1412], [[8, 8, 6, 4, 4, 3, 1, 1, 1, 1]])

private theorem hs8922 : b8922.2.all (fun w => decide (numericShortKey w = b8922.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8922 : (mixedCheck b8922 || distinguishes numericPairs b8922) = true := by
  rw [show mixedCheck b8922 = true from (numericMixedCheck_eq b8922).symm.trans (by decide +kernel : numericMixedCheck b8922 = true), Bool.true_or]

private theorem pass8922 : (mixedCheck b8922 || distinguishes numericPairs b8922 || distinguishes (singletonReturnSignature [32]) b8922) = true := by
  rw [baseline8922, Bool.true_or]

def b8923 : Bucket := ([5731, 407, 1660], [[11, 6, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8923 : b8923.2.all (fun w => decide (numericShortKey w = b8923.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8923 : (mixedCheck b8923 || distinguishes numericPairs b8923) = true := by
  rw [show mixedCheck b8923 = true from (numericMixedCheck_eq b8923).symm.trans (by decide +kernel : numericMixedCheck b8923 = true), Bool.true_or]

private theorem pass8923 : (mixedCheck b8923 || distinguishes numericPairs b8923 || distinguishes (singletonReturnSignature [32]) b8923) = true := by
  rw [baseline8923, Bool.true_or]

def b8924 : Bucket := ([5732, 392, 1523], [[8, 6, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8924 : b8924.2.all (fun w => decide (numericShortKey w = b8924.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8924 : (mixedCheck b8924 || distinguishes numericPairs b8924) = true := by
  rw [show mixedCheck b8924 = true from (numericMixedCheck_eq b8924).symm.trans (by decide +kernel : numericMixedCheck b8924 = true), Bool.true_or]

private theorem pass8924 : (mixedCheck b8924 || distinguishes numericPairs b8924 || distinguishes (singletonReturnSignature [32]) b8924) = true := by
  rw [baseline8924, Bool.true_or]

def b8925 : Bucket := ([5733, 388, 1523], [[9, 8, 5, 4, 4, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8925 : b8925.2.all (fun w => decide (numericShortKey w = b8925.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8925 : (mixedCheck b8925 || distinguishes numericPairs b8925) = true := by
  rw [show mixedCheck b8925 = true from (numericMixedCheck_eq b8925).symm.trans (by decide +kernel : numericMixedCheck b8925 = true), Bool.true_or]

private theorem pass8925 : (mixedCheck b8925 || distinguishes numericPairs b8925 || distinguishes (singletonReturnSignature [32]) b8925) = true := by
  rw [baseline8925, Bool.true_or]

def b8926 : Bucket := ([5735, 401, 1611], [[10, 8, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs8926 : b8926.2.all (fun w => decide (numericShortKey w = b8926.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8926 : (mixedCheck b8926 || distinguishes numericPairs b8926) = true := by
  rw [show mixedCheck b8926 = true from (numericMixedCheck_eq b8926).symm.trans (by decide +kernel : numericMixedCheck b8926 = true), Bool.true_or]

private theorem pass8926 : (mixedCheck b8926 || distinguishes numericPairs b8926 || distinguishes (singletonReturnSignature [32]) b8926) = true := by
  rw [baseline8926, Bool.true_or]

def b8927 : Bucket := ([5736, 384, 1484], [[7, 7, 5, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs8927 : b8927.2.all (fun w => decide (numericShortKey w = b8927.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8927 : (mixedCheck b8927 || distinguishes numericPairs b8927) = true := by
  rw [show mixedCheck b8927 = true from (numericMixedCheck_eq b8927).symm.trans (by decide +kernel : numericMixedCheck b8927 = true), Bool.true_or]

private theorem pass8927 : (mixedCheck b8927 || distinguishes numericPairs b8927 || distinguishes (singletonReturnSignature [32]) b8927) = true := by
  rw [baseline8927, Bool.true_or]

def b8928 : Bucket := ([5736, 393, 1541], [[8, 6, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8928 : b8928.2.all (fun w => decide (numericShortKey w = b8928.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8928 : (mixedCheck b8928 || distinguishes numericPairs b8928) = true := by
  rw [show mixedCheck b8928 = true from (numericMixedCheck_eq b8928).symm.trans (by decide +kernel : numericMixedCheck b8928 = true), Bool.true_or]

private theorem pass8928 : (mixedCheck b8928 || distinguishes numericPairs b8928 || distinguishes (singletonReturnSignature [32]) b8928) = true := by
  rw [baseline8928, Bool.true_or]

def b8929 : Bucket := ([5736, 394, 1576], [[11, 6, 6, 5, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8929 : b8929.2.all (fun w => decide (numericShortKey w = b8929.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8929 : (mixedCheck b8929 || distinguishes numericPairs b8929) = true := by
  rw [show mixedCheck b8929 = true from (numericMixedCheck_eq b8929).symm.trans (by decide +kernel : numericMixedCheck b8929 = true), Bool.true_or]

private theorem pass8929 : (mixedCheck b8929 || distinguishes numericPairs b8929 || distinguishes (singletonReturnSignature [32]) b8929) = true := by
  rw [baseline8929, Bool.true_or]

def b8930 : Bucket := ([5736, 406, 1641], [[11, 6, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8930 : b8930.2.all (fun w => decide (numericShortKey w = b8930.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8930 : (mixedCheck b8930 || distinguishes numericPairs b8930) = true := by
  rw [show mixedCheck b8930 = true from (numericMixedCheck_eq b8930).symm.trans (by decide +kernel : numericMixedCheck b8930 = true), Bool.true_or]

private theorem pass8930 : (mixedCheck b8930 || distinguishes numericPairs b8930 || distinguishes (singletonReturnSignature [32]) b8930) = true := by
  rw [baseline8930, Bool.true_or]

def b8931 : Bucket := ([5738, 401, 1611], [[10, 5, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8931 : b8931.2.all (fun w => decide (numericShortKey w = b8931.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8931 : (mixedCheck b8931 || distinguishes numericPairs b8931) = true := by
  rw [show mixedCheck b8931 = true from (numericMixedCheck_eq b8931).symm.trans (by decide +kernel : numericMixedCheck b8931 = true), Bool.true_or]

private theorem pass8931 : (mixedCheck b8931 || distinguishes numericPairs b8931 || distinguishes (singletonReturnSignature [32]) b8931) = true := by
  rw [baseline8931, Bool.true_or]

def b8932 : Bucket := ([5738, 409, 1679], [[12, 6, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8932 : b8932.2.all (fun w => decide (numericShortKey w = b8932.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8932 : (mixedCheck b8932 || distinguishes numericPairs b8932) = true := by
  rw [show mixedCheck b8932 = true from (numericMixedCheck_eq b8932).symm.trans (by decide +kernel : numericMixedCheck b8932 = true), Bool.true_or]

private theorem pass8932 : (mixedCheck b8932 || distinguishes numericPairs b8932 || distinguishes (singletonReturnSignature [32]) b8932) = true := by
  rw [baseline8932, Bool.true_or]

def b8933 : Bucket := ([5739, 377, 1457], [[8, 5, 5, 3, 3, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs8933 : b8933.2.all (fun w => decide (numericShortKey w = b8933.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8933 : (mixedCheck b8933 || distinguishes numericPairs b8933) = true := by
  rw [show mixedCheck b8933 = true from (numericMixedCheck_eq b8933).symm.trans (by decide +kernel : numericMixedCheck b8933 = true), Bool.true_or]

private theorem pass8933 : (mixedCheck b8933 || distinguishes numericPairs b8933 || distinguishes (singletonReturnSignature [32]) b8933) = true := by
  rw [baseline8933, Bool.true_or]

def b8934 : Bucket := ([5739, 391, 1545], [[9, 5, 5, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8934 : b8934.2.all (fun w => decide (numericShortKey w = b8934.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8934 : (mixedCheck b8934 || distinguishes numericPairs b8934) = true := by
  rw [show mixedCheck b8934 = true from (numericMixedCheck_eq b8934).symm.trans (by decide +kernel : numericMixedCheck b8934 = true), Bool.true_or]

private theorem pass8934 : (mixedCheck b8934 || distinguishes numericPairs b8934 || distinguishes (singletonReturnSignature [32]) b8934) = true := by
  rw [baseline8934, Bool.true_or]

def b8935 : Bucket := ([5740, 378, 1432], [[9, 8, 4, 4, 3, 3, 2, 2, 2], [9, 9, 6, 4, 2, 2, 2, 2, 1]])

private theorem hs8935 : b8935.2.all (fun w => decide (numericShortKey w = b8935.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8935 : (mixedCheck b8935 || distinguishes numericPairs b8935) = true := by
  rw [show mixedCheck b8935 = true from (numericMixedCheck_eq b8935).symm.trans (by decide +kernel : numericMixedCheck b8935 = true), Bool.true_or]

private theorem pass8935 : (mixedCheck b8935 || distinguishes numericPairs b8935 || distinguishes (singletonReturnSignature [32]) b8935) = true := by
  rw [baseline8935, Bool.true_or]

def b8936 : Bucket := ([5740, 384, 1489], [[7, 6, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8936 : b8936.2.all (fun w => decide (numericShortKey w = b8936.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8936 : (mixedCheck b8936 || distinguishes numericPairs b8936) = true := by
  rw [show mixedCheck b8936 = true from (numericMixedCheck_eq b8936).symm.trans (by decide +kernel : numericMixedCheck b8936 = true), Bool.true_or]

private theorem pass8936 : (mixedCheck b8936 || distinguishes numericPairs b8936 || distinguishes (singletonReturnSignature [32]) b8936) = true := by
  rw [baseline8936, Bool.true_or]

def b8937 : Bucket := ([5740, 384, 1493], [[9, 9, 6, 4, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs8937 : b8937.2.all (fun w => decide (numericShortKey w = b8937.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8937 : (mixedCheck b8937 || distinguishes numericPairs b8937) = true := by
  rw [show mixedCheck b8937 = true from (numericMixedCheck_eq b8937).symm.trans (by decide +kernel : numericMixedCheck b8937 = true), Bool.true_or]

private theorem pass8937 : (mixedCheck b8937 || distinguishes numericPairs b8937 || distinguishes (singletonReturnSignature [32]) b8937) = true := by
  rw [baseline8937, Bool.true_or]

def b8938 : Bucket := ([5741, 372, 1411], [[7, 6, 4, 4, 3, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs8938 : b8938.2.all (fun w => decide (numericShortKey w = b8938.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8938 : (mixedCheck b8938 || distinguishes numericPairs b8938) = true := by
  rw [show mixedCheck b8938 = true from (numericMixedCheck_eq b8938).symm.trans (by decide +kernel : numericMixedCheck b8938 = true), Bool.true_or]

private theorem pass8938 : (mixedCheck b8938 || distinguishes numericPairs b8938 || distinguishes (singletonReturnSignature [32]) b8938) = true := by
  rw [baseline8938, Bool.true_or]

def b8939 : Bucket := ([5741, 388, 1544], [[10, 5, 5, 5, 4, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8939 : b8939.2.all (fun w => decide (numericShortKey w = b8939.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8939 : (mixedCheck b8939 || distinguishes numericPairs b8939) = true := by
  rw [show mixedCheck b8939 = true from (numericMixedCheck_eq b8939).symm.trans (by decide +kernel : numericMixedCheck b8939 = true), Bool.true_or]

private theorem pass8939 : (mixedCheck b8939 || distinguishes numericPairs b8939 || distinguishes (singletonReturnSignature [32]) b8939) = true := by
  rw [baseline8939, Bool.true_or]

def b8940 : Bucket := ([5741, 403, 1613], [[10, 7, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8940 : b8940.2.all (fun w => decide (numericShortKey w = b8940.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8940 : (mixedCheck b8940 || distinguishes numericPairs b8940) = true := by
  rw [show mixedCheck b8940 = true from (numericMixedCheck_eq b8940).symm.trans (by decide +kernel : numericMixedCheck b8940 = true), Bool.true_or]

private theorem pass8940 : (mixedCheck b8940 || distinguishes numericPairs b8940 || distinguishes (singletonReturnSignature [32]) b8940) = true := by
  rw [baseline8940, Bool.true_or]

def b8941 : Bucket := ([5741, 405, 1625], [[11, 5, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8941 : b8941.2.all (fun w => decide (numericShortKey w = b8941.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8941 : (mixedCheck b8941 || distinguishes numericPairs b8941) = true := by
  rw [show mixedCheck b8941 = true from (numericMixedCheck_eq b8941).symm.trans (by decide +kernel : numericMixedCheck b8941 = true), Bool.true_or]

private theorem pass8941 : (mixedCheck b8941 || distinguishes numericPairs b8941 || distinguishes (singletonReturnSignature [32]) b8941) = true := by
  rw [baseline8941, Bool.true_or]

def b8942 : Bucket := ([5742, 384, 1491], [[7, 6, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8942 : b8942.2.all (fun w => decide (numericShortKey w = b8942.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8942 : (mixedCheck b8942 || distinguishes numericPairs b8942) = true := by
  rw [show mixedCheck b8942 = true from (numericMixedCheck_eq b8942).symm.trans (by decide +kernel : numericMixedCheck b8942 = true), Bool.true_or]

private theorem pass8942 : (mixedCheck b8942 || distinguishes numericPairs b8942 || distinguishes (singletonReturnSignature [32]) b8942) = true := by
  rw [baseline8942, Bool.true_or]

def b8943 : Bucket := ([5742, 394, 1578], [[11, 6, 3, 3, 3, 3, 2, 2, 2, 1, 1], [11, 9, 6, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs8943 : b8943.2.all (fun w => decide (numericShortKey w = b8943.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8943 : (mixedCheck b8943 || distinguishes numericPairs b8943) = true := by
  rw [show mixedCheck b8943 = true from (numericMixedCheck_eq b8943).symm.trans (by decide +kernel : numericMixedCheck b8943 = true), Bool.true_or]

private theorem pass8943 : (mixedCheck b8943 || distinguishes numericPairs b8943 || distinguishes (singletonReturnSignature [32]) b8943) = true := by
  rw [baseline8943, Bool.true_or]

def b8944 : Bucket := ([5743, 361, 1335], [[8, 7, 5, 5, 4, 3, 3, 1, 1]])

private theorem hs8944 : b8944.2.all (fun w => decide (numericShortKey w = b8944.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8944 : (mixedCheck b8944 || distinguishes numericPairs b8944) = true := by
  rw [show mixedCheck b8944 = true from (numericMixedCheck_eq b8944).symm.trans (by decide +kernel : numericMixedCheck b8944 = true), Bool.true_or]

private theorem pass8944 : (mixedCheck b8944 || distinguishes numericPairs b8944 || distinguishes (singletonReturnSignature [32]) b8944) = true := by
  rw [baseline8944, Bool.true_or]

def b8945 : Bucket := ([5743, 380, 1464], [[8, 8, 6, 5, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs8945 : b8945.2.all (fun w => decide (numericShortKey w = b8945.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8945 : (mixedCheck b8945 || distinguishes numericPairs b8945) = true := by
  rw [show mixedCheck b8945 = true from (numericMixedCheck_eq b8945).symm.trans (by decide +kernel : numericMixedCheck b8945 = true), Bool.true_or]

private theorem pass8945 : (mixedCheck b8945 || distinguishes numericPairs b8945 || distinguishes (singletonReturnSignature [32]) b8945) = true := by
  rw [baseline8945, Bool.true_or]

def b8946 : Bucket := ([5743, 385, 1497], [[9, 7, 7, 4, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8946 : b8946.2.all (fun w => decide (numericShortKey w = b8946.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8946 : (mixedCheck b8946 || distinguishes numericPairs b8946) = true := by
  rw [show mixedCheck b8946 = true from (numericMixedCheck_eq b8946).symm.trans (by decide +kernel : numericMixedCheck b8946 = true), Bool.true_or]

private theorem pass8946 : (mixedCheck b8946 || distinguishes numericPairs b8946 || distinguishes (singletonReturnSignature [32]) b8946) = true := by
  rw [baseline8946, Bool.true_or]

def b8947 : Bucket := ([5744, 363, 1338], [[8, 7, 7, 4, 4, 3, 2, 1, 1]])

private theorem hs8947 : b8947.2.all (fun w => decide (numericShortKey w = b8947.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8947 : (mixedCheck b8947 || distinguishes numericPairs b8947) = true := by
  rw [show mixedCheck b8947 = true from (numericMixedCheck_eq b8947).symm.trans (by decide +kernel : numericMixedCheck b8947 = true), Bool.true_or]

private theorem pass8947 : (mixedCheck b8947 || distinguishes numericPairs b8947 || distinguishes (singletonReturnSignature [32]) b8947) = true := by
  rw [baseline8947, Bool.true_or]

def b8948 : Bucket := ([5744, 397, 1592], [[10, 7, 5, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs8948 : b8948.2.all (fun w => decide (numericShortKey w = b8948.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8948 : (mixedCheck b8948 || distinguishes numericPairs b8948) = true := by
  rw [show mixedCheck b8948 = true from (numericMixedCheck_eq b8948).symm.trans (by decide +kernel : numericMixedCheck b8948 = true), Bool.true_or]

private theorem pass8948 : (mixedCheck b8948 || distinguishes numericPairs b8948 || distinguishes (singletonReturnSignature [32]) b8948) = true := by
  rw [baseline8948, Bool.true_or]

def b8949 : Bucket := ([5745, 361, 1350], [[8, 6, 5, 4, 4, 4, 3, 1, 1, 1]])

private theorem hs8949 : b8949.2.all (fun w => decide (numericShortKey w = b8949.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8949 : (mixedCheck b8949 || distinguishes numericPairs b8949) = true := by
  rw [show mixedCheck b8949 = true from (numericMixedCheck_eq b8949).symm.trans (by decide +kernel : numericMixedCheck b8949 = true), Bool.true_or]

private theorem pass8949 : (mixedCheck b8949 || distinguishes numericPairs b8949 || distinguishes (singletonReturnSignature [32]) b8949) = true := by
  rw [baseline8949, Bool.true_or]

def b8950 : Bucket := ([5745, 392, 1540], [[8, 8, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs8950 : b8950.2.all (fun w => decide (numericShortKey w = b8950.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8950 : (mixedCheck b8950 || distinguishes numericPairs b8950) = true := by
  rw [show mixedCheck b8950 = true from (numericMixedCheck_eq b8950).symm.trans (by decide +kernel : numericMixedCheck b8950 = true), Bool.true_or]

private theorem pass8950 : (mixedCheck b8950 || distinguishes numericPairs b8950 || distinguishes (singletonReturnSignature [32]) b8950) = true := by
  rw [baseline8950, Bool.true_or]

def b8951 : Bucket := ([5745, 394, 1540], [[8, 8, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8951 : b8951.2.all (fun w => decide (numericShortKey w = b8951.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8951 : (mixedCheck b8951 || distinguishes numericPairs b8951) = true := by
  rw [show mixedCheck b8951 = true from (numericMixedCheck_eq b8951).symm.trans (by decide +kernel : numericMixedCheck b8951 = true), Bool.true_or]

private theorem pass8951 : (mixedCheck b8951 || distinguishes numericPairs b8951 || distinguishes (singletonReturnSignature [32]) b8951) = true := by
  rw [baseline8951, Bool.true_or]

def b8952 : Bucket := ([5745, 396, 1547], [[9, 8, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8952 : b8952.2.all (fun w => decide (numericShortKey w = b8952.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8952 : (mixedCheck b8952 || distinguishes numericPairs b8952) = true := by
  rw [show mixedCheck b8952 = true from (numericMixedCheck_eq b8952).symm.trans (by decide +kernel : numericMixedCheck b8952 = true), Bool.true_or]

private theorem pass8952 : (mixedCheck b8952 || distinguishes numericPairs b8952 || distinguishes (singletonReturnSignature [32]) b8952) = true := by
  rw [baseline8952, Bool.true_or]

def b8953 : Bucket := ([5746, 372, 1420], [[9, 8, 6, 6, 2, 2, 1, 1, 1, 1]])

private theorem hs8953 : b8953.2.all (fun w => decide (numericShortKey w = b8953.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8953 : (mixedCheck b8953 || distinguishes numericPairs b8953) = true := by
  rw [show mixedCheck b8953 = true from (numericMixedCheck_eq b8953).symm.trans (by decide +kernel : numericMixedCheck b8953 = true), Bool.true_or]

private theorem pass8953 : (mixedCheck b8953 || distinguishes numericPairs b8953 || distinguishes (singletonReturnSignature [32]) b8953) = true := by
  rw [baseline8953, Bool.true_or]

def b8954 : Bucket := ([5747, 394, 1583], [[9, 7, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs8954 : b8954.2.all (fun w => decide (numericShortKey w = b8954.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8954 : (mixedCheck b8954 || distinguishes numericPairs b8954) = true := by
  rw [show mixedCheck b8954 = true from (numericMixedCheck_eq b8954).symm.trans (by decide +kernel : numericMixedCheck b8954 = true), Bool.true_or]

private theorem pass8954 : (mixedCheck b8954 || distinguishes numericPairs b8954 || distinguishes (singletonReturnSignature [32]) b8954) = true := by
  rw [baseline8954, Bool.true_or]

def b8955 : Bucket := ([5747, 394, 1589], [[9, 6, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8955 : b8955.2.all (fun w => decide (numericShortKey w = b8955.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8955 : (mixedCheck b8955 || distinguishes numericPairs b8955) = true := by
  rw [show mixedCheck b8955 = true from (numericMixedCheck_eq b8955).symm.trans (by decide +kernel : numericMixedCheck b8955 = true), Bool.true_or]

private theorem pass8955 : (mixedCheck b8955 || distinguishes numericPairs b8955 || distinguishes (singletonReturnSignature [32]) b8955) = true := by
  rw [baseline8955, Bool.true_or]

def b8956 : Bucket := ([5748, 406, 1639], [[11, 8, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8956 : b8956.2.all (fun w => decide (numericShortKey w = b8956.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8956 : (mixedCheck b8956 || distinguishes numericPairs b8956) = true := by
  rw [show mixedCheck b8956 = true from (numericMixedCheck_eq b8956).symm.trans (by decide +kernel : numericMixedCheck b8956 = true), Bool.true_or]

private theorem pass8956 : (mixedCheck b8956 || distinguishes numericPairs b8956 || distinguishes (singletonReturnSignature [32]) b8956) = true := by
  rw [baseline8956, Bool.true_or]

def b8957 : Bucket := ([5749, 380, 1445], [[8, 7, 5, 4, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs8957 : b8957.2.all (fun w => decide (numericShortKey w = b8957.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8957 : (mixedCheck b8957 || distinguishes numericPairs b8957) = true := by
  rw [show mixedCheck b8957 = true from (numericMixedCheck_eq b8957).symm.trans (by decide +kernel : numericMixedCheck b8957 = true), Bool.true_or]

private theorem pass8957 : (mixedCheck b8957 || distinguishes numericPairs b8957 || distinguishes (singletonReturnSignature [32]) b8957) = true := by
  rw [baseline8957, Bool.true_or]

def b8958 : Bucket := ([5751, 378, 1449], [[9, 9, 7, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs8958 : b8958.2.all (fun w => decide (numericShortKey w = b8958.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8958 : (mixedCheck b8958 || distinguishes numericPairs b8958) = true := by
  rw [show mixedCheck b8958 = true from (numericMixedCheck_eq b8958).symm.trans (by decide +kernel : numericMixedCheck b8958 = true), Bool.true_or]

private theorem pass8958 : (mixedCheck b8958 || distinguishes numericPairs b8958 || distinguishes (singletonReturnSignature [32]) b8958) = true := by
  rw [baseline8958, Bool.true_or]

def b8959 : Bucket := ([5751, 402, 1611], [[10, 6, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8959 : b8959.2.all (fun w => decide (numericShortKey w = b8959.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8959 : (mixedCheck b8959 || distinguishes numericPairs b8959) = true := by
  rw [show mixedCheck b8959 = true from (numericMixedCheck_eq b8959).symm.trans (by decide +kernel : numericMixedCheck b8959 = true), Bool.true_or]

private theorem pass8959 : (mixedCheck b8959 || distinguishes numericPairs b8959 || distinguishes (singletonReturnSignature [32]) b8959) = true := by
  rw [baseline8959, Bool.true_or]

def chunk69 : List Bucket := [b8832, b8833, b8834, b8835, b8836, b8837, b8838, b8839, b8840, b8841, b8842, b8843, b8844, b8845, b8846, b8847, b8848, b8849, b8850, b8851, b8852, b8853, b8854, b8855, b8856, b8857, b8858, b8859, b8860, b8861, b8862, b8863, b8864, b8865, b8866, b8867, b8868, b8869, b8870, b8871, b8872, b8873, b8874, b8875, b8876, b8877, b8878, b8879, b8880, b8881, b8882, b8883, b8884, b8885, b8886, b8887, b8888, b8889, b8890, b8891, b8892, b8893, b8894, b8895, b8896, b8897, b8898, b8899, b8900, b8901, b8902, b8903, b8904, b8905, b8906, b8907, b8908, b8909, b8910, b8911, b8912, b8913, b8914, b8915, b8916, b8917, b8918, b8919, b8920, b8921, b8922, b8923, b8924, b8925, b8926, b8927, b8928, b8929, b8930, b8931, b8932, b8933, b8934, b8935, b8936, b8937, b8938, b8939, b8940, b8941, b8942, b8943, b8944, b8945, b8946, b8947, b8948, b8949, b8950, b8951, b8952, b8953, b8954, b8955, b8956, b8957, b8958, b8959]

theorem chunk69_checks : chunk69.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnSignature [32]) g) = true := by
  simp only [chunk69, List.all_cons, List.all_nil, Bool.true_and, pass8832, pass8833, pass8834, pass8835, pass8836, pass8837, pass8838, pass8839, pass8840, pass8841, pass8842, pass8843, pass8844, pass8845, pass8846, pass8847, pass8848, pass8849, pass8850, pass8851, pass8852, pass8853, pass8854, pass8855, pass8856, pass8857, pass8858, pass8859, pass8860, pass8861, pass8862, pass8863, pass8864, pass8865, pass8866, pass8867, pass8868, pass8869, pass8870, pass8871, pass8872, pass8873, pass8874, pass8875, pass8876, pass8877, pass8878, pass8879, pass8880, pass8881, pass8882, pass8883, pass8884, pass8885, pass8886, pass8887, pass8888, pass8889, pass8890, pass8891, pass8892, pass8893, pass8894, pass8895, pass8896, pass8897, pass8898, pass8899, pass8900, pass8901, pass8902, pass8903, pass8904, pass8905, pass8906, pass8907, pass8908, pass8909, pass8910, pass8911, pass8912, pass8913, pass8914, pass8915, pass8916, pass8917, pass8918, pass8919, pass8920, pass8921, pass8922, pass8923, pass8924, pass8925, pass8926, pass8927, pass8928, pass8929, pass8930, pass8931, pass8932, pass8933, pass8934, pass8935, pass8936, pass8937, pass8938, pass8939, pass8940, pass8941, pass8942, pass8943, pass8944, pass8945, pass8946, pass8947, pass8948, pass8949, pass8950, pass8951, pass8952, pass8953, pass8954, pass8955, pass8956, pass8957, pass8958, pass8959]

theorem chunk69_keys : chunk69.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk69, List.all_cons, List.all_nil, Bool.true_and, hs8832, hs8833, hs8834, hs8835, hs8836, hs8837, hs8838, hs8839, hs8840, hs8841, hs8842, hs8843, hs8844, hs8845, hs8846, hs8847, hs8848, hs8849, hs8850, hs8851, hs8852, hs8853, hs8854, hs8855, hs8856, hs8857, hs8858, hs8859, hs8860, hs8861, hs8862, hs8863, hs8864, hs8865, hs8866, hs8867, hs8868, hs8869, hs8870, hs8871, hs8872, hs8873, hs8874, hs8875, hs8876, hs8877, hs8878, hs8879, hs8880, hs8881, hs8882, hs8883, hs8884, hs8885, hs8886, hs8887, hs8888, hs8889, hs8890, hs8891, hs8892, hs8893, hs8894, hs8895, hs8896, hs8897, hs8898, hs8899, hs8900, hs8901, hs8902, hs8903, hs8904, hs8905, hs8906, hs8907, hs8908, hs8909, hs8910, hs8911, hs8912, hs8913, hs8914, hs8915, hs8916, hs8917, hs8918, hs8919, hs8920, hs8921, hs8922, hs8923, hs8924, hs8925, hs8926, hs8927, hs8928, hs8929, hs8930, hs8931, hs8932, hs8933, hs8934, hs8935, hs8936, hs8937, hs8938, hs8939, hs8940, hs8941, hs8942, hs8943, hs8944, hs8945, hs8946, hs8947, hs8948, hs8949, hs8950, hs8951, hs8952, hs8953, hs8954, hs8955, hs8956, hs8957, hs8958, hs8959]

end AllDiagrams.NumericCompact37
