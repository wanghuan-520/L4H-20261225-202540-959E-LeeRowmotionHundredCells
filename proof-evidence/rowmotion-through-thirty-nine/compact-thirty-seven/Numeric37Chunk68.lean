import ReturnFeature

import ListCornerPeriodComparison

import MemoKey

namespace AllDiagrams.NumericCompact37

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b8704 : Bucket := ([5611, 386, 1489], [[7, 6, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8704 : b8704.2.all (fun w => decide (numericShortKey w = b8704.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8704 : (mixedCheck b8704 || distinguishes numericPairs b8704) = true := by
  rw [show mixedCheck b8704 = true from (numericMixedCheck_eq b8704).symm.trans (by decide +kernel : numericMixedCheck b8704 = true), Bool.true_or]

private theorem pass8704 : (mixedCheck b8704 || distinguishes numericPairs b8704 || distinguishes (singletonReturnSignature [32]) b8704) = true := by
  rw [baseline8704, Bool.true_or]

def b8705 : Bucket := ([5611, 400, 1604], [[12, 5, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1], [12, 9, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8705 : b8705.2.all (fun w => decide (numericShortKey w = b8705.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8705 : (mixedCheck b8705 || distinguishes numericPairs b8705) = true := by
  rw [show mixedCheck b8705 = true from (numericMixedCheck_eq b8705).symm.trans (by decide +kernel : numericMixedCheck b8705 = true), Bool.true_or]

private theorem pass8705 : (mixedCheck b8705 || distinguishes numericPairs b8705 || distinguishes (singletonReturnSignature [32]) b8705) = true := by
  rw [baseline8705, Bool.true_or]

def b8706 : Bucket := ([5612, 365, 1350], [[8, 8, 7, 5, 3, 2, 2, 1, 1]])

private theorem hs8706 : b8706.2.all (fun w => decide (numericShortKey w = b8706.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8706 : (mixedCheck b8706 || distinguishes numericPairs b8706) = true := by
  rw [show mixedCheck b8706 = true from (numericMixedCheck_eq b8706).symm.trans (by decide +kernel : numericMixedCheck b8706 = true), Bool.true_or]

private theorem pass8706 : (mixedCheck b8706 || distinguishes numericPairs b8706 || distinguishes (singletonReturnSignature [32]) b8706) = true := by
  rw [baseline8706, Bool.true_or]

def b8707 : Bucket := ([5612, 380, 1450], [[7, 6, 6, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs8707 : b8707.2.all (fun w => decide (numericShortKey w = b8707.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8707 : (mixedCheck b8707 || distinguishes numericPairs b8707) = true := by
  rw [show mixedCheck b8707 = true from (numericMixedCheck_eq b8707).symm.trans (by decide +kernel : numericMixedCheck b8707 = true), Bool.true_or]

private theorem pass8707 : (mixedCheck b8707 || distinguishes numericPairs b8707 || distinguishes (singletonReturnSignature [32]) b8707) = true := by
  rw [baseline8707, Bool.true_or]

def b8708 : Bucket := ([5612, 392, 1520], [[8, 6, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8708 : b8708.2.all (fun w => decide (numericShortKey w = b8708.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8708 : (mixedCheck b8708 || distinguishes numericPairs b8708) = true := by
  rw [show mixedCheck b8708 = true from (numericMixedCheck_eq b8708).symm.trans (by decide +kernel : numericMixedCheck b8708 = true), Bool.true_or]

private theorem pass8708 : (mixedCheck b8708 || distinguishes numericPairs b8708 || distinguishes (singletonReturnSignature [32]) b8708) = true := by
  rw [baseline8708, Bool.true_or]

def b8709 : Bucket := ([5613, 395, 1547], [[9, 7, 6, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8709 : b8709.2.all (fun w => decide (numericShortKey w = b8709.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8709 : (mixedCheck b8709 || distinguishes numericPairs b8709) = true := by
  rw [show mixedCheck b8709 = true from (numericMixedCheck_eq b8709).symm.trans (by decide +kernel : numericMixedCheck b8709 = true), Bool.true_or]

private theorem pass8709 : (mixedCheck b8709 || distinguishes numericPairs b8709 || distinguishes (singletonReturnSignature [32]) b8709) = true := by
  rw [baseline8709, Bool.true_or]

def b8710 : Bucket := ([5614, 374, 1435], [[10, 5, 4, 4, 4, 4, 2, 2, 1, 1], [10, 8, 6, 6, 2, 1, 1, 1, 1, 1]])

private theorem hs8710 : b8710.2.all (fun w => decide (numericShortKey w = b8710.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8710 : (mixedCheck b8710 || distinguishes numericPairs b8710) = true := by
  rw [show mixedCheck b8710 = true from (numericMixedCheck_eq b8710).symm.trans (by decide +kernel : numericMixedCheck b8710 = true), Bool.true_or]

private theorem pass8710 : (mixedCheck b8710 || distinguishes numericPairs b8710 || distinguishes (singletonReturnSignature [32]) b8710) = true := by
  rw [baseline8710, Bool.true_or]

def b8711 : Bucket := ([5615, 369, 1396], [[7, 6, 4, 4, 4, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs8711 : b8711.2.all (fun w => decide (numericShortKey w = b8711.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8711 : (mixedCheck b8711 || distinguishes numericPairs b8711) = true := by
  rw [show mixedCheck b8711 = true from (numericMixedCheck_eq b8711).symm.trans (by decide +kernel : numericMixedCheck b8711 = true), Bool.true_or]

private theorem pass8711 : (mixedCheck b8711 || distinguishes numericPairs b8711 || distinguishes (singletonReturnSignature [32]) b8711) = true := by
  rw [baseline8711, Bool.true_or]

def b8712 : Bucket := ([5615, 373, 1393], [[8, 7, 7, 3, 3, 3, 2, 2, 1, 1]])

private theorem hs8712 : b8712.2.all (fun w => decide (numericShortKey w = b8712.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8712 : (mixedCheck b8712 || distinguishes numericPairs b8712) = true := by
  rw [show mixedCheck b8712 = true from (numericMixedCheck_eq b8712).symm.trans (by decide +kernel : numericMixedCheck b8712 = true), Bool.true_or]

private theorem pass8712 : (mixedCheck b8712 || distinguishes numericPairs b8712 || distinguishes (singletonReturnSignature [32]) b8712) = true := by
  rw [baseline8712, Bool.true_or]

def b8713 : Bucket := ([5615, 377, 1442], [[7, 6, 4, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs8713 : b8713.2.all (fun w => decide (numericShortKey w = b8713.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8713 : (mixedCheck b8713 || distinguishes numericPairs b8713) = true := by
  rw [show mixedCheck b8713 = true from (numericMixedCheck_eq b8713).symm.trans (by decide +kernel : numericMixedCheck b8713 = true), Bool.true_or]

private theorem pass8713 : (mixedCheck b8713 || distinguishes numericPairs b8713 || distinguishes (singletonReturnSignature [32]) b8713) = true := by
  rw [baseline8713, Bool.true_or]

def b8714 : Bucket := ([5615, 385, 1505], [[9, 5, 5, 4, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs8714 : b8714.2.all (fun w => decide (numericShortKey w = b8714.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8714 : (mixedCheck b8714 || distinguishes numericPairs b8714) = true := by
  rw [show mixedCheck b8714 = true from (numericMixedCheck_eq b8714).symm.trans (by decide +kernel : numericMixedCheck b8714 = true), Bool.true_or]

private theorem pass8714 : (mixedCheck b8714 || distinguishes numericPairs b8714 || distinguishes (singletonReturnSignature [32]) b8714) = true := by
  rw [baseline8714, Bool.true_or]

def b8715 : Bucket := ([5615, 394, 1540], [[8, 8, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8715 : b8715.2.all (fun w => decide (numericShortKey w = b8715.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8715 : (mixedCheck b8715 || distinguishes numericPairs b8715) = true := by
  rw [show mixedCheck b8715 = true from (numericMixedCheck_eq b8715).symm.trans (by decide +kernel : numericMixedCheck b8715 = true), Bool.true_or]

private theorem pass8715 : (mixedCheck b8715 || distinguishes numericPairs b8715 || distinguishes (singletonReturnSignature [32]) b8715) = true := by
  rw [baseline8715, Bool.true_or]

def b8716 : Bucket := ([5616, 365, 1359], [[8, 7, 7, 5, 4, 2, 1, 1, 1, 1]])

private theorem hs8716 : b8716.2.all (fun w => decide (numericShortKey w = b8716.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8716 : (mixedCheck b8716 || distinguishes numericPairs b8716) = true := by
  rw [show mixedCheck b8716 = true from (numericMixedCheck_eq b8716).symm.trans (by decide +kernel : numericMixedCheck b8716 = true), Bool.true_or]

private theorem pass8716 : (mixedCheck b8716 || distinguishes numericPairs b8716 || distinguishes (singletonReturnSignature [32]) b8716) = true := by
  rw [baseline8716, Bool.true_or]

def b8717 : Bucket := ([5617, 367, 1353], [[8, 8, 6, 4, 3, 3, 3, 1, 1]])

private theorem hs8717 : b8717.2.all (fun w => decide (numericShortKey w = b8717.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8717 : (mixedCheck b8717 || distinguishes numericPairs b8717) = true := by
  rw [show mixedCheck b8717 = true from (numericMixedCheck_eq b8717).symm.trans (by decide +kernel : numericMixedCheck b8717 = true), Bool.true_or]

private theorem pass8717 : (mixedCheck b8717 || distinguishes numericPairs b8717 || distinguishes (singletonReturnSignature [32]) b8717) = true := by
  rw [baseline8717, Bool.true_or]

def b8718 : Bucket := ([5617, 399, 1606], [[11, 5, 5, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8718 : b8718.2.all (fun w => decide (numericShortKey w = b8718.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8718 : (mixedCheck b8718 || distinguishes numericPairs b8718) = true := by
  rw [show mixedCheck b8718 = true from (numericMixedCheck_eq b8718).symm.trans (by decide +kernel : numericMixedCheck b8718 = true), Bool.true_or]

private theorem pass8718 : (mixedCheck b8718 || distinguishes numericPairs b8718 || distinguishes (singletonReturnSignature [32]) b8718) = true := by
  rw [baseline8718, Bool.true_or]

def b8719 : Bucket := ([5618, 377, 1433], [[7, 7, 6, 4, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs8719 : b8719.2.all (fun w => decide (numericShortKey w = b8719.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8719 : (mixedCheck b8719 || distinguishes numericPairs b8719) = true := by
  rw [show mixedCheck b8719 = true from (numericMixedCheck_eq b8719).symm.trans (by decide +kernel : numericMixedCheck b8719 = true), Bool.true_or]

private theorem pass8719 : (mixedCheck b8719 || distinguishes numericPairs b8719 || distinguishes (singletonReturnSignature [32]) b8719) = true := by
  rw [baseline8719, Bool.true_or]

def b8720 : Bucket := ([5618, 378, 1442], [[9, 6, 6, 5, 2, 2, 2, 2, 2, 1]])

private theorem hs8720 : b8720.2.all (fun w => decide (numericShortKey w = b8720.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8720 : (mixedCheck b8720 || distinguishes numericPairs b8720) = true := by
  rw [show mixedCheck b8720 = true from (numericMixedCheck_eq b8720).symm.trans (by decide +kernel : numericMixedCheck b8720 = true), Bool.true_or]

private theorem pass8720 : (mixedCheck b8720 || distinguishes numericPairs b8720 || distinguishes (singletonReturnSignature [32]) b8720) = true := by
  rw [baseline8720, Bool.true_or]

def b8721 : Bucket := ([5618, 402, 1626], [[10, 6, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8721 : b8721.2.all (fun w => decide (numericShortKey w = b8721.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8721 : (mixedCheck b8721 || distinguishes numericPairs b8721) = true := by
  rw [show mixedCheck b8721 = true from (numericMixedCheck_eq b8721).symm.trans (by decide +kernel : numericMixedCheck b8721 = true), Bool.true_or]

private theorem pass8721 : (mixedCheck b8721 || distinguishes numericPairs b8721 || distinguishes (singletonReturnSignature [32]) b8721) = true := by
  rw [baseline8721, Bool.true_or]

def b8722 : Bucket := ([5619, 388, 1511], [[8, 5, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8722 : b8722.2.all (fun w => decide (numericShortKey w = b8722.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8722 : (mixedCheck b8722 || distinguishes numericPairs b8722) = true := by
  rw [show mixedCheck b8722 = true from (numericMixedCheck_eq b8722).symm.trans (by decide +kernel : numericMixedCheck b8722 = true), Bool.true_or]

private theorem pass8722 : (mixedCheck b8722 || distinguishes numericPairs b8722 || distinguishes (singletonReturnSignature [32]) b8722) = true := by
  rw [baseline8722, Bool.true_or]

def b8723 : Bucket := ([5620, 361, 1327], [[8, 6, 6, 4, 4, 3, 3, 2, 1]])

private theorem hs8723 : b8723.2.all (fun w => decide (numericShortKey w = b8723.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8723 : (mixedCheck b8723 || distinguishes numericPairs b8723) = true := by
  rw [show mixedCheck b8723 = true from (numericMixedCheck_eq b8723).symm.trans (by decide +kernel : numericMixedCheck b8723 = true), Bool.true_or]

private theorem pass8723 : (mixedCheck b8723 || distinguishes numericPairs b8723 || distinguishes (singletonReturnSignature [32]) b8723) = true := by
  rw [baseline8723, Bool.true_or]

def b8724 : Bucket := ([5620, 382, 1463], [[9, 9, 7, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs8724 : b8724.2.all (fun w => decide (numericShortKey w = b8724.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8724 : (mixedCheck b8724 || distinguishes numericPairs b8724) = true := by
  rw [show mixedCheck b8724 = true from (numericMixedCheck_eq b8724).symm.trans (by decide +kernel : numericMixedCheck b8724 = true), Bool.true_or]

private theorem pass8724 : (mixedCheck b8724 || distinguishes numericPairs b8724 || distinguishes (singletonReturnSignature [32]) b8724) = true := by
  rw [baseline8724, Bool.true_or]

def b8725 : Bucket := ([5620, 392, 1507], [[8, 6, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8725 : b8725.2.all (fun w => decide (numericShortKey w = b8725.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8725 : (mixedCheck b8725 || distinguishes numericPairs b8725) = true := by
  rw [show mixedCheck b8725 = true from (numericMixedCheck_eq b8725).symm.trans (by decide +kernel : numericMixedCheck b8725 = true), Bool.true_or]

private theorem pass8725 : (mixedCheck b8725 || distinguishes numericPairs b8725 || distinguishes (singletonReturnSignature [32]) b8725) = true := by
  rw [baseline8725, Bool.true_or]

def b8726 : Bucket := ([5621, 380, 1472], [[10, 5, 5, 3, 3, 3, 3, 2, 2, 1], [10, 9, 7, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs8726 : b8726.2.all (fun w => decide (numericShortKey w = b8726.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8726 : (mixedCheck b8726 || distinguishes numericPairs b8726) = true := by
  rw [show mixedCheck b8726 = true from (numericMixedCheck_eq b8726).symm.trans (by decide +kernel : numericMixedCheck b8726 = true), Bool.true_or]

private theorem pass8726 : (mixedCheck b8726 || distinguishes numericPairs b8726 || distinguishes (singletonReturnSignature [32]) b8726) = true := by
  rw [baseline8726, Bool.true_or]

def b8727 : Bucket := ([5621, 391, 1506], [[8, 6, 6, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8727 : b8727.2.all (fun w => decide (numericShortKey w = b8727.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8727 : (mixedCheck b8727 || distinguishes numericPairs b8727) = true := by
  rw [show mixedCheck b8727 = true from (numericMixedCheck_eq b8727).symm.trans (by decide +kernel : numericMixedCheck b8727 = true), Bool.true_or]

private theorem pass8727 : (mixedCheck b8727 || distinguishes numericPairs b8727 || distinguishes (singletonReturnSignature [32]) b8727) = true := by
  rw [baseline8727, Bool.true_or]

def b8728 : Bucket := ([5621, 400, 1611], [[12, 5, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1], [12, 8, 6, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8728 : b8728.2.all (fun w => decide (numericShortKey w = b8728.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8728 : (mixedCheck b8728 || distinguishes numericPairs b8728) = true := by
  rw [show mixedCheck b8728 = true from (numericMixedCheck_eq b8728).symm.trans (by decide +kernel : numericMixedCheck b8728 = true), Bool.true_or]

private theorem pass8728 : (mixedCheck b8728 || distinguishes numericPairs b8728 || distinguishes (singletonReturnSignature [32]) b8728) = true := by
  rw [baseline8728, Bool.true_or]

def b8729 : Bucket := ([5623, 369, 1384], [[8, 8, 7, 5, 3, 2, 1, 1, 1, 1]])

private theorem hs8729 : b8729.2.all (fun w => decide (numericShortKey w = b8729.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8729 : (mixedCheck b8729 || distinguishes numericPairs b8729) = true := by
  rw [show mixedCheck b8729 = true from (numericMixedCheck_eq b8729).symm.trans (by decide +kernel : numericMixedCheck b8729 = true), Bool.true_or]

private theorem pass8729 : (mixedCheck b8729 || distinguishes numericPairs b8729 || distinguishes (singletonReturnSignature [32]) b8729) = true := by
  rw [baseline8729, Bool.true_or]

def b8730 : Bucket := ([5623, 371, 1395], [[7, 7, 6, 5, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs8730 : b8730.2.all (fun w => decide (numericShortKey w = b8730.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8730 : (mixedCheck b8730 || distinguishes numericPairs b8730) = true := by
  rw [show mixedCheck b8730 = true from (numericMixedCheck_eq b8730).symm.trans (by decide +kernel : numericMixedCheck b8730 = true), Bool.true_or]

private theorem pass8730 : (mixedCheck b8730 || distinguishes numericPairs b8730 || distinguishes (singletonReturnSignature [32]) b8730) = true := by
  rw [baseline8730, Bool.true_or]

def b8731 : Bucket := ([5625, 370, 1370], [[8, 6, 5, 5, 3, 2, 2, 2, 2, 2]])

private theorem hs8731 : b8731.2.all (fun w => decide (numericShortKey w = b8731.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8731 : (mixedCheck b8731 || distinguishes numericPairs b8731) = true := by
  rw [show mixedCheck b8731 = true from (numericMixedCheck_eq b8731).symm.trans (by decide +kernel : numericMixedCheck b8731 = true), Bool.true_or]

private theorem pass8731 : (mixedCheck b8731 || distinguishes numericPairs b8731 || distinguishes (singletonReturnSignature [32]) b8731) = true := by
  rw [baseline8731, Bool.true_or]

def b8732 : Bucket := ([5625, 372, 1410], [[7, 6, 5, 3, 3, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs8732 : b8732.2.all (fun w => decide (numericShortKey w = b8732.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8732 : (mixedCheck b8732 || distinguishes numericPairs b8732) = true := by
  rw [show mixedCheck b8732 = true from (numericMixedCheck_eq b8732).symm.trans (by decide +kernel : numericMixedCheck b8732 = true), Bool.true_or]

private theorem pass8732 : (mixedCheck b8732 || distinguishes numericPairs b8732 || distinguishes (singletonReturnSignature [32]) b8732) = true := by
  rw [baseline8732, Bool.true_or]

def b8733 : Bucket := ([5625, 376, 1454], [[9, 5, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs8733 : b8733.2.all (fun w => decide (numericShortKey w = b8733.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8733 : (mixedCheck b8733 || distinguishes numericPairs b8733) = true := by
  rw [show mixedCheck b8733 = true from (numericMixedCheck_eq b8733).symm.trans (by decide +kernel : numericMixedCheck b8733 = true), Bool.true_or]

private theorem pass8733 : (mixedCheck b8733 || distinguishes numericPairs b8733 || distinguishes (singletonReturnSignature [32]) b8733) = true := by
  rw [baseline8733, Bool.true_or]

def b8734 : Bucket := ([5626, 375, 1431], [[7, 6, 4, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs8734 : b8734.2.all (fun w => decide (numericShortKey w = b8734.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8734 : (mixedCheck b8734 || distinguishes numericPairs b8734) = true := by
  rw [show mixedCheck b8734 = true from (numericMixedCheck_eq b8734).symm.trans (by decide +kernel : numericMixedCheck b8734 = true), Bool.true_or]

private theorem pass8734 : (mixedCheck b8734 || distinguishes numericPairs b8734 || distinguishes (singletonReturnSignature [32]) b8734) = true := by
  rw [baseline8734, Bool.true_or]

def b8735 : Bucket := ([5627, 375, 1411], [[8, 8, 5, 3, 3, 3, 3, 2, 1, 1]])

private theorem hs8735 : b8735.2.all (fun w => decide (numericShortKey w = b8735.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8735 : (mixedCheck b8735 || distinguishes numericPairs b8735) = true := by
  rw [show mixedCheck b8735 = true from (numericMixedCheck_eq b8735).symm.trans (by decide +kernel : numericMixedCheck b8735 = true), Bool.true_or]

private theorem pass8735 : (mixedCheck b8735 || distinguishes numericPairs b8735 || distinguishes (singletonReturnSignature [32]) b8735) = true := by
  rw [baseline8735, Bool.true_or]

def b8736 : Bucket := ([5627, 378, 1459], [[10, 5, 4, 3, 3, 3, 3, 3, 1, 1, 1]])

private theorem hs8736 : b8736.2.all (fun w => decide (numericShortKey w = b8736.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8736 : (mixedCheck b8736 || distinguishes numericPairs b8736) = true := by
  rw [show mixedCheck b8736 = true from (numericMixedCheck_eq b8736).symm.trans (by decide +kernel : numericMixedCheck b8736 = true), Bool.true_or]

private theorem pass8736 : (mixedCheck b8736 || distinguishes numericPairs b8736 || distinguishes (singletonReturnSignature [32]) b8736) = true := by
  rw [baseline8736, Bool.true_or]

def b8737 : Bucket := ([5628, 391, 1551], [[10, 6, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs8737 : b8737.2.all (fun w => decide (numericShortKey w = b8737.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8737 : (mixedCheck b8737 || distinguishes numericPairs b8737) = true := by
  rw [show mixedCheck b8737 = true from (numericMixedCheck_eq b8737).symm.trans (by decide +kernel : numericMixedCheck b8737 = true), Bool.true_or]

private theorem pass8737 : (mixedCheck b8737 || distinguishes numericPairs b8737 || distinguishes (singletonReturnSignature [32]) b8737) = true := by
  rw [baseline8737, Bool.true_or]

def b8738 : Bucket := ([5629, 368, 1354], [[8, 7, 6, 5, 3, 2, 2, 2, 2]])

private theorem hs8738 : b8738.2.all (fun w => decide (numericShortKey w = b8738.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8738 : (mixedCheck b8738 || distinguishes numericPairs b8738) = true := by
  rw [show mixedCheck b8738 = true from (numericMixedCheck_eq b8738).symm.trans (by decide +kernel : numericMixedCheck b8738 = true), Bool.true_or]

private theorem pass8738 : (mixedCheck b8738 || distinguishes numericPairs b8738 || distinguishes (singletonReturnSignature [32]) b8738) = true := by
  rw [baseline8738, Bool.true_or]

def b8739 : Bucket := ([5629, 390, 1533], [[8, 5, 5, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8739 : b8739.2.all (fun w => decide (numericShortKey w = b8739.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8739 : (mixedCheck b8739 || distinguishes numericPairs b8739) = true := by
  rw [show mixedCheck b8739 = true from (numericMixedCheck_eq b8739).symm.trans (by decide +kernel : numericMixedCheck b8739 = true), Bool.true_or]

private theorem pass8739 : (mixedCheck b8739 || distinguishes numericPairs b8739 || distinguishes (singletonReturnSignature [32]) b8739) = true := by
  rw [baseline8739, Bool.true_or]

def b8740 : Bucket := ([5631, 388, 1536], [[10, 6, 5, 5, 4, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8740 : b8740.2.all (fun w => decide (numericShortKey w = b8740.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8740 : (mixedCheck b8740 || distinguishes numericPairs b8740) = true := by
  rw [show mixedCheck b8740 = true from (numericMixedCheck_eq b8740).symm.trans (by decide +kernel : numericMixedCheck b8740 = true), Bool.true_or]

private theorem pass8740 : (mixedCheck b8740 || distinguishes numericPairs b8740 || distinguishes (singletonReturnSignature [32]) b8740) = true := by
  rw [baseline8740, Bool.true_or]

def b8741 : Bucket := ([5631, 407, 1644], [[11, 7, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8741 : b8741.2.all (fun w => decide (numericShortKey w = b8741.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8741 : (mixedCheck b8741 || distinguishes numericPairs b8741) = true := by
  rw [show mixedCheck b8741 = true from (numericMixedCheck_eq b8741).symm.trans (by decide +kernel : numericMixedCheck b8741 = true), Bool.true_or]

private theorem pass8741 : (mixedCheck b8741 || distinguishes numericPairs b8741 || distinguishes (singletonReturnSignature [32]) b8741) = true := by
  rw [baseline8741, Bool.true_or]

def b8742 : Bucket := ([5632, 365, 1340], [[8, 7, 7, 5, 3, 2, 2, 2, 1]])

private theorem hs8742 : b8742.2.all (fun w => decide (numericShortKey w = b8742.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8742 : (mixedCheck b8742 || distinguishes numericPairs b8742) = true := by
  rw [show mixedCheck b8742 = true from (numericMixedCheck_eq b8742).symm.trans (by decide +kernel : numericMixedCheck b8742 = true), Bool.true_or]

private theorem pass8742 : (mixedCheck b8742 || distinguishes numericPairs b8742 || distinguishes (singletonReturnSignature [32]) b8742) = true := by
  rw [baseline8742, Bool.true_or]

def b8743 : Bucket := ([5632, 399, 1614], [[10, 5, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8743 : b8743.2.all (fun w => decide (numericShortKey w = b8743.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8743 : (mixedCheck b8743 || distinguishes numericPairs b8743) = true := by
  rw [show mixedCheck b8743 = true from (numericMixedCheck_eq b8743).symm.trans (by decide +kernel : numericMixedCheck b8743 = true), Bool.true_or]

private theorem pass8743 : (mixedCheck b8743 || distinguishes numericPairs b8743 || distinguishes (singletonReturnSignature [32]) b8743) = true := by
  rw [baseline8743, Bool.true_or]

def b8744 : Bucket := ([5634, 378, 1432], [[7, 6, 6, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8744 : b8744.2.all (fun w => decide (numericShortKey w = b8744.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8744 : (mixedCheck b8744 || distinguishes numericPairs b8744) = true := by
  rw [show mixedCheck b8744 = true from (numericMixedCheck_eq b8744).symm.trans (by decide +kernel : numericMixedCheck b8744 = true), Bool.true_or]

private theorem pass8744 : (mixedCheck b8744 || distinguishes numericPairs b8744 || distinguishes (singletonReturnSignature [32]) b8744) = true := by
  rw [baseline8744, Bool.true_or]

def b8745 : Bucket := ([5635, 368, 1387], [[7, 5, 5, 4, 3, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs8745 : b8745.2.all (fun w => decide (numericShortKey w = b8745.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8745 : (mixedCheck b8745 || distinguishes numericPairs b8745) = true := by
  rw [show mixedCheck b8745 = true from (numericMixedCheck_eq b8745).symm.trans (by decide +kernel : numericMixedCheck b8745 = true), Bool.true_or]

private theorem pass8745 : (mixedCheck b8745 || distinguishes numericPairs b8745 || distinguishes (singletonReturnSignature [32]) b8745) = true := by
  rw [baseline8745, Bool.true_or]

def b8746 : Bucket := ([5635, 372, 1379], [[8, 8, 5, 4, 3, 3, 2, 2, 2]])

private theorem hs8746 : b8746.2.all (fun w => decide (numericShortKey w = b8746.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8746 : (mixedCheck b8746 || distinguishes numericPairs b8746) = true := by
  rw [show mixedCheck b8746 = true from (numericMixedCheck_eq b8746).symm.trans (by decide +kernel : numericMixedCheck b8746 = true), Bool.true_or]

private theorem pass8746 : (mixedCheck b8746 || distinguishes numericPairs b8746 || distinguishes (singletonReturnSignature [32]) b8746) = true := by
  rw [baseline8746, Bool.true_or]

def b8747 : Bucket := ([5635, 397, 1537], [[9, 9, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8747 : b8747.2.all (fun w => decide (numericShortKey w = b8747.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8747 : (mixedCheck b8747 || distinguishes numericPairs b8747) = true := by
  rw [show mixedCheck b8747 = true from (numericMixedCheck_eq b8747).symm.trans (by decide +kernel : numericMixedCheck b8747 = true), Bool.true_or]

private theorem pass8747 : (mixedCheck b8747 || distinguishes numericPairs b8747 || distinguishes (singletonReturnSignature [32]) b8747) = true := by
  rw [baseline8747, Bool.true_or]

def b8748 : Bucket := ([5636, 376, 1430], [[9, 6, 4, 4, 4, 2, 2, 2, 2, 2]])

private theorem hs8748 : b8748.2.all (fun w => decide (numericShortKey w = b8748.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8748 : (mixedCheck b8748 || distinguishes numericPairs b8748) = true := by
  rw [show mixedCheck b8748 = true from (numericMixedCheck_eq b8748).symm.trans (by decide +kernel : numericMixedCheck b8748 = true), Bool.true_or]

private theorem pass8748 : (mixedCheck b8748 || distinguishes numericPairs b8748 || distinguishes (singletonReturnSignature [32]) b8748) = true := by
  rw [baseline8748, Bool.true_or]

def b8749 : Bucket := ([5636, 398, 1564], [[9, 7, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8749 : b8749.2.all (fun w => decide (numericShortKey w = b8749.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8749 : (mixedCheck b8749 || distinguishes numericPairs b8749) = true := by
  rw [show mixedCheck b8749 = true from (numericMixedCheck_eq b8749).symm.trans (by decide +kernel : numericMixedCheck b8749 = true), Bool.true_or]

private theorem pass8749 : (mixedCheck b8749 || distinguishes numericPairs b8749 || distinguishes (singletonReturnSignature [32]) b8749) = true := by
  rw [baseline8749, Bool.true_or]

def b8750 : Bucket := ([5637, 380, 1467], [[8, 5, 5, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8750 : b8750.2.all (fun w => decide (numericShortKey w = b8750.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8750 : (mixedCheck b8750 || distinguishes numericPairs b8750) = true := by
  rw [show mixedCheck b8750 = true from (numericMixedCheck_eq b8750).symm.trans (by decide +kernel : numericMixedCheck b8750 = true), Bool.true_or]

private theorem pass8750 : (mixedCheck b8750 || distinguishes numericPairs b8750 || distinguishes (singletonReturnSignature [32]) b8750) = true := by
  rw [baseline8750, Bool.true_or]

def b8751 : Bucket := ([5639, 371, 1404], [[8, 6, 4, 3, 3, 3, 3, 2, 2, 2, 1]])

private theorem hs8751 : b8751.2.all (fun w => decide (numericShortKey w = b8751.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8751 : (mixedCheck b8751 || distinguishes numericPairs b8751) = true := by
  rw [show mixedCheck b8751 = true from (numericMixedCheck_eq b8751).symm.trans (by decide +kernel : numericMixedCheck b8751 = true), Bool.true_or]

private theorem pass8751 : (mixedCheck b8751 || distinguishes numericPairs b8751 || distinguishes (singletonReturnSignature [32]) b8751) = true := by
  rw [baseline8751, Bool.true_or]

def b8752 : Bucket := ([5640, 367, 1390], [[8, 5, 4, 4, 4, 3, 3, 2, 2, 1, 1]])

private theorem hs8752 : b8752.2.all (fun w => decide (numericShortKey w = b8752.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8752 : (mixedCheck b8752 || distinguishes numericPairs b8752) = true := by
  rw [show mixedCheck b8752 = true from (numericMixedCheck_eq b8752).symm.trans (by decide +kernel : numericMixedCheck b8752 = true), Bool.true_or]

private theorem pass8752 : (mixedCheck b8752 || distinguishes numericPairs b8752 || distinguishes (singletonReturnSignature [32]) b8752) = true := by
  rw [baseline8752, Bool.true_or]

def b8753 : Bucket := ([5640, 387, 1520], [[8, 5, 5, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs8753 : b8753.2.all (fun w => decide (numericShortKey w = b8753.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8753 : (mixedCheck b8753 || distinguishes numericPairs b8753) = true := by
  rw [show mixedCheck b8753 = true from (numericMixedCheck_eq b8753).symm.trans (by decide +kernel : numericMixedCheck b8753 = true), Bool.true_or]

private theorem pass8753 : (mixedCheck b8753 || distinguishes numericPairs b8753 || distinguishes (singletonReturnSignature [32]) b8753) = true := by
  rw [baseline8753, Bool.true_or]

def b8754 : Bucket := ([5640, 404, 1652], [[12, 6, 6, 2, 2, 2, 2, 1, 1, 1, 1, 1], [12, 7, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs8754 : b8754.2.all (fun w => decide (numericShortKey w = b8754.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8754 : (mixedCheck b8754 || distinguishes numericPairs b8754) = true := by
  rw [show mixedCheck b8754 = true from (numericMixedCheck_eq b8754).symm.trans (by decide +kernel : numericMixedCheck b8754 = true), Bool.true_or]

private theorem pass8754 : (mixedCheck b8754 || distinguishes numericPairs b8754 || distinguishes (singletonReturnSignature [32]) b8754) = true := by
  rw [baseline8754, Bool.true_or]

def b8755 : Bucket := ([5641, 385, 1488], [[9, 8, 6, 5, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8755 : b8755.2.all (fun w => decide (numericShortKey w = b8755.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8755 : (mixedCheck b8755 || distinguishes numericPairs b8755) = true := by
  rw [show mixedCheck b8755 = true from (numericMixedCheck_eq b8755).symm.trans (by decide +kernel : numericMixedCheck b8755 = true), Bool.true_or]

private theorem pass8755 : (mixedCheck b8755 || distinguishes numericPairs b8755 || distinguishes (singletonReturnSignature [32]) b8755) = true := by
  rw [baseline8755, Bool.true_or]

def b8756 : Bucket := ([5641, 397, 1559], [[9, 8, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8756 : b8756.2.all (fun w => decide (numericShortKey w = b8756.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8756 : (mixedCheck b8756 || distinguishes numericPairs b8756) = true := by
  rw [show mixedCheck b8756 = true from (numericMixedCheck_eq b8756).symm.trans (by decide +kernel : numericMixedCheck b8756 = true), Bool.true_or]

private theorem pass8756 : (mixedCheck b8756 || distinguishes numericPairs b8756 || distinguishes (singletonReturnSignature [32]) b8756) = true := by
  rw [baseline8756, Bool.true_or]

def b8757 : Bucket := ([5643, 384, 1449], [[9, 9, 5, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs8757 : b8757.2.all (fun w => decide (numericShortKey w = b8757.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8757 : (mixedCheck b8757 || distinguishes numericPairs b8757) = true := by
  rw [show mixedCheck b8757 = true from (numericMixedCheck_eq b8757).symm.trans (by decide +kernel : numericMixedCheck b8757 = true), Bool.true_or]

private theorem pass8757 : (mixedCheck b8757 || distinguishes numericPairs b8757 || distinguishes (singletonReturnSignature [32]) b8757) = true := by
  rw [baseline8757, Bool.true_or]

def b8758 : Bucket := ([5643, 402, 1604], [[10, 8, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8758 : b8758.2.all (fun w => decide (numericShortKey w = b8758.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8758 : (mixedCheck b8758 || distinguishes numericPairs b8758) = true := by
  rw [show mixedCheck b8758 = true from (numericMixedCheck_eq b8758).symm.trans (by decide +kernel : numericMixedCheck b8758 = true), Bool.true_or]

private theorem pass8758 : (mixedCheck b8758 || distinguishes numericPairs b8758 || distinguishes (singletonReturnSignature [32]) b8758) = true := by
  rw [baseline8758, Bool.true_or]

def b8759 : Bucket := ([5644, 381, 1465], [[7, 6, 4, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8759 : b8759.2.all (fun w => decide (numericShortKey w = b8759.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8759 : (mixedCheck b8759 || distinguishes numericPairs b8759) = true := by
  rw [show mixedCheck b8759 = true from (numericMixedCheck_eq b8759).symm.trans (by decide +kernel : numericMixedCheck b8759 = true), Bool.true_or]

private theorem pass8759 : (mixedCheck b8759 || distinguishes numericPairs b8759 || distinguishes (singletonReturnSignature [32]) b8759) = true := by
  rw [baseline8759, Bool.true_or]

def b8760 : Bucket := ([5644, 389, 1511], [[8, 7, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8760 : b8760.2.all (fun w => decide (numericShortKey w = b8760.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8760 : (mixedCheck b8760 || distinguishes numericPairs b8760) = true := by
  rw [show mixedCheck b8760 = true from (numericMixedCheck_eq b8760).symm.trans (by decide +kernel : numericMixedCheck b8760 = true), Bool.true_or]

private theorem pass8760 : (mixedCheck b8760 || distinguishes numericPairs b8760 || distinguishes (singletonReturnSignature [32]) b8760) = true := by
  rw [baseline8760, Bool.true_or]

def b8761 : Bucket := ([5645, 390, 1508], [[8, 8, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs8761 : b8761.2.all (fun w => decide (numericShortKey w = b8761.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8761 : (mixedCheck b8761 || distinguishes numericPairs b8761) = true := by
  rw [show mixedCheck b8761 = true from (numericMixedCheck_eq b8761).symm.trans (by decide +kernel : numericMixedCheck b8761 = true), Bool.true_or]

private theorem pass8761 : (mixedCheck b8761 || distinguishes numericPairs b8761 || distinguishes (singletonReturnSignature [32]) b8761) = true := by
  rw [baseline8761, Bool.true_or]

def b8762 : Bucket := ([5645, 390, 1520], [[8, 8, 5, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8762 : b8762.2.all (fun w => decide (numericShortKey w = b8762.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8762 : (mixedCheck b8762 || distinguishes numericPairs b8762) = true := by
  rw [show mixedCheck b8762 = true from (numericMixedCheck_eq b8762).symm.trans (by decide +kernel : numericMixedCheck b8762 = true), Bool.true_or]

private theorem pass8762 : (mixedCheck b8762 || distinguishes numericPairs b8762 || distinguishes (singletonReturnSignature [32]) b8762) = true := by
  rw [baseline8762, Bool.true_or]

def b8763 : Bucket := ([5645, 395, 1553], [[9, 5, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8763 : b8763.2.all (fun w => decide (numericShortKey w = b8763.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8763 : (mixedCheck b8763 || distinguishes numericPairs b8763) = true := by
  rw [show mixedCheck b8763 = true from (numericMixedCheck_eq b8763).symm.trans (by decide +kernel : numericMixedCheck b8763 = true), Bool.true_or]

private theorem pass8763 : (mixedCheck b8763 || distinguishes numericPairs b8763 || distinguishes (singletonReturnSignature [32]) b8763) = true := by
  rw [baseline8763, Bool.true_or]

def b8764 : Bucket := ([5645, 397, 1578], [[10, 9, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs8764 : b8764.2.all (fun w => decide (numericShortKey w = b8764.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8764 : (mixedCheck b8764 || distinguishes numericPairs b8764) = true := by
  rw [show mixedCheck b8764 = true from (numericMixedCheck_eq b8764).symm.trans (by decide +kernel : numericMixedCheck b8764 = true), Bool.true_or]

private theorem pass8764 : (mixedCheck b8764 || distinguishes numericPairs b8764 || distinguishes (singletonReturnSignature [32]) b8764) = true := by
  rw [baseline8764, Bool.true_or]

def b8765 : Bucket := ([5646, 358, 1317], [[8, 7, 5, 5, 4, 4, 2, 1, 1]])

private theorem hs8765 : b8765.2.all (fun w => decide (numericShortKey w = b8765.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8765 : (mixedCheck b8765 || distinguishes numericPairs b8765) = true := by
  rw [show mixedCheck b8765 = true from (numericMixedCheck_eq b8765).symm.trans (by decide +kernel : numericMixedCheck b8765 = true), Bool.true_or]

private theorem pass8765 : (mixedCheck b8765 || distinguishes numericPairs b8765 || distinguishes (singletonReturnSignature [32]) b8765) = true := by
  rw [baseline8765, Bool.true_or]

def b8766 : Bucket := ([5646, 361, 1328], [[8, 7, 7, 5, 4, 2, 2, 1, 1]])

private theorem hs8766 : b8766.2.all (fun w => decide (numericShortKey w = b8766.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8766 : (mixedCheck b8766 || distinguishes numericPairs b8766) = true := by
  rw [show mixedCheck b8766 = true from (numericMixedCheck_eq b8766).symm.trans (by decide +kernel : numericMixedCheck b8766 = true), Bool.true_or]

private theorem pass8766 : (mixedCheck b8766 || distinguishes numericPairs b8766 || distinguishes (singletonReturnSignature [32]) b8766) = true := by
  rw [baseline8766, Bool.true_or]

def b8767 : Bucket := ([5646, 373, 1407], [[9, 7, 4, 4, 3, 3, 3, 2, 2], [9, 9, 7, 4, 2, 2, 2, 1, 1]])

private theorem hs8767 : b8767.2.all (fun w => decide (numericShortKey w = b8767.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8767 : (mixedCheck b8767 || distinguishes numericPairs b8767) = true := by
  rw [show mixedCheck b8767 = true from (numericMixedCheck_eq b8767).symm.trans (by decide +kernel : numericMixedCheck b8767 = true), Bool.true_or]

private theorem pass8767 : (mixedCheck b8767 || distinguishes numericPairs b8767 || distinguishes (singletonReturnSignature [32]) b8767) = true := by
  rw [baseline8767, Bool.true_or]

def b8768 : Bucket := ([5647, 388, 1477], [[9, 9, 4, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs8768 : b8768.2.all (fun w => decide (numericShortKey w = b8768.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8768 : (mixedCheck b8768 || distinguishes numericPairs b8768) = true := by
  rw [show mixedCheck b8768 = true from (numericMixedCheck_eq b8768).symm.trans (by decide +kernel : numericMixedCheck b8768 = true), Bool.true_or]

private theorem pass8768 : (mixedCheck b8768 || distinguishes numericPairs b8768 || distinguishes (singletonReturnSignature [32]) b8768) = true := by
  rw [baseline8768, Bool.true_or]

def b8769 : Bucket := ([5648, 364, 1361], [[9, 6, 5, 5, 5, 2, 2, 2, 1], [9, 8, 5, 5, 5, 2, 1, 1, 1]])

private theorem hs8769 : b8769.2.all (fun w => decide (numericShortKey w = b8769.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8769 : (mixedCheck b8769 || distinguishes numericPairs b8769) = true := by
  rw [show mixedCheck b8769 = true from (numericMixedCheck_eq b8769).symm.trans (by decide +kernel : numericMixedCheck b8769 = true), Bool.true_or]

private theorem pass8769 : (mixedCheck b8769 || distinguishes numericPairs b8769 || distinguishes (singletonReturnSignature [32]) b8769) = true := by
  rw [baseline8769, Bool.true_or]

def b8770 : Bucket := ([5648, 393, 1540], [[9, 8, 6, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8770 : b8770.2.all (fun w => decide (numericShortKey w = b8770.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8770 : (mixedCheck b8770 || distinguishes numericPairs b8770) = true := by
  rw [show mixedCheck b8770 = true from (numericMixedCheck_eq b8770).symm.trans (by decide +kernel : numericMixedCheck b8770 = true), Bool.true_or]

private theorem pass8770 : (mixedCheck b8770 || distinguishes numericPairs b8770 || distinguishes (singletonReturnSignature [32]) b8770) = true := by
  rw [baseline8770, Bool.true_or]

def b8771 : Bucket := ([5649, 391, 1521], [[9, 9, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs8771 : b8771.2.all (fun w => decide (numericShortKey w = b8771.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8771 : (mixedCheck b8771 || distinguishes numericPairs b8771) = true := by
  rw [show mixedCheck b8771 = true from (numericMixedCheck_eq b8771).symm.trans (by decide +kernel : numericMixedCheck b8771 = true), Bool.true_or]

private theorem pass8771 : (mixedCheck b8771 || distinguishes numericPairs b8771 || distinguishes (singletonReturnSignature [32]) b8771) = true := by
  rw [baseline8771, Bool.true_or]

def b8772 : Bucket := ([5654, 389, 1499], [[8, 7, 5, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8772 : b8772.2.all (fun w => decide (numericShortKey w = b8772.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8772 : (mixedCheck b8772 || distinguishes numericPairs b8772) = true := by
  rw [show mixedCheck b8772 = true from (numericMixedCheck_eq b8772).symm.trans (by decide +kernel : numericMixedCheck b8772 = true), Bool.true_or]

private theorem pass8772 : (mixedCheck b8772 || distinguishes numericPairs b8772 || distinguishes (singletonReturnSignature [32]) b8772) = true := by
  rw [baseline8772, Bool.true_or]

def b8773 : Bucket := ([5654, 408, 1660], [[13, 5, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1], [13, 7, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8773 : b8773.2.all (fun w => decide (numericShortKey w = b8773.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8773 : (mixedCheck b8773 || distinguishes numericPairs b8773) = true := by
  rw [show mixedCheck b8773 = true from (numericMixedCheck_eq b8773).symm.trans (by decide +kernel : numericMixedCheck b8773 = true), Bool.true_or]

private theorem pass8773 : (mixedCheck b8773 || distinguishes numericPairs b8773 || distinguishes (singletonReturnSignature [32]) b8773) = true := by
  rw [baseline8773, Bool.true_or]

def b8774 : Bucket := ([5655, 363, 1352], [[8, 6, 5, 5, 5, 2, 2, 2, 1, 1]])

private theorem hs8774 : b8774.2.all (fun w => decide (numericShortKey w = b8774.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8774 : (mixedCheck b8774 || distinguishes numericPairs b8774) = true := by
  rw [show mixedCheck b8774 = true from (numericMixedCheck_eq b8774).symm.trans (by decide +kernel : numericMixedCheck b8774 = true), Bool.true_or]

private theorem pass8774 : (mixedCheck b8774 || distinguishes numericPairs b8774 || distinguishes (singletonReturnSignature [32]) b8774) = true := by
  rw [baseline8774, Bool.true_or]

def b8775 : Bucket := ([5655, 379, 1443], [[9, 9, 7, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs8775 : b8775.2.all (fun w => decide (numericShortKey w = b8775.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8775 : (mixedCheck b8775 || distinguishes numericPairs b8775) = true := by
  rw [show mixedCheck b8775 = true from (numericMixedCheck_eq b8775).symm.trans (by decide +kernel : numericMixedCheck b8775 = true), Bool.true_or]

private theorem pass8775 : (mixedCheck b8775 || distinguishes numericPairs b8775 || distinguishes (singletonReturnSignature [32]) b8775) = true := by
  rw [baseline8775, Bool.true_or]

def b8776 : Bucket := ([5655, 396, 1598], [[10, 5, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs8776 : b8776.2.all (fun w => decide (numericShortKey w = b8776.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8776 : (mixedCheck b8776 || distinguishes numericPairs b8776) = true := by
  rw [show mixedCheck b8776 = true from (numericMixedCheck_eq b8776).symm.trans (by decide +kernel : numericMixedCheck b8776 = true), Bool.true_or]

private theorem pass8776 : (mixedCheck b8776 || distinguishes numericPairs b8776 || distinguishes (singletonReturnSignature [32]) b8776) = true := by
  rw [baseline8776, Bool.true_or]

def b8777 : Bucket := ([5656, 378, 1427], [[7, 6, 6, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8777 : b8777.2.all (fun w => decide (numericShortKey w = b8777.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8777 : (mixedCheck b8777 || distinguishes numericPairs b8777) = true := by
  rw [show mixedCheck b8777 = true from (numericMixedCheck_eq b8777).symm.trans (by decide +kernel : numericMixedCheck b8777 = true), Bool.true_or]

private theorem pass8777 : (mixedCheck b8777 || distinguishes numericPairs b8777 || distinguishes (singletonReturnSignature [32]) b8777) = true := by
  rw [baseline8777, Bool.true_or]

def b8778 : Bucket := ([5656, 379, 1459], [[9, 5, 4, 3, 3, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs8778 : b8778.2.all (fun w => decide (numericShortKey w = b8778.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8778 : (mixedCheck b8778 || distinguishes numericPairs b8778) = true := by
  rw [show mixedCheck b8778 = true from (numericMixedCheck_eq b8778).symm.trans (by decide +kernel : numericMixedCheck b8778 = true), Bool.true_or]

private theorem pass8778 : (mixedCheck b8778 || distinguishes numericPairs b8778 || distinguishes (singletonReturnSignature [32]) b8778) = true := by
  rw [baseline8778, Bool.true_or]

def b8779 : Bucket := ([5657, 373, 1403], [[7, 7, 6, 5, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs8779 : b8779.2.all (fun w => decide (numericShortKey w = b8779.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8779 : (mixedCheck b8779 || distinguishes numericPairs b8779) = true := by
  rw [show mixedCheck b8779 = true from (numericMixedCheck_eq b8779).symm.trans (by decide +kernel : numericMixedCheck b8779 = true), Bool.true_or]

private theorem pass8779 : (mixedCheck b8779 || distinguishes numericPairs b8779 || distinguishes (singletonReturnSignature [32]) b8779) = true := by
  rw [baseline8779, Bool.true_or]

def b8780 : Bucket := ([5658, 405, 1623], [[11, 6, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8780 : b8780.2.all (fun w => decide (numericShortKey w = b8780.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8780 : (mixedCheck b8780 || distinguishes numericPairs b8780) = true := by
  rw [show mixedCheck b8780 = true from (numericMixedCheck_eq b8780).symm.trans (by decide +kernel : numericMixedCheck b8780 = true), Bool.true_or]

private theorem pass8780 : (mixedCheck b8780 || distinguishes numericPairs b8780 || distinguishes (singletonReturnSignature [32]) b8780) = true := by
  rw [baseline8780, Bool.true_or]

def b8781 : Bucket := ([5658, 406, 1638], [[11, 8, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8781 : b8781.2.all (fun w => decide (numericShortKey w = b8781.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8781 : (mixedCheck b8781 || distinguishes numericPairs b8781) = true := by
  rw [show mixedCheck b8781 = true from (numericMixedCheck_eq b8781).symm.trans (by decide +kernel : numericMixedCheck b8781 = true), Bool.true_or]

private theorem pass8781 : (mixedCheck b8781 || distinguishes numericPairs b8781 || distinguishes (singletonReturnSignature [32]) b8781) = true := by
  rw [baseline8781, Bool.true_or]

def b8782 : Bucket := ([5661, 369, 1389], [[7, 7, 5, 5, 4, 3, 2, 1, 1, 1, 1]])

private theorem hs8782 : b8782.2.all (fun w => decide (numericShortKey w = b8782.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8782 : (mixedCheck b8782 || distinguishes numericPairs b8782) = true := by
  rw [show mixedCheck b8782 = true from (numericMixedCheck_eq b8782).symm.trans (by decide +kernel : numericMixedCheck b8782 = true), Bool.true_or]

private theorem pass8782 : (mixedCheck b8782 || distinguishes numericPairs b8782 || distinguishes (singletonReturnSignature [32]) b8782) = true := by
  rw [baseline8782, Bool.true_or]

def b8783 : Bucket := ([5661, 382, 1440], [[9, 8, 4, 3, 3, 2, 2, 2, 2, 2]])

private theorem hs8783 : b8783.2.all (fun w => decide (numericShortKey w = b8783.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8783 : (mixedCheck b8783 || distinguishes numericPairs b8783) = true := by
  rw [show mixedCheck b8783 = true from (numericMixedCheck_eq b8783).symm.trans (by decide +kernel : numericMixedCheck b8783 = true), Bool.true_or]

private theorem pass8783 : (mixedCheck b8783 || distinguishes numericPairs b8783 || distinguishes (singletonReturnSignature [32]) b8783) = true := by
  rw [baseline8783, Bool.true_or]

def b8784 : Bucket := ([5661, 395, 1545], [[11, 10, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8784 : b8784.2.all (fun w => decide (numericShortKey w = b8784.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8784 : (mixedCheck b8784 || distinguishes numericPairs b8784) = true := by
  rw [show mixedCheck b8784 = true from (numericMixedCheck_eq b8784).symm.trans (by decide +kernel : numericMixedCheck b8784 = true), Bool.true_or]

private theorem pass8784 : (mixedCheck b8784 || distinguishes numericPairs b8784 || distinguishes (singletonReturnSignature [32]) b8784) = true := by
  rw [baseline8784, Bool.true_or]

def b8785 : Bucket := ([5663, 384, 1477], [[7, 6, 4, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8785 : b8785.2.all (fun w => decide (numericShortKey w = b8785.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8785 : (mixedCheck b8785 || distinguishes numericPairs b8785) = true := by
  rw [show mixedCheck b8785 = true from (numericMixedCheck_eq b8785).symm.trans (by decide +kernel : numericMixedCheck b8785 = true), Bool.true_or]

private theorem pass8785 : (mixedCheck b8785 || distinguishes numericPairs b8785 || distinguishes (singletonReturnSignature [32]) b8785) = true := by
  rw [baseline8785, Bool.true_or]

def b8786 : Bucket := ([5663, 385, 1490], [[9, 9, 4, 4, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs8786 : b8786.2.all (fun w => decide (numericShortKey w = b8786.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8786 : (mixedCheck b8786 || distinguishes numericPairs b8786) = true := by
  rw [show mixedCheck b8786 = true from (numericMixedCheck_eq b8786).symm.trans (by decide +kernel : numericMixedCheck b8786 = true), Bool.true_or]

private theorem pass8786 : (mixedCheck b8786 || distinguishes numericPairs b8786 || distinguishes (singletonReturnSignature [32]) b8786) = true := by
  rw [baseline8786, Bool.true_or]

def b8787 : Bucket := ([5663, 400, 1619], [[12, 5, 5, 5, 2, 2, 1, 1, 1, 1, 1, 1], [12, 6, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8787 : b8787.2.all (fun w => decide (numericShortKey w = b8787.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8787 : (mixedCheck b8787 || distinguishes numericPairs b8787) = true := by
  rw [show mixedCheck b8787 = true from (numericMixedCheck_eq b8787).symm.trans (by decide +kernel : numericMixedCheck b8787 = true), Bool.true_or]

private theorem pass8787 : (mixedCheck b8787 || distinguishes numericPairs b8787 || distinguishes (singletonReturnSignature [32]) b8787) = true := by
  rw [baseline8787, Bool.true_or]

def b8788 : Bucket := ([5663, 411, 1675], [[13, 6, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8788 : b8788.2.all (fun w => decide (numericShortKey w = b8788.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8788 : (mixedCheck b8788 || distinguishes numericPairs b8788) = true := by
  rw [show mixedCheck b8788 = true from (numericMixedCheck_eq b8788).symm.trans (by decide +kernel : numericMixedCheck b8788 = true), Bool.true_or]

private theorem pass8788 : (mixedCheck b8788 || distinguishes numericPairs b8788 || distinguishes (singletonReturnSignature [32]) b8788) = true := by
  rw [baseline8788, Bool.true_or]

def b8789 : Bucket := ([5664, 393, 1530], [[8, 8, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8789 : b8789.2.all (fun w => decide (numericShortKey w = b8789.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8789 : (mixedCheck b8789 || distinguishes numericPairs b8789) = true := by
  rw [show mixedCheck b8789 = true from (numericMixedCheck_eq b8789).symm.trans (by decide +kernel : numericMixedCheck b8789 = true), Bool.true_or]

private theorem pass8789 : (mixedCheck b8789 || distinguishes numericPairs b8789 || distinguishes (singletonReturnSignature [32]) b8789) = true := by
  rw [baseline8789, Bool.true_or]

def b8790 : Bucket := ([5665, 367, 1357], [[8, 8, 7, 4, 3, 3, 2, 1, 1]])

private theorem hs8790 : b8790.2.all (fun w => decide (numericShortKey w = b8790.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8790 : (mixedCheck b8790 || distinguishes numericPairs b8790) = true := by
  rw [show mixedCheck b8790 = true from (numericMixedCheck_eq b8790).symm.trans (by decide +kernel : numericMixedCheck b8790 = true), Bool.true_or]

private theorem pass8790 : (mixedCheck b8790 || distinguishes numericPairs b8790 || distinguishes (singletonReturnSignature [32]) b8790) = true := by
  rw [baseline8790, Bool.true_or]

def b8791 : Bucket := ([5667, 393, 1561], [[10, 8, 3, 3, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs8791 : b8791.2.all (fun w => decide (numericShortKey w = b8791.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8791 : (mixedCheck b8791 || distinguishes numericPairs b8791) = true := by
  rw [show mixedCheck b8791 = true from (numericMixedCheck_eq b8791).symm.trans (by decide +kernel : numericMixedCheck b8791 = true), Bool.true_or]

private theorem pass8791 : (mixedCheck b8791 || distinguishes numericPairs b8791 || distinguishes (singletonReturnSignature [32]) b8791) = true := by
  rw [baseline8791, Bool.true_or]

def b8792 : Bucket := ([5668, 407, 1660], [[12, 5, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8792 : b8792.2.all (fun w => decide (numericShortKey w = b8792.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8792 : (mixedCheck b8792 || distinguishes numericPairs b8792) = true := by
  rw [show mixedCheck b8792 = true from (numericMixedCheck_eq b8792).symm.trans (by decide +kernel : numericMixedCheck b8792 = true), Bool.true_or]

private theorem pass8792 : (mixedCheck b8792 || distinguishes numericPairs b8792 || distinguishes (singletonReturnSignature [32]) b8792) = true := by
  rw [baseline8792, Bool.true_or]

def b8793 : Bucket := ([5669, 379, 1451], [[8, 8, 4, 4, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs8793 : b8793.2.all (fun w => decide (numericShortKey w = b8793.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8793 : (mixedCheck b8793 || distinguishes numericPairs b8793) = true := by
  rw [show mixedCheck b8793 = true from (numericMixedCheck_eq b8793).symm.trans (by decide +kernel : numericMixedCheck b8793 = true), Bool.true_or]

private theorem pass8793 : (mixedCheck b8793 || distinguishes numericPairs b8793 || distinguishes (singletonReturnSignature [32]) b8793) = true := by
  rw [baseline8793, Bool.true_or]

def b8794 : Bucket := ([5669, 382, 1487], [[8, 5, 4, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8794 : b8794.2.all (fun w => decide (numericShortKey w = b8794.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8794 : (mixedCheck b8794 || distinguishes numericPairs b8794) = true := by
  rw [show mixedCheck b8794 = true from (numericMixedCheck_eq b8794).symm.trans (by decide +kernel : numericMixedCheck b8794 = true), Bool.true_or]

private theorem pass8794 : (mixedCheck b8794 || distinguishes numericPairs b8794 || distinguishes (singletonReturnSignature [32]) b8794) = true := by
  rw [baseline8794, Bool.true_or]

def b8795 : Bucket := ([5669, 400, 1616], [[11, 6, 5, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs8795 : b8795.2.all (fun w => decide (numericShortKey w = b8795.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8795 : (mixedCheck b8795 || distinguishes numericPairs b8795) = true := by
  rw [show mixedCheck b8795 = true from (numericMixedCheck_eq b8795).symm.trans (by decide +kernel : numericMixedCheck b8795 = true), Bool.true_or]

private theorem pass8795 : (mixedCheck b8795 || distinguishes numericPairs b8795 || distinguishes (singletonReturnSignature [32]) b8795) = true := by
  rw [baseline8795, Bool.true_or]

def b8796 : Bucket := ([5669, 411, 1676], [[13, 6, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8796 : b8796.2.all (fun w => decide (numericShortKey w = b8796.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8796 : (mixedCheck b8796 || distinguishes numericPairs b8796) = true := by
  rw [show mixedCheck b8796 = true from (numericMixedCheck_eq b8796).symm.trans (by decide +kernel : numericMixedCheck b8796 = true), Bool.true_or]

private theorem pass8796 : (mixedCheck b8796 || distinguishes numericPairs b8796 || distinguishes (singletonReturnSignature [32]) b8796) = true := by
  rw [baseline8796, Bool.true_or]

def b8797 : Bucket := ([5670, 374, 1410], [[9, 7, 5, 3, 3, 3, 3, 2, 2], [9, 9, 7, 3, 3, 2, 2, 1, 1]])

private theorem hs8797 : b8797.2.all (fun w => decide (numericShortKey w = b8797.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8797 : (mixedCheck b8797 || distinguishes numericPairs b8797) = true := by
  rw [show mixedCheck b8797 = true from (numericMixedCheck_eq b8797).symm.trans (by decide +kernel : numericMixedCheck b8797 = true), Bool.true_or]

private theorem pass8797 : (mixedCheck b8797 || distinguishes numericPairs b8797 || distinguishes (singletonReturnSignature [32]) b8797) = true := by
  rw [baseline8797, Bool.true_or]

def b8798 : Bucket := ([5670, 377, 1451], [[9, 6, 6, 6, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs8798 : b8798.2.all (fun w => decide (numericShortKey w = b8798.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8798 : (mixedCheck b8798 || distinguishes numericPairs b8798) = true := by
  rw [show mixedCheck b8798 = true from (numericMixedCheck_eq b8798).symm.trans (by decide +kernel : numericMixedCheck b8798 = true), Bool.true_or]

private theorem pass8798 : (mixedCheck b8798 || distinguishes numericPairs b8798 || distinguishes (singletonReturnSignature [32]) b8798) = true := by
  rw [baseline8798, Bool.true_or]

def b8799 : Bucket := ([5670, 383, 1463], [[9, 6, 6, 3, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs8799 : b8799.2.all (fun w => decide (numericShortKey w = b8799.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8799 : (mixedCheck b8799 || distinguishes numericPairs b8799) = true := by
  rw [show mixedCheck b8799 = true from (numericMixedCheck_eq b8799).symm.trans (by decide +kernel : numericMixedCheck b8799 = true), Bool.true_or]

private theorem pass8799 : (mixedCheck b8799 || distinguishes numericPairs b8799 || distinguishes (singletonReturnSignature [32]) b8799) = true := by
  rw [baseline8799, Bool.true_or]

def b8800 : Bucket := ([5670, 395, 1545], [[9, 9, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8800 : b8800.2.all (fun w => decide (numericShortKey w = b8800.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8800 : (mixedCheck b8800 || distinguishes numericPairs b8800) = true := by
  rw [show mixedCheck b8800 = true from (numericMixedCheck_eq b8800).symm.trans (by decide +kernel : numericMixedCheck b8800 = true), Bool.true_or]

private theorem pass8800 : (mixedCheck b8800 || distinguishes numericPairs b8800 || distinguishes (singletonReturnSignature [32]) b8800) = true := by
  rw [baseline8800, Bool.true_or]

def b8801 : Bucket := ([5671, 369, 1404], [[9, 6, 6, 6, 3, 3, 1, 1, 1, 1]])

private theorem hs8801 : b8801.2.all (fun w => decide (numericShortKey w = b8801.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8801 : (mixedCheck b8801 || distinguishes numericPairs b8801) = true := by
  rw [show mixedCheck b8801 = true from (numericMixedCheck_eq b8801).symm.trans (by decide +kernel : numericMixedCheck b8801 = true), Bool.true_or]

private theorem pass8801 : (mixedCheck b8801 || distinguishes numericPairs b8801 || distinguishes (singletonReturnSignature [32]) b8801) = true := by
  rw [baseline8801, Bool.true_or]

def b8802 : Bucket := ([5671, 391, 1529], [[8, 5, 5, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8802 : b8802.2.all (fun w => decide (numericShortKey w = b8802.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8802 : (mixedCheck b8802 || distinguishes numericPairs b8802) = true := by
  rw [show mixedCheck b8802 = true from (numericMixedCheck_eq b8802).symm.trans (by decide +kernel : numericMixedCheck b8802 = true), Bool.true_or]

private theorem pass8802 : (mixedCheck b8802 || distinguishes numericPairs b8802 || distinguishes (singletonReturnSignature [32]) b8802) = true := by
  rw [baseline8802, Bool.true_or]

def b8803 : Bucket := ([5672, 375, 1408], [[7, 7, 6, 4, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs8803 : b8803.2.all (fun w => decide (numericShortKey w = b8803.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8803 : (mixedCheck b8803 || distinguishes numericPairs b8803) = true := by
  rw [show mixedCheck b8803 = true from (numericMixedCheck_eq b8803).symm.trans (by decide +kernel : numericMixedCheck b8803 = true), Bool.true_or]

private theorem pass8803 : (mixedCheck b8803 || distinguishes numericPairs b8803 || distinguishes (singletonReturnSignature [32]) b8803) = true := by
  rw [baseline8803, Bool.true_or]

def b8804 : Bucket := ([5672, 377, 1463], [[9, 5, 4, 4, 4, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs8804 : b8804.2.all (fun w => decide (numericShortKey w = b8804.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8804 : (mixedCheck b8804 || distinguishes numericPairs b8804) = true := by
  rw [show mixedCheck b8804 = true from (numericMixedCheck_eq b8804).symm.trans (by decide +kernel : numericMixedCheck b8804 = true), Bool.true_or]

private theorem pass8804 : (mixedCheck b8804 || distinguishes numericPairs b8804 || distinguishes (singletonReturnSignature [32]) b8804) = true := by
  rw [baseline8804, Bool.true_or]

def b8805 : Bucket := ([5672, 396, 1557], [[9, 6, 5, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8805 : b8805.2.all (fun w => decide (numericShortKey w = b8805.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8805 : (mixedCheck b8805 || distinguishes numericPairs b8805) = true := by
  rw [show mixedCheck b8805 = true from (numericMixedCheck_eq b8805).symm.trans (by decide +kernel : numericMixedCheck b8805 = true), Bool.true_or]

private theorem pass8805 : (mixedCheck b8805 || distinguishes numericPairs b8805 || distinguishes (singletonReturnSignature [32]) b8805) = true := by
  rw [baseline8805, Bool.true_or]

def b8806 : Bucket := ([5672, 407, 1642], [[11, 7, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8806 : b8806.2.all (fun w => decide (numericShortKey w = b8806.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8806 : (mixedCheck b8806 || distinguishes numericPairs b8806) = true := by
  rw [show mixedCheck b8806 = true from (numericMixedCheck_eq b8806).symm.trans (by decide +kernel : numericMixedCheck b8806 = true), Bool.true_or]

private theorem pass8806 : (mixedCheck b8806 || distinguishes numericPairs b8806 || distinguishes (singletonReturnSignature [32]) b8806) = true := by
  rw [baseline8806, Bool.true_or]

def b8807 : Bucket := ([5673, 402, 1578], [[10, 8, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8807 : b8807.2.all (fun w => decide (numericShortKey w = b8807.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8807 : (mixedCheck b8807 || distinguishes numericPairs b8807) = true := by
  rw [show mixedCheck b8807 = true from (numericMixedCheck_eq b8807).symm.trans (by decide +kernel : numericMixedCheck b8807 = true), Bool.true_or]

private theorem pass8807 : (mixedCheck b8807 || distinguishes numericPairs b8807 || distinguishes (singletonReturnSignature [32]) b8807) = true := by
  rw [baseline8807, Bool.true_or]

def b8808 : Bucket := ([5674, 366, 1388], [[9, 6, 6, 5, 5, 2, 1, 1, 1, 1]])

private theorem hs8808 : b8808.2.all (fun w => decide (numericShortKey w = b8808.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8808 : (mixedCheck b8808 || distinguishes numericPairs b8808) = true := by
  rw [show mixedCheck b8808 = true from (numericMixedCheck_eq b8808).symm.trans (by decide +kernel : numericMixedCheck b8808 = true), Bool.true_or]

private theorem pass8808 : (mixedCheck b8808 || distinguishes numericPairs b8808 || distinguishes (singletonReturnSignature [32]) b8808) = true := by
  rw [baseline8808, Bool.true_or]

def b8809 : Bucket := ([5674, 371, 1410], [[8, 7, 5, 4, 4, 4, 1, 1, 1, 1, 1]])

private theorem hs8809 : b8809.2.all (fun w => decide (numericShortKey w = b8809.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8809 : (mixedCheck b8809 || distinguishes numericPairs b8809) = true := by
  rw [show mixedCheck b8809 = true from (numericMixedCheck_eq b8809).symm.trans (by decide +kernel : numericMixedCheck b8809 = true), Bool.true_or]

private theorem pass8809 : (mixedCheck b8809 || distinguishes numericPairs b8809 || distinguishes (singletonReturnSignature [32]) b8809) = true := by
  rw [baseline8809, Bool.true_or]

def b8810 : Bucket := ([5674, 376, 1423], [[7, 6, 5, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8810 : b8810.2.all (fun w => decide (numericShortKey w = b8810.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8810 : (mixedCheck b8810 || distinguishes numericPairs b8810) = true := by
  rw [show mixedCheck b8810 = true from (numericMixedCheck_eq b8810).symm.trans (by decide +kernel : numericMixedCheck b8810 = true), Bool.true_or]

private theorem pass8810 : (mixedCheck b8810 || distinguishes numericPairs b8810 || distinguishes (singletonReturnSignature [32]) b8810) = true := by
  rw [baseline8810, Bool.true_or]

def b8811 : Bucket := ([5675, 369, 1392], [[7, 5, 5, 4, 4, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs8811 : b8811.2.all (fun w => decide (numericShortKey w = b8811.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8811 : (mixedCheck b8811 || distinguishes numericPairs b8811) = true := by
  rw [show mixedCheck b8811 = true from (numericMixedCheck_eq b8811).symm.trans (by decide +kernel : numericMixedCheck b8811 = true), Bool.true_or]

private theorem pass8811 : (mixedCheck b8811 || distinguishes numericPairs b8811 || distinguishes (singletonReturnSignature [32]) b8811) = true := by
  rw [baseline8811, Bool.true_or]

def b8812 : Bucket := ([5675, 378, 1422], [[9, 8, 6, 4, 2, 2, 2, 2, 2], [9, 9, 4, 4, 3, 3, 2, 2, 1]])

private theorem hs8812 : b8812.2.all (fun w => decide (numericShortKey w = b8812.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8812 : (mixedCheck b8812 || distinguishes numericPairs b8812) = true := by
  rw [show mixedCheck b8812 = true from (numericMixedCheck_eq b8812).symm.trans (by decide +kernel : numericMixedCheck b8812 = true), Bool.true_or]

private theorem pass8812 : (mixedCheck b8812 || distinguishes numericPairs b8812 || distinguishes (singletonReturnSignature [32]) b8812) = true := by
  rw [baseline8812, Bool.true_or]

def b8813 : Bucket := ([5675, 396, 1572], [[9, 5, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8813 : b8813.2.all (fun w => decide (numericShortKey w = b8813.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8813 : (mixedCheck b8813 || distinguishes numericPairs b8813) = true := by
  rw [show mixedCheck b8813 = true from (numericMixedCheck_eq b8813).symm.trans (by decide +kernel : numericMixedCheck b8813 = true), Bool.true_or]

private theorem pass8813 : (mixedCheck b8813 || distinguishes numericPairs b8813 || distinguishes (singletonReturnSignature [32]) b8813) = true := by
  rw [baseline8813, Bool.true_or]

def b8814 : Bucket := ([5675, 402, 1596], [[10, 7, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8814 : b8814.2.all (fun w => decide (numericShortKey w = b8814.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8814 : (mixedCheck b8814 || distinguishes numericPairs b8814) = true := by
  rw [show mixedCheck b8814 = true from (numericMixedCheck_eq b8814).symm.trans (by decide +kernel : numericMixedCheck b8814 = true), Bool.true_or]

private theorem pass8814 : (mixedCheck b8814 || distinguishes numericPairs b8814 || distinguishes (singletonReturnSignature [32]) b8814) = true := by
  rw [baseline8814, Bool.true_or]

def b8815 : Bucket := ([5676, 366, 1359], [[8, 6, 6, 6, 3, 2, 2, 2, 1, 1]])

private theorem hs8815 : b8815.2.all (fun w => decide (numericShortKey w = b8815.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8815 : (mixedCheck b8815 || distinguishes numericPairs b8815) = true := by
  rw [show mixedCheck b8815 = true from (numericMixedCheck_eq b8815).symm.trans (by decide +kernel : numericMixedCheck b8815 = true), Bool.true_or]

private theorem pass8815 : (mixedCheck b8815 || distinguishes numericPairs b8815 || distinguishes (singletonReturnSignature [32]) b8815) = true := by
  rw [baseline8815, Bool.true_or]

def b8816 : Bucket := ([5676, 373, 1421], [[7, 5, 5, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs8816 : b8816.2.all (fun w => decide (numericShortKey w = b8816.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8816 : (mixedCheck b8816 || distinguishes numericPairs b8816) = true := by
  rw [show mixedCheck b8816 = true from (numericMixedCheck_eq b8816).symm.trans (by decide +kernel : numericMixedCheck b8816 = true), Bool.true_or]

private theorem pass8816 : (mixedCheck b8816 || distinguishes numericPairs b8816 || distinguishes (singletonReturnSignature [32]) b8816) = true := by
  rw [baseline8816, Bool.true_or]

def b8817 : Bucket := ([5676, 378, 1442], [[7, 6, 5, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs8817 : b8817.2.all (fun w => decide (numericShortKey w = b8817.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8817 : (mixedCheck b8817 || distinguishes numericPairs b8817) = true := by
  rw [show mixedCheck b8817 = true from (numericMixedCheck_eq b8817).symm.trans (by decide +kernel : numericMixedCheck b8817 = true), Bool.true_or]

private theorem pass8817 : (mixedCheck b8817 || distinguishes numericPairs b8817 || distinguishes (singletonReturnSignature [32]) b8817) = true := by
  rw [baseline8817, Bool.true_or]

def b8818 : Bucket := ([5678, 377, 1431], [[7, 7, 6, 5, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs8818 : b8818.2.all (fun w => decide (numericShortKey w = b8818.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8818 : (mixedCheck b8818 || distinguishes numericPairs b8818) = true := by
  rw [show mixedCheck b8818 = true from (numericMixedCheck_eq b8818).symm.trans (by decide +kernel : numericMixedCheck b8818 = true), Bool.true_or]

private theorem pass8818 : (mixedCheck b8818 || distinguishes numericPairs b8818 || distinguishes (singletonReturnSignature [32]) b8818) = true := by
  rw [baseline8818, Bool.true_or]

def b8819 : Bucket := ([5679, 360, 1323], [[8, 7, 6, 6, 3, 3, 2, 1, 1]])

private theorem hs8819 : b8819.2.all (fun w => decide (numericShortKey w = b8819.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8819 : (mixedCheck b8819 || distinguishes numericPairs b8819) = true := by
  rw [show mixedCheck b8819 = true from (numericMixedCheck_eq b8819).symm.trans (by decide +kernel : numericMixedCheck b8819 = true), Bool.true_or]

private theorem pass8819 : (mixedCheck b8819 || distinguishes numericPairs b8819 || distinguishes (singletonReturnSignature [32]) b8819) = true := by
  rw [baseline8819, Bool.true_or]

def b8820 : Bucket := ([5679, 370, 1409], [[8, 5, 5, 5, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs8820 : b8820.2.all (fun w => decide (numericShortKey w = b8820.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8820 : (mixedCheck b8820 || distinguishes numericPairs b8820) = true := by
  rw [show mixedCheck b8820 = true from (numericMixedCheck_eq b8820).symm.trans (by decide +kernel : numericMixedCheck b8820 = true), Bool.true_or]

private theorem pass8820 : (mixedCheck b8820 || distinguishes numericPairs b8820 || distinguishes (singletonReturnSignature [32]) b8820) = true := by
  rw [baseline8820, Bool.true_or]

def b8821 : Bucket := ([5679, 371, 1399], [[7, 7, 6, 4, 4, 3, 2, 1, 1, 1, 1]])

private theorem hs8821 : b8821.2.all (fun w => decide (numericShortKey w = b8821.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8821 : (mixedCheck b8821 || distinguishes numericPairs b8821) = true := by
  rw [show mixedCheck b8821 = true from (numericMixedCheck_eq b8821).symm.trans (by decide +kernel : numericMixedCheck b8821 = true), Bool.true_or]

private theorem pass8821 : (mixedCheck b8821 || distinguishes numericPairs b8821 || distinguishes (singletonReturnSignature [32]) b8821) = true := by
  rw [baseline8821, Bool.true_or]

def b8822 : Bucket := ([5679, 377, 1422], [[8, 6, 6, 3, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs8822 : b8822.2.all (fun w => decide (numericShortKey w = b8822.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8822 : (mixedCheck b8822 || distinguishes numericPairs b8822) = true := by
  rw [show mixedCheck b8822 = true from (numericMixedCheck_eq b8822).symm.trans (by decide +kernel : numericMixedCheck b8822 = true), Bool.true_or]

private theorem pass8822 : (mixedCheck b8822 || distinguishes numericPairs b8822 || distinguishes (singletonReturnSignature [32]) b8822) = true := by
  rw [baseline8822, Bool.true_or]

def b8823 : Bucket := ([5679, 380, 1460], [[7, 5, 4, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8823 : b8823.2.all (fun w => decide (numericShortKey w = b8823.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8823 : (mixedCheck b8823 || distinguishes numericPairs b8823) = true := by
  rw [show mixedCheck b8823 = true from (numericMixedCheck_eq b8823).symm.trans (by decide +kernel : numericMixedCheck b8823 = true), Bool.true_or]

private theorem pass8823 : (mixedCheck b8823 || distinguishes numericPairs b8823 || distinguishes (singletonReturnSignature [32]) b8823) = true := by
  rw [baseline8823, Bool.true_or]

def b8824 : Bucket := ([5679, 391, 1553], [[10, 7, 3, 3, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs8824 : b8824.2.all (fun w => decide (numericShortKey w = b8824.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8824 : (mixedCheck b8824 || distinguishes numericPairs b8824) = true := by
  rw [show mixedCheck b8824 = true from (numericMixedCheck_eq b8824).symm.trans (by decide +kernel : numericMixedCheck b8824 = true), Bool.true_or]

private theorem pass8824 : (mixedCheck b8824 || distinguishes numericPairs b8824 || distinguishes (singletonReturnSignature [32]) b8824) = true := by
  rw [baseline8824, Bool.true_or]

def b8825 : Bucket := ([5680, 391, 1538], [[9, 5, 5, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8825 : b8825.2.all (fun w => decide (numericShortKey w = b8825.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8825 : (mixedCheck b8825 || distinguishes numericPairs b8825) = true := by
  rw [show mixedCheck b8825 = true from (numericMixedCheck_eq b8825).symm.trans (by decide +kernel : numericMixedCheck b8825 = true), Bool.true_or]

private theorem pass8825 : (mixedCheck b8825 || distinguishes numericPairs b8825 || distinguishes (singletonReturnSignature [32]) b8825) = true := by
  rw [baseline8825, Bool.true_or]

def b8826 : Bucket := ([5681, 367, 1358], [[8, 7, 5, 4, 3, 3, 3, 2, 2]])

private theorem hs8826 : b8826.2.all (fun w => decide (numericShortKey w = b8826.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8826 : (mixedCheck b8826 || distinguishes numericPairs b8826) = true := by
  rw [show mixedCheck b8826 = true from (numericMixedCheck_eq b8826).symm.trans (by decide +kernel : numericMixedCheck b8826 = true), Bool.true_or]

private theorem pass8826 : (mixedCheck b8826 || distinguishes numericPairs b8826 || distinguishes (singletonReturnSignature [32]) b8826) = true := by
  rw [baseline8826, Bool.true_or]

def b8827 : Bucket := ([5681, 369, 1407], [[9, 6, 6, 4, 4, 4, 1, 1, 1, 1]])

private theorem hs8827 : b8827.2.all (fun w => decide (numericShortKey w = b8827.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8827 : (mixedCheck b8827 || distinguishes numericPairs b8827) = true := by
  rw [show mixedCheck b8827 = true from (numericMixedCheck_eq b8827).symm.trans (by decide +kernel : numericMixedCheck b8827 = true), Bool.true_or]

private theorem pass8827 : (mixedCheck b8827 || distinguishes numericPairs b8827 || distinguishes (singletonReturnSignature [32]) b8827) = true := by
  rw [baseline8827, Bool.true_or]

def b8828 : Bucket := ([5681, 370, 1380], [[8, 6, 5, 4, 4, 2, 2, 2, 2, 2]])

private theorem hs8828 : b8828.2.all (fun w => decide (numericShortKey w = b8828.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8828 : (mixedCheck b8828 || distinguishes numericPairs b8828) = true := by
  rw [show mixedCheck b8828 = true from (numericMixedCheck_eq b8828).symm.trans (by decide +kernel : numericMixedCheck b8828 = true), Bool.true_or]

private theorem pass8828 : (mixedCheck b8828 || distinguishes numericPairs b8828 || distinguishes (singletonReturnSignature [32]) b8828) = true := by
  rw [baseline8828, Bool.true_or]

def b8829 : Bucket := ([5682, 367, 1394], [[8, 5, 5, 4, 4, 4, 2, 2, 1, 1, 1]])

private theorem hs8829 : b8829.2.all (fun w => decide (numericShortKey w = b8829.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8829 : (mixedCheck b8829 || distinguishes numericPairs b8829) = true := by
  rw [show mixedCheck b8829 = true from (numericMixedCheck_eq b8829).symm.trans (by decide +kernel : numericMixedCheck b8829 = true), Bool.true_or]

private theorem pass8829 : (mixedCheck b8829 || distinguishes numericPairs b8829 || distinguishes (singletonReturnSignature [32]) b8829) = true := by
  rw [baseline8829, Bool.true_or]

def b8830 : Bucket := ([5683, 380, 1463], [[10, 5, 4, 4, 3, 3, 2, 2, 2, 2], [10, 10, 6, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs8830 : b8830.2.all (fun w => decide (numericShortKey w = b8830.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8830 : (mixedCheck b8830 || distinguishes numericPairs b8830) = true := by
  rw [show mixedCheck b8830 = true from (numericMixedCheck_eq b8830).symm.trans (by decide +kernel : numericMixedCheck b8830 = true), Bool.true_or]

private theorem pass8830 : (mixedCheck b8830 || distinguishes numericPairs b8830 || distinguishes (singletonReturnSignature [32]) b8830) = true := by
  rw [baseline8830, Bool.true_or]

def b8831 : Bucket := ([5684, 372, 1381], [[8, 6, 6, 4, 3, 2, 2, 2, 2, 2]])

private theorem hs8831 : b8831.2.all (fun w => decide (numericShortKey w = b8831.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8831 : (mixedCheck b8831 || distinguishes numericPairs b8831) = true := by
  rw [show mixedCheck b8831 = true from (numericMixedCheck_eq b8831).symm.trans (by decide +kernel : numericMixedCheck b8831 = true), Bool.true_or]

private theorem pass8831 : (mixedCheck b8831 || distinguishes numericPairs b8831 || distinguishes (singletonReturnSignature [32]) b8831) = true := by
  rw [baseline8831, Bool.true_or]

def chunk68 : List Bucket := [b8704, b8705, b8706, b8707, b8708, b8709, b8710, b8711, b8712, b8713, b8714, b8715, b8716, b8717, b8718, b8719, b8720, b8721, b8722, b8723, b8724, b8725, b8726, b8727, b8728, b8729, b8730, b8731, b8732, b8733, b8734, b8735, b8736, b8737, b8738, b8739, b8740, b8741, b8742, b8743, b8744, b8745, b8746, b8747, b8748, b8749, b8750, b8751, b8752, b8753, b8754, b8755, b8756, b8757, b8758, b8759, b8760, b8761, b8762, b8763, b8764, b8765, b8766, b8767, b8768, b8769, b8770, b8771, b8772, b8773, b8774, b8775, b8776, b8777, b8778, b8779, b8780, b8781, b8782, b8783, b8784, b8785, b8786, b8787, b8788, b8789, b8790, b8791, b8792, b8793, b8794, b8795, b8796, b8797, b8798, b8799, b8800, b8801, b8802, b8803, b8804, b8805, b8806, b8807, b8808, b8809, b8810, b8811, b8812, b8813, b8814, b8815, b8816, b8817, b8818, b8819, b8820, b8821, b8822, b8823, b8824, b8825, b8826, b8827, b8828, b8829, b8830, b8831]

theorem chunk68_checks : chunk68.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnSignature [32]) g) = true := by
  simp only [chunk68, List.all_cons, List.all_nil, Bool.true_and, pass8704, pass8705, pass8706, pass8707, pass8708, pass8709, pass8710, pass8711, pass8712, pass8713, pass8714, pass8715, pass8716, pass8717, pass8718, pass8719, pass8720, pass8721, pass8722, pass8723, pass8724, pass8725, pass8726, pass8727, pass8728, pass8729, pass8730, pass8731, pass8732, pass8733, pass8734, pass8735, pass8736, pass8737, pass8738, pass8739, pass8740, pass8741, pass8742, pass8743, pass8744, pass8745, pass8746, pass8747, pass8748, pass8749, pass8750, pass8751, pass8752, pass8753, pass8754, pass8755, pass8756, pass8757, pass8758, pass8759, pass8760, pass8761, pass8762, pass8763, pass8764, pass8765, pass8766, pass8767, pass8768, pass8769, pass8770, pass8771, pass8772, pass8773, pass8774, pass8775, pass8776, pass8777, pass8778, pass8779, pass8780, pass8781, pass8782, pass8783, pass8784, pass8785, pass8786, pass8787, pass8788, pass8789, pass8790, pass8791, pass8792, pass8793, pass8794, pass8795, pass8796, pass8797, pass8798, pass8799, pass8800, pass8801, pass8802, pass8803, pass8804, pass8805, pass8806, pass8807, pass8808, pass8809, pass8810, pass8811, pass8812, pass8813, pass8814, pass8815, pass8816, pass8817, pass8818, pass8819, pass8820, pass8821, pass8822, pass8823, pass8824, pass8825, pass8826, pass8827, pass8828, pass8829, pass8830, pass8831]

theorem chunk68_keys : chunk68.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk68, List.all_cons, List.all_nil, Bool.true_and, hs8704, hs8705, hs8706, hs8707, hs8708, hs8709, hs8710, hs8711, hs8712, hs8713, hs8714, hs8715, hs8716, hs8717, hs8718, hs8719, hs8720, hs8721, hs8722, hs8723, hs8724, hs8725, hs8726, hs8727, hs8728, hs8729, hs8730, hs8731, hs8732, hs8733, hs8734, hs8735, hs8736, hs8737, hs8738, hs8739, hs8740, hs8741, hs8742, hs8743, hs8744, hs8745, hs8746, hs8747, hs8748, hs8749, hs8750, hs8751, hs8752, hs8753, hs8754, hs8755, hs8756, hs8757, hs8758, hs8759, hs8760, hs8761, hs8762, hs8763, hs8764, hs8765, hs8766, hs8767, hs8768, hs8769, hs8770, hs8771, hs8772, hs8773, hs8774, hs8775, hs8776, hs8777, hs8778, hs8779, hs8780, hs8781, hs8782, hs8783, hs8784, hs8785, hs8786, hs8787, hs8788, hs8789, hs8790, hs8791, hs8792, hs8793, hs8794, hs8795, hs8796, hs8797, hs8798, hs8799, hs8800, hs8801, hs8802, hs8803, hs8804, hs8805, hs8806, hs8807, hs8808, hs8809, hs8810, hs8811, hs8812, hs8813, hs8814, hs8815, hs8816, hs8817, hs8818, hs8819, hs8820, hs8821, hs8822, hs8823, hs8824, hs8825, hs8826, hs8827, hs8828, hs8829, hs8830, hs8831]

end AllDiagrams.NumericCompact37
