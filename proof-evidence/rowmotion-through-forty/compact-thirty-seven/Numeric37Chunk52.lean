import ReturnFeature

import ListCornerPeriodComparison

import MemoKey

namespace AllDiagrams.NumericCompact37

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b6656 : Bucket := ([4632, 365, 1295], [[7, 6, 5, 5, 5, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6656 : b6656.2.all (fun w => decide (numericShortKey w = b6656.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6656 : (mixedCheck b6656 || distinguishes numericPairs b6656) = true := by
  rw [show mixedCheck b6656 = true from (numericMixedCheck_eq b6656).symm.trans (by decide +kernel : numericMixedCheck b6656 = true), Bool.true_or]

private theorem pass6656 : (mixedCheck b6656 || distinguishes numericPairs b6656 || distinguishes (singletonReturnSignature [32]) b6656) = true := by
  rw [baseline6656, Bool.true_or]

def b6657 : Bucket := ([4632, 382, 1440], [[8, 5, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6657 : b6657.2.all (fun w => decide (numericShortKey w = b6657.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6657 : (mixedCheck b6657 || distinguishes numericPairs b6657) = true := by
  rw [show mixedCheck b6657 = true from (numericMixedCheck_eq b6657).symm.trans (by decide +kernel : numericMixedCheck b6657 = true), Bool.true_or]

private theorem pass6657 : (mixedCheck b6657 || distinguishes numericPairs b6657 || distinguishes (singletonReturnSignature [32]) b6657) = true := by
  rw [baseline6657, Bool.true_or]

def b6658 : Bucket := ([4634, 360, 1281], [[7, 5, 5, 5, 5, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs6658 : b6658.2.all (fun w => decide (numericShortKey w = b6658.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6658 : (mixedCheck b6658 || distinguishes numericPairs b6658) = true := by
  rw [show mixedCheck b6658 = true from (numericMixedCheck_eq b6658).symm.trans (by decide +kernel : numericMixedCheck b6658 = true), Bool.true_or]

private theorem pass6658 : (mixedCheck b6658 || distinguishes numericPairs b6658 || distinguishes (singletonReturnSignature [32]) b6658) = true := by
  rw [baseline6658, Bool.true_or]

def b6659 : Bucket := ([4635, 388, 1449], [[8, 8, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs6659 : b6659.2.all (fun w => decide (numericShortKey w = b6659.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6659 : (mixedCheck b6659 || distinguishes numericPairs b6659) = true := by
  rw [show mixedCheck b6659 = true from (numericMixedCheck_eq b6659).symm.trans (by decide +kernel : numericMixedCheck b6659 = true), Bool.true_or]

private theorem pass6659 : (mixedCheck b6659 || distinguishes numericPairs b6659 || distinguishes (singletonReturnSignature [32]) b6659) = true := by
  rw [baseline6659, Bool.true_or]

def b6660 : Bucket := ([4635, 394, 1496], [[10, 7, 6, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6660 : b6660.2.all (fun w => decide (numericShortKey w = b6660.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6660 : (mixedCheck b6660 || distinguishes numericPairs b6660) = true := by
  rw [show mixedCheck b6660 = true from (numericMixedCheck_eq b6660).symm.trans (by decide +kernel : numericMixedCheck b6660 = true), Bool.true_or]

private theorem pass6660 : (mixedCheck b6660 || distinguishes numericPairs b6660 || distinguishes (singletonReturnSignature [32]) b6660) = true := by
  rw [baseline6660, Bool.true_or]

def b6661 : Bucket := ([4635, 403, 1555], [[13, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs6661 : b6661.2.all (fun w => decide (numericShortKey w = b6661.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6661 : (mixedCheck b6661 || distinguishes numericPairs b6661) = true := by
  rw [show mixedCheck b6661 = true from (numericMixedCheck_eq b6661).symm.trans (by decide +kernel : numericMixedCheck b6661 = true), Bool.true_or]

private theorem pass6661 : (mixedCheck b6661 || distinguishes numericPairs b6661 || distinguishes (singletonReturnSignature [32]) b6661) = true := by
  rw [baseline6661, Bool.true_or]

def b6662 : Bucket := ([4636, 383, 1445], [[8, 6, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6662 : b6662.2.all (fun w => decide (numericShortKey w = b6662.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6662 : (mixedCheck b6662 || distinguishes numericPairs b6662) = true := by
  rw [show mixedCheck b6662 = true from (numericMixedCheck_eq b6662).symm.trans (by decide +kernel : numericMixedCheck b6662 = true), Bool.true_or]

private theorem pass6662 : (mixedCheck b6662 || distinguishes numericPairs b6662 || distinguishes (singletonReturnSignature [32]) b6662) = true := by
  rw [baseline6662, Bool.true_or]

def b6663 : Bucket := ([4636, 387, 1480], [[10, 5, 5, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6663 : b6663.2.all (fun w => decide (numericShortKey w = b6663.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6663 : (mixedCheck b6663 || distinguishes numericPairs b6663) = true := by
  rw [show mixedCheck b6663 = true from (numericMixedCheck_eq b6663).symm.trans (by decide +kernel : numericMixedCheck b6663 = true), Bool.true_or]

private theorem pass6663 : (mixedCheck b6663 || distinguishes numericPairs b6663 || distinguishes (singletonReturnSignature [32]) b6663) = true := by
  rw [baseline6663, Bool.true_or]

def b6664 : Bucket := ([4637, 352, 1214], [[7, 6, 6, 5, 4, 3, 2, 2, 2]])

private theorem hs6664 : b6664.2.all (fun w => decide (numericShortKey w = b6664.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6664 : (mixedCheck b6664 || distinguishes numericPairs b6664) = true := by
  rw [show mixedCheck b6664 = true from (numericMixedCheck_eq b6664).symm.trans (by decide +kernel : numericMixedCheck b6664 = true), Bool.true_or]

private theorem pass6664 : (mixedCheck b6664 || distinguishes numericPairs b6664 || distinguishes (singletonReturnSignature [32]) b6664) = true := by
  rw [baseline6664, Bool.true_or]

def b6665 : Bucket := ([4637, 358, 1260], [[8, 7, 4, 4, 3, 3, 3, 3, 2]])

private theorem hs6665 : b6665.2.all (fun w => decide (numericShortKey w = b6665.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6665 : (mixedCheck b6665 || distinguishes numericPairs b6665) = true := by
  rw [show mixedCheck b6665 = true from (numericMixedCheck_eq b6665).symm.trans (by decide +kernel : numericMixedCheck b6665 = true), Bool.true_or]

private theorem pass6665 : (mixedCheck b6665 || distinguishes numericPairs b6665 || distinguishes (singletonReturnSignature [32]) b6665) = true := by
  rw [baseline6665, Bool.true_or]

def b6666 : Bucket := ([4637, 404, 1558], [[12, 6, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6666 : b6666.2.all (fun w => decide (numericShortKey w = b6666.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6666 : (mixedCheck b6666 || distinguishes numericPairs b6666) = true := by
  rw [show mixedCheck b6666 = true from (numericMixedCheck_eq b6666).symm.trans (by decide +kernel : numericMixedCheck b6666 = true), Bool.true_or]

private theorem pass6666 : (mixedCheck b6666 || distinguishes numericPairs b6666 || distinguishes (singletonReturnSignature [32]) b6666) = true := by
  rw [baseline6666, Bool.true_or]

def b6667 : Bucket := ([4638, 375, 1370], [[7, 5, 5, 5, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs6667 : b6667.2.all (fun w => decide (numericShortKey w = b6667.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6667 : (mixedCheck b6667 || distinguishes numericPairs b6667) = true := by
  rw [show mixedCheck b6667 = true from (numericMixedCheck_eq b6667).symm.trans (by decide +kernel : numericMixedCheck b6667 = true), Bool.true_or]

private theorem pass6667 : (mixedCheck b6667 || distinguishes numericPairs b6667 || distinguishes (singletonReturnSignature [32]) b6667) = true := by
  rw [baseline6667, Bool.true_or]

def b6668 : Bucket := ([4638, 401, 1552], [[12, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6668 : b6668.2.all (fun w => decide (numericShortKey w = b6668.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6668 : (mixedCheck b6668 || distinguishes numericPairs b6668) = true := by
  rw [show mixedCheck b6668 = true from (numericMixedCheck_eq b6668).symm.trans (by decide +kernel : numericMixedCheck b6668 = true), Bool.true_or]

private theorem pass6668 : (mixedCheck b6668 || distinguishes numericPairs b6668 || distinguishes (singletonReturnSignature [32]) b6668) = true := by
  rw [baseline6668, Bool.true_or]

def b6669 : Bucket := ([4639, 350, 1215], [[8, 7, 6, 5, 5, 2, 2, 2], [8, 8, 5, 5, 5, 3, 2, 1]])

private theorem hs6669 : b6669.2.all (fun w => decide (numericShortKey w = b6669.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6669 : (mixedCheck b6669 || distinguishes numericPairs b6669) = true := by
  rw [show mixedCheck b6669 = true from (numericMixedCheck_eq b6669).symm.trans (by decide +kernel : numericMixedCheck b6669 = true), Bool.true_or]

private theorem pass6669 : (mixedCheck b6669 || distinguishes numericPairs b6669 || distinguishes (singletonReturnSignature [32]) b6669) = true := by
  rw [baseline6669, Bool.true_or]

def b6670 : Bucket := ([4640, 346, 1192], [[8, 7, 5, 5, 4, 4, 3, 1], [8, 7, 7, 6, 4, 2, 2, 1]])

private theorem hs6670 : b6670.2.all (fun w => decide (numericShortKey w = b6670.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6670 : (mixedCheck b6670 || distinguishes numericPairs b6670) = true := by
  rw [show mixedCheck b6670 = true from (numericMixedCheck_eq b6670).symm.trans (by decide +kernel : numericMixedCheck b6670 = true), Bool.true_or]

private theorem pass6670 : (mixedCheck b6670 || distinguishes numericPairs b6670 || distinguishes (singletonReturnSignature [32]) b6670) = true := by
  rw [baseline6670, Bool.true_or]

def b6671 : Bucket := ([4640, 377, 1381], [[9, 7, 3, 3, 3, 2, 2, 2, 2, 2, 2]])

private theorem hs6671 : b6671.2.all (fun w => decide (numericShortKey w = b6671.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6671 : (mixedCheck b6671 || distinguishes numericPairs b6671) = true := by
  rw [show mixedCheck b6671 = true from (numericMixedCheck_eq b6671).symm.trans (by decide +kernel : numericMixedCheck b6671 = true), Bool.true_or]

private theorem pass6671 : (mixedCheck b6671 || distinguishes numericPairs b6671 || distinguishes (singletonReturnSignature [32]) b6671) = true := by
  rw [baseline6671, Bool.true_or]

def b6672 : Bucket := ([4641, 360, 1255], [[7, 6, 6, 4, 4, 2, 2, 2, 2, 2]])

private theorem hs6672 : b6672.2.all (fun w => decide (numericShortKey w = b6672.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6672 : (mixedCheck b6672 || distinguishes numericPairs b6672) = true := by
  rw [show mixedCheck b6672 = true from (numericMixedCheck_eq b6672).symm.trans (by decide +kernel : numericMixedCheck b6672 = true), Bool.true_or]

private theorem pass6672 : (mixedCheck b6672 || distinguishes numericPairs b6672 || distinguishes (singletonReturnSignature [32]) b6672) = true := by
  rw [baseline6672, Bool.true_or]

def b6673 : Bucket := ([4641, 362, 1290], [[8, 5, 5, 5, 4, 2, 2, 2, 2, 2]])

private theorem hs6673 : b6673.2.all (fun w => decide (numericShortKey w = b6673.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6673 : (mixedCheck b6673 || distinguishes numericPairs b6673) = true := by
  rw [show mixedCheck b6673 = true from (numericMixedCheck_eq b6673).symm.trans (by decide +kernel : numericMixedCheck b6673 = true), Bool.true_or]

private theorem pass6673 : (mixedCheck b6673 || distinguishes numericPairs b6673 || distinguishes (singletonReturnSignature [32]) b6673) = true := by
  rw [baseline6673, Bool.true_or]

def b6674 : Bucket := ([4641, 366, 1327], [[8, 7, 7, 5, 4, 1, 1, 1, 1, 1, 1]])

private theorem hs6674 : b6674.2.all (fun w => decide (numericShortKey w = b6674.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6674 : (mixedCheck b6674 || distinguishes numericPairs b6674) = true := by
  rw [show mixedCheck b6674 = true from (numericMixedCheck_eq b6674).symm.trans (by decide +kernel : numericMixedCheck b6674 = true), Bool.true_or]

private theorem pass6674 : (mixedCheck b6674 || distinguishes numericPairs b6674 || distinguishes (singletonReturnSignature [32]) b6674) = true := by
  rw [baseline6674, Bool.true_or]

def b6675 : Bucket := ([4641, 385, 1438], [[10, 6, 6, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs6675 : b6675.2.all (fun w => decide (numericShortKey w = b6675.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6675 : (mixedCheck b6675 || distinguishes numericPairs b6675) = true := by
  rw [show mixedCheck b6675 = true from (numericMixedCheck_eq b6675).symm.trans (by decide +kernel : numericMixedCheck b6675 = true), Bool.true_or]

private theorem pass6675 : (mixedCheck b6675 || distinguishes numericPairs b6675 || distinguishes (singletonReturnSignature [32]) b6675) = true := by
  rw [baseline6675, Bool.true_or]

def b6676 : Bucket := ([4642, 351, 1227], [[7, 5, 5, 5, 4, 3, 3, 2, 2, 1]])

private theorem hs6676 : b6676.2.all (fun w => decide (numericShortKey w = b6676.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6676 : (mixedCheck b6676 || distinguishes numericPairs b6676) = true := by
  rw [show mixedCheck b6676 = true from (numericMixedCheck_eq b6676).symm.trans (by decide +kernel : numericMixedCheck b6676 = true), Bool.true_or]

private theorem pass6676 : (mixedCheck b6676 || distinguishes numericPairs b6676 || distinguishes (singletonReturnSignature [32]) b6676) = true := by
  rw [baseline6676, Bool.true_or]

def b6677 : Bucket := ([4642, 394, 1498], [[9, 7, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6677 : b6677.2.all (fun w => decide (numericShortKey w = b6677.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6677 : (mixedCheck b6677 || distinguishes numericPairs b6677) = true := by
  rw [show mixedCheck b6677 = true from (numericMixedCheck_eq b6677).symm.trans (by decide +kernel : numericMixedCheck b6677 = true), Bool.true_or]

private theorem pass6677 : (mixedCheck b6677 || distinguishes numericPairs b6677 || distinguishes (singletonReturnSignature [32]) b6677) = true := by
  rw [baseline6677, Bool.true_or]

def b6678 : Bucket := ([4643, 369, 1327], [[6, 6, 5, 5, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs6678 : b6678.2.all (fun w => decide (numericShortKey w = b6678.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6678 : (mixedCheck b6678 || distinguishes numericPairs b6678) = true := by
  rw [show mixedCheck b6678 = true from (numericMixedCheck_eq b6678).symm.trans (by decide +kernel : numericMixedCheck b6678 = true), Bool.true_or]

private theorem pass6678 : (mixedCheck b6678 || distinguishes numericPairs b6678 || distinguishes (singletonReturnSignature [32]) b6678) = true := by
  rw [baseline6678, Bool.true_or]

def b6679 : Bucket := ([4643, 369, 1343], [[6, 6, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs6679 : b6679.2.all (fun w => decide (numericShortKey w = b6679.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6679 : (mixedCheck b6679 || distinguishes numericPairs b6679) = true := by
  rw [show mixedCheck b6679 = true from (numericMixedCheck_eq b6679).symm.trans (by decide +kernel : numericMixedCheck b6679 = true), Bool.true_or]

private theorem pass6679 : (mixedCheck b6679 || distinguishes numericPairs b6679 || distinguishes (singletonReturnSignature [32]) b6679) = true := by
  rw [baseline6679, Bool.true_or]

def b6680 : Bucket := ([4644, 355, 1242], [[8, 8, 8, 4, 4, 2, 1, 1, 1]])

private theorem hs6680 : b6680.2.all (fun w => decide (numericShortKey w = b6680.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6680 : (mixedCheck b6680 || distinguishes numericPairs b6680) = true := by
  rw [show mixedCheck b6680 = true from (numericMixedCheck_eq b6680).symm.trans (by decide +kernel : numericMixedCheck b6680 = true), Bool.true_or]

private theorem pass6680 : (mixedCheck b6680 || distinguishes numericPairs b6680 || distinguishes (singletonReturnSignature [32]) b6680) = true := by
  rw [baseline6680, Bool.true_or]

def b6681 : Bucket := ([4644, 370, 1331], [[7, 7, 6, 5, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs6681 : b6681.2.all (fun w => decide (numericShortKey w = b6681.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6681 : (mixedCheck b6681 || distinguishes numericPairs b6681) = true := by
  rw [show mixedCheck b6681 = true from (numericMixedCheck_eq b6681).symm.trans (by decide +kernel : numericMixedCheck b6681 = true), Bool.true_or]

private theorem pass6681 : (mixedCheck b6681 || distinguishes numericPairs b6681 || distinguishes (singletonReturnSignature [32]) b6681) = true := by
  rw [baseline6681, Bool.true_or]

def b6682 : Bucket := ([4644, 379, 1415], [[11, 5, 3, 3, 3, 3, 3, 3, 1, 1, 1], [11, 8, 8, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs6682 : b6682.2.all (fun w => decide (numericShortKey w = b6682.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6682 : (mixedCheck b6682 || distinguishes numericPairs b6682) = true := by
  rw [show mixedCheck b6682 = true from (numericMixedCheck_eq b6682).symm.trans (by decide +kernel : numericMixedCheck b6682 = true), Bool.true_or]

private theorem pass6682 : (mixedCheck b6682 || distinguishes numericPairs b6682 || distinguishes (singletonReturnSignature [32]) b6682) = true := by
  rw [baseline6682, Bool.true_or]

def b6683 : Bucket := ([4645, 345, 1200], [[7, 6, 5, 5, 5, 4, 2, 1, 1, 1]])

private theorem hs6683 : b6683.2.all (fun w => decide (numericShortKey w = b6683.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6683 : (mixedCheck b6683 || distinguishes numericPairs b6683) = true := by
  rw [show mixedCheck b6683 = true from (numericMixedCheck_eq b6683).symm.trans (by decide +kernel : numericMixedCheck b6683 = true), Bool.true_or]

private theorem pass6683 : (mixedCheck b6683 || distinguishes numericPairs b6683 || distinguishes (singletonReturnSignature [32]) b6683) = true := by
  rw [baseline6683, Bool.true_or]

def b6684 : Bucket := ([4645, 375, 1358], [[6, 6, 6, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs6684 : b6684.2.all (fun w => decide (numericShortKey w = b6684.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6684 : (mixedCheck b6684 || distinguishes numericPairs b6684) = true := by
  rw [show mixedCheck b6684 = true from (numericMixedCheck_eq b6684).symm.trans (by decide +kernel : numericMixedCheck b6684 = true), Bool.true_or]

private theorem pass6684 : (mixedCheck b6684 || distinguishes numericPairs b6684 || distinguishes (singletonReturnSignature [32]) b6684) = true := by
  rw [baseline6684, Bool.true_or]

def b6685 : Bucket := ([4645, 394, 1482], [[10, 8, 6, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6685 : b6685.2.all (fun w => decide (numericShortKey w = b6685.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6685 : (mixedCheck b6685 || distinguishes numericPairs b6685) = true := by
  rw [show mixedCheck b6685 = true from (numericMixedCheck_eq b6685).symm.trans (by decide +kernel : numericMixedCheck b6685 = true), Bool.true_or]

private theorem pass6685 : (mixedCheck b6685 || distinguishes numericPairs b6685 || distinguishes (singletonReturnSignature [32]) b6685) = true := by
  rw [baseline6685, Bool.true_or]

def b6686 : Bucket := ([4645, 395, 1519], [[10, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6686 : b6686.2.all (fun w => decide (numericShortKey w = b6686.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6686 : (mixedCheck b6686 || distinguishes numericPairs b6686) = true := by
  rw [show mixedCheck b6686 = true from (numericMixedCheck_eq b6686).symm.trans (by decide +kernel : numericMixedCheck b6686 = true), Bool.true_or]

private theorem pass6686 : (mixedCheck b6686 || distinguishes numericPairs b6686 || distinguishes (singletonReturnSignature [32]) b6686) = true := by
  rw [baseline6686, Bool.true_or]

def b6687 : Bucket := ([4645, 399, 1565], [[12, 4, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6687 : b6687.2.all (fun w => decide (numericShortKey w = b6687.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6687 : (mixedCheck b6687 || distinguishes numericPairs b6687) = true := by
  rw [show mixedCheck b6687 = true from (numericMixedCheck_eq b6687).symm.trans (by decide +kernel : numericMixedCheck b6687 = true), Bool.true_or]

private theorem pass6687 : (mixedCheck b6687 || distinguishes numericPairs b6687 || distinguishes (singletonReturnSignature [32]) b6687) = true := by
  rw [baseline6687, Bool.true_or]

def b6688 : Bucket := ([4647, 369, 1350], [[7, 5, 4, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs6688 : b6688.2.all (fun w => decide (numericShortKey w = b6688.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6688 : (mixedCheck b6688 || distinguishes numericPairs b6688) = true := by
  rw [show mixedCheck b6688 = true from (numericMixedCheck_eq b6688).symm.trans (by decide +kernel : numericMixedCheck b6688 = true), Bool.true_or]

private theorem pass6688 : (mixedCheck b6688 || distinguishes numericPairs b6688 || distinguishes (singletonReturnSignature [32]) b6688) = true := by
  rw [baseline6688, Bool.true_or]

def b6689 : Bucket := ([4647, 373, 1368], [[6, 6, 4, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs6689 : b6689.2.all (fun w => decide (numericShortKey w = b6689.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6689 : (mixedCheck b6689 || distinguishes numericPairs b6689) = true := by
  rw [show mixedCheck b6689 = true from (numericMixedCheck_eq b6689).symm.trans (by decide +kernel : numericMixedCheck b6689 = true), Bool.true_or]

private theorem pass6689 : (mixedCheck b6689 || distinguishes numericPairs b6689 || distinguishes (singletonReturnSignature [32]) b6689) = true := by
  rw [baseline6689, Bool.true_or]

def b6690 : Bucket := ([4647, 393, 1474], [[11, 10, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs6690 : b6690.2.all (fun w => decide (numericShortKey w = b6690.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6690 : (mixedCheck b6690 || distinguishes numericPairs b6690) = true := by
  rw [show mixedCheck b6690 = true from (numericMixedCheck_eq b6690).symm.trans (by decide +kernel : numericMixedCheck b6690 = true), Bool.true_or]

private theorem pass6690 : (mixedCheck b6690 || distinguishes numericPairs b6690 || distinguishes (singletonReturnSignature [32]) b6690) = true := by
  rw [baseline6690, Bool.true_or]

def b6691 : Bucket := ([4648, 360, 1247], [[7, 6, 6, 5, 3, 2, 2, 2, 2, 2]])

private theorem hs6691 : b6691.2.all (fun w => decide (numericShortKey w = b6691.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6691 : (mixedCheck b6691 || distinguishes numericPairs b6691) = true := by
  rw [show mixedCheck b6691 = true from (numericMixedCheck_eq b6691).symm.trans (by decide +kernel : numericMixedCheck b6691 = true), Bool.true_or]

private theorem pass6691 : (mixedCheck b6691 || distinguishes numericPairs b6691 || distinguishes (singletonReturnSignature [32]) b6691) = true := by
  rw [baseline6691, Bool.true_or]

def b6692 : Bucket := ([4649, 389, 1467], [[8, 8, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6692 : b6692.2.all (fun w => decide (numericShortKey w = b6692.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6692 : (mixedCheck b6692 || distinguishes numericPairs b6692) = true := by
  rw [show mixedCheck b6692 = true from (numericMixedCheck_eq b6692).symm.trans (by decide +kernel : numericMixedCheck b6692 = true), Bool.true_or]

private theorem pass6692 : (mixedCheck b6692 || distinguishes numericPairs b6692 || distinguishes (singletonReturnSignature [32]) b6692) = true := by
  rw [baseline6692, Bool.true_or]

def b6693 : Bucket := ([4650, 361, 1294], [[7, 6, 5, 5, 4, 4, 1, 1, 1, 1, 1, 1]])

private theorem hs6693 : b6693.2.all (fun w => decide (numericShortKey w = b6693.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6693 : (mixedCheck b6693 || distinguishes numericPairs b6693) = true := by
  rw [show mixedCheck b6693 = true from (numericMixedCheck_eq b6693).symm.trans (by decide +kernel : numericMixedCheck b6693 = true), Bool.true_or]

private theorem pass6693 : (mixedCheck b6693 || distinguishes numericPairs b6693 || distinguishes (singletonReturnSignature [32]) b6693) = true := by
  rw [baseline6693, Bool.true_or]

def b6694 : Bucket := ([4650, 383, 1466], [[9, 4, 4, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6694 : b6694.2.all (fun w => decide (numericShortKey w = b6694.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6694 : (mixedCheck b6694 || distinguishes numericPairs b6694) = true := by
  rw [show mixedCheck b6694 = true from (numericMixedCheck_eq b6694).symm.trans (by decide +kernel : numericMixedCheck b6694 = true), Bool.true_or]

private theorem pass6694 : (mixedCheck b6694 || distinguishes numericPairs b6694 || distinguishes (singletonReturnSignature [32]) b6694) = true := by
  rw [baseline6694, Bool.true_or]

def b6695 : Bucket := ([4650, 391, 1466], [[8, 8, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6695 : b6695.2.all (fun w => decide (numericShortKey w = b6695.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6695 : (mixedCheck b6695 || distinguishes numericPairs b6695) = true := by
  rw [show mixedCheck b6695 = true from (numericMixedCheck_eq b6695).symm.trans (by decide +kernel : numericMixedCheck b6695 = true), Bool.true_or]

private theorem pass6695 : (mixedCheck b6695 || distinguishes numericPairs b6695 || distinguishes (singletonReturnSignature [32]) b6695) = true := by
  rw [baseline6695, Bool.true_or]

def b6696 : Bucket := ([4650, 400, 1509], [[11, 6, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6696 : b6696.2.all (fun w => decide (numericShortKey w = b6696.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6696 : (mixedCheck b6696 || distinguishes numericPairs b6696) = true := by
  rw [show mixedCheck b6696 = true from (numericMixedCheck_eq b6696).symm.trans (by decide +kernel : numericMixedCheck b6696 = true), Bool.true_or]

private theorem pass6696 : (mixedCheck b6696 || distinguishes numericPairs b6696 || distinguishes (singletonReturnSignature [32]) b6696) = true := by
  rw [baseline6696, Bool.true_or]

def b6697 : Bucket := ([4651, 383, 1444], [[8, 6, 4, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs6697 : b6697.2.all (fun w => decide (numericShortKey w = b6697.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6697 : (mixedCheck b6697 || distinguishes numericPairs b6697) = true := by
  rw [show mixedCheck b6697 = true from (numericMixedCheck_eq b6697).symm.trans (by decide +kernel : numericMixedCheck b6697 = true), Bool.true_or]

private theorem pass6697 : (mixedCheck b6697 || distinguishes numericPairs b6697 || distinguishes (singletonReturnSignature [32]) b6697) = true := by
  rw [baseline6697, Bool.true_or]

def b6698 : Bucket := ([4652, 368, 1302], [[7, 6, 6, 6, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6698 : b6698.2.all (fun w => decide (numericShortKey w = b6698.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6698 : (mixedCheck b6698 || distinguishes numericPairs b6698) = true := by
  rw [show mixedCheck b6698 = true from (numericMixedCheck_eq b6698).symm.trans (by decide +kernel : numericMixedCheck b6698 = true), Bool.true_or]

private theorem pass6698 : (mixedCheck b6698 || distinguishes numericPairs b6698 || distinguishes (singletonReturnSignature [32]) b6698) = true := by
  rw [baseline6698, Bool.true_or]

def b6699 : Bucket := ([4652, 371, 1336], [[6, 5, 4, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6699 : b6699.2.all (fun w => decide (numericShortKey w = b6699.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6699 : (mixedCheck b6699 || distinguishes numericPairs b6699) = true := by
  rw [show mixedCheck b6699 = true from (numericMixedCheck_eq b6699).symm.trans (by decide +kernel : numericMixedCheck b6699 = true), Bool.true_or]

private theorem pass6699 : (mixedCheck b6699 || distinguishes numericPairs b6699 || distinguishes (singletonReturnSignature [32]) b6699) = true := by
  rw [baseline6699, Bool.true_or]

def b6700 : Bucket := ([4653, 387, 1401], [[8, 6, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6700 : b6700.2.all (fun w => decide (numericShortKey w = b6700.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6700 : (mixedCheck b6700 || distinguishes numericPairs b6700) = true := by
  rw [show mixedCheck b6700 = true from (numericMixedCheck_eq b6700).symm.trans (by decide +kernel : numericMixedCheck b6700 = true), Bool.true_or]

private theorem pass6700 : (mixedCheck b6700 || distinguishes numericPairs b6700 || distinguishes (singletonReturnSignature [32]) b6700) = true := by
  rw [baseline6700, Bool.true_or]

def b6701 : Bucket := ([4654, 375, 1411], [[9, 5, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs6701 : b6701.2.all (fun w => decide (numericShortKey w = b6701.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6701 : (mixedCheck b6701 || distinguishes numericPairs b6701) = true := by
  rw [show mixedCheck b6701 = true from (numericMixedCheck_eq b6701).symm.trans (by decide +kernel : numericMixedCheck b6701 = true), Bool.true_or]

private theorem pass6701 : (mixedCheck b6701 || distinguishes numericPairs b6701 || distinguishes (singletonReturnSignature [32]) b6701) = true := by
  rw [baseline6701, Bool.true_or]

def b6702 : Bucket := ([4654, 382, 1407], [[7, 7, 6, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6702 : b6702.2.all (fun w => decide (numericShortKey w = b6702.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6702 : (mixedCheck b6702 || distinguishes numericPairs b6702) = true := by
  rw [show mixedCheck b6702 = true from (numericMixedCheck_eq b6702).symm.trans (by decide +kernel : numericMixedCheck b6702 = true), Bool.true_or]

private theorem pass6702 : (mixedCheck b6702 || distinguishes numericPairs b6702 || distinguishes (singletonReturnSignature [32]) b6702) = true := by
  rw [baseline6702, Bool.true_or]

def b6703 : Bucket := ([4654, 383, 1439], [[8, 6, 5, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs6703 : b6703.2.all (fun w => decide (numericShortKey w = b6703.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6703 : (mixedCheck b6703 || distinguishes numericPairs b6703) = true := by
  rw [show mixedCheck b6703 = true from (numericMixedCheck_eq b6703).symm.trans (by decide +kernel : numericMixedCheck b6703 = true), Bool.true_or]

private theorem pass6703 : (mixedCheck b6703 || distinguishes numericPairs b6703 || distinguishes (singletonReturnSignature [32]) b6703) = true := by
  rw [baseline6703, Bool.true_or]

def b6704 : Bucket := ([4655, 366, 1325], [[8, 5, 4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs6704 : b6704.2.all (fun w => decide (numericShortKey w = b6704.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6704 : (mixedCheck b6704 || distinguishes numericPairs b6704) = true := by
  rw [show mixedCheck b6704 = true from (numericMixedCheck_eq b6704).symm.trans (by decide +kernel : numericMixedCheck b6704 = true), Bool.true_or]

private theorem pass6704 : (mixedCheck b6704 || distinguishes numericPairs b6704 || distinguishes (singletonReturnSignature [32]) b6704) = true := by
  rw [baseline6704, Bool.true_or]

def b6705 : Bucket := ([4655, 388, 1499], [[9, 4, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs6705 : b6705.2.all (fun w => decide (numericShortKey w = b6705.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6705 : (mixedCheck b6705 || distinguishes numericPairs b6705) = true := by
  rw [show mixedCheck b6705 = true from (numericMixedCheck_eq b6705).symm.trans (by decide +kernel : numericMixedCheck b6705 = true), Bool.true_or]

private theorem pass6705 : (mixedCheck b6705 || distinguishes numericPairs b6705 || distinguishes (singletonReturnSignature [32]) b6705) = true := by
  rw [baseline6705, Bool.true_or]

def b6706 : Bucket := ([4655, 394, 1481], [[9, 9, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6706 : b6706.2.all (fun w => decide (numericShortKey w = b6706.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6706 : (mixedCheck b6706 || distinguishes numericPairs b6706) = true := by
  rw [show mixedCheck b6706 = true from (numericMixedCheck_eq b6706).symm.trans (by decide +kernel : numericMixedCheck b6706 = true), Bool.true_or]

private theorem pass6706 : (mixedCheck b6706 || distinguishes numericPairs b6706 || distinguishes (singletonReturnSignature [32]) b6706) = true := by
  rw [baseline6706, Bool.true_or]

def b6707 : Bucket := ([4657, 389, 1469], [[9, 5, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6707 : b6707.2.all (fun w => decide (numericShortKey w = b6707.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6707 : (mixedCheck b6707 || distinguishes numericPairs b6707) = true := by
  rw [show mixedCheck b6707 = true from (numericMixedCheck_eq b6707).symm.trans (by decide +kernel : numericMixedCheck b6707 = true), Bool.true_or]

private theorem pass6707 : (mixedCheck b6707 || distinguishes numericPairs b6707 || distinguishes (singletonReturnSignature [32]) b6707) = true := by
  rw [baseline6707, Bool.true_or]

def b6708 : Bucket := ([4657, 400, 1550], [[11, 4, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6708 : b6708.2.all (fun w => decide (numericShortKey w = b6708.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6708 : (mixedCheck b6708 || distinguishes numericPairs b6708) = true := by
  rw [show mixedCheck b6708 = true from (numericMixedCheck_eq b6708).symm.trans (by decide +kernel : numericMixedCheck b6708 = true), Bool.true_or]

private theorem pass6708 : (mixedCheck b6708 || distinguishes numericPairs b6708 || distinguishes (singletonReturnSignature [32]) b6708) = true := by
  rw [baseline6708, Bool.true_or]

def b6709 : Bucket := ([4658, 380, 1376], [[7, 6, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6709 : b6709.2.all (fun w => decide (numericShortKey w = b6709.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6709 : (mixedCheck b6709 || distinguishes numericPairs b6709) = true := by
  rw [show mixedCheck b6709 = true from (numericMixedCheck_eq b6709).symm.trans (by decide +kernel : numericMixedCheck b6709 = true), Bool.true_or]

private theorem pass6709 : (mixedCheck b6709 || distinguishes numericPairs b6709 || distinguishes (singletonReturnSignature [32]) b6709) = true := by
  rw [baseline6709, Bool.true_or]

def b6710 : Bucket := ([4658, 392, 1492], [[9, 7, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs6710 : b6710.2.all (fun w => decide (numericShortKey w = b6710.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6710 : (mixedCheck b6710 || distinguishes numericPairs b6710) = true := by
  rw [show mixedCheck b6710 = true from (numericMixedCheck_eq b6710).symm.trans (by decide +kernel : numericMixedCheck b6710 = true), Bool.true_or]

private theorem pass6710 : (mixedCheck b6710 || distinguishes numericPairs b6710 || distinguishes (singletonReturnSignature [32]) b6710) = true := by
  rw [baseline6710, Bool.true_or]

def b6711 : Bucket := ([4659, 376, 1382], [[8, 6, 6, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6711 : b6711.2.all (fun w => decide (numericShortKey w = b6711.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6711 : (mixedCheck b6711 || distinguishes numericPairs b6711) = true := by
  rw [show mixedCheck b6711 = true from (numericMixedCheck_eq b6711).symm.trans (by decide +kernel : numericMixedCheck b6711 = true), Bool.true_or]

private theorem pass6711 : (mixedCheck b6711 || distinguishes numericPairs b6711 || distinguishes (singletonReturnSignature [32]) b6711) = true := by
  rw [baseline6711, Bool.true_or]

def b6712 : Bucket := ([4659, 388, 1399], [[8, 7, 6, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6712 : b6712.2.all (fun w => decide (numericShortKey w = b6712.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6712 : (mixedCheck b6712 || distinguishes numericPairs b6712) = true := by
  rw [show mixedCheck b6712 = true from (numericMixedCheck_eq b6712).symm.trans (by decide +kernel : numericMixedCheck b6712 = true), Bool.true_or]

private theorem pass6712 : (mixedCheck b6712 || distinguishes numericPairs b6712 || distinguishes (singletonReturnSignature [32]) b6712) = true := by
  rw [baseline6712, Bool.true_or]

def b6713 : Bucket := ([4660, 358, 1278], [[9, 5, 5, 5, 3, 3, 3, 3, 1], [9, 8, 8, 4, 4, 1, 1, 1, 1]])

private theorem hs6713 : b6713.2.all (fun w => decide (numericShortKey w = b6713.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6713 : (mixedCheck b6713 || distinguishes numericPairs b6713) = true := by
  rw [show mixedCheck b6713 = true from (numericMixedCheck_eq b6713).symm.trans (by decide +kernel : numericMixedCheck b6713 = true), Bool.true_or]

private theorem pass6713 : (mixedCheck b6713 || distinguishes numericPairs b6713 || distinguishes (singletonReturnSignature [32]) b6713) = true := by
  rw [baseline6713, Bool.true_or]

def b6714 : Bucket := ([4660, 385, 1421], [[9, 9, 5, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs6714 : b6714.2.all (fun w => decide (numericShortKey w = b6714.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6714 : (mixedCheck b6714 || distinguishes numericPairs b6714) = true := by
  rw [show mixedCheck b6714 = true from (numericMixedCheck_eq b6714).symm.trans (by decide +kernel : numericMixedCheck b6714 = true), Bool.true_or]

private theorem pass6714 : (mixedCheck b6714 || distinguishes numericPairs b6714 || distinguishes (singletonReturnSignature [32]) b6714) = true := by
  rw [baseline6714, Bool.true_or]

def b6715 : Bucket := ([4661, 350, 1215], [[8, 6, 6, 5, 4, 3, 3, 2], [8, 8, 7, 5, 4, 3, 1, 1]])

private theorem hs6715 : b6715.2.all (fun w => decide (numericShortKey w = b6715.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6715 : (mixedCheck b6715 || distinguishes numericPairs b6715) = true := by
  rw [show mixedCheck b6715 = true from (numericMixedCheck_eq b6715).symm.trans (by decide +kernel : numericMixedCheck b6715 = true), Bool.true_or]

private theorem pass6715 : (mixedCheck b6715 || distinguishes numericPairs b6715 || distinguishes (singletonReturnSignature [32]) b6715) = true := by
  rw [baseline6715, Bool.true_or]

def b6716 : Bucket := ([4661, 370, 1346], [[6, 6, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs6716 : b6716.2.all (fun w => decide (numericShortKey w = b6716.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6716 : (mixedCheck b6716 || distinguishes numericPairs b6716) = true := by
  rw [show mixedCheck b6716 = true from (numericMixedCheck_eq b6716).symm.trans (by decide +kernel : numericMixedCheck b6716 = true), Bool.true_or]

private theorem pass6716 : (mixedCheck b6716 || distinguishes numericPairs b6716 || distinguishes (singletonReturnSignature [32]) b6716) = true := by
  rw [baseline6716, Bool.true_or]

def b6717 : Bucket := ([4662, 354, 1270], [[9, 5, 5, 5, 4, 4, 3, 1, 1], [9, 7, 7, 6, 4, 1, 1, 1, 1]])

private theorem hs6717 : b6717.2.all (fun w => decide (numericShortKey w = b6717.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6717 : (mixedCheck b6717 || distinguishes numericPairs b6717) = true := by
  rw [show mixedCheck b6717 = true from (numericMixedCheck_eq b6717).symm.trans (by decide +kernel : numericMixedCheck b6717 = true), Bool.true_or]

private theorem pass6717 : (mixedCheck b6717 || distinguishes numericPairs b6717 || distinguishes (singletonReturnSignature [32]) b6717) = true := by
  rw [baseline6717, Bool.true_or]

def b6718 : Bucket := ([4662, 367, 1301], [[8, 6, 6, 5, 2, 2, 2, 2, 2, 2]])

private theorem hs6718 : b6718.2.all (fun w => decide (numericShortKey w = b6718.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6718 : (mixedCheck b6718 || distinguishes numericPairs b6718) = true := by
  rw [show mixedCheck b6718 = true from (numericMixedCheck_eq b6718).symm.trans (by decide +kernel : numericMixedCheck b6718 = true), Bool.true_or]

private theorem pass6718 : (mixedCheck b6718 || distinguishes numericPairs b6718 || distinguishes (singletonReturnSignature [32]) b6718) = true := by
  rw [baseline6718, Bool.true_or]

def b6719 : Bucket := ([4662, 372, 1393], [[9, 4, 4, 3, 3, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs6719 : b6719.2.all (fun w => decide (numericShortKey w = b6719.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6719 : (mixedCheck b6719 || distinguishes numericPairs b6719) = true := by
  rw [show mixedCheck b6719 = true from (numericMixedCheck_eq b6719).symm.trans (by decide +kernel : numericMixedCheck b6719 = true), Bool.true_or]

private theorem pass6719 : (mixedCheck b6719 || distinguishes numericPairs b6719 || distinguishes (singletonReturnSignature [32]) b6719) = true := by
  rw [baseline6719, Bool.true_or]

def b6720 : Bucket := ([4662, 388, 1464], [[8, 6, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6720 : b6720.2.all (fun w => decide (numericShortKey w = b6720.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6720 : (mixedCheck b6720 || distinguishes numericPairs b6720) = true := by
  rw [show mixedCheck b6720 = true from (numericMixedCheck_eq b6720).symm.trans (by decide +kernel : numericMixedCheck b6720 = true), Bool.true_or]

private theorem pass6720 : (mixedCheck b6720 || distinguishes numericPairs b6720 || distinguishes (singletonReturnSignature [32]) b6720) = true := by
  rw [baseline6720, Bool.true_or]

def b6721 : Bucket := ([4663, 397, 1497], [[10, 9, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6721 : b6721.2.all (fun w => decide (numericShortKey w = b6721.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6721 : (mixedCheck b6721 || distinguishes numericPairs b6721) = true := by
  rw [show mixedCheck b6721 = true from (numericMixedCheck_eq b6721).symm.trans (by decide +kernel : numericMixedCheck b6721 = true), Bool.true_or]

private theorem pass6721 : (mixedCheck b6721 || distinguishes numericPairs b6721 || distinguishes (singletonReturnSignature [32]) b6721) = true := by
  rw [baseline6721, Bool.true_or]

def b6722 : Bucket := ([4663, 403, 1555], [[12, 5, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6722 : b6722.2.all (fun w => decide (numericShortKey w = b6722.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6722 : (mixedCheck b6722 || distinguishes numericPairs b6722) = true := by
  rw [show mixedCheck b6722 = true from (numericMixedCheck_eq b6722).symm.trans (by decide +kernel : numericMixedCheck b6722 = true), Bool.true_or]

private theorem pass6722 : (mixedCheck b6722 || distinguishes numericPairs b6722 || distinguishes (singletonReturnSignature [32]) b6722) = true := by
  rw [baseline6722, Bool.true_or]

def b6723 : Bucket := ([4664, 402, 1562], [[12, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6723 : b6723.2.all (fun w => decide (numericShortKey w = b6723.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6723 : (mixedCheck b6723 || distinguishes numericPairs b6723) = true := by
  rw [show mixedCheck b6723 = true from (numericMixedCheck_eq b6723).symm.trans (by decide +kernel : numericMixedCheck b6723 = true), Bool.true_or]

private theorem pass6723 : (mixedCheck b6723 || distinguishes numericPairs b6723 || distinguishes (singletonReturnSignature [32]) b6723) = true := by
  rw [baseline6723, Bool.true_or]

def b6724 : Bucket := ([4665, 370, 1332], [[7, 7, 7, 4, 4, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs6724 : b6724.2.all (fun w => decide (numericShortKey w = b6724.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6724 : (mixedCheck b6724 || distinguishes numericPairs b6724) = true := by
  rw [show mixedCheck b6724 = true from (numericMixedCheck_eq b6724).symm.trans (by decide +kernel : numericMixedCheck b6724 = true), Bool.true_or]

private theorem pass6724 : (mixedCheck b6724 || distinguishes numericPairs b6724 || distinguishes (singletonReturnSignature [32]) b6724) = true := by
  rw [baseline6724, Bool.true_or]

def b6725 : Bucket := ([4665, 378, 1386], [[7, 5, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6725 : b6725.2.all (fun w => decide (numericShortKey w = b6725.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6725 : (mixedCheck b6725 || distinguishes numericPairs b6725) = true := by
  rw [show mixedCheck b6725 = true from (numericMixedCheck_eq b6725).symm.trans (by decide +kernel : numericMixedCheck b6725 = true), Bool.true_or]

private theorem pass6725 : (mixedCheck b6725 || distinguishes numericPairs b6725 || distinguishes (singletonReturnSignature [32]) b6725) = true := by
  rw [baseline6725, Bool.true_or]

def b6726 : Bucket := ([4666, 406, 1558], [[13, 7, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6726 : b6726.2.all (fun w => decide (numericShortKey w = b6726.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6726 : (mixedCheck b6726 || distinguishes numericPairs b6726) = true := by
  rw [show mixedCheck b6726 = true from (numericMixedCheck_eq b6726).symm.trans (by decide +kernel : numericMixedCheck b6726 = true), Bool.true_or]

private theorem pass6726 : (mixedCheck b6726 || distinguishes numericPairs b6726 || distinguishes (singletonReturnSignature [32]) b6726) = true := by
  rw [baseline6726, Bool.true_or]

def b6727 : Bucket := ([4667, 358, 1274], [[7, 5, 5, 5, 5, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs6727 : b6727.2.all (fun w => decide (numericShortKey w = b6727.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6727 : (mixedCheck b6727 || distinguishes numericPairs b6727) = true := by
  rw [show mixedCheck b6727 = true from (numericMixedCheck_eq b6727).symm.trans (by decide +kernel : numericMixedCheck b6727 = true), Bool.true_or]

private theorem pass6727 : (mixedCheck b6727 || distinguishes numericPairs b6727 || distinguishes (singletonReturnSignature [32]) b6727) = true := by
  rw [baseline6727, Bool.true_or]

def b6728 : Bucket := ([4667, 373, 1349], [[6, 6, 5, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs6728 : b6728.2.all (fun w => decide (numericShortKey w = b6728.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6728 : (mixedCheck b6728 || distinguishes numericPairs b6728) = true := by
  rw [show mixedCheck b6728 = true from (numericMixedCheck_eq b6728).symm.trans (by decide +kernel : numericMixedCheck b6728 = true), Bool.true_or]

private theorem pass6728 : (mixedCheck b6728 || distinguishes numericPairs b6728 || distinguishes (singletonReturnSignature [32]) b6728) = true := by
  rw [baseline6728, Bool.true_or]

def b6729 : Bucket := ([4667, 384, 1470], [[9, 4, 4, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs6729 : b6729.2.all (fun w => decide (numericShortKey w = b6729.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6729 : (mixedCheck b6729 || distinguishes numericPairs b6729) = true := by
  rw [show mixedCheck b6729 = true from (numericMixedCheck_eq b6729).symm.trans (by decide +kernel : numericMixedCheck b6729 = true), Bool.true_or]

private theorem pass6729 : (mixedCheck b6729 || distinguishes numericPairs b6729 || distinguishes (singletonReturnSignature [32]) b6729) = true := by
  rw [baseline6729, Bool.true_or]

def b6730 : Bucket := ([4667, 392, 1504], [[11, 5, 5, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs6730 : b6730.2.all (fun w => decide (numericShortKey w = b6730.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6730 : (mixedCheck b6730 || distinguishes numericPairs b6730) = true := by
  rw [show mixedCheck b6730 = true from (numericMixedCheck_eq b6730).symm.trans (by decide +kernel : numericMixedCheck b6730 = true), Bool.true_or]

private theorem pass6730 : (mixedCheck b6730 || distinguishes numericPairs b6730 || distinguishes (singletonReturnSignature [32]) b6730) = true := by
  rw [baseline6730, Bool.true_or]

def b6731 : Bucket := ([4667, 393, 1497], [[12, 4, 4, 3, 2, 2, 2, 2, 2, 2, 1, 1], [12, 10, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6731 : b6731.2.all (fun w => decide (numericShortKey w = b6731.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6731 : (mixedCheck b6731 || distinguishes numericPairs b6731) = true := by
  rw [show mixedCheck b6731 = true from (numericMixedCheck_eq b6731).symm.trans (by decide +kernel : numericMixedCheck b6731 = true), Bool.true_or]

private theorem pass6731 : (mixedCheck b6731 || distinguishes numericPairs b6731 || distinguishes (singletonReturnSignature [32]) b6731) = true := by
  rw [baseline6731, Bool.true_or]

def b6732 : Bucket := ([4667, 393, 1519], [[10, 4, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6732 : b6732.2.all (fun w => decide (numericShortKey w = b6732.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6732 : (mixedCheck b6732 || distinguishes numericPairs b6732) = true := by
  rw [show mixedCheck b6732 = true from (numericMixedCheck_eq b6732).symm.trans (by decide +kernel : numericMixedCheck b6732 = true), Bool.true_or]

private theorem pass6732 : (mixedCheck b6732 || distinguishes numericPairs b6732 || distinguishes (singletonReturnSignature [32]) b6732) = true := by
  rw [baseline6732, Bool.true_or]

def b6733 : Bucket := ([4669, 373, 1319], [[8, 8, 6, 3, 2, 2, 2, 2, 2, 2]])

private theorem hs6733 : b6733.2.all (fun w => decide (numericShortKey w = b6733.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6733 : (mixedCheck b6733 || distinguishes numericPairs b6733) = true := by
  rw [show mixedCheck b6733 = true from (numericMixedCheck_eq b6733).symm.trans (by decide +kernel : numericMixedCheck b6733 = true), Bool.true_or]

private theorem pass6733 : (mixedCheck b6733 || distinguishes numericPairs b6733 || distinguishes (singletonReturnSignature [32]) b6733) = true := by
  rw [baseline6733, Bool.true_or]

def b6734 : Bucket := ([4669, 391, 1511], [[10, 4, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6734 : b6734.2.all (fun w => decide (numericShortKey w = b6734.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6734 : (mixedCheck b6734 || distinguishes numericPairs b6734) = true := by
  rw [show mixedCheck b6734 = true from (numericMixedCheck_eq b6734).symm.trans (by decide +kernel : numericMixedCheck b6734 = true), Bool.true_or]

private theorem pass6734 : (mixedCheck b6734 || distinguishes numericPairs b6734 || distinguishes (singletonReturnSignature [32]) b6734) = true := by
  rw [baseline6734, Bool.true_or]

def b6735 : Bucket := ([4670, 370, 1314], [[7, 7, 7, 3, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs6735 : b6735.2.all (fun w => decide (numericShortKey w = b6735.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6735 : (mixedCheck b6735 || distinguishes numericPairs b6735) = true := by
  rw [show mixedCheck b6735 = true from (numericMixedCheck_eq b6735).symm.trans (by decide +kernel : numericMixedCheck b6735 = true), Bool.true_or]

private theorem pass6735 : (mixedCheck b6735 || distinguishes numericPairs b6735 || distinguishes (singletonReturnSignature [32]) b6735) = true := by
  rw [baseline6735, Bool.true_or]

def b6736 : Bucket := ([4670, 378, 1418], [[7, 6, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs6736 : b6736.2.all (fun w => decide (numericShortKey w = b6736.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6736 : (mixedCheck b6736 || distinguishes numericPairs b6736) = true := by
  rw [show mixedCheck b6736 = true from (numericMixedCheck_eq b6736).symm.trans (by decide +kernel : numericMixedCheck b6736 = true), Bool.true_or]

private theorem pass6736 : (mixedCheck b6736 || distinguishes numericPairs b6736 || distinguishes (singletonReturnSignature [32]) b6736) = true := by
  rw [baseline6736, Bool.true_or]

def b6737 : Bucket := ([4670, 383, 1379], [[7, 6, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6737 : b6737.2.all (fun w => decide (numericShortKey w = b6737.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6737 : (mixedCheck b6737 || distinguishes numericPairs b6737) = true := by
  rw [show mixedCheck b6737 = true from (numericMixedCheck_eq b6737).symm.trans (by decide +kernel : numericMixedCheck b6737 = true), Bool.true_or]

private theorem pass6737 : (mixedCheck b6737 || distinguishes numericPairs b6737 || distinguishes (singletonReturnSignature [32]) b6737) = true := by
  rw [baseline6737, Bool.true_or]

def b6738 : Bucket := ([4670, 388, 1436], [[9, 9, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs6738 : b6738.2.all (fun w => decide (numericShortKey w = b6738.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6738 : (mixedCheck b6738 || distinguishes numericPairs b6738) = true := by
  rw [show mixedCheck b6738 = true from (numericMixedCheck_eq b6738).symm.trans (by decide +kernel : numericMixedCheck b6738 = true), Bool.true_or]

private theorem pass6738 : (mixedCheck b6738 || distinguishes numericPairs b6738 || distinguishes (singletonReturnSignature [32]) b6738) = true := by
  rw [baseline6738, Bool.true_or]

def b6739 : Bucket := ([4670, 389, 1407], [[8, 7, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6739 : b6739.2.all (fun w => decide (numericShortKey w = b6739.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6739 : (mixedCheck b6739 || distinguishes numericPairs b6739) = true := by
  rw [show mixedCheck b6739 = true from (numericMixedCheck_eq b6739).symm.trans (by decide +kernel : numericMixedCheck b6739 = true), Bool.true_or]

private theorem pass6739 : (mixedCheck b6739 || distinguishes numericPairs b6739 || distinguishes (singletonReturnSignature [32]) b6739) = true := by
  rw [baseline6739, Bool.true_or]

def b6740 : Bucket := ([4671, 376, 1404], [[10, 5, 3, 3, 3, 3, 3, 2, 2, 2, 1]])

private theorem hs6740 : b6740.2.all (fun w => decide (numericShortKey w = b6740.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6740 : (mixedCheck b6740 || distinguishes numericPairs b6740) = true := by
  rw [show mixedCheck b6740 = true from (numericMixedCheck_eq b6740).symm.trans (by decide +kernel : numericMixedCheck b6740 = true), Bool.true_or]

private theorem pass6740 : (mixedCheck b6740 || distinguishes numericPairs b6740 || distinguishes (singletonReturnSignature [32]) b6740) = true := by
  rw [baseline6740, Bool.true_or]

def b6741 : Bucket := ([4671, 376, 1424], [[10, 4, 4, 4, 4, 3, 3, 2, 1, 1, 1]])

private theorem hs6741 : b6741.2.all (fun w => decide (numericShortKey w = b6741.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6741 : (mixedCheck b6741 || distinguishes numericPairs b6741) = true := by
  rw [show mixedCheck b6741 = true from (numericMixedCheck_eq b6741).symm.trans (by decide +kernel : numericMixedCheck b6741 = true), Bool.true_or]

private theorem pass6741 : (mixedCheck b6741 || distinguishes numericPairs b6741 || distinguishes (singletonReturnSignature [32]) b6741) = true := by
  rw [baseline6741, Bool.true_or]

def b6742 : Bucket := ([4671, 383, 1447], [[8, 4, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6742 : b6742.2.all (fun w => decide (numericShortKey w = b6742.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6742 : (mixedCheck b6742 || distinguishes numericPairs b6742) = true := by
  rw [show mixedCheck b6742 = true from (numericMixedCheck_eq b6742).symm.trans (by decide +kernel : numericMixedCheck b6742 = true), Bool.true_or]

private theorem pass6742 : (mixedCheck b6742 || distinguishes numericPairs b6742 || distinguishes (singletonReturnSignature [32]) b6742) = true := by
  rw [baseline6742, Bool.true_or]

def b6743 : Bucket := ([4671, 396, 1489], [[10, 5, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6743 : b6743.2.all (fun w => decide (numericShortKey w = b6743.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6743 : (mixedCheck b6743 || distinguishes numericPairs b6743) = true := by
  rw [show mixedCheck b6743 = true from (numericMixedCheck_eq b6743).symm.trans (by decide +kernel : numericMixedCheck b6743 = true), Bool.true_or]

private theorem pass6743 : (mixedCheck b6743 || distinguishes numericPairs b6743 || distinguishes (singletonReturnSignature [32]) b6743) = true := by
  rw [baseline6743, Bool.true_or]

def b6744 : Bucket := ([4672, 371, 1342], [[6, 6, 5, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6744 : b6744.2.all (fun w => decide (numericShortKey w = b6744.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6744 : (mixedCheck b6744 || distinguishes numericPairs b6744) = true := by
  rw [show mixedCheck b6744 = true from (numericMixedCheck_eq b6744).symm.trans (by decide +kernel : numericMixedCheck b6744 = true), Bool.true_or]

private theorem pass6744 : (mixedCheck b6744 || distinguishes numericPairs b6744 || distinguishes (singletonReturnSignature [32]) b6744) = true := by
  rw [baseline6744, Bool.true_or]

def b6745 : Bucket := ([4672, 389, 1445], [[9, 7, 7, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6745 : b6745.2.all (fun w => decide (numericShortKey w = b6745.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6745 : (mixedCheck b6745 || distinguishes numericPairs b6745) = true := by
  rw [show mixedCheck b6745 = true from (numericMixedCheck_eq b6745).symm.trans (by decide +kernel : numericMixedCheck b6745 = true), Bool.true_or]

private theorem pass6745 : (mixedCheck b6745 || distinguishes numericPairs b6745 || distinguishes (singletonReturnSignature [32]) b6745) = true := by
  rw [baseline6745, Bool.true_or]

def b6746 : Bucket := ([4674, 351, 1205], [[8, 7, 7, 4, 4, 3, 3, 1], [8, 7, 7, 5, 3, 3, 3, 1]])

private theorem hs6746 : b6746.2.all (fun w => decide (numericShortKey w = b6746.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6746 : (mixedCheck b6746 || distinguishes numericPairs b6746) = true := by
  rw [show mixedCheck b6746 = true from (numericMixedCheck_eq b6746).symm.trans (by decide +kernel : numericMixedCheck b6746 = true), Bool.true_or]

private theorem pass6746 : (mixedCheck b6746 || distinguishes numericPairs b6746 || distinguishes (singletonReturnSignature [32]) b6746) = true := by
  rw [baseline6746, Bool.true_or]

def b6747 : Bucket := ([4674, 351, 1219], [[8, 7, 6, 6, 4, 2, 2, 2], [8, 8, 5, 5, 4, 4, 2, 1]])

private theorem hs6747 : b6747.2.all (fun w => decide (numericShortKey w = b6747.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6747 : (mixedCheck b6747 || distinguishes numericPairs b6747) = true := by
  rw [show mixedCheck b6747 = true from (numericMixedCheck_eq b6747).symm.trans (by decide +kernel : numericMixedCheck b6747 = true), Bool.true_or]

private theorem pass6747 : (mixedCheck b6747 || distinguishes numericPairs b6747 || distinguishes (singletonReturnSignature [32]) b6747) = true := by
  rw [baseline6747, Bool.true_or]

def b6748 : Bucket := ([4674, 370, 1371], [[9, 6, 3, 3, 3, 3, 3, 3, 2, 1, 1]])

private theorem hs6748 : b6748.2.all (fun w => decide (numericShortKey w = b6748.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6748 : (mixedCheck b6748 || distinguishes numericPairs b6748) = true := by
  rw [show mixedCheck b6748 = true from (numericMixedCheck_eq b6748).symm.trans (by decide +kernel : numericMixedCheck b6748 = true), Bool.true_or]

private theorem pass6748 : (mixedCheck b6748 || distinguishes numericPairs b6748 || distinguishes (singletonReturnSignature [32]) b6748) = true := by
  rw [baseline6748, Bool.true_or]

def b6749 : Bucket := ([4674, 383, 1408], [[9, 8, 5, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs6749 : b6749.2.all (fun w => decide (numericShortKey w = b6749.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6749 : (mixedCheck b6749 || distinguishes numericPairs b6749) = true := by
  rw [show mixedCheck b6749 = true from (numericMixedCheck_eq b6749).symm.trans (by decide +kernel : numericMixedCheck b6749 = true), Bool.true_or]

private theorem pass6749 : (mixedCheck b6749 || distinguishes numericPairs b6749 || distinguishes (singletonReturnSignature [32]) b6749) = true := by
  rw [baseline6749, Bool.true_or]

def b6750 : Bucket := ([4674, 400, 1531], [[11, 5, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6750 : b6750.2.all (fun w => decide (numericShortKey w = b6750.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6750 : (mixedCheck b6750 || distinguishes numericPairs b6750) = true := by
  rw [show mixedCheck b6750 = true from (numericMixedCheck_eq b6750).symm.trans (by decide +kernel : numericMixedCheck b6750 = true), Bool.true_or]

private theorem pass6750 : (mixedCheck b6750 || distinguishes numericPairs b6750 || distinguishes (singletonReturnSignature [32]) b6750) = true := by
  rw [baseline6750, Bool.true_or]

def b6751 : Bucket := ([4675, 357, 1276], [[7, 5, 4, 3, 3, 3, 3, 2, 2, 2, 2, 1]])

private theorem hs6751 : b6751.2.all (fun w => decide (numericShortKey w = b6751.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6751 : (mixedCheck b6751 || distinguishes numericPairs b6751) = true := by
  rw [show mixedCheck b6751 = true from (numericMixedCheck_eq b6751).symm.trans (by decide +kernel : numericMixedCheck b6751 = true), Bool.true_or]

private theorem pass6751 : (mixedCheck b6751 || distinguishes numericPairs b6751 || distinguishes (singletonReturnSignature [32]) b6751) = true := by
  rw [baseline6751, Bool.true_or]

def b6752 : Bucket := ([4675, 393, 1515], [[9, 5, 5, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6752 : b6752.2.all (fun w => decide (numericShortKey w = b6752.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6752 : (mixedCheck b6752 || distinguishes numericPairs b6752) = true := by
  rw [show mixedCheck b6752 = true from (numericMixedCheck_eq b6752).symm.trans (by decide +kernel : numericMixedCheck b6752 = true), Bool.true_or]

private theorem pass6752 : (mixedCheck b6752 || distinguishes numericPairs b6752 || distinguishes (singletonReturnSignature [32]) b6752) = true := by
  rw [baseline6752, Bool.true_or]

def b6753 : Bucket := ([4676, 356, 1246], [[7, 7, 5, 5, 4, 3, 2, 2, 2]])

private theorem hs6753 : b6753.2.all (fun w => decide (numericShortKey w = b6753.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6753 : (mixedCheck b6753 || distinguishes numericPairs b6753) = true := by
  rw [show mixedCheck b6753 = true from (numericMixedCheck_eq b6753).symm.trans (by decide +kernel : numericMixedCheck b6753 = true), Bool.true_or]

private theorem pass6753 : (mixedCheck b6753 || distinguishes numericPairs b6753 || distinguishes (singletonReturnSignature [32]) b6753) = true := by
  rw [baseline6753, Bool.true_or]

def b6754 : Bucket := ([4676, 376, 1414], [[9, 4, 4, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs6754 : b6754.2.all (fun w => decide (numericShortKey w = b6754.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6754 : (mixedCheck b6754 || distinguishes numericPairs b6754) = true := by
  rw [show mixedCheck b6754 = true from (numericMixedCheck_eq b6754).symm.trans (by decide +kernel : numericMixedCheck b6754 = true), Bool.true_or]

private theorem pass6754 : (mixedCheck b6754 || distinguishes numericPairs b6754 || distinguishes (singletonReturnSignature [32]) b6754) = true := by
  rw [baseline6754, Bool.true_or]

def b6755 : Bucket := ([4677, 355, 1271], [[7, 5, 4, 3, 3, 3, 3, 3, 2, 2, 1, 1]])

private theorem hs6755 : b6755.2.all (fun w => decide (numericShortKey w = b6755.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6755 : (mixedCheck b6755 || distinguishes numericPairs b6755) = true := by
  rw [show mixedCheck b6755 = true from (numericMixedCheck_eq b6755).symm.trans (by decide +kernel : numericMixedCheck b6755 = true), Bool.true_or]

private theorem pass6755 : (mixedCheck b6755 || distinguishes numericPairs b6755 || distinguishes (singletonReturnSignature [32]) b6755) = true := by
  rw [baseline6755, Bool.true_or]

def b6756 : Bucket := ([4677, 404, 1569], [[13, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6756 : b6756.2.all (fun w => decide (numericShortKey w = b6756.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6756 : (mixedCheck b6756 || distinguishes numericPairs b6756) = true := by
  rw [show mixedCheck b6756 = true from (numericMixedCheck_eq b6756).symm.trans (by decide +kernel : numericMixedCheck b6756 = true), Bool.true_or]

private theorem pass6756 : (mixedCheck b6756 || distinguishes numericPairs b6756 || distinguishes (singletonReturnSignature [32]) b6756) = true := by
  rw [baseline6756, Bool.true_or]

def b6757 : Bucket := ([4678, 348, 1199], [[8, 7, 6, 4, 4, 4, 3, 1], [8, 7, 7, 6, 3, 3, 2, 1]])

private theorem hs6757 : b6757.2.all (fun w => decide (numericShortKey w = b6757.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6757 : (mixedCheck b6757 || distinguishes numericPairs b6757) = true := by
  rw [show mixedCheck b6757 = true from (numericMixedCheck_eq b6757).symm.trans (by decide +kernel : numericMixedCheck b6757 = true), Bool.true_or]

private theorem pass6757 : (mixedCheck b6757 || distinguishes numericPairs b6757 || distinguishes (singletonReturnSignature [32]) b6757) = true := by
  rw [baseline6757, Bool.true_or]

def b6758 : Bucket := ([4678, 387, 1466], [[10, 9, 6, 4, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6758 : b6758.2.all (fun w => decide (numericShortKey w = b6758.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6758 : (mixedCheck b6758 || distinguishes numericPairs b6758) = true := by
  rw [show mixedCheck b6758 = true from (numericMixedCheck_eq b6758).symm.trans (by decide +kernel : numericMixedCheck b6758 = true), Bool.true_or]

private theorem pass6758 : (mixedCheck b6758 || distinguishes numericPairs b6758 || distinguishes (singletonReturnSignature [32]) b6758) = true := by
  rw [baseline6758, Bool.true_or]

def b6759 : Bucket := ([4679, 373, 1389], [[9, 5, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs6759 : b6759.2.all (fun w => decide (numericShortKey w = b6759.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6759 : (mixedCheck b6759 || distinguishes numericPairs b6759) = true := by
  rw [show mixedCheck b6759 = true from (numericMixedCheck_eq b6759).symm.trans (by decide +kernel : numericMixedCheck b6759 = true), Bool.true_or]

private theorem pass6759 : (mixedCheck b6759 || distinguishes numericPairs b6759 || distinguishes (singletonReturnSignature [32]) b6759) = true := by
  rw [baseline6759, Bool.true_or]

def b6760 : Bucket := ([4679, 375, 1385], [[10, 7, 3, 3, 3, 3, 3, 3, 1, 1], [10, 8, 8, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs6760 : b6760.2.all (fun w => decide (numericShortKey w = b6760.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6760 : (mixedCheck b6760 || distinguishes numericPairs b6760) = true := by
  rw [show mixedCheck b6760 = true from (numericMixedCheck_eq b6760).symm.trans (by decide +kernel : numericMixedCheck b6760 = true), Bool.true_or]

private theorem pass6760 : (mixedCheck b6760 || distinguishes numericPairs b6760 || distinguishes (singletonReturnSignature [32]) b6760) = true := by
  rw [baseline6760, Bool.true_or]

def b6761 : Bucket := ([4679, 384, 1397], [[7, 7, 6, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6761 : b6761.2.all (fun w => decide (numericShortKey w = b6761.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6761 : (mixedCheck b6761 || distinguishes numericPairs b6761) = true := by
  rw [show mixedCheck b6761 = true from (numericMixedCheck_eq b6761).symm.trans (by decide +kernel : numericMixedCheck b6761 = true), Bool.true_or]

private theorem pass6761 : (mixedCheck b6761 || distinguishes numericPairs b6761 || distinguishes (singletonReturnSignature [32]) b6761) = true := by
  rw [baseline6761, Bool.true_or]

def b6762 : Bucket := ([4680, 364, 1306], [[6, 5, 4, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs6762 : b6762.2.all (fun w => decide (numericShortKey w = b6762.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6762 : (mixedCheck b6762 || distinguishes numericPairs b6762) = true := by
  rw [show mixedCheck b6762 = true from (numericMixedCheck_eq b6762).symm.trans (by decide +kernel : numericMixedCheck b6762 = true), Bool.true_or]

private theorem pass6762 : (mixedCheck b6762 || distinguishes numericPairs b6762 || distinguishes (singletonReturnSignature [32]) b6762) = true := by
  rw [baseline6762, Bool.true_or]

def b6763 : Bucket := ([4680, 386, 1477], [[9, 5, 4, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs6763 : b6763.2.all (fun w => decide (numericShortKey w = b6763.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6763 : (mixedCheck b6763 || distinguishes numericPairs b6763) = true := by
  rw [show mixedCheck b6763 = true from (numericMixedCheck_eq b6763).symm.trans (by decide +kernel : numericMixedCheck b6763 = true), Bool.true_or]

private theorem pass6763 : (mixedCheck b6763 || distinguishes numericPairs b6763 || distinguishes (singletonReturnSignature [32]) b6763) = true := by
  rw [baseline6763, Bool.true_or]

def b6764 : Bucket := ([4681, 358, 1249], [[7, 6, 5, 5, 4, 2, 2, 2, 2, 2]])

private theorem hs6764 : b6764.2.all (fun w => decide (numericShortKey w = b6764.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6764 : (mixedCheck b6764 || distinguishes numericPairs b6764) = true := by
  rw [show mixedCheck b6764 = true from (numericMixedCheck_eq b6764).symm.trans (by decide +kernel : numericMixedCheck b6764 = true), Bool.true_or]

private theorem pass6764 : (mixedCheck b6764 || distinguishes numericPairs b6764 || distinguishes (singletonReturnSignature [32]) b6764) = true := by
  rw [baseline6764, Bool.true_or]

def b6765 : Bucket := ([4683, 366, 1311], [[6, 6, 6, 4, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs6765 : b6765.2.all (fun w => decide (numericShortKey w = b6765.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6765 : (mixedCheck b6765 || distinguishes numericPairs b6765) = true := by
  rw [show mixedCheck b6765 = true from (numericMixedCheck_eq b6765).symm.trans (by decide +kernel : numericMixedCheck b6765 = true), Bool.true_or]

private theorem pass6765 : (mixedCheck b6765 || distinguishes numericPairs b6765 || distinguishes (singletonReturnSignature [32]) b6765) = true := by
  rw [baseline6765, Bool.true_or]

def b6766 : Bucket := ([4683, 378, 1384], [[9, 6, 6, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6766 : b6766.2.all (fun w => decide (numericShortKey w = b6766.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6766 : (mixedCheck b6766 || distinguishes numericPairs b6766) = true := by
  rw [show mixedCheck b6766 = true from (numericMixedCheck_eq b6766).symm.trans (by decide +kernel : numericMixedCheck b6766 = true), Bool.true_or]

private theorem pass6766 : (mixedCheck b6766 || distinguishes numericPairs b6766 || distinguishes (singletonReturnSignature [32]) b6766) = true := by
  rw [baseline6766, Bool.true_or]

def b6767 : Bucket := ([4683, 383, 1383], [[7, 6, 6, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6767 : b6767.2.all (fun w => decide (numericShortKey w = b6767.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6767 : (mixedCheck b6767 || distinguishes numericPairs b6767) = true := by
  rw [show mixedCheck b6767 = true from (numericMixedCheck_eq b6767).symm.trans (by decide +kernel : numericMixedCheck b6767 = true), Bool.true_or]

private theorem pass6767 : (mixedCheck b6767 || distinguishes numericPairs b6767 || distinguishes (singletonReturnSignature [32]) b6767) = true := by
  rw [baseline6767, Bool.true_or]

def b6768 : Bucket := ([4683, 389, 1493], [[11, 7, 7, 4, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6768 : b6768.2.all (fun w => decide (numericShortKey w = b6768.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6768 : (mixedCheck b6768 || distinguishes numericPairs b6768) = true := by
  rw [show mixedCheck b6768 = true from (numericMixedCheck_eq b6768).symm.trans (by decide +kernel : numericMixedCheck b6768 = true), Bool.true_or]

private theorem pass6768 : (mixedCheck b6768 || distinguishes numericPairs b6768 || distinguishes (singletonReturnSignature [32]) b6768) = true := by
  rw [baseline6768, Bool.true_or]

def b6769 : Bucket := ([4685, 358, 1254], [[7, 7, 6, 4, 4, 3, 2, 2, 2]])

private theorem hs6769 : b6769.2.all (fun w => decide (numericShortKey w = b6769.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6769 : (mixedCheck b6769 || distinguishes numericPairs b6769) = true := by
  rw [show mixedCheck b6769 = true from (numericMixedCheck_eq b6769).symm.trans (by decide +kernel : numericMixedCheck b6769 = true), Bool.true_or]

private theorem pass6769 : (mixedCheck b6769 || distinguishes numericPairs b6769 || distinguishes (singletonReturnSignature [32]) b6769) = true := by
  rw [baseline6769, Bool.true_or]

def b6770 : Bucket := ([4685, 382, 1379], [[8, 7, 7, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6770 : b6770.2.all (fun w => decide (numericShortKey w = b6770.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6770 : (mixedCheck b6770 || distinguishes numericPairs b6770) = true := by
  rw [show mixedCheck b6770 = true from (numericMixedCheck_eq b6770).symm.trans (by decide +kernel : numericMixedCheck b6770 = true), Bool.true_or]

private theorem pass6770 : (mixedCheck b6770 || distinguishes numericPairs b6770 || distinguishes (singletonReturnSignature [32]) b6770) = true := by
  rw [baseline6770, Bool.true_or]

def b6771 : Bucket := ([4686, 358, 1274], [[8, 6, 4, 3, 3, 3, 3, 3, 2, 2]])

private theorem hs6771 : b6771.2.all (fun w => decide (numericShortKey w = b6771.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6771 : (mixedCheck b6771 || distinguishes numericPairs b6771) = true := by
  rw [show mixedCheck b6771 = true from (numericMixedCheck_eq b6771).symm.trans (by decide +kernel : numericMixedCheck b6771 = true), Bool.true_or]

private theorem pass6771 : (mixedCheck b6771 || distinguishes numericPairs b6771 || distinguishes (singletonReturnSignature [32]) b6771) = true := by
  rw [baseline6771, Bool.true_or]

def b6772 : Bucket := ([4686, 382, 1405], [[10, 7, 3, 3, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs6772 : b6772.2.all (fun w => decide (numericShortKey w = b6772.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6772 : (mixedCheck b6772 || distinguishes numericPairs b6772) = true := by
  rw [show mixedCheck b6772 = true from (numericMixedCheck_eq b6772).symm.trans (by decide +kernel : numericMixedCheck b6772 = true), Bool.true_or]

private theorem pass6772 : (mixedCheck b6772 || distinguishes numericPairs b6772 || distinguishes (singletonReturnSignature [32]) b6772) = true := by
  rw [baseline6772, Bool.true_or]

def b6773 : Bucket := ([4686, 400, 1528], [[11, 6, 6, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6773 : b6773.2.all (fun w => decide (numericShortKey w = b6773.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6773 : (mixedCheck b6773 || distinguishes numericPairs b6773) = true := by
  rw [show mixedCheck b6773 = true from (numericMixedCheck_eq b6773).symm.trans (by decide +kernel : numericMixedCheck b6773 = true), Bool.true_or]

private theorem pass6773 : (mixedCheck b6773 || distinguishes numericPairs b6773 || distinguishes (singletonReturnSignature [32]) b6773) = true := by
  rw [baseline6773, Bool.true_or]

def b6774 : Bucket := ([4687, 402, 1558], [[11, 5, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6774 : b6774.2.all (fun w => decide (numericShortKey w = b6774.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6774 : (mixedCheck b6774 || distinguishes numericPairs b6774) = true := by
  rw [show mixedCheck b6774 = true from (numericMixedCheck_eq b6774).symm.trans (by decide +kernel : numericMixedCheck b6774 = true), Bool.true_or]

private theorem pass6774 : (mixedCheck b6774 || distinguishes numericPairs b6774 || distinguishes (singletonReturnSignature [32]) b6774) = true := by
  rw [baseline6774, Bool.true_or]

def b6775 : Bucket := ([4688, 395, 1490], [[10, 9, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs6775 : b6775.2.all (fun w => decide (numericShortKey w = b6775.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6775 : (mixedCheck b6775 || distinguishes numericPairs b6775) = true := by
  rw [show mixedCheck b6775 = true from (numericMixedCheck_eq b6775).symm.trans (by decide +kernel : numericMixedCheck b6775 = true), Bool.true_or]

private theorem pass6775 : (mixedCheck b6775 || distinguishes numericPairs b6775 || distinguishes (singletonReturnSignature [32]) b6775) = true := by
  rw [baseline6775, Bool.true_or]

def b6776 : Bucket := ([4689, 370, 1382], [[8, 5, 3, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs6776 : b6776.2.all (fun w => decide (numericShortKey w = b6776.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6776 : (mixedCheck b6776 || distinguishes numericPairs b6776) = true := by
  rw [show mixedCheck b6776 = true from (numericMixedCheck_eq b6776).symm.trans (by decide +kernel : numericMixedCheck b6776 = true), Bool.true_or]

private theorem pass6776 : (mixedCheck b6776 || distinguishes numericPairs b6776 || distinguishes (singletonReturnSignature [32]) b6776) = true := by
  rw [baseline6776, Bool.true_or]

def b6777 : Bucket := ([4689, 390, 1448], [[8, 7, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6777 : b6777.2.all (fun w => decide (numericShortKey w = b6777.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6777 : (mixedCheck b6777 || distinguishes numericPairs b6777) = true := by
  rw [show mixedCheck b6777 = true from (numericMixedCheck_eq b6777).symm.trans (by decide +kernel : numericMixedCheck b6777 = true), Bool.true_or]

private theorem pass6777 : (mixedCheck b6777 || distinguishes numericPairs b6777 || distinguishes (singletonReturnSignature [32]) b6777) = true := by
  rw [baseline6777, Bool.true_or]

def b6778 : Bucket := ([4689, 399, 1545], [[11, 5, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6778 : b6778.2.all (fun w => decide (numericShortKey w = b6778.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6778 : (mixedCheck b6778 || distinguishes numericPairs b6778) = true := by
  rw [show mixedCheck b6778 = true from (numericMixedCheck_eq b6778).symm.trans (by decide +kernel : numericMixedCheck b6778 = true), Bool.true_or]

private theorem pass6778 : (mixedCheck b6778 || distinguishes numericPairs b6778 || distinguishes (singletonReturnSignature [32]) b6778) = true := by
  rw [baseline6778, Bool.true_or]

def b6779 : Bucket := ([4690, 360, 1266], [[7, 7, 7, 4, 3, 3, 3, 1, 1, 1]])

private theorem hs6779 : b6779.2.all (fun w => decide (numericShortKey w = b6779.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6779 : (mixedCheck b6779 || distinguishes numericPairs b6779) = true := by
  rw [show mixedCheck b6779 = true from (numericMixedCheck_eq b6779).symm.trans (by decide +kernel : numericMixedCheck b6779 = true), Bool.true_or]

private theorem pass6779 : (mixedCheck b6779 || distinguishes numericPairs b6779 || distinguishes (singletonReturnSignature [32]) b6779) = true := by
  rw [baseline6779, Bool.true_or]

def b6780 : Bucket := ([4690, 386, 1478], [[11, 4, 4, 4, 4, 2, 2, 2, 2, 1, 1], [11, 9, 5, 5, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6780 : b6780.2.all (fun w => decide (numericShortKey w = b6780.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6780 : (mixedCheck b6780 || distinguishes numericPairs b6780) = true := by
  rw [show mixedCheck b6780 = true from (numericMixedCheck_eq b6780).symm.trans (by decide +kernel : numericMixedCheck b6780 = true), Bool.true_or]

private theorem pass6780 : (mixedCheck b6780 || distinguishes numericPairs b6780 || distinguishes (singletonReturnSignature [32]) b6780) = true := by
  rw [baseline6780, Bool.true_or]

def b6781 : Bucket := ([4691, 366, 1317], [[6, 5, 5, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs6781 : b6781.2.all (fun w => decide (numericShortKey w = b6781.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6781 : (mixedCheck b6781 || distinguishes numericPairs b6781) = true := by
  rw [show mixedCheck b6781 = true from (numericMixedCheck_eq b6781).symm.trans (by decide +kernel : numericMixedCheck b6781 = true), Bool.true_or]

private theorem pass6781 : (mixedCheck b6781 || distinguishes numericPairs b6781 || distinguishes (singletonReturnSignature [32]) b6781) = true := by
  rw [baseline6781, Bool.true_or]

def b6782 : Bucket := ([4691, 378, 1385], [[7, 6, 4, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6782 : b6782.2.all (fun w => decide (numericShortKey w = b6782.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6782 : (mixedCheck b6782 || distinguishes numericPairs b6782) = true := by
  rw [show mixedCheck b6782 = true from (numericMixedCheck_eq b6782).symm.trans (by decide +kernel : numericMixedCheck b6782 = true), Bool.true_or]

private theorem pass6782 : (mixedCheck b6782 || distinguishes numericPairs b6782 || distinguishes (singletonReturnSignature [32]) b6782) = true := by
  rw [baseline6782, Bool.true_or]

def b6783 : Bucket := ([4691, 390, 1501], [[10, 5, 5, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs6783 : b6783.2.all (fun w => decide (numericShortKey w = b6783.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6783 : (mixedCheck b6783 || distinguishes numericPairs b6783) = true := by
  rw [show mixedCheck b6783 = true from (numericMixedCheck_eq b6783).symm.trans (by decide +kernel : numericMixedCheck b6783 = true), Bool.true_or]

private theorem pass6783 : (mixedCheck b6783 || distinguishes numericPairs b6783 || distinguishes (singletonReturnSignature [32]) b6783) = true := by
  rw [baseline6783, Bool.true_or]

def chunk52 : List Bucket := [b6656, b6657, b6658, b6659, b6660, b6661, b6662, b6663, b6664, b6665, b6666, b6667, b6668, b6669, b6670, b6671, b6672, b6673, b6674, b6675, b6676, b6677, b6678, b6679, b6680, b6681, b6682, b6683, b6684, b6685, b6686, b6687, b6688, b6689, b6690, b6691, b6692, b6693, b6694, b6695, b6696, b6697, b6698, b6699, b6700, b6701, b6702, b6703, b6704, b6705, b6706, b6707, b6708, b6709, b6710, b6711, b6712, b6713, b6714, b6715, b6716, b6717, b6718, b6719, b6720, b6721, b6722, b6723, b6724, b6725, b6726, b6727, b6728, b6729, b6730, b6731, b6732, b6733, b6734, b6735, b6736, b6737, b6738, b6739, b6740, b6741, b6742, b6743, b6744, b6745, b6746, b6747, b6748, b6749, b6750, b6751, b6752, b6753, b6754, b6755, b6756, b6757, b6758, b6759, b6760, b6761, b6762, b6763, b6764, b6765, b6766, b6767, b6768, b6769, b6770, b6771, b6772, b6773, b6774, b6775, b6776, b6777, b6778, b6779, b6780, b6781, b6782, b6783]

theorem chunk52_checks : chunk52.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnSignature [32]) g) = true := by
  simp only [chunk52, List.all_cons, List.all_nil, Bool.true_and, pass6656, pass6657, pass6658, pass6659, pass6660, pass6661, pass6662, pass6663, pass6664, pass6665, pass6666, pass6667, pass6668, pass6669, pass6670, pass6671, pass6672, pass6673, pass6674, pass6675, pass6676, pass6677, pass6678, pass6679, pass6680, pass6681, pass6682, pass6683, pass6684, pass6685, pass6686, pass6687, pass6688, pass6689, pass6690, pass6691, pass6692, pass6693, pass6694, pass6695, pass6696, pass6697, pass6698, pass6699, pass6700, pass6701, pass6702, pass6703, pass6704, pass6705, pass6706, pass6707, pass6708, pass6709, pass6710, pass6711, pass6712, pass6713, pass6714, pass6715, pass6716, pass6717, pass6718, pass6719, pass6720, pass6721, pass6722, pass6723, pass6724, pass6725, pass6726, pass6727, pass6728, pass6729, pass6730, pass6731, pass6732, pass6733, pass6734, pass6735, pass6736, pass6737, pass6738, pass6739, pass6740, pass6741, pass6742, pass6743, pass6744, pass6745, pass6746, pass6747, pass6748, pass6749, pass6750, pass6751, pass6752, pass6753, pass6754, pass6755, pass6756, pass6757, pass6758, pass6759, pass6760, pass6761, pass6762, pass6763, pass6764, pass6765, pass6766, pass6767, pass6768, pass6769, pass6770, pass6771, pass6772, pass6773, pass6774, pass6775, pass6776, pass6777, pass6778, pass6779, pass6780, pass6781, pass6782, pass6783]

theorem chunk52_keys : chunk52.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk52, List.all_cons, List.all_nil, Bool.true_and, hs6656, hs6657, hs6658, hs6659, hs6660, hs6661, hs6662, hs6663, hs6664, hs6665, hs6666, hs6667, hs6668, hs6669, hs6670, hs6671, hs6672, hs6673, hs6674, hs6675, hs6676, hs6677, hs6678, hs6679, hs6680, hs6681, hs6682, hs6683, hs6684, hs6685, hs6686, hs6687, hs6688, hs6689, hs6690, hs6691, hs6692, hs6693, hs6694, hs6695, hs6696, hs6697, hs6698, hs6699, hs6700, hs6701, hs6702, hs6703, hs6704, hs6705, hs6706, hs6707, hs6708, hs6709, hs6710, hs6711, hs6712, hs6713, hs6714, hs6715, hs6716, hs6717, hs6718, hs6719, hs6720, hs6721, hs6722, hs6723, hs6724, hs6725, hs6726, hs6727, hs6728, hs6729, hs6730, hs6731, hs6732, hs6733, hs6734, hs6735, hs6736, hs6737, hs6738, hs6739, hs6740, hs6741, hs6742, hs6743, hs6744, hs6745, hs6746, hs6747, hs6748, hs6749, hs6750, hs6751, hs6752, hs6753, hs6754, hs6755, hs6756, hs6757, hs6758, hs6759, hs6760, hs6761, hs6762, hs6763, hs6764, hs6765, hs6766, hs6767, hs6768, hs6769, hs6770, hs6771, hs6772, hs6773, hs6774, hs6775, hs6776, hs6777, hs6778, hs6779, hs6780, hs6781, hs6782, hs6783]

end AllDiagrams.NumericCompact37
