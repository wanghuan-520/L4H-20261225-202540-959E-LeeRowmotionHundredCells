import ReturnFeature

import ListCornerPeriodComparison

import MemoKey

namespace AllDiagrams.NumericCompact37

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b6784 : Bucket := ([4691, 398, 1485], [[10, 8, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6784 : b6784.2.all (fun w => decide (numericShortKey w = b6784.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6784 : (mixedCheck b6784 || distinguishes numericPairs b6784) = true := by
  rw [show mixedCheck b6784 = true from (numericMixedCheck_eq b6784).symm.trans (by decide +kernel : numericMixedCheck b6784 = true), Bool.true_or]

private theorem pass6784 : (mixedCheck b6784 || distinguishes numericPairs b6784 || distinguishes (singletonReturnSignature [32]) b6784) = true := by
  rw [baseline6784, Bool.true_or]

def b6785 : Bucket := ([4692, 374, 1388], [[9, 7, 3, 3, 3, 3, 3, 3, 1, 1, 1]])

private theorem hs6785 : b6785.2.all (fun w => decide (numericShortKey w = b6785.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6785 : (mixedCheck b6785 || distinguishes numericPairs b6785) = true := by
  rw [show mixedCheck b6785 = true from (numericMixedCheck_eq b6785).symm.trans (by decide +kernel : numericMixedCheck b6785 = true), Bool.true_or]

private theorem pass6785 : (mixedCheck b6785 || distinguishes numericPairs b6785 || distinguishes (singletonReturnSignature [32]) b6785) = true := by
  rw [baseline6785, Bool.true_or]

def b6786 : Bucket := ([4693, 355, 1239], [[7, 7, 6, 5, 3, 3, 3, 2, 1]])

private theorem hs6786 : b6786.2.all (fun w => decide (numericShortKey w = b6786.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6786 : (mixedCheck b6786 || distinguishes numericPairs b6786) = true := by
  rw [show mixedCheck b6786 = true from (numericMixedCheck_eq b6786).symm.trans (by decide +kernel : numericMixedCheck b6786 = true), Bool.true_or]

private theorem pass6786 : (mixedCheck b6786 || distinguishes numericPairs b6786 || distinguishes (singletonReturnSignature [32]) b6786) = true := by
  rw [baseline6786, Bool.true_or]

def b6787 : Bucket := ([4693, 357, 1251], [[8, 8, 8, 4, 3, 3, 1, 1, 1]])

private theorem hs6787 : b6787.2.all (fun w => decide (numericShortKey w = b6787.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6787 : (mixedCheck b6787 || distinguishes numericPairs b6787) = true := by
  rw [show mixedCheck b6787 = true from (numericMixedCheck_eq b6787).symm.trans (by decide +kernel : numericMixedCheck b6787 = true), Bool.true_or]

private theorem pass6787 : (mixedCheck b6787 || distinguishes numericPairs b6787 || distinguishes (singletonReturnSignature [32]) b6787) = true := by
  rw [baseline6787, Bool.true_or]

def b6788 : Bucket := ([4693, 366, 1328], [[6, 6, 4, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs6788 : b6788.2.all (fun w => decide (numericShortKey w = b6788.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6788 : (mixedCheck b6788 || distinguishes numericPairs b6788) = true := by
  rw [show mixedCheck b6788 = true from (numericMixedCheck_eq b6788).symm.trans (by decide +kernel : numericMixedCheck b6788 = true), Bool.true_or]

private theorem pass6788 : (mixedCheck b6788 || distinguishes numericPairs b6788 || distinguishes (singletonReturnSignature [32]) b6788) = true := by
  rw [baseline6788, Bool.true_or]

def b6789 : Bucket := ([4693, 375, 1372], [[7, 5, 4, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6789 : b6789.2.all (fun w => decide (numericShortKey w = b6789.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6789 : (mixedCheck b6789 || distinguishes numericPairs b6789) = true := by
  rw [show mixedCheck b6789 = true from (numericMixedCheck_eq b6789).symm.trans (by decide +kernel : numericMixedCheck b6789 = true), Bool.true_or]

private theorem pass6789 : (mixedCheck b6789 || distinguishes numericPairs b6789 || distinguishes (singletonReturnSignature [32]) b6789) = true := by
  rw [baseline6789, Bool.true_or]

def b6790 : Bucket := ([4695, 351, 1243], [[7, 5, 4, 4, 4, 4, 3, 2, 2, 1, 1]])

private theorem hs6790 : b6790.2.all (fun w => decide (numericShortKey w = b6790.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6790 : (mixedCheck b6790 || distinguishes numericPairs b6790) = true := by
  rw [show mixedCheck b6790 = true from (numericMixedCheck_eq b6790).symm.trans (by decide +kernel : numericMixedCheck b6790 = true), Bool.true_or]

private theorem pass6790 : (mixedCheck b6790 || distinguishes numericPairs b6790 || distinguishes (singletonReturnSignature [32]) b6790) = true := by
  rw [baseline6790, Bool.true_or]

def b6791 : Bucket := ([4695, 359, 1277], [[8, 7, 4, 4, 4, 4, 2, 2, 2]])

private theorem hs6791 : b6791.2.all (fun w => decide (numericShortKey w = b6791.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6791 : (mixedCheck b6791 || distinguishes numericPairs b6791) = true := by
  rw [show mixedCheck b6791 = true from (numericMixedCheck_eq b6791).symm.trans (by decide +kernel : numericMixedCheck b6791 = true), Bool.true_or]

private theorem pass6791 : (mixedCheck b6791 || distinguishes numericPairs b6791 || distinguishes (singletonReturnSignature [32]) b6791) = true := by
  rw [baseline6791, Bool.true_or]

def b6792 : Bucket := ([4695, 385, 1439], [[11, 5, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs6792 : b6792.2.all (fun w => decide (numericShortKey w = b6792.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6792 : (mixedCheck b6792 || distinguishes numericPairs b6792) = true := by
  rw [show mixedCheck b6792 = true from (numericMixedCheck_eq b6792).symm.trans (by decide +kernel : numericMixedCheck b6792 = true), Bool.true_or]

private theorem pass6792 : (mixedCheck b6792 || distinguishes numericPairs b6792 || distinguishes (singletonReturnSignature [32]) b6792) = true := by
  rw [baseline6792, Bool.true_or]

def b6793 : Bucket := ([4695, 391, 1477], [[8, 8, 5, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs6793 : b6793.2.all (fun w => decide (numericShortKey w = b6793.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6793 : (mixedCheck b6793 || distinguishes numericPairs b6793) = true := by
  rw [show mixedCheck b6793 = true from (numericMixedCheck_eq b6793).symm.trans (by decide +kernel : numericMixedCheck b6793 = true), Bool.true_or]

private theorem pass6793 : (mixedCheck b6793 || distinguishes numericPairs b6793 || distinguishes (singletonReturnSignature [32]) b6793) = true := by
  rw [baseline6793, Bool.true_or]

def b6794 : Bucket := ([4695, 391, 1499], [[9, 5, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6794 : b6794.2.all (fun w => decide (numericShortKey w = b6794.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6794 : (mixedCheck b6794 || distinguishes numericPairs b6794) = true := by
  rw [show mixedCheck b6794 = true from (numericMixedCheck_eq b6794).symm.trans (by decide +kernel : numericMixedCheck b6794 = true), Bool.true_or]

private theorem pass6794 : (mixedCheck b6794 || distinguishes numericPairs b6794 || distinguishes (singletonReturnSignature [32]) b6794) = true := by
  rw [baseline6794, Bool.true_or]

def b6795 : Bucket := ([4696, 386, 1417], [[7, 7, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6795 : b6795.2.all (fun w => decide (numericShortKey w = b6795.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6795 : (mixedCheck b6795 || distinguishes numericPairs b6795) = true := by
  rw [show mixedCheck b6795 = true from (numericMixedCheck_eq b6795).symm.trans (by decide +kernel : numericMixedCheck b6795 = true), Bool.true_or]

private theorem pass6795 : (mixedCheck b6795 || distinguishes numericPairs b6795 || distinguishes (singletonReturnSignature [32]) b6795) = true := by
  rw [baseline6795, Bool.true_or]

def b6796 : Bucket := ([4696, 397, 1521], [[10, 6, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6796 : b6796.2.all (fun w => decide (numericShortKey w = b6796.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6796 : (mixedCheck b6796 || distinguishes numericPairs b6796) = true := by
  rw [show mixedCheck b6796 = true from (numericMixedCheck_eq b6796).symm.trans (by decide +kernel : numericMixedCheck b6796 = true), Bool.true_or]

private theorem pass6796 : (mixedCheck b6796 || distinguishes numericPairs b6796 || distinguishes (singletonReturnSignature [32]) b6796) = true := by
  rw [baseline6796, Bool.true_or]

def b6797 : Bucket := ([4697, 380, 1400], [[8, 6, 5, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6797 : b6797.2.all (fun w => decide (numericShortKey w = b6797.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6797 : (mixedCheck b6797 || distinguishes numericPairs b6797) = true := by
  rw [show mixedCheck b6797 = true from (numericMixedCheck_eq b6797).symm.trans (by decide +kernel : numericMixedCheck b6797 = true), Bool.true_or]

private theorem pass6797 : (mixedCheck b6797 || distinguishes numericPairs b6797 || distinguishes (singletonReturnSignature [32]) b6797) = true := by
  rw [baseline6797, Bool.true_or]

def b6798 : Bucket := ([4698, 361, 1283], [[8, 8, 4, 4, 4, 4, 2, 2, 1]])

private theorem hs6798 : b6798.2.all (fun w => decide (numericShortKey w = b6798.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6798 : (mixedCheck b6798 || distinguishes numericPairs b6798) = true := by
  rw [show mixedCheck b6798 = true from (numericMixedCheck_eq b6798).symm.trans (by decide +kernel : numericMixedCheck b6798 = true), Bool.true_or]

private theorem pass6798 : (mixedCheck b6798 || distinguishes numericPairs b6798 || distinguishes (singletonReturnSignature [32]) b6798) = true := by
  rw [baseline6798, Bool.true_or]

def b6799 : Bucket := ([4698, 364, 1298], [[8, 8, 7, 5, 2, 2, 2, 2, 1]])

private theorem hs6799 : b6799.2.all (fun w => decide (numericShortKey w = b6799.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6799 : (mixedCheck b6799 || distinguishes numericPairs b6799) = true := by
  rw [show mixedCheck b6799 = true from (numericMixedCheck_eq b6799).symm.trans (by decide +kernel : numericMixedCheck b6799 = true), Bool.true_or]

private theorem pass6799 : (mixedCheck b6799 || distinguishes numericPairs b6799 || distinguishes (singletonReturnSignature [32]) b6799) = true := by
  rw [baseline6799, Bool.true_or]

def b6800 : Bucket := ([4698, 373, 1396], [[8, 5, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs6800 : b6800.2.all (fun w => decide (numericShortKey w = b6800.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6800 : (mixedCheck b6800 || distinguishes numericPairs b6800) = true := by
  rw [show mixedCheck b6800 = true from (numericMixedCheck_eq b6800).symm.trans (by decide +kernel : numericMixedCheck b6800 = true), Bool.true_or]

private theorem pass6800 : (mixedCheck b6800 || distinguishes numericPairs b6800 || distinguishes (singletonReturnSignature [32]) b6800) = true := by
  rw [baseline6800, Bool.true_or]

def b6801 : Bucket := ([4698, 395, 1527], [[11, 7, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6801 : b6801.2.all (fun w => decide (numericShortKey w = b6801.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6801 : (mixedCheck b6801 || distinguishes numericPairs b6801) = true := by
  rw [show mixedCheck b6801 = true from (numericMixedCheck_eq b6801).symm.trans (by decide +kernel : numericMixedCheck b6801 = true), Bool.true_or]

private theorem pass6801 : (mixedCheck b6801 || distinguishes numericPairs b6801 || distinguishes (singletonReturnSignature [32]) b6801) = true := by
  rw [baseline6801, Bool.true_or]

def b6802 : Bucket := ([4699, 351, 1244], [[8, 6, 6, 6, 5, 2, 1, 1, 1, 1]])

private theorem hs6802 : b6802.2.all (fun w => decide (numericShortKey w = b6802.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6802 : (mixedCheck b6802 || distinguishes numericPairs b6802) = true := by
  rw [show mixedCheck b6802 = true from (numericMixedCheck_eq b6802).symm.trans (by decide +kernel : numericMixedCheck b6802 = true), Bool.true_or]

private theorem pass6802 : (mixedCheck b6802 || distinguishes numericPairs b6802 || distinguishes (singletonReturnSignature [32]) b6802) = true := by
  rw [baseline6802, Bool.true_or]

def b6803 : Bucket := ([4699, 381, 1426], [[9, 6, 4, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs6803 : b6803.2.all (fun w => decide (numericShortKey w = b6803.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6803 : (mixedCheck b6803 || distinguishes numericPairs b6803) = true := by
  rw [show mixedCheck b6803 = true from (numericMixedCheck_eq b6803).symm.trans (by decide +kernel : numericMixedCheck b6803 = true), Bool.true_or]

private theorem pass6803 : (mixedCheck b6803 || distinguishes numericPairs b6803 || distinguishes (singletonReturnSignature [32]) b6803) = true := by
  rw [baseline6803, Bool.true_or]

def b6804 : Bucket := ([4699, 396, 1503], [[10, 5, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6804 : b6804.2.all (fun w => decide (numericShortKey w = b6804.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6804 : (mixedCheck b6804 || distinguishes numericPairs b6804) = true := by
  rw [show mixedCheck b6804 = true from (numericMixedCheck_eq b6804).symm.trans (by decide +kernel : numericMixedCheck b6804 = true), Bool.true_or]

private theorem pass6804 : (mixedCheck b6804 || distinguishes numericPairs b6804 || distinguishes (singletonReturnSignature [32]) b6804) = true := by
  rw [baseline6804, Bool.true_or]

def b6805 : Bucket := ([4700, 367, 1355], [[9, 6, 6, 5, 5, 1, 1, 1, 1, 1, 1]])

private theorem hs6805 : b6805.2.all (fun w => decide (numericShortKey w = b6805.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6805 : (mixedCheck b6805 || distinguishes numericPairs b6805) = true := by
  rw [show mixedCheck b6805 = true from (numericMixedCheck_eq b6805).symm.trans (by decide +kernel : numericMixedCheck b6805 = true), Bool.true_or]

private theorem pass6805 : (mixedCheck b6805 || distinguishes numericPairs b6805 || distinguishes (singletonReturnSignature [32]) b6805) = true := by
  rw [baseline6805, Bool.true_or]

def b6806 : Bucket := ([4700, 391, 1511], [[9, 5, 5, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs6806 : b6806.2.all (fun w => decide (numericShortKey w = b6806.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6806 : (mixedCheck b6806 || distinguishes numericPairs b6806) = true := by
  rw [show mixedCheck b6806 = true from (numericMixedCheck_eq b6806).symm.trans (by decide +kernel : numericMixedCheck b6806 = true), Bool.true_or]

private theorem pass6806 : (mixedCheck b6806 || distinguishes numericPairs b6806 || distinguishes (singletonReturnSignature [32]) b6806) = true := by
  rw [baseline6806, Bool.true_or]

def b6807 : Bucket := ([4700, 403, 1574], [[12, 6, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6807 : b6807.2.all (fun w => decide (numericShortKey w = b6807.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6807 : (mixedCheck b6807 || distinguishes numericPairs b6807) = true := by
  rw [show mixedCheck b6807 = true from (numericMixedCheck_eq b6807).symm.trans (by decide +kernel : numericMixedCheck b6807 = true), Bool.true_or]

private theorem pass6807 : (mixedCheck b6807 || distinguishes numericPairs b6807 || distinguishes (singletonReturnSignature [32]) b6807) = true := by
  rw [baseline6807, Bool.true_or]

def b6808 : Bucket := ([4702, 397, 1537], [[11, 5, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs6808 : b6808.2.all (fun w => decide (numericShortKey w = b6808.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6808 : (mixedCheck b6808 || distinguishes numericPairs b6808) = true := by
  rw [show mixedCheck b6808 = true from (numericMixedCheck_eq b6808).symm.trans (by decide +kernel : numericMixedCheck b6808 = true), Bool.true_or]

private theorem pass6808 : (mixedCheck b6808 || distinguishes numericPairs b6808 || distinguishes (singletonReturnSignature [32]) b6808) = true := by
  rw [baseline6808, Bool.true_or]

def b6809 : Bucket := ([4703, 351, 1223], [[7, 7, 6, 5, 4, 3, 3, 1, 1]])

private theorem hs6809 : b6809.2.all (fun w => decide (numericShortKey w = b6809.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6809 : (mixedCheck b6809 || distinguishes numericPairs b6809) = true := by
  rw [show mixedCheck b6809 = true from (numericMixedCheck_eq b6809).symm.trans (by decide +kernel : numericMixedCheck b6809 = true), Bool.true_or]

private theorem pass6809 : (mixedCheck b6809 || distinguishes numericPairs b6809 || distinguishes (singletonReturnSignature [32]) b6809) = true := by
  rw [baseline6809, Bool.true_or]

def b6810 : Bucket := ([4704, 358, 1253], [[8, 8, 5, 4, 4, 3, 3, 2], [8, 8, 7, 5, 3, 2, 2, 2]])

private theorem hs6810 : b6810.2.all (fun w => decide (numericShortKey w = b6810.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6810 : (mixedCheck b6810 || distinguishes numericPairs b6810) = true := by
  rw [show mixedCheck b6810 = true from (numericMixedCheck_eq b6810).symm.trans (by decide +kernel : numericMixedCheck b6810 = true), Bool.true_or]

private theorem pass6810 : (mixedCheck b6810 || distinguishes numericPairs b6810 || distinguishes (singletonReturnSignature [32]) b6810) = true := by
  rw [baseline6810, Bool.true_or]

def b6811 : Bucket := ([4704, 370, 1310], [[8, 6, 6, 3, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs6811 : b6811.2.all (fun w => decide (numericShortKey w = b6811.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6811 : (mixedCheck b6811 || distinguishes numericPairs b6811) = true := by
  rw [show mixedCheck b6811 = true from (numericMixedCheck_eq b6811).symm.trans (by decide +kernel : numericMixedCheck b6811 = true), Bool.true_or]

private theorem pass6811 : (mixedCheck b6811 || distinguishes numericPairs b6811 || distinguishes (singletonReturnSignature [32]) b6811) = true := by
  rw [baseline6811, Bool.true_or]

def b6812 : Bucket := ([4704, 370, 1355], [[8, 8, 4, 4, 4, 4, 1, 1, 1, 1, 1]])

private theorem hs6812 : b6812.2.all (fun w => decide (numericShortKey w = b6812.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6812 : (mixedCheck b6812 || distinguishes numericPairs b6812) = true := by
  rw [show mixedCheck b6812 = true from (numericMixedCheck_eq b6812).symm.trans (by decide +kernel : numericMixedCheck b6812 = true), Bool.true_or]

private theorem pass6812 : (mixedCheck b6812 || distinguishes numericPairs b6812 || distinguishes (singletonReturnSignature [32]) b6812) = true := by
  rw [baseline6812, Bool.true_or]

def b6813 : Bucket := ([4704, 380, 1402], [[9, 7, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs6813 : b6813.2.all (fun w => decide (numericShortKey w = b6813.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6813 : (mixedCheck b6813 || distinguishes numericPairs b6813) = true := by
  rw [show mixedCheck b6813 = true from (numericMixedCheck_eq b6813).symm.trans (by decide +kernel : numericMixedCheck b6813 = true), Bool.true_or]

private theorem pass6813 : (mixedCheck b6813 || distinguishes numericPairs b6813 || distinguishes (singletonReturnSignature [32]) b6813) = true := by
  rw [baseline6813, Bool.true_or]

def b6814 : Bucket := ([4705, 350, 1221], [[8, 7, 5, 5, 5, 3, 2, 2], [8, 8, 6, 5, 5, 2, 2, 1]])

private theorem hs6814 : b6814.2.all (fun w => decide (numericShortKey w = b6814.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6814 : (mixedCheck b6814 || distinguishes numericPairs b6814) = true := by
  rw [show mixedCheck b6814 = true from (numericMixedCheck_eq b6814).symm.trans (by decide +kernel : numericMixedCheck b6814 = true), Bool.true_or]

private theorem pass6814 : (mixedCheck b6814 || distinguishes numericPairs b6814 || distinguishes (singletonReturnSignature [32]) b6814) = true := by
  rw [baseline6814, Bool.true_or]

def b6815 : Bucket := ([4705, 370, 1346], [[7, 6, 4, 4, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs6815 : b6815.2.all (fun w => decide (numericShortKey w = b6815.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6815 : (mixedCheck b6815 || distinguishes numericPairs b6815) = true := by
  rw [show mixedCheck b6815 = true from (numericMixedCheck_eq b6815).symm.trans (by decide +kernel : numericMixedCheck b6815 = true), Bool.true_or]

private theorem pass6815 : (mixedCheck b6815 || distinguishes numericPairs b6815 || distinguishes (singletonReturnSignature [32]) b6815) = true := by
  rw [baseline6815, Bool.true_or]

def b6816 : Bucket := ([4706, 401, 1541], [[13, 5, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1], [13, 9, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6816 : b6816.2.all (fun w => decide (numericShortKey w = b6816.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6816 : (mixedCheck b6816 || distinguishes numericPairs b6816) = true := by
  rw [show mixedCheck b6816 = true from (numericMixedCheck_eq b6816).symm.trans (by decide +kernel : numericMixedCheck b6816 = true), Bool.true_or]

private theorem pass6816 : (mixedCheck b6816 || distinguishes numericPairs b6816 || distinguishes (singletonReturnSignature [32]) b6816) = true := by
  rw [baseline6816, Bool.true_or]

def b6817 : Bucket := ([4707, 351, 1233], [[7, 6, 6, 4, 4, 4, 3, 1, 1, 1]])

private theorem hs6817 : b6817.2.all (fun w => decide (numericShortKey w = b6817.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6817 : (mixedCheck b6817 || distinguishes numericPairs b6817) = true := by
  rw [show mixedCheck b6817 = true from (numericMixedCheck_eq b6817).symm.trans (by decide +kernel : numericMixedCheck b6817 = true), Bool.true_or]

private theorem pass6817 : (mixedCheck b6817 || distinguishes numericPairs b6817 || distinguishes (singletonReturnSignature [32]) b6817) = true := by
  rw [baseline6817, Bool.true_or]

def b6818 : Bucket := ([4708, 365, 1320], [[9, 9, 8, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs6818 : b6818.2.all (fun w => decide (numericShortKey w = b6818.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6818 : (mixedCheck b6818 || distinguishes numericPairs b6818) = true := by
  rw [show mixedCheck b6818 = true from (numericMixedCheck_eq b6818).symm.trans (by decide +kernel : numericMixedCheck b6818 = true), Bool.true_or]

private theorem pass6818 : (mixedCheck b6818 || distinguishes numericPairs b6818 || distinguishes (singletonReturnSignature [32]) b6818) = true := by
  rw [baseline6818, Bool.true_or]

def b6819 : Bucket := ([4708, 377, 1399], [[8, 8, 5, 5, 4, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6819 : b6819.2.all (fun w => decide (numericShortKey w = b6819.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6819 : (mixedCheck b6819 || distinguishes numericPairs b6819) = true := by
  rw [show mixedCheck b6819 = true from (numericMixedCheck_eq b6819).symm.trans (by decide +kernel : numericMixedCheck b6819 = true), Bool.true_or]

private theorem pass6819 : (mixedCheck b6819 || distinguishes numericPairs b6819 || distinguishes (singletonReturnSignature [32]) b6819) = true := by
  rw [baseline6819, Bool.true_or]

def b6820 : Bucket := ([4710, 367, 1335], [[7, 7, 5, 4, 4, 4, 1, 1, 1, 1, 1, 1]])

private theorem hs6820 : b6820.2.all (fun w => decide (numericShortKey w = b6820.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6820 : (mixedCheck b6820 || distinguishes numericPairs b6820) = true := by
  rw [show mixedCheck b6820 = true from (numericMixedCheck_eq b6820).symm.trans (by decide +kernel : numericMixedCheck b6820 = true), Bool.true_or]

private theorem pass6820 : (mixedCheck b6820 || distinguishes numericPairs b6820 || distinguishes (singletonReturnSignature [32]) b6820) = true := by
  rw [baseline6820, Bool.true_or]

def b6821 : Bucket := ([4710, 396, 1511], [[10, 8, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6821 : b6821.2.all (fun w => decide (numericShortKey w = b6821.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6821 : (mixedCheck b6821 || distinguishes numericPairs b6821) = true := by
  rw [show mixedCheck b6821 = true from (numericMixedCheck_eq b6821).symm.trans (by decide +kernel : numericMixedCheck b6821 = true), Bool.true_or]

private theorem pass6821 : (mixedCheck b6821 || distinguishes numericPairs b6821 || distinguishes (singletonReturnSignature [32]) b6821) = true := by
  rw [baseline6821, Bool.true_or]

def b6822 : Bucket := ([4711, 378, 1399], [[10, 5, 5, 5, 2, 2, 2, 2, 2, 2], [10, 10, 4, 4, 4, 1, 1, 1, 1, 1]])

private theorem hs6822 : b6822.2.all (fun w => decide (numericShortKey w = b6822.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6822 : (mixedCheck b6822 || distinguishes numericPairs b6822) = true := by
  rw [show mixedCheck b6822 = true from (numericMixedCheck_eq b6822).symm.trans (by decide +kernel : numericMixedCheck b6822 = true), Bool.true_or]

private theorem pass6822 : (mixedCheck b6822 || distinguishes numericPairs b6822 || distinguishes (singletonReturnSignature [32]) b6822) = true := by
  rw [baseline6822, Bool.true_or]

def b6823 : Bucket := ([4712, 365, 1310], [[7, 7, 4, 3, 3, 3, 3, 2, 2, 2, 1]])

private theorem hs6823 : b6823.2.all (fun w => decide (numericShortKey w = b6823.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6823 : (mixedCheck b6823 || distinguishes numericPairs b6823) = true := by
  rw [show mixedCheck b6823 = true from (numericMixedCheck_eq b6823).symm.trans (by decide +kernel : numericMixedCheck b6823 = true), Bool.true_or]

private theorem pass6823 : (mixedCheck b6823 || distinguishes numericPairs b6823 || distinguishes (singletonReturnSignature [32]) b6823) = true := by
  rw [baseline6823, Bool.true_or]

def b6824 : Bucket := ([4713, 348, 1217], [[7, 6, 5, 5, 5, 3, 3, 1, 1, 1]])

private theorem hs6824 : b6824.2.all (fun w => decide (numericShortKey w = b6824.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6824 : (mixedCheck b6824 || distinguishes numericPairs b6824) = true := by
  rw [show mixedCheck b6824 = true from (numericMixedCheck_eq b6824).symm.trans (by decide +kernel : numericMixedCheck b6824 = true), Bool.true_or]

private theorem pass6824 : (mixedCheck b6824 || distinguishes numericPairs b6824 || distinguishes (singletonReturnSignature [32]) b6824) = true := by
  rw [baseline6824, Bool.true_or]

def b6825 : Bucket := ([4713, 358, 1289], [[7, 5, 5, 4, 4, 4, 3, 1, 1, 1, 1, 1]])

private theorem hs6825 : b6825.2.all (fun w => decide (numericShortKey w = b6825.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6825 : (mixedCheck b6825 || distinguishes numericPairs b6825) = true := by
  rw [show mixedCheck b6825 = true from (numericMixedCheck_eq b6825).symm.trans (by decide +kernel : numericMixedCheck b6825 = true), Bool.true_or]

private theorem pass6825 : (mixedCheck b6825 || distinguishes numericPairs b6825 || distinguishes (singletonReturnSignature [32]) b6825) = true := by
  rw [baseline6825, Bool.true_or]

def b6826 : Bucket := ([4713, 374, 1370], [[8, 7, 7, 4, 4, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6826 : b6826.2.all (fun w => decide (numericShortKey w = b6826.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6826 : (mixedCheck b6826 || distinguishes numericPairs b6826) = true := by
  rw [show mixedCheck b6826 = true from (numericMixedCheck_eq b6826).symm.trans (by decide +kernel : numericMixedCheck b6826 = true), Bool.true_or]

private theorem pass6826 : (mixedCheck b6826 || distinguishes numericPairs b6826 || distinguishes (singletonReturnSignature [32]) b6826) = true := by
  rw [baseline6826, Bool.true_or]

def b6827 : Bucket := ([4713, 379, 1429], [[9, 5, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs6827 : b6827.2.all (fun w => decide (numericShortKey w = b6827.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6827 : (mixedCheck b6827 || distinguishes numericPairs b6827) = true := by
  rw [show mixedCheck b6827 = true from (numericMixedCheck_eq b6827).symm.trans (by decide +kernel : numericMixedCheck b6827 = true), Bool.true_or]

private theorem pass6827 : (mixedCheck b6827 || distinguishes numericPairs b6827 || distinguishes (singletonReturnSignature [32]) b6827) = true := by
  rw [baseline6827, Bool.true_or]

def b6828 : Bucket := ([4714, 359, 1257], [[8, 7, 6, 3, 3, 3, 3, 3, 1]])

private theorem hs6828 : b6828.2.all (fun w => decide (numericShortKey w = b6828.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6828 : (mixedCheck b6828 || distinguishes numericPairs b6828) = true := by
  rw [show mixedCheck b6828 = true from (numericMixedCheck_eq b6828).symm.trans (by decide +kernel : numericMixedCheck b6828 = true), Bool.true_or]

private theorem pass6828 : (mixedCheck b6828 || distinguishes numericPairs b6828 || distinguishes (singletonReturnSignature [32]) b6828) = true := by
  rw [baseline6828, Bool.true_or]

def b6829 : Bucket := ([4714, 384, 1472], [[9, 4, 4, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6829 : b6829.2.all (fun w => decide (numericShortKey w = b6829.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6829 : (mixedCheck b6829 || distinguishes numericPairs b6829) = true := by
  rw [show mixedCheck b6829 = true from (numericMixedCheck_eq b6829).symm.trans (by decide +kernel : numericMixedCheck b6829 = true), Bool.true_or]

private theorem pass6829 : (mixedCheck b6829 || distinguishes numericPairs b6829 || distinguishes (singletonReturnSignature [32]) b6829) = true := by
  rw [baseline6829, Bool.true_or]

def b6830 : Bucket := ([4715, 366, 1328], [[6, 6, 4, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs6830 : b6830.2.all (fun w => decide (numericShortKey w = b6830.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6830 : (mixedCheck b6830 || distinguishes numericPairs b6830) = true := by
  rw [show mixedCheck b6830 = true from (numericMixedCheck_eq b6830).symm.trans (by decide +kernel : numericMixedCheck b6830 = true), Bool.true_or]

private theorem pass6830 : (mixedCheck b6830 || distinguishes numericPairs b6830 || distinguishes (singletonReturnSignature [32]) b6830) = true := by
  rw [baseline6830, Bool.true_or]

def b6831 : Bucket := ([4715, 375, 1379], [[6, 6, 4, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs6831 : b6831.2.all (fun w => decide (numericShortKey w = b6831.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6831 : (mixedCheck b6831 || distinguishes numericPairs b6831) = true := by
  rw [show mixedCheck b6831 = true from (numericMixedCheck_eq b6831).symm.trans (by decide +kernel : numericMixedCheck b6831 = true), Bool.true_or]

private theorem pass6831 : (mixedCheck b6831 || distinguishes numericPairs b6831 || distinguishes (singletonReturnSignature [32]) b6831) = true := by
  rw [baseline6831, Bool.true_or]

def b6832 : Bucket := ([4715, 404, 1582], [[12, 7, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6832 : b6832.2.all (fun w => decide (numericShortKey w = b6832.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6832 : (mixedCheck b6832 || distinguishes numericPairs b6832) = true := by
  rw [show mixedCheck b6832 = true from (numericMixedCheck_eq b6832).symm.trans (by decide +kernel : numericMixedCheck b6832 = true), Bool.true_or]

private theorem pass6832 : (mixedCheck b6832 || distinguishes numericPairs b6832 || distinguishes (singletonReturnSignature [32]) b6832) = true := by
  rw [baseline6832, Bool.true_or]

def b6833 : Bucket := ([4716, 351, 1245], [[7, 5, 4, 4, 4, 3, 3, 3, 2, 1, 1]])

private theorem hs6833 : b6833.2.all (fun w => decide (numericShortKey w = b6833.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6833 : (mixedCheck b6833 || distinguishes numericPairs b6833) = true := by
  rw [show mixedCheck b6833 = true from (numericMixedCheck_eq b6833).symm.trans (by decide +kernel : numericMixedCheck b6833 = true), Bool.true_or]

private theorem pass6833 : (mixedCheck b6833 || distinguishes numericPairs b6833 || distinguishes (singletonReturnSignature [32]) b6833) = true := by
  rw [baseline6833, Bool.true_or]

def b6834 : Bucket := ([4716, 354, 1238], [[7, 6, 6, 6, 4, 2, 2, 2, 1, 1]])

private theorem hs6834 : b6834.2.all (fun w => decide (numericShortKey w = b6834.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6834 : (mixedCheck b6834 || distinguishes numericPairs b6834) = true := by
  rw [show mixedCheck b6834 = true from (numericMixedCheck_eq b6834).symm.trans (by decide +kernel : numericMixedCheck b6834 = true), Bool.true_or]

private theorem pass6834 : (mixedCheck b6834 || distinguishes numericPairs b6834 || distinguishes (singletonReturnSignature [32]) b6834) = true := by
  rw [baseline6834, Bool.true_or]

def b6835 : Bucket := ([4717, 382, 1427], [[8, 8, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs6835 : b6835.2.all (fun w => decide (numericShortKey w = b6835.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6835 : (mixedCheck b6835 || distinguishes numericPairs b6835) = true := by
  rw [show mixedCheck b6835 = true from (numericMixedCheck_eq b6835).symm.trans (by decide +kernel : numericMixedCheck b6835 = true), Bool.true_or]

private theorem pass6835 : (mixedCheck b6835 || distinguishes numericPairs b6835 || distinguishes (singletonReturnSignature [32]) b6835) = true := by
  rw [baseline6835, Bool.true_or]

def b6836 : Bucket := ([4718, 369, 1340], [[6, 6, 5, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs6836 : b6836.2.all (fun w => decide (numericShortKey w = b6836.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6836 : (mixedCheck b6836 || distinguishes numericPairs b6836) = true := by
  rw [show mixedCheck b6836 = true from (numericMixedCheck_eq b6836).symm.trans (by decide +kernel : numericMixedCheck b6836 = true), Bool.true_or]

private theorem pass6836 : (mixedCheck b6836 || distinguishes numericPairs b6836 || distinguishes (singletonReturnSignature [32]) b6836) = true := by
  rw [baseline6836, Bool.true_or]

def b6837 : Bucket := ([4718, 385, 1445], [[9, 9, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6837 : b6837.2.all (fun w => decide (numericShortKey w = b6837.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6837 : (mixedCheck b6837 || distinguishes numericPairs b6837) = true := by
  rw [show mixedCheck b6837 = true from (numericMixedCheck_eq b6837).symm.trans (by decide +kernel : numericMixedCheck b6837 = true), Bool.true_or]

private theorem pass6837 : (mixedCheck b6837 || distinguishes numericPairs b6837 || distinguishes (singletonReturnSignature [32]) b6837) = true := by
  rw [baseline6837, Bool.true_or]

def b6838 : Bucket := ([4718, 387, 1444], [[9, 8, 7, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6838 : b6838.2.all (fun w => decide (numericShortKey w = b6838.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6838 : (mixedCheck b6838 || distinguishes numericPairs b6838) = true := by
  rw [show mixedCheck b6838 = true from (numericMixedCheck_eq b6838).symm.trans (by decide +kernel : numericMixedCheck b6838 = true), Bool.true_or]

private theorem pass6838 : (mixedCheck b6838 || distinguishes numericPairs b6838 || distinguishes (singletonReturnSignature [32]) b6838) = true := by
  rw [baseline6838, Bool.true_or]

def b6839 : Bucket := ([4718, 400, 1565], [[11, 4, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6839 : b6839.2.all (fun w => decide (numericShortKey w = b6839.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6839 : (mixedCheck b6839 || distinguishes numericPairs b6839) = true := by
  rw [show mixedCheck b6839 = true from (numericMixedCheck_eq b6839).symm.trans (by decide +kernel : numericMixedCheck b6839 = true), Bool.true_or]

private theorem pass6839 : (mixedCheck b6839 || distinguishes numericPairs b6839 || distinguishes (singletonReturnSignature [32]) b6839) = true := by
  rw [baseline6839, Bool.true_or]

def b6840 : Bucket := ([4719, 376, 1369], [[6, 6, 5, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6840 : b6840.2.all (fun w => decide (numericShortKey w = b6840.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6840 : (mixedCheck b6840 || distinguishes numericPairs b6840) = true := by
  rw [show mixedCheck b6840 = true from (numericMixedCheck_eq b6840).symm.trans (by decide +kernel : numericMixedCheck b6840 = true), Bool.true_or]

private theorem pass6840 : (mixedCheck b6840 || distinguishes numericPairs b6840 || distinguishes (singletonReturnSignature [32]) b6840) = true := by
  rw [baseline6840, Bool.true_or]

def b6841 : Bucket := ([4719, 382, 1395], [[7, 6, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6841 : b6841.2.all (fun w => decide (numericShortKey w = b6841.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6841 : (mixedCheck b6841 || distinguishes numericPairs b6841) = true := by
  rw [show mixedCheck b6841 = true from (numericMixedCheck_eq b6841).symm.trans (by decide +kernel : numericMixedCheck b6841 = true), Bool.true_or]

private theorem pass6841 : (mixedCheck b6841 || distinguishes numericPairs b6841 || distinguishes (singletonReturnSignature [32]) b6841) = true := by
  rw [baseline6841, Bool.true_or]

def b6842 : Bucket := ([4720, 353, 1239], [[7, 6, 6, 5, 5, 2, 2, 2, 1, 1]])

private theorem hs6842 : b6842.2.all (fun w => decide (numericShortKey w = b6842.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6842 : (mixedCheck b6842 || distinguishes numericPairs b6842) = true := by
  rw [show mixedCheck b6842 = true from (numericMixedCheck_eq b6842).symm.trans (by decide +kernel : numericMixedCheck b6842 = true), Bool.true_or]

private theorem pass6842 : (mixedCheck b6842 || distinguishes numericPairs b6842 || distinguishes (singletonReturnSignature [32]) b6842) = true := by
  rw [baseline6842, Bool.true_or]

def b6843 : Bucket := ([4720, 360, 1294], [[9, 5, 5, 4, 3, 3, 3, 3, 2], [9, 9, 8, 4, 3, 1, 1, 1, 1]])

private theorem hs6843 : b6843.2.all (fun w => decide (numericShortKey w = b6843.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6843 : (mixedCheck b6843 || distinguishes numericPairs b6843) = true := by
  rw [show mixedCheck b6843 = true from (numericMixedCheck_eq b6843).symm.trans (by decide +kernel : numericMixedCheck b6843 = true), Bool.true_or]

private theorem pass6843 : (mixedCheck b6843 || distinguishes numericPairs b6843 || distinguishes (singletonReturnSignature [32]) b6843) = true := by
  rw [baseline6843, Bool.true_or]

def b6844 : Bucket := ([4720, 374, 1418], [[9, 4, 4, 4, 4, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs6844 : b6844.2.all (fun w => decide (numericShortKey w = b6844.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6844 : (mixedCheck b6844 || distinguishes numericPairs b6844) = true := by
  rw [show mixedCheck b6844 = true from (numericMixedCheck_eq b6844).symm.trans (by decide +kernel : numericMixedCheck b6844 = true), Bool.true_or]

private theorem pass6844 : (mixedCheck b6844 || distinguishes numericPairs b6844 || distinguishes (singletonReturnSignature [32]) b6844) = true := by
  rw [baseline6844, Bool.true_or]

def b6845 : Bucket := ([4720, 386, 1410], [[7, 7, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6845 : b6845.2.all (fun w => decide (numericShortKey w = b6845.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6845 : (mixedCheck b6845 || distinguishes numericPairs b6845) = true := by
  rw [show mixedCheck b6845 = true from (numericMixedCheck_eq b6845).symm.trans (by decide +kernel : numericMixedCheck b6845 = true), Bool.true_or]

private theorem pass6845 : (mixedCheck b6845 || distinguishes numericPairs b6845 || distinguishes (singletonReturnSignature [32]) b6845) = true := by
  rw [baseline6845, Bool.true_or]

def b6846 : Bucket := ([4720, 386, 1476], [[9, 5, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6846 : b6846.2.all (fun w => decide (numericShortKey w = b6846.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6846 : (mixedCheck b6846 || distinguishes numericPairs b6846) = true := by
  rw [show mixedCheck b6846 = true from (numericMixedCheck_eq b6846).symm.trans (by decide +kernel : numericMixedCheck b6846 = true), Bool.true_or]

private theorem pass6846 : (mixedCheck b6846 || distinguishes numericPairs b6846 || distinguishes (singletonReturnSignature [32]) b6846) = true := by
  rw [baseline6846, Bool.true_or]

def b6847 : Bucket := ([4720, 392, 1480], [[8, 8, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6847 : b6847.2.all (fun w => decide (numericShortKey w = b6847.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6847 : (mixedCheck b6847 || distinguishes numericPairs b6847) = true := by
  rw [show mixedCheck b6847 = true from (numericMixedCheck_eq b6847).symm.trans (by decide +kernel : numericMixedCheck b6847 = true), Bool.true_or]

private theorem pass6847 : (mixedCheck b6847 || distinguishes numericPairs b6847 || distinguishes (singletonReturnSignature [32]) b6847) = true := by
  rw [baseline6847, Bool.true_or]

def b6848 : Bucket := ([4721, 367, 1317], [[7, 7, 6, 6, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs6848 : b6848.2.all (fun w => decide (numericShortKey w = b6848.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6848 : (mixedCheck b6848 || distinguishes numericPairs b6848) = true := by
  rw [show mixedCheck b6848 = true from (numericMixedCheck_eq b6848).symm.trans (by decide +kernel : numericMixedCheck b6848 = true), Bool.true_or]

private theorem pass6848 : (mixedCheck b6848 || distinguishes numericPairs b6848 || distinguishes (singletonReturnSignature [32]) b6848) = true := by
  rw [baseline6848, Bool.true_or]

def b6849 : Bucket := ([4721, 373, 1371], [[6, 6, 5, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs6849 : b6849.2.all (fun w => decide (numericShortKey w = b6849.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6849 : (mixedCheck b6849 || distinguishes numericPairs b6849) = true := by
  rw [show mixedCheck b6849 = true from (numericMixedCheck_eq b6849).symm.trans (by decide +kernel : numericMixedCheck b6849 = true), Bool.true_or]

private theorem pass6849 : (mixedCheck b6849 || distinguishes numericPairs b6849 || distinguishes (singletonReturnSignature [32]) b6849) = true := by
  rw [baseline6849, Bool.true_or]

def b6850 : Bucket := ([4721, 390, 1477], [[11, 10, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6850 : b6850.2.all (fun w => decide (numericShortKey w = b6850.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6850 : (mixedCheck b6850 || distinguishes numericPairs b6850) = true := by
  rw [show mixedCheck b6850 = true from (numericMixedCheck_eq b6850).symm.trans (by decide +kernel : numericMixedCheck b6850 = true), Bool.true_or]

private theorem pass6850 : (mixedCheck b6850 || distinguishes numericPairs b6850 || distinguishes (singletonReturnSignature [32]) b6850) = true := by
  rw [baseline6850, Bool.true_or]

def b6851 : Bucket := ([4721, 393, 1469], [[10, 10, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6851 : b6851.2.all (fun w => decide (numericShortKey w = b6851.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6851 : (mixedCheck b6851 || distinguishes numericPairs b6851) = true := by
  rw [show mixedCheck b6851 = true from (numericMixedCheck_eq b6851).symm.trans (by decide +kernel : numericMixedCheck b6851 = true), Bool.true_or]

private theorem pass6851 : (mixedCheck b6851 || distinguishes numericPairs b6851 || distinguishes (singletonReturnSignature [32]) b6851) = true := by
  rw [baseline6851, Bool.true_or]

def b6852 : Bucket := ([4722, 381, 1399], [[8, 8, 6, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6852 : b6852.2.all (fun w => decide (numericShortKey w = b6852.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6852 : (mixedCheck b6852 || distinguishes numericPairs b6852) = true := by
  rw [show mixedCheck b6852 = true from (numericMixedCheck_eq b6852).symm.trans (by decide +kernel : numericMixedCheck b6852 = true), Bool.true_or]

private theorem pass6852 : (mixedCheck b6852 || distinguishes numericPairs b6852 || distinguishes (singletonReturnSignature [32]) b6852) = true := by
  rw [baseline6852, Bool.true_or]

def b6853 : Bucket := ([4723, 365, 1327], [[6, 6, 4, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs6853 : b6853.2.all (fun w => decide (numericShortKey w = b6853.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6853 : (mixedCheck b6853 || distinguishes numericPairs b6853) = true := by
  rw [show mixedCheck b6853 = true from (numericMixedCheck_eq b6853).symm.trans (by decide +kernel : numericMixedCheck b6853 = true), Bool.true_or]

private theorem pass6853 : (mixedCheck b6853 || distinguishes numericPairs b6853 || distinguishes (singletonReturnSignature [32]) b6853) = true := by
  rw [baseline6853, Bool.true_or]

def b6854 : Bucket := ([4723, 372, 1323], [[8, 8, 7, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs6854 : b6854.2.all (fun w => decide (numericShortKey w = b6854.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6854 : (mixedCheck b6854 || distinguishes numericPairs b6854) = true := by
  rw [show mixedCheck b6854 = true from (numericMixedCheck_eq b6854).symm.trans (by decide +kernel : numericMixedCheck b6854 = true), Bool.true_or]

private theorem pass6854 : (mixedCheck b6854 || distinguishes numericPairs b6854 || distinguishes (singletonReturnSignature [32]) b6854) = true := by
  rw [baseline6854, Bool.true_or]

def b6855 : Bucket := ([4724, 347, 1217], [[8, 6, 6, 6, 5, 2, 2, 1, 1]])

private theorem hs6855 : b6855.2.all (fun w => decide (numericShortKey w = b6855.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6855 : (mixedCheck b6855 || distinguishes numericPairs b6855) = true := by
  rw [show mixedCheck b6855 = true from (numericMixedCheck_eq b6855).symm.trans (by decide +kernel : numericMixedCheck b6855 = true), Bool.true_or]

private theorem pass6855 : (mixedCheck b6855 || distinguishes numericPairs b6855 || distinguishes (singletonReturnSignature [32]) b6855) = true := by
  rw [baseline6855, Bool.true_or]

def b6856 : Bucket := ([4724, 390, 1492], [[9, 4, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6856 : b6856.2.all (fun w => decide (numericShortKey w = b6856.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6856 : (mixedCheck b6856 || distinguishes numericPairs b6856) = true := by
  rw [show mixedCheck b6856 = true from (numericMixedCheck_eq b6856).symm.trans (by decide +kernel : numericMixedCheck b6856 = true), Bool.true_or]

private theorem pass6856 : (mixedCheck b6856 || distinguishes numericPairs b6856 || distinguishes (singletonReturnSignature [32]) b6856) = true := by
  rw [baseline6856, Bool.true_or]

def b6857 : Bucket := ([4725, 364, 1305], [[6, 6, 5, 5, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs6857 : b6857.2.all (fun w => decide (numericShortKey w = b6857.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6857 : (mixedCheck b6857 || distinguishes numericPairs b6857) = true := by
  rw [show mixedCheck b6857 = true from (numericMixedCheck_eq b6857).symm.trans (by decide +kernel : numericMixedCheck b6857 = true), Bool.true_or]

private theorem pass6857 : (mixedCheck b6857 || distinguishes numericPairs b6857 || distinguishes (singletonReturnSignature [32]) b6857) = true := by
  rw [baseline6857, Bool.true_or]

def b6858 : Bucket := ([4725, 368, 1361], [[9, 6, 6, 6, 4, 1, 1, 1, 1, 1, 1]])

private theorem hs6858 : b6858.2.all (fun w => decide (numericShortKey w = b6858.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6858 : (mixedCheck b6858 || distinguishes numericPairs b6858) = true := by
  rw [show mixedCheck b6858 = true from (numericMixedCheck_eq b6858).symm.trans (by decide +kernel : numericMixedCheck b6858 = true), Bool.true_or]

private theorem pass6858 : (mixedCheck b6858 || distinguishes numericPairs b6858 || distinguishes (singletonReturnSignature [32]) b6858) = true := by
  rw [baseline6858, Bool.true_or]

def b6859 : Bucket := ([4725, 370, 1344], [[9, 5, 4, 3, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs6859 : b6859.2.all (fun w => decide (numericShortKey w = b6859.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6859 : (mixedCheck b6859 || distinguishes numericPairs b6859) = true := by
  rw [show mixedCheck b6859 = true from (numericMixedCheck_eq b6859).symm.trans (by decide +kernel : numericMixedCheck b6859 = true), Bool.true_or]

private theorem pass6859 : (mixedCheck b6859 || distinguishes numericPairs b6859 || distinguishes (singletonReturnSignature [32]) b6859) = true := by
  rw [baseline6859, Bool.true_or]

def b6860 : Bucket := ([4725, 382, 1413], [[8, 6, 6, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6860 : b6860.2.all (fun w => decide (numericShortKey w = b6860.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6860 : (mixedCheck b6860 || distinguishes numericPairs b6860) = true := by
  rw [show mixedCheck b6860 = true from (numericMixedCheck_eq b6860).symm.trans (by decide +kernel : numericMixedCheck b6860 = true), Bool.true_or]

private theorem pass6860 : (mixedCheck b6860 || distinguishes numericPairs b6860 || distinguishes (singletonReturnSignature [32]) b6860) = true := by
  rw [baseline6860, Bool.true_or]

def b6861 : Bucket := ([4725, 388, 1499], [[10, 4, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs6861 : b6861.2.all (fun w => decide (numericShortKey w = b6861.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6861 : (mixedCheck b6861 || distinguishes numericPairs b6861) = true := by
  rw [show mixedCheck b6861 = true from (numericMixedCheck_eq b6861).symm.trans (by decide +kernel : numericMixedCheck b6861 = true), Bool.true_or]

private theorem pass6861 : (mixedCheck b6861 || distinguishes numericPairs b6861 || distinguishes (singletonReturnSignature [32]) b6861) = true := by
  rw [baseline6861, Bool.true_or]

def b6862 : Bucket := ([4725, 392, 1482], [[9, 5, 5, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6862 : b6862.2.all (fun w => decide (numericShortKey w = b6862.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6862 : (mixedCheck b6862 || distinguishes numericPairs b6862) = true := by
  rw [show mixedCheck b6862 = true from (numericMixedCheck_eq b6862).symm.trans (by decide +kernel : numericMixedCheck b6862 = true), Bool.true_or]

private theorem pass6862 : (mixedCheck b6862 || distinguishes numericPairs b6862 || distinguishes (singletonReturnSignature [32]) b6862) = true := by
  rw [baseline6862, Bool.true_or]

def b6863 : Bucket := ([4726, 353, 1268], [[8, 5, 5, 5, 4, 4, 3, 1, 1, 1]])

private theorem hs6863 : b6863.2.all (fun w => decide (numericShortKey w = b6863.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6863 : (mixedCheck b6863 || distinguishes numericPairs b6863) = true := by
  rw [show mixedCheck b6863 = true from (numericMixedCheck_eq b6863).symm.trans (by decide +kernel : numericMixedCheck b6863 = true), Bool.true_or]

private theorem pass6863 : (mixedCheck b6863 || distinguishes numericPairs b6863 || distinguishes (singletonReturnSignature [32]) b6863) = true := by
  rw [baseline6863, Bool.true_or]

def b6864 : Bucket := ([4726, 386, 1469], [[11, 4, 4, 4, 3, 2, 2, 2, 2, 2, 1], [11, 10, 5, 4, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6864 : b6864.2.all (fun w => decide (numericShortKey w = b6864.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6864 : (mixedCheck b6864 || distinguishes numericPairs b6864) = true := by
  rw [show mixedCheck b6864 = true from (numericMixedCheck_eq b6864).symm.trans (by decide +kernel : numericMixedCheck b6864 = true), Bool.true_or]

private theorem pass6864 : (mixedCheck b6864 || distinguishes numericPairs b6864 || distinguishes (singletonReturnSignature [32]) b6864) = true := by
  rw [baseline6864, Bool.true_or]

def b6865 : Bucket := ([4727, 384, 1414], [[10, 8, 5, 2, 2, 2, 2, 2, 2, 2], [10, 10, 3, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs6865 : b6865.2.all (fun w => decide (numericShortKey w = b6865.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6865 : (mixedCheck b6865 || distinguishes numericPairs b6865) = true := by
  rw [show mixedCheck b6865 = true from (numericMixedCheck_eq b6865).symm.trans (by decide +kernel : numericMixedCheck b6865 = true), Bool.true_or]

private theorem pass6865 : (mixedCheck b6865 || distinguishes numericPairs b6865 || distinguishes (singletonReturnSignature [32]) b6865) = true := by
  rw [baseline6865, Bool.true_or]

def b6866 : Bucket := ([4728, 343, 1194], [[8, 6, 5, 4, 4, 4, 4, 1, 1]])

private theorem hs6866 : b6866.2.all (fun w => decide (numericShortKey w = b6866.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6866 : (mixedCheck b6866 || distinguishes numericPairs b6866) = true := by
  rw [show mixedCheck b6866 = true from (numericMixedCheck_eq b6866).symm.trans (by decide +kernel : numericMixedCheck b6866 = true), Bool.true_or]

private theorem pass6866 : (mixedCheck b6866 || distinguishes numericPairs b6866 || distinguishes (singletonReturnSignature [32]) b6866) = true := by
  rw [baseline6866, Bool.true_or]

def b6867 : Bucket := ([4728, 381, 1405], [[7, 5, 5, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6867 : b6867.2.all (fun w => decide (numericShortKey w = b6867.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6867 : (mixedCheck b6867 || distinguishes numericPairs b6867) = true := by
  rw [show mixedCheck b6867 = true from (numericMixedCheck_eq b6867).symm.trans (by decide +kernel : numericMixedCheck b6867 = true), Bool.true_or]

private theorem pass6867 : (mixedCheck b6867 || distinguishes numericPairs b6867 || distinguishes (singletonReturnSignature [32]) b6867) = true := by
  rw [baseline6867, Bool.true_or]

def b6868 : Bucket := ([4729, 363, 1309], [[6, 5, 4, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs6868 : b6868.2.all (fun w => decide (numericShortKey w = b6868.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6868 : (mixedCheck b6868 || distinguishes numericPairs b6868) = true := by
  rw [show mixedCheck b6868 = true from (numericMixedCheck_eq b6868).symm.trans (by decide +kernel : numericMixedCheck b6868 = true), Bool.true_or]

private theorem pass6868 : (mixedCheck b6868 || distinguishes numericPairs b6868 || distinguishes (singletonReturnSignature [32]) b6868) = true := by
  rw [baseline6868, Bool.true_or]

def b6869 : Bucket := ([4729, 364, 1283], [[7, 7, 5, 5, 3, 2, 2, 2, 2, 2]])

private theorem hs6869 : b6869.2.all (fun w => decide (numericShortKey w = b6869.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6869 : (mixedCheck b6869 || distinguishes numericPairs b6869) = true := by
  rw [show mixedCheck b6869 = true from (numericMixedCheck_eq b6869).symm.trans (by decide +kernel : numericMixedCheck b6869 = true), Bool.true_or]

private theorem pass6869 : (mixedCheck b6869 || distinguishes numericPairs b6869 || distinguishes (singletonReturnSignature [32]) b6869) = true := by
  rw [baseline6869, Bool.true_or]

def b6870 : Bucket := ([4729, 388, 1442], [[8, 8, 6, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6870 : b6870.2.all (fun w => decide (numericShortKey w = b6870.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6870 : (mixedCheck b6870 || distinguishes numericPairs b6870) = true := by
  rw [show mixedCheck b6870 = true from (numericMixedCheck_eq b6870).symm.trans (by decide +kernel : numericMixedCheck b6870 = true), Bool.true_or]

private theorem pass6870 : (mixedCheck b6870 || distinguishes numericPairs b6870 || distinguishes (singletonReturnSignature [32]) b6870) = true := by
  rw [baseline6870, Bool.true_or]

def b6871 : Bucket := ([4730, 384, 1453], [[11, 4, 4, 3, 3, 3, 2, 2, 2, 2, 1], [11, 10, 6, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6871 : b6871.2.all (fun w => decide (numericShortKey w = b6871.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6871 : (mixedCheck b6871 || distinguishes numericPairs b6871) = true := by
  rw [show mixedCheck b6871 = true from (numericMixedCheck_eq b6871).symm.trans (by decide +kernel : numericMixedCheck b6871 = true), Bool.true_or]

private theorem pass6871 : (mixedCheck b6871 || distinguishes numericPairs b6871 || distinguishes (singletonReturnSignature [32]) b6871) = true := by
  rw [baseline6871, Bool.true_or]

def b6872 : Bucket := ([4730, 390, 1466], [[9, 9, 6, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6872 : b6872.2.all (fun w => decide (numericShortKey w = b6872.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6872 : (mixedCheck b6872 || distinguishes numericPairs b6872) = true := by
  rw [show mixedCheck b6872 = true from (numericMixedCheck_eq b6872).symm.trans (by decide +kernel : numericMixedCheck b6872 = true), Bool.true_or]

private theorem pass6872 : (mixedCheck b6872 || distinguishes numericPairs b6872 || distinguishes (singletonReturnSignature [32]) b6872) = true := by
  rw [baseline6872, Bool.true_or]

def b6873 : Bucket := ([4731, 354, 1234], [[8, 7, 7, 5, 4, 2, 2, 2], [8, 8, 5, 5, 4, 3, 3, 1]])

private theorem hs6873 : b6873.2.all (fun w => decide (numericShortKey w = b6873.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6873 : (mixedCheck b6873 || distinguishes numericPairs b6873) = true := by
  rw [show mixedCheck b6873 = true from (numericMixedCheck_eq b6873).symm.trans (by decide +kernel : numericMixedCheck b6873 = true), Bool.true_or]

private theorem pass6873 : (mixedCheck b6873 || distinguishes numericPairs b6873 || distinguishes (singletonReturnSignature [32]) b6873) = true := by
  rw [baseline6873, Bool.true_or]

def b6874 : Bucket := ([4731, 378, 1407], [[10, 8, 8, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs6874 : b6874.2.all (fun w => decide (numericShortKey w = b6874.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6874 : (mixedCheck b6874 || distinguishes numericPairs b6874) = true := by
  rw [show mixedCheck b6874 = true from (numericMixedCheck_eq b6874).symm.trans (by decide +kernel : numericMixedCheck b6874 = true), Bool.true_or]

private theorem pass6874 : (mixedCheck b6874 || distinguishes numericPairs b6874 || distinguishes (singletonReturnSignature [32]) b6874) = true := by
  rw [baseline6874, Bool.true_or]

def b6875 : Bucket := ([4732, 371, 1382], [[8, 6, 3, 3, 3, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs6875 : b6875.2.all (fun w => decide (numericShortKey w = b6875.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6875 : (mixedCheck b6875 || distinguishes numericPairs b6875) = true := by
  rw [show mixedCheck b6875 = true from (numericMixedCheck_eq b6875).symm.trans (by decide +kernel : numericMixedCheck b6875 = true), Bool.true_or]

private theorem pass6875 : (mixedCheck b6875 || distinguishes numericPairs b6875 || distinguishes (singletonReturnSignature [32]) b6875) = true := by
  rw [baseline6875, Bool.true_or]

def b6876 : Bucket := ([4733, 353, 1239], [[8, 7, 7, 4, 4, 4, 1, 1, 1]])

private theorem hs6876 : b6876.2.all (fun w => decide (numericShortKey w = b6876.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6876 : (mixedCheck b6876 || distinguishes numericPairs b6876) = true := by
  rw [show mixedCheck b6876 = true from (numericMixedCheck_eq b6876).symm.trans (by decide +kernel : numericMixedCheck b6876 = true), Bool.true_or]

private theorem pass6876 : (mixedCheck b6876 || distinguishes numericPairs b6876 || distinguishes (singletonReturnSignature [32]) b6876) = true := by
  rw [baseline6876, Bool.true_or]

def b6877 : Bucket := ([4733, 372, 1350], [[6, 5, 5, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs6877 : b6877.2.all (fun w => decide (numericShortKey w = b6877.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6877 : (mixedCheck b6877 || distinguishes numericPairs b6877) = true := by
  rw [show mixedCheck b6877 = true from (numericMixedCheck_eq b6877).symm.trans (by decide +kernel : numericMixedCheck b6877 = true), Bool.true_or]

private theorem pass6877 : (mixedCheck b6877 || distinguishes numericPairs b6877 || distinguishes (singletonReturnSignature [32]) b6877) = true := by
  rw [baseline6877, Bool.true_or]

def b6878 : Bucket := ([4733, 388, 1439], [[9, 9, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs6878 : b6878.2.all (fun w => decide (numericShortKey w = b6878.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6878 : (mixedCheck b6878 || distinguishes numericPairs b6878) = true := by
  rw [show mixedCheck b6878 = true from (numericMixedCheck_eq b6878).symm.trans (by decide +kernel : numericMixedCheck b6878 = true), Bool.true_or]

private theorem pass6878 : (mixedCheck b6878 || distinguishes numericPairs b6878 || distinguishes (singletonReturnSignature [32]) b6878) = true := by
  rw [baseline6878, Bool.true_or]

def b6879 : Bucket := ([4733, 389, 1505], [[10, 4, 4, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6879 : b6879.2.all (fun w => decide (numericShortKey w = b6879.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6879 : (mixedCheck b6879 || distinguishes numericPairs b6879) = true := by
  rw [show mixedCheck b6879 = true from (numericMixedCheck_eq b6879).symm.trans (by decide +kernel : numericMixedCheck b6879 = true), Bool.true_or]

private theorem pass6879 : (mixedCheck b6879 || distinguishes numericPairs b6879 || distinguishes (singletonReturnSignature [32]) b6879) = true := by
  rw [baseline6879, Bool.true_or]

def b6880 : Bucket := ([4734, 359, 1289], [[7, 5, 5, 5, 4, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs6880 : b6880.2.all (fun w => decide (numericShortKey w = b6880.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6880 : (mixedCheck b6880 || distinguishes numericPairs b6880) = true := by
  rw [show mixedCheck b6880 = true from (numericMixedCheck_eq b6880).symm.trans (by decide +kernel : numericMixedCheck b6880 = true), Bool.true_or]

private theorem pass6880 : (mixedCheck b6880 || distinguishes numericPairs b6880 || distinguishes (singletonReturnSignature [32]) b6880) = true := by
  rw [baseline6880, Bool.true_or]

def b6881 : Bucket := ([4734, 378, 1376], [[7, 7, 7, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs6881 : b6881.2.all (fun w => decide (numericShortKey w = b6881.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6881 : (mixedCheck b6881 || distinguishes numericPairs b6881) = true := by
  rw [show mixedCheck b6881 = true from (numericMixedCheck_eq b6881).symm.trans (by decide +kernel : numericMixedCheck b6881 = true), Bool.true_or]

private theorem pass6881 : (mixedCheck b6881 || distinguishes numericPairs b6881 || distinguishes (singletonReturnSignature [32]) b6881) = true := by
  rw [baseline6881, Bool.true_or]

def b6882 : Bucket := ([4734, 391, 1510], [[11, 4, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs6882 : b6882.2.all (fun w => decide (numericShortKey w = b6882.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6882 : (mixedCheck b6882 || distinguishes numericPairs b6882) = true := by
  rw [show mixedCheck b6882 = true from (numericMixedCheck_eq b6882).symm.trans (by decide +kernel : numericMixedCheck b6882 = true), Bool.true_or]

private theorem pass6882 : (mixedCheck b6882 || distinguishes numericPairs b6882 || distinguishes (singletonReturnSignature [32]) b6882) = true := by
  rw [baseline6882, Bool.true_or]

def b6883 : Bucket := ([4734, 392, 1476], [[8, 7, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6883 : b6883.2.all (fun w => decide (numericShortKey w = b6883.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6883 : (mixedCheck b6883 || distinguishes numericPairs b6883) = true := by
  rw [show mixedCheck b6883 = true from (numericMixedCheck_eq b6883).symm.trans (by decide +kernel : numericMixedCheck b6883 = true), Bool.true_or]

private theorem pass6883 : (mixedCheck b6883 || distinguishes numericPairs b6883 || distinguishes (singletonReturnSignature [32]) b6883) = true := by
  rw [baseline6883, Bool.true_or]

def b6884 : Bucket := ([4735, 393, 1508], [[9, 6, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6884 : b6884.2.all (fun w => decide (numericShortKey w = b6884.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6884 : (mixedCheck b6884 || distinguishes numericPairs b6884) = true := by
  rw [show mixedCheck b6884 = true from (numericMixedCheck_eq b6884).symm.trans (by decide +kernel : numericMixedCheck b6884 = true), Bool.true_or]

private theorem pass6884 : (mixedCheck b6884 || distinguishes numericPairs b6884 || distinguishes (singletonReturnSignature [32]) b6884) = true := by
  rw [baseline6884, Bool.true_or]

def b6885 : Bucket := ([4736, 373, 1361], [[6, 6, 5, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs6885 : b6885.2.all (fun w => decide (numericShortKey w = b6885.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6885 : (mixedCheck b6885 || distinguishes numericPairs b6885) = true := by
  rw [show mixedCheck b6885 = true from (numericMixedCheck_eq b6885).symm.trans (by decide +kernel : numericMixedCheck b6885 = true), Bool.true_or]

private theorem pass6885 : (mixedCheck b6885 || distinguishes numericPairs b6885 || distinguishes (singletonReturnSignature [32]) b6885) = true := by
  rw [baseline6885, Bool.true_or]

def b6886 : Bucket := ([4737, 370, 1355], [[8, 8, 7, 5, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs6886 : b6886.2.all (fun w => decide (numericShortKey w = b6886.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6886 : (mixedCheck b6886 || distinguishes numericPairs b6886) = true := by
  rw [show mixedCheck b6886 = true from (numericMixedCheck_eq b6886).symm.trans (by decide +kernel : numericMixedCheck b6886 = true), Bool.true_or]

private theorem pass6886 : (mixedCheck b6886 || distinguishes numericPairs b6886 || distinguishes (singletonReturnSignature [32]) b6886) = true := by
  rw [baseline6886, Bool.true_or]

def b6887 : Bucket := ([4737, 388, 1497], [[9, 4, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6887 : b6887.2.all (fun w => decide (numericShortKey w = b6887.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6887 : (mixedCheck b6887 || distinguishes numericPairs b6887) = true := by
  rw [show mixedCheck b6887 = true from (numericMixedCheck_eq b6887).symm.trans (by decide +kernel : numericMixedCheck b6887 = true), Bool.true_or]

private theorem pass6887 : (mixedCheck b6887 || distinguishes numericPairs b6887 || distinguishes (singletonReturnSignature [32]) b6887) = true := by
  rw [baseline6887, Bool.true_or]

def b6888 : Bucket := ([4738, 377, 1425], [[8, 4, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs6888 : b6888.2.all (fun w => decide (numericShortKey w = b6888.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6888 : (mixedCheck b6888 || distinguishes numericPairs b6888) = true := by
  rw [show mixedCheck b6888 = true from (numericMixedCheck_eq b6888).symm.trans (by decide +kernel : numericMixedCheck b6888 = true), Bool.true_or]

private theorem pass6888 : (mixedCheck b6888 || distinguishes numericPairs b6888 || distinguishes (singletonReturnSignature [32]) b6888) = true := by
  rw [baseline6888, Bool.true_or]

def b6889 : Bucket := ([4738, 394, 1484], [[9, 6, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6889 : b6889.2.all (fun w => decide (numericShortKey w = b6889.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6889 : (mixedCheck b6889 || distinguishes numericPairs b6889) = true := by
  rw [show mixedCheck b6889 = true from (numericMixedCheck_eq b6889).symm.trans (by decide +kernel : numericMixedCheck b6889 = true), Bool.true_or]

private theorem pass6889 : (mixedCheck b6889 || distinguishes numericPairs b6889 || distinguishes (singletonReturnSignature [32]) b6889) = true := by
  rw [baseline6889, Bool.true_or]

def b6890 : Bucket := ([4739, 387, 1472], [[8, 6, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6890 : b6890.2.all (fun w => decide (numericShortKey w = b6890.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6890 : (mixedCheck b6890 || distinguishes numericPairs b6890) = true := by
  rw [show mixedCheck b6890 = true from (numericMixedCheck_eq b6890).symm.trans (by decide +kernel : numericMixedCheck b6890 = true), Bool.true_or]

private theorem pass6890 : (mixedCheck b6890 || distinguishes numericPairs b6890 || distinguishes (singletonReturnSignature [32]) b6890) = true := by
  rw [baseline6890, Bool.true_or]

def b6891 : Bucket := ([4739, 389, 1467], [[8, 7, 6, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs6891 : b6891.2.all (fun w => decide (numericShortKey w = b6891.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6891 : (mixedCheck b6891 || distinguishes numericPairs b6891) = true := by
  rw [show mixedCheck b6891 = true from (numericMixedCheck_eq b6891).symm.trans (by decide +kernel : numericMixedCheck b6891 = true), Bool.true_or]

private theorem pass6891 : (mixedCheck b6891 || distinguishes numericPairs b6891 || distinguishes (singletonReturnSignature [32]) b6891) = true := by
  rw [baseline6891, Bool.true_or]

def b6892 : Bucket := ([4739, 391, 1486], [[10, 7, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs6892 : b6892.2.all (fun w => decide (numericShortKey w = b6892.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6892 : (mixedCheck b6892 || distinguishes numericPairs b6892) = true := by
  rw [show mixedCheck b6892 = true from (numericMixedCheck_eq b6892).symm.trans (by decide +kernel : numericMixedCheck b6892 = true), Bool.true_or]

private theorem pass6892 : (mixedCheck b6892 || distinguishes numericPairs b6892 || distinguishes (singletonReturnSignature [32]) b6892) = true := by
  rw [baseline6892, Bool.true_or]

def b6893 : Bucket := ([4740, 366, 1333], [[9, 9, 6, 6, 2, 1, 1, 1, 1, 1]])

private theorem hs6893 : b6893.2.all (fun w => decide (numericShortKey w = b6893.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6893 : (mixedCheck b6893 || distinguishes numericPairs b6893) = true := by
  rw [show mixedCheck b6893 = true from (numericMixedCheck_eq b6893).symm.trans (by decide +kernel : numericMixedCheck b6893 = true), Bool.true_or]

private theorem pass6893 : (mixedCheck b6893 || distinguishes numericPairs b6893 || distinguishes (singletonReturnSignature [32]) b6893) = true := by
  rw [baseline6893, Bool.true_or]

def b6894 : Bucket := ([4740, 379, 1434], [[8, 5, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6894 : b6894.2.all (fun w => decide (numericShortKey w = b6894.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6894 : (mixedCheck b6894 || distinguishes numericPairs b6894) = true := by
  rw [show mixedCheck b6894 = true from (numericMixedCheck_eq b6894).symm.trans (by decide +kernel : numericMixedCheck b6894 = true), Bool.true_or]

private theorem pass6894 : (mixedCheck b6894 || distinguishes numericPairs b6894 || distinguishes (singletonReturnSignature [32]) b6894) = true := by
  rw [baseline6894, Bool.true_or]

def b6895 : Bucket := ([4740, 382, 1422], [[9, 8, 7, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs6895 : b6895.2.all (fun w => decide (numericShortKey w = b6895.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6895 : (mixedCheck b6895 || distinguishes numericPairs b6895) = true := by
  rw [show mixedCheck b6895 = true from (numericMixedCheck_eq b6895).symm.trans (by decide +kernel : numericMixedCheck b6895 = true), Bool.true_or]

private theorem pass6895 : (mixedCheck b6895 || distinguishes numericPairs b6895 || distinguishes (singletonReturnSignature [32]) b6895) = true := by
  rw [baseline6895, Bool.true_or]

def b6896 : Bucket := ([4741, 366, 1304], [[8, 8, 4, 4, 3, 3, 3, 2, 2]])

private theorem hs6896 : b6896.2.all (fun w => decide (numericShortKey w = b6896.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6896 : (mixedCheck b6896 || distinguishes numericPairs b6896) = true := by
  rw [show mixedCheck b6896 = true from (numericMixedCheck_eq b6896).symm.trans (by decide +kernel : numericMixedCheck b6896 = true), Bool.true_or]

private theorem pass6896 : (mixedCheck b6896 || distinguishes numericPairs b6896 || distinguishes (singletonReturnSignature [32]) b6896) = true := by
  rw [baseline6896, Bool.true_or]

def b6897 : Bucket := ([4741, 378, 1429], [[10, 5, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs6897 : b6897.2.all (fun w => decide (numericShortKey w = b6897.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6897 : (mixedCheck b6897 || distinguishes numericPairs b6897) = true := by
  rw [show mixedCheck b6897 = true from (numericMixedCheck_eq b6897).symm.trans (by decide +kernel : numericMixedCheck b6897 = true), Bool.true_or]

private theorem pass6897 : (mixedCheck b6897 || distinguishes numericPairs b6897 || distinguishes (singletonReturnSignature [32]) b6897) = true := by
  rw [baseline6897, Bool.true_or]

def b6898 : Bucket := ([4741, 391, 1454], [[8, 8, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6898 : b6898.2.all (fun w => decide (numericShortKey w = b6898.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6898 : (mixedCheck b6898 || distinguishes numericPairs b6898) = true := by
  rw [show mixedCheck b6898 = true from (numericMixedCheck_eq b6898).symm.trans (by decide +kernel : numericMixedCheck b6898 = true), Bool.true_or]

private theorem pass6898 : (mixedCheck b6898 || distinguishes numericPairs b6898 || distinguishes (singletonReturnSignature [32]) b6898) = true := by
  rw [baseline6898, Bool.true_or]

def b6899 : Bucket := ([4742, 367, 1327], [[7, 5, 4, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6899 : b6899.2.all (fun w => decide (numericShortKey w = b6899.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6899 : (mixedCheck b6899 || distinguishes numericPairs b6899) = true := by
  rw [show mixedCheck b6899 = true from (numericMixedCheck_eq b6899).symm.trans (by decide +kernel : numericMixedCheck b6899 = true), Bool.true_or]

private theorem pass6899 : (mixedCheck b6899 || distinguishes numericPairs b6899 || distinguishes (singletonReturnSignature [32]) b6899) = true := by
  rw [baseline6899, Bool.true_or]

def b6900 : Bucket := ([4742, 396, 1488], [[9, 8, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6900 : b6900.2.all (fun w => decide (numericShortKey w = b6900.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6900 : (mixedCheck b6900 || distinguishes numericPairs b6900) = true := by
  rw [show mixedCheck b6900 = true from (numericMixedCheck_eq b6900).symm.trans (by decide +kernel : numericMixedCheck b6900 = true), Bool.true_or]

private theorem pass6900 : (mixedCheck b6900 || distinguishes numericPairs b6900 || distinguishes (singletonReturnSignature [32]) b6900) = true := by
  rw [baseline6900, Bool.true_or]

def b6901 : Bucket := ([4743, 364, 1309], [[8, 5, 4, 4, 4, 2, 2, 2, 2, 2, 2]])

private theorem hs6901 : b6901.2.all (fun w => decide (numericShortKey w = b6901.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6901 : (mixedCheck b6901 || distinguishes numericPairs b6901) = true := by
  rw [show mixedCheck b6901 = true from (numericMixedCheck_eq b6901).symm.trans (by decide +kernel : numericMixedCheck b6901 = true), Bool.true_or]

private theorem pass6901 : (mixedCheck b6901 || distinguishes numericPairs b6901 || distinguishes (singletonReturnSignature [32]) b6901) = true := by
  rw [baseline6901, Bool.true_or]

def b6902 : Bucket := ([4743, 380, 1405], [[7, 5, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6902 : b6902.2.all (fun w => decide (numericShortKey w = b6902.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6902 : (mixedCheck b6902 || distinguishes numericPairs b6902) = true := by
  rw [show mixedCheck b6902 = true from (numericMixedCheck_eq b6902).symm.trans (by decide +kernel : numericMixedCheck b6902 = true), Bool.true_or]

private theorem pass6902 : (mixedCheck b6902 || distinguishes numericPairs b6902 || distinguishes (singletonReturnSignature [32]) b6902) = true := by
  rw [baseline6902, Bool.true_or]

def b6903 : Bucket := ([4743, 391, 1481], [[8, 7, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6903 : b6903.2.all (fun w => decide (numericShortKey w = b6903.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6903 : (mixedCheck b6903 || distinguishes numericPairs b6903) = true := by
  rw [show mixedCheck b6903 = true from (numericMixedCheck_eq b6903).symm.trans (by decide +kernel : numericMixedCheck b6903 = true), Bool.true_or]

private theorem pass6903 : (mixedCheck b6903 || distinguishes numericPairs b6903 || distinguishes (singletonReturnSignature [32]) b6903) = true := by
  rw [baseline6903, Bool.true_or]

def b6904 : Bucket := ([4744, 386, 1411], [[8, 7, 5, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6904 : b6904.2.all (fun w => decide (numericShortKey w = b6904.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6904 : (mixedCheck b6904 || distinguishes numericPairs b6904) = true := by
  rw [show mixedCheck b6904 = true from (numericMixedCheck_eq b6904).symm.trans (by decide +kernel : numericMixedCheck b6904 = true), Bool.true_or]

private theorem pass6904 : (mixedCheck b6904 || distinguishes numericPairs b6904 || distinguishes (singletonReturnSignature [32]) b6904) = true := by
  rw [baseline6904, Bool.true_or]

def b6905 : Bucket := ([4744, 391, 1500], [[10, 6, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs6905 : b6905.2.all (fun w => decide (numericShortKey w = b6905.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6905 : (mixedCheck b6905 || distinguishes numericPairs b6905) = true := by
  rw [show mixedCheck b6905 = true from (numericMixedCheck_eq b6905).symm.trans (by decide +kernel : numericMixedCheck b6905 = true), Bool.true_or]

private theorem pass6905 : (mixedCheck b6905 || distinguishes numericPairs b6905 || distinguishes (singletonReturnSignature [32]) b6905) = true := by
  rw [baseline6905, Bool.true_or]

def b6906 : Bucket := ([4744, 406, 1576], [[13, 5, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6906 : b6906.2.all (fun w => decide (numericShortKey w = b6906.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6906 : (mixedCheck b6906 || distinguishes numericPairs b6906) = true := by
  rw [show mixedCheck b6906 = true from (numericMixedCheck_eq b6906).symm.trans (by decide +kernel : numericMixedCheck b6906 = true), Bool.true_or]

private theorem pass6906 : (mixedCheck b6906 || distinguishes numericPairs b6906 || distinguishes (singletonReturnSignature [32]) b6906) = true := by
  rw [baseline6906, Bool.true_or]

def b6907 : Bucket := ([4745, 362, 1298], [[6, 6, 5, 5, 4, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs6907 : b6907.2.all (fun w => decide (numericShortKey w = b6907.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6907 : (mixedCheck b6907 || distinguishes numericPairs b6907) = true := by
  rw [show mixedCheck b6907 = true from (numericMixedCheck_eq b6907).symm.trans (by decide +kernel : numericMixedCheck b6907 = true), Bool.true_or]

private theorem pass6907 : (mixedCheck b6907 || distinguishes numericPairs b6907 || distinguishes (singletonReturnSignature [32]) b6907) = true := by
  rw [baseline6907, Bool.true_or]

def b6908 : Bucket := ([4745, 365, 1287], [[8, 7, 7, 3, 3, 3, 2, 2, 2]])

private theorem hs6908 : b6908.2.all (fun w => decide (numericShortKey w = b6908.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6908 : (mixedCheck b6908 || distinguishes numericPairs b6908) = true := by
  rw [show mixedCheck b6908 = true from (numericMixedCheck_eq b6908).symm.trans (by decide +kernel : numericMixedCheck b6908 = true), Bool.true_or]

private theorem pass6908 : (mixedCheck b6908 || distinguishes numericPairs b6908 || distinguishes (singletonReturnSignature [32]) b6908) = true := by
  rw [baseline6908, Bool.true_or]

def b6909 : Bucket := ([4745, 368, 1319], [[7, 6, 5, 4, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs6909 : b6909.2.all (fun w => decide (numericShortKey w = b6909.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6909 : (mixedCheck b6909 || distinguishes numericPairs b6909) = true := by
  rw [show mixedCheck b6909 = true from (numericMixedCheck_eq b6909).symm.trans (by decide +kernel : numericMixedCheck b6909 = true), Bool.true_or]

private theorem pass6909 : (mixedCheck b6909 || distinguishes numericPairs b6909 || distinguishes (singletonReturnSignature [32]) b6909) = true := by
  rw [baseline6909, Bool.true_or]

def b6910 : Bucket := ([4745, 389, 1459], [[10, 8, 7, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6910 : b6910.2.all (fun w => decide (numericShortKey w = b6910.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6910 : (mixedCheck b6910 || distinguishes numericPairs b6910) = true := by
  rw [show mixedCheck b6910 = true from (numericMixedCheck_eq b6910).symm.trans (by decide +kernel : numericMixedCheck b6910 = true), Bool.true_or]

private theorem pass6910 : (mixedCheck b6910 || distinguishes numericPairs b6910 || distinguishes (singletonReturnSignature [32]) b6910) = true := by
  rw [baseline6910, Bool.true_or]

def b6911 : Bucket := ([4745, 397, 1541], [[12, 4, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs6911 : b6911.2.all (fun w => decide (numericShortKey w = b6911.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6911 : (mixedCheck b6911 || distinguishes numericPairs b6911) = true := by
  rw [show mixedCheck b6911 = true from (numericMixedCheck_eq b6911).symm.trans (by decide +kernel : numericMixedCheck b6911 = true), Bool.true_or]

private theorem pass6911 : (mixedCheck b6911 || distinguishes numericPairs b6911 || distinguishes (singletonReturnSignature [32]) b6911) = true := by
  rw [baseline6911, Bool.true_or]

def chunk53 : List Bucket := [b6784, b6785, b6786, b6787, b6788, b6789, b6790, b6791, b6792, b6793, b6794, b6795, b6796, b6797, b6798, b6799, b6800, b6801, b6802, b6803, b6804, b6805, b6806, b6807, b6808, b6809, b6810, b6811, b6812, b6813, b6814, b6815, b6816, b6817, b6818, b6819, b6820, b6821, b6822, b6823, b6824, b6825, b6826, b6827, b6828, b6829, b6830, b6831, b6832, b6833, b6834, b6835, b6836, b6837, b6838, b6839, b6840, b6841, b6842, b6843, b6844, b6845, b6846, b6847, b6848, b6849, b6850, b6851, b6852, b6853, b6854, b6855, b6856, b6857, b6858, b6859, b6860, b6861, b6862, b6863, b6864, b6865, b6866, b6867, b6868, b6869, b6870, b6871, b6872, b6873, b6874, b6875, b6876, b6877, b6878, b6879, b6880, b6881, b6882, b6883, b6884, b6885, b6886, b6887, b6888, b6889, b6890, b6891, b6892, b6893, b6894, b6895, b6896, b6897, b6898, b6899, b6900, b6901, b6902, b6903, b6904, b6905, b6906, b6907, b6908, b6909, b6910, b6911]

theorem chunk53_checks : chunk53.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnSignature [32]) g) = true := by
  simp only [chunk53, List.all_cons, List.all_nil, Bool.true_and, pass6784, pass6785, pass6786, pass6787, pass6788, pass6789, pass6790, pass6791, pass6792, pass6793, pass6794, pass6795, pass6796, pass6797, pass6798, pass6799, pass6800, pass6801, pass6802, pass6803, pass6804, pass6805, pass6806, pass6807, pass6808, pass6809, pass6810, pass6811, pass6812, pass6813, pass6814, pass6815, pass6816, pass6817, pass6818, pass6819, pass6820, pass6821, pass6822, pass6823, pass6824, pass6825, pass6826, pass6827, pass6828, pass6829, pass6830, pass6831, pass6832, pass6833, pass6834, pass6835, pass6836, pass6837, pass6838, pass6839, pass6840, pass6841, pass6842, pass6843, pass6844, pass6845, pass6846, pass6847, pass6848, pass6849, pass6850, pass6851, pass6852, pass6853, pass6854, pass6855, pass6856, pass6857, pass6858, pass6859, pass6860, pass6861, pass6862, pass6863, pass6864, pass6865, pass6866, pass6867, pass6868, pass6869, pass6870, pass6871, pass6872, pass6873, pass6874, pass6875, pass6876, pass6877, pass6878, pass6879, pass6880, pass6881, pass6882, pass6883, pass6884, pass6885, pass6886, pass6887, pass6888, pass6889, pass6890, pass6891, pass6892, pass6893, pass6894, pass6895, pass6896, pass6897, pass6898, pass6899, pass6900, pass6901, pass6902, pass6903, pass6904, pass6905, pass6906, pass6907, pass6908, pass6909, pass6910, pass6911]

theorem chunk53_keys : chunk53.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk53, List.all_cons, List.all_nil, Bool.true_and, hs6784, hs6785, hs6786, hs6787, hs6788, hs6789, hs6790, hs6791, hs6792, hs6793, hs6794, hs6795, hs6796, hs6797, hs6798, hs6799, hs6800, hs6801, hs6802, hs6803, hs6804, hs6805, hs6806, hs6807, hs6808, hs6809, hs6810, hs6811, hs6812, hs6813, hs6814, hs6815, hs6816, hs6817, hs6818, hs6819, hs6820, hs6821, hs6822, hs6823, hs6824, hs6825, hs6826, hs6827, hs6828, hs6829, hs6830, hs6831, hs6832, hs6833, hs6834, hs6835, hs6836, hs6837, hs6838, hs6839, hs6840, hs6841, hs6842, hs6843, hs6844, hs6845, hs6846, hs6847, hs6848, hs6849, hs6850, hs6851, hs6852, hs6853, hs6854, hs6855, hs6856, hs6857, hs6858, hs6859, hs6860, hs6861, hs6862, hs6863, hs6864, hs6865, hs6866, hs6867, hs6868, hs6869, hs6870, hs6871, hs6872, hs6873, hs6874, hs6875, hs6876, hs6877, hs6878, hs6879, hs6880, hs6881, hs6882, hs6883, hs6884, hs6885, hs6886, hs6887, hs6888, hs6889, hs6890, hs6891, hs6892, hs6893, hs6894, hs6895, hs6896, hs6897, hs6898, hs6899, hs6900, hs6901, hs6902, hs6903, hs6904, hs6905, hs6906, hs6907, hs6908, hs6909, hs6910, hs6911]

end AllDiagrams.NumericCompact37
