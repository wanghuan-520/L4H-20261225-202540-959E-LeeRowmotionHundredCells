import ReturnFeature

import ListCornerPeriodComparison

import MemoKey

namespace AllDiagrams.NumericCompact37

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b3840 : Bucket := ([3385, 396, 1439], [[12, 5, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3840 : b3840.2.all (fun w => decide (numericShortKey w = b3840.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3840 : (mixedCheck b3840 || distinguishes numericPairs b3840) = true := by
  rw [show mixedCheck b3840 = true from (numericMixedCheck_eq b3840).symm.trans (by decide +kernel : numericMixedCheck b3840 = true), Bool.true_or]

private theorem pass3840 : (mixedCheck b3840 || distinguishes numericPairs b3840 || distinguishes (singletonReturnSignature [32]) b3840) = true := by
  rw [baseline3840, Bool.true_or]

def b3841 : Bucket := ([3385, 401, 1446], [[14, 5, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3841 : b3841.2.all (fun w => decide (numericShortKey w = b3841.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3841 : (mixedCheck b3841 || distinguishes numericPairs b3841) = true := by
  rw [show mixedCheck b3841 = true from (numericMixedCheck_eq b3841).symm.trans (by decide +kernel : numericMixedCheck b3841 = true), Bool.true_or]

private theorem pass3841 : (mixedCheck b3841 || distinguishes numericPairs b3841 || distinguishes (singletonReturnSignature [32]) b3841) = true := by
  rw [baseline3841, Bool.true_or]

def b3842 : Bucket := ([3386, 346, 1133], [[6, 4, 4, 4, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs3842 : b3842.2.all (fun w => decide (numericShortKey w = b3842.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3842 : (mixedCheck b3842 || distinguishes numericPairs b3842) = true := by
  rw [show mixedCheck b3842 = true from (numericMixedCheck_eq b3842).symm.trans (by decide +kernel : numericMixedCheck b3842 = true), Bool.true_or]

private theorem pass3842 : (mixedCheck b3842 || distinguishes numericPairs b3842 || distinguishes (singletonReturnSignature [32]) b3842) = true := by
  rw [baseline3842, Bool.true_or]

def b3843 : Bucket := ([3387, 331, 1058], [[8, 5, 5, 5, 5, 4, 3, 2], [8, 8, 7, 6, 5, 1, 1, 1]])

private theorem hs3843 : b3843.2.all (fun w => decide (numericShortKey w = b3843.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3843 : (mixedCheck b3843 || distinguishes numericPairs b3843) = true := by
  rw [show mixedCheck b3843 = true from (numericMixedCheck_eq b3843).symm.trans (by decide +kernel : numericMixedCheck b3843 = true), Bool.true_or]

private theorem pass3843 : (mixedCheck b3843 || distinguishes numericPairs b3843 || distinguishes (singletonReturnSignature [32]) b3843) = true := by
  rw [baseline3843, Bool.true_or]

def b3844 : Bucket := ([3387, 333, 1062], [[6, 6, 4, 4, 4, 4, 3, 3, 2, 1]])

private theorem hs3844 : b3844.2.all (fun w => decide (numericShortKey w = b3844.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3844 : (mixedCheck b3844 || distinguishes numericPairs b3844) = true := by
  rw [show mixedCheck b3844 = true from (numericMixedCheck_eq b3844).symm.trans (by decide +kernel : numericMixedCheck b3844 = true), Bool.true_or]

private theorem pass3844 : (mixedCheck b3844 || distinguishes numericPairs b3844 || distinguishes (singletonReturnSignature [32]) b3844) = true := by
  rw [baseline3844, Bool.true_or]

def b3845 : Bucket := ([3387, 362, 1184], [[6, 4, 4, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3845 : b3845.2.all (fun w => decide (numericShortKey w = b3845.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3845 : (mixedCheck b3845 || distinguishes numericPairs b3845) = true := by
  rw [show mixedCheck b3845 = true from (numericMixedCheck_eq b3845).symm.trans (by decide +kernel : numericMixedCheck b3845 = true), Bool.true_or]

private theorem pass3845 : (mixedCheck b3845 || distinguishes numericPairs b3845 || distinguishes (singletonReturnSignature [32]) b3845) = true := by
  rw [baseline3845, Bool.true_or]

def b3846 : Bucket := ([3387, 384, 1305], [[10, 5, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3846 : b3846.2.all (fun w => decide (numericShortKey w = b3846.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3846 : (mixedCheck b3846 || distinguishes numericPairs b3846) = true := by
  rw [show mixedCheck b3846 = true from (numericMixedCheck_eq b3846).symm.trans (by decide +kernel : numericMixedCheck b3846 = true), Bool.true_or]

private theorem pass3846 : (mixedCheck b3846 || distinguishes numericPairs b3846 || distinguishes (singletonReturnSignature [32]) b3846) = true := by
  rw [baseline3846, Bool.true_or]

def b3847 : Bucket := ([3388, 340, 1125], [[8, 4, 4, 4, 4, 4, 3, 3, 2, 1]])

private theorem hs3847 : b3847.2.all (fun w => decide (numericShortKey w = b3847.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3847 : (mixedCheck b3847 || distinguishes numericPairs b3847) = true := by
  rw [show mixedCheck b3847 = true from (numericMixedCheck_eq b3847).symm.trans (by decide +kernel : numericMixedCheck b3847 = true), Bool.true_or]

private theorem pass3847 : (mixedCheck b3847 || distinguishes numericPairs b3847 || distinguishes (singletonReturnSignature [32]) b3847) = true := by
  rw [baseline3847, Bool.true_or]

def b3848 : Bucket := ([3388, 349, 1143], [[6, 6, 6, 5, 5, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs3848 : b3848.2.all (fun w => decide (numericShortKey w = b3848.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3848 : (mixedCheck b3848 || distinguishes numericPairs b3848) = true := by
  rw [show mixedCheck b3848 = true from (numericMixedCheck_eq b3848).symm.trans (by decide +kernel : numericMixedCheck b3848 = true), Bool.true_or]

private theorem pass3848 : (mixedCheck b3848 || distinguishes numericPairs b3848 || distinguishes (singletonReturnSignature [32]) b3848) = true := by
  rw [baseline3848, Bool.true_or]

def b3849 : Bucket := ([3388, 350, 1154], [[7, 7, 7, 6, 4, 1, 1, 1, 1, 1, 1]])

private theorem hs3849 : b3849.2.all (fun w => decide (numericShortKey w = b3849.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3849 : (mixedCheck b3849 || distinguishes numericPairs b3849) = true := by
  rw [show mixedCheck b3849 = true from (numericMixedCheck_eq b3849).symm.trans (by decide +kernel : numericMixedCheck b3849 = true), Bool.true_or]

private theorem pass3849 : (mixedCheck b3849 || distinguishes numericPairs b3849 || distinguishes (singletonReturnSignature [32]) b3849) = true := by
  rw [baseline3849, Bool.true_or]

def b3850 : Bucket := ([3388, 370, 1196], [[6, 6, 5, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3850 : b3850.2.all (fun w => decide (numericShortKey w = b3850.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3850 : (mixedCheck b3850 || distinguishes numericPairs b3850) = true := by
  rw [show mixedCheck b3850 = true from (numericMixedCheck_eq b3850).symm.trans (by decide +kernel : numericMixedCheck b3850 = true), Bool.true_or]

private theorem pass3850 : (mixedCheck b3850 || distinguishes numericPairs b3850 || distinguishes (singletonReturnSignature [32]) b3850) = true := by
  rw [baseline3850, Bool.true_or]

def b3851 : Bucket := ([3389, 350, 1150], [[6, 4, 4, 4, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs3851 : b3851.2.all (fun w => decide (numericShortKey w = b3851.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3851 : (mixedCheck b3851 || distinguishes numericPairs b3851) = true := by
  rw [show mixedCheck b3851 = true from (numericMixedCheck_eq b3851).symm.trans (by decide +kernel : numericMixedCheck b3851 = true), Bool.true_or]

private theorem pass3851 : (mixedCheck b3851 || distinguishes numericPairs b3851 || distinguishes (singletonReturnSignature [32]) b3851) = true := by
  rw [baseline3851, Bool.true_or]

def b3852 : Bucket := ([3389, 357, 1199], [[7, 4, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3852 : b3852.2.all (fun w => decide (numericShortKey w = b3852.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3852 : (mixedCheck b3852 || distinguishes numericPairs b3852) = true := by
  rw [show mixedCheck b3852 = true from (numericMixedCheck_eq b3852).symm.trans (by decide +kernel : numericMixedCheck b3852 = true), Bool.true_or]

private theorem pass3852 : (mixedCheck b3852 || distinguishes numericPairs b3852 || distinguishes (singletonReturnSignature [32]) b3852) = true := by
  rw [baseline3852, Bool.true_or]

def b3853 : Bucket := ([3389, 362, 1200], [[5, 5, 5, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3853 : b3853.2.all (fun w => decide (numericShortKey w = b3853.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3853 : (mixedCheck b3853 || distinguishes numericPairs b3853) = true := by
  rw [show mixedCheck b3853 = true from (numericMixedCheck_eq b3853).symm.trans (by decide +kernel : numericMixedCheck b3853 = true), Bool.true_or]

private theorem pass3853 : (mixedCheck b3853 || distinguishes numericPairs b3853 || distinguishes (singletonReturnSignature [32]) b3853) = true := by
  rw [baseline3853, Bool.true_or]

def b3854 : Bucket := ([3389, 367, 1244], [[6, 6, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3854 : b3854.2.all (fun w => decide (numericShortKey w = b3854.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3854 : (mixedCheck b3854 || distinguishes numericPairs b3854) = true := by
  rw [show mixedCheck b3854 = true from (numericMixedCheck_eq b3854).symm.trans (by decide +kernel : numericMixedCheck b3854 = true), Bool.true_or]

private theorem pass3854 : (mixedCheck b3854 || distinguishes numericPairs b3854 || distinguishes (singletonReturnSignature [32]) b3854) = true := by
  rw [baseline3854, Bool.true_or]

def b3855 : Bucket := ([3390, 330, 1034], [[7, 7, 5, 4, 4, 4, 4, 2]])

private theorem hs3855 : b3855.2.all (fun w => decide (numericShortKey w = b3855.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3855 : (mixedCheck b3855 || distinguishes numericPairs b3855) = true := by
  rw [show mixedCheck b3855 = true from (numericMixedCheck_eq b3855).symm.trans (by decide +kernel : numericMixedCheck b3855 = true), Bool.true_or]

private theorem pass3855 : (mixedCheck b3855 || distinguishes numericPairs b3855 || distinguishes (singletonReturnSignature [32]) b3855) = true := by
  rw [baseline3855, Bool.true_or]

def b3856 : Bucket := ([3390, 371, 1211], [[7, 5, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3856 : b3856.2.all (fun w => decide (numericShortKey w = b3856.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3856 : (mixedCheck b3856 || distinguishes numericPairs b3856) = true := by
  rw [show mixedCheck b3856 = true from (numericMixedCheck_eq b3856).symm.trans (by decide +kernel : numericMixedCheck b3856 = true), Bool.true_or]

private theorem pass3856 : (mixedCheck b3856 || distinguishes numericPairs b3856 || distinguishes (singletonReturnSignature [32]) b3856) = true := by
  rw [baseline3856, Bool.true_or]

def b3857 : Bucket := ([3390, 383, 1274], [[9, 9, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3857 : b3857.2.all (fun w => decide (numericShortKey w = b3857.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3857 : (mixedCheck b3857 || distinguishes numericPairs b3857) = true := by
  rw [show mixedCheck b3857 = true from (numericMixedCheck_eq b3857).symm.trans (by decide +kernel : numericMixedCheck b3857 = true), Bool.true_or]

private theorem pass3857 : (mixedCheck b3857 || distinguishes numericPairs b3857 || distinguishes (singletonReturnSignature [32]) b3857) = true := by
  rw [baseline3857, Bool.true_or]

def b3858 : Bucket := ([3391, 325, 1000], [[7, 6, 6, 6, 5, 3, 3, 1]])

private theorem hs3858 : b3858.2.all (fun w => decide (numericShortKey w = b3858.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3858 : (mixedCheck b3858 || distinguishes numericPairs b3858) = true := by
  rw [show mixedCheck b3858 = true from (numericMixedCheck_eq b3858).symm.trans (by decide +kernel : numericMixedCheck b3858 = true), Bool.true_or]

private theorem pass3858 : (mixedCheck b3858 || distinguishes numericPairs b3858 || distinguishes (singletonReturnSignature [32]) b3858) = true := by
  rw [baseline3858, Bool.true_or]

def b3859 : Bucket := ([3391, 354, 1151], [[6, 6, 6, 5, 5, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3859 : b3859.2.all (fun w => decide (numericShortKey w = b3859.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3859 : (mixedCheck b3859 || distinguishes numericPairs b3859) = true := by
  rw [show mixedCheck b3859 = true from (numericMixedCheck_eq b3859).symm.trans (by decide +kernel : numericMixedCheck b3859 = true), Bool.true_or]

private theorem pass3859 : (mixedCheck b3859 || distinguishes numericPairs b3859 || distinguishes (singletonReturnSignature [32]) b3859) = true := by
  rw [baseline3859, Bool.true_or]

def b3860 : Bucket := ([3392, 324, 1007], [[7, 6, 5, 5, 4, 4, 4, 2]])

private theorem hs3860 : b3860.2.all (fun w => decide (numericShortKey w = b3860.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3860 : (mixedCheck b3860 || distinguishes numericPairs b3860) = true := by
  rw [show mixedCheck b3860 = true from (numericMixedCheck_eq b3860).symm.trans (by decide +kernel : numericMixedCheck b3860 = true), Bool.true_or]

private theorem pass3860 : (mixedCheck b3860 || distinguishes numericPairs b3860 || distinguishes (singletonReturnSignature [32]) b3860) = true := by
  rw [baseline3860, Bool.true_or]

def b3861 : Bucket := ([3394, 335, 1041], [[7, 7, 7, 6, 3, 3, 3, 1]])

private theorem hs3861 : b3861.2.all (fun w => decide (numericShortKey w = b3861.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3861 : (mixedCheck b3861 || distinguishes numericPairs b3861) = true := by
  rw [show mixedCheck b3861 = true from (numericMixedCheck_eq b3861).symm.trans (by decide +kernel : numericMixedCheck b3861 = true), Bool.true_or]

private theorem pass3861 : (mixedCheck b3861 || distinguishes numericPairs b3861 || distinguishes (singletonReturnSignature [32]) b3861) = true := by
  rw [baseline3861, Bool.true_or]

def b3862 : Bucket := ([3394, 369, 1210], [[7, 5, 5, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3862 : b3862.2.all (fun w => decide (numericShortKey w = b3862.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3862 : (mixedCheck b3862 || distinguishes numericPairs b3862) = true := by
  rw [show mixedCheck b3862 = true from (numericMixedCheck_eq b3862).symm.trans (by decide +kernel : numericMixedCheck b3862 = true), Bool.true_or]

private theorem pass3862 : (mixedCheck b3862 || distinguishes numericPairs b3862 || distinguishes (singletonReturnSignature [32]) b3862) = true := by
  rw [baseline3862, Bool.true_or]

def b3863 : Bucket := ([3395, 382, 1325], [[9, 4, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3863 : b3863.2.all (fun w => decide (numericShortKey w = b3863.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3863 : (mixedCheck b3863 || distinguishes numericPairs b3863) = true := by
  rw [show mixedCheck b3863 = true from (numericMixedCheck_eq b3863).symm.trans (by decide +kernel : numericMixedCheck b3863 = true), Bool.true_or]

private theorem pass3863 : (mixedCheck b3863 || distinguishes numericPairs b3863 || distinguishes (singletonReturnSignature [32]) b3863) = true := by
  rw [baseline3863, Bool.true_or]

def b3864 : Bucket := ([3395, 389, 1408], [[11, 6, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs3864 : b3864.2.all (fun w => decide (numericShortKey w = b3864.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3864 : (mixedCheck b3864 || distinguishes numericPairs b3864) = true := by
  rw [show mixedCheck b3864 = true from (numericMixedCheck_eq b3864).symm.trans (by decide +kernel : numericMixedCheck b3864 = true), Bool.true_or]

private theorem pass3864 : (mixedCheck b3864 || distinguishes numericPairs b3864 || distinguishes (singletonReturnSignature [32]) b3864) = true := by
  rw [baseline3864, Bool.true_or]

def b3865 : Bucket := ([3397, 391, 1408], [[12, 6, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs3865 : b3865.2.all (fun w => decide (numericShortKey w = b3865.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3865 : (mixedCheck b3865 || distinguishes numericPairs b3865) = true := by
  rw [show mixedCheck b3865 = true from (numericMixedCheck_eq b3865).symm.trans (by decide +kernel : numericMixedCheck b3865 = true), Bool.true_or]

private theorem pass3865 : (mixedCheck b3865 || distinguishes numericPairs b3865 || distinguishes (singletonReturnSignature [32]) b3865) = true := by
  rw [baseline3865, Bool.true_or]

def b3866 : Bucket := ([3398, 350, 1152], [[6, 6, 6, 5, 4, 4, 1, 1, 1, 1, 1, 1]])

private theorem hs3866 : b3866.2.all (fun w => decide (numericShortKey w = b3866.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3866 : (mixedCheck b3866 || distinguishes numericPairs b3866) = true := by
  rw [show mixedCheck b3866 = true from (numericMixedCheck_eq b3866).symm.trans (by decide +kernel : numericMixedCheck b3866 = true), Bool.true_or]

private theorem pass3866 : (mixedCheck b3866 || distinguishes numericPairs b3866 || distinguishes (singletonReturnSignature [32]) b3866) = true := by
  rw [baseline3866, Bool.true_or]

def b3867 : Bucket := ([3398, 365, 1241], [[7, 5, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3867 : b3867.2.all (fun w => decide (numericShortKey w = b3867.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3867 : (mixedCheck b3867 || distinguishes numericPairs b3867) = true := by
  rw [show mixedCheck b3867 = true from (numericMixedCheck_eq b3867).symm.trans (by decide +kernel : numericMixedCheck b3867 = true), Bool.true_or]

private theorem pass3867 : (mixedCheck b3867 || distinguishes numericPairs b3867 || distinguishes (singletonReturnSignature [32]) b3867) = true := by
  rw [baseline3867, Bool.true_or]

def b3868 : Bucket := ([3398, 368, 1217], [[7, 4, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3868 : b3868.2.all (fun w => decide (numericShortKey w = b3868.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3868 : (mixedCheck b3868 || distinguishes numericPairs b3868) = true := by
  rw [show mixedCheck b3868 = true from (numericMixedCheck_eq b3868).symm.trans (by decide +kernel : numericMixedCheck b3868 = true), Bool.true_or]

private theorem pass3868 : (mixedCheck b3868 || distinguishes numericPairs b3868 || distinguishes (singletonReturnSignature [32]) b3868) = true := by
  rw [baseline3868, Bool.true_or]

def b3869 : Bucket := ([3399, 367, 1197], [[6, 5, 5, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3869 : b3869.2.all (fun w => decide (numericShortKey w = b3869.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3869 : (mixedCheck b3869 || distinguishes numericPairs b3869) = true := by
  rw [show mixedCheck b3869 = true from (numericMixedCheck_eq b3869).symm.trans (by decide +kernel : numericMixedCheck b3869 = true), Bool.true_or]

private theorem pass3869 : (mixedCheck b3869 || distinguishes numericPairs b3869 || distinguishes (singletonReturnSignature [32]) b3869) = true := by
  rw [baseline3869, Bool.true_or]

def b3870 : Bucket := ([3399, 380, 1272], [[8, 7, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3870 : b3870.2.all (fun w => decide (numericShortKey w = b3870.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3870 : (mixedCheck b3870 || distinguishes numericPairs b3870) = true := by
  rw [show mixedCheck b3870 = true from (numericMixedCheck_eq b3870).symm.trans (by decide +kernel : numericMixedCheck b3870 = true), Bool.true_or]

private theorem pass3870 : (mixedCheck b3870 || distinguishes numericPairs b3870 || distinguishes (singletonReturnSignature [32]) b3870) = true := by
  rw [baseline3870, Bool.true_or]

def b3871 : Bucket := ([3400, 365, 1264], [[9, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs3871 : b3871.2.all (fun w => decide (numericShortKey w = b3871.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3871 : (mixedCheck b3871 || distinguishes numericPairs b3871) = true := by
  rw [show mixedCheck b3871 = true from (numericMixedCheck_eq b3871).symm.trans (by decide +kernel : numericMixedCheck b3871 = true), Bool.true_or]

private theorem pass3871 : (mixedCheck b3871 || distinguishes numericPairs b3871 || distinguishes (singletonReturnSignature [32]) b3871) = true := by
  rw [baseline3871, Bool.true_or]

def b3872 : Bucket := ([3400, 369, 1235], [[7, 4, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3872 : b3872.2.all (fun w => decide (numericShortKey w = b3872.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3872 : (mixedCheck b3872 || distinguishes numericPairs b3872) = true := by
  rw [show mixedCheck b3872 = true from (numericMixedCheck_eq b3872).symm.trans (by decide +kernel : numericMixedCheck b3872 = true), Bool.true_or]

private theorem pass3872 : (mixedCheck b3872 || distinguishes numericPairs b3872 || distinguishes (singletonReturnSignature [32]) b3872) = true := by
  rw [baseline3872, Bool.true_or]

def b3873 : Bucket := ([3400, 376, 1276], [[7, 7, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3873 : b3873.2.all (fun w => decide (numericShortKey w = b3873.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3873 : (mixedCheck b3873 || distinguishes numericPairs b3873) = true := by
  rw [show mixedCheck b3873 = true from (numericMixedCheck_eq b3873).symm.trans (by decide +kernel : numericMixedCheck b3873 = true), Bool.true_or]

private theorem pass3873 : (mixedCheck b3873 || distinguishes numericPairs b3873 || distinguishes (singletonReturnSignature [32]) b3873) = true := by
  rw [baseline3873, Bool.true_or]

def b3874 : Bucket := ([3401, 347, 1163], [[8, 4, 3, 3, 3, 3, 3, 3, 2, 2, 2, 1]])

private theorem hs3874 : b3874.2.all (fun w => decide (numericShortKey w = b3874.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3874 : (mixedCheck b3874 || distinguishes numericPairs b3874) = true := by
  rw [show mixedCheck b3874 = true from (numericMixedCheck_eq b3874).symm.trans (by decide +kernel : numericMixedCheck b3874 = true), Bool.true_or]

private theorem pass3874 : (mixedCheck b3874 || distinguishes numericPairs b3874 || distinguishes (singletonReturnSignature [32]) b3874) = true := by
  rw [baseline3874, Bool.true_or]

def b3875 : Bucket := ([3402, 333, 1080], [[8, 6, 6, 6, 6, 1, 1, 1, 1, 1]])

private theorem hs3875 : b3875.2.all (fun w => decide (numericShortKey w = b3875.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3875 : (mixedCheck b3875 || distinguishes numericPairs b3875) = true := by
  rw [show mixedCheck b3875 = true from (numericMixedCheck_eq b3875).symm.trans (by decide +kernel : numericMixedCheck b3875 = true), Bool.true_or]

private theorem pass3875 : (mixedCheck b3875 || distinguishes numericPairs b3875 || distinguishes (singletonReturnSignature [32]) b3875) = true := by
  rw [baseline3875, Bool.true_or]

def b3876 : Bucket := ([3402, 339, 1090], [[6, 5, 4, 4, 4, 4, 4, 1, 1, 1, 1, 1, 1]])

private theorem hs3876 : b3876.2.all (fun w => decide (numericShortKey w = b3876.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3876 : (mixedCheck b3876 || distinguishes numericPairs b3876) = true := by
  rw [show mixedCheck b3876 = true from (numericMixedCheck_eq b3876).symm.trans (by decide +kernel : numericMixedCheck b3876 = true), Bool.true_or]

private theorem pass3876 : (mixedCheck b3876 || distinguishes numericPairs b3876 || distinguishes (singletonReturnSignature [32]) b3876) = true := by
  rw [baseline3876, Bool.true_or]

def b3877 : Bucket := ([3402, 374, 1265], [[9, 6, 6, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3877 : b3877.2.all (fun w => decide (numericShortKey w = b3877.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3877 : (mixedCheck b3877 || distinguishes numericPairs b3877) = true := by
  rw [show mixedCheck b3877 = true from (numericMixedCheck_eq b3877).symm.trans (by decide +kernel : numericMixedCheck b3877 = true), Bool.true_or]

private theorem pass3877 : (mixedCheck b3877 || distinguishes numericPairs b3877 || distinguishes (singletonReturnSignature [32]) b3877) = true := by
  rw [baseline3877, Bool.true_or]

def b3878 : Bucket := ([3402, 397, 1385], [[13, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3878 : b3878.2.all (fun w => decide (numericShortKey w = b3878.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3878 : (mixedCheck b3878 || distinguishes numericPairs b3878) = true := by
  rw [show mixedCheck b3878 = true from (numericMixedCheck_eq b3878).symm.trans (by decide +kernel : numericMixedCheck b3878 = true), Bool.true_or]

private theorem pass3878 : (mixedCheck b3878 || distinguishes numericPairs b3878 || distinguishes (singletonReturnSignature [32]) b3878) = true := by
  rw [baseline3878, Bool.true_or]

def b3879 : Bucket := ([3403, 346, 1143], [[9, 5, 3, 3, 3, 3, 3, 3, 3, 2]])

private theorem hs3879 : b3879.2.all (fun w => decide (numericShortKey w = b3879.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3879 : (mixedCheck b3879 || distinguishes numericPairs b3879) = true := by
  rw [show mixedCheck b3879 = true from (numericMixedCheck_eq b3879).symm.trans (by decide +kernel : numericMixedCheck b3879 = true), Bool.true_or]

private theorem pass3879 : (mixedCheck b3879 || distinguishes numericPairs b3879 || distinguishes (singletonReturnSignature [32]) b3879) = true := by
  rw [baseline3879, Bool.true_or]

def b3880 : Bucket := ([3403, 359, 1208], [[6, 5, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3880 : b3880.2.all (fun w => decide (numericShortKey w = b3880.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3880 : (mixedCheck b3880 || distinguishes numericPairs b3880) = true := by
  rw [show mixedCheck b3880 = true from (numericMixedCheck_eq b3880).symm.trans (by decide +kernel : numericMixedCheck b3880 = true), Bool.true_or]

private theorem pass3880 : (mixedCheck b3880 || distinguishes numericPairs b3880 || distinguishes (singletonReturnSignature [32]) b3880) = true := by
  rw [baseline3880, Bool.true_or]

def b3881 : Bucket := ([3403, 372, 1209], [[6, 6, 6, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3881 : b3881.2.all (fun w => decide (numericShortKey w = b3881.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3881 : (mixedCheck b3881 || distinguishes numericPairs b3881) = true := by
  rw [show mixedCheck b3881 = true from (numericMixedCheck_eq b3881).symm.trans (by decide +kernel : numericMixedCheck b3881 = true), Bool.true_or]

private theorem pass3881 : (mixedCheck b3881 || distinguishes numericPairs b3881 || distinguishes (singletonReturnSignature [32]) b3881) = true := by
  rw [baseline3881, Bool.true_or]

def b3882 : Bucket := ([3403, 376, 1246], [[9, 6, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3882 : b3882.2.all (fun w => decide (numericShortKey w = b3882.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3882 : (mixedCheck b3882 || distinguishes numericPairs b3882) = true := by
  rw [show mixedCheck b3882 = true from (numericMixedCheck_eq b3882).symm.trans (by decide +kernel : numericMixedCheck b3882 = true), Bool.true_or]

private theorem pass3882 : (mixedCheck b3882 || distinguishes numericPairs b3882 || distinguishes (singletonReturnSignature [32]) b3882) = true := by
  rw [baseline3882, Bool.true_or]

def b3883 : Bucket := ([3404, 334, 1068], [[6, 6, 6, 5, 5, 4, 2, 1, 1, 1]])

private theorem hs3883 : b3883.2.all (fun w => decide (numericShortKey w = b3883.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3883 : (mixedCheck b3883 || distinguishes numericPairs b3883) = true := by
  rw [show mixedCheck b3883 = true from (numericMixedCheck_eq b3883).symm.trans (by decide +kernel : numericMixedCheck b3883 = true), Bool.true_or]

private theorem pass3883 : (mixedCheck b3883 || distinguishes numericPairs b3883 || distinguishes (singletonReturnSignature [32]) b3883) = true := by
  rw [baseline3883, Bool.true_or]

def b3884 : Bucket := ([3404, 355, 1200], [[9, 9, 8, 5, 1, 1, 1, 1, 1, 1]])

private theorem hs3884 : b3884.2.all (fun w => decide (numericShortKey w = b3884.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3884 : (mixedCheck b3884 || distinguishes numericPairs b3884) = true := by
  rw [show mixedCheck b3884 = true from (numericMixedCheck_eq b3884).symm.trans (by decide +kernel : numericMixedCheck b3884 = true), Bool.true_or]

private theorem pass3884 : (mixedCheck b3884 || distinguishes numericPairs b3884 || distinguishes (singletonReturnSignature [32]) b3884) = true := by
  rw [baseline3884, Bool.true_or]

def b3885 : Bucket := ([3405, 337, 1064], [[7, 7, 7, 5, 5, 2, 2, 2]])

private theorem hs3885 : b3885.2.all (fun w => decide (numericShortKey w = b3885.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3885 : (mixedCheck b3885 || distinguishes numericPairs b3885) = true := by
  rw [show mixedCheck b3885 = true from (numericMixedCheck_eq b3885).symm.trans (by decide +kernel : numericMixedCheck b3885 = true), Bool.true_or]

private theorem pass3885 : (mixedCheck b3885 || distinguishes numericPairs b3885 || distinguishes (singletonReturnSignature [32]) b3885) = true := by
  rw [baseline3885, Bool.true_or]

def b3886 : Bucket := ([3405, 346, 1147], [[6, 5, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs3886 : b3886.2.all (fun w => decide (numericShortKey w = b3886.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3886 : (mixedCheck b3886 || distinguishes numericPairs b3886) = true := by
  rw [show mixedCheck b3886 = true from (numericMixedCheck_eq b3886).symm.trans (by decide +kernel : numericMixedCheck b3886 = true), Bool.true_or]

private theorem pass3886 : (mixedCheck b3886 || distinguishes numericPairs b3886 || distinguishes (singletonReturnSignature [32]) b3886) = true := by
  rw [baseline3886, Bool.true_or]

def b3887 : Bucket := ([3405, 352, 1165], [[8, 5, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs3887 : b3887.2.all (fun w => decide (numericShortKey w = b3887.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3887 : (mixedCheck b3887 || distinguishes numericPairs b3887) = true := by
  rw [show mixedCheck b3887 = true from (numericMixedCheck_eq b3887).symm.trans (by decide +kernel : numericMixedCheck b3887 = true), Bool.true_or]

private theorem pass3887 : (mixedCheck b3887 || distinguishes numericPairs b3887 || distinguishes (singletonReturnSignature [32]) b3887) = true := by
  rw [baseline3887, Bool.true_or]

def b3888 : Bucket := ([3405, 355, 1200], [[6, 6, 3, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs3888 : b3888.2.all (fun w => decide (numericShortKey w = b3888.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3888 : (mixedCheck b3888 || distinguishes numericPairs b3888) = true := by
  rw [show mixedCheck b3888 = true from (numericMixedCheck_eq b3888).symm.trans (by decide +kernel : numericMixedCheck b3888 = true), Bool.true_or]

private theorem pass3888 : (mixedCheck b3888 || distinguishes numericPairs b3888 || distinguishes (singletonReturnSignature [32]) b3888) = true := by
  rw [baseline3888, Bool.true_or]

def b3889 : Bucket := ([3405, 392, 1339], [[12, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3889 : b3889.2.all (fun w => decide (numericShortKey w = b3889.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3889 : (mixedCheck b3889 || distinguishes numericPairs b3889) = true := by
  rw [show mixedCheck b3889 = true from (numericMixedCheck_eq b3889).symm.trans (by decide +kernel : numericMixedCheck b3889 = true), Bool.true_or]

private theorem pass3889 : (mixedCheck b3889 || distinguishes numericPairs b3889 || distinguishes (singletonReturnSignature [32]) b3889) = true := by
  rw [baseline3889, Bool.true_or]

def b3890 : Bucket := ([3406, 377, 1281], [[8, 8, 6, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3890 : b3890.2.all (fun w => decide (numericShortKey w = b3890.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3890 : (mixedCheck b3890 || distinguishes numericPairs b3890) = true := by
  rw [show mixedCheck b3890 = true from (numericMixedCheck_eq b3890).symm.trans (by decide +kernel : numericMixedCheck b3890 = true), Bool.true_or]

private theorem pass3890 : (mixedCheck b3890 || distinguishes numericPairs b3890 || distinguishes (singletonReturnSignature [32]) b3890) = true := by
  rw [baseline3890, Bool.true_or]

def b3891 : Bucket := ([3407, 344, 1144], [[8, 4, 4, 4, 4, 3, 3, 3, 2, 2]])

private theorem hs3891 : b3891.2.all (fun w => decide (numericShortKey w = b3891.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3891 : (mixedCheck b3891 || distinguishes numericPairs b3891) = true := by
  rw [show mixedCheck b3891 = true from (numericMixedCheck_eq b3891).symm.trans (by decide +kernel : numericMixedCheck b3891 = true), Bool.true_or]

private theorem pass3891 : (mixedCheck b3891 || distinguishes numericPairs b3891 || distinguishes (singletonReturnSignature [32]) b3891) = true := by
  rw [baseline3891, Bool.true_or]

def b3892 : Bucket := ([3408, 340, 1110], [[6, 6, 4, 4, 4, 4, 4, 1, 1, 1, 1, 1]])

private theorem hs3892 : b3892.2.all (fun w => decide (numericShortKey w = b3892.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3892 : (mixedCheck b3892 || distinguishes numericPairs b3892) = true := by
  rw [show mixedCheck b3892 = true from (numericMixedCheck_eq b3892).symm.trans (by decide +kernel : numericMixedCheck b3892 = true), Bool.true_or]

private theorem pass3892 : (mixedCheck b3892 || distinguishes numericPairs b3892 || distinguishes (singletonReturnSignature [32]) b3892) = true := by
  rw [baseline3892, Bool.true_or]

def b3893 : Bucket := ([3408, 355, 1175], [[7, 7, 3, 3, 3, 3, 3, 2, 2, 2, 2]])

private theorem hs3893 : b3893.2.all (fun w => decide (numericShortKey w = b3893.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3893 : (mixedCheck b3893 || distinguishes numericPairs b3893) = true := by
  rw [show mixedCheck b3893 = true from (numericMixedCheck_eq b3893).symm.trans (by decide +kernel : numericMixedCheck b3893 = true), Bool.true_or]

private theorem pass3893 : (mixedCheck b3893 || distinguishes numericPairs b3893 || distinguishes (singletonReturnSignature [32]) b3893) = true := by
  rw [baseline3893, Bool.true_or]

def b3894 : Bucket := ([3408, 355, 1203], [[9, 9, 7, 6, 1, 1, 1, 1, 1, 1]])

private theorem hs3894 : b3894.2.all (fun w => decide (numericShortKey w = b3894.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3894 : (mixedCheck b3894 || distinguishes numericPairs b3894) = true := by
  rw [show mixedCheck b3894 = true from (numericMixedCheck_eq b3894).symm.trans (by decide +kernel : numericMixedCheck b3894 = true), Bool.true_or]

private theorem pass3894 : (mixedCheck b3894 || distinguishes numericPairs b3894 || distinguishes (singletonReturnSignature [32]) b3894) = true := by
  rw [baseline3894, Bool.true_or]

def b3895 : Bucket := ([3409, 344, 1081], [[6, 5, 5, 5, 4, 2, 2, 2, 2, 2, 2]])

private theorem hs3895 : b3895.2.all (fun w => decide (numericShortKey w = b3895.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3895 : (mixedCheck b3895 || distinguishes numericPairs b3895) = true := by
  rw [show mixedCheck b3895 = true from (numericMixedCheck_eq b3895).symm.trans (by decide +kernel : numericMixedCheck b3895 = true), Bool.true_or]

private theorem pass3895 : (mixedCheck b3895 || distinguishes numericPairs b3895 || distinguishes (singletonReturnSignature [32]) b3895) = true := by
  rw [baseline3895, Bool.true_or]

def b3896 : Bucket := ([3409, 357, 1167], [[6, 6, 6, 6, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3896 : b3896.2.all (fun w => decide (numericShortKey w = b3896.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3896 : (mixedCheck b3896 || distinguishes numericPairs b3896) = true := by
  rw [show mixedCheck b3896 = true from (numericMixedCheck_eq b3896).symm.trans (by decide +kernel : numericMixedCheck b3896 = true), Bool.true_or]

private theorem pass3896 : (mixedCheck b3896 || distinguishes numericPairs b3896 || distinguishes (singletonReturnSignature [32]) b3896) = true := by
  rw [baseline3896, Bool.true_or]

def b3897 : Bucket := ([3409, 369, 1273], [[10, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs3897 : b3897.2.all (fun w => decide (numericShortKey w = b3897.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3897 : (mixedCheck b3897 || distinguishes numericPairs b3897) = true := by
  rw [show mixedCheck b3897 = true from (numericMixedCheck_eq b3897).symm.trans (by decide +kernel : numericMixedCheck b3897 = true), Bool.true_or]

private theorem pass3897 : (mixedCheck b3897 || distinguishes numericPairs b3897 || distinguishes (singletonReturnSignature [32]) b3897) = true := by
  rw [baseline3897, Bool.true_or]

def b3898 : Bucket := ([3409, 390, 1327], [[10, 9, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3898 : b3898.2.all (fun w => decide (numericShortKey w = b3898.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3898 : (mixedCheck b3898 || distinguishes numericPairs b3898) = true := by
  rw [show mixedCheck b3898 = true from (numericMixedCheck_eq b3898).symm.trans (by decide +kernel : numericMixedCheck b3898 = true), Bool.true_or]

private theorem pass3898 : (mixedCheck b3898 || distinguishes numericPairs b3898 || distinguishes (singletonReturnSignature [32]) b3898) = true := by
  rw [baseline3898, Bool.true_or]

def b3899 : Bucket := ([3411, 366, 1179], [[6, 5, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3899 : b3899.2.all (fun w => decide (numericShortKey w = b3899.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3899 : (mixedCheck b3899 || distinguishes numericPairs b3899) = true := by
  rw [show mixedCheck b3899 = true from (numericMixedCheck_eq b3899).symm.trans (by decide +kernel : numericMixedCheck b3899 = true), Bool.true_or]

private theorem pass3899 : (mixedCheck b3899 || distinguishes numericPairs b3899 || distinguishes (singletonReturnSignature [32]) b3899) = true := by
  rw [baseline3899, Bool.true_or]

def b3900 : Bucket := ([3411, 366, 1211], [[7, 5, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3900 : b3900.2.all (fun w => decide (numericShortKey w = b3900.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3900 : (mixedCheck b3900 || distinguishes numericPairs b3900) = true := by
  rw [show mixedCheck b3900 = true from (numericMixedCheck_eq b3900).symm.trans (by decide +kernel : numericMixedCheck b3900 = true), Bool.true_or]

private theorem pass3900 : (mixedCheck b3900 || distinguishes numericPairs b3900 || distinguishes (singletonReturnSignature [32]) b3900) = true := by
  rw [baseline3900, Bool.true_or]

def b3901 : Bucket := ([3413, 365, 1243], [[6, 6, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3901 : b3901.2.all (fun w => decide (numericShortKey w = b3901.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3901 : (mixedCheck b3901 || distinguishes numericPairs b3901) = true := by
  rw [show mixedCheck b3901 = true from (numericMixedCheck_eq b3901).symm.trans (by decide +kernel : numericMixedCheck b3901 = true), Bool.true_or]

private theorem pass3901 : (mixedCheck b3901 || distinguishes numericPairs b3901 || distinguishes (singletonReturnSignature [32]) b3901) = true := by
  rw [baseline3901, Bool.true_or]

def b3902 : Bucket := ([3414, 334, 1055], [[7, 7, 6, 6, 5, 2, 2, 2]])

private theorem hs3902 : b3902.2.all (fun w => decide (numericShortKey w = b3902.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3902 : (mixedCheck b3902 || distinguishes numericPairs b3902) = true := by
  rw [show mixedCheck b3902 = true from (numericMixedCheck_eq b3902).symm.trans (by decide +kernel : numericMixedCheck b3902 = true), Bool.true_or]

private theorem pass3902 : (mixedCheck b3902 || distinguishes numericPairs b3902 || distinguishes (singletonReturnSignature [32]) b3902) = true := by
  rw [baseline3902, Bool.true_or]

def b3903 : Bucket := ([3415, 337, 1107], [[7, 4, 4, 4, 4, 4, 3, 3, 2, 1, 1]])

private theorem hs3903 : b3903.2.all (fun w => decide (numericShortKey w = b3903.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3903 : (mixedCheck b3903 || distinguishes numericPairs b3903) = true := by
  rw [show mixedCheck b3903 = true from (numericMixedCheck_eq b3903).symm.trans (by decide +kernel : numericMixedCheck b3903 = true), Bool.true_or]

private theorem pass3903 : (mixedCheck b3903 || distinguishes numericPairs b3903 || distinguishes (singletonReturnSignature [32]) b3903) = true := by
  rw [baseline3903, Bool.true_or]

def b3904 : Bucket := ([3415, 355, 1172], [[5, 5, 4, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs3904 : b3904.2.all (fun w => decide (numericShortKey w = b3904.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3904 : (mixedCheck b3904 || distinguishes numericPairs b3904) = true := by
  rw [show mixedCheck b3904 = true from (numericMixedCheck_eq b3904).symm.trans (by decide +kernel : numericMixedCheck b3904 = true), Bool.true_or]

private theorem pass3904 : (mixedCheck b3904 || distinguishes numericPairs b3904 || distinguishes (singletonReturnSignature [32]) b3904) = true := by
  rw [baseline3904, Bool.true_or]

def b3905 : Bucket := ([3416, 325, 1029], [[7, 7, 6, 6, 6, 2, 1, 1, 1]])

private theorem hs3905 : b3905.2.all (fun w => decide (numericShortKey w = b3905.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3905 : (mixedCheck b3905 || distinguishes numericPairs b3905) = true := by
  rw [show mixedCheck b3905 = true from (numericMixedCheck_eq b3905).symm.trans (by decide +kernel : numericMixedCheck b3905 = true), Bool.true_or]

private theorem pass3905 : (mixedCheck b3905 || distinguishes numericPairs b3905 || distinguishes (singletonReturnSignature [32]) b3905) = true := by
  rw [baseline3905, Bool.true_or]

def b3906 : Bucket := ([3416, 338, 1077], [[6, 6, 6, 6, 4, 3, 3, 1, 1, 1]])

private theorem hs3906 : b3906.2.all (fun w => decide (numericShortKey w = b3906.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3906 : (mixedCheck b3906 || distinguishes numericPairs b3906) = true := by
  rw [show mixedCheck b3906 = true from (numericMixedCheck_eq b3906).symm.trans (by decide +kernel : numericMixedCheck b3906 = true), Bool.true_or]

private theorem pass3906 : (mixedCheck b3906 || distinguishes numericPairs b3906 || distinguishes (singletonReturnSignature [32]) b3906) = true := by
  rw [baseline3906, Bool.true_or]

def b3907 : Bucket := ([3416, 347, 1105], [[6, 6, 6, 5, 4, 2, 2, 2, 2, 2]])

private theorem hs3907 : b3907.2.all (fun w => decide (numericShortKey w = b3907.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3907 : (mixedCheck b3907 || distinguishes numericPairs b3907) = true := by
  rw [show mixedCheck b3907 = true from (numericMixedCheck_eq b3907).symm.trans (by decide +kernel : numericMixedCheck b3907 = true), Bool.true_or]

private theorem pass3907 : (mixedCheck b3907 || distinguishes numericPairs b3907 || distinguishes (singletonReturnSignature [32]) b3907) = true := by
  rw [baseline3907, Bool.true_or]

def b3908 : Bucket := ([3416, 353, 1155], [[6, 4, 4, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3908 : b3908.2.all (fun w => decide (numericShortKey w = b3908.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3908 : (mixedCheck b3908 || distinguishes numericPairs b3908) = true := by
  rw [show mixedCheck b3908 = true from (numericMixedCheck_eq b3908).symm.trans (by decide +kernel : numericMixedCheck b3908 = true), Bool.true_or]

private theorem pass3908 : (mixedCheck b3908 || distinguishes numericPairs b3908 || distinguishes (singletonReturnSignature [32]) b3908) = true := by
  rw [baseline3908, Bool.true_or]

def b3909 : Bucket := ([3416, 381, 1255], [[8, 7, 6, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3909 : b3909.2.all (fun w => decide (numericShortKey w = b3909.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3909 : (mixedCheck b3909 || distinguishes numericPairs b3909) = true := by
  rw [show mixedCheck b3909 = true from (numericMixedCheck_eq b3909).symm.trans (by decide +kernel : numericMixedCheck b3909 = true), Bool.true_or]

private theorem pass3909 : (mixedCheck b3909 || distinguishes numericPairs b3909 || distinguishes (singletonReturnSignature [32]) b3909) = true := by
  rw [baseline3909, Bool.true_or]

def b3910 : Bucket := ([3417, 364, 1163], [[6, 5, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3910 : b3910.2.all (fun w => decide (numericShortKey w = b3910.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3910 : (mixedCheck b3910 || distinguishes numericPairs b3910) = true := by
  rw [show mixedCheck b3910 = true from (numericMixedCheck_eq b3910).symm.trans (by decide +kernel : numericMixedCheck b3910 = true), Bool.true_or]

private theorem pass3910 : (mixedCheck b3910 || distinguishes numericPairs b3910 || distinguishes (singletonReturnSignature [32]) b3910) = true := by
  rw [baseline3910, Bool.true_or]

def b3911 : Bucket := ([3417, 400, 1449], [[14, 5, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1], [14, 8, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3911 : b3911.2.all (fun w => decide (numericShortKey w = b3911.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3911 : (mixedCheck b3911 || distinguishes numericPairs b3911) = true := by
  rw [show mixedCheck b3911 = true from (numericMixedCheck_eq b3911).symm.trans (by decide +kernel : numericMixedCheck b3911 = true), Bool.true_or]

private theorem pass3911 : (mixedCheck b3911 || distinguishes numericPairs b3911 || distinguishes (singletonReturnSignature [32]) b3911) = true := by
  rw [baseline3911, Bool.true_or]

def b3912 : Bucket := ([3418, 323, 1015], [[7, 5, 5, 4, 4, 4, 4, 3, 1]])

private theorem hs3912 : b3912.2.all (fun w => decide (numericShortKey w = b3912.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3912 : (mixedCheck b3912 || distinguishes numericPairs b3912) = true := by
  rw [show mixedCheck b3912 = true from (numericMixedCheck_eq b3912).symm.trans (by decide +kernel : numericMixedCheck b3912 = true), Bool.true_or]

private theorem pass3912 : (mixedCheck b3912 || distinguishes numericPairs b3912 || distinguishes (singletonReturnSignature [32]) b3912) = true := by
  rw [baseline3912, Bool.true_or]

def b3913 : Bucket := ([3418, 385, 1261], [[9, 9, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3913 : b3913.2.all (fun w => decide (numericShortKey w = b3913.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3913 : (mixedCheck b3913 || distinguishes numericPairs b3913) = true := by
  rw [show mixedCheck b3913 = true from (numericMixedCheck_eq b3913).symm.trans (by decide +kernel : numericMixedCheck b3913 = true), Bool.true_or]

private theorem pass3913 : (mixedCheck b3913 || distinguishes numericPairs b3913 || distinguishes (singletonReturnSignature [32]) b3913) = true := by
  rw [baseline3913, Bool.true_or]

def b3914 : Bucket := ([3419, 375, 1244], [[7, 7, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3914 : b3914.2.all (fun w => decide (numericShortKey w = b3914.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3914 : (mixedCheck b3914 || distinguishes numericPairs b3914) = true := by
  rw [show mixedCheck b3914 = true from (numericMixedCheck_eq b3914).symm.trans (by decide +kernel : numericMixedCheck b3914 = true), Bool.true_or]

private theorem pass3914 : (mixedCheck b3914 || distinguishes numericPairs b3914 || distinguishes (singletonReturnSignature [32]) b3914) = true := by
  rw [baseline3914, Bool.true_or]

def b3915 : Bucket := ([3419, 381, 1258], [[8, 7, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3915 : b3915.2.all (fun w => decide (numericShortKey w = b3915.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3915 : (mixedCheck b3915 || distinguishes numericPairs b3915) = true := by
  rw [show mixedCheck b3915 = true from (numericMixedCheck_eq b3915).symm.trans (by decide +kernel : numericMixedCheck b3915 = true), Bool.true_or]

private theorem pass3915 : (mixedCheck b3915 || distinguishes numericPairs b3915 || distinguishes (singletonReturnSignature [32]) b3915) = true := by
  rw [baseline3915, Bool.true_or]

def b3916 : Bucket := ([3420, 328, 1021], [[7, 6, 5, 5, 4, 4, 3, 3]])

private theorem hs3916 : b3916.2.all (fun w => decide (numericShortKey w = b3916.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3916 : (mixedCheck b3916 || distinguishes numericPairs b3916) = true := by
  rw [show mixedCheck b3916 = true from (numericMixedCheck_eq b3916).symm.trans (by decide +kernel : numericMixedCheck b3916 = true), Bool.true_or]

private theorem pass3916 : (mixedCheck b3916 || distinguishes numericPairs b3916 || distinguishes (singletonReturnSignature [32]) b3916) = true := by
  rw [baseline3916, Bool.true_or]

def b3917 : Bucket := ([3420, 339, 1120], [[7, 4, 4, 4, 4, 4, 4, 2, 1, 1, 1, 1]])

private theorem hs3917 : b3917.2.all (fun w => decide (numericShortKey w = b3917.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3917 : (mixedCheck b3917 || distinguishes numericPairs b3917) = true := by
  rw [show mixedCheck b3917 = true from (numericMixedCheck_eq b3917).symm.trans (by decide +kernel : numericMixedCheck b3917 = true), Bool.true_or]

private theorem pass3917 : (mixedCheck b3917 || distinguishes numericPairs b3917 || distinguishes (singletonReturnSignature [32]) b3917) = true := by
  rw [baseline3917, Bool.true_or]

def b3918 : Bucket := ([3420, 343, 1127], [[7, 4, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs3918 : b3918.2.all (fun w => decide (numericShortKey w = b3918.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3918 : (mixedCheck b3918 || distinguishes numericPairs b3918) = true := by
  rw [show mixedCheck b3918 = true from (numericMixedCheck_eq b3918).symm.trans (by decide +kernel : numericMixedCheck b3918 = true), Bool.true_or]

private theorem pass3918 : (mixedCheck b3918 || distinguishes numericPairs b3918 || distinguishes (singletonReturnSignature [32]) b3918) = true := by
  rw [baseline3918, Bool.true_or]

def b3919 : Bucket := ([3420, 393, 1414], [[11, 9, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs3919 : b3919.2.all (fun w => decide (numericShortKey w = b3919.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3919 : (mixedCheck b3919 || distinguishes numericPairs b3919) = true := by
  rw [show mixedCheck b3919 = true from (numericMixedCheck_eq b3919).symm.trans (by decide +kernel : numericMixedCheck b3919 = true), Bool.true_or]

private theorem pass3919 : (mixedCheck b3919 || distinguishes numericPairs b3919 || distinguishes (singletonReturnSignature [32]) b3919) = true := by
  rw [baseline3919, Bool.true_or]

def b3920 : Bucket := ([3421, 334, 1050], [[7, 7, 5, 4, 4, 4, 3, 3]])

private theorem hs3920 : b3920.2.all (fun w => decide (numericShortKey w = b3920.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3920 : (mixedCheck b3920 || distinguishes numericPairs b3920) = true := by
  rw [show mixedCheck b3920 = true from (numericMixedCheck_eq b3920).symm.trans (by decide +kernel : numericMixedCheck b3920 = true), Bool.true_or]

private theorem pass3920 : (mixedCheck b3920 || distinguishes numericPairs b3920 || distinguishes (singletonReturnSignature [32]) b3920) = true := by
  rw [baseline3920, Bool.true_or]

def b3921 : Bucket := ([3422, 326, 1005], [[7, 6, 6, 6, 4, 4, 3, 1]])

private theorem hs3921 : b3921.2.all (fun w => decide (numericShortKey w = b3921.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3921 : (mixedCheck b3921 || distinguishes numericPairs b3921) = true := by
  rw [show mixedCheck b3921 = true from (numericMixedCheck_eq b3921).symm.trans (by decide +kernel : numericMixedCheck b3921 = true), Bool.true_or]

private theorem pass3921 : (mixedCheck b3921 || distinguishes numericPairs b3921 || distinguishes (singletonReturnSignature [32]) b3921) = true := by
  rw [baseline3921, Bool.true_or]

def b3922 : Bucket := ([3422, 373, 1198], [[10, 10, 3, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs3922 : b3922.2.all (fun w => decide (numericShortKey w = b3922.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3922 : (mixedCheck b3922 || distinguishes numericPairs b3922) = true := by
  rw [show mixedCheck b3922 = true from (numericMixedCheck_eq b3922).symm.trans (by decide +kernel : numericMixedCheck b3922 = true), Bool.true_or]

private theorem pass3922 : (mixedCheck b3922 || distinguishes numericPairs b3922 || distinguishes (singletonReturnSignature [32]) b3922) = true := by
  rw [baseline3922, Bool.true_or]

def b3923 : Bucket := ([3423, 346, 1145], [[7, 5, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs3923 : b3923.2.all (fun w => decide (numericShortKey w = b3923.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3923 : (mixedCheck b3923 || distinguishes numericPairs b3923) = true := by
  rw [show mixedCheck b3923 = true from (numericMixedCheck_eq b3923).symm.trans (by decide +kernel : numericMixedCheck b3923 = true), Bool.true_or]

private theorem pass3923 : (mixedCheck b3923 || distinguishes numericPairs b3923 || distinguishes (singletonReturnSignature [32]) b3923) = true := by
  rw [baseline3923, Bool.true_or]

def b3924 : Bucket := ([3423, 373, 1234], [[8, 6, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3924 : b3924.2.all (fun w => decide (numericShortKey w = b3924.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3924 : (mixedCheck b3924 || distinguishes numericPairs b3924) = true := by
  rw [show mixedCheck b3924 = true from (numericMixedCheck_eq b3924).symm.trans (by decide +kernel : numericMixedCheck b3924 = true), Bool.true_or]

private theorem pass3924 : (mixedCheck b3924 || distinguishes numericPairs b3924 || distinguishes (singletonReturnSignature [32]) b3924) = true := by
  rw [baseline3924, Bool.true_or]

def b3925 : Bucket := ([3423, 395, 1375], [[12, 5, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3925 : b3925.2.all (fun w => decide (numericShortKey w = b3925.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3925 : (mixedCheck b3925 || distinguishes numericPairs b3925) = true := by
  rw [show mixedCheck b3925 = true from (numericMixedCheck_eq b3925).symm.trans (by decide +kernel : numericMixedCheck b3925 = true), Bool.true_or]

private theorem pass3925 : (mixedCheck b3925 || distinguishes numericPairs b3925 || distinguishes (singletonReturnSignature [32]) b3925) = true := by
  rw [baseline3925, Bool.true_or]

def b3926 : Bucket := ([3424, 333, 1053], [[7, 7, 7, 7, 3, 3, 1, 1, 1]])

private theorem hs3926 : b3926.2.all (fun w => decide (numericShortKey w = b3926.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3926 : (mixedCheck b3926 || distinguishes numericPairs b3926) = true := by
  rw [show mixedCheck b3926 = true from (numericMixedCheck_eq b3926).symm.trans (by decide +kernel : numericMixedCheck b3926 = true), Bool.true_or]

private theorem pass3926 : (mixedCheck b3926 || distinguishes numericPairs b3926 || distinguishes (singletonReturnSignature [32]) b3926) = true := by
  rw [baseline3926, Bool.true_or]

def b3927 : Bucket := ([3424, 340, 1072], [[7, 7, 5, 3, 3, 3, 3, 3, 3]])

private theorem hs3927 : b3927.2.all (fun w => decide (numericShortKey w = b3927.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3927 : (mixedCheck b3927 || distinguishes numericPairs b3927) = true := by
  rw [show mixedCheck b3927 = true from (numericMixedCheck_eq b3927).symm.trans (by decide +kernel : numericMixedCheck b3927 = true), Bool.true_or]

private theorem pass3927 : (mixedCheck b3927 || distinguishes numericPairs b3927 || distinguishes (singletonReturnSignature [32]) b3927) = true := by
  rw [baseline3927, Bool.true_or]

def b3928 : Bucket := ([3424, 385, 1326], [[11, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3928 : b3928.2.all (fun w => decide (numericShortKey w = b3928.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3928 : (mixedCheck b3928 || distinguishes numericPairs b3928) = true := by
  rw [show mixedCheck b3928 = true from (numericMixedCheck_eq b3928).symm.trans (by decide +kernel : numericMixedCheck b3928 = true), Bool.true_or]

private theorem pass3928 : (mixedCheck b3928 || distinguishes numericPairs b3928 || distinguishes (singletonReturnSignature [32]) b3928) = true := by
  rw [baseline3928, Bool.true_or]

def b3929 : Bucket := ([3426, 358, 1164], [[6, 5, 5, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3929 : b3929.2.all (fun w => decide (numericShortKey w = b3929.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3929 : (mixedCheck b3929 || distinguishes numericPairs b3929) = true := by
  rw [show mixedCheck b3929 = true from (numericMixedCheck_eq b3929).symm.trans (by decide +kernel : numericMixedCheck b3929 = true), Bool.true_or]

private theorem pass3929 : (mixedCheck b3929 || distinguishes numericPairs b3929 || distinguishes (singletonReturnSignature [32]) b3929) = true := by
  rw [baseline3929, Bool.true_or]

def b3930 : Bucket := ([3426, 379, 1259], [[7, 7, 6, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3930 : b3930.2.all (fun w => decide (numericShortKey w = b3930.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3930 : (mixedCheck b3930 || distinguishes numericPairs b3930) = true := by
  rw [show mixedCheck b3930 = true from (numericMixedCheck_eq b3930).symm.trans (by decide +kernel : numericMixedCheck b3930 = true), Bool.true_or]

private theorem pass3930 : (mixedCheck b3930 || distinguishes numericPairs b3930 || distinguishes (singletonReturnSignature [32]) b3930) = true := by
  rw [baseline3930, Bool.true_or]

def b3931 : Bucket := ([3427, 391, 1423], [[10, 7, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs3931 : b3931.2.all (fun w => decide (numericShortKey w = b3931.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3931 : (mixedCheck b3931 || distinguishes numericPairs b3931) = true := by
  rw [show mixedCheck b3931 = true from (numericMixedCheck_eq b3931).symm.trans (by decide +kernel : numericMixedCheck b3931 = true), Bool.true_or]

private theorem pass3931 : (mixedCheck b3931 || distinguishes numericPairs b3931 || distinguishes (singletonReturnSignature [32]) b3931) = true := by
  rw [baseline3931, Bool.true_or]

def b3932 : Bucket := ([3428, 384, 1286], [[10, 6, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3932 : b3932.2.all (fun w => decide (numericShortKey w = b3932.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3932 : (mixedCheck b3932 || distinguishes numericPairs b3932) = true := by
  rw [show mixedCheck b3932 = true from (numericMixedCheck_eq b3932).symm.trans (by decide +kernel : numericMixedCheck b3932 = true), Bool.true_or]

private theorem pass3932 : (mixedCheck b3932 || distinguishes numericPairs b3932 || distinguishes (singletonReturnSignature [32]) b3932) = true := by
  rw [baseline3932, Bool.true_or]

def b3933 : Bucket := ([3428, 395, 1435], [[11, 6, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3933 : b3933.2.all (fun w => decide (numericShortKey w = b3933.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3933 : (mixedCheck b3933 || distinguishes numericPairs b3933) = true := by
  rw [show mixedCheck b3933 = true from (numericMixedCheck_eq b3933).symm.trans (by decide +kernel : numericMixedCheck b3933 = true), Bool.true_or]

private theorem pass3933 : (mixedCheck b3933 || distinguishes numericPairs b3933 || distinguishes (singletonReturnSignature [32]) b3933) = true := by
  rw [baseline3933, Bool.true_or]

def b3934 : Bucket := ([3430, 349, 1166], [[6, 5, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs3934 : b3934.2.all (fun w => decide (numericShortKey w = b3934.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3934 : (mixedCheck b3934 || distinguishes numericPairs b3934) = true := by
  rw [show mixedCheck b3934 = true from (numericMixedCheck_eq b3934).symm.trans (by decide +kernel : numericMixedCheck b3934 = true), Bool.true_or]

private theorem pass3934 : (mixedCheck b3934 || distinguishes numericPairs b3934 || distinguishes (singletonReturnSignature [32]) b3934) = true := by
  rw [baseline3934, Bool.true_or]

def b3935 : Bucket := ([3430, 370, 1210], [[7, 5, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3935 : b3935.2.all (fun w => decide (numericShortKey w = b3935.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3935 : (mixedCheck b3935 || distinguishes numericPairs b3935) = true := by
  rw [show mixedCheck b3935 = true from (numericMixedCheck_eq b3935).symm.trans (by decide +kernel : numericMixedCheck b3935 = true), Bool.true_or]

private theorem pass3935 : (mixedCheck b3935 || distinguishes numericPairs b3935 || distinguishes (singletonReturnSignature [32]) b3935) = true := by
  rw [baseline3935, Bool.true_or]

def b3936 : Bucket := ([3430, 399, 1454], [[13, 5, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3936 : b3936.2.all (fun w => decide (numericShortKey w = b3936.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3936 : (mixedCheck b3936 || distinguishes numericPairs b3936) = true := by
  rw [show mixedCheck b3936 = true from (numericMixedCheck_eq b3936).symm.trans (by decide +kernel : numericMixedCheck b3936 = true), Bool.true_or]

private theorem pass3936 : (mixedCheck b3936 || distinguishes numericPairs b3936 || distinguishes (singletonReturnSignature [32]) b3936) = true := by
  rw [baseline3936, Bool.true_or]

def b3937 : Bucket := ([3431, 392, 1333], [[12, 6, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3937 : b3937.2.all (fun w => decide (numericShortKey w = b3937.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3937 : (mixedCheck b3937 || distinguishes numericPairs b3937) = true := by
  rw [show mixedCheck b3937 = true from (numericMixedCheck_eq b3937).symm.trans (by decide +kernel : numericMixedCheck b3937 = true), Bool.true_or]

private theorem pass3937 : (mixedCheck b3937 || distinguishes numericPairs b3937 || distinguishes (singletonReturnSignature [32]) b3937) = true := by
  rw [baseline3937, Bool.true_or]

def b3938 : Bucket := ([3431, 395, 1423], [[11, 9, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3938 : b3938.2.all (fun w => decide (numericShortKey w = b3938.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3938 : (mixedCheck b3938 || distinguishes numericPairs b3938) = true := by
  rw [show mixedCheck b3938 = true from (numericMixedCheck_eq b3938).symm.trans (by decide +kernel : numericMixedCheck b3938 = true), Bool.true_or]

private theorem pass3938 : (mixedCheck b3938 || distinguishes numericPairs b3938 || distinguishes (singletonReturnSignature [32]) b3938) = true := by
  rw [baseline3938, Bool.true_or]

def b3939 : Bucket := ([3432, 337, 1062], [[6, 5, 4, 4, 4, 4, 2, 2, 2, 2, 2]])

private theorem hs3939 : b3939.2.all (fun w => decide (numericShortKey w = b3939.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3939 : (mixedCheck b3939 || distinguishes numericPairs b3939) = true := by
  rw [show mixedCheck b3939 = true from (numericMixedCheck_eq b3939).symm.trans (by decide +kernel : numericMixedCheck b3939 = true), Bool.true_or]

private theorem pass3939 : (mixedCheck b3939 || distinguishes numericPairs b3939 || distinguishes (singletonReturnSignature [32]) b3939) = true := by
  rw [baseline3939, Bool.true_or]

def b3940 : Bucket := ([3433, 364, 1246], [[7, 5, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3940 : b3940.2.all (fun w => decide (numericShortKey w = b3940.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3940 : (mixedCheck b3940 || distinguishes numericPairs b3940) = true := by
  rw [show mixedCheck b3940 = true from (numericMixedCheck_eq b3940).symm.trans (by decide +kernel : numericMixedCheck b3940 = true), Bool.true_or]

private theorem pass3940 : (mixedCheck b3940 || distinguishes numericPairs b3940 || distinguishes (singletonReturnSignature [32]) b3940) = true := by
  rw [baseline3940, Bool.true_or]

def b3941 : Bucket := ([3433, 389, 1335], [[10, 7, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3941 : b3941.2.all (fun w => decide (numericShortKey w = b3941.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3941 : (mixedCheck b3941 || distinguishes numericPairs b3941) = true := by
  rw [show mixedCheck b3941 = true from (numericMixedCheck_eq b3941).symm.trans (by decide +kernel : numericMixedCheck b3941 = true), Bool.true_or]

private theorem pass3941 : (mixedCheck b3941 || distinguishes numericPairs b3941 || distinguishes (singletonReturnSignature [32]) b3941) = true := by
  rw [baseline3941, Bool.true_or]

def b3942 : Bucket := ([3434, 335, 1044], [[7, 7, 7, 4, 4, 4, 3, 1]])

private theorem hs3942 : b3942.2.all (fun w => decide (numericShortKey w = b3942.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3942 : (mixedCheck b3942 || distinguishes numericPairs b3942) = true := by
  rw [show mixedCheck b3942 = true from (numericMixedCheck_eq b3942).symm.trans (by decide +kernel : numericMixedCheck b3942 = true), Bool.true_or]

private theorem pass3942 : (mixedCheck b3942 || distinguishes numericPairs b3942 || distinguishes (singletonReturnSignature [32]) b3942) = true := by
  rw [baseline3942, Bool.true_or]

def b3943 : Bucket := ([3435, 355, 1178], [[5, 5, 5, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs3943 : b3943.2.all (fun w => decide (numericShortKey w = b3943.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3943 : (mixedCheck b3943 || distinguishes numericPairs b3943) = true := by
  rw [show mixedCheck b3943 = true from (numericMixedCheck_eq b3943).symm.trans (by decide +kernel : numericMixedCheck b3943 = true), Bool.true_or]

private theorem pass3943 : (mixedCheck b3943 || distinguishes numericPairs b3943 || distinguishes (singletonReturnSignature [32]) b3943) = true := by
  rw [baseline3943, Bool.true_or]

def b3944 : Bucket := ([3435, 373, 1301], [[8, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3944 : b3944.2.all (fun w => decide (numericShortKey w = b3944.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3944 : (mixedCheck b3944 || distinguishes numericPairs b3944) = true := by
  rw [show mixedCheck b3944 = true from (numericMixedCheck_eq b3944).symm.trans (by decide +kernel : numericMixedCheck b3944 = true), Bool.true_or]

private theorem pass3944 : (mixedCheck b3944 || distinguishes numericPairs b3944 || distinguishes (singletonReturnSignature [32]) b3944) = true := by
  rw [baseline3944, Bool.true_or]

def b3945 : Bucket := ([3435, 382, 1265], [[8, 8, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3945 : b3945.2.all (fun w => decide (numericShortKey w = b3945.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3945 : (mixedCheck b3945 || distinguishes numericPairs b3945) = true := by
  rw [show mixedCheck b3945 = true from (numericMixedCheck_eq b3945).symm.trans (by decide +kernel : numericMixedCheck b3945 = true), Bool.true_or]

private theorem pass3945 : (mixedCheck b3945 || distinguishes numericPairs b3945 || distinguishes (singletonReturnSignature [32]) b3945) = true := by
  rw [baseline3945, Bool.true_or]

def b3946 : Bucket := ([3436, 343, 1123], [[6, 4, 4, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs3946 : b3946.2.all (fun w => decide (numericShortKey w = b3946.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3946 : (mixedCheck b3946 || distinguishes numericPairs b3946) = true := by
  rw [show mixedCheck b3946 = true from (numericMixedCheck_eq b3946).symm.trans (by decide +kernel : numericMixedCheck b3946 = true), Bool.true_or]

private theorem pass3946 : (mixedCheck b3946 || distinguishes numericPairs b3946 || distinguishes (singletonReturnSignature [32]) b3946) = true := by
  rw [baseline3946, Bool.true_or]

def b3947 : Bucket := ([3436, 382, 1288], [[12, 11, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3947 : b3947.2.all (fun w => decide (numericShortKey w = b3947.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3947 : (mixedCheck b3947 || distinguishes numericPairs b3947) = true := by
  rw [show mixedCheck b3947 = true from (numericMixedCheck_eq b3947).symm.trans (by decide +kernel : numericMixedCheck b3947 = true), Bool.true_or]

private theorem pass3947 : (mixedCheck b3947 || distinguishes numericPairs b3947 || distinguishes (singletonReturnSignature [32]) b3947) = true := by
  rw [baseline3947, Bool.true_or]

def b3948 : Bucket := ([3437, 349, 1154], [[5, 5, 4, 4, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs3948 : b3948.2.all (fun w => decide (numericShortKey w = b3948.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3948 : (mixedCheck b3948 || distinguishes numericPairs b3948) = true := by
  rw [show mixedCheck b3948 = true from (numericMixedCheck_eq b3948).symm.trans (by decide +kernel : numericMixedCheck b3948 = true), Bool.true_or]

private theorem pass3948 : (mixedCheck b3948 || distinguishes numericPairs b3948 || distinguishes (singletonReturnSignature [32]) b3948) = true := by
  rw [baseline3948, Bool.true_or]

def b3949 : Bucket := ([3437, 354, 1146], [[6, 5, 5, 5, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs3949 : b3949.2.all (fun w => decide (numericShortKey w = b3949.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3949 : (mixedCheck b3949 || distinguishes numericPairs b3949) = true := by
  rw [show mixedCheck b3949 = true from (numericMixedCheck_eq b3949).symm.trans (by decide +kernel : numericMixedCheck b3949 = true), Bool.true_or]

private theorem pass3949 : (mixedCheck b3949 || distinguishes numericPairs b3949 || distinguishes (singletonReturnSignature [32]) b3949) = true := by
  rw [baseline3949, Bool.true_or]

def b3950 : Bucket := ([3437, 369, 1220], [[7, 6, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3950 : b3950.2.all (fun w => decide (numericShortKey w = b3950.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3950 : (mixedCheck b3950 || distinguishes numericPairs b3950) = true := by
  rw [show mixedCheck b3950 = true from (numericMixedCheck_eq b3950).symm.trans (by decide +kernel : numericMixedCheck b3950 = true), Bool.true_or]

private theorem pass3950 : (mixedCheck b3950 || distinguishes numericPairs b3950 || distinguishes (singletonReturnSignature [32]) b3950) = true := by
  rw [baseline3950, Bool.true_or]

def b3951 : Bucket := ([3437, 384, 1271], [[9, 7, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3951 : b3951.2.all (fun w => decide (numericShortKey w = b3951.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3951 : (mixedCheck b3951 || distinguishes numericPairs b3951) = true := by
  rw [show mixedCheck b3951 = true from (numericMixedCheck_eq b3951).symm.trans (by decide +kernel : numericMixedCheck b3951 = true), Bool.true_or]

private theorem pass3951 : (mixedCheck b3951 || distinguishes numericPairs b3951 || distinguishes (singletonReturnSignature [32]) b3951) = true := by
  rw [baseline3951, Bool.true_or]

def b3952 : Bucket := ([3437, 393, 1431], [[10, 7, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3952 : b3952.2.all (fun w => decide (numericShortKey w = b3952.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3952 : (mixedCheck b3952 || distinguishes numericPairs b3952) = true := by
  rw [show mixedCheck b3952 = true from (numericMixedCheck_eq b3952).symm.trans (by decide +kernel : numericMixedCheck b3952 = true), Bool.true_or]

private theorem pass3952 : (mixedCheck b3952 || distinguishes numericPairs b3952 || distinguishes (singletonReturnSignature [32]) b3952) = true := by
  rw [baseline3952, Bool.true_or]

def b3953 : Bucket := ([3438, 345, 1110], [[7, 7, 7, 7, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs3953 : b3953.2.all (fun w => decide (numericShortKey w = b3953.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3953 : (mixedCheck b3953 || distinguishes numericPairs b3953) = true := by
  rw [show mixedCheck b3953 = true from (numericMixedCheck_eq b3953).symm.trans (by decide +kernel : numericMixedCheck b3953 = true), Bool.true_or]

private theorem pass3953 : (mixedCheck b3953 || distinguishes numericPairs b3953 || distinguishes (singletonReturnSignature [32]) b3953) = true := by
  rw [baseline3953, Bool.true_or]

def b3954 : Bucket := ([3438, 355, 1151], [[6, 6, 5, 5, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs3954 : b3954.2.all (fun w => decide (numericShortKey w = b3954.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3954 : (mixedCheck b3954 || distinguishes numericPairs b3954) = true := by
  rw [show mixedCheck b3954 = true from (numericMixedCheck_eq b3954).symm.trans (by decide +kernel : numericMixedCheck b3954 = true), Bool.true_or]

private theorem pass3954 : (mixedCheck b3954 || distinguishes numericPairs b3954 || distinguishes (singletonReturnSignature [32]) b3954) = true := by
  rw [baseline3954, Bool.true_or]

def b3955 : Bucket := ([3438, 397, 1393], [[13, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3955 : b3955.2.all (fun w => decide (numericShortKey w = b3955.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3955 : (mixedCheck b3955 || distinguishes numericPairs b3955) = true := by
  rw [show mixedCheck b3955 = true from (numericMixedCheck_eq b3955).symm.trans (by decide +kernel : numericMixedCheck b3955 = true), Bool.true_or]

private theorem pass3955 : (mixedCheck b3955 || distinguishes numericPairs b3955 || distinguishes (singletonReturnSignature [32]) b3955) = true := by
  rw [baseline3955, Bool.true_or]

def b3956 : Bucket := ([3439, 350, 1133], [[6, 5, 5, 4, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs3956 : b3956.2.all (fun w => decide (numericShortKey w = b3956.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3956 : (mixedCheck b3956 || distinguishes numericPairs b3956) = true := by
  rw [show mixedCheck b3956 = true from (numericMixedCheck_eq b3956).symm.trans (by decide +kernel : numericMixedCheck b3956 = true), Bool.true_or]

private theorem pass3956 : (mixedCheck b3956 || distinguishes numericPairs b3956 || distinguishes (singletonReturnSignature [32]) b3956) = true := by
  rw [baseline3956, Bool.true_or]

def b3957 : Bucket := ([3441, 373, 1224], [[8, 6, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3957 : b3957.2.all (fun w => decide (numericShortKey w = b3957.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3957 : (mixedCheck b3957 || distinguishes numericPairs b3957) = true := by
  rw [show mixedCheck b3957 = true from (numericMixedCheck_eq b3957).symm.trans (by decide +kernel : numericMixedCheck b3957 = true), Bool.true_or]

private theorem pass3957 : (mixedCheck b3957 || distinguishes numericPairs b3957 || distinguishes (singletonReturnSignature [32]) b3957) = true := by
  rw [baseline3957, Bool.true_or]

def b3958 : Bucket := ([3442, 327, 1034], [[7, 6, 6, 6, 5, 4, 1, 1, 1]])

private theorem hs3958 : b3958.2.all (fun w => decide (numericShortKey w = b3958.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3958 : (mixedCheck b3958 || distinguishes numericPairs b3958) = true := by
  rw [show mixedCheck b3958 = true from (numericMixedCheck_eq b3958).symm.trans (by decide +kernel : numericMixedCheck b3958 = true), Bool.true_or]

private theorem pass3958 : (mixedCheck b3958 || distinguishes numericPairs b3958 || distinguishes (singletonReturnSignature [32]) b3958) = true := by
  rw [baseline3958, Bool.true_or]

def b3959 : Bucket := ([3443, 367, 1230], [[7, 5, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3959 : b3959.2.all (fun w => decide (numericShortKey w = b3959.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3959 : (mixedCheck b3959 || distinguishes numericPairs b3959) = true := by
  rw [show mixedCheck b3959 = true from (numericMixedCheck_eq b3959).symm.trans (by decide +kernel : numericMixedCheck b3959 = true), Bool.true_or]

private theorem pass3959 : (mixedCheck b3959 || distinguishes numericPairs b3959 || distinguishes (singletonReturnSignature [32]) b3959) = true := by
  rw [baseline3959, Bool.true_or]

def b3960 : Bucket := ([3444, 343, 1127], [[7, 4, 4, 4, 4, 3, 3, 2, 2, 2, 2]])

private theorem hs3960 : b3960.2.all (fun w => decide (numericShortKey w = b3960.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3960 : (mixedCheck b3960 || distinguishes numericPairs b3960) = true := by
  rw [show mixedCheck b3960 = true from (numericMixedCheck_eq b3960).symm.trans (by decide +kernel : numericMixedCheck b3960 = true), Bool.true_or]

private theorem pass3960 : (mixedCheck b3960 || distinguishes numericPairs b3960 || distinguishes (singletonReturnSignature [32]) b3960) = true := by
  rw [baseline3960, Bool.true_or]

def b3961 : Bucket := ([3444, 360, 1180], [[6, 6, 6, 6, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs3961 : b3961.2.all (fun w => decide (numericShortKey w = b3961.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3961 : (mixedCheck b3961 || distinguishes numericPairs b3961) = true := by
  rw [show mixedCheck b3961 = true from (numericMixedCheck_eq b3961).symm.trans (by decide +kernel : numericMixedCheck b3961 = true), Bool.true_or]

private theorem pass3961 : (mixedCheck b3961 || distinguishes numericPairs b3961 || distinguishes (singletonReturnSignature [32]) b3961) = true := by
  rw [baseline3961, Bool.true_or]

def b3962 : Bucket := ([3444, 390, 1318], [[11, 7, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3962 : b3962.2.all (fun w => decide (numericShortKey w = b3962.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3962 : (mixedCheck b3962 || distinguishes numericPairs b3962) = true := by
  rw [show mixedCheck b3962 = true from (numericMixedCheck_eq b3962).symm.trans (by decide +kernel : numericMixedCheck b3962 = true), Bool.true_or]

private theorem pass3962 : (mixedCheck b3962 || distinguishes numericPairs b3962 || distinguishes (singletonReturnSignature [32]) b3962) = true := by
  rw [baseline3962, Bool.true_or]

def b3963 : Bucket := ([3445, 338, 1070], [[7, 7, 7, 6, 4, 2, 2, 2]])

private theorem hs3963 : b3963.2.all (fun w => decide (numericShortKey w = b3963.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3963 : (mixedCheck b3963 || distinguishes numericPairs b3963) = true := by
  rw [show mixedCheck b3963 = true from (numericMixedCheck_eq b3963).symm.trans (by decide +kernel : numericMixedCheck b3963 = true), Bool.true_or]

private theorem pass3963 : (mixedCheck b3963 || distinguishes numericPairs b3963 || distinguishes (singletonReturnSignature [32]) b3963) = true := by
  rw [baseline3963, Bool.true_or]

def b3964 : Bucket := ([3445, 350, 1168], [[8, 4, 4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs3964 : b3964.2.all (fun w => decide (numericShortKey w = b3964.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3964 : (mixedCheck b3964 || distinguishes numericPairs b3964) = true := by
  rw [show mixedCheck b3964 = true from (numericMixedCheck_eq b3964).symm.trans (by decide +kernel : numericMixedCheck b3964 = true), Bool.true_or]

private theorem pass3964 : (mixedCheck b3964 || distinguishes numericPairs b3964 || distinguishes (singletonReturnSignature [32]) b3964) = true := by
  rw [baseline3964, Bool.true_or]

def b3965 : Bucket := ([3446, 337, 1061], [[8, 7, 7, 7, 2, 2, 2, 2], [8, 8, 4, 4, 4, 4, 4, 1]])

private theorem hs3965 : b3965.2.all (fun w => decide (numericShortKey w = b3965.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3965 : (mixedCheck b3965 || distinguishes numericPairs b3965) = true := by
  rw [show mixedCheck b3965 = true from (numericMixedCheck_eq b3965).symm.trans (by decide +kernel : numericMixedCheck b3965 = true), Bool.true_or]

private theorem pass3965 : (mixedCheck b3965 || distinguishes numericPairs b3965 || distinguishes (singletonReturnSignature [32]) b3965) = true := by
  rw [baseline3965, Bool.true_or]

def b3966 : Bucket := ([3447, 353, 1174], [[7, 7, 3, 3, 3, 3, 3, 3, 2, 2, 1]])

private theorem hs3966 : b3966.2.all (fun w => decide (numericShortKey w = b3966.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3966 : (mixedCheck b3966 || distinguishes numericPairs b3966) = true := by
  rw [show mixedCheck b3966 = true from (numericMixedCheck_eq b3966).symm.trans (by decide +kernel : numericMixedCheck b3966 = true), Bool.true_or]

private theorem pass3966 : (mixedCheck b3966 || distinguishes numericPairs b3966 || distinguishes (singletonReturnSignature [32]) b3966) = true := by
  rw [baseline3966, Bool.true_or]

def b3967 : Bucket := ([3448, 357, 1159], [[6, 6, 6, 4, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs3967 : b3967.2.all (fun w => decide (numericShortKey w = b3967.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3967 : (mixedCheck b3967 || distinguishes numericPairs b3967) = true := by
  rw [show mixedCheck b3967 = true from (numericMixedCheck_eq b3967).symm.trans (by decide +kernel : numericMixedCheck b3967 = true), Bool.true_or]

private theorem pass3967 : (mixedCheck b3967 || distinguishes numericPairs b3967 || distinguishes (singletonReturnSignature [32]) b3967) = true := by
  rw [baseline3967, Bool.true_or]

def chunk30 : List Bucket := [b3840, b3841, b3842, b3843, b3844, b3845, b3846, b3847, b3848, b3849, b3850, b3851, b3852, b3853, b3854, b3855, b3856, b3857, b3858, b3859, b3860, b3861, b3862, b3863, b3864, b3865, b3866, b3867, b3868, b3869, b3870, b3871, b3872, b3873, b3874, b3875, b3876, b3877, b3878, b3879, b3880, b3881, b3882, b3883, b3884, b3885, b3886, b3887, b3888, b3889, b3890, b3891, b3892, b3893, b3894, b3895, b3896, b3897, b3898, b3899, b3900, b3901, b3902, b3903, b3904, b3905, b3906, b3907, b3908, b3909, b3910, b3911, b3912, b3913, b3914, b3915, b3916, b3917, b3918, b3919, b3920, b3921, b3922, b3923, b3924, b3925, b3926, b3927, b3928, b3929, b3930, b3931, b3932, b3933, b3934, b3935, b3936, b3937, b3938, b3939, b3940, b3941, b3942, b3943, b3944, b3945, b3946, b3947, b3948, b3949, b3950, b3951, b3952, b3953, b3954, b3955, b3956, b3957, b3958, b3959, b3960, b3961, b3962, b3963, b3964, b3965, b3966, b3967]

theorem chunk30_checks : chunk30.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnSignature [32]) g) = true := by
  simp only [chunk30, List.all_cons, List.all_nil, Bool.true_and, pass3840, pass3841, pass3842, pass3843, pass3844, pass3845, pass3846, pass3847, pass3848, pass3849, pass3850, pass3851, pass3852, pass3853, pass3854, pass3855, pass3856, pass3857, pass3858, pass3859, pass3860, pass3861, pass3862, pass3863, pass3864, pass3865, pass3866, pass3867, pass3868, pass3869, pass3870, pass3871, pass3872, pass3873, pass3874, pass3875, pass3876, pass3877, pass3878, pass3879, pass3880, pass3881, pass3882, pass3883, pass3884, pass3885, pass3886, pass3887, pass3888, pass3889, pass3890, pass3891, pass3892, pass3893, pass3894, pass3895, pass3896, pass3897, pass3898, pass3899, pass3900, pass3901, pass3902, pass3903, pass3904, pass3905, pass3906, pass3907, pass3908, pass3909, pass3910, pass3911, pass3912, pass3913, pass3914, pass3915, pass3916, pass3917, pass3918, pass3919, pass3920, pass3921, pass3922, pass3923, pass3924, pass3925, pass3926, pass3927, pass3928, pass3929, pass3930, pass3931, pass3932, pass3933, pass3934, pass3935, pass3936, pass3937, pass3938, pass3939, pass3940, pass3941, pass3942, pass3943, pass3944, pass3945, pass3946, pass3947, pass3948, pass3949, pass3950, pass3951, pass3952, pass3953, pass3954, pass3955, pass3956, pass3957, pass3958, pass3959, pass3960, pass3961, pass3962, pass3963, pass3964, pass3965, pass3966, pass3967]

theorem chunk30_keys : chunk30.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk30, List.all_cons, List.all_nil, Bool.true_and, hs3840, hs3841, hs3842, hs3843, hs3844, hs3845, hs3846, hs3847, hs3848, hs3849, hs3850, hs3851, hs3852, hs3853, hs3854, hs3855, hs3856, hs3857, hs3858, hs3859, hs3860, hs3861, hs3862, hs3863, hs3864, hs3865, hs3866, hs3867, hs3868, hs3869, hs3870, hs3871, hs3872, hs3873, hs3874, hs3875, hs3876, hs3877, hs3878, hs3879, hs3880, hs3881, hs3882, hs3883, hs3884, hs3885, hs3886, hs3887, hs3888, hs3889, hs3890, hs3891, hs3892, hs3893, hs3894, hs3895, hs3896, hs3897, hs3898, hs3899, hs3900, hs3901, hs3902, hs3903, hs3904, hs3905, hs3906, hs3907, hs3908, hs3909, hs3910, hs3911, hs3912, hs3913, hs3914, hs3915, hs3916, hs3917, hs3918, hs3919, hs3920, hs3921, hs3922, hs3923, hs3924, hs3925, hs3926, hs3927, hs3928, hs3929, hs3930, hs3931, hs3932, hs3933, hs3934, hs3935, hs3936, hs3937, hs3938, hs3939, hs3940, hs3941, hs3942, hs3943, hs3944, hs3945, hs3946, hs3947, hs3948, hs3949, hs3950, hs3951, hs3952, hs3953, hs3954, hs3955, hs3956, hs3957, hs3958, hs3959, hs3960, hs3961, hs3962, hs3963, hs3964, hs3965, hs3966, hs3967]

end AllDiagrams.NumericCompact37
