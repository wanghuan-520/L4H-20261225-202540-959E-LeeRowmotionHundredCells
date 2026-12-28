import ReturnFeature

import ListCornerPeriodComparison

import MemoKey

namespace AllDiagrams.NumericCompact37

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b9856 : Bucket := ([6357, 376, 1470], [[8, 6, 4, 4, 4, 3, 2, 2, 2, 1, 1]])

private theorem hs9856 : b9856.2.all (fun w => decide (numericShortKey w = b9856.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9856 : (mixedCheck b9856 || distinguishes numericPairs b9856) = true := by
  rw [show mixedCheck b9856 = true from (numericMixedCheck_eq b9856).symm.trans (by decide +kernel : numericMixedCheck b9856 = true), Bool.true_or]

private theorem pass9856 : (mixedCheck b9856 || distinguishes numericPairs b9856 || distinguishes (singletonReturnSignature [32]) b9856) = true := by
  rw [baseline9856, Bool.true_or]

def b9857 : Bucket := ([6357, 380, 1489], [[8, 7, 5, 3, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs9857 : b9857.2.all (fun w => decide (numericShortKey w = b9857.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9857 : (mixedCheck b9857 || distinguishes numericPairs b9857) = true := by
  rw [show mixedCheck b9857 = true from (numericMixedCheck_eq b9857).symm.trans (by decide +kernel : numericMixedCheck b9857 = true), Bool.true_or]

private theorem pass9857 : (mixedCheck b9857 || distinguishes numericPairs b9857 || distinguishes (singletonReturnSignature [32]) b9857) = true := by
  rw [baseline9857, Bool.true_or]

def b9858 : Bucket := ([6358, 375, 1459], [[8, 6, 6, 5, 4, 2, 2, 1, 1, 1, 1]])

private theorem hs9858 : b9858.2.all (fun w => decide (numericShortKey w = b9858.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9858 : (mixedCheck b9858 || distinguishes numericPairs b9858) = true := by
  rw [show mixedCheck b9858 = true from (numericMixedCheck_eq b9858).symm.trans (by decide +kernel : numericMixedCheck b9858 = true), Bool.true_or]

private theorem pass9858 : (mixedCheck b9858 || distinguishes numericPairs b9858 || distinguishes (singletonReturnSignature [32]) b9858) = true := by
  rw [baseline9858, Bool.true_or]

def b9859 : Bucket := ([6359, 385, 1509], [[9, 9, 5, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs9859 : b9859.2.all (fun w => decide (numericShortKey w = b9859.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9859 : (mixedCheck b9859 || distinguishes numericPairs b9859) = true := by
  rw [show mixedCheck b9859 = true from (numericMixedCheck_eq b9859).symm.trans (by decide +kernel : numericMixedCheck b9859 = true), Bool.true_or]

private theorem pass9859 : (mixedCheck b9859 || distinguishes numericPairs b9859 || distinguishes (singletonReturnSignature [32]) b9859) = true := by
  rw [baseline9859, Bool.true_or]

def b9860 : Bucket := ([6359, 409, 1705], [[12, 7, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9860 : b9860.2.all (fun w => decide (numericShortKey w = b9860.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9860 : (mixedCheck b9860 || distinguishes numericPairs b9860) = true := by
  rw [show mixedCheck b9860 = true from (numericMixedCheck_eq b9860).symm.trans (by decide +kernel : numericMixedCheck b9860 = true), Bool.true_or]

private theorem pass9860 : (mixedCheck b9860 || distinguishes numericPairs b9860 || distinguishes (singletonReturnSignature [32]) b9860) = true := by
  rw [baseline9860, Bool.true_or]

def b9861 : Bucket := ([6361, 401, 1615], [[10, 9, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9861 : b9861.2.all (fun w => decide (numericShortKey w = b9861.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9861 : (mixedCheck b9861 || distinguishes numericPairs b9861) = true := by
  rw [show mixedCheck b9861 = true from (numericMixedCheck_eq b9861).symm.trans (by decide +kernel : numericMixedCheck b9861 = true), Bool.true_or]

private theorem pass9861 : (mixedCheck b9861 || distinguishes numericPairs b9861 || distinguishes (singletonReturnSignature [32]) b9861) = true := by
  rw [baseline9861, Bool.true_or]

def b9862 : Bucket := ([6362, 387, 1526], [[8, 8, 6, 4, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9862 : b9862.2.all (fun w => decide (numericShortKey w = b9862.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9862 : (mixedCheck b9862 || distinguishes numericPairs b9862) = true := by
  rw [show mixedCheck b9862 = true from (numericMixedCheck_eq b9862).symm.trans (by decide +kernel : numericMixedCheck b9862 = true), Bool.true_or]

private theorem pass9862 : (mixedCheck b9862 || distinguishes numericPairs b9862 || distinguishes (singletonReturnSignature [32]) b9862) = true := by
  rw [baseline9862, Bool.true_or]

def b9863 : Bucket := ([6362, 399, 1607], [[9, 6, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9863 : b9863.2.all (fun w => decide (numericShortKey w = b9863.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9863 : (mixedCheck b9863 || distinguishes numericPairs b9863) = true := by
  rw [show mixedCheck b9863 = true from (numericMixedCheck_eq b9863).symm.trans (by decide +kernel : numericMixedCheck b9863 = true), Bool.true_or]

private theorem pass9863 : (mixedCheck b9863 || distinguishes numericPairs b9863 || distinguishes (singletonReturnSignature [32]) b9863) = true := by
  rw [baseline9863, Bool.true_or]

def b9864 : Bucket := ([6362, 401, 1647], [[10, 5, 5, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9864 : b9864.2.all (fun w => decide (numericShortKey w = b9864.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9864 : (mixedCheck b9864 || distinguishes numericPairs b9864) = true := by
  rw [show mixedCheck b9864 = true from (numericMixedCheck_eq b9864).symm.trans (by decide +kernel : numericMixedCheck b9864 = true), Bool.true_or]

private theorem pass9864 : (mixedCheck b9864 || distinguishes numericPairs b9864 || distinguishes (singletonReturnSignature [32]) b9864) = true := by
  rw [baseline9864, Bool.true_or]

def b9865 : Bucket := ([6363, 374, 1435], [[8, 6, 6, 4, 3, 3, 2, 2, 2, 1]])

private theorem hs9865 : b9865.2.all (fun w => decide (numericShortKey w = b9865.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9865 : (mixedCheck b9865 || distinguishes numericPairs b9865) = true := by
  rw [show mixedCheck b9865 = true from (numericMixedCheck_eq b9865).symm.trans (by decide +kernel : numericMixedCheck b9865 = true), Bool.true_or]

private theorem pass9865 : (mixedCheck b9865 || distinguishes numericPairs b9865 || distinguishes (singletonReturnSignature [32]) b9865) = true := by
  rw [baseline9865, Bool.true_or]

def b9866 : Bucket := ([6363, 404, 1681], [[11, 7, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs9866 : b9866.2.all (fun w => decide (numericShortKey w = b9866.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9866 : (mixedCheck b9866 || distinguishes numericPairs b9866) = true := by
  rw [show mixedCheck b9866 = true from (numericMixedCheck_eq b9866).symm.trans (by decide +kernel : numericMixedCheck b9866 = true), Bool.true_or]

private theorem pass9866 : (mixedCheck b9866 || distinguishes numericPairs b9866 || distinguishes (singletonReturnSignature [32]) b9866) = true := by
  rw [baseline9866, Bool.true_or]

def b9867 : Bucket := ([6364, 393, 1585], [[9, 8, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs9867 : b9867.2.all (fun w => decide (numericShortKey w = b9867.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9867 : (mixedCheck b9867 || distinguishes numericPairs b9867) = true := by
  rw [show mixedCheck b9867 = true from (numericMixedCheck_eq b9867).symm.trans (by decide +kernel : numericMixedCheck b9867 = true), Bool.true_or]

private theorem pass9867 : (mixedCheck b9867 || distinguishes numericPairs b9867 || distinguishes (singletonReturnSignature [32]) b9867) = true := by
  rw [baseline9867, Bool.true_or]

def b9868 : Bucket := ([6365, 390, 1578], [[9, 5, 4, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs9868 : b9868.2.all (fun w => decide (numericShortKey w = b9868.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9868 : (mixedCheck b9868 || distinguishes numericPairs b9868) = true := by
  rw [show mixedCheck b9868 = true from (numericMixedCheck_eq b9868).symm.trans (by decide +kernel : numericMixedCheck b9868 = true), Bool.true_or]

private theorem pass9868 : (mixedCheck b9868 || distinguishes numericPairs b9868 || distinguishes (singletonReturnSignature [32]) b9868) = true := by
  rw [baseline9868, Bool.true_or]

def b9869 : Bucket := ([6365, 407, 1685], [[12, 6, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9869 : b9869.2.all (fun w => decide (numericShortKey w = b9869.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9869 : (mixedCheck b9869 || distinguishes numericPairs b9869) = true := by
  rw [show mixedCheck b9869 = true from (numericMixedCheck_eq b9869).symm.trans (by decide +kernel : numericMixedCheck b9869 = true), Bool.true_or]

private theorem pass9869 : (mixedCheck b9869 || distinguishes numericPairs b9869 || distinguishes (singletonReturnSignature [32]) b9869) = true := by
  rw [baseline9869, Bool.true_or]

def b9870 : Bucket := ([6367, 398, 1610], [[10, 7, 6, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9870 : b9870.2.all (fun w => decide (numericShortKey w = b9870.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9870 : (mixedCheck b9870 || distinguishes numericPairs b9870) = true := by
  rw [show mixedCheck b9870 = true from (numericMixedCheck_eq b9870).symm.trans (by decide +kernel : numericMixedCheck b9870 = true), Bool.true_or]

private theorem pass9870 : (mixedCheck b9870 || distinguishes numericPairs b9870 || distinguishes (singletonReturnSignature [32]) b9870) = true := by
  rw [baseline9870, Bool.true_or]

def b9871 : Bucket := ([6368, 371, 1428], [[8, 7, 5, 4, 4, 3, 3, 1, 1, 1]])

private theorem hs9871 : b9871.2.all (fun w => decide (numericShortKey w = b9871.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9871 : (mixedCheck b9871 || distinguishes numericPairs b9871) = true := by
  rw [show mixedCheck b9871 = true from (numericMixedCheck_eq b9871).symm.trans (by decide +kernel : numericMixedCheck b9871 = true), Bool.true_or]

private theorem pass9871 : (mixedCheck b9871 || distinguishes numericPairs b9871 || distinguishes (singletonReturnSignature [32]) b9871) = true := by
  rw [baseline9871, Bool.true_or]

def b9872 : Bucket := ([6369, 381, 1491], [[7, 7, 5, 4, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs9872 : b9872.2.all (fun w => decide (numericShortKey w = b9872.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9872 : (mixedCheck b9872 || distinguishes numericPairs b9872) = true := by
  rw [show mixedCheck b9872 = true from (numericMixedCheck_eq b9872).symm.trans (by decide +kernel : numericMixedCheck b9872 = true), Bool.true_or]

private theorem pass9872 : (mixedCheck b9872 || distinguishes numericPairs b9872 || distinguishes (singletonReturnSignature [32]) b9872) = true := by
  rw [baseline9872, Bool.true_or]

def b9873 : Bucket := ([6369, 389, 1562], [[9, 6, 6, 5, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs9873 : b9873.2.all (fun w => decide (numericShortKey w = b9873.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9873 : (mixedCheck b9873 || distinguishes numericPairs b9873) = true := by
  rw [show mixedCheck b9873 = true from (numericMixedCheck_eq b9873).symm.trans (by decide +kernel : numericMixedCheck b9873 = true), Bool.true_or]

private theorem pass9873 : (mixedCheck b9873 || distinguishes numericPairs b9873 || distinguishes (singletonReturnSignature [32]) b9873) = true := by
  rw [baseline9873, Bool.true_or]

def b9874 : Bucket := ([6371, 383, 1506], [[8, 6, 5, 3, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs9874 : b9874.2.all (fun w => decide (numericShortKey w = b9874.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9874 : (mixedCheck b9874 || distinguishes numericPairs b9874) = true := by
  rw [show mixedCheck b9874 = true from (numericMixedCheck_eq b9874).symm.trans (by decide +kernel : numericMixedCheck b9874 = true), Bool.true_or]

private theorem pass9874 : (mixedCheck b9874 || distinguishes numericPairs b9874 || distinguishes (singletonReturnSignature [32]) b9874) = true := by
  rw [baseline9874, Bool.true_or]

def b9875 : Bucket := ([6373, 398, 1627], [[11, 7, 5, 5, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9875 : b9875.2.all (fun w => decide (numericShortKey w = b9875.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9875 : (mixedCheck b9875 || distinguishes numericPairs b9875) = true := by
  rw [show mixedCheck b9875 = true from (numericMixedCheck_eq b9875).symm.trans (by decide +kernel : numericMixedCheck b9875 = true), Bool.true_or]

private theorem pass9875 : (mixedCheck b9875 || distinguishes numericPairs b9875 || distinguishes (singletonReturnSignature [32]) b9875) = true := by
  rw [baseline9875, Bool.true_or]

def b9876 : Bucket := ([6374, 373, 1433], [[8, 7, 6, 4, 3, 3, 3, 1, 1, 1]])

private theorem hs9876 : b9876.2.all (fun w => decide (numericShortKey w = b9876.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9876 : (mixedCheck b9876 || distinguishes numericPairs b9876) = true := by
  rw [show mixedCheck b9876 = true from (numericMixedCheck_eq b9876).symm.trans (by decide +kernel : numericMixedCheck b9876 = true), Bool.true_or]

private theorem pass9876 : (mixedCheck b9876 || distinguishes numericPairs b9876 || distinguishes (singletonReturnSignature [32]) b9876) = true := by
  rw [baseline9876, Bool.true_or]

def b9877 : Bucket := ([6374, 391, 1565], [[9, 8, 5, 5, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9877 : b9877.2.all (fun w => decide (numericShortKey w = b9877.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9877 : (mixedCheck b9877 || distinguishes numericPairs b9877) = true := by
  rw [show mixedCheck b9877 = true from (numericMixedCheck_eq b9877).symm.trans (by decide +kernel : numericMixedCheck b9877 = true), Bool.true_or]

private theorem pass9877 : (mixedCheck b9877 || distinguishes numericPairs b9877 || distinguishes (singletonReturnSignature [32]) b9877) = true := by
  rw [baseline9877, Bool.true_or]

def b9878 : Bucket := ([6375, 380, 1511], [[9, 6, 4, 4, 4, 3, 3, 1, 1, 1, 1]])

private theorem hs9878 : b9878.2.all (fun w => decide (numericShortKey w = b9878.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9878 : (mixedCheck b9878 || distinguishes numericPairs b9878) = true := by
  rw [show mixedCheck b9878 = true from (numericMixedCheck_eq b9878).symm.trans (by decide +kernel : numericMixedCheck b9878 = true), Bool.true_or]

private theorem pass9878 : (mixedCheck b9878 || distinguishes numericPairs b9878 || distinguishes (singletonReturnSignature [32]) b9878) = true := by
  rw [baseline9878, Bool.true_or]

def b9879 : Bucket := ([6376, 393, 1595], [[10, 6, 6, 5, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9879 : b9879.2.all (fun w => decide (numericShortKey w = b9879.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9879 : (mixedCheck b9879 || distinguishes numericPairs b9879) = true := by
  rw [show mixedCheck b9879 = true from (numericMixedCheck_eq b9879).symm.trans (by decide +kernel : numericMixedCheck b9879 = true), Bool.true_or]

private theorem pass9879 : (mixedCheck b9879 || distinguishes numericPairs b9879 || distinguishes (singletonReturnSignature [32]) b9879) = true := by
  rw [baseline9879, Bool.true_or]

def b9880 : Bucket := ([6377, 390, 1576], [[10, 8, 5, 5, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs9880 : b9880.2.all (fun w => decide (numericShortKey w = b9880.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9880 : (mixedCheck b9880 || distinguishes numericPairs b9880) = true := by
  rw [show mixedCheck b9880 = true from (numericMixedCheck_eq b9880).symm.trans (by decide +kernel : numericMixedCheck b9880 = true), Bool.true_or]

private theorem pass9880 : (mixedCheck b9880 || distinguishes numericPairs b9880 || distinguishes (singletonReturnSignature [32]) b9880) = true := by
  rw [baseline9880, Bool.true_or]

def b9881 : Bucket := ([6377, 392, 1556], [[8, 8, 5, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9881 : b9881.2.all (fun w => decide (numericShortKey w = b9881.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9881 : (mixedCheck b9881 || distinguishes numericPairs b9881) = true := by
  rw [show mixedCheck b9881 = true from (numericMixedCheck_eq b9881).symm.trans (by decide +kernel : numericMixedCheck b9881 = true), Bool.true_or]

private theorem pass9881 : (mixedCheck b9881 || distinguishes numericPairs b9881 || distinguishes (singletonReturnSignature [32]) b9881) = true := by
  rw [baseline9881, Bool.true_or]

def b9882 : Bucket := ([6377, 397, 1614], [[9, 6, 5, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9882 : b9882.2.all (fun w => decide (numericShortKey w = b9882.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9882 : (mixedCheck b9882 || distinguishes numericPairs b9882) = true := by
  rw [show mixedCheck b9882 = true from (numericMixedCheck_eq b9882).symm.trans (by decide +kernel : numericMixedCheck b9882 = true), Bool.true_or]

private theorem pass9882 : (mixedCheck b9882 || distinguishes numericPairs b9882 || distinguishes (singletonReturnSignature [32]) b9882) = true := by
  rw [baseline9882, Bool.true_or]

def b9883 : Bucket := ([6377, 408, 1701], [[12, 5, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9883 : b9883.2.all (fun w => decide (numericShortKey w = b9883.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9883 : (mixedCheck b9883 || distinguishes numericPairs b9883) = true := by
  rw [show mixedCheck b9883 = true from (numericMixedCheck_eq b9883).symm.trans (by decide +kernel : numericMixedCheck b9883 = true), Bool.true_or]

private theorem pass9883 : (mixedCheck b9883 || distinguishes numericPairs b9883 || distinguishes (singletonReturnSignature [32]) b9883) = true := by
  rw [baseline9883, Bool.true_or]

def b9884 : Bucket := ([6379, 387, 1531], [[10, 7, 7, 3, 2, 2, 2, 2, 1, 1], [10, 8, 4, 3, 3, 3, 3, 1, 1, 1]])

private theorem hs9884 : b9884.2.all (fun w => decide (numericShortKey w = b9884.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9884 : (mixedCheck b9884 || distinguishes numericPairs b9884) = true := by
  rw [show mixedCheck b9884 = true from (numericMixedCheck_eq b9884).symm.trans (by decide +kernel : numericMixedCheck b9884 = true), Bool.true_or]

private theorem pass9884 : (mixedCheck b9884 || distinguishes numericPairs b9884 || distinguishes (singletonReturnSignature [32]) b9884) = true := by
  rw [baseline9884, Bool.true_or]

def b9885 : Bucket := ([6380, 382, 1495], [[7, 6, 5, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs9885 : b9885.2.all (fun w => decide (numericShortKey w = b9885.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9885 : (mixedCheck b9885 || distinguishes numericPairs b9885) = true := by
  rw [show mixedCheck b9885 = true from (numericMixedCheck_eq b9885).symm.trans (by decide +kernel : numericMixedCheck b9885 = true), Bool.true_or]

private theorem pass9885 : (mixedCheck b9885 || distinguishes numericPairs b9885 || distinguishes (singletonReturnSignature [32]) b9885) = true := by
  rw [baseline9885, Bool.true_or]

def b9886 : Bucket := ([6382, 382, 1505], [[8, 6, 4, 4, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs9886 : b9886.2.all (fun w => decide (numericShortKey w = b9886.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9886 : (mixedCheck b9886 || distinguishes numericPairs b9886) = true := by
  rw [show mixedCheck b9886 = true from (numericMixedCheck_eq b9886).symm.trans (by decide +kernel : numericMixedCheck b9886 = true), Bool.true_or]

private theorem pass9886 : (mixedCheck b9886 || distinguishes numericPairs b9886 || distinguishes (singletonReturnSignature [32]) b9886) = true := by
  rw [baseline9886, Bool.true_or]

def b9887 : Bucket := ([6382, 383, 1513], [[9, 6, 4, 3, 3, 3, 2, 2, 2, 2, 1]])

private theorem hs9887 : b9887.2.all (fun w => decide (numericShortKey w = b9887.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9887 : (mixedCheck b9887 || distinguishes numericPairs b9887) = true := by
  rw [show mixedCheck b9887 = true from (numericMixedCheck_eq b9887).symm.trans (by decide +kernel : numericMixedCheck b9887 = true), Bool.true_or]

private theorem pass9887 : (mixedCheck b9887 || distinguishes numericPairs b9887 || distinguishes (singletonReturnSignature [32]) b9887) = true := by
  rw [baseline9887, Bool.true_or]

def b9888 : Bucket := ([6382, 384, 1526], [[8, 7, 4, 4, 4, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs9888 : b9888.2.all (fun w => decide (numericShortKey w = b9888.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9888 : (mixedCheck b9888 || distinguishes numericPairs b9888) = true := by
  rw [show mixedCheck b9888 = true from (numericMixedCheck_eq b9888).symm.trans (by decide +kernel : numericMixedCheck b9888 = true), Bool.true_or]

private theorem pass9888 : (mixedCheck b9888 || distinguishes numericPairs b9888 || distinguishes (singletonReturnSignature [32]) b9888) = true := by
  rw [baseline9888, Bool.true_or]

def b9889 : Bucket := ([6384, 388, 1536], [[8, 7, 5, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9889 : b9889.2.all (fun w => decide (numericShortKey w = b9889.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9889 : (mixedCheck b9889 || distinguishes numericPairs b9889) = true := by
  rw [show mixedCheck b9889 = true from (numericMixedCheck_eq b9889).symm.trans (by decide +kernel : numericMixedCheck b9889 = true), Bool.true_or]

private theorem pass9889 : (mixedCheck b9889 || distinguishes numericPairs b9889 || distinguishes (singletonReturnSignature [32]) b9889) = true := by
  rw [baseline9889, Bool.true_or]

def b9890 : Bucket := ([6385, 382, 1523], [[9, 5, 5, 5, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs9890 : b9890.2.all (fun w => decide (numericShortKey w = b9890.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9890 : (mixedCheck b9890 || distinguishes numericPairs b9890) = true := by
  rw [show mixedCheck b9890 = true from (numericMixedCheck_eq b9890).symm.trans (by decide +kernel : numericMixedCheck b9890 = true), Bool.true_or]

private theorem pass9890 : (mixedCheck b9890 || distinguishes numericPairs b9890 || distinguishes (singletonReturnSignature [32]) b9890) = true := by
  rw [baseline9890, Bool.true_or]

def b9891 : Bucket := ([6386, 379, 1487], [[8, 7, 4, 4, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs9891 : b9891.2.all (fun w => decide (numericShortKey w = b9891.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9891 : (mixedCheck b9891 || distinguishes numericPairs b9891) = true := by
  rw [show mixedCheck b9891 = true from (numericMixedCheck_eq b9891).symm.trans (by decide +kernel : numericMixedCheck b9891 = true), Bool.true_or]

private theorem pass9891 : (mixedCheck b9891 || distinguishes numericPairs b9891 || distinguishes (singletonReturnSignature [32]) b9891) = true := by
  rw [baseline9891, Bool.true_or]

def b9892 : Bucket := ([6386, 384, 1504], [[9, 7, 6, 4, 2, 2, 2, 2, 2, 1]])

private theorem hs9892 : b9892.2.all (fun w => decide (numericShortKey w = b9892.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9892 : (mixedCheck b9892 || distinguishes numericPairs b9892) = true := by
  rw [show mixedCheck b9892 = true from (numericMixedCheck_eq b9892).symm.trans (by decide +kernel : numericMixedCheck b9892 = true), Bool.true_or]

private theorem pass9892 : (mixedCheck b9892 || distinguishes numericPairs b9892 || distinguishes (singletonReturnSignature [32]) b9892) = true := by
  rw [baseline9892, Bool.true_or]

def b9893 : Bucket := ([6386, 402, 1638], [[10, 6, 6, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9893 : b9893.2.all (fun w => decide (numericShortKey w = b9893.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9893 : (mixedCheck b9893 || distinguishes numericPairs b9893) = true := by
  rw [show mixedCheck b9893 = true from (numericMixedCheck_eq b9893).symm.trans (by decide +kernel : numericMixedCheck b9893 = true), Bool.true_or]

private theorem pass9893 : (mixedCheck b9893 || distinguishes numericPairs b9893 || distinguishes (singletonReturnSignature [32]) b9893) = true := by
  rw [baseline9893, Bool.true_or]

def b9894 : Bucket := ([6386, 408, 1712], [[12, 7, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1], [12, 7, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs9894 : b9894.2.all (fun w => decide (numericShortKey w = b9894.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9894 : (mixedCheck b9894 || distinguishes numericPairs b9894) = true := by
  rw [show mixedCheck b9894 = true from (numericMixedCheck_eq b9894).symm.trans (by decide +kernel : numericMixedCheck b9894 = true), Bool.true_or]

private theorem pass9894 : (mixedCheck b9894 || distinguishes numericPairs b9894 || distinguishes (singletonReturnSignature [32]) b9894) = true := by
  rw [baseline9894, Bool.true_or]

def b9895 : Bucket := ([6387, 394, 1603], [[10, 7, 5, 5, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9895 : b9895.2.all (fun w => decide (numericShortKey w = b9895.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9895 : (mixedCheck b9895 || distinguishes numericPairs b9895) = true := by
  rw [show mixedCheck b9895 = true from (numericMixedCheck_eq b9895).symm.trans (by decide +kernel : numericMixedCheck b9895 = true), Bool.true_or]

private theorem pass9895 : (mixedCheck b9895 || distinguishes numericPairs b9895 || distinguishes (singletonReturnSignature [32]) b9895) = true := by
  rw [baseline9895, Bool.true_or]

def b9896 : Bucket := ([6388, 378, 1484], [[9, 6, 4, 4, 4, 3, 2, 2, 2, 1]])

private theorem hs9896 : b9896.2.all (fun w => decide (numericShortKey w = b9896.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9896 : (mixedCheck b9896 || distinguishes numericPairs b9896) = true := by
  rw [show mixedCheck b9896 = true from (numericMixedCheck_eq b9896).symm.trans (by decide +kernel : numericMixedCheck b9896 = true), Bool.true_or]

private theorem pass9896 : (mixedCheck b9896 || distinguishes numericPairs b9896 || distinguishes (singletonReturnSignature [32]) b9896) = true := by
  rw [baseline9896, Bool.true_or]

def b9897 : Bucket := ([6388, 391, 1555], [[8, 7, 6, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9897 : b9897.2.all (fun w => decide (numericShortKey w = b9897.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9897 : (mixedCheck b9897 || distinguishes numericPairs b9897) = true := by
  rw [show mixedCheck b9897 = true from (numericMixedCheck_eq b9897).symm.trans (by decide +kernel : numericMixedCheck b9897 = true), Bool.true_or]

private theorem pass9897 : (mixedCheck b9897 || distinguishes numericPairs b9897 || distinguishes (singletonReturnSignature [32]) b9897) = true := by
  rw [baseline9897, Bool.true_or]

def b9898 : Bucket := ([6388, 405, 1680], [[12, 5, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1], [12, 8, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9898 : b9898.2.all (fun w => decide (numericShortKey w = b9898.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9898 : (mixedCheck b9898 || distinguishes numericPairs b9898) = true := by
  rw [show mixedCheck b9898 = true from (numericMixedCheck_eq b9898).symm.trans (by decide +kernel : numericMixedCheck b9898 = true), Bool.true_or]

private theorem pass9898 : (mixedCheck b9898 || distinguishes numericPairs b9898 || distinguishes (singletonReturnSignature [32]) b9898) = true := by
  rw [baseline9898, Bool.true_or]

def b9899 : Bucket := ([6389, 388, 1533], [[8, 7, 5, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9899 : b9899.2.all (fun w => decide (numericShortKey w = b9899.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9899 : (mixedCheck b9899 || distinguishes numericPairs b9899) = true := by
  rw [show mixedCheck b9899 = true from (numericMixedCheck_eq b9899).symm.trans (by decide +kernel : numericMixedCheck b9899 = true), Bool.true_or]

private theorem pass9899 : (mixedCheck b9899 || distinguishes numericPairs b9899 || distinguishes (singletonReturnSignature [32]) b9899) = true := by
  rw [baseline9899, Bool.true_or]

def b9900 : Bucket := ([6389, 395, 1584], [[8, 7, 5, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9900 : b9900.2.all (fun w => decide (numericShortKey w = b9900.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9900 : (mixedCheck b9900 || distinguishes numericPairs b9900) = true := by
  rw [show mixedCheck b9900 = true from (numericMixedCheck_eq b9900).symm.trans (by decide +kernel : numericMixedCheck b9900 = true), Bool.true_or]

private theorem pass9900 : (mixedCheck b9900 || distinguishes numericPairs b9900 || distinguishes (singletonReturnSignature [32]) b9900) = true := by
  rw [baseline9900, Bool.true_or]

def b9901 : Bucket := ([6390, 381, 1514], [[10, 6, 4, 4, 4, 3, 3, 1, 1, 1], [10, 7, 7, 5, 2, 2, 1, 1, 1, 1]])

private theorem hs9901 : b9901.2.all (fun w => decide (numericShortKey w = b9901.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9901 : (mixedCheck b9901 || distinguishes numericPairs b9901) = true := by
  rw [show mixedCheck b9901 = true from (numericMixedCheck_eq b9901).symm.trans (by decide +kernel : numericMixedCheck b9901 = true), Bool.true_or]

private theorem pass9901 : (mixedCheck b9901 || distinguishes numericPairs b9901 || distinguishes (singletonReturnSignature [32]) b9901) = true := by
  rw [baseline9901, Bool.true_or]

def b9902 : Bucket := ([6391, 390, 1578], [[10, 5, 5, 3, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs9902 : b9902.2.all (fun w => decide (numericShortKey w = b9902.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9902 : (mixedCheck b9902 || distinguishes numericPairs b9902) = true := by
  rw [show mixedCheck b9902 = true from (numericMixedCheck_eq b9902).symm.trans (by decide +kernel : numericMixedCheck b9902 = true), Bool.true_or]

private theorem pass9902 : (mixedCheck b9902 || distinguishes numericPairs b9902 || distinguishes (singletonReturnSignature [32]) b9902) = true := by
  rw [baseline9902, Bool.true_or]

def b9903 : Bucket := ([6391, 390, 1579], [[10, 5, 4, 3, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs9903 : b9903.2.all (fun w => decide (numericShortKey w = b9903.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9903 : (mixedCheck b9903 || distinguishes numericPairs b9903) = true := by
  rw [show mixedCheck b9903 = true from (numericMixedCheck_eq b9903).symm.trans (by decide +kernel : numericMixedCheck b9903 = true), Bool.true_or]

private theorem pass9903 : (mixedCheck b9903 || distinguishes numericPairs b9903 || distinguishes (singletonReturnSignature [32]) b9903) = true := by
  rw [baseline9903, Bool.true_or]

def b9904 : Bucket := ([6392, 394, 1593], [[9, 7, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9904 : b9904.2.all (fun w => decide (numericShortKey w = b9904.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9904 : (mixedCheck b9904 || distinguishes numericPairs b9904) = true := by
  rw [show mixedCheck b9904 = true from (numericMixedCheck_eq b9904).symm.trans (by decide +kernel : numericMixedCheck b9904 = true), Bool.true_or]

private theorem pass9904 : (mixedCheck b9904 || distinguishes numericPairs b9904 || distinguishes (singletonReturnSignature [32]) b9904) = true := by
  rw [baseline9904, Bool.true_or]

def b9905 : Bucket := ([6395, 373, 1442], [[9, 6, 6, 5, 3, 3, 2, 2, 1], [9, 8, 6, 4, 4, 3, 1, 1, 1]])

private theorem hs9905 : b9905.2.all (fun w => decide (numericShortKey w = b9905.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9905 : (mixedCheck b9905 || distinguishes numericPairs b9905) = true := by
  rw [show mixedCheck b9905 = true from (numericMixedCheck_eq b9905).symm.trans (by decide +kernel : numericMixedCheck b9905 = true), Bool.true_or]

private theorem pass9905 : (mixedCheck b9905 || distinguishes numericPairs b9905 || distinguishes (singletonReturnSignature [32]) b9905) = true := by
  rw [baseline9905, Bool.true_or]

def b9906 : Bucket := ([6395, 402, 1655], [[11, 5, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs9906 : b9906.2.all (fun w => decide (numericShortKey w = b9906.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9906 : (mixedCheck b9906 || distinguishes numericPairs b9906) = true := by
  rw [show mixedCheck b9906 = true from (numericMixedCheck_eq b9906).symm.trans (by decide +kernel : numericMixedCheck b9906 = true), Bool.true_or]

private theorem pass9906 : (mixedCheck b9906 || distinguishes numericPairs b9906 || distinguishes (singletonReturnSignature [32]) b9906) = true := by
  rw [baseline9906, Bool.true_or]

def b9907 : Bucket := ([6396, 371, 1424], [[8, 6, 5, 4, 3, 3, 3, 2, 2, 1]])

private theorem hs9907 : b9907.2.all (fun w => decide (numericShortKey w = b9907.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9907 : (mixedCheck b9907 || distinguishes numericPairs b9907) = true := by
  rw [show mixedCheck b9907 = true from (numericMixedCheck_eq b9907).symm.trans (by decide +kernel : numericMixedCheck b9907 = true), Bool.true_or]

private theorem pass9907 : (mixedCheck b9907 || distinguishes numericPairs b9907 || distinguishes (singletonReturnSignature [32]) b9907) = true := by
  rw [baseline9907, Bool.true_or]

def b9908 : Bucket := ([6396, 376, 1457], [[8, 8, 6, 5, 3, 2, 2, 1, 1, 1]])

private theorem hs9908 : b9908.2.all (fun w => decide (numericShortKey w = b9908.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9908 : (mixedCheck b9908 || distinguishes numericPairs b9908) = true := by
  rw [show mixedCheck b9908 = true from (numericMixedCheck_eq b9908).symm.trans (by decide +kernel : numericMixedCheck b9908 = true), Bool.true_or]

private theorem pass9908 : (mixedCheck b9908 || distinguishes numericPairs b9908 || distinguishes (singletonReturnSignature [32]) b9908) = true := by
  rw [baseline9908, Bool.true_or]

def b9909 : Bucket := ([6396, 390, 1553], [[8, 8, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs9909 : b9909.2.all (fun w => decide (numericShortKey w = b9909.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9909 : (mixedCheck b9909 || distinguishes numericPairs b9909) = true := by
  rw [show mixedCheck b9909 = true from (numericMixedCheck_eq b9909).symm.trans (by decide +kernel : numericMixedCheck b9909 = true), Bool.true_or]

private theorem pass9909 : (mixedCheck b9909 || distinguishes numericPairs b9909 || distinguishes (singletonReturnSignature [32]) b9909) = true := by
  rw [baseline9909, Bool.true_or]

def b9910 : Bucket := ([6397, 389, 1555], [[8, 6, 5, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs9910 : b9910.2.all (fun w => decide (numericShortKey w = b9910.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9910 : (mixedCheck b9910 || distinguishes numericPairs b9910) = true := by
  rw [show mixedCheck b9910 = true from (numericMixedCheck_eq b9910).symm.trans (by decide +kernel : numericMixedCheck b9910 = true), Bool.true_or]

private theorem pass9910 : (mixedCheck b9910 || distinguishes numericPairs b9910 || distinguishes (singletonReturnSignature [32]) b9910) = true := by
  rw [baseline9910, Bool.true_or]

def b9911 : Bucket := ([6398, 388, 1540], [[8, 7, 5, 4, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs9911 : b9911.2.all (fun w => decide (numericShortKey w = b9911.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9911 : (mixedCheck b9911 || distinguishes numericPairs b9911) = true := by
  rw [show mixedCheck b9911 = true from (numericMixedCheck_eq b9911).symm.trans (by decide +kernel : numericMixedCheck b9911 = true), Bool.true_or]

private theorem pass9911 : (mixedCheck b9911 || distinguishes numericPairs b9911 || distinguishes (singletonReturnSignature [32]) b9911) = true := by
  rw [baseline9911, Bool.true_or]

def b9912 : Bucket := ([6399, 375, 1454], [[7, 6, 5, 4, 4, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs9912 : b9912.2.all (fun w => decide (numericShortKey w = b9912.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9912 : (mixedCheck b9912 || distinguishes numericPairs b9912) = true := by
  rw [show mixedCheck b9912 = true from (numericMixedCheck_eq b9912).symm.trans (by decide +kernel : numericMixedCheck b9912 = true), Bool.true_or]

private theorem pass9912 : (mixedCheck b9912 || distinguishes numericPairs b9912 || distinguishes (singletonReturnSignature [32]) b9912) = true := by
  rw [baseline9912, Bool.true_or]

def b9913 : Bucket := ([6400, 379, 1499], [[8, 5, 5, 4, 4, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs9913 : b9913.2.all (fun w => decide (numericShortKey w = b9913.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9913 : (mixedCheck b9913 || distinguishes numericPairs b9913) = true := by
  rw [show mixedCheck b9913 = true from (numericMixedCheck_eq b9913).symm.trans (by decide +kernel : numericMixedCheck b9913 = true), Bool.true_or]

private theorem pass9913 : (mixedCheck b9913 || distinguishes numericPairs b9913 || distinguishes (singletonReturnSignature [32]) b9913) = true := by
  rw [baseline9913, Bool.true_or]

def b9914 : Bucket := ([6400, 388, 1550], [[9, 8, 6, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs9914 : b9914.2.all (fun w => decide (numericShortKey w = b9914.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9914 : (mixedCheck b9914 || distinguishes numericPairs b9914) = true := by
  rw [show mixedCheck b9914 = true from (numericMixedCheck_eq b9914).symm.trans (by decide +kernel : numericMixedCheck b9914 = true), Bool.true_or]

private theorem pass9914 : (mixedCheck b9914 || distinguishes numericPairs b9914 || distinguishes (singletonReturnSignature [32]) b9914) = true := by
  rw [baseline9914, Bool.true_or]

def b9915 : Bucket := ([6401, 387, 1563], [[10, 5, 5, 4, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs9915 : b9915.2.all (fun w => decide (numericShortKey w = b9915.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9915 : (mixedCheck b9915 || distinguishes numericPairs b9915) = true := by
  rw [show mixedCheck b9915 = true from (numericMixedCheck_eq b9915).symm.trans (by decide +kernel : numericMixedCheck b9915 = true), Bool.true_or]

private theorem pass9915 : (mixedCheck b9915 || distinguishes numericPairs b9915 || distinguishes (singletonReturnSignature [32]) b9915) = true := by
  rw [baseline9915, Bool.true_or]

def b9916 : Bucket := ([6401, 394, 1575], [[9, 9, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9916 : b9916.2.all (fun w => decide (numericShortKey w = b9916.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9916 : (mixedCheck b9916 || distinguishes numericPairs b9916) = true := by
  rw [show mixedCheck b9916 = true from (numericMixedCheck_eq b9916).symm.trans (by decide +kernel : numericMixedCheck b9916 = true), Bool.true_or]

private theorem pass9916 : (mixedCheck b9916 || distinguishes numericPairs b9916 || distinguishes (singletonReturnSignature [32]) b9916) = true := by
  rw [baseline9916, Bool.true_or]

def b9917 : Bucket := ([6404, 395, 1577], [[9, 9, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs9917 : b9917.2.all (fun w => decide (numericShortKey w = b9917.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9917 : (mixedCheck b9917 || distinguishes numericPairs b9917) = true := by
  rw [show mixedCheck b9917 = true from (numericMixedCheck_eq b9917).symm.trans (by decide +kernel : numericMixedCheck b9917 = true), Bool.true_or]

private theorem pass9917 : (mixedCheck b9917 || distinguishes numericPairs b9917 || distinguishes (singletonReturnSignature [32]) b9917) = true := by
  rw [baseline9917, Bool.true_or]

def b9918 : Bucket := ([6405, 397, 1615], [[9, 5, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9918 : b9918.2.all (fun w => decide (numericShortKey w = b9918.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9918 : (mixedCheck b9918 || distinguishes numericPairs b9918) = true := by
  rw [show mixedCheck b9918 = true from (numericMixedCheck_eq b9918).symm.trans (by decide +kernel : numericMixedCheck b9918 = true), Bool.true_or]

private theorem pass9918 : (mixedCheck b9918 || distinguishes numericPairs b9918 || distinguishes (singletonReturnSignature [32]) b9918) = true := by
  rw [baseline9918, Bool.true_or]

def b9919 : Bucket := ([6406, 370, 1423], [[9, 6, 5, 4, 4, 3, 3, 2, 1], [9, 8, 7, 5, 3, 2, 1, 1, 1]])

private theorem hs9919 : b9919.2.all (fun w => decide (numericShortKey w = b9919.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9919 : (mixedCheck b9919 || distinguishes numericPairs b9919) = true := by
  rw [show mixedCheck b9919 = true from (numericMixedCheck_eq b9919).symm.trans (by decide +kernel : numericMixedCheck b9919 = true), Bool.true_or]

private theorem pass9919 : (mixedCheck b9919 || distinguishes numericPairs b9919 || distinguishes (singletonReturnSignature [32]) b9919) = true := by
  rw [baseline9919, Bool.true_or]

def b9920 : Bucket := ([6406, 398, 1595], [[9, 7, 6, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9920 : b9920.2.all (fun w => decide (numericShortKey w = b9920.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9920 : (mixedCheck b9920 || distinguishes numericPairs b9920) = true := by
  rw [show mixedCheck b9920 = true from (numericMixedCheck_eq b9920).symm.trans (by decide +kernel : numericMixedCheck b9920 = true), Bool.true_or]

private theorem pass9920 : (mixedCheck b9920 || distinguishes numericPairs b9920 || distinguishes (singletonReturnSignature [32]) b9920) = true := by
  rw [baseline9920, Bool.true_or]

def b9921 : Bucket := ([6409, 396, 1621], [[10, 5, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9921 : b9921.2.all (fun w => decide (numericShortKey w = b9921.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9921 : (mixedCheck b9921 || distinguishes numericPairs b9921) = true := by
  rw [show mixedCheck b9921 = true from (numericMixedCheck_eq b9921).symm.trans (by decide +kernel : numericMixedCheck b9921 = true), Bool.true_or]

private theorem pass9921 : (mixedCheck b9921 || distinguishes numericPairs b9921 || distinguishes (singletonReturnSignature [32]) b9921) = true := by
  rw [baseline9921, Bool.true_or]

def b9922 : Bucket := ([6411, 372, 1432], [[8, 6, 6, 5, 3, 3, 2, 2, 1, 1]])

private theorem hs9922 : b9922.2.all (fun w => decide (numericShortKey w = b9922.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9922 : (mixedCheck b9922 || distinguishes numericPairs b9922) = true := by
  rw [show mixedCheck b9922 = true from (numericMixedCheck_eq b9922).symm.trans (by decide +kernel : numericMixedCheck b9922 = true), Bool.true_or]

private theorem pass9922 : (mixedCheck b9922 || distinguishes numericPairs b9922 || distinguishes (singletonReturnSignature [32]) b9922) = true := by
  rw [baseline9922, Bool.true_or]

def b9923 : Bucket := ([6412, 381, 1495], [[9, 8, 7, 4, 2, 2, 2, 1, 1, 1]])

private theorem hs9923 : b9923.2.all (fun w => decide (numericShortKey w = b9923.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9923 : (mixedCheck b9923 || distinguishes numericPairs b9923) = true := by
  rw [show mixedCheck b9923 = true from (numericMixedCheck_eq b9923).symm.trans (by decide +kernel : numericMixedCheck b9923 = true), Bool.true_or]

private theorem pass9923 : (mixedCheck b9923 || distinguishes numericPairs b9923 || distinguishes (singletonReturnSignature [32]) b9923) = true := by
  rw [baseline9923, Bool.true_or]

def b9924 : Bucket := ([6413, 386, 1520], [[7, 6, 5, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9924 : b9924.2.all (fun w => decide (numericShortKey w = b9924.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9924 : (mixedCheck b9924 || distinguishes numericPairs b9924) = true := by
  rw [show mixedCheck b9924 = true from (numericMixedCheck_eq b9924).symm.trans (by decide +kernel : numericMixedCheck b9924 = true), Bool.true_or]

private theorem pass9924 : (mixedCheck b9924 || distinguishes numericPairs b9924 || distinguishes (singletonReturnSignature [32]) b9924) = true := by
  rw [baseline9924, Bool.true_or]

def b9925 : Bucket := ([6413, 392, 1580], [[10, 9, 5, 4, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs9925 : b9925.2.all (fun w => decide (numericShortKey w = b9925.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9925 : (mixedCheck b9925 || distinguishes numericPairs b9925) = true := by
  rw [show mixedCheck b9925 = true from (numericMixedCheck_eq b9925).symm.trans (by decide +kernel : numericMixedCheck b9925 = true), Bool.true_or]

private theorem pass9925 : (mixedCheck b9925 || distinguishes numericPairs b9925 || distinguishes (singletonReturnSignature [32]) b9925) = true := by
  rw [baseline9925, Bool.true_or]

def b9926 : Bucket := ([6413, 407, 1691], [[12, 5, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9926 : b9926.2.all (fun w => decide (numericShortKey w = b9926.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9926 : (mixedCheck b9926 || distinguishes numericPairs b9926) = true := by
  rw [show mixedCheck b9926 = true from (numericMixedCheck_eq b9926).symm.trans (by decide +kernel : numericMixedCheck b9926 = true), Bool.true_or]

private theorem pass9926 : (mixedCheck b9926 || distinguishes numericPairs b9926 || distinguishes (singletonReturnSignature [32]) b9926) = true := by
  rw [baseline9926, Bool.true_or]

def b9927 : Bucket := ([6414, 385, 1535], [[8, 6, 4, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9927 : b9927.2.all (fun w => decide (numericShortKey w = b9927.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9927 : (mixedCheck b9927 || distinguishes numericPairs b9927) = true := by
  rw [show mixedCheck b9927 = true from (numericMixedCheck_eq b9927).symm.trans (by decide +kernel : numericMixedCheck b9927 = true), Bool.true_or]

private theorem pass9927 : (mixedCheck b9927 || distinguishes numericPairs b9927 || distinguishes (singletonReturnSignature [32]) b9927) = true := by
  rw [baseline9927, Bool.true_or]

def b9928 : Bucket := ([6414, 391, 1585], [[9, 5, 5, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9928 : b9928.2.all (fun w => decide (numericShortKey w = b9928.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9928 : (mixedCheck b9928 || distinguishes numericPairs b9928) = true := by
  rw [show mixedCheck b9928 = true from (numericMixedCheck_eq b9928).symm.trans (by decide +kernel : numericMixedCheck b9928 = true), Bool.true_or]

private theorem pass9928 : (mixedCheck b9928 || distinguishes numericPairs b9928 || distinguishes (singletonReturnSignature [32]) b9928) = true := by
  rw [baseline9928, Bool.true_or]

def b9929 : Bucket := ([6415, 383, 1503], [[9, 9, 5, 4, 3, 3, 1, 1, 1, 1]])

private theorem hs9929 : b9929.2.all (fun w => decide (numericShortKey w = b9929.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9929 : (mixedCheck b9929 || distinguishes numericPairs b9929) = true := by
  rw [show mixedCheck b9929 = true from (numericMixedCheck_eq b9929).symm.trans (by decide +kernel : numericMixedCheck b9929 = true), Bool.true_or]

private theorem pass9929 : (mixedCheck b9929 || distinguishes numericPairs b9929 || distinguishes (singletonReturnSignature [32]) b9929) = true := by
  rw [baseline9929, Bool.true_or]

def b9930 : Bucket := ([6416, 401, 1624], [[9, 7, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9930 : b9930.2.all (fun w => decide (numericShortKey w = b9930.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9930 : (mixedCheck b9930 || distinguishes numericPairs b9930) = true := by
  rw [show mixedCheck b9930 = true from (numericMixedCheck_eq b9930).symm.trans (by decide +kernel : numericMixedCheck b9930 = true), Bool.true_or]

private theorem pass9930 : (mixedCheck b9930 || distinguishes numericPairs b9930 || distinguishes (singletonReturnSignature [32]) b9930) = true := by
  rw [baseline9930, Bool.true_or]

def b9931 : Bucket := ([6417, 382, 1493], [[9, 7, 7, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs9931 : b9931.2.all (fun w => decide (numericShortKey w = b9931.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9931 : (mixedCheck b9931 || distinguishes numericPairs b9931) = true := by
  rw [show mixedCheck b9931 = true from (numericMixedCheck_eq b9931).symm.trans (by decide +kernel : numericMixedCheck b9931 = true), Bool.true_or]

private theorem pass9931 : (mixedCheck b9931 || distinguishes numericPairs b9931 || distinguishes (singletonReturnSignature [32]) b9931) = true := by
  rw [baseline9931, Bool.true_or]

def b9932 : Bucket := ([6417, 398, 1610], [[9, 6, 6, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9932 : b9932.2.all (fun w => decide (numericShortKey w = b9932.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9932 : (mixedCheck b9932 || distinguishes numericPairs b9932) = true := by
  rw [show mixedCheck b9932 = true from (numericMixedCheck_eq b9932).symm.trans (by decide +kernel : numericMixedCheck b9932 = true), Bool.true_or]

private theorem pass9932 : (mixedCheck b9932 || distinguishes numericPairs b9932 || distinguishes (singletonReturnSignature [32]) b9932) = true := by
  rw [baseline9932, Bool.true_or]

def b9933 : Bucket := ([6418, 396, 1585], [[9, 8, 6, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9933 : b9933.2.all (fun w => decide (numericShortKey w = b9933.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9933 : (mixedCheck b9933 || distinguishes numericPairs b9933) = true := by
  rw [show mixedCheck b9933 = true from (numericMixedCheck_eq b9933).symm.trans (by decide +kernel : numericMixedCheck b9933 = true), Bool.true_or]

private theorem pass9933 : (mixedCheck b9933 || distinguishes numericPairs b9933 || distinguishes (singletonReturnSignature [32]) b9933) = true := by
  rw [baseline9933, Bool.true_or]

def b9934 : Bucket := ([6419, 376, 1457], [[8, 8, 5, 4, 4, 3, 2, 1, 1, 1]])

private theorem hs9934 : b9934.2.all (fun w => decide (numericShortKey w = b9934.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9934 : (mixedCheck b9934 || distinguishes numericPairs b9934) = true := by
  rw [show mixedCheck b9934 = true from (numericMixedCheck_eq b9934).symm.trans (by decide +kernel : numericMixedCheck b9934 = true), Bool.true_or]

private theorem pass9934 : (mixedCheck b9934 || distinguishes numericPairs b9934 || distinguishes (singletonReturnSignature [32]) b9934) = true := by
  rw [baseline9934, Bool.true_or]

def b9935 : Bucket := ([6420, 385, 1536], [[10, 5, 5, 4, 3, 3, 2, 2, 2, 1], [10, 9, 6, 4, 3, 1, 1, 1, 1, 1]])

private theorem hs9935 : b9935.2.all (fun w => decide (numericShortKey w = b9935.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9935 : (mixedCheck b9935 || distinguishes numericPairs b9935) = true := by
  rw [show mixedCheck b9935 = true from (numericMixedCheck_eq b9935).symm.trans (by decide +kernel : numericMixedCheck b9935 = true), Bool.true_or]

private theorem pass9935 : (mixedCheck b9935 || distinguishes numericPairs b9935 || distinguishes (singletonReturnSignature [32]) b9935) = true := by
  rw [baseline9935, Bool.true_or]

def b9936 : Bucket := ([6420, 387, 1552], [[8, 5, 4, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9936 : b9936.2.all (fun w => decide (numericShortKey w = b9936.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9936 : (mixedCheck b9936 || distinguishes numericPairs b9936) = true := by
  rw [show mixedCheck b9936 = true from (numericMixedCheck_eq b9936).symm.trans (by decide +kernel : numericMixedCheck b9936 = true), Bool.true_or]

private theorem pass9936 : (mixedCheck b9936 || distinguishes numericPairs b9936 || distinguishes (singletonReturnSignature [32]) b9936) = true := by
  rw [baseline9936, Bool.true_or]

def b9937 : Bucket := ([6421, 376, 1468], [[9, 7, 7, 4, 4, 2, 1, 1, 1, 1]])

private theorem hs9937 : b9937.2.all (fun w => decide (numericShortKey w = b9937.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9937 : (mixedCheck b9937 || distinguishes numericPairs b9937) = true := by
  rw [show mixedCheck b9937 = true from (numericMixedCheck_eq b9937).symm.trans (by decide +kernel : numericMixedCheck b9937 = true), Bool.true_or]

private theorem pass9937 : (mixedCheck b9937 || distinguishes numericPairs b9937 || distinguishes (singletonReturnSignature [32]) b9937) = true := by
  rw [baseline9937, Bool.true_or]

def b9938 : Bucket := ([6421, 400, 1657], [[10, 5, 5, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs9938 : b9938.2.all (fun w => decide (numericShortKey w = b9938.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9938 : (mixedCheck b9938 || distinguishes numericPairs b9938) = true := by
  rw [show mixedCheck b9938 = true from (numericMixedCheck_eq b9938).symm.trans (by decide +kernel : numericMixedCheck b9938 = true), Bool.true_or]

private theorem pass9938 : (mixedCheck b9938 || distinguishes numericPairs b9938 || distinguishes (singletonReturnSignature [32]) b9938) = true := by
  rw [baseline9938, Bool.true_or]

def b9939 : Bucket := ([6422, 392, 1593], [[11, 5, 4, 4, 4, 3, 2, 1, 1, 1, 1], [11, 7, 6, 5, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9939 : b9939.2.all (fun w => decide (numericShortKey w = b9939.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9939 : (mixedCheck b9939 || distinguishes numericPairs b9939) = true := by
  rw [show mixedCheck b9939 = true from (numericMixedCheck_eq b9939).symm.trans (by decide +kernel : numericMixedCheck b9939 = true), Bool.true_or]

private theorem pass9939 : (mixedCheck b9939 || distinguishes numericPairs b9939 || distinguishes (singletonReturnSignature [32]) b9939) = true := by
  rw [baseline9939, Bool.true_or]

def b9940 : Bucket := ([6425, 386, 1517], [[9, 8, 4, 4, 3, 2, 2, 2, 2, 1]])

private theorem hs9940 : b9940.2.all (fun w => decide (numericShortKey w = b9940.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9940 : (mixedCheck b9940 || distinguishes numericPairs b9940) = true := by
  rw [show mixedCheck b9940 = true from (numericMixedCheck_eq b9940).symm.trans (by decide +kernel : numericMixedCheck b9940 = true), Bool.true_or]

private theorem pass9940 : (mixedCheck b9940 || distinguishes numericPairs b9940 || distinguishes (singletonReturnSignature [32]) b9940) = true := by
  rw [baseline9940, Bool.true_or]

def b9941 : Bucket := ([6425, 395, 1579], [[9, 9, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs9941 : b9941.2.all (fun w => decide (numericShortKey w = b9941.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9941 : (mixedCheck b9941 || distinguishes numericPairs b9941) = true := by
  rw [show mixedCheck b9941 = true from (numericMixedCheck_eq b9941).symm.trans (by decide +kernel : numericMixedCheck b9941 = true), Bool.true_or]

private theorem pass9941 : (mixedCheck b9941 || distinguishes numericPairs b9941 || distinguishes (singletonReturnSignature [32]) b9941) = true := by
  rw [baseline9941, Bool.true_or]

def b9942 : Bucket := ([6425, 400, 1634], [[9, 6, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9942 : b9942.2.all (fun w => decide (numericShortKey w = b9942.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9942 : (mixedCheck b9942 || distinguishes numericPairs b9942) = true := by
  rw [show mixedCheck b9942 = true from (numericMixedCheck_eq b9942).symm.trans (by decide +kernel : numericMixedCheck b9942 = true), Bool.true_or]

private theorem pass9942 : (mixedCheck b9942 || distinguishes numericPairs b9942 || distinguishes (singletonReturnSignature [32]) b9942) = true := by
  rw [baseline9942, Bool.true_or]

def b9943 : Bucket := ([6426, 372, 1434], [[9, 7, 5, 5, 3, 3, 3, 1, 1], [9, 7, 7, 4, 4, 2, 2, 1, 1]])

private theorem hs9943 : b9943.2.all (fun w => decide (numericShortKey w = b9943.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9943 : (mixedCheck b9943 || distinguishes numericPairs b9943) = true := by
  rw [show mixedCheck b9943 = true from (numericMixedCheck_eq b9943).symm.trans (by decide +kernel : numericMixedCheck b9943 = true), Bool.true_or]

private theorem pass9943 : (mixedCheck b9943 || distinguishes numericPairs b9943 || distinguishes (singletonReturnSignature [32]) b9943) = true := by
  rw [baseline9943, Bool.true_or]

def b9944 : Bucket := ([6427, 380, 1506], [[9, 6, 6, 5, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs9944 : b9944.2.all (fun w => decide (numericShortKey w = b9944.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9944 : (mixedCheck b9944 || distinguishes numericPairs b9944) = true := by
  rw [show mixedCheck b9944 = true from (numericMixedCheck_eq b9944).symm.trans (by decide +kernel : numericMixedCheck b9944 = true), Bool.true_or]

private theorem pass9944 : (mixedCheck b9944 || distinguishes numericPairs b9944 || distinguishes (singletonReturnSignature [32]) b9944) = true := by
  rw [baseline9944, Bool.true_or]

def b9945 : Bucket := ([6428, 382, 1508], [[9, 8, 4, 4, 4, 3, 2, 1, 1, 1]])

private theorem hs9945 : b9945.2.all (fun w => decide (numericShortKey w = b9945.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9945 : (mixedCheck b9945 || distinguishes numericPairs b9945) = true := by
  rw [show mixedCheck b9945 = true from (numericMixedCheck_eq b9945).symm.trans (by decide +kernel : numericMixedCheck b9945 = true), Bool.true_or]

private theorem pass9945 : (mixedCheck b9945 || distinguishes numericPairs b9945 || distinguishes (singletonReturnSignature [32]) b9945) = true := by
  rw [baseline9945, Bool.true_or]

def b9946 : Bucket := ([6429, 388, 1540], [[8, 7, 6, 4, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs9946 : b9946.2.all (fun w => decide (numericShortKey w = b9946.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9946 : (mixedCheck b9946 || distinguishes numericPairs b9946) = true := by
  rw [show mixedCheck b9946 = true from (numericMixedCheck_eq b9946).symm.trans (by decide +kernel : numericMixedCheck b9946 = true), Bool.true_or]

private theorem pass9946 : (mixedCheck b9946 || distinguishes numericPairs b9946 || distinguishes (singletonReturnSignature [32]) b9946) = true := by
  rw [baseline9946, Bool.true_or]

def b9947 : Bucket := ([6429, 388, 1569], [[9, 5, 5, 3, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs9947 : b9947.2.all (fun w => decide (numericShortKey w = b9947.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9947 : (mixedCheck b9947 || distinguishes numericPairs b9947) = true := by
  rw [show mixedCheck b9947 = true from (numericMixedCheck_eq b9947).symm.trans (by decide +kernel : numericMixedCheck b9947 = true), Bool.true_or]

private theorem pass9947 : (mixedCheck b9947 || distinguishes numericPairs b9947 || distinguishes (singletonReturnSignature [32]) b9947) = true := by
  rw [baseline9947, Bool.true_or]

def b9948 : Bucket := ([6429, 408, 1686], [[12, 8, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9948 : b9948.2.all (fun w => decide (numericShortKey w = b9948.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9948 : (mixedCheck b9948 || distinguishes numericPairs b9948) = true := by
  rw [show mixedCheck b9948 = true from (numericMixedCheck_eq b9948).symm.trans (by decide +kernel : numericMixedCheck b9948 = true), Bool.true_or]

private theorem pass9948 : (mixedCheck b9948 || distinguishes numericPairs b9948 || distinguishes (singletonReturnSignature [32]) b9948) = true := by
  rw [baseline9948, Bool.true_or]

def b9949 : Bucket := ([6431, 386, 1540], [[8, 7, 4, 4, 4, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs9949 : b9949.2.all (fun w => decide (numericShortKey w = b9949.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9949 : (mixedCheck b9949 || distinguishes numericPairs b9949) = true := by
  rw [show mixedCheck b9949 = true from (numericMixedCheck_eq b9949).symm.trans (by decide +kernel : numericMixedCheck b9949 = true), Bool.true_or]

private theorem pass9949 : (mixedCheck b9949 || distinguishes numericPairs b9949 || distinguishes (singletonReturnSignature [32]) b9949) = true := by
  rw [baseline9949, Bool.true_or]

def b9950 : Bucket := ([6431, 393, 1581], [[10, 6, 6, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs9950 : b9950.2.all (fun w => decide (numericShortKey w = b9950.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9950 : (mixedCheck b9950 || distinguishes numericPairs b9950) = true := by
  rw [show mixedCheck b9950 = true from (numericMixedCheck_eq b9950).symm.trans (by decide +kernel : numericMixedCheck b9950 = true), Bool.true_or]

private theorem pass9950 : (mixedCheck b9950 || distinguishes numericPairs b9950 || distinguishes (singletonReturnSignature [32]) b9950) = true := by
  rw [baseline9950, Bool.true_or]

def b9951 : Bucket := ([6431, 409, 1712], [[12, 5, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9951 : b9951.2.all (fun w => decide (numericShortKey w = b9951.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9951 : (mixedCheck b9951 || distinguishes numericPairs b9951) = true := by
  rw [show mixedCheck b9951 = true from (numericMixedCheck_eq b9951).symm.trans (by decide +kernel : numericMixedCheck b9951 = true), Bool.true_or]

private theorem pass9951 : (mixedCheck b9951 || distinguishes numericPairs b9951 || distinguishes (singletonReturnSignature [32]) b9951) = true := by
  rw [baseline9951, Bool.true_or]

def b9952 : Bucket := ([6433, 406, 1690], [[12, 5, 5, 3, 2, 2, 2, 2, 1, 1, 1, 1], [12, 8, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9952 : b9952.2.all (fun w => decide (numericShortKey w = b9952.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9952 : (mixedCheck b9952 || distinguishes numericPairs b9952) = true := by
  rw [show mixedCheck b9952 = true from (numericMixedCheck_eq b9952).symm.trans (by decide +kernel : numericMixedCheck b9952 = true), Bool.true_or]

private theorem pass9952 : (mixedCheck b9952 || distinguishes numericPairs b9952 || distinguishes (singletonReturnSignature [32]) b9952) = true := by
  rw [baseline9952, Bool.true_or]

def b9953 : Bucket := ([6435, 374, 1449], [[8, 7, 5, 5, 4, 2, 2, 2, 1, 1]])

private theorem hs9953 : b9953.2.all (fun w => decide (numericShortKey w = b9953.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9953 : (mixedCheck b9953 || distinguishes numericPairs b9953) = true := by
  rw [show mixedCheck b9953 = true from (numericMixedCheck_eq b9953).symm.trans (by decide +kernel : numericMixedCheck b9953 = true), Bool.true_or]

private theorem pass9953 : (mixedCheck b9953 || distinguishes numericPairs b9953 || distinguishes (singletonReturnSignature [32]) b9953) = true := by
  rw [baseline9953, Bool.true_or]

def b9954 : Bucket := ([6435, 404, 1681], [[11, 5, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs9954 : b9954.2.all (fun w => decide (numericShortKey w = b9954.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9954 : (mixedCheck b9954 || distinguishes numericPairs b9954) = true := by
  rw [show mixedCheck b9954 = true from (numericMixedCheck_eq b9954).symm.trans (by decide +kernel : numericMixedCheck b9954 = true), Bool.true_or]

private theorem pass9954 : (mixedCheck b9954 || distinguishes numericPairs b9954 || distinguishes (singletonReturnSignature [32]) b9954) = true := by
  rw [baseline9954, Bool.true_or]

def b9955 : Bucket := ([6435, 410, 1707], [[12, 5, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9955 : b9955.2.all (fun w => decide (numericShortKey w = b9955.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9955 : (mixedCheck b9955 || distinguishes numericPairs b9955) = true := by
  rw [show mixedCheck b9955 = true from (numericMixedCheck_eq b9955).symm.trans (by decide +kernel : numericMixedCheck b9955 = true), Bool.true_or]

private theorem pass9955 : (mixedCheck b9955 || distinguishes numericPairs b9955 || distinguishes (singletonReturnSignature [32]) b9955) = true := by
  rw [baseline9955, Bool.true_or]

def b9956 : Bucket := ([6435, 411, 1710], [[13, 5, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1], [13, 7, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9956 : b9956.2.all (fun w => decide (numericShortKey w = b9956.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9956 : (mixedCheck b9956 || distinguishes numericPairs b9956) = true := by
  rw [show mixedCheck b9956 = true from (numericMixedCheck_eq b9956).symm.trans (by decide +kernel : numericMixedCheck b9956 = true), Bool.true_or]

private theorem pass9956 : (mixedCheck b9956 || distinguishes numericPairs b9956 || distinguishes (singletonReturnSignature [32]) b9956) = true := by
  rw [baseline9956, Bool.true_or]

def b9957 : Bucket := ([6436, 388, 1573], [[10, 5, 5, 5, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs9957 : b9957.2.all (fun w => decide (numericShortKey w = b9957.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9957 : (mixedCheck b9957 || distinguishes numericPairs b9957) = true := by
  rw [show mixedCheck b9957 = true from (numericMixedCheck_eq b9957).symm.trans (by decide +kernel : numericMixedCheck b9957 = true), Bool.true_or]

private theorem pass9957 : (mixedCheck b9957 || distinguishes numericPairs b9957 || distinguishes (singletonReturnSignature [32]) b9957) = true := by
  rw [baseline9957, Bool.true_or]

def b9958 : Bucket := ([6436, 400, 1624], [[10, 8, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9958 : b9958.2.all (fun w => decide (numericShortKey w = b9958.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9958 : (mixedCheck b9958 || distinguishes numericPairs b9958) = true := by
  rw [show mixedCheck b9958 = true from (numericMixedCheck_eq b9958).symm.trans (by decide +kernel : numericMixedCheck b9958 = true), Bool.true_or]

private theorem pass9958 : (mixedCheck b9958 || distinguishes numericPairs b9958 || distinguishes (singletonReturnSignature [32]) b9958) = true := by
  rw [baseline9958, Bool.true_or]

def b9959 : Bucket := ([6439, 394, 1577], [[8, 8, 5, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9959 : b9959.2.all (fun w => decide (numericShortKey w = b9959.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9959 : (mixedCheck b9959 || distinguishes numericPairs b9959) = true := by
  rw [show mixedCheck b9959 = true from (numericMixedCheck_eq b9959).symm.trans (by decide +kernel : numericMixedCheck b9959 = true), Bool.true_or]

private theorem pass9959 : (mixedCheck b9959 || distinguishes numericPairs b9959 || distinguishes (singletonReturnSignature [32]) b9959) = true := by
  rw [baseline9959, Bool.true_or]

def b9960 : Bucket := ([6440, 382, 1522], [[9, 6, 6, 5, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs9960 : b9960.2.all (fun w => decide (numericShortKey w = b9960.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9960 : (mixedCheck b9960 || distinguishes numericPairs b9960) = true := by
  rw [show mixedCheck b9960 = true from (numericMixedCheck_eq b9960).symm.trans (by decide +kernel : numericMixedCheck b9960 = true), Bool.true_or]

private theorem pass9960 : (mixedCheck b9960 || distinguishes numericPairs b9960 || distinguishes (singletonReturnSignature [32]) b9960) = true := by
  rw [baseline9960, Bool.true_or]

def b9961 : Bucket := ([6440, 385, 1523], [[8, 7, 6, 4, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs9961 : b9961.2.all (fun w => decide (numericShortKey w = b9961.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9961 : (mixedCheck b9961 || distinguishes numericPairs b9961) = true := by
  rw [show mixedCheck b9961 = true from (numericMixedCheck_eq b9961).symm.trans (by decide +kernel : numericMixedCheck b9961 = true), Bool.true_or]

private theorem pass9961 : (mixedCheck b9961 || distinguishes numericPairs b9961 || distinguishes (singletonReturnSignature [32]) b9961) = true := by
  rw [baseline9961, Bool.true_or]

def b9962 : Bucket := ([6440, 387, 1528], [[9, 7, 4, 3, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs9962 : b9962.2.all (fun w => decide (numericShortKey w = b9962.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9962 : (mixedCheck b9962 || distinguishes numericPairs b9962) = true := by
  rw [show mixedCheck b9962 = true from (numericMixedCheck_eq b9962).symm.trans (by decide +kernel : numericMixedCheck b9962 = true), Bool.true_or]

private theorem pass9962 : (mixedCheck b9962 || distinguishes numericPairs b9962 || distinguishes (singletonReturnSignature [32]) b9962) = true := by
  rw [baseline9962, Bool.true_or]

def b9963 : Bucket := ([6440, 393, 1607], [[10, 6, 4, 4, 4, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs9963 : b9963.2.all (fun w => decide (numericShortKey w = b9963.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9963 : (mixedCheck b9963 || distinguishes numericPairs b9963) = true := by
  rw [show mixedCheck b9963 = true from (numericMixedCheck_eq b9963).symm.trans (by decide +kernel : numericMixedCheck b9963 = true), Bool.true_or]

private theorem pass9963 : (mixedCheck b9963 || distinguishes numericPairs b9963 || distinguishes (singletonReturnSignature [32]) b9963) = true := by
  rw [baseline9963, Bool.true_or]

def b9964 : Bucket := ([6443, 383, 1529], [[8, 5, 4, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs9964 : b9964.2.all (fun w => decide (numericShortKey w = b9964.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9964 : (mixedCheck b9964 || distinguishes numericPairs b9964) = true := by
  rw [show mixedCheck b9964 = true from (numericMixedCheck_eq b9964).symm.trans (by decide +kernel : numericMixedCheck b9964 = true), Bool.true_or]

private theorem pass9964 : (mixedCheck b9964 || distinguishes numericPairs b9964 || distinguishes (singletonReturnSignature [32]) b9964) = true := by
  rw [baseline9964, Bool.true_or]

def b9965 : Bucket := ([6444, 400, 1608], [[9, 8, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9965 : b9965.2.all (fun w => decide (numericShortKey w = b9965.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9965 : (mixedCheck b9965 || distinguishes numericPairs b9965) = true := by
  rw [show mixedCheck b9965 = true from (numericMixedCheck_eq b9965).symm.trans (by decide +kernel : numericMixedCheck b9965 = true), Bool.true_or]

private theorem pass9965 : (mixedCheck b9965 || distinguishes numericPairs b9965 || distinguishes (singletonReturnSignature [32]) b9965) = true := by
  rw [baseline9965, Bool.true_or]

def b9966 : Bucket := ([6444, 403, 1651], [[11, 7, 6, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9966 : b9966.2.all (fun w => decide (numericShortKey w = b9966.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9966 : (mixedCheck b9966 || distinguishes numericPairs b9966) = true := by
  rw [show mixedCheck b9966 = true from (numericMixedCheck_eq b9966).symm.trans (by decide +kernel : numericMixedCheck b9966 = true), Bool.true_or]

private theorem pass9966 : (mixedCheck b9966 || distinguishes numericPairs b9966 || distinguishes (singletonReturnSignature [32]) b9966) = true := by
  rw [baseline9966, Bool.true_or]

def b9967 : Bucket := ([6446, 399, 1619], [[9, 6, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9967 : b9967.2.all (fun w => decide (numericShortKey w = b9967.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9967 : (mixedCheck b9967 || distinguishes numericPairs b9967) = true := by
  rw [show mixedCheck b9967 = true from (numericMixedCheck_eq b9967).symm.trans (by decide +kernel : numericMixedCheck b9967 = true), Bool.true_or]

private theorem pass9967 : (mixedCheck b9967 || distinguishes numericPairs b9967 || distinguishes (singletonReturnSignature [32]) b9967) = true := by
  rw [baseline9967, Bool.true_or]

def b9968 : Bucket := ([6447, 394, 1606], [[11, 5, 4, 4, 4, 2, 2, 2, 1, 1, 1], [11, 8, 5, 5, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9968 : b9968.2.all (fun w => decide (numericShortKey w = b9968.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9968 : (mixedCheck b9968 || distinguishes numericPairs b9968) = true := by
  rw [show mixedCheck b9968 = true from (numericMixedCheck_eq b9968).symm.trans (by decide +kernel : numericMixedCheck b9968 = true), Bool.true_or]

private theorem pass9968 : (mixedCheck b9968 || distinguishes numericPairs b9968 || distinguishes (singletonReturnSignature [32]) b9968) = true := by
  rw [baseline9968, Bool.true_or]

def b9969 : Bucket := ([6449, 386, 1544], [[8, 5, 5, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs9969 : b9969.2.all (fun w => decide (numericShortKey w = b9969.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9969 : (mixedCheck b9969 || distinguishes numericPairs b9969) = true := by
  rw [show mixedCheck b9969 = true from (numericMixedCheck_eq b9969).symm.trans (by decide +kernel : numericMixedCheck b9969 = true), Bool.true_or]

private theorem pass9969 : (mixedCheck b9969 || distinguishes numericPairs b9969 || distinguishes (singletonReturnSignature [32]) b9969) = true := by
  rw [baseline9969, Bool.true_or]

def b9970 : Bucket := ([6450, 388, 1565], [[9, 5, 5, 5, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs9970 : b9970.2.all (fun w => decide (numericShortKey w = b9970.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9970 : (mixedCheck b9970 || distinguishes numericPairs b9970) = true := by
  rw [show mixedCheck b9970 = true from (numericMixedCheck_eq b9970).symm.trans (by decide +kernel : numericMixedCheck b9970 = true), Bool.true_or]

private theorem pass9970 : (mixedCheck b9970 || distinguishes numericPairs b9970 || distinguishes (singletonReturnSignature [32]) b9970) = true := by
  rw [baseline9970, Bool.true_or]

def b9971 : Bucket := ([6452, 382, 1524], [[9, 6, 6, 4, 4, 3, 1, 1, 1, 1, 1]])

private theorem hs9971 : b9971.2.all (fun w => decide (numericShortKey w = b9971.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9971 : (mixedCheck b9971 || distinguishes numericPairs b9971) = true := by
  rw [show mixedCheck b9971 = true from (numericMixedCheck_eq b9971).symm.trans (by decide +kernel : numericMixedCheck b9971 = true), Bool.true_or]

private theorem pass9971 : (mixedCheck b9971 || distinguishes numericPairs b9971 || distinguishes (singletonReturnSignature [32]) b9971) = true := by
  rw [baseline9971, Bool.true_or]

def b9972 : Bucket := ([6453, 385, 1518], [[9, 9, 6, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs9972 : b9972.2.all (fun w => decide (numericShortKey w = b9972.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9972 : (mixedCheck b9972 || distinguishes numericPairs b9972) = true := by
  rw [show mixedCheck b9972 = true from (numericMixedCheck_eq b9972).symm.trans (by decide +kernel : numericMixedCheck b9972 = true), Bool.true_or]

private theorem pass9972 : (mixedCheck b9972 || distinguishes numericPairs b9972 || distinguishes (singletonReturnSignature [32]) b9972) = true := by
  rw [baseline9972, Bool.true_or]

def b9973 : Bucket := ([6453, 391, 1584], [[9, 6, 4, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs9973 : b9973.2.all (fun w => decide (numericShortKey w = b9973.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9973 : (mixedCheck b9973 || distinguishes numericPairs b9973) = true := by
  rw [show mixedCheck b9973 = true from (numericMixedCheck_eq b9973).symm.trans (by decide +kernel : numericMixedCheck b9973 = true), Bool.true_or]

private theorem pass9973 : (mixedCheck b9973 || distinguishes numericPairs b9973 || distinguishes (singletonReturnSignature [32]) b9973) = true := by
  rw [baseline9973, Bool.true_or]

def b9974 : Bucket := ([6454, 383, 1504], [[8, 7, 6, 5, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9974 : b9974.2.all (fun w => decide (numericShortKey w = b9974.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9974 : (mixedCheck b9974 || distinguishes numericPairs b9974) = true := by
  rw [show mixedCheck b9974 = true from (numericMixedCheck_eq b9974).symm.trans (by decide +kernel : numericMixedCheck b9974 = true), Bool.true_or]

private theorem pass9974 : (mixedCheck b9974 || distinguishes numericPairs b9974 || distinguishes (singletonReturnSignature [32]) b9974) = true := by
  rw [baseline9974, Bool.true_or]

def b9975 : Bucket := ([6455, 386, 1541], [[10, 6, 4, 4, 4, 2, 2, 2, 2, 1], [10, 9, 5, 5, 2, 2, 1, 1, 1, 1]])

private theorem hs9975 : b9975.2.all (fun w => decide (numericShortKey w = b9975.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9975 : (mixedCheck b9975 || distinguishes numericPairs b9975) = true := by
  rw [show mixedCheck b9975 = true from (numericMixedCheck_eq b9975).symm.trans (by decide +kernel : numericMixedCheck b9975 = true), Bool.true_or]

private theorem pass9975 : (mixedCheck b9975 || distinguishes numericPairs b9975 || distinguishes (singletonReturnSignature [32]) b9975) = true := by
  rw [baseline9975, Bool.true_or]

def b9976 : Bucket := ([6456, 385, 1531], [[9, 8, 6, 5, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs9976 : b9976.2.all (fun w => decide (numericShortKey w = b9976.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9976 : (mixedCheck b9976 || distinguishes numericPairs b9976) = true := by
  rw [show mixedCheck b9976 = true from (numericMixedCheck_eq b9976).symm.trans (by decide +kernel : numericMixedCheck b9976 = true), Bool.true_or]

private theorem pass9976 : (mixedCheck b9976 || distinguishes numericPairs b9976 || distinguishes (singletonReturnSignature [32]) b9976) = true := by
  rw [baseline9976, Bool.true_or]

def b9977 : Bucket := ([6457, 385, 1529], [[8, 6, 6, 3, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs9977 : b9977.2.all (fun w => decide (numericShortKey w = b9977.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9977 : (mixedCheck b9977 || distinguishes numericPairs b9977) = true := by
  rw [show mixedCheck b9977 = true from (numericMixedCheck_eq b9977).symm.trans (by decide +kernel : numericMixedCheck b9977 = true), Bool.true_or]

private theorem pass9977 : (mixedCheck b9977 || distinguishes numericPairs b9977 || distinguishes (singletonReturnSignature [32]) b9977) = true := by
  rw [baseline9977, Bool.true_or]

def b9978 : Bucket := ([6461, 391, 1592], [[10, 5, 4, 4, 4, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs9978 : b9978.2.all (fun w => decide (numericShortKey w = b9978.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9978 : (mixedCheck b9978 || distinguishes numericPairs b9978) = true := by
  rw [show mixedCheck b9978 = true from (numericMixedCheck_eq b9978).symm.trans (by decide +kernel : numericMixedCheck b9978 = true), Bool.true_or]

private theorem pass9978 : (mixedCheck b9978 || distinguishes numericPairs b9978 || distinguishes (singletonReturnSignature [32]) b9978) = true := by
  rw [baseline9978, Bool.true_or]

def b9979 : Bucket := ([6461, 401, 1616], [[9, 7, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9979 : b9979.2.all (fun w => decide (numericShortKey w = b9979.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9979 : (mixedCheck b9979 || distinguishes numericPairs b9979) = true := by
  rw [show mixedCheck b9979 = true from (numericMixedCheck_eq b9979).symm.trans (by decide +kernel : numericMixedCheck b9979 = true), Bool.true_or]

private theorem pass9979 : (mixedCheck b9979 || distinguishes numericPairs b9979 || distinguishes (singletonReturnSignature [32]) b9979) = true := by
  rw [baseline9979, Bool.true_or]

def b9980 : Bucket := ([6462, 394, 1590], [[10, 6, 4, 3, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs9980 : b9980.2.all (fun w => decide (numericShortKey w = b9980.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9980 : (mixedCheck b9980 || distinguishes numericPairs b9980) = true := by
  rw [show mixedCheck b9980 = true from (numericMixedCheck_eq b9980).symm.trans (by decide +kernel : numericMixedCheck b9980 = true), Bool.true_or]

private theorem pass9980 : (mixedCheck b9980 || distinguishes numericPairs b9980 || distinguishes (singletonReturnSignature [32]) b9980) = true := by
  rw [baseline9980, Bool.true_or]

def b9981 : Bucket := ([6464, 405, 1693], [[11, 5, 5, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9981 : b9981.2.all (fun w => decide (numericShortKey w = b9981.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9981 : (mixedCheck b9981 || distinguishes numericPairs b9981) = true := by
  rw [show mixedCheck b9981 = true from (numericMixedCheck_eq b9981).symm.trans (by decide +kernel : numericMixedCheck b9981 = true), Bool.true_or]

private theorem pass9981 : (mixedCheck b9981 || distinguishes numericPairs b9981 || distinguishes (singletonReturnSignature [32]) b9981) = true := by
  rw [baseline9981, Bool.true_or]

def b9982 : Bucket := ([6466, 387, 1539], [[8, 7, 6, 3, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs9982 : b9982.2.all (fun w => decide (numericShortKey w = b9982.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9982 : (mixedCheck b9982 || distinguishes numericPairs b9982) = true := by
  rw [show mixedCheck b9982 = true from (numericMixedCheck_eq b9982).symm.trans (by decide +kernel : numericMixedCheck b9982 = true), Bool.true_or]

private theorem pass9982 : (mixedCheck b9982 || distinguishes numericPairs b9982 || distinguishes (singletonReturnSignature [32]) b9982) = true := by
  rw [baseline9982, Bool.true_or]

def b9983 : Bucket := ([6466, 389, 1541], [[9, 7, 6, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs9983 : b9983.2.all (fun w => decide (numericShortKey w = b9983.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9983 : (mixedCheck b9983 || distinguishes numericPairs b9983) = true := by
  rw [show mixedCheck b9983 = true from (numericMixedCheck_eq b9983).symm.trans (by decide +kernel : numericMixedCheck b9983 = true), Bool.true_or]

private theorem pass9983 : (mixedCheck b9983 || distinguishes numericPairs b9983 || distinguishes (singletonReturnSignature [32]) b9983) = true := by
  rw [baseline9983, Bool.true_or]

def chunk77 : List Bucket := [b9856, b9857, b9858, b9859, b9860, b9861, b9862, b9863, b9864, b9865, b9866, b9867, b9868, b9869, b9870, b9871, b9872, b9873, b9874, b9875, b9876, b9877, b9878, b9879, b9880, b9881, b9882, b9883, b9884, b9885, b9886, b9887, b9888, b9889, b9890, b9891, b9892, b9893, b9894, b9895, b9896, b9897, b9898, b9899, b9900, b9901, b9902, b9903, b9904, b9905, b9906, b9907, b9908, b9909, b9910, b9911, b9912, b9913, b9914, b9915, b9916, b9917, b9918, b9919, b9920, b9921, b9922, b9923, b9924, b9925, b9926, b9927, b9928, b9929, b9930, b9931, b9932, b9933, b9934, b9935, b9936, b9937, b9938, b9939, b9940, b9941, b9942, b9943, b9944, b9945, b9946, b9947, b9948, b9949, b9950, b9951, b9952, b9953, b9954, b9955, b9956, b9957, b9958, b9959, b9960, b9961, b9962, b9963, b9964, b9965, b9966, b9967, b9968, b9969, b9970, b9971, b9972, b9973, b9974, b9975, b9976, b9977, b9978, b9979, b9980, b9981, b9982, b9983]

theorem chunk77_checks : chunk77.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnSignature [32]) g) = true := by
  simp only [chunk77, List.all_cons, List.all_nil, Bool.true_and, pass9856, pass9857, pass9858, pass9859, pass9860, pass9861, pass9862, pass9863, pass9864, pass9865, pass9866, pass9867, pass9868, pass9869, pass9870, pass9871, pass9872, pass9873, pass9874, pass9875, pass9876, pass9877, pass9878, pass9879, pass9880, pass9881, pass9882, pass9883, pass9884, pass9885, pass9886, pass9887, pass9888, pass9889, pass9890, pass9891, pass9892, pass9893, pass9894, pass9895, pass9896, pass9897, pass9898, pass9899, pass9900, pass9901, pass9902, pass9903, pass9904, pass9905, pass9906, pass9907, pass9908, pass9909, pass9910, pass9911, pass9912, pass9913, pass9914, pass9915, pass9916, pass9917, pass9918, pass9919, pass9920, pass9921, pass9922, pass9923, pass9924, pass9925, pass9926, pass9927, pass9928, pass9929, pass9930, pass9931, pass9932, pass9933, pass9934, pass9935, pass9936, pass9937, pass9938, pass9939, pass9940, pass9941, pass9942, pass9943, pass9944, pass9945, pass9946, pass9947, pass9948, pass9949, pass9950, pass9951, pass9952, pass9953, pass9954, pass9955, pass9956, pass9957, pass9958, pass9959, pass9960, pass9961, pass9962, pass9963, pass9964, pass9965, pass9966, pass9967, pass9968, pass9969, pass9970, pass9971, pass9972, pass9973, pass9974, pass9975, pass9976, pass9977, pass9978, pass9979, pass9980, pass9981, pass9982, pass9983]

theorem chunk77_keys : chunk77.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk77, List.all_cons, List.all_nil, Bool.true_and, hs9856, hs9857, hs9858, hs9859, hs9860, hs9861, hs9862, hs9863, hs9864, hs9865, hs9866, hs9867, hs9868, hs9869, hs9870, hs9871, hs9872, hs9873, hs9874, hs9875, hs9876, hs9877, hs9878, hs9879, hs9880, hs9881, hs9882, hs9883, hs9884, hs9885, hs9886, hs9887, hs9888, hs9889, hs9890, hs9891, hs9892, hs9893, hs9894, hs9895, hs9896, hs9897, hs9898, hs9899, hs9900, hs9901, hs9902, hs9903, hs9904, hs9905, hs9906, hs9907, hs9908, hs9909, hs9910, hs9911, hs9912, hs9913, hs9914, hs9915, hs9916, hs9917, hs9918, hs9919, hs9920, hs9921, hs9922, hs9923, hs9924, hs9925, hs9926, hs9927, hs9928, hs9929, hs9930, hs9931, hs9932, hs9933, hs9934, hs9935, hs9936, hs9937, hs9938, hs9939, hs9940, hs9941, hs9942, hs9943, hs9944, hs9945, hs9946, hs9947, hs9948, hs9949, hs9950, hs9951, hs9952, hs9953, hs9954, hs9955, hs9956, hs9957, hs9958, hs9959, hs9960, hs9961, hs9962, hs9963, hs9964, hs9965, hs9966, hs9967, hs9968, hs9969, hs9970, hs9971, hs9972, hs9973, hs9974, hs9975, hs9976, hs9977, hs9978, hs9979, hs9980, hs9981, hs9982, hs9983]

end AllDiagrams.NumericCompact37
