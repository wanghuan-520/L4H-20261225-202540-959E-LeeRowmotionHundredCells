import ReturnFeature

import ListCornerPeriodComparison

import MemoKey

namespace AllDiagrams.NumericCompact37

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b4864 : Bucket := ([3879, 358, 1236], [[6, 4, 4, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs4864 : b4864.2.all (fun w => decide (numericShortKey w = b4864.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4864 : (mixedCheck b4864 || distinguishes numericPairs b4864) = true := by
  rw [show mixedCheck b4864 = true from (numericMixedCheck_eq b4864).symm.trans (by decide +kernel : numericMixedCheck b4864 = true), Bool.true_or]

private theorem pass4864 : (mixedCheck b4864 || distinguishes numericPairs b4864 || distinguishes (singletonReturnSignature [32]) b4864) = true := by
  rw [baseline4864, Bool.true_or]

def b4865 : Bucket := ([3879, 362, 1287], [[8, 4, 3, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs4865 : b4865.2.all (fun w => decide (numericShortKey w = b4865.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4865 : (mixedCheck b4865 || distinguishes numericPairs b4865) = true := by
  rw [show mixedCheck b4865 = true from (numericMixedCheck_eq b4865).symm.trans (by decide +kernel : numericMixedCheck b4865 = true), Bool.true_or]

private theorem pass4865 : (mixedCheck b4865 || distinguishes numericPairs b4865 || distinguishes (singletonReturnSignature [32]) b4865) = true := by
  rw [baseline4865, Bool.true_or]

def b4866 : Bucket := ([3879, 365, 1245], [[8, 7, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs4866 : b4866.2.all (fun w => decide (numericShortKey w = b4866.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4866 : (mixedCheck b4866 || distinguishes numericPairs b4866) = true := by
  rw [show mixedCheck b4866 = true from (numericMixedCheck_eq b4866).symm.trans (by decide +kernel : numericMixedCheck b4866 = true), Bool.true_or]

private theorem pass4866 : (mixedCheck b4866 || distinguishes numericPairs b4866 || distinguishes (singletonReturnSignature [32]) b4866) = true := by
  rw [baseline4866, Bool.true_or]

def b4867 : Bucket := ([3880, 335, 1105], [[7, 5, 4, 4, 4, 3, 3, 3, 3, 1]])

private theorem hs4867 : b4867.2.all (fun w => decide (numericShortKey w = b4867.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4867 : (mixedCheck b4867 || distinguishes numericPairs b4867) = true := by
  rw [show mixedCheck b4867 = true from (numericMixedCheck_eq b4867).symm.trans (by decide +kernel : numericMixedCheck b4867 = true), Bool.true_or]

private theorem pass4867 : (mixedCheck b4867 || distinguishes numericPairs b4867 || distinguishes (singletonReturnSignature [32]) b4867) = true := by
  rw [baseline4867, Bool.true_or]

def b4868 : Bucket := ([3880, 369, 1315], [[7, 4, 4, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs4868 : b4868.2.all (fun w => decide (numericShortKey w = b4868.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4868 : (mixedCheck b4868 || distinguishes numericPairs b4868) = true := by
  rw [show mixedCheck b4868 = true from (numericMixedCheck_eq b4868).symm.trans (by decide +kernel : numericMixedCheck b4868 = true), Bool.true_or]

private theorem pass4868 : (mixedCheck b4868 || distinguishes numericPairs b4868 || distinguishes (singletonReturnSignature [32]) b4868) = true := by
  rw [baseline4868, Bool.true_or]

def b4869 : Bucket := ([3880, 377, 1345], [[7, 7, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4869 : b4869.2.all (fun w => decide (numericShortKey w = b4869.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4869 : (mixedCheck b4869 || distinguishes numericPairs b4869) = true := by
  rw [show mixedCheck b4869 = true from (numericMixedCheck_eq b4869).symm.trans (by decide +kernel : numericMixedCheck b4869 = true), Bool.true_or]

private theorem pass4869 : (mixedCheck b4869 || distinguishes numericPairs b4869 || distinguishes (singletonReturnSignature [32]) b4869) = true := by
  rw [baseline4869, Bool.true_or]

def b4870 : Bucket := ([3880, 382, 1322], [[7, 7, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4870 : b4870.2.all (fun w => decide (numericShortKey w = b4870.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4870 : (mixedCheck b4870 || distinguishes numericPairs b4870) = true := by
  rw [show mixedCheck b4870 = true from (numericMixedCheck_eq b4870).symm.trans (by decide +kernel : numericMixedCheck b4870 = true), Bool.true_or]

private theorem pass4870 : (mixedCheck b4870 || distinguishes numericPairs b4870 || distinguishes (singletonReturnSignature [32]) b4870) = true := by
  rw [baseline4870, Bool.true_or]

def b4871 : Bucket := ([3880, 387, 1387], [[10, 10, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4871 : b4871.2.all (fun w => decide (numericShortKey w = b4871.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4871 : (mixedCheck b4871 || distinguishes numericPairs b4871) = true := by
  rw [show mixedCheck b4871 = true from (numericMixedCheck_eq b4871).symm.trans (by decide +kernel : numericMixedCheck b4871 = true), Bool.true_or]

private theorem pass4871 : (mixedCheck b4871 || distinguishes numericPairs b4871 || distinguishes (singletonReturnSignature [32]) b4871) = true := by
  rw [baseline4871, Bool.true_or]

def b4872 : Bucket := ([3881, 349, 1206], [[7, 4, 4, 4, 4, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs4872 : b4872.2.all (fun w => decide (numericShortKey w = b4872.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4872 : (mixedCheck b4872 || distinguishes numericPairs b4872) = true := by
  rw [show mixedCheck b4872 = true from (numericMixedCheck_eq b4872).symm.trans (by decide +kernel : numericMixedCheck b4872 = true), Bool.true_or]

private theorem pass4872 : (mixedCheck b4872 || distinguishes numericPairs b4872 || distinguishes (singletonReturnSignature [32]) b4872) = true := by
  rw [baseline4872, Bool.true_or]

def b4873 : Bucket := ([3881, 372, 1268], [[6, 6, 5, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4873 : b4873.2.all (fun w => decide (numericShortKey w = b4873.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4873 : (mixedCheck b4873 || distinguishes numericPairs b4873) = true := by
  rw [show mixedCheck b4873 = true from (numericMixedCheck_eq b4873).symm.trans (by decide +kernel : numericMixedCheck b4873 = true), Bool.true_or]

private theorem pass4873 : (mixedCheck b4873 || distinguishes numericPairs b4873 || distinguishes (singletonReturnSignature [32]) b4873) = true := by
  rw [baseline4873, Bool.true_or]

def b4874 : Bucket := ([3881, 390, 1359], [[9, 9, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4874 : b4874.2.all (fun w => decide (numericShortKey w = b4874.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4874 : (mixedCheck b4874 || distinguishes numericPairs b4874) = true := by
  rw [show mixedCheck b4874 = true from (numericMixedCheck_eq b4874).symm.trans (by decide +kernel : numericMixedCheck b4874 = true), Bool.true_or]

private theorem pass4874 : (mixedCheck b4874 || distinguishes numericPairs b4874 || distinguishes (singletonReturnSignature [32]) b4874) = true := by
  rw [baseline4874, Bool.true_or]

def b4875 : Bucket := ([3882, 344, 1136], [[6, 5, 5, 4, 4, 4, 2, 2, 2, 2, 1]])

private theorem hs4875 : b4875.2.all (fun w => decide (numericShortKey w = b4875.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4875 : (mixedCheck b4875 || distinguishes numericPairs b4875) = true := by
  rw [show mixedCheck b4875 = true from (numericMixedCheck_eq b4875).symm.trans (by decide +kernel : numericMixedCheck b4875 = true), Bool.true_or]

private theorem pass4875 : (mixedCheck b4875 || distinguishes numericPairs b4875 || distinguishes (singletonReturnSignature [32]) b4875) = true := by
  rw [baseline4875, Bool.true_or]

def b4876 : Bucket := ([3882, 370, 1273], [[7, 6, 6, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4876 : b4876.2.all (fun w => decide (numericShortKey w = b4876.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4876 : (mixedCheck b4876 || distinguishes numericPairs b4876) = true := by
  rw [show mixedCheck b4876 = true from (numericMixedCheck_eq b4876).symm.trans (by decide +kernel : numericMixedCheck b4876 = true), Bool.true_or]

private theorem pass4876 : (mixedCheck b4876 || distinguishes numericPairs b4876 || distinguishes (singletonReturnSignature [32]) b4876) = true := by
  rw [baseline4876, Bool.true_or]

def b4877 : Bucket := ([3882, 370, 1276], [[8, 6, 6, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs4877 : b4877.2.all (fun w => decide (numericShortKey w = b4877.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4877 : (mixedCheck b4877 || distinguishes numericPairs b4877) = true := by
  rw [show mixedCheck b4877 = true from (numericMixedCheck_eq b4877).symm.trans (by decide +kernel : numericMixedCheck b4877 = true), Bool.true_or]

private theorem pass4877 : (mixedCheck b4877 || distinguishes numericPairs b4877 || distinguishes (singletonReturnSignature [32]) b4877) = true := by
  rw [baseline4877, Bool.true_or]

def b4878 : Bucket := ([3885, 352, 1208], [[8, 6, 6, 6, 5, 1, 1, 1, 1, 1, 1]])

private theorem hs4878 : b4878.2.all (fun w => decide (numericShortKey w = b4878.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4878 : (mixedCheck b4878 || distinguishes numericPairs b4878) = true := by
  rw [show mixedCheck b4878 = true from (numericMixedCheck_eq b4878).symm.trans (by decide +kernel : numericMixedCheck b4878 = true), Bool.true_or]

private theorem pass4878 : (mixedCheck b4878 || distinguishes numericPairs b4878 || distinguishes (singletonReturnSignature [32]) b4878) = true := by
  rw [baseline4878, Bool.true_or]

def b4879 : Bucket := ([3885, 372, 1325], [[7, 4, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4879 : b4879.2.all (fun w => decide (numericShortKey w = b4879.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4879 : (mixedCheck b4879 || distinguishes numericPairs b4879) = true := by
  rw [show mixedCheck b4879 = true from (numericMixedCheck_eq b4879).symm.trans (by decide +kernel : numericMixedCheck b4879 = true), Bool.true_or]

private theorem pass4879 : (mixedCheck b4879 || distinguishes numericPairs b4879 || distinguishes (singletonReturnSignature [32]) b4879) = true := by
  rw [baseline4879, Bool.true_or]

def b4880 : Bucket := ([3885, 382, 1362], [[9, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4880 : b4880.2.all (fun w => decide (numericShortKey w = b4880.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4880 : (mixedCheck b4880 || distinguishes numericPairs b4880) = true := by
  rw [show mixedCheck b4880 = true from (numericMixedCheck_eq b4880).symm.trans (by decide +kernel : numericMixedCheck b4880 = true), Bool.true_or]

private theorem pass4880 : (mixedCheck b4880 || distinguishes numericPairs b4880 || distinguishes (singletonReturnSignature [32]) b4880) = true := by
  rw [baseline4880, Bool.true_or]

def b4881 : Bucket := ([3885, 390, 1360], [[9, 9, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4881 : b4881.2.all (fun w => decide (numericShortKey w = b4881.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4881 : (mixedCheck b4881 || distinguishes numericPairs b4881) = true := by
  rw [show mixedCheck b4881 = true from (numericMixedCheck_eq b4881).symm.trans (by decide +kernel : numericMixedCheck b4881 = true), Bool.true_or]

private theorem pass4881 : (mixedCheck b4881 || distinguishes numericPairs b4881 || distinguishes (singletonReturnSignature [32]) b4881) = true := by
  rw [baseline4881, Bool.true_or]

def b4882 : Bucket := ([3885, 391, 1389], [[10, 6, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4882 : b4882.2.all (fun w => decide (numericShortKey w = b4882.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4882 : (mixedCheck b4882 || distinguishes numericPairs b4882) = true := by
  rw [show mixedCheck b4882 = true from (numericMixedCheck_eq b4882).symm.trans (by decide +kernel : numericMixedCheck b4882 = true), Bool.true_or]

private theorem pass4882 : (mixedCheck b4882 || distinguishes numericPairs b4882 || distinguishes (singletonReturnSignature [32]) b4882) = true := by
  rw [baseline4882, Bool.true_or]

def b4883 : Bucket := ([3886, 376, 1351], [[8, 5, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4883 : b4883.2.all (fun w => decide (numericShortKey w = b4883.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4883 : (mixedCheck b4883 || distinguishes numericPairs b4883) = true := by
  rw [show mixedCheck b4883 = true from (numericMixedCheck_eq b4883).symm.trans (by decide +kernel : numericMixedCheck b4883 = true), Bool.true_or]

private theorem pass4883 : (mixedCheck b4883 || distinguishes numericPairs b4883 || distinguishes (singletonReturnSignature [32]) b4883) = true := by
  rw [baseline4883, Bool.true_or]

def b4884 : Bucket := ([3886, 378, 1334], [[7, 6, 6, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs4884 : b4884.2.all (fun w => decide (numericShortKey w = b4884.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4884 : (mixedCheck b4884 || distinguishes numericPairs b4884) = true := by
  rw [show mixedCheck b4884 = true from (numericMixedCheck_eq b4884).symm.trans (by decide +kernel : numericMixedCheck b4884 = true), Bool.true_or]

private theorem pass4884 : (mixedCheck b4884 || distinguishes numericPairs b4884 || distinguishes (singletonReturnSignature [32]) b4884) = true := by
  rw [baseline4884, Bool.true_or]

def b4885 : Bucket := ([3886, 388, 1406], [[10, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4885 : b4885.2.all (fun w => decide (numericShortKey w = b4885.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4885 : (mixedCheck b4885 || distinguishes numericPairs b4885) = true := by
  rw [show mixedCheck b4885 = true from (numericMixedCheck_eq b4885).symm.trans (by decide +kernel : numericMixedCheck b4885 = true), Bool.true_or]

private theorem pass4885 : (mixedCheck b4885 || distinguishes numericPairs b4885 || distinguishes (singletonReturnSignature [32]) b4885) = true := by
  rw [baseline4885, Bool.true_or]

def b4886 : Bucket := ([3887, 356, 1195], [[6, 6, 6, 4, 4, 2, 2, 2, 2, 2, 1]])

private theorem hs4886 : b4886.2.all (fun w => decide (numericShortKey w = b4886.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4886 : (mixedCheck b4886 || distinguishes numericPairs b4886) = true := by
  rw [show mixedCheck b4886 = true from (numericMixedCheck_eq b4886).symm.trans (by decide +kernel : numericMixedCheck b4886 = true), Bool.true_or]

private theorem pass4886 : (mixedCheck b4886 || distinguishes numericPairs b4886 || distinguishes (singletonReturnSignature [32]) b4886) = true := by
  rw [baseline4886, Bool.true_or]

def b4887 : Bucket := ([3887, 363, 1268], [[10, 5, 3, 3, 3, 3, 3, 3, 2, 2], [10, 10, 8, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs4887 : b4887.2.all (fun w => decide (numericShortKey w = b4887.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4887 : (mixedCheck b4887 || distinguishes numericPairs b4887) = true := by
  rw [show mixedCheck b4887 = true from (numericMixedCheck_eq b4887).symm.trans (by decide +kernel : numericMixedCheck b4887 = true), Bool.true_or]

private theorem pass4887 : (mixedCheck b4887 || distinguishes numericPairs b4887 || distinguishes (singletonReturnSignature [32]) b4887) = true := by
  rw [baseline4887, Bool.true_or]

def b4888 : Bucket := ([3887, 400, 1493], [[12, 5, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4888 : b4888.2.all (fun w => decide (numericShortKey w = b4888.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4888 : (mixedCheck b4888 || distinguishes numericPairs b4888) = true := by
  rw [show mixedCheck b4888 = true from (numericMixedCheck_eq b4888).symm.trans (by decide +kernel : numericMixedCheck b4888 = true), Bool.true_or]

private theorem pass4888 : (mixedCheck b4888 || distinguishes numericPairs b4888 || distinguishes (singletonReturnSignature [32]) b4888) = true := by
  rw [baseline4888, Bool.true_or]

def b4889 : Bucket := ([3888, 369, 1298], [[7, 4, 4, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4889 : b4889.2.all (fun w => decide (numericShortKey w = b4889.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4889 : (mixedCheck b4889 || distinguishes numericPairs b4889) = true := by
  rw [show mixedCheck b4889 = true from (numericMixedCheck_eq b4889).symm.trans (by decide +kernel : numericMixedCheck b4889 = true), Bool.true_or]

private theorem pass4889 : (mixedCheck b4889 || distinguishes numericPairs b4889 || distinguishes (singletonReturnSignature [32]) b4889) = true := by
  rw [baseline4889, Bool.true_or]

def b4890 : Bucket := ([3888, 387, 1414], [[11, 4, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs4890 : b4890.2.all (fun w => decide (numericShortKey w = b4890.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4890 : (mixedCheck b4890 || distinguishes numericPairs b4890) = true := by
  rw [show mixedCheck b4890 = true from (numericMixedCheck_eq b4890).symm.trans (by decide +kernel : numericMixedCheck b4890 = true), Bool.true_or]

private theorem pass4890 : (mixedCheck b4890 || distinguishes numericPairs b4890 || distinguishes (singletonReturnSignature [32]) b4890) = true := by
  rw [baseline4890, Bool.true_or]

def b4891 : Bucket := ([3889, 355, 1235], [[7, 4, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs4891 : b4891.2.all (fun w => decide (numericShortKey w = b4891.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4891 : (mixedCheck b4891 || distinguishes numericPairs b4891) = true := by
  rw [show mixedCheck b4891 = true from (numericMixedCheck_eq b4891).symm.trans (by decide +kernel : numericMixedCheck b4891 = true), Bool.true_or]

private theorem pass4891 : (mixedCheck b4891 || distinguishes numericPairs b4891 || distinguishes (singletonReturnSignature [32]) b4891) = true := by
  rw [baseline4891, Bool.true_or]

def b4892 : Bucket := ([3889, 374, 1293], [[8, 8, 6, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs4892 : b4892.2.all (fun w => decide (numericShortKey w = b4892.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4892 : (mixedCheck b4892 || distinguishes numericPairs b4892) = true := by
  rw [show mixedCheck b4892 = true from (numericMixedCheck_eq b4892).symm.trans (by decide +kernel : numericMixedCheck b4892 = true), Bool.true_or]

private theorem pass4892 : (mixedCheck b4892 || distinguishes numericPairs b4892 || distinguishes (singletonReturnSignature [32]) b4892) = true := by
  rw [baseline4892, Bool.true_or]

def b4893 : Bucket := ([3889, 390, 1410], [[10, 5, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4893 : b4893.2.all (fun w => decide (numericShortKey w = b4893.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4893 : (mixedCheck b4893 || distinguishes numericPairs b4893) = true := by
  rw [show mixedCheck b4893 = true from (numericMixedCheck_eq b4893).symm.trans (by decide +kernel : numericMixedCheck b4893 = true), Bool.true_or]

private theorem pass4893 : (mixedCheck b4893 || distinguishes numericPairs b4893 || distinguishes (singletonReturnSignature [32]) b4893) = true := by
  rw [baseline4893, Bool.true_or]

def b4894 : Bucket := ([3890, 384, 1347], [[9, 6, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4894 : b4894.2.all (fun w => decide (numericShortKey w = b4894.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4894 : (mixedCheck b4894 || distinguishes numericPairs b4894) = true := by
  rw [show mixedCheck b4894 = true from (numericMixedCheck_eq b4894).symm.trans (by decide +kernel : numericMixedCheck b4894 = true), Bool.true_or]

private theorem pass4894 : (mixedCheck b4894 || distinguishes numericPairs b4894 || distinguishes (singletonReturnSignature [32]) b4894) = true := by
  rw [baseline4894, Bool.true_or]

def b4895 : Bucket := ([3890, 385, 1385], [[9, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4895 : b4895.2.all (fun w => decide (numericShortKey w = b4895.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4895 : (mixedCheck b4895 || distinguishes numericPairs b4895) = true := by
  rw [show mixedCheck b4895 = true from (numericMixedCheck_eq b4895).symm.trans (by decide +kernel : numericMixedCheck b4895 = true), Bool.true_or]

private theorem pass4895 : (mixedCheck b4895 || distinguishes numericPairs b4895 || distinguishes (singletonReturnSignature [32]) b4895) = true := by
  rw [baseline4895, Bool.true_or]

def b4896 : Bucket := ([3890, 393, 1417], [[10, 6, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4896 : b4896.2.all (fun w => decide (numericShortKey w = b4896.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4896 : (mixedCheck b4896 || distinguishes numericPairs b4896) = true := by
  rw [show mixedCheck b4896 = true from (numericMixedCheck_eq b4896).symm.trans (by decide +kernel : numericMixedCheck b4896 = true), Bool.true_or]

private theorem pass4896 : (mixedCheck b4896 || distinguishes numericPairs b4896 || distinguishes (singletonReturnSignature [32]) b4896) = true := by
  rw [baseline4896, Bool.true_or]

def b4897 : Bucket := ([3891, 346, 1163], [[6, 6, 4, 4, 3, 3, 3, 3, 2, 2, 1]])

private theorem hs4897 : b4897.2.all (fun w => decide (numericShortKey w = b4897.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4897 : (mixedCheck b4897 || distinguishes numericPairs b4897) = true := by
  rw [show mixedCheck b4897 = true from (numericMixedCheck_eq b4897).symm.trans (by decide +kernel : numericMixedCheck b4897 = true), Bool.true_or]

private theorem pass4897 : (mixedCheck b4897 || distinguishes numericPairs b4897 || distinguishes (singletonReturnSignature [32]) b4897) = true := by
  rw [baseline4897, Bool.true_or]

def b4898 : Bucket := ([3891, 360, 1245], [[6, 5, 4, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs4898 : b4898.2.all (fun w => decide (numericShortKey w = b4898.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4898 : (mixedCheck b4898 || distinguishes numericPairs b4898) = true := by
  rw [show mixedCheck b4898 = true from (numericMixedCheck_eq b4898).symm.trans (by decide +kernel : numericMixedCheck b4898 = true), Bool.true_or]

private theorem pass4898 : (mixedCheck b4898 || distinguishes numericPairs b4898 || distinguishes (singletonReturnSignature [32]) b4898) = true := by
  rw [baseline4898, Bool.true_or]

def b4899 : Bucket := ([3891, 373, 1293], [[6, 6, 6, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs4899 : b4899.2.all (fun w => decide (numericShortKey w = b4899.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4899 : (mixedCheck b4899 || distinguishes numericPairs b4899) = true := by
  rw [show mixedCheck b4899 = true from (numericMixedCheck_eq b4899).symm.trans (by decide +kernel : numericMixedCheck b4899 = true), Bool.true_or]

private theorem pass4899 : (mixedCheck b4899 || distinguishes numericPairs b4899 || distinguishes (singletonReturnSignature [32]) b4899) = true := by
  rw [baseline4899, Bool.true_or]

def b4900 : Bucket := ([3891, 390, 1417], [[12, 4, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs4900 : b4900.2.all (fun w => decide (numericShortKey w = b4900.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4900 : (mixedCheck b4900 || distinguishes numericPairs b4900) = true := by
  rw [show mixedCheck b4900 = true from (numericMixedCheck_eq b4900).symm.trans (by decide +kernel : numericMixedCheck b4900 = true), Bool.true_or]

private theorem pass4900 : (mixedCheck b4900 || distinguishes numericPairs b4900 || distinguishes (singletonReturnSignature [32]) b4900) = true := by
  rw [baseline4900, Bool.true_or]

def b4901 : Bucket := ([3892, 368, 1316], [[10, 7, 7, 6, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4901 : b4901.2.all (fun w => decide (numericShortKey w = b4901.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4901 : (mixedCheck b4901 || distinguishes numericPairs b4901) = true := by
  rw [show mixedCheck b4901 = true from (numericMixedCheck_eq b4901).symm.trans (by decide +kernel : numericMixedCheck b4901 = true), Bool.true_or]

private theorem pass4901 : (mixedCheck b4901 || distinguishes numericPairs b4901 || distinguishes (singletonReturnSignature [32]) b4901) = true := by
  rw [baseline4901, Bool.true_or]

def b4902 : Bucket := ([3893, 355, 1234], [[7, 6, 3, 3, 3, 3, 3, 3, 2, 2, 1, 1]])

private theorem hs4902 : b4902.2.all (fun w => decide (numericShortKey w = b4902.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4902 : (mixedCheck b4902 || distinguishes numericPairs b4902) = true := by
  rw [show mixedCheck b4902 = true from (numericMixedCheck_eq b4902).symm.trans (by decide +kernel : numericMixedCheck b4902 = true), Bool.true_or]

private theorem pass4902 : (mixedCheck b4902 || distinguishes numericPairs b4902 || distinguishes (singletonReturnSignature [32]) b4902) = true := by
  rw [baseline4902, Bool.true_or]

def b4903 : Bucket := ([3893, 374, 1346], [[8, 5, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4903 : b4903.2.all (fun w => decide (numericShortKey w = b4903.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4903 : (mixedCheck b4903 || distinguishes numericPairs b4903) = true := by
  rw [show mixedCheck b4903 = true from (numericMixedCheck_eq b4903).symm.trans (by decide +kernel : numericMixedCheck b4903 = true), Bool.true_or]

private theorem pass4903 : (mixedCheck b4903 || distinguishes numericPairs b4903 || distinguishes (singletonReturnSignature [32]) b4903) = true := by
  rw [baseline4903, Bool.true_or]

def b4904 : Bucket := ([3893, 386, 1376], [[10, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4904 : b4904.2.all (fun w => decide (numericShortKey w = b4904.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4904 : (mixedCheck b4904 || distinguishes numericPairs b4904) = true := by
  rw [show mixedCheck b4904 = true from (numericMixedCheck_eq b4904).symm.trans (by decide +kernel : numericMixedCheck b4904 = true), Bool.true_or]

private theorem pass4904 : (mixedCheck b4904 || distinguishes numericPairs b4904 || distinguishes (singletonReturnSignature [32]) b4904) = true := by
  rw [baseline4904, Bool.true_or]

def b4905 : Bucket := ([3894, 335, 1118], [[8, 5, 5, 5, 4, 4, 4, 1, 1]])

private theorem hs4905 : b4905.2.all (fun w => decide (numericShortKey w = b4905.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4905 : (mixedCheck b4905 || distinguishes numericPairs b4905) = true := by
  rw [show mixedCheck b4905 = true from (numericMixedCheck_eq b4905).symm.trans (by decide +kernel : numericMixedCheck b4905 = true), Bool.true_or]

private theorem pass4905 : (mixedCheck b4905 || distinguishes numericPairs b4905 || distinguishes (singletonReturnSignature [32]) b4905) = true := by
  rw [baseline4905, Bool.true_or]

def b4906 : Bucket := ([3894, 384, 1357], [[8, 7, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4906 : b4906.2.all (fun w => decide (numericShortKey w = b4906.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4906 : (mixedCheck b4906 || distinguishes numericPairs b4906) = true := by
  rw [show mixedCheck b4906 = true from (numericMixedCheck_eq b4906).symm.trans (by decide +kernel : numericMixedCheck b4906 = true), Bool.true_or]

private theorem pass4906 : (mixedCheck b4906 || distinguishes numericPairs b4906 || distinguishes (singletonReturnSignature [32]) b4906) = true := by
  rw [baseline4906, Bool.true_or]

def b4907 : Bucket := ([3895, 379, 1346], [[8, 5, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4907 : b4907.2.all (fun w => decide (numericShortKey w = b4907.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4907 : (mixedCheck b4907 || distinguishes numericPairs b4907) = true := by
  rw [show mixedCheck b4907 = true from (numericMixedCheck_eq b4907).symm.trans (by decide +kernel : numericMixedCheck b4907 = true), Bool.true_or]

private theorem pass4907 : (mixedCheck b4907 || distinguishes numericPairs b4907 || distinguishes (singletonReturnSignature [32]) b4907) = true := by
  rw [baseline4907, Bool.true_or]

def b4908 : Bucket := ([3896, 359, 1208], [[6, 5, 4, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4908 : b4908.2.all (fun w => decide (numericShortKey w = b4908.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4908 : (mixedCheck b4908 || distinguishes numericPairs b4908) = true := by
  rw [show mixedCheck b4908 = true from (numericMixedCheck_eq b4908).symm.trans (by decide +kernel : numericMixedCheck b4908 = true), Bool.true_or]

private theorem pass4908 : (mixedCheck b4908 || distinguishes numericPairs b4908 || distinguishes (singletonReturnSignature [32]) b4908) = true := by
  rw [baseline4908, Bool.true_or]

def b4909 : Bucket := ([3896, 377, 1342], [[7, 7, 4, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs4909 : b4909.2.all (fun w => decide (numericShortKey w = b4909.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4909 : (mixedCheck b4909 || distinguishes numericPairs b4909) = true := by
  rw [show mixedCheck b4909 = true from (numericMixedCheck_eq b4909).symm.trans (by decide +kernel : numericMixedCheck b4909 = true), Bool.true_or]

private theorem pass4909 : (mixedCheck b4909 || distinguishes numericPairs b4909 || distinguishes (singletonReturnSignature [32]) b4909) = true := by
  rw [baseline4909, Bool.true_or]

def b4910 : Bucket := ([3896, 391, 1397], [[9, 9, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4910 : b4910.2.all (fun w => decide (numericShortKey w = b4910.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4910 : (mixedCheck b4910 || distinguishes numericPairs b4910) = true := by
  rw [show mixedCheck b4910 = true from (numericMixedCheck_eq b4910).symm.trans (by decide +kernel : numericMixedCheck b4910 = true), Bool.true_or]

private theorem pass4910 : (mixedCheck b4910 || distinguishes numericPairs b4910 || distinguishes (singletonReturnSignature [32]) b4910) = true := by
  rw [baseline4910, Bool.true_or]

def b4911 : Bucket := ([3897, 341, 1121], [[7, 7, 6, 5, 4, 4, 2, 2]])

private theorem hs4911 : b4911.2.all (fun w => decide (numericShortKey w = b4911.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4911 : (mixedCheck b4911 || distinguishes numericPairs b4911) = true := by
  rw [show mixedCheck b4911 = true from (numericMixedCheck_eq b4911).symm.trans (by decide +kernel : numericMixedCheck b4911 = true), Bool.true_or]

private theorem pass4911 : (mixedCheck b4911 || distinguishes numericPairs b4911 || distinguishes (singletonReturnSignature [32]) b4911) = true := by
  rw [baseline4911, Bool.true_or]

def b4912 : Bucket := ([3897, 376, 1338], [[9, 9, 7, 4, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4912 : b4912.2.all (fun w => decide (numericShortKey w = b4912.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4912 : (mixedCheck b4912 || distinguishes numericPairs b4912) = true := by
  rw [show mixedCheck b4912 = true from (numericMixedCheck_eq b4912).symm.trans (by decide +kernel : numericMixedCheck b4912 = true), Bool.true_or]

private theorem pass4912 : (mixedCheck b4912 || distinguishes numericPairs b4912 || distinguishes (singletonReturnSignature [32]) b4912) = true := by
  rw [baseline4912, Bool.true_or]

def b4913 : Bucket := ([3898, 375, 1291], [[9, 8, 8, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4913 : b4913.2.all (fun w => decide (numericShortKey w = b4913.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4913 : (mixedCheck b4913 || distinguishes numericPairs b4913) = true := by
  rw [show mixedCheck b4913 = true from (numericMixedCheck_eq b4913).symm.trans (by decide +kernel : numericMixedCheck b4913 = true), Bool.true_or]

private theorem pass4913 : (mixedCheck b4913 || distinguishes numericPairs b4913 || distinguishes (singletonReturnSignature [32]) b4913) = true := by
  rw [baseline4913, Bool.true_or]

def b4914 : Bucket := ([3898, 380, 1298], [[7, 7, 6, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4914 : b4914.2.all (fun w => decide (numericShortKey w = b4914.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4914 : (mixedCheck b4914 || distinguishes numericPairs b4914) = true := by
  rw [show mixedCheck b4914 = true from (numericMixedCheck_eq b4914).symm.trans (by decide +kernel : numericMixedCheck b4914 = true), Bool.true_or]

private theorem pass4914 : (mixedCheck b4914 || distinguishes numericPairs b4914 || distinguishes (singletonReturnSignature [32]) b4914) = true := by
  rw [baseline4914, Bool.true_or]

def b4915 : Bucket := ([3899, 355, 1235], [[8, 4, 4, 4, 3, 3, 3, 2, 2, 2, 2]])

private theorem hs4915 : b4915.2.all (fun w => decide (numericShortKey w = b4915.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4915 : (mixedCheck b4915 || distinguishes numericPairs b4915) = true := by
  rw [show mixedCheck b4915 = true from (numericMixedCheck_eq b4915).symm.trans (by decide +kernel : numericMixedCheck b4915 = true), Bool.true_or]

private theorem pass4915 : (mixedCheck b4915 || distinguishes numericPairs b4915 || distinguishes (singletonReturnSignature [32]) b4915) = true := by
  rw [baseline4915, Bool.true_or]

def b4916 : Bucket := ([3900, 361, 1266], [[7, 4, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4916 : b4916.2.all (fun w => decide (numericShortKey w = b4916.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4916 : (mixedCheck b4916 || distinguishes numericPairs b4916) = true := by
  rw [show mixedCheck b4916 = true from (numericMixedCheck_eq b4916).symm.trans (by decide +kernel : numericMixedCheck b4916 = true), Bool.true_or]

private theorem pass4916 : (mixedCheck b4916 || distinguishes numericPairs b4916 || distinguishes (singletonReturnSignature [32]) b4916) = true := by
  rw [baseline4916, Bool.true_or]

def b4917 : Bucket := ([3900, 364, 1266], [[6, 6, 4, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs4917 : b4917.2.all (fun w => decide (numericShortKey w = b4917.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4917 : (mixedCheck b4917 || distinguishes numericPairs b4917) = true := by
  rw [show mixedCheck b4917 = true from (numericMixedCheck_eq b4917).symm.trans (by decide +kernel : numericMixedCheck b4917 = true), Bool.true_or]

private theorem pass4917 : (mixedCheck b4917 || distinguishes numericPairs b4917 || distinguishes (singletonReturnSignature [32]) b4917) = true := by
  rw [baseline4917, Bool.true_or]

def b4918 : Bucket := ([3900, 377, 1349], [[9, 9, 6, 5, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4918 : b4918.2.all (fun w => decide (numericShortKey w = b4918.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4918 : (mixedCheck b4918 || distinguishes numericPairs b4918) = true := by
  rw [show mixedCheck b4918 = true from (numericMixedCheck_eq b4918).symm.trans (by decide +kernel : numericMixedCheck b4918 = true), Bool.true_or]

private theorem pass4918 : (mixedCheck b4918 || distinguishes numericPairs b4918 || distinguishes (singletonReturnSignature [32]) b4918) = true := by
  rw [baseline4918, Bool.true_or]

def b4919 : Bucket := ([3901, 347, 1143], [[8, 7, 4, 3, 3, 3, 3, 3, 3]])

private theorem hs4919 : b4919.2.all (fun w => decide (numericShortKey w = b4919.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4919 : (mixedCheck b4919 || distinguishes numericPairs b4919) = true := by
  rw [show mixedCheck b4919 = true from (numericMixedCheck_eq b4919).symm.trans (by decide +kernel : numericMixedCheck b4919 = true), Bool.true_or]

private theorem pass4919 : (mixedCheck b4919 || distinguishes numericPairs b4919 || distinguishes (singletonReturnSignature [32]) b4919) = true := by
  rw [baseline4919, Bool.true_or]

def b4920 : Bucket := ([3902, 364, 1292], [[7, 4, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs4920 : b4920.2.all (fun w => decide (numericShortKey w = b4920.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4920 : (mixedCheck b4920 || distinguishes numericPairs b4920) = true := by
  rw [show mixedCheck b4920 = true from (numericMixedCheck_eq b4920).symm.trans (by decide +kernel : numericMixedCheck b4920 = true), Bool.true_or]

private theorem pass4920 : (mixedCheck b4920 || distinguishes numericPairs b4920 || distinguishes (singletonReturnSignature [32]) b4920) = true := by
  rw [baseline4920, Bool.true_or]

def b4921 : Bucket := ([3902, 392, 1367], [[10, 9, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4921 : b4921.2.all (fun w => decide (numericShortKey w = b4921.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4921 : (mixedCheck b4921 || distinguishes numericPairs b4921) = true := by
  rw [show mixedCheck b4921 = true from (numericMixedCheck_eq b4921).symm.trans (by decide +kernel : numericMixedCheck b4921 = true), Bool.true_or]

private theorem pass4921 : (mixedCheck b4921 || distinguishes numericPairs b4921 || distinguishes (singletonReturnSignature [32]) b4921) = true := by
  rw [baseline4921, Bool.true_or]

def b4922 : Bucket := ([3904, 351, 1210], [[7, 4, 4, 4, 3, 3, 3, 2, 2, 2, 2, 1]])

private theorem hs4922 : b4922.2.all (fun w => decide (numericShortKey w = b4922.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4922 : (mixedCheck b4922 || distinguishes numericPairs b4922) = true := by
  rw [show mixedCheck b4922 = true from (numericMixedCheck_eq b4922).symm.trans (by decide +kernel : numericMixedCheck b4922 = true), Bool.true_or]

private theorem pass4922 : (mixedCheck b4922 || distinguishes numericPairs b4922 || distinguishes (singletonReturnSignature [32]) b4922) = true := by
  rw [baseline4922, Bool.true_or]

def b4923 : Bucket := ([3904, 402, 1489], [[13, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4923 : b4923.2.all (fun w => decide (numericShortKey w = b4923.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4923 : (mixedCheck b4923 || distinguishes numericPairs b4923) = true := by
  rw [show mixedCheck b4923 = true from (numericMixedCheck_eq b4923).symm.trans (by decide +kernel : numericMixedCheck b4923 = true), Bool.true_or]

private theorem pass4923 : (mixedCheck b4923 || distinguishes numericPairs b4923 || distinguishes (singletonReturnSignature [32]) b4923) = true := by
  rw [baseline4923, Bool.true_or]

def b4924 : Bucket := ([3905, 357, 1240], [[7, 6, 3, 3, 3, 3, 3, 2, 2, 2, 2, 1]])

private theorem hs4924 : b4924.2.all (fun w => decide (numericShortKey w = b4924.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4924 : (mixedCheck b4924 || distinguishes numericPairs b4924) = true := by
  rw [show mixedCheck b4924 = true from (numericMixedCheck_eq b4924).symm.trans (by decide +kernel : numericMixedCheck b4924 = true), Bool.true_or]

private theorem pass4924 : (mixedCheck b4924 || distinguishes numericPairs b4924 || distinguishes (singletonReturnSignature [32]) b4924) = true := by
  rw [baseline4924, Bool.true_or]

def b4925 : Bucket := ([3905, 362, 1280], [[8, 4, 4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs4925 : b4925.2.all (fun w => decide (numericShortKey w = b4925.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4925 : (mixedCheck b4925 || distinguishes numericPairs b4925) = true := by
  rw [show mixedCheck b4925 = true from (numericMixedCheck_eq b4925).symm.trans (by decide +kernel : numericMixedCheck b4925 = true), Bool.true_or]

private theorem pass4925 : (mixedCheck b4925 || distinguishes numericPairs b4925 || distinguishes (singletonReturnSignature [32]) b4925) = true := by
  rw [baseline4925, Bool.true_or]

def b4926 : Bucket := ([3905, 370, 1304], [[10, 4, 4, 3, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs4926 : b4926.2.all (fun w => decide (numericShortKey w = b4926.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4926 : (mixedCheck b4926 || distinguishes numericPairs b4926) = true := by
  rw [show mixedCheck b4926 = true from (numericMixedCheck_eq b4926).symm.trans (by decide +kernel : numericMixedCheck b4926 = true), Bool.true_or]

private theorem pass4926 : (mixedCheck b4926 || distinguishes numericPairs b4926 || distinguishes (singletonReturnSignature [32]) b4926) = true := by
  rw [baseline4926, Bool.true_or]

def b4927 : Bucket := ([3905, 370, 1313], [[7, 4, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4927 : b4927.2.all (fun w => decide (numericShortKey w = b4927.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4927 : (mixedCheck b4927 || distinguishes numericPairs b4927) = true := by
  rw [show mixedCheck b4927 = true from (numericMixedCheck_eq b4927).symm.trans (by decide +kernel : numericMixedCheck b4927 = true), Bool.true_or]

private theorem pass4927 : (mixedCheck b4927 || distinguishes numericPairs b4927 || distinguishes (singletonReturnSignature [32]) b4927) = true := by
  rw [baseline4927, Bool.true_or]

def b4928 : Bucket := ([3905, 402, 1497], [[13, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4928 : b4928.2.all (fun w => decide (numericShortKey w = b4928.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4928 : (mixedCheck b4928 || distinguishes numericPairs b4928) = true := by
  rw [show mixedCheck b4928 = true from (numericMixedCheck_eq b4928).symm.trans (by decide +kernel : numericMixedCheck b4928 = true), Bool.true_or]

private theorem pass4928 : (mixedCheck b4928 || distinguishes numericPairs b4928 || distinguishes (singletonReturnSignature [32]) b4928) = true := by
  rw [baseline4928, Bool.true_or]

def b4929 : Bucket := ([3906, 326, 1062], [[8, 6, 5, 5, 5, 5, 2, 1], [8, 7, 6, 6, 6, 2, 1, 1]])

private theorem hs4929 : b4929.2.all (fun w => decide (numericShortKey w = b4929.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4929 : (mixedCheck b4929 || distinguishes numericPairs b4929) = true := by
  rw [show mixedCheck b4929 = true from (numericMixedCheck_eq b4929).symm.trans (by decide +kernel : numericMixedCheck b4929 = true), Bool.true_or]

private theorem pass4929 : (mixedCheck b4929 || distinguishes numericPairs b4929 || distinguishes (singletonReturnSignature [32]) b4929) = true := by
  rw [baseline4929, Bool.true_or]

def b4930 : Bucket := ([3906, 346, 1149], [[6, 6, 5, 4, 4, 3, 3, 2, 2, 2]])

private theorem hs4930 : b4930.2.all (fun w => decide (numericShortKey w = b4930.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4930 : (mixedCheck b4930 || distinguishes numericPairs b4930) = true := by
  rw [show mixedCheck b4930 = true from (numericMixedCheck_eq b4930).symm.trans (by decide +kernel : numericMixedCheck b4930 = true), Bool.true_or]

private theorem pass4930 : (mixedCheck b4930 || distinguishes numericPairs b4930 || distinguishes (singletonReturnSignature [32]) b4930) = true := by
  rw [baseline4930, Bool.true_or]

def b4931 : Bucket := ([3906, 378, 1302], [[10, 8, 3, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs4931 : b4931.2.all (fun w => decide (numericShortKey w = b4931.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4931 : (mixedCheck b4931 || distinguishes numericPairs b4931) = true := by
  rw [show mixedCheck b4931 = true from (numericMixedCheck_eq b4931).symm.trans (by decide +kernel : numericMixedCheck b4931 = true), Bool.true_or]

private theorem pass4931 : (mixedCheck b4931 || distinguishes numericPairs b4931 || distinguishes (singletonReturnSignature [32]) b4931) = true := by
  rw [baseline4931, Bool.true_or]

def b4932 : Bucket := ([3906, 378, 1385], [[10, 4, 4, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4932 : b4932.2.all (fun w => decide (numericShortKey w = b4932.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4932 : (mixedCheck b4932 || distinguishes numericPairs b4932) = true := by
  rw [show mixedCheck b4932 = true from (numericMixedCheck_eq b4932).symm.trans (by decide +kernel : numericMixedCheck b4932 = true), Bool.true_or]

private theorem pass4932 : (mixedCheck b4932 || distinguishes numericPairs b4932 || distinguishes (singletonReturnSignature [32]) b4932) = true := by
  rw [baseline4932, Bool.true_or]

def b4933 : Bucket := ([3906, 382, 1360], [[7, 7, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4933 : b4933.2.all (fun w => decide (numericShortKey w = b4933.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4933 : (mixedCheck b4933 || distinguishes numericPairs b4933) = true := by
  rw [show mixedCheck b4933 = true from (numericMixedCheck_eq b4933).symm.trans (by decide +kernel : numericMixedCheck b4933 = true), Bool.true_or]

private theorem pass4933 : (mixedCheck b4933 || distinguishes numericPairs b4933 || distinguishes (singletonReturnSignature [32]) b4933) = true := by
  rw [baseline4933, Bool.true_or]

def b4934 : Bucket := ([3907, 341, 1132], [[6, 5, 5, 5, 4, 4, 3, 2, 1, 1, 1]])

private theorem hs4934 : b4934.2.all (fun w => decide (numericShortKey w = b4934.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4934 : (mixedCheck b4934 || distinguishes numericPairs b4934) = true := by
  rw [show mixedCheck b4934 = true from (numericMixedCheck_eq b4934).symm.trans (by decide +kernel : numericMixedCheck b4934 = true), Bool.true_or]

private theorem pass4934 : (mixedCheck b4934 || distinguishes numericPairs b4934 || distinguishes (singletonReturnSignature [32]) b4934) = true := by
  rw [baseline4934, Bool.true_or]

def b4935 : Bucket := ([3908, 353, 1189], [[6, 5, 5, 5, 4, 4, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs4935 : b4935.2.all (fun w => decide (numericShortKey w = b4935.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4935 : (mixedCheck b4935 || distinguishes numericPairs b4935) = true := by
  rw [show mixedCheck b4935 = true from (numericMixedCheck_eq b4935).symm.trans (by decide +kernel : numericMixedCheck b4935 = true), Bool.true_or]

private theorem pass4935 : (mixedCheck b4935 || distinguishes numericPairs b4935 || distinguishes (singletonReturnSignature [32]) b4935) = true := by
  rw [baseline4935, Bool.true_or]

def b4936 : Bucket := ([3908, 371, 1305], [[7, 5, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4936 : b4936.2.all (fun w => decide (numericShortKey w = b4936.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4936 : (mixedCheck b4936 || distinguishes numericPairs b4936) = true := by
  rw [show mixedCheck b4936 = true from (numericMixedCheck_eq b4936).symm.trans (by decide +kernel : numericMixedCheck b4936 = true), Bool.true_or]

private theorem pass4936 : (mixedCheck b4936 || distinguishes numericPairs b4936 || distinguishes (singletonReturnSignature [32]) b4936) = true := by
  rw [baseline4936, Bool.true_or]

def b4937 : Bucket := ([3908, 372, 1300], [[7, 5, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4937 : b4937.2.all (fun w => decide (numericShortKey w = b4937.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4937 : (mixedCheck b4937 || distinguishes numericPairs b4937) = true := by
  rw [show mixedCheck b4937 = true from (numericMixedCheck_eq b4937).symm.trans (by decide +kernel : numericMixedCheck b4937 = true), Bool.true_or]

private theorem pass4937 : (mixedCheck b4937 || distinguishes numericPairs b4937 || distinguishes (singletonReturnSignature [32]) b4937) = true := by
  rw [baseline4937, Bool.true_or]

def b4938 : Bucket := ([3908, 377, 1341], [[7, 7, 5, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs4938 : b4938.2.all (fun w => decide (numericShortKey w = b4938.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4938 : (mixedCheck b4938 || distinguishes numericPairs b4938) = true := by
  rw [show mixedCheck b4938 = true from (numericMixedCheck_eq b4938).symm.trans (by decide +kernel : numericMixedCheck b4938 = true), Bool.true_or]

private theorem pass4938 : (mixedCheck b4938 || distinguishes numericPairs b4938 || distinguishes (singletonReturnSignature [32]) b4938) = true := by
  rw [baseline4938, Bool.true_or]

def b4939 : Bucket := ([3908, 389, 1369], [[9, 9, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4939 : b4939.2.all (fun w => decide (numericShortKey w = b4939.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4939 : (mixedCheck b4939 || distinguishes numericPairs b4939) = true := by
  rw [show mixedCheck b4939 = true from (numericMixedCheck_eq b4939).symm.trans (by decide +kernel : numericMixedCheck b4939 = true), Bool.true_or]

private theorem pass4939 : (mixedCheck b4939 || distinguishes numericPairs b4939 || distinguishes (singletonReturnSignature [32]) b4939) = true := by
  rw [baseline4939, Bool.true_or]

def b4940 : Bucket := ([3909, 352, 1175], [[6, 5, 5, 4, 4, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs4940 : b4940.2.all (fun w => decide (numericShortKey w = b4940.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4940 : (mixedCheck b4940 || distinguishes numericPairs b4940) = true := by
  rw [show mixedCheck b4940 = true from (numericMixedCheck_eq b4940).symm.trans (by decide +kernel : numericMixedCheck b4940 = true), Bool.true_or]

private theorem pass4940 : (mixedCheck b4940 || distinguishes numericPairs b4940 || distinguishes (singletonReturnSignature [32]) b4940) = true := by
  rw [baseline4940, Bool.true_or]

def b4941 : Bucket := ([3909, 352, 1216], [[8, 6, 3, 3, 3, 3, 3, 3, 3, 1, 1]])

private theorem hs4941 : b4941.2.all (fun w => decide (numericShortKey w = b4941.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4941 : (mixedCheck b4941 || distinguishes numericPairs b4941) = true := by
  rw [show mixedCheck b4941 = true from (numericMixedCheck_eq b4941).symm.trans (by decide +kernel : numericMixedCheck b4941 = true), Bool.true_or]

private theorem pass4941 : (mixedCheck b4941 || distinguishes numericPairs b4941 || distinguishes (singletonReturnSignature [32]) b4941) = true := by
  rw [baseline4941, Bool.true_or]

def b4942 : Bucket := ([3909, 356, 1238], [[8, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2]])

private theorem hs4942 : b4942.2.all (fun w => decide (numericShortKey w = b4942.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4942 : (mixedCheck b4942 || distinguishes numericPairs b4942) = true := by
  rw [show mixedCheck b4942 = true from (numericMixedCheck_eq b4942).symm.trans (by decide +kernel : numericMixedCheck b4942 = true), Bool.true_or]

private theorem pass4942 : (mixedCheck b4942 || distinguishes numericPairs b4942 || distinguishes (singletonReturnSignature [32]) b4942) = true := by
  rw [baseline4942, Bool.true_or]

def b4943 : Bucket := ([3909, 381, 1303], [[7, 7, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4943 : b4943.2.all (fun w => decide (numericShortKey w = b4943.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4943 : (mixedCheck b4943 || distinguishes numericPairs b4943) = true := by
  rw [show mixedCheck b4943 = true from (numericMixedCheck_eq b4943).symm.trans (by decide +kernel : numericMixedCheck b4943 = true), Bool.true_or]

private theorem pass4943 : (mixedCheck b4943 || distinguishes numericPairs b4943 || distinguishes (singletonReturnSignature [32]) b4943) = true := by
  rw [baseline4943, Bool.true_or]

def b4944 : Bucket := ([3910, 404, 1495], [[14, 6, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4944 : b4944.2.all (fun w => decide (numericShortKey w = b4944.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4944 : (mixedCheck b4944 || distinguishes numericPairs b4944) = true := by
  rw [show mixedCheck b4944 = true from (numericMixedCheck_eq b4944).symm.trans (by decide +kernel : numericMixedCheck b4944 = true), Bool.true_or]

private theorem pass4944 : (mixedCheck b4944 || distinguishes numericPairs b4944 || distinguishes (singletonReturnSignature [32]) b4944) = true := by
  rw [baseline4944, Bool.true_or]

def b4945 : Bucket := ([3912, 340, 1128], [[6, 6, 5, 5, 4, 4, 3, 2, 1, 1]])

private theorem hs4945 : b4945.2.all (fun w => decide (numericShortKey w = b4945.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4945 : (mixedCheck b4945 || distinguishes numericPairs b4945) = true := by
  rw [show mixedCheck b4945 = true from (numericMixedCheck_eq b4945).symm.trans (by decide +kernel : numericMixedCheck b4945 = true), Bool.true_or]

private theorem pass4945 : (mixedCheck b4945 || distinguishes numericPairs b4945 || distinguishes (singletonReturnSignature [32]) b4945) = true := by
  rw [baseline4945, Bool.true_or]

def b4946 : Bucket := ([3912, 398, 1428], [[12, 6, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4946 : b4946.2.all (fun w => decide (numericShortKey w = b4946.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4946 : (mixedCheck b4946 || distinguishes numericPairs b4946) = true := by
  rw [show mixedCheck b4946 = true from (numericMixedCheck_eq b4946).symm.trans (by decide +kernel : numericMixedCheck b4946 = true), Bool.true_or]

private theorem pass4946 : (mixedCheck b4946 || distinguishes numericPairs b4946 || distinguishes (singletonReturnSignature [32]) b4946) = true := by
  rw [baseline4946, Bool.true_or]

def b4947 : Bucket := ([3913, 352, 1194], [[6, 5, 5, 4, 4, 4, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs4947 : b4947.2.all (fun w => decide (numericShortKey w = b4947.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4947 : (mixedCheck b4947 || distinguishes numericPairs b4947) = true := by
  rw [show mixedCheck b4947 = true from (numericMixedCheck_eq b4947).symm.trans (by decide +kernel : numericMixedCheck b4947 = true), Bool.true_or]

private theorem pass4947 : (mixedCheck b4947 || distinguishes numericPairs b4947 || distinguishes (singletonReturnSignature [32]) b4947) = true := by
  rw [baseline4947, Bool.true_or]

def b4948 : Bucket := ([3914, 359, 1244], [[7, 6, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs4948 : b4948.2.all (fun w => decide (numericShortKey w = b4948.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4948 : (mixedCheck b4948 || distinguishes numericPairs b4948) = true := by
  rw [show mixedCheck b4948 = true from (numericMixedCheck_eq b4948).symm.trans (by decide +kernel : numericMixedCheck b4948 = true), Bool.true_or]

private theorem pass4948 : (mixedCheck b4948 || distinguishes numericPairs b4948 || distinguishes (singletonReturnSignature [32]) b4948) = true := by
  rw [baseline4948, Bool.true_or]

def b4949 : Bucket := ([3915, 373, 1299], [[6, 6, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4949 : b4949.2.all (fun w => decide (numericShortKey w = b4949.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4949 : (mixedCheck b4949 || distinguishes numericPairs b4949) = true := by
  rw [show mixedCheck b4949 = true from (numericMixedCheck_eq b4949).symm.trans (by decide +kernel : numericMixedCheck b4949 = true), Bool.true_or]

private theorem pass4949 : (mixedCheck b4949 || distinguishes numericPairs b4949 || distinguishes (singletonReturnSignature [32]) b4949) = true := by
  rw [baseline4949, Bool.true_or]

def b4950 : Bucket := ([3915, 374, 1347], [[8, 4, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4950 : b4950.2.all (fun w => decide (numericShortKey w = b4950.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4950 : (mixedCheck b4950 || distinguishes numericPairs b4950) = true := by
  rw [show mixedCheck b4950 = true from (numericMixedCheck_eq b4950).symm.trans (by decide +kernel : numericMixedCheck b4950 = true), Bool.true_or]

private theorem pass4950 : (mixedCheck b4950 || distinguishes numericPairs b4950 || distinguishes (singletonReturnSignature [32]) b4950) = true := by
  rw [baseline4950, Bool.true_or]

def b4951 : Bucket := ([3916, 344, 1142], [[6, 5, 5, 5, 4, 4, 2, 2, 2, 1, 1]])

private theorem hs4951 : b4951.2.all (fun w => decide (numericShortKey w = b4951.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4951 : (mixedCheck b4951 || distinguishes numericPairs b4951) = true := by
  rw [show mixedCheck b4951 = true from (numericMixedCheck_eq b4951).symm.trans (by decide +kernel : numericMixedCheck b4951 = true), Bool.true_or]

private theorem pass4951 : (mixedCheck b4951 || distinguishes numericPairs b4951 || distinguishes (singletonReturnSignature [32]) b4951) = true := by
  rw [baseline4951, Bool.true_or]

def b4952 : Bucket := ([3916, 349, 1207], [[7, 4, 4, 4, 3, 3, 3, 3, 2, 2, 1, 1]])

private theorem hs4952 : b4952.2.all (fun w => decide (numericShortKey w = b4952.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4952 : (mixedCheck b4952 || distinguishes numericPairs b4952) = true := by
  rw [show mixedCheck b4952 = true from (numericMixedCheck_eq b4952).symm.trans (by decide +kernel : numericMixedCheck b4952 = true), Bool.true_or]

private theorem pass4952 : (mixedCheck b4952 || distinguishes numericPairs b4952 || distinguishes (singletonReturnSignature [32]) b4952) = true := by
  rw [baseline4952, Bool.true_or]

def b4953 : Bucket := ([3916, 352, 1182], [[7, 7, 4, 3, 3, 3, 3, 3, 2, 2]])

private theorem hs4953 : b4953.2.all (fun w => decide (numericShortKey w = b4953.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4953 : (mixedCheck b4953 || distinguishes numericPairs b4953) = true := by
  rw [show mixedCheck b4953 = true from (numericMixedCheck_eq b4953).symm.trans (by decide +kernel : numericMixedCheck b4953 = true), Bool.true_or]

private theorem pass4953 : (mixedCheck b4953 || distinguishes numericPairs b4953 || distinguishes (singletonReturnSignature [32]) b4953) = true := by
  rw [baseline4953, Bool.true_or]

def b4954 : Bucket := ([3916, 371, 1267], [[9, 7, 7, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs4954 : b4954.2.all (fun w => decide (numericShortKey w = b4954.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4954 : (mixedCheck b4954 || distinguishes numericPairs b4954) = true := by
  rw [show mixedCheck b4954 = true from (numericMixedCheck_eq b4954).symm.trans (by decide +kernel : numericMixedCheck b4954 = true), Bool.true_or]

private theorem pass4954 : (mixedCheck b4954 || distinguishes numericPairs b4954 || distinguishes (singletonReturnSignature [32]) b4954) = true := by
  rw [baseline4954, Bool.true_or]

def b4955 : Bucket := ([3916, 390, 1374], [[11, 10, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4955 : b4955.2.all (fun w => decide (numericShortKey w = b4955.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4955 : (mixedCheck b4955 || distinguishes numericPairs b4955) = true := by
  rw [show mixedCheck b4955 = true from (numericMixedCheck_eq b4955).symm.trans (by decide +kernel : numericMixedCheck b4955 = true), Bool.true_or]

private theorem pass4955 : (mixedCheck b4955 || distinguishes numericPairs b4955 || distinguishes (singletonReturnSignature [32]) b4955) = true := by
  rw [baseline4955, Bool.true_or]

def b4956 : Bucket := ([3917, 391, 1377], [[10, 9, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4956 : b4956.2.all (fun w => decide (numericShortKey w = b4956.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4956 : (mixedCheck b4956 || distinguishes numericPairs b4956) = true := by
  rw [show mixedCheck b4956 = true from (numericMixedCheck_eq b4956).symm.trans (by decide +kernel : numericMixedCheck b4956 = true), Bool.true_or]

private theorem pass4956 : (mixedCheck b4956 || distinguishes numericPairs b4956 || distinguishes (singletonReturnSignature [32]) b4956) = true := by
  rw [baseline4956, Bool.true_or]

def b4957 : Bucket := ([3918, 342, 1134], [[6, 6, 5, 4, 4, 3, 3, 3, 2, 1]])

private theorem hs4957 : b4957.2.all (fun w => decide (numericShortKey w = b4957.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4957 : (mixedCheck b4957 || distinguishes numericPairs b4957) = true := by
  rw [show mixedCheck b4957 = true from (numericMixedCheck_eq b4957).symm.trans (by decide +kernel : numericMixedCheck b4957 = true), Bool.true_or]

private theorem pass4957 : (mixedCheck b4957 || distinguishes numericPairs b4957 || distinguishes (singletonReturnSignature [32]) b4957) = true := by
  rw [baseline4957, Bool.true_or]

def b4958 : Bucket := ([3918, 370, 1270], [[8, 8, 3, 3, 3, 2, 2, 2, 2, 2, 2]])

private theorem hs4958 : b4958.2.all (fun w => decide (numericShortKey w = b4958.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4958 : (mixedCheck b4958 || distinguishes numericPairs b4958) = true := by
  rw [show mixedCheck b4958 = true from (numericMixedCheck_eq b4958).symm.trans (by decide +kernel : numericMixedCheck b4958 = true), Bool.true_or]

private theorem pass4958 : (mixedCheck b4958 || distinguishes numericPairs b4958 || distinguishes (singletonReturnSignature [32]) b4958) = true := by
  rw [baseline4958, Bool.true_or]

def b4959 : Bucket := ([3918, 399, 1431], [[13, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4959 : b4959.2.all (fun w => decide (numericShortKey w = b4959.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4959 : (mixedCheck b4959 || distinguishes numericPairs b4959) = true := by
  rw [show mixedCheck b4959 = true from (numericMixedCheck_eq b4959).symm.trans (by decide +kernel : numericMixedCheck b4959 = true), Bool.true_or]

private theorem pass4959 : (mixedCheck b4959 || distinguishes numericPairs b4959 || distinguishes (singletonReturnSignature [32]) b4959) = true := by
  rw [baseline4959, Bool.true_or]

def b4960 : Bucket := ([3918, 402, 1462], [[14, 7, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4960 : b4960.2.all (fun w => decide (numericShortKey w = b4960.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4960 : (mixedCheck b4960 || distinguishes numericPairs b4960) = true := by
  rw [show mixedCheck b4960 = true from (numericMixedCheck_eq b4960).symm.trans (by decide +kernel : numericMixedCheck b4960 = true), Bool.true_or]

private theorem pass4960 : (mixedCheck b4960 || distinguishes numericPairs b4960 || distinguishes (singletonReturnSignature [32]) b4960) = true := by
  rw [baseline4960, Bool.true_or]

def b4961 : Bucket := ([3919, 397, 1437], [[13, 9, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4961 : b4961.2.all (fun w => decide (numericShortKey w = b4961.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4961 : (mixedCheck b4961 || distinguishes numericPairs b4961) = true := by
  rw [show mixedCheck b4961 = true from (numericMixedCheck_eq b4961).symm.trans (by decide +kernel : numericMixedCheck b4961 = true), Bool.true_or]

private theorem pass4961 : (mixedCheck b4961 || distinguishes numericPairs b4961 || distinguishes (singletonReturnSignature [32]) b4961) = true := by
  rw [baseline4961, Bool.true_or]

def b4962 : Bucket := ([3920, 338, 1099], [[7, 6, 5, 4, 3, 3, 3, 3, 3]])

private theorem hs4962 : b4962.2.all (fun w => decide (numericShortKey w = b4962.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4962 : (mixedCheck b4962 || distinguishes numericPairs b4962) = true := by
  rw [show mixedCheck b4962 = true from (numericMixedCheck_eq b4962).symm.trans (by decide +kernel : numericMixedCheck b4962 = true), Bool.true_or]

private theorem pass4962 : (mixedCheck b4962 || distinguishes numericPairs b4962 || distinguishes (singletonReturnSignature [32]) b4962) = true := by
  rw [baseline4962, Bool.true_or]

def b4963 : Bucket := ([3920, 339, 1111], [[7, 6, 6, 6, 5, 2, 2, 2, 1]])

private theorem hs4963 : b4963.2.all (fun w => decide (numericShortKey w = b4963.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4963 : (mixedCheck b4963 || distinguishes numericPairs b4963) = true := by
  rw [show mixedCheck b4963 = true from (numericMixedCheck_eq b4963).symm.trans (by decide +kernel : numericMixedCheck b4963 = true), Bool.true_or]

private theorem pass4963 : (mixedCheck b4963 || distinguishes numericPairs b4963 || distinguishes (singletonReturnSignature [32]) b4963) = true := by
  rw [baseline4963, Bool.true_or]

def b4964 : Bucket := ([3920, 379, 1360], [[11, 4, 4, 4, 2, 2, 2, 2, 2, 2, 2], [11, 11, 4, 4, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4964 : b4964.2.all (fun w => decide (numericShortKey w = b4964.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4964 : (mixedCheck b4964 || distinguishes numericPairs b4964) = true := by
  rw [show mixedCheck b4964 = true from (numericMixedCheck_eq b4964).symm.trans (by decide +kernel : numericMixedCheck b4964 = true), Bool.true_or]

private theorem pass4964 : (mixedCheck b4964 || distinguishes numericPairs b4964 || distinguishes (singletonReturnSignature [32]) b4964) = true := by
  rw [baseline4964, Bool.true_or]

def b4965 : Bucket := ([3920, 392, 1442], [[11, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4965 : b4965.2.all (fun w => decide (numericShortKey w = b4965.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4965 : (mixedCheck b4965 || distinguishes numericPairs b4965) = true := by
  rw [show mixedCheck b4965 = true from (numericMixedCheck_eq b4965).symm.trans (by decide +kernel : numericMixedCheck b4965 = true), Bool.true_or]

private theorem pass4965 : (mixedCheck b4965 || distinguishes numericPairs b4965 || distinguishes (singletonReturnSignature [32]) b4965) = true := by
  rw [baseline4965, Bool.true_or]

def b4966 : Bucket := ([3920, 403, 1504], [[14, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], [14, 5, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4966 : b4966.2.all (fun w => decide (numericShortKey w = b4966.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4966 : (mixedCheck b4966 || distinguishes numericPairs b4966) = true := by
  rw [show mixedCheck b4966 = true from (numericMixedCheck_eq b4966).symm.trans (by decide +kernel : numericMixedCheck b4966 = true), Bool.true_or]

private theorem pass4966 : (mixedCheck b4966 || distinguishes numericPairs b4966 || distinguishes (singletonReturnSignature [32]) b4966) = true := by
  rw [baseline4966, Bool.true_or]

def b4967 : Bucket := ([3921, 373, 1284], [[7, 6, 5, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4967 : b4967.2.all (fun w => decide (numericShortKey w = b4967.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4967 : (mixedCheck b4967 || distinguishes numericPairs b4967) = true := by
  rw [show mixedCheck b4967 = true from (numericMixedCheck_eq b4967).symm.trans (by decide +kernel : numericMixedCheck b4967 = true), Bool.true_or]

private theorem pass4967 : (mixedCheck b4967 || distinguishes numericPairs b4967 || distinguishes (singletonReturnSignature [32]) b4967) = true := by
  rw [baseline4967, Bool.true_or]

def b4968 : Bucket := ([3922, 373, 1271], [[7, 5, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4968 : b4968.2.all (fun w => decide (numericShortKey w = b4968.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4968 : (mixedCheck b4968 || distinguishes numericPairs b4968) = true := by
  rw [show mixedCheck b4968 = true from (numericMixedCheck_eq b4968).symm.trans (by decide +kernel : numericMixedCheck b4968 = true), Bool.true_or]

private theorem pass4968 : (mixedCheck b4968 || distinguishes numericPairs b4968 || distinguishes (singletonReturnSignature [32]) b4968) = true := by
  rw [baseline4968, Bool.true_or]

def b4969 : Bucket := ([3923, 342, 1148], [[8, 8, 7, 7, 2, 2, 1, 1, 1]])

private theorem hs4969 : b4969.2.all (fun w => decide (numericShortKey w = b4969.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4969 : (mixedCheck b4969 || distinguishes numericPairs b4969) = true := by
  rw [show mixedCheck b4969 = true from (numericMixedCheck_eq b4969).symm.trans (by decide +kernel : numericMixedCheck b4969 = true), Bool.true_or]

private theorem pass4969 : (mixedCheck b4969 || distinguishes numericPairs b4969 || distinguishes (singletonReturnSignature [32]) b4969) = true := by
  rw [baseline4969, Bool.true_or]

def b4970 : Bucket := ([3923, 356, 1200], [[7, 5, 5, 4, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs4970 : b4970.2.all (fun w => decide (numericShortKey w = b4970.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4970 : (mixedCheck b4970 || distinguishes numericPairs b4970) = true := by
  rw [show mixedCheck b4970 = true from (numericMixedCheck_eq b4970).symm.trans (by decide +kernel : numericMixedCheck b4970 = true), Bool.true_or]

private theorem pass4970 : (mixedCheck b4970 || distinguishes numericPairs b4970 || distinguishes (singletonReturnSignature [32]) b4970) = true := by
  rw [baseline4970, Bool.true_or]

def b4971 : Bucket := ([3923, 373, 1305], [[7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4971 : b4971.2.all (fun w => decide (numericShortKey w = b4971.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4971 : (mixedCheck b4971 || distinguishes numericPairs b4971) = true := by
  rw [show mixedCheck b4971 = true from (numericMixedCheck_eq b4971).symm.trans (by decide +kernel : numericMixedCheck b4971 = true), Bool.true_or]

private theorem pass4971 : (mixedCheck b4971 || distinguishes numericPairs b4971 || distinguishes (singletonReturnSignature [32]) b4971) = true := by
  rw [baseline4971, Bool.true_or]

def b4972 : Bucket := ([3924, 392, 1422], [[11, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4972 : b4972.2.all (fun w => decide (numericShortKey w = b4972.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4972 : (mixedCheck b4972 || distinguishes numericPairs b4972) = true := by
  rw [show mixedCheck b4972 = true from (numericMixedCheck_eq b4972).symm.trans (by decide +kernel : numericMixedCheck b4972 = true), Bool.true_or]

private theorem pass4972 : (mixedCheck b4972 || distinguishes numericPairs b4972 || distinguishes (singletonReturnSignature [32]) b4972) = true := by
  rw [baseline4972, Bool.true_or]

def b4973 : Bucket := ([3925, 375, 1295], [[7, 7, 7, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4973 : b4973.2.all (fun w => decide (numericShortKey w = b4973.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4973 : (mixedCheck b4973 || distinguishes numericPairs b4973) = true := by
  rw [show mixedCheck b4973 = true from (numericMixedCheck_eq b4973).symm.trans (by decide +kernel : numericMixedCheck b4973 = true), Bool.true_or]

private theorem pass4973 : (mixedCheck b4973 || distinguishes numericPairs b4973 || distinguishes (singletonReturnSignature [32]) b4973) = true := by
  rw [baseline4973, Bool.true_or]

def b4974 : Bucket := ([3926, 375, 1295], [[7, 6, 6, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4974 : b4974.2.all (fun w => decide (numericShortKey w = b4974.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4974 : (mixedCheck b4974 || distinguishes numericPairs b4974) = true := by
  rw [show mixedCheck b4974 = true from (numericMixedCheck_eq b4974).symm.trans (by decide +kernel : numericMixedCheck b4974 = true), Bool.true_or]

private theorem pass4974 : (mixedCheck b4974 || distinguishes numericPairs b4974 || distinguishes (singletonReturnSignature [32]) b4974) = true := by
  rw [baseline4974, Bool.true_or]

def b4975 : Bucket := ([3927, 343, 1155], [[8, 5, 4, 3, 3, 3, 3, 3, 3, 2]])

private theorem hs4975 : b4975.2.all (fun w => decide (numericShortKey w = b4975.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4975 : (mixedCheck b4975 || distinguishes numericPairs b4975) = true := by
  rw [show mixedCheck b4975 = true from (numericMixedCheck_eq b4975).symm.trans (by decide +kernel : numericMixedCheck b4975 = true), Bool.true_or]

private theorem pass4975 : (mixedCheck b4975 || distinguishes numericPairs b4975 || distinguishes (singletonReturnSignature [32]) b4975) = true := by
  rw [baseline4975, Bool.true_or]

def b4976 : Bucket := ([3927, 347, 1151], [[6, 5, 5, 5, 3, 3, 3, 2, 2, 2, 1]])

private theorem hs4976 : b4976.2.all (fun w => decide (numericShortKey w = b4976.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4976 : (mixedCheck b4976 || distinguishes numericPairs b4976) = true := by
  rw [show mixedCheck b4976 = true from (numericMixedCheck_eq b4976).symm.trans (by decide +kernel : numericMixedCheck b4976 = true), Bool.true_or]

private theorem pass4976 : (mixedCheck b4976 || distinguishes numericPairs b4976 || distinguishes (singletonReturnSignature [32]) b4976) = true := by
  rw [baseline4976, Bool.true_or]

def b4977 : Bucket := ([3927, 352, 1179], [[6, 6, 6, 6, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs4977 : b4977.2.all (fun w => decide (numericShortKey w = b4977.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4977 : (mixedCheck b4977 || distinguishes numericPairs b4977) = true := by
  rw [show mixedCheck b4977 = true from (numericMixedCheck_eq b4977).symm.trans (by decide +kernel : numericMixedCheck b4977 = true), Bool.true_or]

private theorem pass4977 : (mixedCheck b4977 || distinguishes numericPairs b4977 || distinguishes (singletonReturnSignature [32]) b4977) = true := by
  rw [baseline4977, Bool.true_or]

def b4978 : Bucket := ([3928, 352, 1198], [[6, 6, 4, 3, 3, 3, 3, 2, 2, 2, 2, 1]])

private theorem hs4978 : b4978.2.all (fun w => decide (numericShortKey w = b4978.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4978 : (mixedCheck b4978 || distinguishes numericPairs b4978) = true := by
  rw [show mixedCheck b4978 = true from (numericMixedCheck_eq b4978).symm.trans (by decide +kernel : numericMixedCheck b4978 = true), Bool.true_or]

private theorem pass4978 : (mixedCheck b4978 || distinguishes numericPairs b4978 || distinguishes (singletonReturnSignature [32]) b4978) = true := by
  rw [baseline4978, Bool.true_or]

def b4979 : Bucket := ([3928, 363, 1279], [[7, 5, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4979 : b4979.2.all (fun w => decide (numericShortKey w = b4979.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4979 : (mixedCheck b4979 || distinguishes numericPairs b4979) = true := by
  rw [show mixedCheck b4979 = true from (numericMixedCheck_eq b4979).symm.trans (by decide +kernel : numericMixedCheck b4979 = true), Bool.true_or]

private theorem pass4979 : (mixedCheck b4979 || distinguishes numericPairs b4979 || distinguishes (singletonReturnSignature [32]) b4979) = true := by
  rw [baseline4979, Bool.true_or]

def b4980 : Bucket := ([3928, 374, 1273], [[7, 5, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4980 : b4980.2.all (fun w => decide (numericShortKey w = b4980.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4980 : (mixedCheck b4980 || distinguishes numericPairs b4980) = true := by
  rw [show mixedCheck b4980 = true from (numericMixedCheck_eq b4980).symm.trans (by decide +kernel : numericMixedCheck b4980 = true), Bool.true_or]

private theorem pass4980 : (mixedCheck b4980 || distinguishes numericPairs b4980 || distinguishes (singletonReturnSignature [32]) b4980) = true := by
  rw [baseline4980, Bool.true_or]

def b4981 : Bucket := ([3928, 384, 1339], [[9, 6, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4981 : b4981.2.all (fun w => decide (numericShortKey w = b4981.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4981 : (mixedCheck b4981 || distinguishes numericPairs b4981) = true := by
  rw [show mixedCheck b4981 = true from (numericMixedCheck_eq b4981).symm.trans (by decide +kernel : numericMixedCheck b4981 = true), Bool.true_or]

private theorem pass4981 : (mixedCheck b4981 || distinguishes numericPairs b4981 || distinguishes (singletonReturnSignature [32]) b4981) = true := by
  rw [baseline4981, Bool.true_or]

def b4982 : Bucket := ([3928, 400, 1450], [[13, 8, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4982 : b4982.2.all (fun w => decide (numericShortKey w = b4982.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4982 : (mixedCheck b4982 || distinguishes numericPairs b4982) = true := by
  rw [show mixedCheck b4982 = true from (numericMixedCheck_eq b4982).symm.trans (by decide +kernel : numericMixedCheck b4982 = true), Bool.true_or]

private theorem pass4982 : (mixedCheck b4982 || distinguishes numericPairs b4982 || distinguishes (singletonReturnSignature [32]) b4982) = true := by
  rw [baseline4982, Bool.true_or]

def b4983 : Bucket := ([3929, 348, 1174], [[6, 5, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs4983 : b4983.2.all (fun w => decide (numericShortKey w = b4983.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4983 : (mixedCheck b4983 || distinguishes numericPairs b4983) = true := by
  rw [show mixedCheck b4983 = true from (numericMixedCheck_eq b4983).symm.trans (by decide +kernel : numericMixedCheck b4983 = true), Bool.true_or]

private theorem pass4983 : (mixedCheck b4983 || distinguishes numericPairs b4983 || distinguishes (singletonReturnSignature [32]) b4983) = true := by
  rw [baseline4983, Bool.true_or]

def b4984 : Bucket := ([3929, 350, 1175], [[6, 5, 4, 4, 3, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs4984 : b4984.2.all (fun w => decide (numericShortKey w = b4984.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4984 : (mixedCheck b4984 || distinguishes numericPairs b4984) = true := by
  rw [show mixedCheck b4984 = true from (numericMixedCheck_eq b4984).symm.trans (by decide +kernel : numericMixedCheck b4984 = true), Bool.true_or]

private theorem pass4984 : (mixedCheck b4984 || distinguishes numericPairs b4984 || distinguishes (singletonReturnSignature [32]) b4984) = true := by
  rw [baseline4984, Bool.true_or]

def b4985 : Bucket := ([3930, 350, 1194], [[6, 6, 4, 3, 3, 3, 3, 3, 2, 2, 1, 1]])

private theorem hs4985 : b4985.2.all (fun w => decide (numericShortKey w = b4985.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4985 : (mixedCheck b4985 || distinguishes numericPairs b4985) = true := by
  rw [show mixedCheck b4985 = true from (numericMixedCheck_eq b4985).symm.trans (by decide +kernel : numericMixedCheck b4985 = true), Bool.true_or]

private theorem pass4985 : (mixedCheck b4985 || distinguishes numericPairs b4985 || distinguishes (singletonReturnSignature [32]) b4985) = true := by
  rw [baseline4985, Bool.true_or]

def b4986 : Bucket := ([3930, 380, 1382], [[9, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4986 : b4986.2.all (fun w => decide (numericShortKey w = b4986.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4986 : (mixedCheck b4986 || distinguishes numericPairs b4986) = true := by
  rw [show mixedCheck b4986 = true from (numericMixedCheck_eq b4986).symm.trans (by decide +kernel : numericMixedCheck b4986 = true), Bool.true_or]

private theorem pass4986 : (mixedCheck b4986 || distinguishes numericPairs b4986 || distinguishes (singletonReturnSignature [32]) b4986) = true := by
  rw [baseline4986, Bool.true_or]

def b4987 : Bucket := ([3930, 387, 1380], [[8, 8, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4987 : b4987.2.all (fun w => decide (numericShortKey w = b4987.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4987 : (mixedCheck b4987 || distinguishes numericPairs b4987) = true := by
  rw [show mixedCheck b4987 = true from (numericMixedCheck_eq b4987).symm.trans (by decide +kernel : numericMixedCheck b4987 = true), Bool.true_or]

private theorem pass4987 : (mixedCheck b4987 || distinguishes numericPairs b4987 || distinguishes (singletonReturnSignature [32]) b4987) = true := by
  rw [baseline4987, Bool.true_or]

def b4988 : Bucket := ([3933, 359, 1247], [[6, 4, 4, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs4988 : b4988.2.all (fun w => decide (numericShortKey w = b4988.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4988 : (mixedCheck b4988 || distinguishes numericPairs b4988) = true := by
  rw [show mixedCheck b4988 = true from (numericMixedCheck_eq b4988).symm.trans (by decide +kernel : numericMixedCheck b4988 = true), Bool.true_or]

private theorem pass4988 : (mixedCheck b4988 || distinguishes numericPairs b4988 || distinguishes (singletonReturnSignature [32]) b4988) = true := by
  rw [baseline4988, Bool.true_or]

def b4989 : Bucket := ([3933, 375, 1274], [[7, 5, 5, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4989 : b4989.2.all (fun w => decide (numericShortKey w = b4989.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4989 : (mixedCheck b4989 || distinguishes numericPairs b4989) = true := by
  rw [show mixedCheck b4989 = true from (numericMixedCheck_eq b4989).symm.trans (by decide +kernel : numericMixedCheck b4989 = true), Bool.true_or]

private theorem pass4989 : (mixedCheck b4989 || distinguishes numericPairs b4989 || distinguishes (singletonReturnSignature [32]) b4989) = true := by
  rw [baseline4989, Bool.true_or]

def b4990 : Bucket := ([3933, 388, 1375], [[10, 9, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4990 : b4990.2.all (fun w => decide (numericShortKey w = b4990.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4990 : (mixedCheck b4990 || distinguishes numericPairs b4990) = true := by
  rw [show mixedCheck b4990 = true from (numericMixedCheck_eq b4990).symm.trans (by decide +kernel : numericMixedCheck b4990 = true), Bool.true_or]

private theorem pass4990 : (mixedCheck b4990 || distinguishes numericPairs b4990 || distinguishes (singletonReturnSignature [32]) b4990) = true := by
  rw [baseline4990, Bool.true_or]

def b4991 : Bucket := ([3933, 402, 1476], [[13, 5, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4991 : b4991.2.all (fun w => decide (numericShortKey w = b4991.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4991 : (mixedCheck b4991 || distinguishes numericPairs b4991) = true := by
  rw [show mixedCheck b4991 = true from (numericMixedCheck_eq b4991).symm.trans (by decide +kernel : numericMixedCheck b4991 = true), Bool.true_or]

private theorem pass4991 : (mixedCheck b4991 || distinguishes numericPairs b4991 || distinguishes (singletonReturnSignature [32]) b4991) = true := by
  rw [baseline4991, Bool.true_or]

def chunk38 : List Bucket := [b4864, b4865, b4866, b4867, b4868, b4869, b4870, b4871, b4872, b4873, b4874, b4875, b4876, b4877, b4878, b4879, b4880, b4881, b4882, b4883, b4884, b4885, b4886, b4887, b4888, b4889, b4890, b4891, b4892, b4893, b4894, b4895, b4896, b4897, b4898, b4899, b4900, b4901, b4902, b4903, b4904, b4905, b4906, b4907, b4908, b4909, b4910, b4911, b4912, b4913, b4914, b4915, b4916, b4917, b4918, b4919, b4920, b4921, b4922, b4923, b4924, b4925, b4926, b4927, b4928, b4929, b4930, b4931, b4932, b4933, b4934, b4935, b4936, b4937, b4938, b4939, b4940, b4941, b4942, b4943, b4944, b4945, b4946, b4947, b4948, b4949, b4950, b4951, b4952, b4953, b4954, b4955, b4956, b4957, b4958, b4959, b4960, b4961, b4962, b4963, b4964, b4965, b4966, b4967, b4968, b4969, b4970, b4971, b4972, b4973, b4974, b4975, b4976, b4977, b4978, b4979, b4980, b4981, b4982, b4983, b4984, b4985, b4986, b4987, b4988, b4989, b4990, b4991]

theorem chunk38_checks : chunk38.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnSignature [32]) g) = true := by
  simp only [chunk38, List.all_cons, List.all_nil, Bool.true_and, pass4864, pass4865, pass4866, pass4867, pass4868, pass4869, pass4870, pass4871, pass4872, pass4873, pass4874, pass4875, pass4876, pass4877, pass4878, pass4879, pass4880, pass4881, pass4882, pass4883, pass4884, pass4885, pass4886, pass4887, pass4888, pass4889, pass4890, pass4891, pass4892, pass4893, pass4894, pass4895, pass4896, pass4897, pass4898, pass4899, pass4900, pass4901, pass4902, pass4903, pass4904, pass4905, pass4906, pass4907, pass4908, pass4909, pass4910, pass4911, pass4912, pass4913, pass4914, pass4915, pass4916, pass4917, pass4918, pass4919, pass4920, pass4921, pass4922, pass4923, pass4924, pass4925, pass4926, pass4927, pass4928, pass4929, pass4930, pass4931, pass4932, pass4933, pass4934, pass4935, pass4936, pass4937, pass4938, pass4939, pass4940, pass4941, pass4942, pass4943, pass4944, pass4945, pass4946, pass4947, pass4948, pass4949, pass4950, pass4951, pass4952, pass4953, pass4954, pass4955, pass4956, pass4957, pass4958, pass4959, pass4960, pass4961, pass4962, pass4963, pass4964, pass4965, pass4966, pass4967, pass4968, pass4969, pass4970, pass4971, pass4972, pass4973, pass4974, pass4975, pass4976, pass4977, pass4978, pass4979, pass4980, pass4981, pass4982, pass4983, pass4984, pass4985, pass4986, pass4987, pass4988, pass4989, pass4990, pass4991]

theorem chunk38_keys : chunk38.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk38, List.all_cons, List.all_nil, Bool.true_and, hs4864, hs4865, hs4866, hs4867, hs4868, hs4869, hs4870, hs4871, hs4872, hs4873, hs4874, hs4875, hs4876, hs4877, hs4878, hs4879, hs4880, hs4881, hs4882, hs4883, hs4884, hs4885, hs4886, hs4887, hs4888, hs4889, hs4890, hs4891, hs4892, hs4893, hs4894, hs4895, hs4896, hs4897, hs4898, hs4899, hs4900, hs4901, hs4902, hs4903, hs4904, hs4905, hs4906, hs4907, hs4908, hs4909, hs4910, hs4911, hs4912, hs4913, hs4914, hs4915, hs4916, hs4917, hs4918, hs4919, hs4920, hs4921, hs4922, hs4923, hs4924, hs4925, hs4926, hs4927, hs4928, hs4929, hs4930, hs4931, hs4932, hs4933, hs4934, hs4935, hs4936, hs4937, hs4938, hs4939, hs4940, hs4941, hs4942, hs4943, hs4944, hs4945, hs4946, hs4947, hs4948, hs4949, hs4950, hs4951, hs4952, hs4953, hs4954, hs4955, hs4956, hs4957, hs4958, hs4959, hs4960, hs4961, hs4962, hs4963, hs4964, hs4965, hs4966, hs4967, hs4968, hs4969, hs4970, hs4971, hs4972, hs4973, hs4974, hs4975, hs4976, hs4977, hs4978, hs4979, hs4980, hs4981, hs4982, hs4983, hs4984, hs4985, hs4986, hs4987, hs4988, hs4989, hs4990, hs4991]

end AllDiagrams.NumericCompact37
