import ReturnFeature

import ListCornerPeriodComparison

import MemoKey

namespace AllDiagrams.NumericCompact37

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b5888 : Bucket := ([4333, 369, 1339], [[7, 6, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs5888 : b5888.2.all (fun w => decide (numericShortKey w = b5888.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5888 : (mixedCheck b5888 || distinguishes numericPairs b5888) = true := by
  rw [show mixedCheck b5888 = true from (numericMixedCheck_eq b5888).symm.trans (by decide +kernel : numericMixedCheck b5888 = true), Bool.true_or]

private theorem pass5888 : (mixedCheck b5888 || distinguishes numericPairs b5888 || distinguishes (singletonReturnSignature [32]) b5888) = true := by
  rw [baseline5888, Bool.true_or]

def b5889 : Bucket := ([4333, 396, 1486], [[10, 6, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5889 : b5889.2.all (fun w => decide (numericShortKey w = b5889.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5889 : (mixedCheck b5889 || distinguishes numericPairs b5889) = true := by
  rw [show mixedCheck b5889 = true from (numericMixedCheck_eq b5889).symm.trans (by decide +kernel : numericMixedCheck b5889 = true), Bool.true_or]

private theorem pass5889 : (mixedCheck b5889 || distinguishes numericPairs b5889 || distinguishes (singletonReturnSignature [32]) b5889) = true := by
  rw [baseline5889, Bool.true_or]

def b5890 : Bucket := ([4335, 347, 1184], [[7, 7, 6, 4, 4, 4, 3, 1, 1]])

private theorem hs5890 : b5890.2.all (fun w => decide (numericShortKey w = b5890.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5890 : (mixedCheck b5890 || distinguishes numericPairs b5890) = true := by
  rw [show mixedCheck b5890 = true from (numericMixedCheck_eq b5890).symm.trans (by decide +kernel : numericMixedCheck b5890 = true), Bool.true_or]

private theorem pass5890 : (mixedCheck b5890 || distinguishes numericPairs b5890 || distinguishes (singletonReturnSignature [32]) b5890) = true := by
  rw [baseline5890, Bool.true_or]

def b5891 : Bucket := ([4335, 373, 1335], [[6, 6, 6, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs5891 : b5891.2.all (fun w => decide (numericShortKey w = b5891.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5891 : (mixedCheck b5891 || distinguishes numericPairs b5891) = true := by
  rw [show mixedCheck b5891 = true from (numericMixedCheck_eq b5891).symm.trans (by decide +kernel : numericMixedCheck b5891 = true), Bool.true_or]

private theorem pass5891 : (mixedCheck b5891 || distinguishes numericPairs b5891 || distinguishes (singletonReturnSignature [32]) b5891) = true := by
  rw [baseline5891, Bool.true_or]

def b5892 : Bucket := ([4335, 375, 1332], [[7, 5, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5892 : b5892.2.all (fun w => decide (numericShortKey w = b5892.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5892 : (mixedCheck b5892 || distinguishes numericPairs b5892) = true := by
  rw [show mixedCheck b5892 = true from (numericMixedCheck_eq b5892).symm.trans (by decide +kernel : numericMixedCheck b5892 = true), Bool.true_or]

private theorem pass5892 : (mixedCheck b5892 || distinguishes numericPairs b5892 || distinguishes (singletonReturnSignature [32]) b5892) = true := by
  rw [baseline5892, Bool.true_or]

def b5893 : Bucket := ([4335, 377, 1380], [[7, 7, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs5893 : b5893.2.all (fun w => decide (numericShortKey w = b5893.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5893 : (mixedCheck b5893 || distinguishes numericPairs b5893) = true := by
  rw [show mixedCheck b5893 = true from (numericMixedCheck_eq b5893).symm.trans (by decide +kernel : numericMixedCheck b5893 = true), Bool.true_or]

private theorem pass5893 : (mixedCheck b5893 || distinguishes numericPairs b5893 || distinguishes (singletonReturnSignature [32]) b5893) = true := by
  rw [baseline5893, Bool.true_or]

def b5894 : Bucket := ([4335, 385, 1383], [[8, 6, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5894 : b5894.2.all (fun w => decide (numericShortKey w = b5894.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5894 : (mixedCheck b5894 || distinguishes numericPairs b5894) = true := by
  rw [show mixedCheck b5894 = true from (numericMixedCheck_eq b5894).symm.trans (by decide +kernel : numericMixedCheck b5894 = true), Bool.true_or]

private theorem pass5894 : (mixedCheck b5894 || distinguishes numericPairs b5894 || distinguishes (singletonReturnSignature [32]) b5894) = true := by
  rw [baseline5894, Bool.true_or]

def b5895 : Bucket := ([4335, 386, 1365], [[8, 7, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5895 : b5895.2.all (fun w => decide (numericShortKey w = b5895.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5895 : (mixedCheck b5895 || distinguishes numericPairs b5895) = true := by
  rw [show mixedCheck b5895 = true from (numericMixedCheck_eq b5895).symm.trans (by decide +kernel : numericMixedCheck b5895 = true), Bool.true_or]

private theorem pass5895 : (mixedCheck b5895 || distinguishes numericPairs b5895 || distinguishes (singletonReturnSignature [32]) b5895) = true := by
  rw [baseline5895, Bool.true_or]

def b5896 : Bucket := ([4338, 342, 1174], [[8, 6, 4, 4, 4, 4, 4, 2, 1]])

private theorem hs5896 : b5896.2.all (fun w => decide (numericShortKey w = b5896.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5896 : (mixedCheck b5896 || distinguishes numericPairs b5896) = true := by
  rw [show mixedCheck b5896 = true from (numericMixedCheck_eq b5896).symm.trans (by decide +kernel : numericMixedCheck b5896 = true), Bool.true_or]

private theorem pass5896 : (mixedCheck b5896 || distinguishes numericPairs b5896 || distinguishes (singletonReturnSignature [32]) b5896) = true := by
  rw [baseline5896, Bool.true_or]

def b5897 : Bucket := ([4338, 348, 1203], [[7, 6, 4, 3, 3, 3, 3, 3, 3, 1, 1]])

private theorem hs5897 : b5897.2.all (fun w => decide (numericShortKey w = b5897.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5897 : (mixedCheck b5897 || distinguishes numericPairs b5897) = true := by
  rw [show mixedCheck b5897 = true from (numericMixedCheck_eq b5897).symm.trans (by decide +kernel : numericMixedCheck b5897 = true), Bool.true_or]

private theorem pass5897 : (mixedCheck b5897 || distinguishes numericPairs b5897 || distinguishes (singletonReturnSignature [32]) b5897) = true := by
  rw [baseline5897, Bool.true_or]

def b5898 : Bucket := ([4338, 379, 1397], [[10, 10, 6, 4, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5898 : b5898.2.all (fun w => decide (numericShortKey w = b5898.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5898 : (mixedCheck b5898 || distinguishes numericPairs b5898) = true := by
  rw [show mixedCheck b5898 = true from (numericMixedCheck_eq b5898).symm.trans (by decide +kernel : numericMixedCheck b5898 = true), Bool.true_or]

private theorem pass5898 : (mixedCheck b5898 || distinguishes numericPairs b5898 || distinguishes (singletonReturnSignature [32]) b5898) = true := by
  rw [baseline5898, Bool.true_or]

def b5899 : Bucket := ([4338, 383, 1413], [[11, 4, 4, 3, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs5899 : b5899.2.all (fun w => decide (numericShortKey w = b5899.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5899 : (mixedCheck b5899 || distinguishes numericPairs b5899) = true := by
  rw [show mixedCheck b5899 = true from (numericMixedCheck_eq b5899).symm.trans (by decide +kernel : numericMixedCheck b5899 = true), Bool.true_or]

private theorem pass5899 : (mixedCheck b5899 || distinguishes numericPairs b5899 || distinguishes (singletonReturnSignature [32]) b5899) = true := by
  rw [baseline5899, Bool.true_or]

def b5900 : Bucket := ([4338, 391, 1448], [[11, 9, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5900 : b5900.2.all (fun w => decide (numericShortKey w = b5900.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5900 : (mixedCheck b5900 || distinguishes numericPairs b5900) = true := by
  rw [show mixedCheck b5900 = true from (numericMixedCheck_eq b5900).symm.trans (by decide +kernel : numericMixedCheck b5900 = true), Bool.true_or]

private theorem pass5900 : (mixedCheck b5900 || distinguishes numericPairs b5900 || distinguishes (singletonReturnSignature [32]) b5900) = true := by
  rw [baseline5900, Bool.true_or]

def b5901 : Bucket := ([4339, 369, 1314], [[6, 6, 6, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs5901 : b5901.2.all (fun w => decide (numericShortKey w = b5901.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5901 : (mixedCheck b5901 || distinguishes numericPairs b5901) = true := by
  rw [show mixedCheck b5901 = true from (numericMixedCheck_eq b5901).symm.trans (by decide +kernel : numericMixedCheck b5901 = true), Bool.true_or]

private theorem pass5901 : (mixedCheck b5901 || distinguishes numericPairs b5901 || distinguishes (singletonReturnSignature [32]) b5901) = true := by
  rw [baseline5901, Bool.true_or]

def b5902 : Bucket := ([4340, 358, 1262], [[9, 5, 5, 5, 5, 2, 2, 2, 2], [9, 9, 5, 5, 5, 1, 1, 1, 1]])

private theorem hs5902 : b5902.2.all (fun w => decide (numericShortKey w = b5902.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5902 : (mixedCheck b5902 || distinguishes numericPairs b5902) = true := by
  rw [show mixedCheck b5902 = true from (numericMixedCheck_eq b5902).symm.trans (by decide +kernel : numericMixedCheck b5902 = true), Bool.true_or]

private theorem pass5902 : (mixedCheck b5902 || distinguishes numericPairs b5902 || distinguishes (singletonReturnSignature [32]) b5902) = true := by
  rw [baseline5902, Bool.true_or]

def b5903 : Bucket := ([4340, 369, 1305], [[7, 7, 4, 4, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs5903 : b5903.2.all (fun w => decide (numericShortKey w = b5903.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5903 : (mixedCheck b5903 || distinguishes numericPairs b5903) = true := by
  rw [show mixedCheck b5903 = true from (numericMixedCheck_eq b5903).symm.trans (by decide +kernel : numericMixedCheck b5903 = true), Bool.true_or]

private theorem pass5903 : (mixedCheck b5903 || distinguishes numericPairs b5903 || distinguishes (singletonReturnSignature [32]) b5903) = true := by
  rw [baseline5903, Bool.true_or]

def b5904 : Bucket := ([4340, 381, 1426], [[8, 4, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5904 : b5904.2.all (fun w => decide (numericShortKey w = b5904.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5904 : (mixedCheck b5904 || distinguishes numericPairs b5904) = true := by
  rw [show mixedCheck b5904 = true from (numericMixedCheck_eq b5904).symm.trans (by decide +kernel : numericMixedCheck b5904 = true), Bool.true_or]

private theorem pass5904 : (mixedCheck b5904 || distinguishes numericPairs b5904 || distinguishes (singletonReturnSignature [32]) b5904) = true := by
  rw [baseline5904, Bool.true_or]

def b5905 : Bucket := ([4340, 385, 1434], [[10, 9, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5905 : b5905.2.all (fun w => decide (numericShortKey w = b5905.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5905 : (mixedCheck b5905 || distinguishes numericPairs b5905) = true := by
  rw [show mixedCheck b5905 = true from (numericMixedCheck_eq b5905).symm.trans (by decide +kernel : numericMixedCheck b5905 = true), Bool.true_or]

private theorem pass5905 : (mixedCheck b5905 || distinguishes numericPairs b5905 || distinguishes (singletonReturnSignature [32]) b5905) = true := by
  rw [baseline5905, Bool.true_or]

def b5906 : Bucket := ([4340, 389, 1462], [[9, 4, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5906 : b5906.2.all (fun w => decide (numericShortKey w = b5906.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5906 : (mixedCheck b5906 || distinguishes numericPairs b5906) = true := by
  rw [show mixedCheck b5906 = true from (numericMixedCheck_eq b5906).symm.trans (by decide +kernel : numericMixedCheck b5906 = true), Bool.true_or]

private theorem pass5906 : (mixedCheck b5906 || distinguishes numericPairs b5906 || distinguishes (singletonReturnSignature [32]) b5906) = true := by
  rw [baseline5906, Bool.true_or]

def b5907 : Bucket := ([4341, 370, 1352], [[7, 4, 4, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs5907 : b5907.2.all (fun w => decide (numericShortKey w = b5907.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5907 : (mixedCheck b5907 || distinguishes numericPairs b5907) = true := by
  rw [show mixedCheck b5907 = true from (numericMixedCheck_eq b5907).symm.trans (by decide +kernel : numericMixedCheck b5907 = true), Bool.true_or]

private theorem pass5907 : (mixedCheck b5907 || distinguishes numericPairs b5907 || distinguishes (singletonReturnSignature [32]) b5907) = true := by
  rw [baseline5907, Bool.true_or]

def b5908 : Bucket := ([4342, 351, 1216], [[6, 5, 5, 4, 3, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs5908 : b5908.2.all (fun w => decide (numericShortKey w = b5908.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5908 : (mixedCheck b5908 || distinguishes numericPairs b5908) = true := by
  rw [show mixedCheck b5908 = true from (numericMixedCheck_eq b5908).symm.trans (by decide +kernel : numericMixedCheck b5908 = true), Bool.true_or]

private theorem pass5908 : (mixedCheck b5908 || distinguishes numericPairs b5908 || distinguishes (singletonReturnSignature [32]) b5908) = true := by
  rw [baseline5908, Bool.true_or]

def b5909 : Bucket := ([4343, 349, 1196], [[7, 7, 6, 5, 5, 2, 2, 2, 1]])

private theorem hs5909 : b5909.2.all (fun w => decide (numericShortKey w = b5909.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5909 : (mixedCheck b5909 || distinguishes numericPairs b5909) = true := by
  rw [show mixedCheck b5909 = true from (numericMixedCheck_eq b5909).symm.trans (by decide +kernel : numericMixedCheck b5909 = true), Bool.true_or]

private theorem pass5909 : (mixedCheck b5909 || distinguishes numericPairs b5909 || distinguishes (singletonReturnSignature [32]) b5909) = true := by
  rw [baseline5909, Bool.true_or]

def b5910 : Bucket := ([4343, 377, 1397], [[8, 4, 4, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5910 : b5910.2.all (fun w => decide (numericShortKey w = b5910.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5910 : (mixedCheck b5910 || distinguishes numericPairs b5910) = true := by
  rw [show mixedCheck b5910 = true from (numericMixedCheck_eq b5910).symm.trans (by decide +kernel : numericMixedCheck b5910 = true), Bool.true_or]

private theorem pass5910 : (mixedCheck b5910 || distinguishes numericPairs b5910 || distinguishes (singletonReturnSignature [32]) b5910) = true := by
  rw [baseline5910, Bool.true_or]

def b5911 : Bucket := ([4344, 361, 1264], [[6, 5, 5, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs5911 : b5911.2.all (fun w => decide (numericShortKey w = b5911.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5911 : (mixedCheck b5911 || distinguishes numericPairs b5911) = true := by
  rw [show mixedCheck b5911 = true from (numericMixedCheck_eq b5911).symm.trans (by decide +kernel : numericMixedCheck b5911 = true), Bool.true_or]

private theorem pass5911 : (mixedCheck b5911 || distinguishes numericPairs b5911 || distinguishes (singletonReturnSignature [32]) b5911) = true := by
  rw [baseline5911, Bool.true_or]

def b5912 : Bucket := ([4344, 399, 1470], [[11, 8, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5912 : b5912.2.all (fun w => decide (numericShortKey w = b5912.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5912 : (mixedCheck b5912 || distinguishes numericPairs b5912) = true := by
  rw [show mixedCheck b5912 = true from (numericMixedCheck_eq b5912).symm.trans (by decide +kernel : numericMixedCheck b5912 = true), Bool.true_or]

private theorem pass5912 : (mixedCheck b5912 || distinguishes numericPairs b5912 || distinguishes (singletonReturnSignature [32]) b5912) = true := by
  rw [baseline5912, Bool.true_or]

def b5913 : Bucket := ([4345, 391, 1412], [[9, 7, 6, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5913 : b5913.2.all (fun w => decide (numericShortKey w = b5913.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5913 : (mixedCheck b5913 || distinguishes numericPairs b5913) = true := by
  rw [show mixedCheck b5913 = true from (numericMixedCheck_eq b5913).symm.trans (by decide +kernel : numericMixedCheck b5913 = true), Bool.true_or]

private theorem pass5913 : (mixedCheck b5913 || distinguishes numericPairs b5913 || distinguishes (singletonReturnSignature [32]) b5913) = true := by
  rw [baseline5913, Bool.true_or]

def b5914 : Bucket := ([4346, 349, 1209], [[8, 5, 5, 4, 4, 3, 3, 3, 2]])

private theorem hs5914 : b5914.2.all (fun w => decide (numericShortKey w = b5914.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5914 : (mixedCheck b5914 || distinguishes numericPairs b5914) = true := by
  rw [show mixedCheck b5914 = true from (numericMixedCheck_eq b5914).symm.trans (by decide +kernel : numericMixedCheck b5914 = true), Bool.true_or]

private theorem pass5914 : (mixedCheck b5914 || distinguishes numericPairs b5914 || distinguishes (singletonReturnSignature [32]) b5914) = true := by
  rw [baseline5914, Bool.true_or]

def b5915 : Bucket := ([4346, 387, 1443], [[9, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5915 : b5915.2.all (fun w => decide (numericShortKey w = b5915.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5915 : (mixedCheck b5915 || distinguishes numericPairs b5915) = true := by
  rw [show mixedCheck b5915 = true from (numericMixedCheck_eq b5915).symm.trans (by decide +kernel : numericMixedCheck b5915 = true), Bool.true_or]

private theorem pass5915 : (mixedCheck b5915 || distinguishes numericPairs b5915 || distinguishes (singletonReturnSignature [32]) b5915) = true := by
  rw [baseline5915, Bool.true_or]

def b5916 : Bucket := ([4347, 346, 1194], [[8, 5, 5, 5, 5, 3, 3, 2, 1]])

private theorem hs5916 : b5916.2.all (fun w => decide (numericShortKey w = b5916.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5916 : (mixedCheck b5916 || distinguishes numericPairs b5916) = true := by
  rw [show mixedCheck b5916 = true from (numericMixedCheck_eq b5916).symm.trans (by decide +kernel : numericMixedCheck b5916 = true), Bool.true_or]

private theorem pass5916 : (mixedCheck b5916 || distinguishes numericPairs b5916 || distinguishes (singletonReturnSignature [32]) b5916) = true := by
  rw [baseline5916, Bool.true_or]

def b5917 : Bucket := ([4347, 355, 1230], [[6, 5, 5, 5, 3, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs5917 : b5917.2.all (fun w => decide (numericShortKey w = b5917.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5917 : (mixedCheck b5917 || distinguishes numericPairs b5917) = true := by
  rw [show mixedCheck b5917 = true from (numericMixedCheck_eq b5917).symm.trans (by decide +kernel : numericMixedCheck b5917 = true), Bool.true_or]

private theorem pass5917 : (mixedCheck b5917 || distinguishes numericPairs b5917 || distinguishes (singletonReturnSignature [32]) b5917) = true := by
  rw [baseline5917, Bool.true_or]

def b5918 : Bucket := ([4347, 369, 1330], [[8, 7, 3, 3, 3, 3, 3, 2, 2, 2, 1]])

private theorem hs5918 : b5918.2.all (fun w => decide (numericShortKey w = b5918.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5918 : (mixedCheck b5918 || distinguishes numericPairs b5918) = true := by
  rw [show mixedCheck b5918 = true from (numericMixedCheck_eq b5918).symm.trans (by decide +kernel : numericMixedCheck b5918 = true), Bool.true_or]

private theorem pass5918 : (mixedCheck b5918 || distinguishes numericPairs b5918 || distinguishes (singletonReturnSignature [32]) b5918) = true := by
  rw [baseline5918, Bool.true_or]

def b5919 : Bucket := ([4347, 378, 1411], [[11, 4, 4, 4, 4, 4, 2, 1, 1, 1, 1], [11, 7, 6, 6, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5919 : b5919.2.all (fun w => decide (numericShortKey w = b5919.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5919 : (mixedCheck b5919 || distinguishes numericPairs b5919) = true := by
  rw [show mixedCheck b5919 = true from (numericMixedCheck_eq b5919).symm.trans (by decide +kernel : numericMixedCheck b5919 = true), Bool.true_or]

private theorem pass5919 : (mixedCheck b5919 || distinguishes numericPairs b5919 || distinguishes (singletonReturnSignature [32]) b5919) = true := by
  rw [baseline5919, Bool.true_or]

def b5920 : Bucket := ([4347, 384, 1391], [[8, 6, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5920 : b5920.2.all (fun w => decide (numericShortKey w = b5920.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5920 : (mixedCheck b5920 || distinguishes numericPairs b5920) = true := by
  rw [show mixedCheck b5920 = true from (numericMixedCheck_eq b5920).symm.trans (by decide +kernel : numericMixedCheck b5920 = true), Bool.true_or]

private theorem pass5920 : (mixedCheck b5920 || distinguishes numericPairs b5920 || distinguishes (singletonReturnSignature [32]) b5920) = true := by
  rw [baseline5920, Bool.true_or]

def b5921 : Bucket := ([4347, 385, 1355], [[8, 6, 6, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5921 : b5921.2.all (fun w => decide (numericShortKey w = b5921.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5921 : (mixedCheck b5921 || distinguishes numericPairs b5921) = true := by
  rw [show mixedCheck b5921 = true from (numericMixedCheck_eq b5921).symm.trans (by decide +kernel : numericMixedCheck b5921 = true), Bool.true_or]

private theorem pass5921 : (mixedCheck b5921 || distinguishes numericPairs b5921 || distinguishes (singletonReturnSignature [32]) b5921) = true := by
  rw [baseline5921, Bool.true_or]

def b5922 : Bucket := ([4347, 392, 1502], [[12, 4, 4, 4, 4, 3, 1, 1, 1, 1, 1, 1], [12, 6, 6, 5, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5922 : b5922.2.all (fun w => decide (numericShortKey w = b5922.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5922 : (mixedCheck b5922 || distinguishes numericPairs b5922) = true := by
  rw [show mixedCheck b5922 = true from (numericMixedCheck_eq b5922).symm.trans (by decide +kernel : numericMixedCheck b5922 = true), Bool.true_or]

private theorem pass5922 : (mixedCheck b5922 || distinguishes numericPairs b5922 || distinguishes (singletonReturnSignature [32]) b5922) = true := by
  rw [baseline5922, Bool.true_or]

def b5923 : Bucket := ([4348, 345, 1181], [[7, 5, 5, 5, 4, 3, 3, 3, 1, 1]])

private theorem hs5923 : b5923.2.all (fun w => decide (numericShortKey w = b5923.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5923 : (mixedCheck b5923 || distinguishes numericPairs b5923) = true := by
  rw [show mixedCheck b5923 = true from (numericMixedCheck_eq b5923).symm.trans (by decide +kernel : numericMixedCheck b5923 = true), Bool.true_or]

private theorem pass5923 : (mixedCheck b5923 || distinguishes numericPairs b5923 || distinguishes (singletonReturnSignature [32]) b5923) = true := by
  rw [baseline5923, Bool.true_or]

def b5924 : Bucket := ([4348, 365, 1281], [[7, 7, 7, 3, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs5924 : b5924.2.all (fun w => decide (numericShortKey w = b5924.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5924 : (mixedCheck b5924 || distinguishes numericPairs b5924) = true := by
  rw [show mixedCheck b5924 = true from (numericMixedCheck_eq b5924).symm.trans (by decide +kernel : numericMixedCheck b5924 = true), Bool.true_or]

private theorem pass5924 : (mixedCheck b5924 || distinguishes numericPairs b5924 || distinguishes (singletonReturnSignature [32]) b5924) = true := by
  rw [baseline5924, Bool.true_or]

def b5925 : Bucket := ([4349, 350, 1186], [[8, 7, 5, 5, 3, 3, 3, 3], [8, 8, 8, 4, 4, 2, 2, 1]])

private theorem hs5925 : b5925.2.all (fun w => decide (numericShortKey w = b5925.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5925 : (mixedCheck b5925 || distinguishes numericPairs b5925) = true := by
  rw [show mixedCheck b5925 = true from (numericMixedCheck_eq b5925).symm.trans (by decide +kernel : numericMixedCheck b5925 = true), Bool.true_or]

private theorem pass5925 : (mixedCheck b5925 || distinguishes numericPairs b5925 || distinguishes (singletonReturnSignature [32]) b5925) = true := by
  rw [baseline5925, Bool.true_or]

def b5926 : Bucket := ([4349, 364, 1280], [[8, 5, 5, 3, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs5926 : b5926.2.all (fun w => decide (numericShortKey w = b5926.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5926 : (mixedCheck b5926 || distinguishes numericPairs b5926) = true := by
  rw [show mixedCheck b5926 = true from (numericMixedCheck_eq b5926).symm.trans (by decide +kernel : numericMixedCheck b5926 = true), Bool.true_or]

private theorem pass5926 : (mixedCheck b5926 || distinguishes numericPairs b5926 || distinguishes (singletonReturnSignature [32]) b5926) = true := by
  rw [baseline5926, Bool.true_or]

def b5927 : Bucket := ([4349, 389, 1409], [[8, 7, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5927 : b5927.2.all (fun w => decide (numericShortKey w = b5927.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5927 : (mixedCheck b5927 || distinguishes numericPairs b5927) = true := by
  rw [show mixedCheck b5927 = true from (numericMixedCheck_eq b5927).symm.trans (by decide +kernel : numericMixedCheck b5927 = true), Bool.true_or]

private theorem pass5927 : (mixedCheck b5927 || distinguishes numericPairs b5927 || distinguishes (singletonReturnSignature [32]) b5927) = true := by
  rw [baseline5927, Bool.true_or]

def b5928 : Bucket := ([4350, 342, 1151], [[8, 6, 6, 6, 4, 3, 3, 1], [8, 7, 7, 5, 4, 4, 1, 1]])

private theorem hs5928 : b5928.2.all (fun w => decide (numericShortKey w = b5928.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5928 : (mixedCheck b5928 || distinguishes numericPairs b5928) = true := by
  rw [show mixedCheck b5928 = true from (numericMixedCheck_eq b5928).symm.trans (by decide +kernel : numericMixedCheck b5928 = true), Bool.true_or]

private theorem pass5928 : (mixedCheck b5928 || distinguishes numericPairs b5928 || distinguishes (singletonReturnSignature [32]) b5928) = true := by
  rw [baseline5928, Bool.true_or]

def b5929 : Bucket := ([4350, 346, 1206], [[9, 5, 5, 4, 4, 4, 4, 1, 1], [9, 7, 7, 7, 3, 1, 1, 1, 1]])

private theorem hs5929 : b5929.2.all (fun w => decide (numericShortKey w = b5929.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5929 : (mixedCheck b5929 || distinguishes numericPairs b5929) = true := by
  rw [show mixedCheck b5929 = true from (numericMixedCheck_eq b5929).symm.trans (by decide +kernel : numericMixedCheck b5929 = true), Bool.true_or]

private theorem pass5929 : (mixedCheck b5929 || distinguishes numericPairs b5929 || distinguishes (singletonReturnSignature [32]) b5929) = true := by
  rw [baseline5929, Bool.true_or]

def b5930 : Bucket := ([4350, 370, 1317], [[8, 8, 6, 6, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5930 : b5930.2.all (fun w => decide (numericShortKey w = b5930.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5930 : (mixedCheck b5930 || distinguishes numericPairs b5930) = true := by
  rw [show mixedCheck b5930 = true from (numericMixedCheck_eq b5930).symm.trans (by decide +kernel : numericMixedCheck b5930 = true), Bool.true_or]

private theorem pass5930 : (mixedCheck b5930 || distinguishes numericPairs b5930 || distinguishes (singletonReturnSignature [32]) b5930) = true := by
  rw [baseline5930, Bool.true_or]

def b5931 : Bucket := ([4352, 398, 1474], [[11, 8, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5931 : b5931.2.all (fun w => decide (numericShortKey w = b5931.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5931 : (mixedCheck b5931 || distinguishes numericPairs b5931) = true := by
  rw [show mixedCheck b5931 = true from (numericMixedCheck_eq b5931).symm.trans (by decide +kernel : numericMixedCheck b5931 = true), Bool.true_or]

private theorem pass5931 : (mixedCheck b5931 || distinguishes numericPairs b5931 || distinguishes (singletonReturnSignature [32]) b5931) = true := by
  rw [baseline5931, Bool.true_or]

def b5932 : Bucket := ([4353, 382, 1423], [[8, 5, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5932 : b5932.2.all (fun w => decide (numericShortKey w = b5932.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5932 : (mixedCheck b5932 || distinguishes numericPairs b5932) = true := by
  rw [show mixedCheck b5932 = true from (numericMixedCheck_eq b5932).symm.trans (by decide +kernel : numericMixedCheck b5932 = true), Bool.true_or]

private theorem pass5932 : (mixedCheck b5932 || distinguishes numericPairs b5932 || distinguishes (singletonReturnSignature [32]) b5932) = true := by
  rw [baseline5932, Bool.true_or]

def b5933 : Bucket := ([4353, 385, 1410], [[11, 6, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs5933 : b5933.2.all (fun w => decide (numericShortKey w = b5933.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5933 : (mixedCheck b5933 || distinguishes numericPairs b5933) = true := by
  rw [show mixedCheck b5933 = true from (numericMixedCheck_eq b5933).symm.trans (by decide +kernel : numericMixedCheck b5933 = true), Bool.true_or]

private theorem pass5933 : (mixedCheck b5933 || distinguishes numericPairs b5933 || distinguishes (singletonReturnSignature [32]) b5933) = true := by
  rw [baseline5933, Bool.true_or]

def b5934 : Bucket := ([4353, 398, 1479], [[12, 9, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5934 : b5934.2.all (fun w => decide (numericShortKey w = b5934.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5934 : (mixedCheck b5934 || distinguishes numericPairs b5934) = true := by
  rw [show mixedCheck b5934 = true from (numericMixedCheck_eq b5934).symm.trans (by decide +kernel : numericMixedCheck b5934 = true), Bool.true_or]

private theorem pass5934 : (mixedCheck b5934 || distinguishes numericPairs b5934 || distinguishes (singletonReturnSignature [32]) b5934) = true := by
  rw [baseline5934, Bool.true_or]

def b5935 : Bucket := ([4354, 338, 1142], [[8, 6, 6, 5, 5, 4, 2, 1], [8, 7, 6, 6, 5, 3, 1, 1]])

private theorem hs5935 : b5935.2.all (fun w => decide (numericShortKey w = b5935.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5935 : (mixedCheck b5935 || distinguishes numericPairs b5935) = true := by
  rw [show mixedCheck b5935 = true from (numericMixedCheck_eq b5935).symm.trans (by decide +kernel : numericMixedCheck b5935 = true), Bool.true_or]

private theorem pass5935 : (mixedCheck b5935 || distinguishes numericPairs b5935 || distinguishes (singletonReturnSignature [32]) b5935) = true := by
  rw [baseline5935, Bool.true_or]

def b5936 : Bucket := ([4354, 345, 1161], [[7, 6, 6, 4, 4, 3, 3, 3, 1]])

private theorem hs5936 : b5936.2.all (fun w => decide (numericShortKey w = b5936.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5936 : (mixedCheck b5936 || distinguishes numericPairs b5936) = true := by
  rw [show mixedCheck b5936 = true from (numericMixedCheck_eq b5936).symm.trans (by decide +kernel : numericMixedCheck b5936 = true), Bool.true_or]

private theorem pass5936 : (mixedCheck b5936 || distinguishes numericPairs b5936 || distinguishes (singletonReturnSignature [32]) b5936) = true := by
  rw [baseline5936, Bool.true_or]

def b5937 : Bucket := ([4354, 345, 1169], [[7, 6, 5, 4, 4, 3, 3, 3, 2]])

private theorem hs5937 : b5937.2.all (fun w => decide (numericShortKey w = b5937.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5937 : (mixedCheck b5937 || distinguishes numericPairs b5937) = true := by
  rw [show mixedCheck b5937 = true from (numericMixedCheck_eq b5937).symm.trans (by decide +kernel : numericMixedCheck b5937 = true), Bool.true_or]

private theorem pass5937 : (mixedCheck b5937 || distinguishes numericPairs b5937 || distinguishes (singletonReturnSignature [32]) b5937) = true := by
  rw [baseline5937, Bool.true_or]

def b5938 : Bucket := ([4354, 360, 1266], [[6, 5, 4, 4, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs5938 : b5938.2.all (fun w => decide (numericShortKey w = b5938.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5938 : (mixedCheck b5938 || distinguishes numericPairs b5938) = true := by
  rw [show mixedCheck b5938 = true from (numericMixedCheck_eq b5938).symm.trans (by decide +kernel : numericMixedCheck b5938 = true), Bool.true_or]

private theorem pass5938 : (mixedCheck b5938 || distinguishes numericPairs b5938 || distinguishes (singletonReturnSignature [32]) b5938) = true := by
  rw [baseline5938, Bool.true_or]

def b5939 : Bucket := ([4354, 363, 1282], [[8, 5, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs5939 : b5939.2.all (fun w => decide (numericShortKey w = b5939.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5939 : (mixedCheck b5939 || distinguishes numericPairs b5939) = true := by
  rw [show mixedCheck b5939 = true from (numericMixedCheck_eq b5939).symm.trans (by decide +kernel : numericMixedCheck b5939 = true), Bool.true_or]

private theorem pass5939 : (mixedCheck b5939 || distinguishes numericPairs b5939 || distinguishes (singletonReturnSignature [32]) b5939) = true := by
  rw [baseline5939, Bool.true_or]

def b5940 : Bucket := ([4354, 369, 1316], [[7, 6, 4, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5940 : b5940.2.all (fun w => decide (numericShortKey w = b5940.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5940 : (mixedCheck b5940 || distinguishes numericPairs b5940) = true := by
  rw [show mixedCheck b5940 = true from (numericMixedCheck_eq b5940).symm.trans (by decide +kernel : numericMixedCheck b5940 = true), Bool.true_or]

private theorem pass5940 : (mixedCheck b5940 || distinguishes numericPairs b5940 || distinguishes (singletonReturnSignature [32]) b5940) = true := by
  rw [baseline5940, Bool.true_or]

def b5941 : Bucket := ([4355, 358, 1263], [[6, 5, 4, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs5941 : b5941.2.all (fun w => decide (numericShortKey w = b5941.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5941 : (mixedCheck b5941 || distinguishes numericPairs b5941) = true := by
  rw [show mixedCheck b5941 = true from (numericMixedCheck_eq b5941).symm.trans (by decide +kernel : numericMixedCheck b5941 = true), Bool.true_or]

private theorem pass5941 : (mixedCheck b5941 || distinguishes numericPairs b5941 || distinguishes (singletonReturnSignature [32]) b5941) = true := by
  rw [baseline5941, Bool.true_or]

def b5942 : Bucket := ([4355, 363, 1254], [[7, 7, 7, 3, 3, 3, 2, 2, 2, 1]])

private theorem hs5942 : b5942.2.all (fun w => decide (numericShortKey w = b5942.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5942 : (mixedCheck b5942 || distinguishes numericPairs b5942) = true := by
  rw [show mixedCheck b5942 = true from (numericMixedCheck_eq b5942).symm.trans (by decide +kernel : numericMixedCheck b5942 = true), Bool.true_or]

private theorem pass5942 : (mixedCheck b5942 || distinguishes numericPairs b5942 || distinguishes (singletonReturnSignature [32]) b5942) = true := by
  rw [baseline5942, Bool.true_or]

def b5943 : Bucket := ([4356, 345, 1179], [[7, 7, 5, 5, 4, 4, 3, 1, 1]])

private theorem hs5943 : b5943.2.all (fun w => decide (numericShortKey w = b5943.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5943 : (mixedCheck b5943 || distinguishes numericPairs b5943) = true := by
  rw [show mixedCheck b5943 = true from (numericMixedCheck_eq b5943).symm.trans (by decide +kernel : numericMixedCheck b5943 = true), Bool.true_or]

private theorem pass5943 : (mixedCheck b5943 || distinguishes numericPairs b5943 || distinguishes (singletonReturnSignature [32]) b5943) = true := by
  rw [baseline5943, Bool.true_or]

def b5944 : Bucket := ([4356, 367, 1335], [[7, 4, 4, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs5944 : b5944.2.all (fun w => decide (numericShortKey w = b5944.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5944 : (mixedCheck b5944 || distinguishes numericPairs b5944) = true := by
  rw [show mixedCheck b5944 = true from (numericMixedCheck_eq b5944).symm.trans (by decide +kernel : numericMixedCheck b5944 = true), Bool.true_or]

private theorem pass5944 : (mixedCheck b5944 || distinguishes numericPairs b5944 || distinguishes (singletonReturnSignature [32]) b5944) = true := by
  rw [baseline5944, Bool.true_or]

def b5945 : Bucket := ([4356, 382, 1386], [[8, 7, 7, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs5945 : b5945.2.all (fun w => decide (numericShortKey w = b5945.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5945 : (mixedCheck b5945 || distinguishes numericPairs b5945) = true := by
  rw [show mixedCheck b5945 = true from (numericMixedCheck_eq b5945).symm.trans (by decide +kernel : numericMixedCheck b5945 = true), Bool.true_or]

private theorem pass5945 : (mixedCheck b5945 || distinguishes numericPairs b5945 || distinguishes (singletonReturnSignature [32]) b5945) = true := by
  rw [baseline5945, Bool.true_or]

def b5946 : Bucket := ([4357, 348, 1217], [[7, 5, 4, 3, 3, 3, 3, 3, 3, 1, 1, 1]])

private theorem hs5946 : b5946.2.all (fun w => decide (numericShortKey w = b5946.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5946 : (mixedCheck b5946 || distinguishes numericPairs b5946) = true := by
  rw [show mixedCheck b5946 = true from (numericMixedCheck_eq b5946).symm.trans (by decide +kernel : numericMixedCheck b5946 = true), Bool.true_or]

private theorem pass5946 : (mixedCheck b5946 || distinguishes numericPairs b5946 || distinguishes (singletonReturnSignature [32]) b5946) = true := by
  rw [baseline5946, Bool.true_or]

def b5947 : Bucket := ([4357, 364, 1318], [[8, 4, 4, 4, 3, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs5947 : b5947.2.all (fun w => decide (numericShortKey w = b5947.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5947 : (mixedCheck b5947 || distinguishes numericPairs b5947) = true := by
  rw [show mixedCheck b5947 = true from (numericMixedCheck_eq b5947).symm.trans (by decide +kernel : numericMixedCheck b5947 = true), Bool.true_or]

private theorem pass5947 : (mixedCheck b5947 || distinguishes numericPairs b5947 || distinguishes (singletonReturnSignature [32]) b5947) = true := by
  rw [baseline5947, Bool.true_or]

def b5948 : Bucket := ([4357, 395, 1467], [[11, 8, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5948 : b5948.2.all (fun w => decide (numericShortKey w = b5948.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5948 : (mixedCheck b5948 || distinguishes numericPairs b5948) = true := by
  rw [show mixedCheck b5948 = true from (numericMixedCheck_eq b5948).symm.trans (by decide +kernel : numericMixedCheck b5948 = true), Bool.true_or]

private theorem pass5948 : (mixedCheck b5948 || distinguishes numericPairs b5948 || distinguishes (singletonReturnSignature [32]) b5948) = true := by
  rw [baseline5948, Bool.true_or]

def b5949 : Bucket := ([4359, 347, 1196], [[8, 5, 5, 5, 4, 3, 3, 3, 1]])

private theorem hs5949 : b5949.2.all (fun w => decide (numericShortKey w = b5949.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5949 : (mixedCheck b5949 || distinguishes numericPairs b5949) = true := by
  rw [show mixedCheck b5949 = true from (numericMixedCheck_eq b5949).symm.trans (by decide +kernel : numericMixedCheck b5949 = true), Bool.true_or]

private theorem pass5949 : (mixedCheck b5949 || distinguishes numericPairs b5949 || distinguishes (singletonReturnSignature [32]) b5949) = true := by
  rw [baseline5949, Bool.true_or]

def b5950 : Bucket := ([4359, 350, 1207], [[7, 6, 4, 4, 3, 3, 3, 3, 2, 2]])

private theorem hs5950 : b5950.2.all (fun w => decide (numericShortKey w = b5950.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5950 : (mixedCheck b5950 || distinguishes numericPairs b5950) = true := by
  rw [show mixedCheck b5950 = true from (numericMixedCheck_eq b5950).symm.trans (by decide +kernel : numericMixedCheck b5950 = true), Bool.true_or]

private theorem pass5950 : (mixedCheck b5950 || distinguishes numericPairs b5950 || distinguishes (singletonReturnSignature [32]) b5950) = true := by
  rw [baseline5950, Bool.true_or]

def b5951 : Bucket := ([4359, 361, 1284], [[6, 6, 4, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs5951 : b5951.2.all (fun w => decide (numericShortKey w = b5951.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5951 : (mixedCheck b5951 || distinguishes numericPairs b5951) = true := by
  rw [show mixedCheck b5951 = true from (numericMixedCheck_eq b5951).symm.trans (by decide +kernel : numericMixedCheck b5951 = true), Bool.true_or]

private theorem pass5951 : (mixedCheck b5951 || distinguishes numericPairs b5951 || distinguishes (singletonReturnSignature [32]) b5951) = true := by
  rw [baseline5951, Bool.true_or]

def b5952 : Bucket := ([4360, 344, 1188], [[7, 5, 4, 4, 3, 3, 3, 3, 3, 1, 1]])

private theorem hs5952 : b5952.2.all (fun w => decide (numericShortKey w = b5952.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5952 : (mixedCheck b5952 || distinguishes numericPairs b5952) = true := by
  rw [show mixedCheck b5952 = true from (numericMixedCheck_eq b5952).symm.trans (by decide +kernel : numericMixedCheck b5952 = true), Bool.true_or]

private theorem pass5952 : (mixedCheck b5952 || distinguishes numericPairs b5952 || distinguishes (singletonReturnSignature [32]) b5952) = true := by
  rw [baseline5952, Bool.true_or]

def b5953 : Bucket := ([4360, 383, 1420], [[9, 5, 5, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5953 : b5953.2.all (fun w => decide (numericShortKey w = b5953.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5953 : (mixedCheck b5953 || distinguishes numericPairs b5953) = true := by
  rw [show mixedCheck b5953 = true from (numericMixedCheck_eq b5953).symm.trans (by decide +kernel : numericMixedCheck b5953 = true), Bool.true_or]

private theorem pass5953 : (mixedCheck b5953 || distinguishes numericPairs b5953 || distinguishes (singletonReturnSignature [32]) b5953) = true := by
  rw [baseline5953, Bool.true_or]

def b5954 : Bucket := ([4360, 391, 1501], [[11, 4, 4, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5954 : b5954.2.all (fun w => decide (numericShortKey w = b5954.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5954 : (mixedCheck b5954 || distinguishes numericPairs b5954) = true := by
  rw [show mixedCheck b5954 = true from (numericMixedCheck_eq b5954).symm.trans (by decide +kernel : numericMixedCheck b5954 = true), Bool.true_or]

private theorem pass5954 : (mixedCheck b5954 || distinguishes numericPairs b5954 || distinguishes (singletonReturnSignature [32]) b5954) = true := by
  rw [baseline5954, Bool.true_or]

def b5955 : Bucket := ([4361, 350, 1198], [[7, 7, 6, 6, 4, 2, 2, 2, 1]])

private theorem hs5955 : b5955.2.all (fun w => decide (numericShortKey w = b5955.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5955 : (mixedCheck b5955 || distinguishes numericPairs b5955) = true := by
  rw [show mixedCheck b5955 = true from (numericMixedCheck_eq b5955).symm.trans (by decide +kernel : numericMixedCheck b5955 = true), Bool.true_or]

private theorem pass5955 : (mixedCheck b5955 || distinguishes numericPairs b5955 || distinguishes (singletonReturnSignature [32]) b5955) = true := by
  rw [baseline5955, Bool.true_or]

def b5956 : Bucket := ([4361, 373, 1316], [[7, 5, 5, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5956 : b5956.2.all (fun w => decide (numericShortKey w = b5956.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5956 : (mixedCheck b5956 || distinguishes numericPairs b5956) = true := by
  rw [show mixedCheck b5956 = true from (numericMixedCheck_eq b5956).symm.trans (by decide +kernel : numericMixedCheck b5956 = true), Bool.true_or]

private theorem pass5956 : (mixedCheck b5956 || distinguishes numericPairs b5956 || distinguishes (singletonReturnSignature [32]) b5956) = true := by
  rw [baseline5956, Bool.true_or]

def b5957 : Bucket := ([4361, 391, 1481], [[10, 4, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5957 : b5957.2.all (fun w => decide (numericShortKey w = b5957.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5957 : (mixedCheck b5957 || distinguishes numericPairs b5957) = true := by
  rw [show mixedCheck b5957 = true from (numericMixedCheck_eq b5957).symm.trans (by decide +kernel : numericMixedCheck b5957 = true), Bool.true_or]

private theorem pass5957 : (mixedCheck b5957 || distinguishes numericPairs b5957 || distinguishes (singletonReturnSignature [32]) b5957) = true := by
  rw [baseline5957, Bool.true_or]

def b5958 : Bucket := ([4361, 393, 1493], [[10, 4, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5958 : b5958.2.all (fun w => decide (numericShortKey w = b5958.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5958 : (mixedCheck b5958 || distinguishes numericPairs b5958) = true := by
  rw [show mixedCheck b5958 = true from (numericMixedCheck_eq b5958).symm.trans (by decide +kernel : numericMixedCheck b5958 = true), Bool.true_or]

private theorem pass5958 : (mixedCheck b5958 || distinguishes numericPairs b5958 || distinguishes (singletonReturnSignature [32]) b5958) = true := by
  rw [baseline5958, Bool.true_or]

def b5959 : Bucket := ([4362, 377, 1398], [[10, 4, 4, 4, 4, 2, 2, 2, 2, 2, 1]])

private theorem hs5959 : b5959.2.all (fun w => decide (numericShortKey w = b5959.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5959 : (mixedCheck b5959 || distinguishes numericPairs b5959) = true := by
  rw [show mixedCheck b5959 = true from (numericMixedCheck_eq b5959).symm.trans (by decide +kernel : numericMixedCheck b5959 = true), Bool.true_or]

private theorem pass5959 : (mixedCheck b5959 || distinguishes numericPairs b5959 || distinguishes (singletonReturnSignature [32]) b5959) = true := by
  rw [baseline5959, Bool.true_or]

def b5960 : Bucket := ([4363, 378, 1355], [[9, 9, 3, 3, 3, 3, 2, 2, 2, 1]])

private theorem hs5960 : b5960.2.all (fun w => decide (numericShortKey w = b5960.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5960 : (mixedCheck b5960 || distinguishes numericPairs b5960) = true := by
  rw [show mixedCheck b5960 = true from (numericMixedCheck_eq b5960).symm.trans (by decide +kernel : numericMixedCheck b5960 = true), Bool.true_or]

private theorem pass5960 : (mixedCheck b5960 || distinguishes numericPairs b5960 || distinguishes (singletonReturnSignature [32]) b5960) = true := by
  rw [baseline5960, Bool.true_or]

def b5961 : Bucket := ([4363, 378, 1369], [[10, 8, 8, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5961 : b5961.2.all (fun w => decide (numericShortKey w = b5961.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5961 : (mixedCheck b5961 || distinguishes numericPairs b5961) = true := by
  rw [show mixedCheck b5961 = true from (numericMixedCheck_eq b5961).symm.trans (by decide +kernel : numericMixedCheck b5961 = true), Bool.true_or]

private theorem pass5961 : (mixedCheck b5961 || distinguishes numericPairs b5961 || distinguishes (singletonReturnSignature [32]) b5961) = true := by
  rw [baseline5961, Bool.true_or]

def b5962 : Bucket := ([4363, 394, 1456], [[12, 10, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5962 : b5962.2.all (fun w => decide (numericShortKey w = b5962.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5962 : (mixedCheck b5962 || distinguishes numericPairs b5962) = true := by
  rw [show mixedCheck b5962 = true from (numericMixedCheck_eq b5962).symm.trans (by decide +kernel : numericMixedCheck b5962 = true), Bool.true_or]

private theorem pass5962 : (mixedCheck b5962 || distinguishes numericPairs b5962 || distinguishes (singletonReturnSignature [32]) b5962) = true := by
  rw [baseline5962, Bool.true_or]

def b5963 : Bucket := ([4364, 376, 1352], [[6, 6, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5963 : b5963.2.all (fun w => decide (numericShortKey w = b5963.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5963 : (mixedCheck b5963 || distinguishes numericPairs b5963) = true := by
  rw [show mixedCheck b5963 = true from (numericMixedCheck_eq b5963).symm.trans (by decide +kernel : numericMixedCheck b5963 = true), Bool.true_or]

private theorem pass5963 : (mixedCheck b5963 || distinguishes numericPairs b5963 || distinguishes (singletonReturnSignature [32]) b5963) = true := by
  rw [baseline5963, Bool.true_or]

def b5964 : Bucket := ([4365, 364, 1329], [[9, 4, 4, 4, 3, 3, 3, 3, 2, 1, 1]])

private theorem hs5964 : b5964.2.all (fun w => decide (numericShortKey w = b5964.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5964 : (mixedCheck b5964 || distinguishes numericPairs b5964) = true := by
  rw [show mixedCheck b5964 = true from (numericMixedCheck_eq b5964).symm.trans (by decide +kernel : numericMixedCheck b5964 = true), Bool.true_or]

private theorem pass5964 : (mixedCheck b5964 || distinguishes numericPairs b5964 || distinguishes (singletonReturnSignature [32]) b5964) = true := by
  rw [baseline5964, Bool.true_or]

def b5965 : Bucket := ([4365, 366, 1344], [[8, 4, 4, 4, 3, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs5965 : b5965.2.all (fun w => decide (numericShortKey w = b5965.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5965 : (mixedCheck b5965 || distinguishes numericPairs b5965) = true := by
  rw [show mixedCheck b5965 = true from (numericMixedCheck_eq b5965).symm.trans (by decide +kernel : numericMixedCheck b5965 = true), Bool.true_or]

private theorem pass5965 : (mixedCheck b5965 || distinguishes numericPairs b5965 || distinguishes (singletonReturnSignature [32]) b5965) = true := by
  rw [baseline5965, Bool.true_or]

def b5966 : Bucket := ([4365, 401, 1495], [[12, 8, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5966 : b5966.2.all (fun w => decide (numericShortKey w = b5966.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5966 : (mixedCheck b5966 || distinguishes numericPairs b5966) = true := by
  rw [show mixedCheck b5966 = true from (numericMixedCheck_eq b5966).symm.trans (by decide +kernel : numericMixedCheck b5966 = true), Bool.true_or]

private theorem pass5966 : (mixedCheck b5966 || distinguishes numericPairs b5966 || distinguishes (singletonReturnSignature [32]) b5966) = true := by
  rw [baseline5966, Bool.true_or]

def b5967 : Bucket := ([4366, 370, 1330], [[6, 6, 4, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5967 : b5967.2.all (fun w => decide (numericShortKey w = b5967.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5967 : (mixedCheck b5967 || distinguishes numericPairs b5967) = true := by
  rw [show mixedCheck b5967 = true from (numericMixedCheck_eq b5967).symm.trans (by decide +kernel : numericMixedCheck b5967 = true), Bool.true_or]

private theorem pass5967 : (mixedCheck b5967 || distinguishes numericPairs b5967 || distinguishes (singletonReturnSignature [32]) b5967) = true := by
  rw [baseline5967, Bool.true_or]

def b5968 : Bucket := ([4366, 376, 1352], [[9, 8, 3, 3, 3, 3, 2, 2, 2, 2]])

private theorem hs5968 : b5968.2.all (fun w => decide (numericShortKey w = b5968.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5968 : (mixedCheck b5968 || distinguishes numericPairs b5968) = true := by
  rw [show mixedCheck b5968 = true from (numericMixedCheck_eq b5968).symm.trans (by decide +kernel : numericMixedCheck b5968 = true), Bool.true_or]

private theorem pass5968 : (mixedCheck b5968 || distinguishes numericPairs b5968 || distinguishes (singletonReturnSignature [32]) b5968) = true := by
  rw [baseline5968, Bool.true_or]

def b5969 : Bucket := ([4367, 351, 1189], [[7, 7, 6, 4, 3, 3, 3, 3, 1]])

private theorem hs5969 : b5969.2.all (fun w => decide (numericShortKey w = b5969.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5969 : (mixedCheck b5969 || distinguishes numericPairs b5969) = true := by
  rw [show mixedCheck b5969 = true from (numericMixedCheck_eq b5969).symm.trans (by decide +kernel : numericMixedCheck b5969 = true), Bool.true_or]

private theorem pass5969 : (mixedCheck b5969 || distinguishes numericPairs b5969 || distinguishes (singletonReturnSignature [32]) b5969) = true := by
  rw [baseline5969, Bool.true_or]

def b5970 : Bucket := ([4367, 384, 1417], [[7, 7, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5970 : b5970.2.all (fun w => decide (numericShortKey w = b5970.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5970 : (mixedCheck b5970 || distinguishes numericPairs b5970) = true := by
  rw [show mixedCheck b5970 = true from (numericMixedCheck_eq b5970).symm.trans (by decide +kernel : numericMixedCheck b5970 = true), Bool.true_or]

private theorem pass5970 : (mixedCheck b5970 || distinguishes numericPairs b5970 || distinguishes (singletonReturnSignature [32]) b5970) = true := by
  rw [baseline5970, Bool.true_or]

def b5971 : Bucket := ([4368, 354, 1226], [[7, 5, 5, 5, 5, 2, 2, 2, 2, 1, 1]])

private theorem hs5971 : b5971.2.all (fun w => decide (numericShortKey w = b5971.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5971 : (mixedCheck b5971 || distinguishes numericPairs b5971) = true := by
  rw [show mixedCheck b5971 = true from (numericMixedCheck_eq b5971).symm.trans (by decide +kernel : numericMixedCheck b5971 = true), Bool.true_or]

private theorem pass5971 : (mixedCheck b5971 || distinguishes numericPairs b5971 || distinguishes (singletonReturnSignature [32]) b5971) = true := by
  rw [baseline5971, Bool.true_or]

def b5972 : Bucket := ([4369, 362, 1270], [[7, 6, 4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs5972 : b5972.2.all (fun w => decide (numericShortKey w = b5972.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5972 : (mixedCheck b5972 || distinguishes numericPairs b5972) = true := by
  rw [show mixedCheck b5972 = true from (numericMixedCheck_eq b5972).symm.trans (by decide +kernel : numericMixedCheck b5972 = true), Bool.true_or]

private theorem pass5972 : (mixedCheck b5972 || distinguishes numericPairs b5972 || distinguishes (singletonReturnSignature [32]) b5972) = true := by
  rw [baseline5972, Bool.true_or]

def b5973 : Bucket := ([4370, 374, 1346], [[9, 8, 8, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs5973 : b5973.2.all (fun w => decide (numericShortKey w = b5973.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5973 : (mixedCheck b5973 || distinguishes numericPairs b5973) = true := by
  rw [show mixedCheck b5973 = true from (numericMixedCheck_eq b5973).symm.trans (by decide +kernel : numericMixedCheck b5973 = true), Bool.true_or]

private theorem pass5973 : (mixedCheck b5973 || distinguishes numericPairs b5973 || distinguishes (singletonReturnSignature [32]) b5973) = true := by
  rw [baseline5973, Bool.true_or]

def b5974 : Bucket := ([4370, 399, 1525], [[11, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5974 : b5974.2.all (fun w => decide (numericShortKey w = b5974.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5974 : (mixedCheck b5974 || distinguishes numericPairs b5974) = true := by
  rw [show mixedCheck b5974 = true from (numericMixedCheck_eq b5974).symm.trans (by decide +kernel : numericMixedCheck b5974 = true), Bool.true_or]

private theorem pass5974 : (mixedCheck b5974 || distinguishes numericPairs b5974 || distinguishes (singletonReturnSignature [32]) b5974) = true := by
  rw [baseline5974, Bool.true_or]

def b5975 : Bucket := ([4370, 403, 1541], [[12, 6, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5975 : b5975.2.all (fun w => decide (numericShortKey w = b5975.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5975 : (mixedCheck b5975 || distinguishes numericPairs b5975) = true := by
  rw [show mixedCheck b5975 = true from (numericMixedCheck_eq b5975).symm.trans (by decide +kernel : numericMixedCheck b5975 = true), Bool.true_or]

private theorem pass5975 : (mixedCheck b5975 || distinguishes numericPairs b5975 || distinguishes (singletonReturnSignature [32]) b5975) = true := by
  rw [baseline5975, Bool.true_or]

def b5976 : Bucket := ([4371, 382, 1355], [[8, 8, 7, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5976 : b5976.2.all (fun w => decide (numericShortKey w = b5976.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5976 : (mixedCheck b5976 || distinguishes numericPairs b5976) = true := by
  rw [show mixedCheck b5976 = true from (numericMixedCheck_eq b5976).symm.trans (by decide +kernel : numericMixedCheck b5976 = true), Bool.true_or]

private theorem pass5976 : (mixedCheck b5976 || distinguishes numericPairs b5976 || distinguishes (singletonReturnSignature [32]) b5976) = true := by
  rw [baseline5976, Bool.true_or]

def b5977 : Bucket := ([4372, 341, 1153], [[8, 6, 6, 5, 5, 3, 3, 1], [8, 7, 7, 5, 5, 3, 1, 1]])

private theorem hs5977 : b5977.2.all (fun w => decide (numericShortKey w = b5977.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5977 : (mixedCheck b5977 || distinguishes numericPairs b5977) = true := by
  rw [show mixedCheck b5977 = true from (numericMixedCheck_eq b5977).symm.trans (by decide +kernel : numericMixedCheck b5977 = true), Bool.true_or]

private theorem pass5977 : (mixedCheck b5977 || distinguishes numericPairs b5977 || distinguishes (singletonReturnSignature [32]) b5977) = true := by
  rw [baseline5977, Bool.true_or]

def b5978 : Bucket := ([4373, 355, 1233], [[6, 6, 5, 5, 3, 3, 3, 2, 2, 1, 1]])

private theorem hs5978 : b5978.2.all (fun w => decide (numericShortKey w = b5978.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5978 : (mixedCheck b5978 || distinguishes numericPairs b5978) = true := by
  rw [show mixedCheck b5978 = true from (numericMixedCheck_eq b5978).symm.trans (by decide +kernel : numericMixedCheck b5978 = true), Bool.true_or]

private theorem pass5978 : (mixedCheck b5978 || distinguishes numericPairs b5978 || distinguishes (singletonReturnSignature [32]) b5978) = true := by
  rw [baseline5978, Bool.true_or]

def b5979 : Bucket := ([4373, 368, 1293], [[6, 5, 5, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5979 : b5979.2.all (fun w => decide (numericShortKey w = b5979.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5979 : (mixedCheck b5979 || distinguishes numericPairs b5979) = true := by
  rw [show mixedCheck b5979 = true from (numericMixedCheck_eq b5979).symm.trans (by decide +kernel : numericMixedCheck b5979 = true), Bool.true_or]

private theorem pass5979 : (mixedCheck b5979 || distinguishes numericPairs b5979 || distinguishes (singletonReturnSignature [32]) b5979) = true := by
  rw [baseline5979, Bool.true_or]

def b5980 : Bucket := ([4373, 370, 1314], [[6, 5, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5980 : b5980.2.all (fun w => decide (numericShortKey w = b5980.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5980 : (mixedCheck b5980 || distinguishes numericPairs b5980) = true := by
  rw [show mixedCheck b5980 = true from (numericMixedCheck_eq b5980).symm.trans (by decide +kernel : numericMixedCheck b5980 = true), Bool.true_or]

private theorem pass5980 : (mixedCheck b5980 || distinguishes numericPairs b5980 || distinguishes (singletonReturnSignature [32]) b5980) = true := by
  rw [baseline5980, Bool.true_or]

def b5981 : Bucket := ([4373, 370, 1356], [[10, 4, 4, 3, 3, 3, 3, 3, 2, 1, 1]])

private theorem hs5981 : b5981.2.all (fun w => decide (numericShortKey w = b5981.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5981 : (mixedCheck b5981 || distinguishes numericPairs b5981) = true := by
  rw [show mixedCheck b5981 = true from (numericMixedCheck_eq b5981).symm.trans (by decide +kernel : numericMixedCheck b5981 = true), Bool.true_or]

private theorem pass5981 : (mixedCheck b5981 || distinguishes numericPairs b5981 || distinguishes (singletonReturnSignature [32]) b5981) = true := by
  rw [baseline5981, Bool.true_or]

def b5982 : Bucket := ([4373, 377, 1331], [[7, 5, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5982 : b5982.2.all (fun w => decide (numericShortKey w = b5982.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5982 : (mixedCheck b5982 || distinguishes numericPairs b5982) = true := by
  rw [show mixedCheck b5982 = true from (numericMixedCheck_eq b5982).symm.trans (by decide +kernel : numericMixedCheck b5982 = true), Bool.true_or]

private theorem pass5982 : (mixedCheck b5982 || distinguishes numericPairs b5982 || distinguishes (singletonReturnSignature [32]) b5982) = true := by
  rw [baseline5982, Bool.true_or]

def b5983 : Bucket := ([4374, 353, 1211], [[7, 7, 7, 5, 4, 2, 2, 2, 1]])

private theorem hs5983 : b5983.2.all (fun w => decide (numericShortKey w = b5983.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5983 : (mixedCheck b5983 || distinguishes numericPairs b5983) = true := by
  rw [show mixedCheck b5983 = true from (numericMixedCheck_eq b5983).symm.trans (by decide +kernel : numericMixedCheck b5983 = true), Bool.true_or]

private theorem pass5983 : (mixedCheck b5983 || distinguishes numericPairs b5983 || distinguishes (singletonReturnSignature [32]) b5983) = true := by
  rw [baseline5983, Bool.true_or]

def b5984 : Bucket := ([4374, 357, 1246], [[6, 5, 5, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs5984 : b5984.2.all (fun w => decide (numericShortKey w = b5984.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5984 : (mixedCheck b5984 || distinguishes numericPairs b5984) = true := by
  rw [show mixedCheck b5984 = true from (numericMixedCheck_eq b5984).symm.trans (by decide +kernel : numericMixedCheck b5984 = true), Bool.true_or]

private theorem pass5984 : (mixedCheck b5984 || distinguishes numericPairs b5984 || distinguishes (singletonReturnSignature [32]) b5984) = true := by
  rw [baseline5984, Bool.true_or]

def b5985 : Bucket := ([4374, 378, 1338], [[7, 7, 7, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5985 : b5985.2.all (fun w => decide (numericShortKey w = b5985.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5985 : (mixedCheck b5985 || distinguishes numericPairs b5985) = true := by
  rw [show mixedCheck b5985 = true from (numericMixedCheck_eq b5985).symm.trans (by decide +kernel : numericMixedCheck b5985 = true), Bool.true_or]

private theorem pass5985 : (mixedCheck b5985 || distinguishes numericPairs b5985 || distinguishes (singletonReturnSignature [32]) b5985) = true := by
  rw [baseline5985, Bool.true_or]

def b5986 : Bucket := ([4375, 377, 1405], [[8, 4, 4, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs5986 : b5986.2.all (fun w => decide (numericShortKey w = b5986.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5986 : (mixedCheck b5986 || distinguishes numericPairs b5986) = true := by
  rw [show mixedCheck b5986 = true from (numericMixedCheck_eq b5986).symm.trans (by decide +kernel : numericMixedCheck b5986 = true), Bool.true_or]

private theorem pass5986 : (mixedCheck b5986 || distinguishes numericPairs b5986 || distinguishes (singletonReturnSignature [32]) b5986) = true := by
  rw [baseline5986, Bool.true_or]

def b5987 : Bucket := ([4375, 392, 1450], [[11, 10, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5987 : b5987.2.all (fun w => decide (numericShortKey w = b5987.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5987 : (mixedCheck b5987 || distinguishes numericPairs b5987) = true := by
  rw [show mixedCheck b5987 = true from (numericMixedCheck_eq b5987).symm.trans (by decide +kernel : numericMixedCheck b5987 = true), Bool.true_or]

private theorem pass5987 : (mixedCheck b5987 || distinguishes numericPairs b5987 || distinguishes (singletonReturnSignature [32]) b5987) = true := by
  rw [baseline5987, Bool.true_or]

def b5988 : Bucket := ([4376, 361, 1314], [[8, 4, 4, 4, 3, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs5988 : b5988.2.all (fun w => decide (numericShortKey w = b5988.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5988 : (mixedCheck b5988 || distinguishes numericPairs b5988) = true := by
  rw [show mixedCheck b5988 = true from (numericMixedCheck_eq b5988).symm.trans (by decide +kernel : numericMixedCheck b5988 = true), Bool.true_or]

private theorem pass5988 : (mixedCheck b5988 || distinguishes numericPairs b5988 || distinguishes (singletonReturnSignature [32]) b5988) = true := by
  rw [baseline5988, Bool.true_or]

def b5989 : Bucket := ([4376, 375, 1378], [[7, 6, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5989 : b5989.2.all (fun w => decide (numericShortKey w = b5989.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5989 : (mixedCheck b5989 || distinguishes numericPairs b5989) = true := by
  rw [show mixedCheck b5989 = true from (numericMixedCheck_eq b5989).symm.trans (by decide +kernel : numericMixedCheck b5989 = true), Bool.true_or]

private theorem pass5989 : (mixedCheck b5989 || distinguishes numericPairs b5989 || distinguishes (singletonReturnSignature [32]) b5989) = true := by
  rw [baseline5989, Bool.true_or]

def b5990 : Bucket := ([4377, 360, 1261], [[6, 5, 5, 5, 3, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs5990 : b5990.2.all (fun w => decide (numericShortKey w = b5990.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5990 : (mixedCheck b5990 || distinguishes numericPairs b5990) = true := by
  rw [show mixedCheck b5990 = true from (numericMixedCheck_eq b5990).symm.trans (by decide +kernel : numericMixedCheck b5990 = true), Bool.true_or]

private theorem pass5990 : (mixedCheck b5990 || distinguishes numericPairs b5990 || distinguishes (singletonReturnSignature [32]) b5990) = true := by
  rw [baseline5990, Bool.true_or]

def b5991 : Bucket := ([4377, 370, 1301], [[6, 5, 5, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5991 : b5991.2.all (fun w => decide (numericShortKey w = b5991.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5991 : (mixedCheck b5991 || distinguishes numericPairs b5991) = true := by
  rw [show mixedCheck b5991 = true from (numericMixedCheck_eq b5991).symm.trans (by decide +kernel : numericMixedCheck b5991 = true), Bool.true_or]

private theorem pass5991 : (mixedCheck b5991 || distinguishes numericPairs b5991 || distinguishes (singletonReturnSignature [32]) b5991) = true := by
  rw [baseline5991, Bool.true_or]

def b5992 : Bucket := ([4377, 390, 1414], [[8, 8, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5992 : b5992.2.all (fun w => decide (numericShortKey w = b5992.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5992 : (mixedCheck b5992 || distinguishes numericPairs b5992) = true := by
  rw [show mixedCheck b5992 = true from (numericMixedCheck_eq b5992).symm.trans (by decide +kernel : numericMixedCheck b5992 = true), Bool.true_or]

private theorem pass5992 : (mixedCheck b5992 || distinguishes numericPairs b5992 || distinguishes (singletonReturnSignature [32]) b5992) = true := by
  rw [baseline5992, Bool.true_or]

def b5993 : Bucket := ([4378, 356, 1240], [[6, 6, 6, 5, 4, 3, 2, 2, 1, 1, 1]])

private theorem hs5993 : b5993.2.all (fun w => decide (numericShortKey w = b5993.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5993 : (mixedCheck b5993 || distinguishes numericPairs b5993) = true := by
  rw [show mixedCheck b5993 = true from (numericMixedCheck_eq b5993).symm.trans (by decide +kernel : numericMixedCheck b5993 = true), Bool.true_or]

private theorem pass5993 : (mixedCheck b5993 || distinguishes numericPairs b5993 || distinguishes (singletonReturnSignature [32]) b5993) = true := by
  rw [baseline5993, Bool.true_or]

def b5994 : Bucket := ([4378, 369, 1349], [[7, 5, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs5994 : b5994.2.all (fun w => decide (numericShortKey w = b5994.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5994 : (mixedCheck b5994 || distinguishes numericPairs b5994) = true := by
  rw [show mixedCheck b5994 = true from (numericMixedCheck_eq b5994).symm.trans (by decide +kernel : numericMixedCheck b5994 = true), Bool.true_or]

private theorem pass5994 : (mixedCheck b5994 || distinguishes numericPairs b5994 || distinguishes (singletonReturnSignature [32]) b5994) = true := by
  rw [baseline5994, Bool.true_or]

def b5995 : Bucket := ([4378, 392, 1420], [[9, 7, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5995 : b5995.2.all (fun w => decide (numericShortKey w = b5995.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5995 : (mixedCheck b5995 || distinguishes numericPairs b5995) = true := by
  rw [show mixedCheck b5995 = true from (numericMixedCheck_eq b5995).symm.trans (by decide +kernel : numericMixedCheck b5995 = true), Bool.true_or]

private theorem pass5995 : (mixedCheck b5995 || distinguishes numericPairs b5995 || distinguishes (singletonReturnSignature [32]) b5995) = true := by
  rw [baseline5995, Bool.true_or]

def b5996 : Bucket := ([4379, 381, 1408], [[8, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5996 : b5996.2.all (fun w => decide (numericShortKey w = b5996.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5996 : (mixedCheck b5996 || distinguishes numericPairs b5996) = true := by
  rw [show mixedCheck b5996 = true from (numericMixedCheck_eq b5996).symm.trans (by decide +kernel : numericMixedCheck b5996 = true), Bool.true_or]

private theorem pass5996 : (mixedCheck b5996 || distinguishes numericPairs b5996 || distinguishes (singletonReturnSignature [32]) b5996) = true := by
  rw [baseline5996, Bool.true_or]

def b5997 : Bucket := ([4380, 351, 1194], [[7, 6, 6, 5, 3, 3, 3, 2, 2]])

private theorem hs5997 : b5997.2.all (fun w => decide (numericShortKey w = b5997.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5997 : (mixedCheck b5997 || distinguishes numericPairs b5997) = true := by
  rw [show mixedCheck b5997 = true from (numericMixedCheck_eq b5997).symm.trans (by decide +kernel : numericMixedCheck b5997 = true), Bool.true_or]

private theorem pass5997 : (mixedCheck b5997 || distinguishes numericPairs b5997 || distinguishes (singletonReturnSignature [32]) b5997) = true := by
  rw [baseline5997, Bool.true_or]

def b5998 : Bucket := ([4380, 353, 1236], [[6, 5, 4, 4, 3, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs5998 : b5998.2.all (fun w => decide (numericShortKey w = b5998.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5998 : (mixedCheck b5998 || distinguishes numericPairs b5998) = true := by
  rw [show mixedCheck b5998 = true from (numericMixedCheck_eq b5998).symm.trans (by decide +kernel : numericMixedCheck b5998 = true), Bool.true_or]

private theorem pass5998 : (mixedCheck b5998 || distinguishes numericPairs b5998 || distinguishes (singletonReturnSignature [32]) b5998) = true := by
  rw [baseline5998, Bool.true_or]

def b5999 : Bucket := ([4380, 380, 1382], [[9, 9, 3, 3, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs5999 : b5999.2.all (fun w => decide (numericShortKey w = b5999.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5999 : (mixedCheck b5999 || distinguishes numericPairs b5999) = true := by
  rw [show mixedCheck b5999 = true from (numericMixedCheck_eq b5999).symm.trans (by decide +kernel : numericMixedCheck b5999 = true), Bool.true_or]

private theorem pass5999 : (mixedCheck b5999 || distinguishes numericPairs b5999 || distinguishes (singletonReturnSignature [32]) b5999) = true := by
  rw [baseline5999, Bool.true_or]

def b6000 : Bucket := ([4380, 391, 1480], [[10, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6000 : b6000.2.all (fun w => decide (numericShortKey w = b6000.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6000 : (mixedCheck b6000 || distinguishes numericPairs b6000) = true := by
  rw [show mixedCheck b6000 = true from (numericMixedCheck_eq b6000).symm.trans (by decide +kernel : numericMixedCheck b6000 = true), Bool.true_or]

private theorem pass6000 : (mixedCheck b6000 || distinguishes numericPairs b6000 || distinguishes (singletonReturnSignature [32]) b6000) = true := by
  rw [baseline6000, Bool.true_or]

def b6001 : Bucket := ([4380, 392, 1482], [[10, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6001 : b6001.2.all (fun w => decide (numericShortKey w = b6001.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6001 : (mixedCheck b6001 || distinguishes numericPairs b6001) = true := by
  rw [show mixedCheck b6001 = true from (numericMixedCheck_eq b6001).symm.trans (by decide +kernel : numericMixedCheck b6001 = true), Bool.true_or]

private theorem pass6001 : (mixedCheck b6001 || distinguishes numericPairs b6001 || distinguishes (singletonReturnSignature [32]) b6001) = true := by
  rw [baseline6001, Bool.true_or]

def b6002 : Bucket := ([4381, 352, 1208], [[7, 5, 5, 5, 4, 3, 2, 2, 2, 2]])

private theorem hs6002 : b6002.2.all (fun w => decide (numericShortKey w = b6002.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6002 : (mixedCheck b6002 || distinguishes numericPairs b6002) = true := by
  rw [show mixedCheck b6002 = true from (numericMixedCheck_eq b6002).symm.trans (by decide +kernel : numericMixedCheck b6002 = true), Bool.true_or]

private theorem pass6002 : (mixedCheck b6002 || distinguishes numericPairs b6002 || distinguishes (singletonReturnSignature [32]) b6002) = true := by
  rw [baseline6002, Bool.true_or]

def b6003 : Bucket := ([4381, 382, 1405], [[10, 9, 7, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6003 : b6003.2.all (fun w => decide (numericShortKey w = b6003.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6003 : (mixedCheck b6003 || distinguishes numericPairs b6003) = true := by
  rw [show mixedCheck b6003 = true from (numericMixedCheck_eq b6003).symm.trans (by decide +kernel : numericMixedCheck b6003 = true), Bool.true_or]

private theorem pass6003 : (mixedCheck b6003 || distinguishes numericPairs b6003 || distinguishes (singletonReturnSignature [32]) b6003) = true := by
  rw [baseline6003, Bool.true_or]

def b6004 : Bucket := ([4382, 370, 1353], [[7, 4, 4, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs6004 : b6004.2.all (fun w => decide (numericShortKey w = b6004.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6004 : (mixedCheck b6004 || distinguishes numericPairs b6004) = true := by
  rw [show mixedCheck b6004 = true from (numericMixedCheck_eq b6004).symm.trans (by decide +kernel : numericMixedCheck b6004 = true), Bool.true_or]

private theorem pass6004 : (mixedCheck b6004 || distinguishes numericPairs b6004 || distinguishes (singletonReturnSignature [32]) b6004) = true := by
  rw [baseline6004, Bool.true_or]

def b6005 : Bucket := ([4382, 375, 1343], [[6, 6, 4, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6005 : b6005.2.all (fun w => decide (numericShortKey w = b6005.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6005 : (mixedCheck b6005 || distinguishes numericPairs b6005) = true := by
  rw [show mixedCheck b6005 = true from (numericMixedCheck_eq b6005).symm.trans (by decide +kernel : numericMixedCheck b6005 = true), Bool.true_or]

private theorem pass6005 : (mixedCheck b6005 || distinguishes numericPairs b6005 || distinguishes (singletonReturnSignature [32]) b6005) = true := by
  rw [baseline6005, Bool.true_or]

def b6006 : Bucket := ([4382, 377, 1346], [[7, 5, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6006 : b6006.2.all (fun w => decide (numericShortKey w = b6006.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6006 : (mixedCheck b6006 || distinguishes numericPairs b6006) = true := by
  rw [show mixedCheck b6006 = true from (numericMixedCheck_eq b6006).symm.trans (by decide +kernel : numericMixedCheck b6006 = true), Bool.true_or]

private theorem pass6006 : (mixedCheck b6006 || distinguishes numericPairs b6006 || distinguishes (singletonReturnSignature [32]) b6006) = true := by
  rw [baseline6006, Bool.true_or]

def b6007 : Bucket := ([4383, 364, 1283], [[7, 7, 6, 6, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs6007 : b6007.2.all (fun w => decide (numericShortKey w = b6007.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6007 : (mixedCheck b6007 || distinguishes numericPairs b6007) = true := by
  rw [show mixedCheck b6007 = true from (numericMixedCheck_eq b6007).symm.trans (by decide +kernel : numericMixedCheck b6007 = true), Bool.true_or]

private theorem pass6007 : (mixedCheck b6007 || distinguishes numericPairs b6007 || distinguishes (singletonReturnSignature [32]) b6007) = true := by
  rw [baseline6007, Bool.true_or]

def b6008 : Bucket := ([4383, 370, 1361], [[8, 5, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs6008 : b6008.2.all (fun w => decide (numericShortKey w = b6008.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6008 : (mixedCheck b6008 || distinguishes numericPairs b6008) = true := by
  rw [show mixedCheck b6008 = true from (numericMixedCheck_eq b6008).symm.trans (by decide +kernel : numericMixedCheck b6008 = true), Bool.true_or]

private theorem pass6008 : (mixedCheck b6008 || distinguishes numericPairs b6008 || distinguishes (singletonReturnSignature [32]) b6008) = true := by
  rw [baseline6008, Bool.true_or]

def b6009 : Bucket := ([4384, 354, 1202], [[7, 7, 7, 4, 3, 3, 3, 2, 1]])

private theorem hs6009 : b6009.2.all (fun w => decide (numericShortKey w = b6009.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6009 : (mixedCheck b6009 || distinguishes numericPairs b6009) = true := by
  rw [show mixedCheck b6009 = true from (numericMixedCheck_eq b6009).symm.trans (by decide +kernel : numericMixedCheck b6009 = true), Bool.true_or]

private theorem pass6009 : (mixedCheck b6009 || distinguishes numericPairs b6009 || distinguishes (singletonReturnSignature [32]) b6009) = true := by
  rw [baseline6009, Bool.true_or]

def b6010 : Bucket := ([4384, 359, 1237], [[8, 7, 6, 6, 2, 2, 2, 2, 2]])

private theorem hs6010 : b6010.2.all (fun w => decide (numericShortKey w = b6010.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6010 : (mixedCheck b6010 || distinguishes numericPairs b6010) = true := by
  rw [show mixedCheck b6010 = true from (numericMixedCheck_eq b6010).symm.trans (by decide +kernel : numericMixedCheck b6010 = true), Bool.true_or]

private theorem pass6010 : (mixedCheck b6010 || distinguishes numericPairs b6010 || distinguishes (singletonReturnSignature [32]) b6010) = true := by
  rw [baseline6010, Bool.true_or]

def b6011 : Bucket := ([4384, 405, 1545], [[13, 5, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6011 : b6011.2.all (fun w => decide (numericShortKey w = b6011.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6011 : (mixedCheck b6011 || distinguishes numericPairs b6011) = true := by
  rw [show mixedCheck b6011 = true from (numericMixedCheck_eq b6011).symm.trans (by decide +kernel : numericMixedCheck b6011 = true), Bool.true_or]

private theorem pass6011 : (mixedCheck b6011 || distinguishes numericPairs b6011 || distinguishes (singletonReturnSignature [32]) b6011) = true := by
  rw [baseline6011, Bool.true_or]

def b6012 : Bucket := ([4385, 360, 1240], [[8, 8, 8, 4, 2, 2, 2, 2, 1]])

private theorem hs6012 : b6012.2.all (fun w => decide (numericShortKey w = b6012.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6012 : (mixedCheck b6012 || distinguishes numericPairs b6012) = true := by
  rw [show mixedCheck b6012 = true from (numericMixedCheck_eq b6012).symm.trans (by decide +kernel : numericMixedCheck b6012 = true), Bool.true_or]

private theorem pass6012 : (mixedCheck b6012 || distinguishes numericPairs b6012 || distinguishes (singletonReturnSignature [32]) b6012) = true := by
  rw [baseline6012, Bool.true_or]

def b6013 : Bucket := ([4385, 364, 1332], [[8, 4, 4, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs6013 : b6013.2.all (fun w => decide (numericShortKey w = b6013.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6013 : (mixedCheck b6013 || distinguishes numericPairs b6013) = true := by
  rw [show mixedCheck b6013 = true from (numericMixedCheck_eq b6013).symm.trans (by decide +kernel : numericMixedCheck b6013 = true), Bool.true_or]

private theorem pass6013 : (mixedCheck b6013 || distinguishes numericPairs b6013 || distinguishes (singletonReturnSignature [32]) b6013) = true := by
  rw [baseline6013, Bool.true_or]

def b6014 : Bucket := ([4385, 380, 1418], [[8, 4, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6014 : b6014.2.all (fun w => decide (numericShortKey w = b6014.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6014 : (mixedCheck b6014 || distinguishes numericPairs b6014) = true := by
  rw [show mixedCheck b6014 = true from (numericMixedCheck_eq b6014).symm.trans (by decide +kernel : numericMixedCheck b6014 = true), Bool.true_or]

private theorem pass6014 : (mixedCheck b6014 || distinguishes numericPairs b6014 || distinguishes (singletonReturnSignature [32]) b6014) = true := by
  rw [baseline6014, Bool.true_or]

def b6015 : Bucket := ([4386, 352, 1230], [[7, 7, 6, 5, 4, 4, 1, 1, 1, 1]])

private theorem hs6015 : b6015.2.all (fun w => decide (numericShortKey w = b6015.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6015 : (mixedCheck b6015 || distinguishes numericPairs b6015) = true := by
  rw [show mixedCheck b6015 = true from (numericMixedCheck_eq b6015).symm.trans (by decide +kernel : numericMixedCheck b6015 = true), Bool.true_or]

private theorem pass6015 : (mixedCheck b6015 || distinguishes numericPairs b6015 || distinguishes (singletonReturnSignature [32]) b6015) = true := by
  rw [baseline6015, Bool.true_or]

def chunk46 : List Bucket := [b5888, b5889, b5890, b5891, b5892, b5893, b5894, b5895, b5896, b5897, b5898, b5899, b5900, b5901, b5902, b5903, b5904, b5905, b5906, b5907, b5908, b5909, b5910, b5911, b5912, b5913, b5914, b5915, b5916, b5917, b5918, b5919, b5920, b5921, b5922, b5923, b5924, b5925, b5926, b5927, b5928, b5929, b5930, b5931, b5932, b5933, b5934, b5935, b5936, b5937, b5938, b5939, b5940, b5941, b5942, b5943, b5944, b5945, b5946, b5947, b5948, b5949, b5950, b5951, b5952, b5953, b5954, b5955, b5956, b5957, b5958, b5959, b5960, b5961, b5962, b5963, b5964, b5965, b5966, b5967, b5968, b5969, b5970, b5971, b5972, b5973, b5974, b5975, b5976, b5977, b5978, b5979, b5980, b5981, b5982, b5983, b5984, b5985, b5986, b5987, b5988, b5989, b5990, b5991, b5992, b5993, b5994, b5995, b5996, b5997, b5998, b5999, b6000, b6001, b6002, b6003, b6004, b6005, b6006, b6007, b6008, b6009, b6010, b6011, b6012, b6013, b6014, b6015]

theorem chunk46_checks : chunk46.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnSignature [32]) g) = true := by
  simp only [chunk46, List.all_cons, List.all_nil, Bool.true_and, pass5888, pass5889, pass5890, pass5891, pass5892, pass5893, pass5894, pass5895, pass5896, pass5897, pass5898, pass5899, pass5900, pass5901, pass5902, pass5903, pass5904, pass5905, pass5906, pass5907, pass5908, pass5909, pass5910, pass5911, pass5912, pass5913, pass5914, pass5915, pass5916, pass5917, pass5918, pass5919, pass5920, pass5921, pass5922, pass5923, pass5924, pass5925, pass5926, pass5927, pass5928, pass5929, pass5930, pass5931, pass5932, pass5933, pass5934, pass5935, pass5936, pass5937, pass5938, pass5939, pass5940, pass5941, pass5942, pass5943, pass5944, pass5945, pass5946, pass5947, pass5948, pass5949, pass5950, pass5951, pass5952, pass5953, pass5954, pass5955, pass5956, pass5957, pass5958, pass5959, pass5960, pass5961, pass5962, pass5963, pass5964, pass5965, pass5966, pass5967, pass5968, pass5969, pass5970, pass5971, pass5972, pass5973, pass5974, pass5975, pass5976, pass5977, pass5978, pass5979, pass5980, pass5981, pass5982, pass5983, pass5984, pass5985, pass5986, pass5987, pass5988, pass5989, pass5990, pass5991, pass5992, pass5993, pass5994, pass5995, pass5996, pass5997, pass5998, pass5999, pass6000, pass6001, pass6002, pass6003, pass6004, pass6005, pass6006, pass6007, pass6008, pass6009, pass6010, pass6011, pass6012, pass6013, pass6014, pass6015]

theorem chunk46_keys : chunk46.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk46, List.all_cons, List.all_nil, Bool.true_and, hs5888, hs5889, hs5890, hs5891, hs5892, hs5893, hs5894, hs5895, hs5896, hs5897, hs5898, hs5899, hs5900, hs5901, hs5902, hs5903, hs5904, hs5905, hs5906, hs5907, hs5908, hs5909, hs5910, hs5911, hs5912, hs5913, hs5914, hs5915, hs5916, hs5917, hs5918, hs5919, hs5920, hs5921, hs5922, hs5923, hs5924, hs5925, hs5926, hs5927, hs5928, hs5929, hs5930, hs5931, hs5932, hs5933, hs5934, hs5935, hs5936, hs5937, hs5938, hs5939, hs5940, hs5941, hs5942, hs5943, hs5944, hs5945, hs5946, hs5947, hs5948, hs5949, hs5950, hs5951, hs5952, hs5953, hs5954, hs5955, hs5956, hs5957, hs5958, hs5959, hs5960, hs5961, hs5962, hs5963, hs5964, hs5965, hs5966, hs5967, hs5968, hs5969, hs5970, hs5971, hs5972, hs5973, hs5974, hs5975, hs5976, hs5977, hs5978, hs5979, hs5980, hs5981, hs5982, hs5983, hs5984, hs5985, hs5986, hs5987, hs5988, hs5989, hs5990, hs5991, hs5992, hs5993, hs5994, hs5995, hs5996, hs5997, hs5998, hs5999, hs6000, hs6001, hs6002, hs6003, hs6004, hs6005, hs6006, hs6007, hs6008, hs6009, hs6010, hs6011, hs6012, hs6013, hs6014, hs6015]

end AllDiagrams.NumericCompact37
