import ReturnFeature

import MemoKey

namespace AllDiagrams.NumericCompact35

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b6912 : Bucket := ([4814, 340, 1249], [[8, 6, 6, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs6912 : b6912.2.all (fun w => decide (numericShortKey w = b6912.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6912 : (mixedCheck b6912 || distinguishes numericPairs b6912) = true := by
  rw [show mixedCheck b6912 = true from (numericMixedCheck_eq b6912).symm.trans (by decide +kernel : numericMixedCheck b6912 = true), Bool.true_or]

private theorem pass6912 : (mixedCheck b6912 || distinguishes numericPairs b6912 || distinguishes (singletonReturnSignature [10,15]) b6912) = true := by
  rw [baseline6912, Bool.true_or]

def b6913 : Bucket := ([4815, 343, 1261], [[9, 9, 5, 4, 2, 2, 1, 1, 1, 1]])

private theorem hs6913 : b6913.2.all (fun w => decide (numericShortKey w = b6913.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6913 : (mixedCheck b6913 || distinguishes numericPairs b6913) = true := by
  rw [show mixedCheck b6913 = true from (numericMixedCheck_eq b6913).symm.trans (by decide +kernel : numericMixedCheck b6913 = true), Bool.true_or]

private theorem pass6913 : (mixedCheck b6913 || distinguishes numericPairs b6913 || distinguishes (singletonReturnSignature [10,15]) b6913) = true := by
  rw [baseline6913, Bool.true_or]

def b6914 : Bucket := ([4815, 350, 1323], [[9, 5, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs6914 : b6914.2.all (fun w => decide (numericShortKey w = b6914.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6914 : (mixedCheck b6914 || distinguishes numericPairs b6914) = true := by
  rw [show mixedCheck b6914 = true from (numericMixedCheck_eq b6914).symm.trans (by decide +kernel : numericMixedCheck b6914 = true), Bool.true_or]

private theorem pass6914 : (mixedCheck b6914 || distinguishes numericPairs b6914 || distinguishes (singletonReturnSignature [10,15]) b6914) = true := by
  rw [baseline6914, Bool.true_or]

def b6915 : Bucket := ([4815, 354, 1335], [[11, 5, 4, 3, 2, 2, 2, 2, 2, 1, 1], [11, 9, 4, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs6915 : b6915.2.all (fun w => decide (numericShortKey w = b6915.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6915 : (mixedCheck b6915 || distinguishes numericPairs b6915) = true := by
  rw [show mixedCheck b6915 = true from (numericMixedCheck_eq b6915).symm.trans (by decide +kernel : numericMixedCheck b6915 = true), Bool.true_or]

private theorem pass6915 : (mixedCheck b6915 || distinguishes numericPairs b6915 || distinguishes (singletonReturnSignature [10,15]) b6915) = true := by
  rw [baseline6915, Bool.true_or]

def b6916 : Bucket := ([4815, 362, 1397], [[12, 5, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1], [12, 6, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6916 : b6916.2.all (fun w => decide (numericShortKey w = b6916.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6916 : (mixedCheck b6916 || distinguishes numericPairs b6916) = true := by
  rw [show mixedCheck b6916 = true from (numericMixedCheck_eq b6916).symm.trans (by decide +kernel : numericMixedCheck b6916 = true), Bool.true_or]

private theorem pass6916 : (mixedCheck b6916 || distinguishes numericPairs b6916 || distinguishes (singletonReturnSignature [10,15]) b6916) = true := by
  rw [baseline6916, Bool.true_or]

def b6917 : Bucket := ([4816, 343, 1269], [[9, 8, 4, 4, 3, 3, 1, 1, 1, 1]])

private theorem hs6917 : b6917.2.all (fun w => decide (numericShortKey w = b6917.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6917 : (mixedCheck b6917 || distinguishes numericPairs b6917) = true := by
  rw [show mixedCheck b6917 = true from (numericMixedCheck_eq b6917).symm.trans (by decide +kernel : numericMixedCheck b6917 = true), Bool.true_or]

private theorem pass6917 : (mixedCheck b6917 || distinguishes numericPairs b6917 || distinguishes (singletonReturnSignature [10,15]) b6917) = true := by
  rw [baseline6917, Bool.true_or]

def b6918 : Bucket := ([4816, 346, 1277], [[8, 7, 6, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs6918 : b6918.2.all (fun w => decide (numericShortKey w = b6918.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6918 : (mixedCheck b6918 || distinguishes numericPairs b6918) = true := by
  rw [show mixedCheck b6918 = true from (numericMixedCheck_eq b6918).symm.trans (by decide +kernel : numericMixedCheck b6918 = true), Bool.true_or]

private theorem pass6918 : (mixedCheck b6918 || distinguishes numericPairs b6918 || distinguishes (singletonReturnSignature [10,15]) b6918) = true := by
  rw [baseline6918, Bool.true_or]

def b6919 : Bucket := ([4818, 340, 1247], [[9, 7, 4, 3, 3, 3, 3, 1, 1, 1]])

private theorem hs6919 : b6919.2.all (fun w => decide (numericShortKey w = b6919.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6919 : (mixedCheck b6919 || distinguishes numericPairs b6919) = true := by
  rw [show mixedCheck b6919 = true from (numericMixedCheck_eq b6919).symm.trans (by decide +kernel : numericMixedCheck b6919 = true), Bool.true_or]

private theorem pass6919 : (mixedCheck b6919 || distinguishes numericPairs b6919 || distinguishes (singletonReturnSignature [10,15]) b6919) = true := by
  rw [baseline6919, Bool.true_or]

def b6920 : Bucket := ([4819, 348, 1300], [[8, 7, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs6920 : b6920.2.all (fun w => decide (numericShortKey w = b6920.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6920 : (mixedCheck b6920 || distinguishes numericPairs b6920) = true := by
  rw [show mixedCheck b6920 = true from (numericMixedCheck_eq b6920).symm.trans (by decide +kernel : numericMixedCheck b6920 = true), Bool.true_or]

private theorem pass6920 : (mixedCheck b6920 || distinguishes numericPairs b6920 || distinguishes (singletonReturnSignature [10,15]) b6920) = true := by
  rw [baseline6920, Bool.true_or]

def b6921 : Bucket := ([4820, 337, 1224], [[8, 8, 6, 4, 3, 2, 1, 1, 1, 1]])

private theorem hs6921 : b6921.2.all (fun w => decide (numericShortKey w = b6921.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6921 : (mixedCheck b6921 || distinguishes numericPairs b6921) = true := by
  rw [show mixedCheck b6921 = true from (numericMixedCheck_eq b6921).symm.trans (by decide +kernel : numericMixedCheck b6921 = true), Bool.true_or]

private theorem pass6921 : (mixedCheck b6921 || distinguishes numericPairs b6921 || distinguishes (singletonReturnSignature [10,15]) b6921) = true := by
  rw [baseline6921, Bool.true_or]

def b6922 : Bucket := ([4820, 345, 1282], [[10, 5, 4, 4, 3, 2, 2, 2, 2, 1], [10, 9, 5, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs6922 : b6922.2.all (fun w => decide (numericShortKey w = b6922.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6922 : (mixedCheck b6922 || distinguishes numericPairs b6922) = true := by
  rw [show mixedCheck b6922 = true from (numericMixedCheck_eq b6922).symm.trans (by decide +kernel : numericMixedCheck b6922 = true), Bool.true_or]

private theorem pass6922 : (mixedCheck b6922 || distinguishes numericPairs b6922 || distinguishes (singletonReturnSignature [10,15]) b6922) = true := by
  rw [baseline6922, Bool.true_or]

def b6923 : Bucket := ([4820, 364, 1414], [[12, 6, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1], [12, 7, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs6923 : b6923.2.all (fun w => decide (numericShortKey w = b6923.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6923 : (mixedCheck b6923 || distinguishes numericPairs b6923) = true := by
  rw [show mixedCheck b6923 = true from (numericMixedCheck_eq b6923).symm.trans (by decide +kernel : numericMixedCheck b6923 = true), Bool.true_or]

private theorem pass6923 : (mixedCheck b6923 || distinguishes numericPairs b6923 || distinguishes (singletonReturnSignature [10,15]) b6923) = true := by
  rw [baseline6923, Bool.true_or]

def b6924 : Bucket := ([4821, 339, 1242], [[9, 7, 7, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs6924 : b6924.2.all (fun w => decide (numericShortKey w = b6924.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6924 : (mixedCheck b6924 || distinguishes numericPairs b6924) = true := by
  rw [show mixedCheck b6924 = true from (numericMixedCheck_eq b6924).symm.trans (by decide +kernel : numericMixedCheck b6924 = true), Bool.true_or]

private theorem pass6924 : (mixedCheck b6924 || distinguishes numericPairs b6924 || distinguishes (singletonReturnSignature [10,15]) b6924) = true := by
  rw [baseline6924, Bool.true_or]

def b6925 : Bucket := ([4823, 345, 1265], [[9, 9, 5, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs6925 : b6925.2.all (fun w => decide (numericShortKey w = b6925.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6925 : (mixedCheck b6925 || distinguishes numericPairs b6925) = true := by
  rw [show mixedCheck b6925 = true from (numericMixedCheck_eq b6925).symm.trans (by decide +kernel : numericMixedCheck b6925 = true), Bool.true_or]

private theorem pass6925 : (mixedCheck b6925 || distinguishes numericPairs b6925 || distinguishes (singletonReturnSignature [10,15]) b6925) = true := by
  rw [baseline6925, Bool.true_or]

def b6926 : Bucket := ([4826, 338, 1238], [[9, 7, 7, 4, 2, 2, 1, 1, 1, 1]])

private theorem hs6926 : b6926.2.all (fun w => decide (numericShortKey w = b6926.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6926 : (mixedCheck b6926 || distinguishes numericPairs b6926) = true := by
  rw [show mixedCheck b6926 = true from (numericMixedCheck_eq b6926).symm.trans (by decide +kernel : numericMixedCheck b6926 = true), Bool.true_or]

private theorem pass6926 : (mixedCheck b6926 || distinguishes numericPairs b6926 || distinguishes (singletonReturnSignature [10,15]) b6926) = true := by
  rw [baseline6926, Bool.true_or]

def b6927 : Bucket := ([4827, 342, 1276], [[9, 5, 4, 4, 4, 2, 2, 2, 1, 1, 1]])

private theorem hs6927 : b6927.2.all (fun w => decide (numericShortKey w = b6927.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6927 : (mixedCheck b6927 || distinguishes numericPairs b6927) = true := by
  rw [show mixedCheck b6927 = true from (numericMixedCheck_eq b6927).symm.trans (by decide +kernel : numericMixedCheck b6927 = true), Bool.true_or]

private theorem pass6927 : (mixedCheck b6927 || distinguishes numericPairs b6927 || distinguishes (singletonReturnSignature [10,15]) b6927) = true := by
  rw [baseline6927, Bool.true_or]

def b6928 : Bucket := ([4830, 348, 1309], [[10, 7, 5, 5, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs6928 : b6928.2.all (fun w => decide (numericShortKey w = b6928.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6928 : (mixedCheck b6928 || distinguishes numericPairs b6928) = true := by
  rw [show mixedCheck b6928 = true from (numericMixedCheck_eq b6928).symm.trans (by decide +kernel : numericMixedCheck b6928 = true), Bool.true_or]

private theorem pass6928 : (mixedCheck b6928 || distinguishes numericPairs b6928 || distinguishes (singletonReturnSignature [10,15]) b6928) = true := by
  rw [baseline6928, Bool.true_or]

def b6929 : Bucket := ([4830, 353, 1345], [[9, 5, 5, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs6929 : b6929.2.all (fun w => decide (numericShortKey w = b6929.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6929 : (mixedCheck b6929 || distinguishes numericPairs b6929) = true := by
  rw [show mixedCheck b6929 = true from (numericMixedCheck_eq b6929).symm.trans (by decide +kernel : numericMixedCheck b6929 = true), Bool.true_or]

private theorem pass6929 : (mixedCheck b6929 || distinguishes numericPairs b6929 || distinguishes (singletonReturnSignature [10,15]) b6929) = true := by
  rw [baseline6929, Bool.true_or]

def b6930 : Bucket := ([4830, 359, 1387], [[11, 6, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6930 : b6930.2.all (fun w => decide (numericShortKey w = b6930.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6930 : (mixedCheck b6930 || distinguishes numericPairs b6930) = true := by
  rw [show mixedCheck b6930 = true from (numericMixedCheck_eq b6930).symm.trans (by decide +kernel : numericMixedCheck b6930 = true), Bool.true_or]

private theorem pass6930 : (mixedCheck b6930 || distinguishes numericPairs b6930 || distinguishes (singletonReturnSignature [10,15]) b6930) = true := by
  rw [baseline6930, Bool.true_or]

def b6931 : Bucket := ([4832, 345, 1277], [[8, 6, 6, 4, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs6931 : b6931.2.all (fun w => decide (numericShortKey w = b6931.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6931 : (mixedCheck b6931 || distinguishes numericPairs b6931) = true := by
  rw [show mixedCheck b6931 = true from (numericMixedCheck_eq b6931).symm.trans (by decide +kernel : numericMixedCheck b6931 = true), Bool.true_or]

private theorem pass6931 : (mixedCheck b6931 || distinguishes numericPairs b6931 || distinguishes (singletonReturnSignature [10,15]) b6931) = true := by
  rw [baseline6931, Bool.true_or]

def b6932 : Bucket := ([4833, 363, 1395], [[11, 5, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6932 : b6932.2.all (fun w => decide (numericShortKey w = b6932.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6932 : (mixedCheck b6932 || distinguishes numericPairs b6932) = true := by
  rw [show mixedCheck b6932 = true from (numericMixedCheck_eq b6932).symm.trans (by decide +kernel : numericMixedCheck b6932 = true), Bool.true_or]

private theorem pass6932 : (mixedCheck b6932 || distinguishes numericPairs b6932 || distinguishes (singletonReturnSignature [10,15]) b6932) = true := by
  rw [baseline6932, Bool.true_or]

def b6933 : Bucket := ([4834, 347, 1281], [[8, 7, 6, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs6933 : b6933.2.all (fun w => decide (numericShortKey w = b6933.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6933 : (mixedCheck b6933 || distinguishes numericPairs b6933) = true := by
  rw [show mixedCheck b6933 = true from (numericMixedCheck_eq b6933).symm.trans (by decide +kernel : numericMixedCheck b6933 = true), Bool.true_or]

private theorem pass6933 : (mixedCheck b6933 || distinguishes numericPairs b6933 || distinguishes (singletonReturnSignature [10,15]) b6933) = true := by
  rw [baseline6933, Bool.true_or]

def b6934 : Bucket := ([4834, 362, 1399], [[11, 5, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6934 : b6934.2.all (fun w => decide (numericShortKey w = b6934.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6934 : (mixedCheck b6934 || distinguishes numericPairs b6934) = true := by
  rw [show mixedCheck b6934 = true from (numericMixedCheck_eq b6934).symm.trans (by decide +kernel : numericMixedCheck b6934 = true), Bool.true_or]

private theorem pass6934 : (mixedCheck b6934 || distinguishes numericPairs b6934 || distinguishes (singletonReturnSignature [10,15]) b6934) = true := by
  rw [baseline6934, Bool.true_or]

def b6935 : Bucket := ([4835, 347, 1295], [[8, 6, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs6935 : b6935.2.all (fun w => decide (numericShortKey w = b6935.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6935 : (mixedCheck b6935 || distinguishes numericPairs b6935) = true := by
  rw [show mixedCheck b6935 = true from (numericMixedCheck_eq b6935).symm.trans (by decide +kernel : numericMixedCheck b6935 = true), Bool.true_or]

private theorem pass6935 : (mixedCheck b6935 || distinguishes numericPairs b6935 || distinguishes (singletonReturnSignature [10,15]) b6935) = true := by
  rw [baseline6935, Bool.true_or]

def b6936 : Bucket := ([4835, 352, 1341], [[9, 5, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs6936 : b6936.2.all (fun w => decide (numericShortKey w = b6936.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6936 : (mixedCheck b6936 || distinguishes numericPairs b6936) = true := by
  rw [show mixedCheck b6936 = true from (numericMixedCheck_eq b6936).symm.trans (by decide +kernel : numericMixedCheck b6936 = true), Bool.true_or]

private theorem pass6936 : (mixedCheck b6936 || distinguishes numericPairs b6936 || distinguishes (singletonReturnSignature [10,15]) b6936) = true := by
  rw [baseline6936, Bool.true_or]

def b6937 : Bucket := ([4837, 356, 1372], [[10, 6, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs6937 : b6937.2.all (fun w => decide (numericShortKey w = b6937.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6937 : (mixedCheck b6937 || distinguishes numericPairs b6937) = true := by
  rw [show mixedCheck b6937 = true from (numericMixedCheck_eq b6937).symm.trans (by decide +kernel : numericMixedCheck b6937 = true), Bool.true_or]

private theorem pass6937 : (mixedCheck b6937 || distinguishes numericPairs b6937 || distinguishes (singletonReturnSignature [10,15]) b6937) = true := by
  rw [baseline6937, Bool.true_or]

def b6938 : Bucket := ([4840, 358, 1382], [[10, 7, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs6938 : b6938.2.all (fun w => decide (numericShortKey w = b6938.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6938 : (mixedCheck b6938 || distinguishes numericPairs b6938) = true := by
  rw [show mixedCheck b6938 = true from (numericMixedCheck_eq b6938).symm.trans (by decide +kernel : numericMixedCheck b6938 = true), Bool.true_or]

private theorem pass6938 : (mixedCheck b6938 || distinguishes numericPairs b6938 || distinguishes (singletonReturnSignature [10,15]) b6938) = true := by
  rw [baseline6938, Bool.true_or]

def b6939 : Bucket := ([4844, 341, 1260], [[9, 6, 5, 5, 2, 2, 2, 2, 1, 1]])

private theorem hs6939 : b6939.2.all (fun w => decide (numericShortKey w = b6939.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6939 : (mixedCheck b6939 || distinguishes numericPairs b6939) = true := by
  rw [show mixedCheck b6939 = true from (numericMixedCheck_eq b6939).symm.trans (by decide +kernel : numericMixedCheck b6939 = true), Bool.true_or]

private theorem pass6939 : (mixedCheck b6939 || distinguishes numericPairs b6939 || distinguishes (singletonReturnSignature [10,15]) b6939) = true := by
  rw [baseline6939, Bool.true_or]

def b6940 : Bucket := ([4844, 347, 1297], [[9, 8, 5, 4, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs6940 : b6940.2.all (fun w => decide (numericShortKey w = b6940.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6940 : (mixedCheck b6940 || distinguishes numericPairs b6940) = true := by
  rw [show mixedCheck b6940 = true from (numericMixedCheck_eq b6940).symm.trans (by decide +kernel : numericMixedCheck b6940 = true), Bool.true_or]

private theorem pass6940 : (mixedCheck b6940 || distinguishes numericPairs b6940 || distinguishes (singletonReturnSignature [10,15]) b6940) = true := by
  rw [baseline6940, Bool.true_or]

def b6941 : Bucket := ([4844, 348, 1302], [[8, 5, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6941 : b6941.2.all (fun w => decide (numericShortKey w = b6941.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6941 : (mixedCheck b6941 || distinguishes numericPairs b6941) = true := by
  rw [show mixedCheck b6941 = true from (numericMixedCheck_eq b6941).symm.trans (by decide +kernel : numericMixedCheck b6941 = true), Bool.true_or]

private theorem pass6941 : (mixedCheck b6941 || distinguishes numericPairs b6941 || distinguishes (singletonReturnSignature [10,15]) b6941) = true := by
  rw [baseline6941, Bool.true_or]

def b6942 : Bucket := ([4844, 361, 1399], [[11, 7, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs6942 : b6942.2.all (fun w => decide (numericShortKey w = b6942.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6942 : (mixedCheck b6942 || distinguishes numericPairs b6942) = true := by
  rw [show mixedCheck b6942 = true from (numericMixedCheck_eq b6942).symm.trans (by decide +kernel : numericMixedCheck b6942 = true), Bool.true_or]

private theorem pass6942 : (mixedCheck b6942 || distinguishes numericPairs b6942 || distinguishes (singletonReturnSignature [10,15]) b6942) = true := by
  rw [baseline6942, Bool.true_or]

def b6943 : Bucket := ([4845, 335, 1222], [[9, 7, 4, 4, 4, 3, 2, 1, 1], [9, 7, 6, 5, 2, 2, 2, 1, 1]])

private theorem hs6943 : b6943.2.all (fun w => decide (numericShortKey w = b6943.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6943 : (mixedCheck b6943 || distinguishes numericPairs b6943) = true := by
  rw [show mixedCheck b6943 = true from (numericMixedCheck_eq b6943).symm.trans (by decide +kernel : numericMixedCheck b6943 = true), Bool.true_or]

private theorem pass6943 : (mixedCheck b6943 || distinguishes numericPairs b6943 || distinguishes (singletonReturnSignature [10,15]) b6943) = true := by
  rw [baseline6943, Bool.true_or]

def b6944 : Bucket := ([4845, 350, 1330], [[9, 5, 5, 4, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs6944 : b6944.2.all (fun w => decide (numericShortKey w = b6944.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6944 : (mixedCheck b6944 || distinguishes numericPairs b6944) = true := by
  rw [show mixedCheck b6944 = true from (numericMixedCheck_eq b6944).symm.trans (by decide +kernel : numericMixedCheck b6944 = true), Bool.true_or]

private theorem pass6944 : (mixedCheck b6944 || distinguishes numericPairs b6944 || distinguishes (singletonReturnSignature [10,15]) b6944) = true := by
  rw [baseline6944, Bool.true_or]

def b6945 : Bucket := ([4847, 357, 1357], [[10, 6, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6945 : b6945.2.all (fun w => decide (numericShortKey w = b6945.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6945 : (mixedCheck b6945 || distinguishes numericPairs b6945) = true := by
  rw [show mixedCheck b6945 = true from (numericMixedCheck_eq b6945).symm.trans (by decide +kernel : numericMixedCheck b6945 = true), Bool.true_or]

private theorem pass6945 : (mixedCheck b6945 || distinguishes numericPairs b6945 || distinguishes (singletonReturnSignature [10,15]) b6945) = true := by
  rw [baseline6945, Bool.true_or]

def b6946 : Bucket := ([4848, 344, 1284], [[8, 5, 4, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs6946 : b6946.2.all (fun w => decide (numericShortKey w = b6946.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6946 : (mixedCheck b6946 || distinguishes numericPairs b6946) = true := by
  rw [show mixedCheck b6946 = true from (numericMixedCheck_eq b6946).symm.trans (by decide +kernel : numericMixedCheck b6946 = true), Bool.true_or]

private theorem pass6946 : (mixedCheck b6946 || distinguishes numericPairs b6946 || distinguishes (singletonReturnSignature [10,15]) b6946) = true := by
  rw [baseline6946, Bool.true_or]

def b6947 : Bucket := ([4850, 353, 1345], [[9, 5, 5, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs6947 : b6947.2.all (fun w => decide (numericShortKey w = b6947.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6947 : (mixedCheck b6947 || distinguishes numericPairs b6947) = true := by
  rw [show mixedCheck b6947 = true from (numericMixedCheck_eq b6947).symm.trans (by decide +kernel : numericMixedCheck b6947 = true), Bool.true_or]

private theorem pass6947 : (mixedCheck b6947 || distinguishes numericPairs b6947 || distinguishes (singletonReturnSignature [10,15]) b6947) = true := by
  rw [baseline6947, Bool.true_or]

def b6948 : Bucket := ([4852, 345, 1291], [[9, 5, 5, 3, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs6948 : b6948.2.all (fun w => decide (numericShortKey w = b6948.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6948 : (mixedCheck b6948 || distinguishes numericPairs b6948) = true := by
  rw [show mixedCheck b6948 = true from (numericMixedCheck_eq b6948).symm.trans (by decide +kernel : numericMixedCheck b6948 = true), Bool.true_or]

private theorem pass6948 : (mixedCheck b6948 || distinguishes numericPairs b6948 || distinguishes (singletonReturnSignature [10,15]) b6948) = true := by
  rw [baseline6948, Bool.true_or]

def b6949 : Bucket := ([4853, 345, 1275], [[8, 8, 4, 4, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs6949 : b6949.2.all (fun w => decide (numericShortKey w = b6949.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6949 : (mixedCheck b6949 || distinguishes numericPairs b6949) = true := by
  rw [show mixedCheck b6949 = true from (numericMixedCheck_eq b6949).symm.trans (by decide +kernel : numericMixedCheck b6949 = true), Bool.true_or]

private theorem pass6949 : (mixedCheck b6949 || distinguishes numericPairs b6949 || distinguishes (singletonReturnSignature [10,15]) b6949) = true := by
  rw [baseline6949, Bool.true_or]

def b6950 : Bucket := ([4853, 345, 1277], [[8, 6, 5, 3, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs6950 : b6950.2.all (fun w => decide (numericShortKey w = b6950.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6950 : (mixedCheck b6950 || distinguishes numericPairs b6950) = true := by
  rw [show mixedCheck b6950 = true from (numericMixedCheck_eq b6950).symm.trans (by decide +kernel : numericMixedCheck b6950 = true), Bool.true_or]

private theorem pass6950 : (mixedCheck b6950 || distinguishes numericPairs b6950 || distinguishes (singletonReturnSignature [10,15]) b6950) = true := by
  rw [baseline6950, Bool.true_or]

def b6951 : Bucket := ([4854, 341, 1243], [[9, 8, 4, 4, 3, 2, 2, 2, 1], [9, 8, 5, 4, 2, 2, 2, 2, 1]])

private theorem hs6951 : b6951.2.all (fun w => decide (numericShortKey w = b6951.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6951 : (mixedCheck b6951 || distinguishes numericPairs b6951) = true := by
  rw [show mixedCheck b6951 = true from (numericMixedCheck_eq b6951).symm.trans (by decide +kernel : numericMixedCheck b6951 = true), Bool.true_or]

private theorem pass6951 : (mixedCheck b6951 || distinguishes numericPairs b6951 || distinguishes (singletonReturnSignature [10,15]) b6951) = true := by
  rw [baseline6951, Bool.true_or]

def b6952 : Bucket := ([4855, 348, 1301], [[10, 6, 4, 4, 2, 2, 2, 2, 2, 1], [10, 9, 4, 4, 2, 2, 1, 1, 1, 1]])

private theorem hs6952 : b6952.2.all (fun w => decide (numericShortKey w = b6952.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6952 : (mixedCheck b6952 || distinguishes numericPairs b6952) = true := by
  rw [show mixedCheck b6952 = true from (numericMixedCheck_eq b6952).symm.trans (by decide +kernel : numericMixedCheck b6952 = true), Bool.true_or]

private theorem pass6952 : (mixedCheck b6952 || distinguishes numericPairs b6952 || distinguishes (singletonReturnSignature [10,15]) b6952) = true := by
  rw [baseline6952, Bool.true_or]

def b6953 : Bucket := ([4855, 351, 1308], [[8, 6, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6953 : b6953.2.all (fun w => decide (numericShortKey w = b6953.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6953 : (mixedCheck b6953 || distinguishes numericPairs b6953) = true := by
  rw [show mixedCheck b6953 = true from (numericMixedCheck_eq b6953).symm.trans (by decide +kernel : numericMixedCheck b6953 = true), Bool.true_or]

private theorem pass6953 : (mixedCheck b6953 || distinguishes numericPairs b6953 || distinguishes (singletonReturnSignature [10,15]) b6953) = true := by
  rw [baseline6953, Bool.true_or]

def b6954 : Bucket := ([4857, 356, 1366], [[10, 7, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6954 : b6954.2.all (fun w => decide (numericShortKey w = b6954.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6954 : (mixedCheck b6954 || distinguishes numericPairs b6954) = true := by
  rw [show mixedCheck b6954 = true from (numericMixedCheck_eq b6954).symm.trans (by decide +kernel : numericMixedCheck b6954 = true), Bool.true_or]

private theorem pass6954 : (mixedCheck b6954 || distinguishes numericPairs b6954 || distinguishes (singletonReturnSignature [10,15]) b6954) = true := by
  rw [baseline6954, Bool.true_or]

def b6955 : Bucket := ([4858, 335, 1217], [[8, 7, 6, 4, 3, 3, 1, 1, 1, 1]])

private theorem hs6955 : b6955.2.all (fun w => decide (numericShortKey w = b6955.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6955 : (mixedCheck b6955 || distinguishes numericPairs b6955) = true := by
  rw [show mixedCheck b6955 = true from (numericMixedCheck_eq b6955).symm.trans (by decide +kernel : numericMixedCheck b6955 = true), Bool.true_or]

private theorem pass6955 : (mixedCheck b6955 || distinguishes numericPairs b6955 || distinguishes (singletonReturnSignature [10,15]) b6955) = true := by
  rw [baseline6955, Bool.true_or]

def b6956 : Bucket := ([4858, 341, 1261], [[8, 7, 4, 4, 4, 2, 2, 1, 1, 1, 1]])

private theorem hs6956 : b6956.2.all (fun w => decide (numericShortKey w = b6956.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6956 : (mixedCheck b6956 || distinguishes numericPairs b6956) = true := by
  rw [show mixedCheck b6956 = true from (numericMixedCheck_eq b6956).symm.trans (by decide +kernel : numericMixedCheck b6956 = true), Bool.true_or]

private theorem pass6956 : (mixedCheck b6956 || distinguishes numericPairs b6956 || distinguishes (singletonReturnSignature [10,15]) b6956) = true := by
  rw [baseline6956, Bool.true_or]

def b6957 : Bucket := ([4859, 350, 1307], [[8, 7, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6957 : b6957.2.all (fun w => decide (numericShortKey w = b6957.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6957 : (mixedCheck b6957 || distinguishes numericPairs b6957) = true := by
  rw [show mixedCheck b6957 = true from (numericMixedCheck_eq b6957).symm.trans (by decide +kernel : numericMixedCheck b6957 = true), Bool.true_or]

private theorem pass6957 : (mixedCheck b6957 || distinguishes numericPairs b6957 || distinguishes (singletonReturnSignature [10,15]) b6957) = true := by
  rw [baseline6957, Bool.true_or]

def b6958 : Bucket := ([4859, 357, 1346], [[9, 6, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6958 : b6958.2.all (fun w => decide (numericShortKey w = b6958.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6958 : (mixedCheck b6958 || distinguishes numericPairs b6958) = true := by
  rw [show mixedCheck b6958 = true from (numericMixedCheck_eq b6958).symm.trans (by decide +kernel : numericMixedCheck b6958 = true), Bool.true_or]

private theorem pass6958 : (mixedCheck b6958 || distinguishes numericPairs b6958 || distinguishes (singletonReturnSignature [10,15]) b6958) = true := by
  rw [baseline6958, Bool.true_or]

def b6959 : Bucket := ([4859, 359, 1389], [[11, 5, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs6959 : b6959.2.all (fun w => decide (numericShortKey w = b6959.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6959 : (mixedCheck b6959 || distinguishes numericPairs b6959) = true := by
  rw [show mixedCheck b6959 = true from (numericMixedCheck_eq b6959).symm.trans (by decide +kernel : numericMixedCheck b6959 = true), Bool.true_or]

private theorem pass6959 : (mixedCheck b6959 || distinguishes numericPairs b6959 || distinguishes (singletonReturnSignature [10,15]) b6959) = true := by
  rw [baseline6959, Bool.true_or]

def b6960 : Bucket := ([4863, 339, 1232], [[8, 7, 6, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs6960 : b6960.2.all (fun w => decide (numericShortKey w = b6960.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6960 : (mixedCheck b6960 || distinguishes numericPairs b6960) = true := by
  rw [show mixedCheck b6960 = true from (numericMixedCheck_eq b6960).symm.trans (by decide +kernel : numericMixedCheck b6960 = true), Bool.true_or]

private theorem pass6960 : (mixedCheck b6960 || distinguishes numericPairs b6960 || distinguishes (singletonReturnSignature [10,15]) b6960) = true := by
  rw [baseline6960, Bool.true_or]

def b6961 : Bucket := ([4864, 329, 1175], [[8, 7, 6, 5, 3, 2, 2, 1, 1]])

private theorem hs6961 : b6961.2.all (fun w => decide (numericShortKey w = b6961.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6961 : (mixedCheck b6961 || distinguishes numericPairs b6961) = true := by
  rw [show mixedCheck b6961 = true from (numericMixedCheck_eq b6961).symm.trans (by decide +kernel : numericMixedCheck b6961 = true), Bool.true_or]

private theorem pass6961 : (mixedCheck b6961 || distinguishes numericPairs b6961 || distinguishes (singletonReturnSignature [10,15]) b6961) = true := by
  rw [baseline6961, Bool.true_or]

def b6962 : Bucket := ([4864, 341, 1261], [[9, 8, 5, 5, 2, 2, 1, 1, 1, 1]])

private theorem hs6962 : b6962.2.all (fun w => decide (numericShortKey w = b6962.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6962 : (mixedCheck b6962 || distinguishes numericPairs b6962) = true := by
  rw [show mixedCheck b6962 = true from (numericMixedCheck_eq b6962).symm.trans (by decide +kernel : numericMixedCheck b6962 = true), Bool.true_or]

private theorem pass6962 : (mixedCheck b6962 || distinguishes numericPairs b6962 || distinguishes (singletonReturnSignature [10,15]) b6962) = true := by
  rw [baseline6962, Bool.true_or]

def b6963 : Bucket := ([4865, 344, 1287], [[8, 5, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs6963 : b6963.2.all (fun w => decide (numericShortKey w = b6963.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6963 : (mixedCheck b6963 || distinguishes numericPairs b6963) = true := by
  rw [show mixedCheck b6963 = true from (numericMixedCheck_eq b6963).symm.trans (by decide +kernel : numericMixedCheck b6963 = true), Bool.true_or]

private theorem pass6963 : (mixedCheck b6963 || distinguishes numericPairs b6963 || distinguishes (singletonReturnSignature [10,15]) b6963) = true := by
  rw [baseline6963, Bool.true_or]

def b6964 : Bucket := ([4866, 338, 1242], [[9, 6, 4, 3, 3, 3, 3, 2, 1, 1]])

private theorem hs6964 : b6964.2.all (fun w => decide (numericShortKey w = b6964.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6964 : (mixedCheck b6964 || distinguishes numericPairs b6964) = true := by
  rw [show mixedCheck b6964 = true from (numericMixedCheck_eq b6964).symm.trans (by decide +kernel : numericMixedCheck b6964 = true), Bool.true_or]

private theorem pass6964 : (mixedCheck b6964 || distinguishes numericPairs b6964 || distinguishes (singletonReturnSignature [10,15]) b6964) = true := by
  rw [baseline6964, Bool.true_or]

def b6965 : Bucket := ([4866, 343, 1287], [[10, 6, 4, 4, 4, 3, 1, 1, 1, 1], [10, 6, 6, 5, 2, 2, 1, 1, 1, 1]])

private theorem hs6965 : b6965.2.all (fun w => decide (numericShortKey w = b6965.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6965 : (mixedCheck b6965 || distinguishes numericPairs b6965) = true := by
  rw [show mixedCheck b6965 = true from (numericMixedCheck_eq b6965).symm.trans (by decide +kernel : numericMixedCheck b6965 = true), Bool.true_or]

private theorem pass6965 : (mixedCheck b6965 || distinguishes numericPairs b6965 || distinguishes (singletonReturnSignature [10,15]) b6965) = true := by
  rw [baseline6965, Bool.true_or]

def b6966 : Bucket := ([4866, 346, 1303], [[9, 5, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs6966 : b6966.2.all (fun w => decide (numericShortKey w = b6966.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6966 : (mixedCheck b6966 || distinguishes numericPairs b6966) = true := by
  rw [show mixedCheck b6966 = true from (numericMixedCheck_eq b6966).symm.trans (by decide +kernel : numericMixedCheck b6966 = true), Bool.true_or]

private theorem pass6966 : (mixedCheck b6966 || distinguishes numericPairs b6966 || distinguishes (singletonReturnSignature [10,15]) b6966) = true := by
  rw [baseline6966, Bool.true_or]

def b6967 : Bucket := ([4868, 353, 1325], [[9, 6, 6, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6967 : b6967.2.all (fun w => decide (numericShortKey w = b6967.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6967 : (mixedCheck b6967 || distinguishes numericPairs b6967) = true := by
  rw [show mixedCheck b6967 = true from (numericMixedCheck_eq b6967).symm.trans (by decide +kernel : numericMixedCheck b6967 = true), Bool.true_or]

private theorem pass6967 : (mixedCheck b6967 || distinguishes numericPairs b6967 || distinguishes (singletonReturnSignature [10,15]) b6967) = true := by
  rw [baseline6967, Bool.true_or]

def b6968 : Bucket := ([4868, 362, 1405], [[11, 7, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs6968 : b6968.2.all (fun w => decide (numericShortKey w = b6968.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6968 : (mixedCheck b6968 || distinguishes numericPairs b6968) = true := by
  rw [show mixedCheck b6968 = true from (numericMixedCheck_eq b6968).symm.trans (by decide +kernel : numericMixedCheck b6968 = true), Bool.true_or]

private theorem pass6968 : (mixedCheck b6968 || distinguishes numericPairs b6968 || distinguishes (singletonReturnSignature [10,15]) b6968) = true := by
  rw [baseline6968, Bool.true_or]

def b6969 : Bucket := ([4870, 341, 1266], [[8, 5, 4, 4, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs6969 : b6969.2.all (fun w => decide (numericShortKey w = b6969.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6969 : (mixedCheck b6969 || distinguishes numericPairs b6969) = true := by
  rw [show mixedCheck b6969 = true from (numericMixedCheck_eq b6969).symm.trans (by decide +kernel : numericMixedCheck b6969 = true), Bool.true_or]

private theorem pass6969 : (mixedCheck b6969 || distinguishes numericPairs b6969 || distinguishes (singletonReturnSignature [10,15]) b6969) = true := by
  rw [baseline6969, Bool.true_or]

def b6970 : Bucket := ([4871, 344, 1267], [[9, 9, 5, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs6970 : b6970.2.all (fun w => decide (numericShortKey w = b6970.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6970 : (mixedCheck b6970 || distinguishes numericPairs b6970) = true := by
  rw [show mixedCheck b6970 = true from (numericMixedCheck_eq b6970).symm.trans (by decide +kernel : numericMixedCheck b6970 = true), Bool.true_or]

private theorem pass6970 : (mixedCheck b6970 || distinguishes numericPairs b6970 || distinguishes (singletonReturnSignature [10,15]) b6970) = true := by
  rw [baseline6970, Bool.true_or]

def b6971 : Bucket := ([4871, 349, 1330], [[10, 5, 5, 4, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs6971 : b6971.2.all (fun w => decide (numericShortKey w = b6971.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6971 : (mixedCheck b6971 || distinguishes numericPairs b6971) = true := by
  rw [show mixedCheck b6971 = true from (numericMixedCheck_eq b6971).symm.trans (by decide +kernel : numericMixedCheck b6971 = true), Bool.true_or]

private theorem pass6971 : (mixedCheck b6971 || distinguishes numericPairs b6971 || distinguishes (singletonReturnSignature [10,15]) b6971) = true := by
  rw [baseline6971, Bool.true_or]

def b6972 : Bucket := ([4871, 350, 1301], [[8, 7, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6972 : b6972.2.all (fun w => decide (numericShortKey w = b6972.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6972 : (mixedCheck b6972 || distinguishes numericPairs b6972) = true := by
  rw [show mixedCheck b6972 = true from (numericMixedCheck_eq b6972).symm.trans (by decide +kernel : numericMixedCheck b6972 = true), Bool.true_or]

private theorem pass6972 : (mixedCheck b6972 || distinguishes numericPairs b6972 || distinguishes (singletonReturnSignature [10,15]) b6972) = true := by
  rw [baseline6972, Bool.true_or]

def b6973 : Bucket := ([4871, 363, 1409], [[12, 5, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1], [12, 6, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6973 : b6973.2.all (fun w => decide (numericShortKey w = b6973.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6973 : (mixedCheck b6973 || distinguishes numericPairs b6973) = true := by
  rw [show mixedCheck b6973 = true from (numericMixedCheck_eq b6973).symm.trans (by decide +kernel : numericMixedCheck b6973 = true), Bool.true_or]

private theorem pass6973 : (mixedCheck b6973 || distinguishes numericPairs b6973 || distinguishes (singletonReturnSignature [10,15]) b6973) = true := by
  rw [baseline6973, Bool.true_or]

def b6974 : Bucket := ([4874, 342, 1274], [[9, 5, 4, 3, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs6974 : b6974.2.all (fun w => decide (numericShortKey w = b6974.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6974 : (mixedCheck b6974 || distinguishes numericPairs b6974) = true := by
  rw [show mixedCheck b6974 = true from (numericMixedCheck_eq b6974).symm.trans (by decide +kernel : numericMixedCheck b6974 = true), Bool.true_or]

private theorem pass6974 : (mixedCheck b6974 || distinguishes numericPairs b6974 || distinguishes (singletonReturnSignature [10,15]) b6974) = true := by
  rw [baseline6974, Bool.true_or]

def b6975 : Bucket := ([4876, 344, 1293], [[10, 5, 5, 5, 3, 2, 2, 1, 1, 1], [10, 7, 5, 4, 4, 1, 1, 1, 1, 1]])

private theorem hs6975 : b6975.2.all (fun w => decide (numericShortKey w = b6975.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6975 : (mixedCheck b6975 || distinguishes numericPairs b6975) = true := by
  rw [show mixedCheck b6975 = true from (numericMixedCheck_eq b6975).symm.trans (by decide +kernel : numericMixedCheck b6975 = true), Bool.true_or]

private theorem pass6975 : (mixedCheck b6975 || distinguishes numericPairs b6975 || distinguishes (singletonReturnSignature [10,15]) b6975) = true := by
  rw [baseline6975, Bool.true_or]

def b6976 : Bucket := ([4878, 362, 1406], [[11, 7, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs6976 : b6976.2.all (fun w => decide (numericShortKey w = b6976.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6976 : (mixedCheck b6976 || distinguishes numericPairs b6976) = true := by
  rw [show mixedCheck b6976 = true from (numericMixedCheck_eq b6976).symm.trans (by decide +kernel : numericMixedCheck b6976 = true), Bool.true_or]

private theorem pass6976 : (mixedCheck b6976 || distinguishes numericPairs b6976 || distinguishes (singletonReturnSignature [10,15]) b6976) = true := by
  rw [baseline6976, Bool.true_or]

def b6977 : Bucket := ([4879, 347, 1305], [[8, 5, 5, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs6977 : b6977.2.all (fun w => decide (numericShortKey w = b6977.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6977 : (mixedCheck b6977 || distinguishes numericPairs b6977) = true := by
  rw [show mixedCheck b6977 = true from (numericMixedCheck_eq b6977).symm.trans (by decide +kernel : numericMixedCheck b6977 = true), Bool.true_or]

private theorem pass6977 : (mixedCheck b6977 || distinguishes numericPairs b6977 || distinguishes (singletonReturnSignature [10,15]) b6977) = true := by
  rw [baseline6977, Bool.true_or]

def b6978 : Bucket := ([4880, 333, 1209], [[8, 6, 6, 4, 4, 2, 2, 1, 1, 1]])

private theorem hs6978 : b6978.2.all (fun w => decide (numericShortKey w = b6978.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6978 : (mixedCheck b6978 || distinguishes numericPairs b6978) = true := by
  rw [show mixedCheck b6978 = true from (numericMixedCheck_eq b6978).symm.trans (by decide +kernel : numericMixedCheck b6978 = true), Bool.true_or]

private theorem pass6978 : (mixedCheck b6978 || distinguishes numericPairs b6978 || distinguishes (singletonReturnSignature [10,15]) b6978) = true := by
  rw [baseline6978, Bool.true_or]

def b6979 : Bucket := ([4880, 343, 1285], [[9, 5, 5, 5, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs6979 : b6979.2.all (fun w => decide (numericShortKey w = b6979.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6979 : (mixedCheck b6979 || distinguishes numericPairs b6979) = true := by
  rw [show mixedCheck b6979 = true from (numericMixedCheck_eq b6979).symm.trans (by decide +kernel : numericMixedCheck b6979 = true), Bool.true_or]

private theorem pass6979 : (mixedCheck b6979 || distinguishes numericPairs b6979 || distinguishes (singletonReturnSignature [10,15]) b6979) = true := by
  rw [baseline6979, Bool.true_or]

def b6980 : Bucket := ([4881, 346, 1302], [[10, 5, 5, 3, 3, 3, 2, 2, 1, 1], [10, 8, 6, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs6980 : b6980.2.all (fun w => decide (numericShortKey w = b6980.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6980 : (mixedCheck b6980 || distinguishes numericPairs b6980) = true := by
  rw [show mixedCheck b6980 = true from (numericMixedCheck_eq b6980).symm.trans (by decide +kernel : numericMixedCheck b6980 = true), Bool.true_or]

private theorem pass6980 : (mixedCheck b6980 || distinguishes numericPairs b6980 || distinguishes (singletonReturnSignature [10,15]) b6980) = true := by
  rw [baseline6980, Bool.true_or]

def b6981 : Bucket := ([4884, 333, 1206], [[8, 7, 6, 5, 3, 2, 1, 1, 1, 1]])

private theorem hs6981 : b6981.2.all (fun w => decide (numericShortKey w = b6981.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6981 : (mixedCheck b6981 || distinguishes numericPairs b6981) = true := by
  rw [show mixedCheck b6981 = true from (numericMixedCheck_eq b6981).symm.trans (by decide +kernel : numericMixedCheck b6981 = true), Bool.true_or]

private theorem pass6981 : (mixedCheck b6981 || distinguishes numericPairs b6981 || distinguishes (singletonReturnSignature [10,15]) b6981) = true := by
  rw [baseline6981, Bool.true_or]

def b6982 : Bucket := ([4885, 359, 1377], [[10, 5, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6982 : b6982.2.all (fun w => decide (numericShortKey w = b6982.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6982 : (mixedCheck b6982 || distinguishes numericPairs b6982) = true := by
  rw [show mixedCheck b6982 = true from (numericMixedCheck_eq b6982).symm.trans (by decide +kernel : numericMixedCheck b6982 = true), Bool.true_or]

private theorem pass6982 : (mixedCheck b6982 || distinguishes numericPairs b6982 || distinguishes (singletonReturnSignature [10,15]) b6982) = true := by
  rw [baseline6982, Bool.true_or]

def b6983 : Bucket := ([4887, 331, 1200], [[8, 6, 5, 5, 4, 2, 2, 1, 1, 1]])

private theorem hs6983 : b6983.2.all (fun w => decide (numericShortKey w = b6983.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6983 : (mixedCheck b6983 || distinguishes numericPairs b6983) = true := by
  rw [show mixedCheck b6983 = true from (numericMixedCheck_eq b6983).symm.trans (by decide +kernel : numericMixedCheck b6983 = true), Bool.true_or]

private theorem pass6983 : (mixedCheck b6983 || distinguishes numericPairs b6983 || distinguishes (singletonReturnSignature [10,15]) b6983) = true := by
  rw [baseline6983, Bool.true_or]

def b6984 : Bucket := ([4888, 345, 1290], [[9, 7, 6, 4, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs6984 : b6984.2.all (fun w => decide (numericShortKey w = b6984.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6984 : (mixedCheck b6984 || distinguishes numericPairs b6984) = true := by
  rw [show mixedCheck b6984 = true from (numericMixedCheck_eq b6984).symm.trans (by decide +kernel : numericMixedCheck b6984 = true), Bool.true_or]

private theorem pass6984 : (mixedCheck b6984 || distinguishes numericPairs b6984 || distinguishes (singletonReturnSignature [10,15]) b6984) = true := by
  rw [baseline6984, Bool.true_or]

def b6985 : Bucket := ([4889, 365, 1409], [[12, 6, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6985 : b6985.2.all (fun w => decide (numericShortKey w = b6985.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6985 : (mixedCheck b6985 || distinguishes numericPairs b6985) = true := by
  rw [show mixedCheck b6985 = true from (numericMixedCheck_eq b6985).symm.trans (by decide +kernel : numericMixedCheck b6985 = true), Bool.true_or]

private theorem pass6985 : (mixedCheck b6985 || distinguishes numericPairs b6985 || distinguishes (singletonReturnSignature [10,15]) b6985) = true := by
  rw [baseline6985, Bool.true_or]

def b6986 : Bucket := ([4890, 349, 1315], [[8, 6, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs6986 : b6986.2.all (fun w => decide (numericShortKey w = b6986.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6986 : (mixedCheck b6986 || distinguishes numericPairs b6986) = true := by
  rw [show mixedCheck b6986 = true from (numericMixedCheck_eq b6986).symm.trans (by decide +kernel : numericMixedCheck b6986 = true), Bool.true_or]

private theorem pass6986 : (mixedCheck b6986 || distinguishes numericPairs b6986 || distinguishes (singletonReturnSignature [10,15]) b6986) = true := by
  rw [baseline6986, Bool.true_or]

def b6987 : Bucket := ([4890, 353, 1331], [[9, 8, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs6987 : b6987.2.all (fun w => decide (numericShortKey w = b6987.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6987 : (mixedCheck b6987 || distinguishes numericPairs b6987) = true := by
  rw [show mixedCheck b6987 = true from (numericMixedCheck_eq b6987).symm.trans (by decide +kernel : numericMixedCheck b6987 = true), Bool.true_or]

private theorem pass6987 : (mixedCheck b6987 || distinguishes numericPairs b6987 || distinguishes (singletonReturnSignature [10,15]) b6987) = true := by
  rw [baseline6987, Bool.true_or]

def b6988 : Bucket := ([4891, 339, 1237], [[9, 7, 6, 4, 2, 2, 2, 2, 1], [9, 8, 4, 4, 3, 3, 2, 1, 1]])

private theorem hs6988 : b6988.2.all (fun w => decide (numericShortKey w = b6988.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6988 : (mixedCheck b6988 || distinguishes numericPairs b6988) = true := by
  rw [show mixedCheck b6988 = true from (numericMixedCheck_eq b6988).symm.trans (by decide +kernel : numericMixedCheck b6988 = true), Bool.true_or]

private theorem pass6988 : (mixedCheck b6988 || distinguishes numericPairs b6988 || distinguishes (singletonReturnSignature [10,15]) b6988) = true := by
  rw [baseline6988, Bool.true_or]

def b6989 : Bucket := ([4891, 356, 1351], [[9, 6, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6989 : b6989.2.all (fun w => decide (numericShortKey w = b6989.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6989 : (mixedCheck b6989 || distinguishes numericPairs b6989) = true := by
  rw [show mixedCheck b6989 = true from (numericMixedCheck_eq b6989).symm.trans (by decide +kernel : numericMixedCheck b6989 = true), Bool.true_or]

private theorem pass6989 : (mixedCheck b6989 || distinguishes numericPairs b6989 || distinguishes (singletonReturnSignature [10,15]) b6989) = true := by
  rw [baseline6989, Bool.true_or]

def b6990 : Bucket := ([4893, 343, 1261], [[8, 7, 4, 3, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs6990 : b6990.2.all (fun w => decide (numericShortKey w = b6990.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6990 : (mixedCheck b6990 || distinguishes numericPairs b6990) = true := by
  rw [show mixedCheck b6990 = true from (numericMixedCheck_eq b6990).symm.trans (by decide +kernel : numericMixedCheck b6990 = true), Bool.true_or]

private theorem pass6990 : (mixedCheck b6990 || distinguishes numericPairs b6990 || distinguishes (singletonReturnSignature [10,15]) b6990) = true := by
  rw [baseline6990, Bool.true_or]

def b6991 : Bucket := ([4898, 333, 1191], [[8, 7, 6, 4, 3, 2, 2, 2, 1]])

private theorem hs6991 : b6991.2.all (fun w => decide (numericShortKey w = b6991.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6991 : (mixedCheck b6991 || distinguishes numericPairs b6991) = true := by
  rw [show mixedCheck b6991 = true from (numericMixedCheck_eq b6991).symm.trans (by decide +kernel : numericMixedCheck b6991 = true), Bool.true_or]

private theorem pass6991 : (mixedCheck b6991 || distinguishes numericPairs b6991 || distinguishes (singletonReturnSignature [10,15]) b6991) = true := by
  rw [baseline6991, Bool.true_or]

def b6992 : Bucket := ([4899, 344, 1290], [[8, 5, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs6992 : b6992.2.all (fun w => decide (numericShortKey w = b6992.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6992 : (mixedCheck b6992 || distinguishes numericPairs b6992) = true := by
  rw [show mixedCheck b6992 = true from (numericMixedCheck_eq b6992).symm.trans (by decide +kernel : numericMixedCheck b6992 = true), Bool.true_or]

private theorem pass6992 : (mixedCheck b6992 || distinguishes numericPairs b6992 || distinguishes (singletonReturnSignature [10,15]) b6992) = true := by
  rw [baseline6992, Bool.true_or]

def b6993 : Bucket := ([4900, 351, 1315], [[8, 7, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs6993 : b6993.2.all (fun w => decide (numericShortKey w = b6993.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6993 : (mixedCheck b6993 || distinguishes numericPairs b6993) = true := by
  rw [show mixedCheck b6993 = true from (numericMixedCheck_eq b6993).symm.trans (by decide +kernel : numericMixedCheck b6993 = true), Bool.true_or]

private theorem pass6993 : (mixedCheck b6993 || distinguishes numericPairs b6993 || distinguishes (singletonReturnSignature [10,15]) b6993) = true := by
  rw [baseline6993, Bool.true_or]

def b6994 : Bucket := ([4903, 361, 1407], [[11, 6, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs6994 : b6994.2.all (fun w => decide (numericShortKey w = b6994.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6994 : (mixedCheck b6994 || distinguishes numericPairs b6994) = true := by
  rw [show mixedCheck b6994 = true from (numericMixedCheck_eq b6994).symm.trans (by decide +kernel : numericMixedCheck b6994 = true), Bool.true_or]

private theorem pass6994 : (mixedCheck b6994 || distinguishes numericPairs b6994 || distinguishes (singletonReturnSignature [10,15]) b6994) = true := by
  rw [baseline6994, Bool.true_or]

def b6995 : Bucket := ([4905, 354, 1352], [[9, 5, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs6995 : b6995.2.all (fun w => decide (numericShortKey w = b6995.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6995 : (mixedCheck b6995 || distinguishes numericPairs b6995) = true := by
  rw [show mixedCheck b6995 = true from (numericMixedCheck_eq b6995).symm.trans (by decide +kernel : numericMixedCheck b6995 = true), Bool.true_or]

private theorem pass6995 : (mixedCheck b6995 || distinguishes numericPairs b6995 || distinguishes (singletonReturnSignature [10,15]) b6995) = true := by
  rw [baseline6995, Bool.true_or]

def b6996 : Bucket := ([4910, 352, 1337], [[9, 5, 5, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6996 : b6996.2.all (fun w => decide (numericShortKey w = b6996.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6996 : (mixedCheck b6996 || distinguishes numericPairs b6996) = true := by
  rw [show mixedCheck b6996 = true from (numericMixedCheck_eq b6996).symm.trans (by decide +kernel : numericMixedCheck b6996 = true), Bool.true_or]

private theorem pass6996 : (mixedCheck b6996 || distinguishes numericPairs b6996 || distinguishes (singletonReturnSignature [10,15]) b6996) = true := by
  rw [baseline6996, Bool.true_or]

def b6997 : Bucket := ([4911, 343, 1267], [[9, 6, 5, 4, 2, 2, 2, 2, 2, 1]])

private theorem hs6997 : b6997.2.all (fun w => decide (numericShortKey w = b6997.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6997 : (mixedCheck b6997 || distinguishes numericPairs b6997) = true := by
  rw [show mixedCheck b6997 = true from (numericMixedCheck_eq b6997).symm.trans (by decide +kernel : numericMixedCheck b6997 = true), Bool.true_or]

private theorem pass6997 : (mixedCheck b6997 || distinguishes numericPairs b6997 || distinguishes (singletonReturnSignature [10,15]) b6997) = true := by
  rw [baseline6997, Bool.true_or]

def b6998 : Bucket := ([4911, 352, 1347], [[10, 5, 5, 4, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs6998 : b6998.2.all (fun w => decide (numericShortKey w = b6998.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6998 : (mixedCheck b6998 || distinguishes numericPairs b6998) = true := by
  rw [show mixedCheck b6998 = true from (numericMixedCheck_eq b6998).symm.trans (by decide +kernel : numericMixedCheck b6998 = true), Bool.true_or]

private theorem pass6998 : (mixedCheck b6998 || distinguishes numericPairs b6998 || distinguishes (singletonReturnSignature [10,15]) b6998) = true := by
  rw [baseline6998, Bool.true_or]

def b6999 : Bucket := ([4911, 358, 1381], [[10, 5, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs6999 : b6999.2.all (fun w => decide (numericShortKey w = b6999.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline6999 : (mixedCheck b6999 || distinguishes numericPairs b6999) = true := by
  rw [show mixedCheck b6999 = true from (numericMixedCheck_eq b6999).symm.trans (by decide +kernel : numericMixedCheck b6999 = true), Bool.true_or]

private theorem pass6999 : (mixedCheck b6999 || distinguishes numericPairs b6999 || distinguishes (singletonReturnSignature [10,15]) b6999) = true := by
  rw [baseline6999, Bool.true_or]

def b7000 : Bucket := ([4912, 359, 1393], [[11, 7, 3, 3, 3, 2, 2, 1, 1, 1, 1], [11, 7, 5, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs7000 : b7000.2.all (fun w => decide (numericShortKey w = b7000.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7000 : (mixedCheck b7000 || distinguishes numericPairs b7000) = true := by
  rw [show mixedCheck b7000 = true from (numericMixedCheck_eq b7000).symm.trans (by decide +kernel : numericMixedCheck b7000 = true), Bool.true_or]

private theorem pass7000 : (mixedCheck b7000 || distinguishes numericPairs b7000 || distinguishes (singletonReturnSignature [10,15]) b7000) = true := by
  rw [baseline7000, Bool.true_or]

def b7001 : Bucket := ([4913, 338, 1235], [[7, 6, 5, 4, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs7001 : b7001.2.all (fun w => decide (numericShortKey w = b7001.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7001 : (mixedCheck b7001 || distinguishes numericPairs b7001) = true := by
  rw [show mixedCheck b7001 = true from (numericMixedCheck_eq b7001).symm.trans (by decide +kernel : numericMixedCheck b7001 = true), Bool.true_or]

private theorem pass7001 : (mixedCheck b7001 || distinguishes numericPairs b7001 || distinguishes (singletonReturnSignature [10,15]) b7001) = true := by
  rw [baseline7001, Bool.true_or]

def b7002 : Bucket := ([4913, 353, 1343], [[10, 5, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs7002 : b7002.2.all (fun w => decide (numericShortKey w = b7002.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7002 : (mixedCheck b7002 || distinguishes numericPairs b7002) = true := by
  rw [show mixedCheck b7002 = true from (numericMixedCheck_eq b7002).symm.trans (by decide +kernel : numericMixedCheck b7002 = true), Bool.true_or]

private theorem pass7002 : (mixedCheck b7002 || distinguishes numericPairs b7002 || distinguishes (singletonReturnSignature [10,15]) b7002) = true := by
  rw [baseline7002, Bool.true_or]

def b7003 : Bucket := ([4917, 348, 1312], [[8, 5, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs7003 : b7003.2.all (fun w => decide (numericShortKey w = b7003.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7003 : (mixedCheck b7003 || distinguishes numericPairs b7003) = true := by
  rw [show mixedCheck b7003 = true from (numericMixedCheck_eq b7003).symm.trans (by decide +kernel : numericMixedCheck b7003 = true), Bool.true_or]

private theorem pass7003 : (mixedCheck b7003 || distinguishes numericPairs b7003 || distinguishes (singletonReturnSignature [10,15]) b7003) = true := by
  rw [baseline7003, Bool.true_or]

def b7004 : Bucket := ([4917, 365, 1413], [[12, 5, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7004 : b7004.2.all (fun w => decide (numericShortKey w = b7004.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7004 : (mixedCheck b7004 || distinguishes numericPairs b7004) = true := by
  rw [show mixedCheck b7004 = true from (numericMixedCheck_eq b7004).symm.trans (by decide +kernel : numericMixedCheck b7004 = true), Bool.true_or]

private theorem pass7004 : (mixedCheck b7004 || distinguishes numericPairs b7004 || distinguishes (singletonReturnSignature [10,15]) b7004) = true := by
  rw [baseline7004, Bool.true_or]

def b7005 : Bucket := ([4918, 329, 1179], [[8, 7, 5, 4, 4, 3, 2, 1, 1]])

private theorem hs7005 : b7005.2.all (fun w => decide (numericShortKey w = b7005.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7005 : (mixedCheck b7005 || distinguishes numericPairs b7005) = true := by
  rw [show mixedCheck b7005 = true from (numericMixedCheck_eq b7005).symm.trans (by decide +kernel : numericMixedCheck b7005 = true), Bool.true_or]

private theorem pass7005 : (mixedCheck b7005 || distinguishes numericPairs b7005 || distinguishes (singletonReturnSignature [10,15]) b7005) = true := by
  rw [baseline7005, Bool.true_or]

def b7006 : Bucket := ([4919, 348, 1307], [[9, 6, 5, 5, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs7006 : b7006.2.all (fun w => decide (numericShortKey w = b7006.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7006 : (mixedCheck b7006 || distinguishes numericPairs b7006) = true := by
  rw [show mixedCheck b7006 = true from (numericMixedCheck_eq b7006).symm.trans (by decide +kernel : numericMixedCheck b7006 = true), Bool.true_or]

private theorem pass7006 : (mixedCheck b7006 || distinguishes numericPairs b7006 || distinguishes (singletonReturnSignature [10,15]) b7006) = true := by
  rw [baseline7006, Bool.true_or]

def b7007 : Bucket := ([4920, 333, 1208], [[8, 6, 6, 5, 3, 2, 2, 1, 1, 1]])

private theorem hs7007 : b7007.2.all (fun w => decide (numericShortKey w = b7007.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7007 : (mixedCheck b7007 || distinguishes numericPairs b7007) = true := by
  rw [show mixedCheck b7007 = true from (numericMixedCheck_eq b7007).symm.trans (by decide +kernel : numericMixedCheck b7007 = true), Bool.true_or]

private theorem pass7007 : (mixedCheck b7007 || distinguishes numericPairs b7007 || distinguishes (singletonReturnSignature [10,15]) b7007) = true := by
  rw [baseline7007, Bool.true_or]

def b7008 : Bucket := ([4922, 337, 1245], [[8, 6, 4, 4, 4, 3, 2, 1, 1, 1, 1]])

private theorem hs7008 : b7008.2.all (fun w => decide (numericShortKey w = b7008.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7008 : (mixedCheck b7008 || distinguishes numericPairs b7008) = true := by
  rw [show mixedCheck b7008 = true from (numericMixedCheck_eq b7008).symm.trans (by decide +kernel : numericMixedCheck b7008 = true), Bool.true_or]

private theorem pass7008 : (mixedCheck b7008 || distinguishes numericPairs b7008 || distinguishes (singletonReturnSignature [10,15]) b7008) = true := by
  rw [baseline7008, Bool.true_or]

def b7009 : Bucket := ([4923, 351, 1323], [[8, 6, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs7009 : b7009.2.all (fun w => decide (numericShortKey w = b7009.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7009 : (mixedCheck b7009 || distinguishes numericPairs b7009) = true := by
  rw [show mixedCheck b7009 = true from (numericMixedCheck_eq b7009).symm.trans (by decide +kernel : numericMixedCheck b7009 = true), Bool.true_or]

private theorem pass7009 : (mixedCheck b7009 || distinguishes numericPairs b7009 || distinguishes (singletonReturnSignature [10,15]) b7009) = true := by
  rw [baseline7009, Bool.true_or]

def b7010 : Bucket := ([4923, 356, 1338], [[9, 8, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7010 : b7010.2.all (fun w => decide (numericShortKey w = b7010.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7010 : (mixedCheck b7010 || distinguishes numericPairs b7010) = true := by
  rw [show mixedCheck b7010 = true from (numericMixedCheck_eq b7010).symm.trans (by decide +kernel : numericMixedCheck b7010 = true), Bool.true_or]

private theorem pass7010 : (mixedCheck b7010 || distinguishes numericPairs b7010 || distinguishes (singletonReturnSignature [10,15]) b7010) = true := by
  rw [baseline7010, Bool.true_or]

def b7011 : Bucket := ([4926, 346, 1306], [[10, 6, 6, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs7011 : b7011.2.all (fun w => decide (numericShortKey w = b7011.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7011 : (mixedCheck b7011 || distinguishes numericPairs b7011) = true := by
  rw [show mixedCheck b7011 = true from (numericMixedCheck_eq b7011).symm.trans (by decide +kernel : numericMixedCheck b7011 = true), Bool.true_or]

private theorem pass7011 : (mixedCheck b7011 || distinguishes numericPairs b7011 || distinguishes (singletonReturnSignature [10,15]) b7011) = true := by
  rw [baseline7011, Bool.true_or]

def b7012 : Bucket := ([4928, 343, 1260], [[7, 6, 5, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs7012 : b7012.2.all (fun w => decide (numericShortKey w = b7012.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7012 : (mixedCheck b7012 || distinguishes numericPairs b7012) = true := by
  rw [show mixedCheck b7012 = true from (numericMixedCheck_eq b7012).symm.trans (by decide +kernel : numericMixedCheck b7012 = true), Bool.true_or]

private theorem pass7012 : (mixedCheck b7012 || distinguishes numericPairs b7012 || distinguishes (singletonReturnSignature [10,15]) b7012) = true := by
  rw [baseline7012, Bool.true_or]

def b7013 : Bucket := ([4929, 339, 1250], [[8, 6, 4, 3, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs7013 : b7013.2.all (fun w => decide (numericShortKey w = b7013.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7013 : (mixedCheck b7013 || distinguishes numericPairs b7013) = true := by
  rw [show mixedCheck b7013 = true from (numericMixedCheck_eq b7013).symm.trans (by decide +kernel : numericMixedCheck b7013 = true), Bool.true_or]

private theorem pass7013 : (mixedCheck b7013 || distinguishes numericPairs b7013 || distinguishes (singletonReturnSignature [10,15]) b7013) = true := by
  rw [baseline7013, Bool.true_or]

def b7014 : Bucket := ([4929, 356, 1367], [[11, 5, 4, 4, 2, 2, 2, 2, 1, 1, 1], [11, 8, 4, 4, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs7014 : b7014.2.all (fun w => decide (numericShortKey w = b7014.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7014 : (mixedCheck b7014 || distinguishes numericPairs b7014) = true := by
  rw [show mixedCheck b7014 = true from (numericMixedCheck_eq b7014).symm.trans (by decide +kernel : numericMixedCheck b7014 = true), Bool.true_or]

private theorem pass7014 : (mixedCheck b7014 || distinguishes numericPairs b7014 || distinguishes (singletonReturnSignature [10,15]) b7014) = true := by
  rw [baseline7014, Bool.true_or]

def b7015 : Bucket := ([4930, 347, 1303], [[9, 6, 4, 4, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs7015 : b7015.2.all (fun w => decide (numericShortKey w = b7015.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7015 : (mixedCheck b7015 || distinguishes numericPairs b7015) = true := by
  rw [show mixedCheck b7015 = true from (numericMixedCheck_eq b7015).symm.trans (by decide +kernel : numericMixedCheck b7015 = true), Bool.true_or]

private theorem pass7015 : (mixedCheck b7015 || distinguishes numericPairs b7015 || distinguishes (singletonReturnSignature [10,15]) b7015) = true := by
  rw [baseline7015, Bool.true_or]

def b7016 : Bucket := ([4932, 339, 1255], [[8, 6, 4, 4, 4, 2, 2, 2, 1, 1, 1]])

private theorem hs7016 : b7016.2.all (fun w => decide (numericShortKey w = b7016.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7016 : (mixedCheck b7016 || distinguishes numericPairs b7016) = true := by
  rw [show mixedCheck b7016 = true from (numericMixedCheck_eq b7016).symm.trans (by decide +kernel : numericMixedCheck b7016 = true), Bool.true_or]

private theorem pass7016 : (mixedCheck b7016 || distinguishes numericPairs b7016 || distinguishes (singletonReturnSignature [10,15]) b7016) = true := by
  rw [baseline7016, Bool.true_or]

def b7017 : Bucket := ([4933, 351, 1337], [[10, 7, 6, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs7017 : b7017.2.all (fun w => decide (numericShortKey w = b7017.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7017 : (mixedCheck b7017 || distinguishes numericPairs b7017) = true := by
  rw [show mixedCheck b7017 = true from (numericMixedCheck_eq b7017).symm.trans (by decide +kernel : numericMixedCheck b7017 = true), Bool.true_or]

private theorem pass7017 : (mixedCheck b7017 || distinguishes numericPairs b7017 || distinguishes (singletonReturnSignature [10,15]) b7017) = true := by
  rw [baseline7017, Bool.true_or]

def b7018 : Bucket := ([4937, 342, 1262], [[8, 6, 5, 5, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs7018 : b7018.2.all (fun w => decide (numericShortKey w = b7018.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7018 : (mixedCheck b7018 || distinguishes numericPairs b7018) = true := by
  rw [show mixedCheck b7018 = true from (numericMixedCheck_eq b7018).symm.trans (by decide +kernel : numericMixedCheck b7018 = true), Bool.true_or]

private theorem pass7018 : (mixedCheck b7018 || distinguishes numericPairs b7018 || distinguishes (singletonReturnSignature [10,15]) b7018) = true := by
  rw [baseline7018, Bool.true_or]

def b7019 : Bucket := ([4939, 344, 1297], [[10, 5, 5, 4, 4, 2, 2, 1, 1, 1], [10, 7, 5, 5, 3, 1, 1, 1, 1, 1]])

private theorem hs7019 : b7019.2.all (fun w => decide (numericShortKey w = b7019.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7019 : (mixedCheck b7019 || distinguishes numericPairs b7019) = true := by
  rw [show mixedCheck b7019 = true from (numericMixedCheck_eq b7019).symm.trans (by decide +kernel : numericMixedCheck b7019 = true), Bool.true_or]

private theorem pass7019 : (mixedCheck b7019 || distinguishes numericPairs b7019 || distinguishes (singletonReturnSignature [10,15]) b7019) = true := by
  rw [baseline7019, Bool.true_or]

def b7020 : Bucket := ([4941, 339, 1254], [[9, 6, 5, 3, 3, 3, 3, 1, 1, 1]])

private theorem hs7020 : b7020.2.all (fun w => decide (numericShortKey w = b7020.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7020 : (mixedCheck b7020 || distinguishes numericPairs b7020) = true := by
  rw [show mixedCheck b7020 = true from (numericMixedCheck_eq b7020).symm.trans (by decide +kernel : numericMixedCheck b7020 = true), Bool.true_or]

private theorem pass7020 : (mixedCheck b7020 || distinguishes numericPairs b7020 || distinguishes (singletonReturnSignature [10,15]) b7020) = true := by
  rw [baseline7020, Bool.true_or]

def b7021 : Bucket := ([4944, 352, 1321], [[8, 6, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7021 : b7021.2.all (fun w => decide (numericShortKey w = b7021.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7021 : (mixedCheck b7021 || distinguishes numericPairs b7021) = true := by
  rw [show mixedCheck b7021 = true from (numericMixedCheck_eq b7021).symm.trans (by decide +kernel : numericMixedCheck b7021 = true), Bool.true_or]

private theorem pass7021 : (mixedCheck b7021 || distinguishes numericPairs b7021 || distinguishes (singletonReturnSignature [10,15]) b7021) = true := by
  rw [baseline7021, Bool.true_or]

def b7022 : Bucket := ([4947, 354, 1341], [[10, 7, 6, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7022 : b7022.2.all (fun w => decide (numericShortKey w = b7022.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7022 : (mixedCheck b7022 || distinguishes numericPairs b7022) = true := by
  rw [show mixedCheck b7022 = true from (numericMixedCheck_eq b7022).symm.trans (by decide +kernel : numericMixedCheck b7022 = true), Bool.true_or]

private theorem pass7022 : (mixedCheck b7022 || distinguishes numericPairs b7022 || distinguishes (singletonReturnSignature [10,15]) b7022) = true := by
  rw [baseline7022, Bool.true_or]

def b7023 : Bucket := ([4948, 343, 1291], [[9, 5, 5, 4, 4, 2, 2, 1, 1, 1, 1]])

private theorem hs7023 : b7023.2.all (fun w => decide (numericShortKey w = b7023.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7023 : (mixedCheck b7023 || distinguishes numericPairs b7023) = true := by
  rw [show mixedCheck b7023 = true from (numericMixedCheck_eq b7023).symm.trans (by decide +kernel : numericMixedCheck b7023 = true), Bool.true_or]

private theorem pass7023 : (mixedCheck b7023 || distinguishes numericPairs b7023 || distinguishes (singletonReturnSignature [10,15]) b7023) = true := by
  rw [baseline7023, Bool.true_or]

def b7024 : Bucket := ([4948, 353, 1345], [[9, 6, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7024 : b7024.2.all (fun w => decide (numericShortKey w = b7024.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7024 : (mixedCheck b7024 || distinguishes numericPairs b7024) = true := by
  rw [show mixedCheck b7024 = true from (numericMixedCheck_eq b7024).symm.trans (by decide +kernel : numericMixedCheck b7024 = true), Bool.true_or]

private theorem pass7024 : (mixedCheck b7024 || distinguishes numericPairs b7024 || distinguishes (singletonReturnSignature [10,15]) b7024) = true := by
  rw [baseline7024, Bool.true_or]

def b7025 : Bucket := ([4949, 342, 1266], [[8, 6, 5, 4, 4, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs7025 : b7025.2.all (fun w => decide (numericShortKey w = b7025.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7025 : (mixedCheck b7025 || distinguishes numericPairs b7025) = true := by
  rw [show mixedCheck b7025 = true from (numericMixedCheck_eq b7025).symm.trans (by decide +kernel : numericMixedCheck b7025 = true), Bool.true_or]

private theorem pass7025 : (mixedCheck b7025 || distinguishes numericPairs b7025 || distinguishes (singletonReturnSignature [10,15]) b7025) = true := by
  rw [baseline7025, Bool.true_or]

def b7026 : Bucket := ([4951, 343, 1275], [[9, 6, 6, 4, 2, 2, 2, 2, 1, 1]])

private theorem hs7026 : b7026.2.all (fun w => decide (numericShortKey w = b7026.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7026 : (mixedCheck b7026 || distinguishes numericPairs b7026) = true := by
  rw [show mixedCheck b7026 = true from (numericMixedCheck_eq b7026).symm.trans (by decide +kernel : numericMixedCheck b7026 = true), Bool.true_or]

private theorem pass7026 : (mixedCheck b7026 || distinguishes numericPairs b7026 || distinguishes (singletonReturnSignature [10,15]) b7026) = true := by
  rw [baseline7026, Bool.true_or]

def b7027 : Bucket := ([4953, 345, 1270], [[9, 7, 5, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs7027 : b7027.2.all (fun w => decide (numericShortKey w = b7027.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7027 : (mixedCheck b7027 || distinguishes numericPairs b7027) = true := by
  rw [show mixedCheck b7027 = true from (numericMixedCheck_eq b7027).symm.trans (by decide +kernel : numericMixedCheck b7027 = true), Bool.true_or]

private theorem pass7027 : (mixedCheck b7027 || distinguishes numericPairs b7027 || distinguishes (singletonReturnSignature [10,15]) b7027) = true := by
  rw [baseline7027, Bool.true_or]

def b7028 : Bucket := ([4953, 348, 1321], [[10, 5, 4, 4, 4, 2, 2, 1, 1, 1, 1]])

private theorem hs7028 : b7028.2.all (fun w => decide (numericShortKey w = b7028.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7028 : (mixedCheck b7028 || distinguishes numericPairs b7028) = true := by
  rw [show mixedCheck b7028 = true from (numericMixedCheck_eq b7028).symm.trans (by decide +kernel : numericMixedCheck b7028 = true), Bool.true_or]

private theorem pass7028 : (mixedCheck b7028 || distinguishes numericPairs b7028 || distinguishes (singletonReturnSignature [10,15]) b7028) = true := by
  rw [baseline7028, Bool.true_or]

def b7029 : Bucket := ([4954, 342, 1262], [[8, 6, 6, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs7029 : b7029.2.all (fun w => decide (numericShortKey w = b7029.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7029 : (mixedCheck b7029 || distinguishes numericPairs b7029) = true := by
  rw [show mixedCheck b7029 = true from (numericMixedCheck_eq b7029).symm.trans (by decide +kernel : numericMixedCheck b7029 = true), Bool.true_or]

private theorem pass7029 : (mixedCheck b7029 || distinguishes numericPairs b7029 || distinguishes (singletonReturnSignature [10,15]) b7029) = true := by
  rw [baseline7029, Bool.true_or]

def b7030 : Bucket := ([4960, 343, 1269], [[8, 7, 6, 4, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs7030 : b7030.2.all (fun w => decide (numericShortKey w = b7030.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7030 : (mixedCheck b7030 || distinguishes numericPairs b7030) = true := by
  rw [show mixedCheck b7030 = true from (numericMixedCheck_eq b7030).symm.trans (by decide +kernel : numericMixedCheck b7030 = true), Bool.true_or]

private theorem pass7030 : (mixedCheck b7030 || distinguishes numericPairs b7030 || distinguishes (singletonReturnSignature [10,15]) b7030) = true := by
  rw [baseline7030, Bool.true_or]

def b7031 : Bucket := ([4960, 362, 1395], [[11, 6, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7031 : b7031.2.all (fun w => decide (numericShortKey w = b7031.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7031 : (mixedCheck b7031 || distinguishes numericPairs b7031) = true := by
  rw [show mixedCheck b7031 = true from (numericMixedCheck_eq b7031).symm.trans (by decide +kernel : numericMixedCheck b7031 = true), Bool.true_or]

private theorem pass7031 : (mixedCheck b7031 || distinguishes numericPairs b7031 || distinguishes (singletonReturnSignature [10,15]) b7031) = true := by
  rw [baseline7031, Bool.true_or]

def b7032 : Bucket := ([4962, 357, 1375], [[11, 5, 5, 3, 2, 2, 2, 2, 1, 1, 1], [11, 8, 4, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs7032 : b7032.2.all (fun w => decide (numericShortKey w = b7032.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7032 : (mixedCheck b7032 || distinguishes numericPairs b7032) = true := by
  rw [show mixedCheck b7032 = true from (numericMixedCheck_eq b7032).symm.trans (by decide +kernel : numericMixedCheck b7032 = true), Bool.true_or]

private theorem pass7032 : (mixedCheck b7032 || distinguishes numericPairs b7032 || distinguishes (singletonReturnSignature [10,15]) b7032) = true := by
  rw [baseline7032, Bool.true_or]

def b7033 : Bucket := ([4963, 341, 1261], [[9, 6, 4, 3, 3, 3, 2, 2, 2, 1]])

private theorem hs7033 : b7033.2.all (fun w => decide (numericShortKey w = b7033.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7033 : (mixedCheck b7033 || distinguishes numericPairs b7033) = true := by
  rw [show mixedCheck b7033 = true from (numericMixedCheck_eq b7033).symm.trans (by decide +kernel : numericMixedCheck b7033 = true), Bool.true_or]

private theorem pass7033 : (mixedCheck b7033 || distinguishes numericPairs b7033 || distinguishes (singletonReturnSignature [10,15]) b7033) = true := by
  rw [baseline7033, Bool.true_or]

def b7034 : Bucket := ([4963, 342, 1278], [[8, 5, 5, 4, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs7034 : b7034.2.all (fun w => decide (numericShortKey w = b7034.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7034 : (mixedCheck b7034 || distinguishes numericPairs b7034) = true := by
  rw [show mixedCheck b7034 = true from (numericMixedCheck_eq b7034).symm.trans (by decide +kernel : numericMixedCheck b7034 = true), Bool.true_or]

private theorem pass7034 : (mixedCheck b7034 || distinguishes numericPairs b7034 || distinguishes (singletonReturnSignature [10,15]) b7034) = true := by
  rw [baseline7034, Bool.true_or]

def b7035 : Bucket := ([4964, 334, 1212], [[7, 6, 5, 4, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs7035 : b7035.2.all (fun w => decide (numericShortKey w = b7035.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7035 : (mixedCheck b7035 || distinguishes numericPairs b7035) = true := by
  rw [show mixedCheck b7035 = true from (numericMixedCheck_eq b7035).symm.trans (by decide +kernel : numericMixedCheck b7035 = true), Bool.true_or]

private theorem pass7035 : (mixedCheck b7035 || distinguishes numericPairs b7035 || distinguishes (singletonReturnSignature [10,15]) b7035) = true := by
  rw [baseline7035, Bool.true_or]

def b7036 : Bucket := ([4965, 343, 1284], [[9, 6, 4, 3, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs7036 : b7036.2.all (fun w => decide (numericShortKey w = b7036.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7036 : (mixedCheck b7036 || distinguishes numericPairs b7036) = true := by
  rw [show mixedCheck b7036 = true from (numericMixedCheck_eq b7036).symm.trans (by decide +kernel : numericMixedCheck b7036 = true), Bool.true_or]

private theorem pass7036 : (mixedCheck b7036 || distinguishes numericPairs b7036 || distinguishes (singletonReturnSignature [10,15]) b7036) = true := by
  rw [baseline7036, Bool.true_or]

def b7037 : Bucket := ([4966, 332, 1206], [[8, 6, 5, 4, 3, 3, 3, 1, 1, 1]])

private theorem hs7037 : b7037.2.all (fun w => decide (numericShortKey w = b7037.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7037 : (mixedCheck b7037 || distinguishes numericPairs b7037) = true := by
  rw [show mixedCheck b7037 = true from (numericMixedCheck_eq b7037).symm.trans (by decide +kernel : numericMixedCheck b7037 = true), Bool.true_or]

private theorem pass7037 : (mixedCheck b7037 || distinguishes numericPairs b7037 || distinguishes (singletonReturnSignature [10,15]) b7037) = true := by
  rw [baseline7037, Bool.true_or]

def b7038 : Bucket := ([4966, 342, 1273], [[9, 7, 6, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs7038 : b7038.2.all (fun w => decide (numericShortKey w = b7038.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7038 : (mixedCheck b7038 || distinguishes numericPairs b7038) = true := by
  rw [show mixedCheck b7038 = true from (numericMixedCheck_eq b7038).symm.trans (by decide +kernel : numericMixedCheck b7038 = true), Bool.true_or]

private theorem pass7038 : (mixedCheck b7038 || distinguishes numericPairs b7038 || distinguishes (singletonReturnSignature [10,15]) b7038) = true := by
  rw [baseline7038, Bool.true_or]

def b7039 : Bucket := ([4966, 343, 1281], [[8, 6, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs7039 : b7039.2.all (fun w => decide (numericShortKey w = b7039.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7039 : (mixedCheck b7039 || distinguishes numericPairs b7039) = true := by
  rw [show mixedCheck b7039 = true from (numericMixedCheck_eq b7039).symm.trans (by decide +kernel : numericMixedCheck b7039 = true), Bool.true_or]

private theorem pass7039 : (mixedCheck b7039 || distinguishes numericPairs b7039 || distinguishes (singletonReturnSignature [10,15]) b7039) = true := by
  rw [baseline7039, Bool.true_or]

def chunk54 : List Bucket := [b6912, b6913, b6914, b6915, b6916, b6917, b6918, b6919, b6920, b6921, b6922, b6923, b6924, b6925, b6926, b6927, b6928, b6929, b6930, b6931, b6932, b6933, b6934, b6935, b6936, b6937, b6938, b6939, b6940, b6941, b6942, b6943, b6944, b6945, b6946, b6947, b6948, b6949, b6950, b6951, b6952, b6953, b6954, b6955, b6956, b6957, b6958, b6959, b6960, b6961, b6962, b6963, b6964, b6965, b6966, b6967, b6968, b6969, b6970, b6971, b6972, b6973, b6974, b6975, b6976, b6977, b6978, b6979, b6980, b6981, b6982, b6983, b6984, b6985, b6986, b6987, b6988, b6989, b6990, b6991, b6992, b6993, b6994, b6995, b6996, b6997, b6998, b6999, b7000, b7001, b7002, b7003, b7004, b7005, b7006, b7007, b7008, b7009, b7010, b7011, b7012, b7013, b7014, b7015, b7016, b7017, b7018, b7019, b7020, b7021, b7022, b7023, b7024, b7025, b7026, b7027, b7028, b7029, b7030, b7031, b7032, b7033, b7034, b7035, b7036, b7037, b7038, b7039]

theorem chunk54_checks : chunk54.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnSignature [10,15]) g) = true := by
  simp only [chunk54, List.all_cons, List.all_nil, Bool.true_and, pass6912, pass6913, pass6914, pass6915, pass6916, pass6917, pass6918, pass6919, pass6920, pass6921, pass6922, pass6923, pass6924, pass6925, pass6926, pass6927, pass6928, pass6929, pass6930, pass6931, pass6932, pass6933, pass6934, pass6935, pass6936, pass6937, pass6938, pass6939, pass6940, pass6941, pass6942, pass6943, pass6944, pass6945, pass6946, pass6947, pass6948, pass6949, pass6950, pass6951, pass6952, pass6953, pass6954, pass6955, pass6956, pass6957, pass6958, pass6959, pass6960, pass6961, pass6962, pass6963, pass6964, pass6965, pass6966, pass6967, pass6968, pass6969, pass6970, pass6971, pass6972, pass6973, pass6974, pass6975, pass6976, pass6977, pass6978, pass6979, pass6980, pass6981, pass6982, pass6983, pass6984, pass6985, pass6986, pass6987, pass6988, pass6989, pass6990, pass6991, pass6992, pass6993, pass6994, pass6995, pass6996, pass6997, pass6998, pass6999, pass7000, pass7001, pass7002, pass7003, pass7004, pass7005, pass7006, pass7007, pass7008, pass7009, pass7010, pass7011, pass7012, pass7013, pass7014, pass7015, pass7016, pass7017, pass7018, pass7019, pass7020, pass7021, pass7022, pass7023, pass7024, pass7025, pass7026, pass7027, pass7028, pass7029, pass7030, pass7031, pass7032, pass7033, pass7034, pass7035, pass7036, pass7037, pass7038, pass7039]

theorem chunk54_keys : chunk54.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk54, List.all_cons, List.all_nil, Bool.true_and, hs6912, hs6913, hs6914, hs6915, hs6916, hs6917, hs6918, hs6919, hs6920, hs6921, hs6922, hs6923, hs6924, hs6925, hs6926, hs6927, hs6928, hs6929, hs6930, hs6931, hs6932, hs6933, hs6934, hs6935, hs6936, hs6937, hs6938, hs6939, hs6940, hs6941, hs6942, hs6943, hs6944, hs6945, hs6946, hs6947, hs6948, hs6949, hs6950, hs6951, hs6952, hs6953, hs6954, hs6955, hs6956, hs6957, hs6958, hs6959, hs6960, hs6961, hs6962, hs6963, hs6964, hs6965, hs6966, hs6967, hs6968, hs6969, hs6970, hs6971, hs6972, hs6973, hs6974, hs6975, hs6976, hs6977, hs6978, hs6979, hs6980, hs6981, hs6982, hs6983, hs6984, hs6985, hs6986, hs6987, hs6988, hs6989, hs6990, hs6991, hs6992, hs6993, hs6994, hs6995, hs6996, hs6997, hs6998, hs6999, hs7000, hs7001, hs7002, hs7003, hs7004, hs7005, hs7006, hs7007, hs7008, hs7009, hs7010, hs7011, hs7012, hs7013, hs7014, hs7015, hs7016, hs7017, hs7018, hs7019, hs7020, hs7021, hs7022, hs7023, hs7024, hs7025, hs7026, hs7027, hs7028, hs7029, hs7030, hs7031, hs7032, hs7033, hs7034, hs7035, hs7036, hs7037, hs7038, hs7039]

end AllDiagrams.NumericCompact35
