import ReturnFeature

import MemoKey

namespace AllDiagrams.NumericCompact35

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b4992 : Bucket := ([3659, 341, 1154], [[7, 6, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4992 : b4992.2.all (fun w => decide (numericShortKey w = b4992.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4992 : (mixedCheck b4992 || distinguishes numericPairs b4992) = true := by
  rw [show mixedCheck b4992 = true from (numericMixedCheck_eq b4992).symm.trans (by decide +kernel : numericMixedCheck b4992 = true), Bool.true_or]

private theorem pass4992 : (mixedCheck b4992 || distinguishes numericPairs b4992 || distinguishes (singletonReturnSignature [10,15]) b4992) = true := by
  rw [baseline4992, Bool.true_or]

def b4993 : Bucket := ([3660, 347, 1196], [[8, 8, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4993 : b4993.2.all (fun w => decide (numericShortKey w = b4993.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4993 : (mixedCheck b4993 || distinguishes numericPairs b4993) = true := by
  rw [show mixedCheck b4993 = true from (numericMixedCheck_eq b4993).symm.trans (by decide +kernel : numericMixedCheck b4993 = true), Bool.true_or]

private theorem pass4993 : (mixedCheck b4993 || distinguishes numericPairs b4993 || distinguishes (singletonReturnSignature [10,15]) b4993) = true := by
  rw [baseline4993, Bool.true_or]

def b4994 : Bucket := ([3661, 330, 1120], [[6, 5, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4994 : b4994.2.all (fun w => decide (numericShortKey w = b4994.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4994 : (mixedCheck b4994 || distinguishes numericPairs b4994) = true := by
  rw [show mixedCheck b4994 = true from (numericMixedCheck_eq b4994).symm.trans (by decide +kernel : numericMixedCheck b4994 = true), Bool.true_or]

private theorem pass4994 : (mixedCheck b4994 || distinguishes numericPairs b4994 || distinguishes (singletonReturnSignature [10,15]) b4994) = true := by
  rw [baseline4994, Bool.true_or]

def b4995 : Bucket := ([3661, 331, 1106], [[7, 7, 5, 3, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs4995 : b4995.2.all (fun w => decide (numericShortKey w = b4995.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4995 : (mixedCheck b4995 || distinguishes numericPairs b4995) = true := by
  rw [show mixedCheck b4995 = true from (numericMixedCheck_eq b4995).symm.trans (by decide +kernel : numericMixedCheck b4995 = true), Bool.true_or]

private theorem pass4995 : (mixedCheck b4995 || distinguishes numericPairs b4995 || distinguishes (singletonReturnSignature [10,15]) b4995) = true := by
  rw [baseline4995, Bool.true_or]

def b4996 : Bucket := ([3661, 342, 1217], [[10, 4, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs4996 : b4996.2.all (fun w => decide (numericShortKey w = b4996.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4996 : (mixedCheck b4996 || distinguishes numericPairs b4996) = true := by
  rw [show mixedCheck b4996 = true from (numericMixedCheck_eq b4996).symm.trans (by decide +kernel : numericMixedCheck b4996 = true), Bool.true_or]

private theorem pass4996 : (mixedCheck b4996 || distinguishes numericPairs b4996 || distinguishes (singletonReturnSignature [10,15]) b4996) = true := by
  rw [baseline4996, Bool.true_or]

def b4997 : Bucket := ([3661, 351, 1271], [[10, 4, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4997 : b4997.2.all (fun w => decide (numericShortKey w = b4997.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4997 : (mixedCheck b4997 || distinguishes numericPairs b4997) = true := by
  rw [show mixedCheck b4997 = true from (numericMixedCheck_eq b4997).symm.trans (by decide +kernel : numericMixedCheck b4997 = true), Bool.true_or]

private theorem pass4997 : (mixedCheck b4997 || distinguishes numericPairs b4997 || distinguishes (singletonReturnSignature [10,15]) b4997) = true := by
  rw [baseline4997, Bool.true_or]

def b4998 : Bucket := ([3661, 352, 1232], [[10, 9, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4998 : b4998.2.all (fun w => decide (numericShortKey w = b4998.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4998 : (mixedCheck b4998 || distinguishes numericPairs b4998) = true := by
  rw [show mixedCheck b4998 = true from (numericMixedCheck_eq b4998).symm.trans (by decide +kernel : numericMixedCheck b4998 = true), Bool.true_or]

private theorem pass4998 : (mixedCheck b4998 || distinguishes numericPairs b4998 || distinguishes (singletonReturnSignature [10,15]) b4998) = true := by
  rw [baseline4998, Bool.true_or]

def b4999 : Bucket := ([3662, 331, 1157], [[9, 4, 4, 3, 3, 3, 3, 2, 2, 1, 1]])

private theorem hs4999 : b4999.2.all (fun w => decide (numericShortKey w = b4999.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4999 : (mixedCheck b4999 || distinguishes numericPairs b4999) = true := by
  rw [show mixedCheck b4999 = true from (numericMixedCheck_eq b4999).symm.trans (by decide +kernel : numericMixedCheck b4999 = true), Bool.true_or]

private theorem pass4999 : (mixedCheck b4999 || distinguishes numericPairs b4999 || distinguishes (singletonReturnSignature [10,15]) b4999) = true := by
  rw [baseline4999, Bool.true_or]

def b5000 : Bucket := ([3662, 336, 1154], [[6, 6, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5000 : b5000.2.all (fun w => decide (numericShortKey w = b5000.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5000 : (mixedCheck b5000 || distinguishes numericPairs b5000) = true := by
  rw [show mixedCheck b5000 = true from (numericMixedCheck_eq b5000).symm.trans (by decide +kernel : numericMixedCheck b5000 = true), Bool.true_or]

private theorem pass5000 : (mixedCheck b5000 || distinguishes numericPairs b5000 || distinguishes (singletonReturnSignature [10,15]) b5000) = true := by
  rw [baseline5000, Bool.true_or]

def b5001 : Bucket := ([3663, 324, 1083], [[8, 8, 7, 3, 3, 3, 1, 1, 1]])

private theorem hs5001 : b5001.2.all (fun w => decide (numericShortKey w = b5001.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5001 : (mixedCheck b5001 || distinguishes numericPairs b5001) = true := by
  rw [show mixedCheck b5001 = true from (numericMixedCheck_eq b5001).symm.trans (by decide +kernel : numericMixedCheck b5001 = true), Bool.true_or]

private theorem pass5001 : (mixedCheck b5001 || distinguishes numericPairs b5001 || distinguishes (singletonReturnSignature [10,15]) b5001) = true := by
  rw [baseline5001, Bool.true_or]

def b5002 : Bucket := ([3663, 329, 1145], [[8, 4, 4, 3, 3, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs5002 : b5002.2.all (fun w => decide (numericShortKey w = b5002.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5002 : (mixedCheck b5002 || distinguishes numericPairs b5002) = true := by
  rw [show mixedCheck b5002 = true from (numericMixedCheck_eq b5002).symm.trans (by decide +kernel : numericMixedCheck b5002 = true), Bool.true_or]

private theorem pass5002 : (mixedCheck b5002 || distinguishes numericPairs b5002 || distinguishes (singletonReturnSignature [10,15]) b5002) = true := by
  rw [baseline5002, Bool.true_or]

def b5003 : Bucket := ([3663, 334, 1125], [[7, 6, 6, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5003 : b5003.2.all (fun w => decide (numericShortKey w = b5003.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5003 : (mixedCheck b5003 || distinguishes numericPairs b5003) = true := by
  rw [show mixedCheck b5003 = true from (numericMixedCheck_eq b5003).symm.trans (by decide +kernel : numericMixedCheck b5003 = true), Bool.true_or]

private theorem pass5003 : (mixedCheck b5003 || distinguishes numericPairs b5003 || distinguishes (singletonReturnSignature [10,15]) b5003) = true := by
  rw [baseline5003, Bool.true_or]

def b5004 : Bucket := ([3663, 336, 1144], [[7, 5, 5, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5004 : b5004.2.all (fun w => decide (numericShortKey w = b5004.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5004 : (mixedCheck b5004 || distinguishes numericPairs b5004) = true := by
  rw [show mixedCheck b5004 = true from (numericMixedCheck_eq b5004).symm.trans (by decide +kernel : numericMixedCheck b5004 = true), Bool.true_or]

private theorem pass5004 : (mixedCheck b5004 || distinguishes numericPairs b5004 || distinguishes (singletonReturnSignature [10,15]) b5004) = true := by
  rw [baseline5004, Bool.true_or]

def b5005 : Bucket := ([3663, 348, 1205], [[9, 5, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5005 : b5005.2.all (fun w => decide (numericShortKey w = b5005.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5005 : (mixedCheck b5005 || distinguishes numericPairs b5005) = true := by
  rw [show mixedCheck b5005 = true from (numericMixedCheck_eq b5005).symm.trans (by decide +kernel : numericMixedCheck b5005 = true), Bool.true_or]

private theorem pass5005 : (mixedCheck b5005 || distinguishes numericPairs b5005 || distinguishes (singletonReturnSignature [10,15]) b5005) = true := by
  rw [baseline5005, Bool.true_or]

def b5006 : Bucket := ([3665, 340, 1208], [[8, 4, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs5006 : b5006.2.all (fun w => decide (numericShortKey w = b5006.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5006 : (mixedCheck b5006 || distinguishes numericPairs b5006) = true := by
  rw [show mixedCheck b5006 = true from (numericMixedCheck_eq b5006).symm.trans (by decide +kernel : numericMixedCheck b5006 = true), Bool.true_or]

private theorem pass5006 : (mixedCheck b5006 || distinguishes numericPairs b5006 || distinguishes (singletonReturnSignature [10,15]) b5006) = true := by
  rw [baseline5006, Bool.true_or]

def b5007 : Bucket := ([3665, 348, 1249], [[11, 4, 4, 4, 2, 2, 2, 2, 2, 1, 1], [11, 9, 4, 4, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5007 : b5007.2.all (fun w => decide (numericShortKey w = b5007.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5007 : (mixedCheck b5007 || distinguishes numericPairs b5007) = true := by
  rw [show mixedCheck b5007 = true from (numericMixedCheck_eq b5007).symm.trans (by decide +kernel : numericMixedCheck b5007 = true), Bool.true_or]

private theorem pass5007 : (mixedCheck b5007 || distinguishes numericPairs b5007 || distinguishes (singletonReturnSignature [10,15]) b5007) = true := by
  rw [baseline5007, Bool.true_or]

def b5008 : Bucket := ([3665, 360, 1287], [[12, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5008 : b5008.2.all (fun w => decide (numericShortKey w = b5008.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5008 : (mixedCheck b5008 || distinguishes numericPairs b5008) = true := by
  rw [show mixedCheck b5008 = true from (numericMixedCheck_eq b5008).symm.trans (by decide +kernel : numericMixedCheck b5008 = true), Bool.true_or]

private theorem pass5008 : (mixedCheck b5008 || distinguishes numericPairs b5008 || distinguishes (singletonReturnSignature [10,15]) b5008) = true := by
  rw [baseline5008, Bool.true_or]

def b5009 : Bucket := ([3666, 312, 1016], [[7, 6, 6, 4, 4, 3, 3, 1, 1]])

private theorem hs5009 : b5009.2.all (fun w => decide (numericShortKey w = b5009.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5009 : (mixedCheck b5009 || distinguishes numericPairs b5009) = true := by
  rw [show mixedCheck b5009 = true from (numericMixedCheck_eq b5009).symm.trans (by decide +kernel : numericMixedCheck b5009 = true), Bool.true_or]

private theorem pass5009 : (mixedCheck b5009 || distinguishes numericPairs b5009 || distinguishes (singletonReturnSignature [10,15]) b5009) = true := by
  rw [baseline5009, Bool.true_or]

def b5010 : Bucket := ([3667, 318, 1039], [[7, 7, 7, 4, 3, 3, 2, 1, 1]])

private theorem hs5010 : b5010.2.all (fun w => decide (numericShortKey w = b5010.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5010 : (mixedCheck b5010 || distinguishes numericPairs b5010) = true := by
  rw [show mixedCheck b5010 = true from (numericMixedCheck_eq b5010).symm.trans (by decide +kernel : numericMixedCheck b5010 = true), Bool.true_or]

private theorem pass5010 : (mixedCheck b5010 || distinguishes numericPairs b5010 || distinguishes (singletonReturnSignature [10,15]) b5010) = true := by
  rw [baseline5010, Bool.true_or]

def b5011 : Bucket := ([3667, 335, 1150], [[8, 7, 3, 3, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs5011 : b5011.2.all (fun w => decide (numericShortKey w = b5011.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5011 : (mixedCheck b5011 || distinguishes numericPairs b5011) = true := by
  rw [show mixedCheck b5011 = true from (numericMixedCheck_eq b5011).symm.trans (by decide +kernel : numericMixedCheck b5011 = true), Bool.true_or]

private theorem pass5011 : (mixedCheck b5011 || distinguishes numericPairs b5011 || distinguishes (singletonReturnSignature [10,15]) b5011) = true := by
  rw [baseline5011, Bool.true_or]

def b5012 : Bucket := ([3670, 321, 1079], [[7, 7, 4, 4, 4, 3, 3, 1, 1, 1]])

private theorem hs5012 : b5012.2.all (fun w => decide (numericShortKey w = b5012.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5012 : (mixedCheck b5012 || distinguishes numericPairs b5012) = true := by
  rw [show mixedCheck b5012 = true from (numericMixedCheck_eq b5012).symm.trans (by decide +kernel : numericMixedCheck b5012 = true), Bool.true_or]

private theorem pass5012 : (mixedCheck b5012 || distinguishes numericPairs b5012 || distinguishes (singletonReturnSignature [10,15]) b5012) = true := by
  rw [baseline5012, Bool.true_or]

def b5013 : Bucket := ([3671, 320, 1069], [[6, 6, 5, 4, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs5013 : b5013.2.all (fun w => decide (numericShortKey w = b5013.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5013 : (mixedCheck b5013 || distinguishes numericPairs b5013) = true := by
  rw [show mixedCheck b5013 = true from (numericMixedCheck_eq b5013).symm.trans (by decide +kernel : numericMixedCheck b5013 = true), Bool.true_or]

private theorem pass5013 : (mixedCheck b5013 || distinguishes numericPairs b5013 || distinguishes (singletonReturnSignature [10,15]) b5013) = true := by
  rw [baseline5013, Bool.true_or]

def b5014 : Bucket := ([3671, 344, 1182], [[7, 7, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5014 : b5014.2.all (fun w => decide (numericShortKey w = b5014.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5014 : (mixedCheck b5014 || distinguishes numericPairs b5014) = true := by
  rw [show mixedCheck b5014 = true from (numericMixedCheck_eq b5014).symm.trans (by decide +kernel : numericMixedCheck b5014 = true), Bool.true_or]

private theorem pass5014 : (mixedCheck b5014 || distinguishes numericPairs b5014 || distinguishes (singletonReturnSignature [10,15]) b5014) = true := by
  rw [baseline5014, Bool.true_or]

def b5015 : Bucket := ([3671, 353, 1265], [[10, 5, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5015 : b5015.2.all (fun w => decide (numericShortKey w = b5015.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5015 : (mixedCheck b5015 || distinguishes numericPairs b5015) = true := by
  rw [show mixedCheck b5015 = true from (numericMixedCheck_eq b5015).symm.trans (by decide +kernel : numericMixedCheck b5015 = true), Bool.true_or]

private theorem pass5015 : (mixedCheck b5015 || distinguishes numericPairs b5015 || distinguishes (singletonReturnSignature [10,15]) b5015) = true := by
  rw [baseline5015, Bool.true_or]

def b5016 : Bucket := ([3672, 354, 1258], [[11, 8, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5016 : b5016.2.all (fun w => decide (numericShortKey w = b5016.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5016 : (mixedCheck b5016 || distinguishes numericPairs b5016) = true := by
  rw [show mixedCheck b5016 = true from (numericMixedCheck_eq b5016).symm.trans (by decide +kernel : numericMixedCheck b5016 = true), Bool.true_or]

private theorem pass5016 : (mixedCheck b5016 || distinguishes numericPairs b5016 || distinguishes (singletonReturnSignature [10,15]) b5016) = true := by
  rw [baseline5016, Bool.true_or]

def b5017 : Bucket := ([3673, 314, 1047], [[8, 5, 5, 5, 4, 3, 3, 1, 1]])

private theorem hs5017 : b5017.2.all (fun w => decide (numericShortKey w = b5017.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5017 : (mixedCheck b5017 || distinguishes numericPairs b5017) = true := by
  rw [show mixedCheck b5017 = true from (numericMixedCheck_eq b5017).symm.trans (by decide +kernel : numericMixedCheck b5017 = true), Bool.true_or]

private theorem pass5017 : (mixedCheck b5017 || distinguishes numericPairs b5017 || distinguishes (singletonReturnSignature [10,15]) b5017) = true := by
  rw [baseline5017, Bool.true_or]

def b5018 : Bucket := ([3674, 333, 1133], [[7, 7, 6, 5, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs5018 : b5018.2.all (fun w => decide (numericShortKey w = b5018.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5018 : (mixedCheck b5018 || distinguishes numericPairs b5018) = true := by
  rw [show mixedCheck b5018 = true from (numericMixedCheck_eq b5018).symm.trans (by decide +kernel : numericMixedCheck b5018 = true), Bool.true_or]

private theorem pass5018 : (mixedCheck b5018 || distinguishes numericPairs b5018 || distinguishes (singletonReturnSignature [10,15]) b5018) = true := by
  rw [baseline5018, Bool.true_or]

def b5019 : Bucket := ([3674, 338, 1185], [[8, 7, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs5019 : b5019.2.all (fun w => decide (numericShortKey w = b5019.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5019 : (mixedCheck b5019 || distinguishes numericPairs b5019) = true := by
  rw [show mixedCheck b5019 = true from (numericMixedCheck_eq b5019).symm.trans (by decide +kernel : numericMixedCheck b5019 = true), Bool.true_or]

private theorem pass5019 : (mixedCheck b5019 || distinguishes numericPairs b5019 || distinguishes (singletonReturnSignature [10,15]) b5019) = true := by
  rw [baseline5019, Bool.true_or]

def b5020 : Bucket := ([3674, 346, 1215], [[11, 5, 4, 2, 2, 2, 2, 2, 2, 2, 1], [11, 10, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs5020 : b5020.2.all (fun w => decide (numericShortKey w = b5020.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5020 : (mixedCheck b5020 || distinguishes numericPairs b5020) = true := by
  rw [show mixedCheck b5020 = true from (numericMixedCheck_eq b5020).symm.trans (by decide +kernel : numericMixedCheck b5020 = true), Bool.true_or]

private theorem pass5020 : (mixedCheck b5020 || distinguishes numericPairs b5020 || distinguishes (singletonReturnSignature [10,15]) b5020) = true := by
  rw [baseline5020, Bool.true_or]

def b5021 : Bucket := ([3674, 360, 1290], [[12, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5021 : b5021.2.all (fun w => decide (numericShortKey w = b5021.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5021 : (mixedCheck b5021 || distinguishes numericPairs b5021) = true := by
  rw [show mixedCheck b5021 = true from (numericMixedCheck_eq b5021).symm.trans (by decide +kernel : numericMixedCheck b5021 = true), Bool.true_or]

private theorem pass5021 : (mixedCheck b5021 || distinguishes numericPairs b5021 || distinguishes (singletonReturnSignature [10,15]) b5021) = true := by
  rw [baseline5021, Bool.true_or]

def b5022 : Bucket := ([3674, 361, 1313], [[13, 5, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], [13, 5, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5022 : b5022.2.all (fun w => decide (numericShortKey w = b5022.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5022 : (mixedCheck b5022 || distinguishes numericPairs b5022) = true := by
  rw [show mixedCheck b5022 = true from (numericMixedCheck_eq b5022).symm.trans (by decide +kernel : numericMixedCheck b5022 = true), Bool.true_or]

private theorem pass5022 : (mixedCheck b5022 || distinguishes numericPairs b5022 || distinguishes (singletonReturnSignature [10,15]) b5022) = true := by
  rw [baseline5022, Bool.true_or]

def b5023 : Bucket := ([3675, 330, 1125], [[6, 5, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs5023 : b5023.2.all (fun w => decide (numericShortKey w = b5023.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5023 : (mixedCheck b5023 || distinguishes numericPairs b5023) = true := by
  rw [show mixedCheck b5023 = true from (numericMixedCheck_eq b5023).symm.trans (by decide +kernel : numericMixedCheck b5023 = true), Bool.true_or]

private theorem pass5023 : (mixedCheck b5023 || distinguishes numericPairs b5023 || distinguishes (singletonReturnSignature [10,15]) b5023) = true := by
  rw [baseline5023, Bool.true_or]

def b5024 : Bucket := ([3675, 332, 1159], [[7, 5, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs5024 : b5024.2.all (fun w => decide (numericShortKey w = b5024.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5024 : (mixedCheck b5024 || distinguishes numericPairs b5024) = true := by
  rw [show mixedCheck b5024 = true from (numericMixedCheck_eq b5024).symm.trans (by decide +kernel : numericMixedCheck b5024 = true), Bool.true_or]

private theorem pass5024 : (mixedCheck b5024 || distinguishes numericPairs b5024 || distinguishes (singletonReturnSignature [10,15]) b5024) = true := by
  rw [baseline5024, Bool.true_or]

def b5025 : Bucket := ([3675, 336, 1186], [[8, 4, 4, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs5025 : b5025.2.all (fun w => decide (numericShortKey w = b5025.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5025 : (mixedCheck b5025 || distinguishes numericPairs b5025) = true := by
  rw [show mixedCheck b5025 = true from (numericMixedCheck_eq b5025).symm.trans (by decide +kernel : numericMixedCheck b5025 = true), Bool.true_or]

private theorem pass5025 : (mixedCheck b5025 || distinguishes numericPairs b5025 || distinguishes (singletonReturnSignature [10,15]) b5025) = true := by
  rw [baseline5025, Bool.true_or]

def b5026 : Bucket := ([3675, 342, 1189], [[8, 6, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5026 : b5026.2.all (fun w => decide (numericShortKey w = b5026.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5026 : (mixedCheck b5026 || distinguishes numericPairs b5026) = true := by
  rw [show mixedCheck b5026 = true from (numericMixedCheck_eq b5026).symm.trans (by decide +kernel : numericMixedCheck b5026 = true), Bool.true_or]

private theorem pass5026 : (mixedCheck b5026 || distinguishes numericPairs b5026 || distinguishes (singletonReturnSignature [10,15]) b5026) = true := by
  rw [baseline5026, Bool.true_or]

def b5027 : Bucket := ([3675, 348, 1251], [[10, 4, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs5027 : b5027.2.all (fun w => decide (numericShortKey w = b5027.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5027 : (mixedCheck b5027 || distinguishes numericPairs b5027) = true := by
  rw [show mixedCheck b5027 = true from (numericMixedCheck_eq b5027).symm.trans (by decide +kernel : numericMixedCheck b5027 = true), Bool.true_or]

private theorem pass5027 : (mixedCheck b5027 || distinguishes numericPairs b5027 || distinguishes (singletonReturnSignature [10,15]) b5027) = true := by
  rw [baseline5027, Bool.true_or]

def b5028 : Bucket := ([3675, 349, 1269], [[10, 4, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5028 : b5028.2.all (fun w => decide (numericShortKey w = b5028.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5028 : (mixedCheck b5028 || distinguishes numericPairs b5028) = true := by
  rw [show mixedCheck b5028 = true from (numericMixedCheck_eq b5028).symm.trans (by decide +kernel : numericMixedCheck b5028 = true), Bool.true_or]

private theorem pass5028 : (mixedCheck b5028 || distinguishes numericPairs b5028 || distinguishes (singletonReturnSignature [10,15]) b5028) = true := by
  rw [baseline5028, Bool.true_or]

def b5029 : Bucket := ([3676, 341, 1147], [[7, 6, 6, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5029 : b5029.2.all (fun w => decide (numericShortKey w = b5029.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5029 : (mixedCheck b5029 || distinguishes numericPairs b5029) = true := by
  rw [show mixedCheck b5029 = true from (numericMixedCheck_eq b5029).symm.trans (by decide +kernel : numericMixedCheck b5029 = true), Bool.true_or]

private theorem pass5029 : (mixedCheck b5029 || distinguishes numericPairs b5029 || distinguishes (singletonReturnSignature [10,15]) b5029) = true := by
  rw [baseline5029, Bool.true_or]

def b5030 : Bucket := ([3676, 348, 1244], [[9, 5, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5030 : b5030.2.all (fun w => decide (numericShortKey w = b5030.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5030 : (mixedCheck b5030 || distinguishes numericPairs b5030) = true := by
  rw [show mixedCheck b5030 = true from (numericMixedCheck_eq b5030).symm.trans (by decide +kernel : numericMixedCheck b5030 = true), Bool.true_or]

private theorem pass5030 : (mixedCheck b5030 || distinguishes numericPairs b5030 || distinguishes (singletonReturnSignature [10,15]) b5030) = true := by
  rw [baseline5030, Bool.true_or]

def b5031 : Bucket := ([3676, 358, 1270], [[11, 7, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5031 : b5031.2.all (fun w => decide (numericShortKey w = b5031.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5031 : (mixedCheck b5031 || distinguishes numericPairs b5031) = true := by
  rw [show mixedCheck b5031 = true from (numericMixedCheck_eq b5031).symm.trans (by decide +kernel : numericMixedCheck b5031 = true), Bool.true_or]

private theorem pass5031 : (mixedCheck b5031 || distinguishes numericPairs b5031 || distinguishes (singletonReturnSignature [10,15]) b5031) = true := by
  rw [baseline5031, Bool.true_or]

def b5032 : Bucket := ([3677, 343, 1229], [[9, 4, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs5032 : b5032.2.all (fun w => decide (numericShortKey w = b5032.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5032 : (mixedCheck b5032 || distinguishes numericPairs b5032) = true := by
  rw [show mixedCheck b5032 = true from (numericMixedCheck_eq b5032).symm.trans (by decide +kernel : numericMixedCheck b5032 = true), Bool.true_or]

private theorem pass5032 : (mixedCheck b5032 || distinguishes numericPairs b5032 || distinguishes (singletonReturnSignature [10,15]) b5032) = true := by
  rw [baseline5032, Bool.true_or]

def b5033 : Bucket := ([3677, 349, 1221], [[8, 8, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5033 : b5033.2.all (fun w => decide (numericShortKey w = b5033.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5033 : (mixedCheck b5033 || distinguishes numericPairs b5033) = true := by
  rw [show mixedCheck b5033 = true from (numericMixedCheck_eq b5033).symm.trans (by decide +kernel : numericMixedCheck b5033 = true), Bool.true_or]

private theorem pass5033 : (mixedCheck b5033 || distinguishes numericPairs b5033 || distinguishes (singletonReturnSignature [10,15]) b5033) = true := by
  rw [baseline5033, Bool.true_or]

def b5034 : Bucket := ([3678, 315, 1061], [[8, 5, 4, 4, 4, 4, 3, 1, 1, 1]])

private theorem hs5034 : b5034.2.all (fun w => decide (numericShortKey w = b5034.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5034 : (mixedCheck b5034 || distinguishes numericPairs b5034) = true := by
  rw [show mixedCheck b5034 = true from (numericMixedCheck_eq b5034).symm.trans (by decide +kernel : numericMixedCheck b5034 = true), Bool.true_or]

private theorem pass5034 : (mixedCheck b5034 || distinguishes numericPairs b5034 || distinguishes (singletonReturnSignature [10,15]) b5034) = true := by
  rw [baseline5034, Bool.true_or]

def b5035 : Bucket := ([3678, 330, 1112], [[7, 7, 7, 4, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs5035 : b5035.2.all (fun w => decide (numericShortKey w = b5035.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5035 : (mixedCheck b5035 || distinguishes numericPairs b5035) = true := by
  rw [show mixedCheck b5035 = true from (numericMixedCheck_eq b5035).symm.trans (by decide +kernel : numericMixedCheck b5035 = true), Bool.true_or]

private theorem pass5035 : (mixedCheck b5035 || distinguishes numericPairs b5035 || distinguishes (singletonReturnSignature [10,15]) b5035) = true := by
  rw [baseline5035, Bool.true_or]

def b5036 : Bucket := ([3678, 338, 1166], [[8, 7, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs5036 : b5036.2.all (fun w => decide (numericShortKey w = b5036.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5036 : (mixedCheck b5036 || distinguishes numericPairs b5036) = true := by
  rw [show mixedCheck b5036 = true from (numericMixedCheck_eq b5036).symm.trans (by decide +kernel : numericMixedCheck b5036 = true), Bool.true_or]

private theorem pass5036 : (mixedCheck b5036 || distinguishes numericPairs b5036 || distinguishes (singletonReturnSignature [10,15]) b5036) = true := by
  rw [baseline5036, Bool.true_or]

def b5037 : Bucket := ([3678, 345, 1214], [[10, 6, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs5037 : b5037.2.all (fun w => decide (numericShortKey w = b5037.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5037 : (mixedCheck b5037 || distinguishes numericPairs b5037) = true := by
  rw [show mixedCheck b5037 = true from (numericMixedCheck_eq b5037).symm.trans (by decide +kernel : numericMixedCheck b5037 = true), Bool.true_or]

private theorem pass5037 : (mixedCheck b5037 || distinguishes numericPairs b5037 || distinguishes (singletonReturnSignature [10,15]) b5037) = true := by
  rw [baseline5037, Bool.true_or]

def b5038 : Bucket := ([3678, 356, 1286], [[11, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5038 : b5038.2.all (fun w => decide (numericShortKey w = b5038.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5038 : (mixedCheck b5038 || distinguishes numericPairs b5038) = true := by
  rw [show mixedCheck b5038 = true from (numericMixedCheck_eq b5038).symm.trans (by decide +kernel : numericMixedCheck b5038 = true), Bool.true_or]

private theorem pass5038 : (mixedCheck b5038 || distinguishes numericPairs b5038 || distinguishes (singletonReturnSignature [10,15]) b5038) = true := by
  rw [baseline5038, Bool.true_or]

def b5039 : Bucket := ([3680, 323, 1060], [[7, 7, 6, 4, 3, 2, 2, 2, 2]])

private theorem hs5039 : b5039.2.all (fun w => decide (numericShortKey w = b5039.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5039 : (mixedCheck b5039 || distinguishes numericPairs b5039) = true := by
  rw [show mixedCheck b5039 = true from (numericMixedCheck_eq b5039).symm.trans (by decide +kernel : numericMixedCheck b5039 = true), Bool.true_or]

private theorem pass5039 : (mixedCheck b5039 || distinguishes numericPairs b5039 || distinguishes (singletonReturnSignature [10,15]) b5039) = true := by
  rw [baseline5039, Bool.true_or]

def b5040 : Bucket := ([3680, 349, 1218], [[9, 5, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5040 : b5040.2.all (fun w => decide (numericShortKey w = b5040.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5040 : (mixedCheck b5040 || distinguishes numericPairs b5040) = true := by
  rw [show mixedCheck b5040 = true from (numericMixedCheck_eq b5040).symm.trans (by decide +kernel : numericMixedCheck b5040 = true), Bool.true_or]

private theorem pass5040 : (mixedCheck b5040 || distinguishes numericPairs b5040 || distinguishes (singletonReturnSignature [10,15]) b5040) = true := by
  rw [baseline5040, Bool.true_or]

def b5041 : Bucket := ([3680, 349, 1258], [[9, 4, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5041 : b5041.2.all (fun w => decide (numericShortKey w = b5041.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5041 : (mixedCheck b5041 || distinguishes numericPairs b5041) = true := by
  rw [show mixedCheck b5041 = true from (numericMixedCheck_eq b5041).symm.trans (by decide +kernel : numericMixedCheck b5041 = true), Bool.true_or]

private theorem pass5041 : (mixedCheck b5041 || distinguishes numericPairs b5041 || distinguishes (singletonReturnSignature [10,15]) b5041) = true := by
  rw [baseline5041, Bool.true_or]

def b5042 : Bucket := ([3680, 357, 1303], [[11, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5042 : b5042.2.all (fun w => decide (numericShortKey w = b5042.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5042 : (mixedCheck b5042 || distinguishes numericPairs b5042) = true := by
  rw [show mixedCheck b5042 = true from (numericMixedCheck_eq b5042).symm.trans (by decide +kernel : numericMixedCheck b5042 = true), Bool.true_or]

private theorem pass5042 : (mixedCheck b5042 || distinguishes numericPairs b5042 || distinguishes (singletonReturnSignature [10,15]) b5042) = true := by
  rw [baseline5042, Bool.true_or]

def b5043 : Bucket := ([3680, 359, 1311], [[12, 6, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5043 : b5043.2.all (fun w => decide (numericShortKey w = b5043.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5043 : (mixedCheck b5043 || distinguishes numericPairs b5043) = true := by
  rw [show mixedCheck b5043 = true from (numericMixedCheck_eq b5043).symm.trans (by decide +kernel : numericMixedCheck b5043 = true), Bool.true_or]

private theorem pass5043 : (mixedCheck b5043 || distinguishes numericPairs b5043 || distinguishes (singletonReturnSignature [10,15]) b5043) = true := by
  rw [baseline5043, Bool.true_or]

def b5044 : Bucket := ([3681, 340, 1159], [[7, 5, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5044 : b5044.2.all (fun w => decide (numericShortKey w = b5044.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5044 : (mixedCheck b5044 || distinguishes numericPairs b5044) = true := by
  rw [show mixedCheck b5044 = true from (numericMixedCheck_eq b5044).symm.trans (by decide +kernel : numericMixedCheck b5044 = true), Bool.true_or]

private theorem pass5044 : (mixedCheck b5044 || distinguishes numericPairs b5044 || distinguishes (singletonReturnSignature [10,15]) b5044) = true := by
  rw [baseline5044, Bool.true_or]

def b5045 : Bucket := ([3681, 342, 1189], [[10, 10, 5, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs5045 : b5045.2.all (fun w => decide (numericShortKey w = b5045.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5045 : (mixedCheck b5045 || distinguishes numericPairs b5045) = true := by
  rw [show mixedCheck b5045 = true from (numericMixedCheck_eq b5045).symm.trans (by decide +kernel : numericMixedCheck b5045 = true), Bool.true_or]

private theorem pass5045 : (mixedCheck b5045 || distinguishes numericPairs b5045 || distinguishes (singletonReturnSignature [10,15]) b5045) = true := by
  rw [baseline5045, Bool.true_or]

def b5046 : Bucket := ([3681, 347, 1209], [[10, 8, 3, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs5046 : b5046.2.all (fun w => decide (numericShortKey w = b5046.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5046 : (mixedCheck b5046 || distinguishes numericPairs b5046) = true := by
  rw [show mixedCheck b5046 = true from (numericMixedCheck_eq b5046).symm.trans (by decide +kernel : numericMixedCheck b5046 = true), Bool.true_or]

private theorem pass5046 : (mixedCheck b5046 || distinguishes numericPairs b5046 || distinguishes (singletonReturnSignature [10,15]) b5046) = true := by
  rw [baseline5046, Bool.true_or]

def b5047 : Bucket := ([3682, 327, 1124], [[8, 5, 4, 4, 4, 4, 1, 1, 1, 1, 1, 1]])

private theorem hs5047 : b5047.2.all (fun w => decide (numericShortKey w = b5047.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5047 : (mixedCheck b5047 || distinguishes numericPairs b5047) = true := by
  rw [show mixedCheck b5047 = true from (numericMixedCheck_eq b5047).symm.trans (by decide +kernel : numericMixedCheck b5047 = true), Bool.true_or]

private theorem pass5047 : (mixedCheck b5047 || distinguishes numericPairs b5047 || distinguishes (singletonReturnSignature [10,15]) b5047) = true := by
  rw [baseline5047, Bool.true_or]

def b5048 : Bucket := ([3682, 335, 1173], [[7, 5, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs5048 : b5048.2.all (fun w => decide (numericShortKey w = b5048.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5048 : (mixedCheck b5048 || distinguishes numericPairs b5048) = true := by
  rw [show mixedCheck b5048 = true from (numericMixedCheck_eq b5048).symm.trans (by decide +kernel : numericMixedCheck b5048 = true), Bool.true_or]

private theorem pass5048 : (mixedCheck b5048 || distinguishes numericPairs b5048 || distinguishes (singletonReturnSignature [10,15]) b5048) = true := by
  rw [baseline5048, Bool.true_or]

def b5049 : Bucket := ([3682, 352, 1240], [[9, 8, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5049 : b5049.2.all (fun w => decide (numericShortKey w = b5049.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5049 : (mixedCheck b5049 || distinguishes numericPairs b5049) = true := by
  rw [show mixedCheck b5049 = true from (numericMixedCheck_eq b5049).symm.trans (by decide +kernel : numericMixedCheck b5049 = true), Bool.true_or]

private theorem pass5049 : (mixedCheck b5049 || distinguishes numericPairs b5049 || distinguishes (singletonReturnSignature [10,15]) b5049) = true := by
  rw [baseline5049, Bool.true_or]

def b5050 : Bucket := ([3683, 332, 1135], [[6, 6, 5, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs5050 : b5050.2.all (fun w => decide (numericShortKey w = b5050.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5050 : (mixedCheck b5050 || distinguishes numericPairs b5050) = true := by
  rw [show mixedCheck b5050 = true from (numericMixedCheck_eq b5050).symm.trans (by decide +kernel : numericMixedCheck b5050 = true), Bool.true_or]

private theorem pass5050 : (mixedCheck b5050 || distinguishes numericPairs b5050 || distinguishes (singletonReturnSignature [10,15]) b5050) = true := by
  rw [baseline5050, Bool.true_or]

def b5051 : Bucket := ([3684, 315, 1034], [[8, 6, 5, 5, 3, 3, 3, 2], [8, 8, 7, 4, 4, 2, 1, 1]])

private theorem hs5051 : b5051.2.all (fun w => decide (numericShortKey w = b5051.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5051 : (mixedCheck b5051 || distinguishes numericPairs b5051) = true := by
  rw [show mixedCheck b5051 = true from (numericMixedCheck_eq b5051).symm.trans (by decide +kernel : numericMixedCheck b5051 = true), Bool.true_or]

private theorem pass5051 : (mixedCheck b5051 || distinguishes numericPairs b5051 || distinguishes (singletonReturnSignature [10,15]) b5051) = true := by
  rw [baseline5051, Bool.true_or]

def b5052 : Bucket := ([3685, 323, 1072], [[7, 6, 4, 3, 3, 2, 2, 2, 2, 2, 2]])

private theorem hs5052 : b5052.2.all (fun w => decide (numericShortKey w = b5052.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5052 : (mixedCheck b5052 || distinguishes numericPairs b5052) = true := by
  rw [show mixedCheck b5052 = true from (numericMixedCheck_eq b5052).symm.trans (by decide +kernel : numericMixedCheck b5052 = true), Bool.true_or]

private theorem pass5052 : (mixedCheck b5052 || distinguishes numericPairs b5052 || distinguishes (singletonReturnSignature [10,15]) b5052) = true := by
  rw [baseline5052, Bool.true_or]

def b5053 : Bucket := ([3685, 357, 1277], [[12, 8, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5053 : b5053.2.all (fun w => decide (numericShortKey w = b5053.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5053 : (mixedCheck b5053 || distinguishes numericPairs b5053) = true := by
  rw [show mixedCheck b5053 = true from (numericMixedCheck_eq b5053).symm.trans (by decide +kernel : numericMixedCheck b5053 = true), Bool.true_or]

private theorem pass5053 : (mixedCheck b5053 || distinguishes numericPairs b5053 || distinguishes (singletonReturnSignature [10,15]) b5053) = true := by
  rw [baseline5053, Bool.true_or]

def b5054 : Bucket := ([3687, 313, 1029], [[7, 7, 5, 4, 4, 4, 2, 1, 1]])

private theorem hs5054 : b5054.2.all (fun w => decide (numericShortKey w = b5054.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5054 : (mixedCheck b5054 || distinguishes numericPairs b5054) = true := by
  rw [show mixedCheck b5054 = true from (numericMixedCheck_eq b5054).symm.trans (by decide +kernel : numericMixedCheck b5054 = true), Bool.true_or]

private theorem pass5054 : (mixedCheck b5054 || distinguishes numericPairs b5054 || distinguishes (singletonReturnSignature [10,15]) b5054) = true := by
  rw [baseline5054, Bool.true_or]

def b5055 : Bucket := ([3687, 321, 1072], [[7, 5, 4, 4, 4, 2, 2, 2, 2, 2, 1]])

private theorem hs5055 : b5055.2.all (fun w => decide (numericShortKey w = b5055.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5055 : (mixedCheck b5055 || distinguishes numericPairs b5055) = true := by
  rw [show mixedCheck b5055 = true from (numericMixedCheck_eq b5055).symm.trans (by decide +kernel : numericMixedCheck b5055 = true), Bool.true_or]

private theorem pass5055 : (mixedCheck b5055 || distinguishes numericPairs b5055 || distinguishes (singletonReturnSignature [10,15]) b5055) = true := by
  rw [baseline5055, Bool.true_or]

def b5056 : Bucket := ([3687, 339, 1177], [[8, 8, 3, 3, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs5056 : b5056.2.all (fun w => decide (numericShortKey w = b5056.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5056 : (mixedCheck b5056 || distinguishes numericPairs b5056) = true := by
  rw [show mixedCheck b5056 = true from (numericMixedCheck_eq b5056).symm.trans (by decide +kernel : numericMixedCheck b5056 = true), Bool.true_or]

private theorem pass5056 : (mixedCheck b5056 || distinguishes numericPairs b5056 || distinguishes (singletonReturnSignature [10,15]) b5056) = true := by
  rw [baseline5056, Bool.true_or]

def b5057 : Bucket := ([3688, 346, 1212], [[8, 6, 6, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5057 : b5057.2.all (fun w => decide (numericShortKey w = b5057.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5057 : (mixedCheck b5057 || distinguishes numericPairs b5057) = true := by
  rw [show mixedCheck b5057 = true from (numericMixedCheck_eq b5057).symm.trans (by decide +kernel : numericMixedCheck b5057 = true), Bool.true_or]

private theorem pass5057 : (mixedCheck b5057 || distinguishes numericPairs b5057 || distinguishes (singletonReturnSignature [10,15]) b5057) = true := by
  rw [baseline5057, Bool.true_or]

def b5058 : Bucket := ([3688, 347, 1208], [[9, 8, 6, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5058 : b5058.2.all (fun w => decide (numericShortKey w = b5058.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5058 : (mixedCheck b5058 || distinguishes numericPairs b5058) = true := by
  rw [show mixedCheck b5058 = true from (numericMixedCheck_eq b5058).symm.trans (by decide +kernel : numericMixedCheck b5058 = true), Bool.true_or]

private theorem pass5058 : (mixedCheck b5058 || distinguishes numericPairs b5058 || distinguishes (singletonReturnSignature [10,15]) b5058) = true := by
  rw [baseline5058, Bool.true_or]

def b5059 : Bucket := ([3689, 317, 1063], [[8, 5, 4, 3, 3, 3, 3, 3, 2, 1]])

private theorem hs5059 : b5059.2.all (fun w => decide (numericShortKey w = b5059.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5059 : (mixedCheck b5059 || distinguishes numericPairs b5059) = true := by
  rw [show mixedCheck b5059 = true from (numericMixedCheck_eq b5059).symm.trans (by decide +kernel : numericMixedCheck b5059 = true), Bool.true_or]

private theorem pass5059 : (mixedCheck b5059 || distinguishes numericPairs b5059 || distinguishes (singletonReturnSignature [10,15]) b5059) = true := by
  rw [baseline5059, Bool.true_or]

def b5060 : Bucket := ([3689, 333, 1145], [[6, 6, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs5060 : b5060.2.all (fun w => decide (numericShortKey w = b5060.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5060 : (mixedCheck b5060 || distinguishes numericPairs b5060) = true := by
  rw [show mixedCheck b5060 = true from (numericMixedCheck_eq b5060).symm.trans (by decide +kernel : numericMixedCheck b5060 = true), Bool.true_or]

private theorem pass5060 : (mixedCheck b5060 || distinguishes numericPairs b5060 || distinguishes (singletonReturnSignature [10,15]) b5060) = true := by
  rw [baseline5060, Bool.true_or]

def b5061 : Bucket := ([3689, 339, 1142], [[8, 7, 7, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5061 : b5061.2.all (fun w => decide (numericShortKey w = b5061.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5061 : (mixedCheck b5061 || distinguishes numericPairs b5061) = true := by
  rw [show mixedCheck b5061 = true from (numericMixedCheck_eq b5061).symm.trans (by decide +kernel : numericMixedCheck b5061 = true), Bool.true_or]

private theorem pass5061 : (mixedCheck b5061 || distinguishes numericPairs b5061 || distinguishes (singletonReturnSignature [10,15]) b5061) = true := by
  rw [baseline5061, Bool.true_or]

def b5062 : Bucket := ([3689, 352, 1273], [[11, 4, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs5062 : b5062.2.all (fun w => decide (numericShortKey w = b5062.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5062 : (mixedCheck b5062 || distinguishes numericPairs b5062) = true := by
  rw [show mixedCheck b5062 = true from (numericMixedCheck_eq b5062).symm.trans (by decide +kernel : numericMixedCheck b5062 = true), Bool.true_or]

private theorem pass5062 : (mixedCheck b5062 || distinguishes numericPairs b5062 || distinguishes (singletonReturnSignature [10,15]) b5062) = true := by
  rw [baseline5062, Bool.true_or]

def b5063 : Bucket := ([3690, 337, 1202], [[9, 4, 4, 4, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs5063 : b5063.2.all (fun w => decide (numericShortKey w = b5063.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5063 : (mixedCheck b5063 || distinguishes numericPairs b5063) = true := by
  rw [show mixedCheck b5063 = true from (numericMixedCheck_eq b5063).symm.trans (by decide +kernel : numericMixedCheck b5063 = true), Bool.true_or]

private theorem pass5063 : (mixedCheck b5063 || distinguishes numericPairs b5063 || distinguishes (singletonReturnSignature [10,15]) b5063) = true := by
  rw [baseline5063, Bool.true_or]

def b5064 : Bucket := ([3690, 340, 1214], [[9, 4, 4, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs5064 : b5064.2.all (fun w => decide (numericShortKey w = b5064.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5064 : (mixedCheck b5064 || distinguishes numericPairs b5064) = true := by
  rw [show mixedCheck b5064 = true from (numericMixedCheck_eq b5064).symm.trans (by decide +kernel : numericMixedCheck b5064 = true), Bool.true_or]

private theorem pass5064 : (mixedCheck b5064 || distinguishes numericPairs b5064 || distinguishes (singletonReturnSignature [10,15]) b5064) = true := by
  rw [baseline5064, Bool.true_or]

def b5065 : Bucket := ([3691, 329, 1126], [[6, 6, 4, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs5065 : b5065.2.all (fun w => decide (numericShortKey w = b5065.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5065 : (mixedCheck b5065 || distinguishes numericPairs b5065) = true := by
  rw [show mixedCheck b5065 = true from (numericMixedCheck_eq b5065).symm.trans (by decide +kernel : numericMixedCheck b5065 = true), Bool.true_or]

private theorem pass5065 : (mixedCheck b5065 || distinguishes numericPairs b5065 || distinguishes (singletonReturnSignature [10,15]) b5065) = true := by
  rw [baseline5065, Bool.true_or]

def b5066 : Bucket := ([3691, 349, 1214], [[9, 7, 6, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5066 : b5066.2.all (fun w => decide (numericShortKey w = b5066.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5066 : (mixedCheck b5066 || distinguishes numericPairs b5066) = true := by
  rw [show mixedCheck b5066 = true from (numericMixedCheck_eq b5066).symm.trans (by decide +kernel : numericMixedCheck b5066 = true), Bool.true_or]

private theorem pass5066 : (mixedCheck b5066 || distinguishes numericPairs b5066 || distinguishes (singletonReturnSignature [10,15]) b5066) = true := by
  rw [baseline5066, Bool.true_or]

def b5067 : Bucket := ([3694, 310, 1012], [[8, 6, 6, 4, 4, 4, 2, 1], [8, 7, 6, 6, 3, 3, 1, 1]])

private theorem hs5067 : b5067.2.all (fun w => decide (numericShortKey w = b5067.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5067 : (mixedCheck b5067 || distinguishes numericPairs b5067) = true := by
  rw [show mixedCheck b5067 = true from (numericMixedCheck_eq b5067).symm.trans (by decide +kernel : numericMixedCheck b5067 = true), Bool.true_or]

private theorem pass5067 : (mixedCheck b5067 || distinguishes numericPairs b5067 || distinguishes (singletonReturnSignature [10,15]) b5067) = true := by
  rw [baseline5067, Bool.true_or]

def b5068 : Bucket := ([3694, 351, 1268], [[10, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5068 : b5068.2.all (fun w => decide (numericShortKey w = b5068.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5068 : (mixedCheck b5068 || distinguishes numericPairs b5068) = true := by
  rw [show mixedCheck b5068 = true from (numericMixedCheck_eq b5068).symm.trans (by decide +kernel : numericMixedCheck b5068 = true), Bool.true_or]

private theorem pass5068 : (mixedCheck b5068 || distinguishes numericPairs b5068 || distinguishes (singletonReturnSignature [10,15]) b5068) = true := by
  rw [baseline5068, Bool.true_or]

def b5069 : Bucket := ([3694, 352, 1238], [[10, 9, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5069 : b5069.2.all (fun w => decide (numericShortKey w = b5069.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5069 : (mixedCheck b5069 || distinguishes numericPairs b5069) = true := by
  rw [show mixedCheck b5069 = true from (numericMixedCheck_eq b5069).symm.trans (by decide +kernel : numericMixedCheck b5069 = true), Bool.true_or]

private theorem pass5069 : (mixedCheck b5069 || distinguishes numericPairs b5069 || distinguishes (singletonReturnSignature [10,15]) b5069) = true := by
  rw [baseline5069, Bool.true_or]

def b5070 : Bucket := ([3695, 333, 1145], [[6, 6, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs5070 : b5070.2.all (fun w => decide (numericShortKey w = b5070.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5070 : (mixedCheck b5070 || distinguishes numericPairs b5070) = true := by
  rw [show mixedCheck b5070 = true from (numericMixedCheck_eq b5070).symm.trans (by decide +kernel : numericMixedCheck b5070 = true), Bool.true_or]

private theorem pass5070 : (mixedCheck b5070 || distinguishes numericPairs b5070 || distinguishes (singletonReturnSignature [10,15]) b5070) = true := by
  rw [baseline5070, Bool.true_or]

def b5071 : Bucket := ([3696, 312, 1025], [[8, 6, 5, 4, 4, 4, 2, 2], [8, 8, 6, 6, 3, 2, 1, 1]])

private theorem hs5071 : b5071.2.all (fun w => decide (numericShortKey w = b5071.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5071 : (mixedCheck b5071 || distinguishes numericPairs b5071) = true := by
  rw [show mixedCheck b5071 = true from (numericMixedCheck_eq b5071).symm.trans (by decide +kernel : numericMixedCheck b5071 = true), Bool.true_or]

private theorem pass5071 : (mixedCheck b5071 || distinguishes numericPairs b5071 || distinguishes (singletonReturnSignature [10,15]) b5071) = true := by
  rw [baseline5071, Bool.true_or]

def b5072 : Bucket := ([3696, 325, 1098], [[6, 6, 5, 4, 4, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs5072 : b5072.2.all (fun w => decide (numericShortKey w = b5072.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5072 : (mixedCheck b5072 || distinguishes numericPairs b5072) = true := by
  rw [show mixedCheck b5072 = true from (numericMixedCheck_eq b5072).symm.trans (by decide +kernel : numericMixedCheck b5072 = true), Bool.true_or]

private theorem pass5072 : (mixedCheck b5072 || distinguishes numericPairs b5072 || distinguishes (singletonReturnSignature [10,15]) b5072) = true := by
  rw [baseline5072, Bool.true_or]

def b5073 : Bucket := ([3696, 332, 1131], [[8, 8, 7, 4, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs5073 : b5073.2.all (fun w => decide (numericShortKey w = b5073.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5073 : (mixedCheck b5073 || distinguishes numericPairs b5073) = true := by
  rw [show mixedCheck b5073 = true from (numericMixedCheck_eq b5073).symm.trans (by decide +kernel : numericMixedCheck b5073 = true), Bool.true_or]

private theorem pass5073 : (mixedCheck b5073 || distinguishes numericPairs b5073 || distinguishes (singletonReturnSignature [10,15]) b5073) = true := by
  rw [baseline5073, Bool.true_or]

def b5074 : Bucket := ([3696, 337, 1188], [[10, 4, 4, 4, 3, 3, 2, 2, 2, 1], [10, 9, 6, 4, 1, 1, 1, 1, 1, 1]])

private theorem hs5074 : b5074.2.all (fun w => decide (numericShortKey w = b5074.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5074 : (mixedCheck b5074 || distinguishes numericPairs b5074) = true := by
  rw [show mixedCheck b5074 = true from (numericMixedCheck_eq b5074).symm.trans (by decide +kernel : numericMixedCheck b5074 = true), Bool.true_or]

private theorem pass5074 : (mixedCheck b5074 || distinguishes numericPairs b5074 || distinguishes (singletonReturnSignature [10,15]) b5074) = true := by
  rw [baseline5074, Bool.true_or]

def b5075 : Bucket := ([3696, 339, 1210], [[10, 5, 5, 5, 4, 1, 1, 1, 1, 1, 1]])

private theorem hs5075 : b5075.2.all (fun w => decide (numericShortKey w = b5075.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5075 : (mixedCheck b5075 || distinguishes numericPairs b5075) = true := by
  rw [show mixedCheck b5075 = true from (numericMixedCheck_eq b5075).symm.trans (by decide +kernel : numericMixedCheck b5075 = true), Bool.true_or]

private theorem pass5075 : (mixedCheck b5075 || distinguishes numericPairs b5075 || distinguishes (singletonReturnSignature [10,15]) b5075) = true := by
  rw [baseline5075, Bool.true_or]

def b5076 : Bucket := ([3696, 357, 1266], [[11, 8, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5076 : b5076.2.all (fun w => decide (numericShortKey w = b5076.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5076 : (mixedCheck b5076 || distinguishes numericPairs b5076) = true := by
  rw [show mixedCheck b5076 = true from (numericMixedCheck_eq b5076).symm.trans (by decide +kernel : numericMixedCheck b5076 = true), Bool.true_or]

private theorem pass5076 : (mixedCheck b5076 || distinguishes numericPairs b5076 || distinguishes (singletonReturnSignature [10,15]) b5076) = true := by
  rw [baseline5076, Bool.true_or]

def b5077 : Bucket := ([3697, 351, 1261], [[11, 4, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs5077 : b5077.2.all (fun w => decide (numericShortKey w = b5077.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5077 : (mixedCheck b5077 || distinguishes numericPairs b5077) = true := by
  rw [show mixedCheck b5077 = true from (numericMixedCheck_eq b5077).symm.trans (by decide +kernel : numericMixedCheck b5077 = true), Bool.true_or]

private theorem pass5077 : (mixedCheck b5077 || distinguishes numericPairs b5077 || distinguishes (singletonReturnSignature [10,15]) b5077) = true := by
  rw [baseline5077, Bool.true_or]

def b5078 : Bucket := ([3698, 315, 1032], [[7, 6, 6, 5, 4, 2, 2, 2, 1]])

private theorem hs5078 : b5078.2.all (fun w => decide (numericShortKey w = b5078.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5078 : (mixedCheck b5078 || distinguishes numericPairs b5078) = true := by
  rw [show mixedCheck b5078 = true from (numericMixedCheck_eq b5078).symm.trans (by decide +kernel : numericMixedCheck b5078 = true), Bool.true_or]

private theorem pass5078 : (mixedCheck b5078 || distinguishes numericPairs b5078 || distinguishes (singletonReturnSignature [10,15]) b5078) = true := by
  rw [baseline5078, Bool.true_or]

def b5079 : Bucket := ([3699, 341, 1208], [[8, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5079 : b5079.2.all (fun w => decide (numericShortKey w = b5079.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5079 : (mixedCheck b5079 || distinguishes numericPairs b5079) = true := by
  rw [show mixedCheck b5079 = true from (numericMixedCheck_eq b5079).symm.trans (by decide +kernel : numericMixedCheck b5079 = true), Bool.true_or]

private theorem pass5079 : (mixedCheck b5079 || distinguishes numericPairs b5079 || distinguishes (singletonReturnSignature [10,15]) b5079) = true := by
  rw [baseline5079, Bool.true_or]

def b5080 : Bucket := ([3699, 342, 1205], [[10, 9, 6, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5080 : b5080.2.all (fun w => decide (numericShortKey w = b5080.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5080 : (mixedCheck b5080 || distinguishes numericPairs b5080) = true := by
  rw [show mixedCheck b5080 = true from (numericMixedCheck_eq b5080).symm.trans (by decide +kernel : numericMixedCheck b5080 = true), Bool.true_or]

private theorem pass5080 : (mixedCheck b5080 || distinguishes numericPairs b5080 || distinguishes (singletonReturnSignature [10,15]) b5080) = true := by
  rw [baseline5080, Bool.true_or]

def b5081 : Bucket := ([3699, 346, 1189], [[8, 6, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5081 : b5081.2.all (fun w => decide (numericShortKey w = b5081.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5081 : (mixedCheck b5081 || distinguishes numericPairs b5081) = true := by
  rw [show mixedCheck b5081 = true from (numericMixedCheck_eq b5081).symm.trans (by decide +kernel : numericMixedCheck b5081 = true), Bool.true_or]

private theorem pass5081 : (mixedCheck b5081 || distinguishes numericPairs b5081 || distinguishes (singletonReturnSignature [10,15]) b5081) = true := by
  rw [baseline5081, Bool.true_or]

def b5082 : Bucket := ([3700, 313, 1021], [[8, 6, 6, 5, 3, 3, 3, 1], [8, 7, 7, 4, 4, 3, 1, 1]])

private theorem hs5082 : b5082.2.all (fun w => decide (numericShortKey w = b5082.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5082 : (mixedCheck b5082 || distinguishes numericPairs b5082) = true := by
  rw [show mixedCheck b5082 = true from (numericMixedCheck_eq b5082).symm.trans (by decide +kernel : numericMixedCheck b5082 = true), Bool.true_or]

private theorem pass5082 : (mixedCheck b5082 || distinguishes numericPairs b5082 || distinguishes (singletonReturnSignature [10,15]) b5082) = true := by
  rw [baseline5082, Bool.true_or]

def b5083 : Bucket := ([3700, 350, 1234], [[9, 8, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs5083 : b5083.2.all (fun w => decide (numericShortKey w = b5083.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5083 : (mixedCheck b5083 || distinguishes numericPairs b5083) = true := by
  rw [show mixedCheck b5083 = true from (numericMixedCheck_eq b5083).symm.trans (by decide +kernel : numericMixedCheck b5083 = true), Bool.true_or]

private theorem pass5083 : (mixedCheck b5083 || distinguishes numericPairs b5083 || distinguishes (singletonReturnSignature [10,15]) b5083) = true := by
  rw [baseline5083, Bool.true_or]

def b5084 : Bucket := ([3701, 337, 1160], [[9, 7, 3, 3, 3, 2, 2, 2, 2, 2]])

private theorem hs5084 : b5084.2.all (fun w => decide (numericShortKey w = b5084.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5084 : (mixedCheck b5084 || distinguishes numericPairs b5084) = true := by
  rw [show mixedCheck b5084 = true from (numericMixedCheck_eq b5084).symm.trans (by decide +kernel : numericMixedCheck b5084 = true), Bool.true_or]

private theorem pass5084 : (mixedCheck b5084 || distinguishes numericPairs b5084 || distinguishes (singletonReturnSignature [10,15]) b5084) = true := by
  rw [baseline5084, Bool.true_or]

def b5085 : Bucket := ([3701, 339, 1211], [[10, 4, 4, 4, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs5085 : b5085.2.all (fun w => decide (numericShortKey w = b5085.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5085 : (mixedCheck b5085 || distinguishes numericPairs b5085) = true := by
  rw [show mixedCheck b5085 = true from (numericMixedCheck_eq b5085).symm.trans (by decide +kernel : numericMixedCheck b5085 = true), Bool.true_or]

private theorem pass5085 : (mixedCheck b5085 || distinguishes numericPairs b5085 || distinguishes (singletonReturnSignature [10,15]) b5085) = true := by
  rw [baseline5085, Bool.true_or]

def b5086 : Bucket := ([3701, 340, 1210], [[9, 4, 4, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs5086 : b5086.2.all (fun w => decide (numericShortKey w = b5086.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5086 : (mixedCheck b5086 || distinguishes numericPairs b5086) = true := by
  rw [show mixedCheck b5086 = true from (numericMixedCheck_eq b5086).symm.trans (by decide +kernel : numericMixedCheck b5086 = true), Bool.true_or]

private theorem pass5086 : (mixedCheck b5086 || distinguishes numericPairs b5086 || distinguishes (singletonReturnSignature [10,15]) b5086) = true := by
  rw [baseline5086, Bool.true_or]

def b5087 : Bucket := ([3701, 343, 1219], [[10, 4, 4, 3, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs5087 : b5087.2.all (fun w => decide (numericShortKey w = b5087.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5087 : (mixedCheck b5087 || distinguishes numericPairs b5087) = true := by
  rw [show mixedCheck b5087 = true from (numericMixedCheck_eq b5087).symm.trans (by decide +kernel : numericMixedCheck b5087 = true), Bool.true_or]

private theorem pass5087 : (mixedCheck b5087 || distinguishes numericPairs b5087 || distinguishes (singletonReturnSignature [10,15]) b5087) = true := by
  rw [baseline5087, Bool.true_or]

def b5088 : Bucket := ([3702, 321, 1073], [[6, 5, 5, 4, 4, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs5088 : b5088.2.all (fun w => decide (numericShortKey w = b5088.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5088 : (mixedCheck b5088 || distinguishes numericPairs b5088) = true := by
  rw [show mixedCheck b5088 = true from (numericMixedCheck_eq b5088).symm.trans (by decide +kernel : numericMixedCheck b5088 = true), Bool.true_or]

private theorem pass5088 : (mixedCheck b5088 || distinguishes numericPairs b5088 || distinguishes (singletonReturnSignature [10,15]) b5088) = true := by
  rw [baseline5088, Bool.true_or]

def b5089 : Bucket := ([3702, 342, 1165], [[7, 7, 6, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5089 : b5089.2.all (fun w => decide (numericShortKey w = b5089.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5089 : (mixedCheck b5089 || distinguishes numericPairs b5089) = true := by
  rw [show mixedCheck b5089 = true from (numericMixedCheck_eq b5089).symm.trans (by decide +kernel : numericMixedCheck b5089 = true), Bool.true_or]

private theorem pass5089 : (mixedCheck b5089 || distinguishes numericPairs b5089 || distinguishes (singletonReturnSignature [10,15]) b5089) = true := by
  rw [baseline5089, Bool.true_or]

def b5090 : Bucket := ([3703, 343, 1214], [[8, 4, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5090 : b5090.2.all (fun w => decide (numericShortKey w = b5090.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5090 : (mixedCheck b5090 || distinguishes numericPairs b5090) = true := by
  rw [show mixedCheck b5090 = true from (numericMixedCheck_eq b5090).symm.trans (by decide +kernel : numericMixedCheck b5090 = true), Bool.true_or]

private theorem pass5090 : (mixedCheck b5090 || distinguishes numericPairs b5090 || distinguishes (singletonReturnSignature [10,15]) b5090) = true := by
  rw [baseline5090, Bool.true_or]

def b5091 : Bucket := ([3703, 360, 1294], [[12, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5091 : b5091.2.all (fun w => decide (numericShortKey w = b5091.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5091 : (mixedCheck b5091 || distinguishes numericPairs b5091) = true := by
  rw [show mixedCheck b5091 = true from (numericMixedCheck_eq b5091).symm.trans (by decide +kernel : numericMixedCheck b5091 = true), Bool.true_or]

private theorem pass5091 : (mixedCheck b5091 || distinguishes numericPairs b5091 || distinguishes (singletonReturnSignature [10,15]) b5091) = true := by
  rw [baseline5091, Bool.true_or]

def b5092 : Bucket := ([3704, 321, 1085], [[8, 7, 6, 6, 3, 1, 1, 1, 1, 1]])

private theorem hs5092 : b5092.2.all (fun w => decide (numericShortKey w = b5092.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5092 : (mixedCheck b5092 || distinguishes numericPairs b5092) = true := by
  rw [show mixedCheck b5092 = true from (numericMixedCheck_eq b5092).symm.trans (by decide +kernel : numericMixedCheck b5092 = true), Bool.true_or]

private theorem pass5092 : (mixedCheck b5092 || distinguishes numericPairs b5092 || distinguishes (singletonReturnSignature [10,15]) b5092) = true := by
  rw [baseline5092, Bool.true_or]

def b5093 : Bucket := ([3704, 331, 1163], [[8, 4, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs5093 : b5093.2.all (fun w => decide (numericShortKey w = b5093.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5093 : (mixedCheck b5093 || distinguishes numericPairs b5093) = true := by
  rw [show mixedCheck b5093 = true from (numericMixedCheck_eq b5093).symm.trans (by decide +kernel : numericMixedCheck b5093 = true), Bool.true_or]

private theorem pass5093 : (mixedCheck b5093 || distinguishes numericPairs b5093 || distinguishes (singletonReturnSignature [10,15]) b5093) = true := by
  rw [baseline5093, Bool.true_or]

def b5094 : Bucket := ([3705, 339, 1188], [[8, 6, 4, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs5094 : b5094.2.all (fun w => decide (numericShortKey w = b5094.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5094 : (mixedCheck b5094 || distinguishes numericPairs b5094) = true := by
  rw [show mixedCheck b5094 = true from (numericMixedCheck_eq b5094).symm.trans (by decide +kernel : numericMixedCheck b5094 = true), Bool.true_or]

private theorem pass5094 : (mixedCheck b5094 || distinguishes numericPairs b5094 || distinguishes (singletonReturnSignature [10,15]) b5094) = true := by
  rw [baseline5094, Bool.true_or]

def b5095 : Bucket := ([3705, 347, 1217], [[8, 8, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs5095 : b5095.2.all (fun w => decide (numericShortKey w = b5095.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5095 : (mixedCheck b5095 || distinguishes numericPairs b5095) = true := by
  rw [show mixedCheck b5095 = true from (numericMixedCheck_eq b5095).symm.trans (by decide +kernel : numericMixedCheck b5095 = true), Bool.true_or]

private theorem pass5095 : (mixedCheck b5095 || distinguishes numericPairs b5095 || distinguishes (singletonReturnSignature [10,15]) b5095) = true := by
  rw [baseline5095, Bool.true_or]

def b5096 : Bucket := ([3705, 348, 1210], [[8, 8, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5096 : b5096.2.all (fun w => decide (numericShortKey w = b5096.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5096 : (mixedCheck b5096 || distinguishes numericPairs b5096) = true := by
  rw [show mixedCheck b5096 = true from (numericMixedCheck_eq b5096).symm.trans (by decide +kernel : numericMixedCheck b5096 = true), Bool.true_or]

private theorem pass5096 : (mixedCheck b5096 || distinguishes numericPairs b5096 || distinguishes (singletonReturnSignature [10,15]) b5096) = true := by
  rw [baseline5096, Bool.true_or]

def b5097 : Bucket := ([3706, 307, 1002], [[8, 6, 5, 5, 5, 3, 2, 1], [8, 7, 6, 5, 5, 2, 1, 1]])

private theorem hs5097 : b5097.2.all (fun w => decide (numericShortKey w = b5097.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5097 : (mixedCheck b5097 || distinguishes numericPairs b5097) = true := by
  rw [show mixedCheck b5097 = true from (numericMixedCheck_eq b5097).symm.trans (by decide +kernel : numericMixedCheck b5097 = true), Bool.true_or]

private theorem pass5097 : (mixedCheck b5097 || distinguishes numericPairs b5097 || distinguishes (singletonReturnSignature [10,15]) b5097) = true := by
  rw [baseline5097, Bool.true_or]

def b5098 : Bucket := ([3706, 336, 1164], [[9, 8, 7, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs5098 : b5098.2.all (fun w => decide (numericShortKey w = b5098.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5098 : (mixedCheck b5098 || distinguishes numericPairs b5098) = true := by
  rw [show mixedCheck b5098 = true from (numericMixedCheck_eq b5098).symm.trans (by decide +kernel : numericMixedCheck b5098 = true), Bool.true_or]

private theorem pass5098 : (mixedCheck b5098 || distinguishes numericPairs b5098 || distinguishes (singletonReturnSignature [10,15]) b5098) = true := by
  rw [baseline5098, Bool.true_or]

def b5099 : Bucket := ([3707, 328, 1128], [[8, 6, 6, 5, 4, 1, 1, 1, 1, 1, 1]])

private theorem hs5099 : b5099.2.all (fun w => decide (numericShortKey w = b5099.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5099 : (mixedCheck b5099 || distinguishes numericPairs b5099) = true := by
  rw [show mixedCheck b5099 = true from (numericMixedCheck_eq b5099).symm.trans (by decide +kernel : numericMixedCheck b5099 = true), Bool.true_or]

private theorem pass5099 : (mixedCheck b5099 || distinguishes numericPairs b5099 || distinguishes (singletonReturnSignature [10,15]) b5099) = true := by
  rw [baseline5099, Bool.true_or]

def b5100 : Bucket := ([3707, 329, 1119], [[7, 5, 5, 4, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs5100 : b5100.2.all (fun w => decide (numericShortKey w = b5100.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5100 : (mixedCheck b5100 || distinguishes numericPairs b5100) = true := by
  rw [show mixedCheck b5100 = true from (numericMixedCheck_eq b5100).symm.trans (by decide +kernel : numericMixedCheck b5100 = true), Bool.true_or]

private theorem pass5100 : (mixedCheck b5100 || distinguishes numericPairs b5100 || distinguishes (singletonReturnSignature [10,15]) b5100) = true := by
  rw [baseline5100, Bool.true_or]

def b5101 : Bucket := ([3707, 331, 1146], [[8, 6, 3, 3, 3, 3, 2, 2, 2, 2, 1]])

private theorem hs5101 : b5101.2.all (fun w => decide (numericShortKey w = b5101.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5101 : (mixedCheck b5101 || distinguishes numericPairs b5101) = true := by
  rw [show mixedCheck b5101 = true from (numericMixedCheck_eq b5101).symm.trans (by decide +kernel : numericMixedCheck b5101 = true), Bool.true_or]

private theorem pass5101 : (mixedCheck b5101 || distinguishes numericPairs b5101 || distinguishes (singletonReturnSignature [10,15]) b5101) = true := by
  rw [baseline5101, Bool.true_or]

def b5102 : Bucket := ([3709, 343, 1205], [[8, 8, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs5102 : b5102.2.all (fun w => decide (numericShortKey w = b5102.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5102 : (mixedCheck b5102 || distinguishes numericPairs b5102) = true := by
  rw [show mixedCheck b5102 = true from (numericMixedCheck_eq b5102).symm.trans (by decide +kernel : numericMixedCheck b5102 = true), Bool.true_or]

private theorem pass5102 : (mixedCheck b5102 || distinguishes numericPairs b5102 || distinguishes (singletonReturnSignature [10,15]) b5102) = true := by
  rw [baseline5102, Bool.true_or]

def b5103 : Bucket := ([3710, 318, 1067], [[7, 5, 4, 3, 3, 3, 3, 2, 2, 2, 1]])

private theorem hs5103 : b5103.2.all (fun w => decide (numericShortKey w = b5103.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5103 : (mixedCheck b5103 || distinguishes numericPairs b5103) = true := by
  rw [show mixedCheck b5103 = true from (numericMixedCheck_eq b5103).symm.trans (by decide +kernel : numericMixedCheck b5103 = true), Bool.true_or]

private theorem pass5103 : (mixedCheck b5103 || distinguishes numericPairs b5103 || distinguishes (singletonReturnSignature [10,15]) b5103) = true := by
  rw [baseline5103, Bool.true_or]

def b5104 : Bucket := ([3710, 323, 1110], [[9, 6, 5, 5, 5, 1, 1, 1, 1, 1]])

private theorem hs5104 : b5104.2.all (fun w => decide (numericShortKey w = b5104.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5104 : (mixedCheck b5104 || distinguishes numericPairs b5104) = true := by
  rw [show mixedCheck b5104 = true from (numericMixedCheck_eq b5104).symm.trans (by decide +kernel : numericMixedCheck b5104 = true), Bool.true_or]

private theorem pass5104 : (mixedCheck b5104 || distinguishes numericPairs b5104 || distinguishes (singletonReturnSignature [10,15]) b5104) = true := by
  rw [baseline5104, Bool.true_or]

def b5105 : Bucket := ([3710, 327, 1109], [[6, 6, 5, 4, 4, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs5105 : b5105.2.all (fun w => decide (numericShortKey w = b5105.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5105 : (mixedCheck b5105 || distinguishes numericPairs b5105) = true := by
  rw [show mixedCheck b5105 = true from (numericMixedCheck_eq b5105).symm.trans (by decide +kernel : numericMixedCheck b5105 = true), Bool.true_or]

private theorem pass5105 : (mixedCheck b5105 || distinguishes numericPairs b5105 || distinguishes (singletonReturnSignature [10,15]) b5105) = true := by
  rw [baseline5105, Bool.true_or]

def b5106 : Bucket := ([3710, 333, 1151], [[7, 7, 4, 4, 4, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs5106 : b5106.2.all (fun w => decide (numericShortKey w = b5106.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5106 : (mixedCheck b5106 || distinguishes numericPairs b5106) = true := by
  rw [show mixedCheck b5106 = true from (numericMixedCheck_eq b5106).symm.trans (by decide +kernel : numericMixedCheck b5106 = true), Bool.true_or]

private theorem pass5106 : (mixedCheck b5106 || distinguishes numericPairs b5106 || distinguishes (singletonReturnSignature [10,15]) b5106) = true := by
  rw [baseline5106, Bool.true_or]

def b5107 : Bucket := ([3710, 360, 1300], [[13, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1], [13, 7, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5107 : b5107.2.all (fun w => decide (numericShortKey w = b5107.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5107 : (mixedCheck b5107 || distinguishes numericPairs b5107) = true := by
  rw [show mixedCheck b5107 = true from (numericMixedCheck_eq b5107).symm.trans (by decide +kernel : numericMixedCheck b5107 = true), Bool.true_or]

private theorem pass5107 : (mixedCheck b5107 || distinguishes numericPairs b5107 || distinguishes (singletonReturnSignature [10,15]) b5107) = true := by
  rw [baseline5107, Bool.true_or]

def b5108 : Bucket := ([3711, 321, 1082], [[8, 5, 4, 3, 3, 3, 3, 2, 2, 2]])

private theorem hs5108 : b5108.2.all (fun w => decide (numericShortKey w = b5108.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5108 : (mixedCheck b5108 || distinguishes numericPairs b5108) = true := by
  rw [show mixedCheck b5108 = true from (numericMixedCheck_eq b5108).symm.trans (by decide +kernel : numericMixedCheck b5108 = true), Bool.true_or]

private theorem pass5108 : (mixedCheck b5108 || distinguishes numericPairs b5108 || distinguishes (singletonReturnSignature [10,15]) b5108) = true := by
  rw [baseline5108, Bool.true_or]

def b5109 : Bucket := ([3712, 313, 1043], [[8, 6, 4, 4, 4, 4, 3, 1, 1]])

private theorem hs5109 : b5109.2.all (fun w => decide (numericShortKey w = b5109.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5109 : (mixedCheck b5109 || distinguishes numericPairs b5109) = true := by
  rw [show mixedCheck b5109 = true from (numericMixedCheck_eq b5109).symm.trans (by decide +kernel : numericMixedCheck b5109 = true), Bool.true_or]

private theorem pass5109 : (mixedCheck b5109 || distinguishes numericPairs b5109 || distinguishes (singletonReturnSignature [10,15]) b5109) = true := by
  rw [baseline5109, Bool.true_or]

def b5110 : Bucket := ([3712, 334, 1162], [[8, 7, 3, 3, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs5110 : b5110.2.all (fun w => decide (numericShortKey w = b5110.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5110 : (mixedCheck b5110 || distinguishes numericPairs b5110) = true := by
  rw [show mixedCheck b5110 = true from (numericMixedCheck_eq b5110).symm.trans (by decide +kernel : numericMixedCheck b5110 = true), Bool.true_or]

private theorem pass5110 : (mixedCheck b5110 || distinguishes numericPairs b5110 || distinguishes (singletonReturnSignature [10,15]) b5110) = true := by
  rw [baseline5110, Bool.true_or]

def b5111 : Bucket := ([3712, 344, 1228], [[11, 4, 4, 3, 3, 3, 3, 1, 1, 1, 1], [11, 7, 7, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5111 : b5111.2.all (fun w => decide (numericShortKey w = b5111.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5111 : (mixedCheck b5111 || distinguishes numericPairs b5111) = true := by
  rw [show mixedCheck b5111 = true from (numericMixedCheck_eq b5111).symm.trans (by decide +kernel : numericMixedCheck b5111 = true), Bool.true_or]

private theorem pass5111 : (mixedCheck b5111 || distinguishes numericPairs b5111 || distinguishes (singletonReturnSignature [10,15]) b5111) = true := by
  rw [baseline5111, Bool.true_or]

def b5112 : Bucket := ([3712, 352, 1274], [[10, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5112 : b5112.2.all (fun w => decide (numericShortKey w = b5112.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5112 : (mixedCheck b5112 || distinguishes numericPairs b5112) = true := by
  rw [show mixedCheck b5112 = true from (numericMixedCheck_eq b5112).symm.trans (by decide +kernel : numericMixedCheck b5112 = true), Bool.true_or]

private theorem pass5112 : (mixedCheck b5112 || distinguishes numericPairs b5112 || distinguishes (singletonReturnSignature [10,15]) b5112) = true := by
  rw [baseline5112, Bool.true_or]

def b5113 : Bucket := ([3713, 317, 1041], [[8, 6, 6, 4, 3, 3, 3, 2], [8, 8, 7, 4, 3, 3, 1, 1]])

private theorem hs5113 : b5113.2.all (fun w => decide (numericShortKey w = b5113.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5113 : (mixedCheck b5113 || distinguishes numericPairs b5113) = true := by
  rw [show mixedCheck b5113 = true from (numericMixedCheck_eq b5113).symm.trans (by decide +kernel : numericMixedCheck b5113 = true), Bool.true_or]

private theorem pass5113 : (mixedCheck b5113 || distinguishes numericPairs b5113 || distinguishes (singletonReturnSignature [10,15]) b5113) = true := by
  rw [baseline5113, Bool.true_or]

def b5114 : Bucket := ([3713, 339, 1170], [[9, 7, 6, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs5114 : b5114.2.all (fun w => decide (numericShortKey w = b5114.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5114 : (mixedCheck b5114 || distinguishes numericPairs b5114) = true := by
  rw [show mixedCheck b5114 = true from (numericMixedCheck_eq b5114).symm.trans (by decide +kernel : numericMixedCheck b5114 = true), Bool.true_or]

private theorem pass5114 : (mixedCheck b5114 || distinguishes numericPairs b5114 || distinguishes (singletonReturnSignature [10,15]) b5114) = true := by
  rw [baseline5114, Bool.true_or]

def b5115 : Bucket := ([3715, 326, 1098], [[7, 7, 4, 4, 4, 2, 2, 2, 2, 1]])

private theorem hs5115 : b5115.2.all (fun w => decide (numericShortKey w = b5115.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5115 : (mixedCheck b5115 || distinguishes numericPairs b5115) = true := by
  rw [show mixedCheck b5115 = true from (numericMixedCheck_eq b5115).symm.trans (by decide +kernel : numericMixedCheck b5115 = true), Bool.true_or]

private theorem pass5115 : (mixedCheck b5115 || distinguishes numericPairs b5115 || distinguishes (singletonReturnSignature [10,15]) b5115) = true := by
  rw [baseline5115, Bool.true_or]

def b5116 : Bucket := ([3715, 330, 1160], [[8, 4, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs5116 : b5116.2.all (fun w => decide (numericShortKey w = b5116.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5116 : (mixedCheck b5116 || distinguishes numericPairs b5116) = true := by
  rw [show mixedCheck b5116 = true from (numericMixedCheck_eq b5116).symm.trans (by decide +kernel : numericMixedCheck b5116 = true), Bool.true_or]

private theorem pass5116 : (mixedCheck b5116 || distinguishes numericPairs b5116 || distinguishes (singletonReturnSignature [10,15]) b5116) = true := by
  rw [baseline5116, Bool.true_or]

def b5117 : Bucket := ([3715, 339, 1181], [[9, 9, 6, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs5117 : b5117.2.all (fun w => decide (numericShortKey w = b5117.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5117 : (mixedCheck b5117 || distinguishes numericPairs b5117) = true := by
  rw [show mixedCheck b5117 = true from (numericMixedCheck_eq b5117).symm.trans (by decide +kernel : numericMixedCheck b5117 = true), Bool.true_or]

private theorem pass5117 : (mixedCheck b5117 || distinguishes numericPairs b5117 || distinguishes (singletonReturnSignature [10,15]) b5117) = true := by
  rw [baseline5117, Bool.true_or]

def b5118 : Bucket := ([3715, 341, 1179], [[9, 9, 5, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs5118 : b5118.2.all (fun w => decide (numericShortKey w = b5118.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5118 : (mixedCheck b5118 || distinguishes numericPairs b5118) = true := by
  rw [show mixedCheck b5118 = true from (numericMixedCheck_eq b5118).symm.trans (by decide +kernel : numericMixedCheck b5118 = true), Bool.true_or]

private theorem pass5118 : (mixedCheck b5118 || distinguishes numericPairs b5118 || distinguishes (singletonReturnSignature [10,15]) b5118) = true := by
  rw [baseline5118, Bool.true_or]

def b5119 : Bucket := ([3715, 342, 1169], [[7, 6, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5119 : b5119.2.all (fun w => decide (numericShortKey w = b5119.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5119 : (mixedCheck b5119 || distinguishes numericPairs b5119) = true := by
  rw [show mixedCheck b5119 = true from (numericMixedCheck_eq b5119).symm.trans (by decide +kernel : numericMixedCheck b5119 = true), Bool.true_or]

private theorem pass5119 : (mixedCheck b5119 || distinguishes numericPairs b5119 || distinguishes (singletonReturnSignature [10,15]) b5119) = true := by
  rw [baseline5119, Bool.true_or]

def chunk39 : List Bucket := [b4992, b4993, b4994, b4995, b4996, b4997, b4998, b4999, b5000, b5001, b5002, b5003, b5004, b5005, b5006, b5007, b5008, b5009, b5010, b5011, b5012, b5013, b5014, b5015, b5016, b5017, b5018, b5019, b5020, b5021, b5022, b5023, b5024, b5025, b5026, b5027, b5028, b5029, b5030, b5031, b5032, b5033, b5034, b5035, b5036, b5037, b5038, b5039, b5040, b5041, b5042, b5043, b5044, b5045, b5046, b5047, b5048, b5049, b5050, b5051, b5052, b5053, b5054, b5055, b5056, b5057, b5058, b5059, b5060, b5061, b5062, b5063, b5064, b5065, b5066, b5067, b5068, b5069, b5070, b5071, b5072, b5073, b5074, b5075, b5076, b5077, b5078, b5079, b5080, b5081, b5082, b5083, b5084, b5085, b5086, b5087, b5088, b5089, b5090, b5091, b5092, b5093, b5094, b5095, b5096, b5097, b5098, b5099, b5100, b5101, b5102, b5103, b5104, b5105, b5106, b5107, b5108, b5109, b5110, b5111, b5112, b5113, b5114, b5115, b5116, b5117, b5118, b5119]

theorem chunk39_checks : chunk39.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnSignature [10,15]) g) = true := by
  simp only [chunk39, List.all_cons, List.all_nil, Bool.true_and, pass4992, pass4993, pass4994, pass4995, pass4996, pass4997, pass4998, pass4999, pass5000, pass5001, pass5002, pass5003, pass5004, pass5005, pass5006, pass5007, pass5008, pass5009, pass5010, pass5011, pass5012, pass5013, pass5014, pass5015, pass5016, pass5017, pass5018, pass5019, pass5020, pass5021, pass5022, pass5023, pass5024, pass5025, pass5026, pass5027, pass5028, pass5029, pass5030, pass5031, pass5032, pass5033, pass5034, pass5035, pass5036, pass5037, pass5038, pass5039, pass5040, pass5041, pass5042, pass5043, pass5044, pass5045, pass5046, pass5047, pass5048, pass5049, pass5050, pass5051, pass5052, pass5053, pass5054, pass5055, pass5056, pass5057, pass5058, pass5059, pass5060, pass5061, pass5062, pass5063, pass5064, pass5065, pass5066, pass5067, pass5068, pass5069, pass5070, pass5071, pass5072, pass5073, pass5074, pass5075, pass5076, pass5077, pass5078, pass5079, pass5080, pass5081, pass5082, pass5083, pass5084, pass5085, pass5086, pass5087, pass5088, pass5089, pass5090, pass5091, pass5092, pass5093, pass5094, pass5095, pass5096, pass5097, pass5098, pass5099, pass5100, pass5101, pass5102, pass5103, pass5104, pass5105, pass5106, pass5107, pass5108, pass5109, pass5110, pass5111, pass5112, pass5113, pass5114, pass5115, pass5116, pass5117, pass5118, pass5119]

theorem chunk39_keys : chunk39.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk39, List.all_cons, List.all_nil, Bool.true_and, hs4992, hs4993, hs4994, hs4995, hs4996, hs4997, hs4998, hs4999, hs5000, hs5001, hs5002, hs5003, hs5004, hs5005, hs5006, hs5007, hs5008, hs5009, hs5010, hs5011, hs5012, hs5013, hs5014, hs5015, hs5016, hs5017, hs5018, hs5019, hs5020, hs5021, hs5022, hs5023, hs5024, hs5025, hs5026, hs5027, hs5028, hs5029, hs5030, hs5031, hs5032, hs5033, hs5034, hs5035, hs5036, hs5037, hs5038, hs5039, hs5040, hs5041, hs5042, hs5043, hs5044, hs5045, hs5046, hs5047, hs5048, hs5049, hs5050, hs5051, hs5052, hs5053, hs5054, hs5055, hs5056, hs5057, hs5058, hs5059, hs5060, hs5061, hs5062, hs5063, hs5064, hs5065, hs5066, hs5067, hs5068, hs5069, hs5070, hs5071, hs5072, hs5073, hs5074, hs5075, hs5076, hs5077, hs5078, hs5079, hs5080, hs5081, hs5082, hs5083, hs5084, hs5085, hs5086, hs5087, hs5088, hs5089, hs5090, hs5091, hs5092, hs5093, hs5094, hs5095, hs5096, hs5097, hs5098, hs5099, hs5100, hs5101, hs5102, hs5103, hs5104, hs5105, hs5106, hs5107, hs5108, hs5109, hs5110, hs5111, hs5112, hs5113, hs5114, hs5115, hs5116, hs5117, hs5118, hs5119]

end AllDiagrams.NumericCompact35
