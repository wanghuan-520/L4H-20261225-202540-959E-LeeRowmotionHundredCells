import PeriodPrefix

namespace AllDiagrams.NumericCompact33

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b4992 : Bucket := ([3925, 321, 1165], [[11, 5, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs4992 : b4992.2.all (fun w => decide (numericShortKey w = b4992.1)) = true := by decide +kernel

private theorem pass4992 : (mixedCheck b4992 || distinguishes numericPairs b4992) = true := by
  rw [show mixedCheck b4992 = true from (numericMixedCheck_eq b4992).symm.trans (by decide +kernel : numericMixedCheck b4992 = true), Bool.true_or]

def b4993 : Bucket := ([3927, 301, 1044], [[8, 6, 4, 4, 3, 2, 2, 2, 1, 1]])

private theorem hs4993 : b4993.2.all (fun w => decide (numericShortKey w = b4993.1)) = true := by decide +kernel

private theorem pass4993 : (mixedCheck b4993 || distinguishes numericPairs b4993) = true := by
  rw [show mixedCheck b4993 = true from (numericMixedCheck_eq b4993).symm.trans (by decide +kernel : numericMixedCheck b4993 = true), Bool.true_or]

def b4994 : Bucket := ([3927, 308, 1078], [[8, 7, 5, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs4994 : b4994.2.all (fun w => decide (numericShortKey w = b4994.1)) = true := by decide +kernel

private theorem pass4994 : (mixedCheck b4994 || distinguishes numericPairs b4994) = true := by
  rw [show mixedCheck b4994 = true from (numericMixedCheck_eq b4994).symm.trans (by decide +kernel : numericMixedCheck b4994 = true), Bool.true_or]

def b4995 : Bucket := ([3927, 314, 1125], [[10, 5, 4, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs4995 : b4995.2.all (fun w => decide (numericShortKey w = b4995.1)) = true := by decide +kernel

private theorem pass4995 : (mixedCheck b4995 || distinguishes numericPairs b4995) = true := by
  rw [show mixedCheck b4995 = true from (numericMixedCheck_eq b4995).symm.trans (by decide +kernel : numericMixedCheck b4995 = true), Bool.true_or]

def b4996 : Bucket := ([3929, 313, 1125], [[10, 5, 4, 4, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs4996 : b4996.2.all (fun w => decide (numericShortKey w = b4996.1)) = true := by decide +kernel

private theorem pass4996 : (mixedCheck b4996 || distinguishes numericPairs b4996) = true := by
  rw [show mixedCheck b4996 = true from (numericMixedCheck_eq b4996).symm.trans (by decide +kernel : numericMixedCheck b4996 = true), Bool.true_or]

def b4997 : Bucket := ([3930, 303, 1054], [[8, 7, 4, 4, 3, 2, 2, 1, 1, 1]])

private theorem hs4997 : b4997.2.all (fun w => decide (numericShortKey w = b4997.1)) = true := by decide +kernel

private theorem pass4997 : (mixedCheck b4997 || distinguishes numericPairs b4997) = true := by
  rw [show mixedCheck b4997 = true from (numericMixedCheck_eq b4997).symm.trans (by decide +kernel : numericMixedCheck b4997 = true), Bool.true_or]

def b4998 : Bucket := ([3938, 303, 1052], [[9, 6, 5, 3, 3, 2, 2, 2, 1], [9, 8, 5, 3, 3, 2, 1, 1, 1]])

private theorem hs4998 : b4998.2.all (fun w => decide (numericShortKey w = b4998.1)) = true := by decide +kernel

private theorem pass4998 : (mixedCheck b4998 || distinguishes numericPairs b4998) = true := by
  rw [show mixedCheck b4998 = true from (numericMixedCheck_eq b4998).symm.trans (by decide +kernel : numericMixedCheck b4998 = true), Bool.true_or]

def b4999 : Bucket := ([3943, 302, 1047], [[8, 6, 5, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs4999 : b4999.2.all (fun w => decide (numericShortKey w = b4999.1)) = true := by decide +kernel

private theorem pass4999 : (mixedCheck b4999 || distinguishes numericPairs b4999) = true := by
  rw [show mixedCheck b4999 = true from (numericMixedCheck_eq b4999).symm.trans (by decide +kernel : numericMixedCheck b4999 = true), Bool.true_or]

def b5000 : Bucket := ([3945, 310, 1100], [[10, 5, 4, 3, 3, 2, 2, 2, 1, 1], [10, 8, 5, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs5000 : b5000.2.all (fun w => decide (numericShortKey w = b5000.1)) = true := by decide +kernel

private theorem pass5000 : (mixedCheck b5000 || distinguishes numericPairs b5000) = true := by
  rw [show mixedCheck b5000 = true from (numericMixedCheck_eq b5000).symm.trans (by decide +kernel : numericMixedCheck b5000 = true), Bool.true_or]

def b5001 : Bucket := ([3951, 311, 1115], [[10, 5, 5, 3, 3, 2, 2, 1, 1, 1], [10, 7, 5, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs5001 : b5001.2.all (fun w => decide (numericShortKey w = b5001.1)) = true := by decide +kernel

private theorem pass5001 : (mixedCheck b5001 || distinguishes numericPairs b5001) = true := by
  rw [show mixedCheck b5001 = true from (numericMixedCheck_eq b5001).symm.trans (by decide +kernel : numericMixedCheck b5001 = true), Bool.true_or]

def b5002 : Bucket := ([3953, 317, 1147], [[10, 5, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs5002 : b5002.2.all (fun w => decide (numericShortKey w = b5002.1)) = true := by decide +kernel

private theorem pass5002 : (mixedCheck b5002 || distinguishes numericPairs b5002) = true := by
  rw [show mixedCheck b5002 = true from (numericMixedCheck_eq b5002).symm.trans (by decide +kernel : numericMixedCheck b5002 = true), Bool.true_or]

def b5003 : Bucket := ([3954, 299, 1038], [[9, 6, 5, 4, 3, 3, 1, 1, 1], [9, 6, 6, 4, 3, 2, 1, 1, 1]])

private theorem hs5003 : b5003.2.all (fun w => decide (numericShortKey w = b5003.1)) = true := by decide +kernel

private theorem pass5003 : (mixedCheck b5003 || distinguishes numericPairs b5003) = true := by
  rw [show mixedCheck b5003 = true from (numericMixedCheck_eq b5003).symm.trans (by decide +kernel : numericMixedCheck b5003 = true), Bool.true_or]

def b5004 : Bucket := ([3956, 310, 1110], [[9, 5, 5, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs5004 : b5004.2.all (fun w => decide (numericShortKey w = b5004.1)) = true := by decide +kernel

private theorem pass5004 : (mixedCheck b5004 || distinguishes numericPairs b5004) = true := by
  rw [show mixedCheck b5004 = true from (numericMixedCheck_eq b5004).symm.trans (by decide +kernel : numericMixedCheck b5004 = true), Bool.true_or]

def b5005 : Bucket := ([3962, 310, 1095], [[8, 6, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs5005 : b5005.2.all (fun w => decide (numericShortKey w = b5005.1)) = true := by decide +kernel

private theorem pass5005 : (mixedCheck b5005 || distinguishes numericPairs b5005) = true := by
  rw [show mixedCheck b5005 = true from (numericMixedCheck_eq b5005).symm.trans (by decide +kernel : numericMixedCheck b5005 = true), Bool.true_or]

def b5006 : Bucket := ([3965, 306, 1076], [[8, 6, 5, 4, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs5006 : b5006.2.all (fun w => decide (numericShortKey w = b5006.1)) = true := by decide +kernel

private theorem pass5006 : (mixedCheck b5006 || distinguishes numericPairs b5006) = true := by
  rw [show mixedCheck b5006 = true from (numericMixedCheck_eq b5006).symm.trans (by decide +kernel : numericMixedCheck b5006 = true), Bool.true_or]

def b5007 : Bucket := ([3965, 314, 1127], [[9, 6, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs5007 : b5007.2.all (fun w => decide (numericShortKey w = b5007.1)) = true := by decide +kernel

private theorem pass5007 : (mixedCheck b5007 || distinguishes numericPairs b5007) = true := by
  rw [show mixedCheck b5007 = true from (numericMixedCheck_eq b5007).symm.trans (by decide +kernel : numericMixedCheck b5007 = true), Bool.true_or]

def b5008 : Bucket := ([3966, 310, 1106], [[10, 6, 4, 3, 3, 3, 1, 1, 1, 1], [10, 6, 6, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs5008 : b5008.2.all (fun w => decide (numericShortKey w = b5008.1)) = true := by decide +kernel

private theorem pass5008 : (mixedCheck b5008 || distinguishes numericPairs b5008) = true := by
  rw [show mixedCheck b5008 = true from (numericMixedCheck_eq b5008).symm.trans (by decide +kernel : numericMixedCheck b5008 = true), Bool.true_or]

def b5009 : Bucket := ([3971, 309, 1085], [[9, 7, 4, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs5009 : b5009.2.all (fun w => decide (numericShortKey w = b5009.1)) = true := by decide +kernel

private theorem pass5009 : (mixedCheck b5009 || distinguishes numericPairs b5009) = true := by
  rw [show mixedCheck b5009 = true from (numericMixedCheck_eq b5009).symm.trans (by decide +kernel : numericMixedCheck b5009 = true), Bool.true_or]

def b5010 : Bucket := ([3974, 306, 1075], [[9, 7, 6, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs5010 : b5010.2.all (fun w => decide (numericShortKey w = b5010.1)) = true := by decide +kernel

private theorem pass5010 : (mixedCheck b5010 || distinguishes numericPairs b5010) = true := by
  rw [show mixedCheck b5010 = true from (numericMixedCheck_eq b5010).symm.trans (by decide +kernel : numericMixedCheck b5010 = true), Bool.true_or]

def b5011 : Bucket := ([3975, 305, 1080], [[9, 5, 5, 4, 3, 2, 2, 1, 1, 1]])

private theorem hs5011 : b5011.2.all (fun w => decide (numericShortKey w = b5011.1)) = true := by decide +kernel

private theorem pass5011 : (mixedCheck b5011 || distinguishes numericPairs b5011) = true := by
  rw [show mixedCheck b5011 = true from (numericMixedCheck_eq b5011).symm.trans (by decide +kernel : numericMixedCheck b5011 = true), Bool.true_or]

def b5012 : Bucket := ([3978, 318, 1153], [[11, 5, 4, 3, 3, 2, 1, 1, 1, 1, 1], [11, 6, 5, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs5012 : b5012.2.all (fun w => decide (numericShortKey w = b5012.1)) = true := by decide +kernel

private theorem pass5012 : (mixedCheck b5012 || distinguishes numericPairs b5012) = true := by
  rw [show mixedCheck b5012 = true from (numericMixedCheck_eq b5012).symm.trans (by decide +kernel : numericMixedCheck b5012 = true), Bool.true_or]

def b5013 : Bucket := ([3990, 308, 1084], [[8, 7, 4, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs5013 : b5013.2.all (fun w => decide (numericShortKey w = b5013.1)) = true := by decide +kernel

private theorem pass5013 : (mixedCheck b5013 || distinguishes numericPairs b5013) = true := by
  rw [show mixedCheck b5013 = true from (numericMixedCheck_eq b5013).symm.trans (by decide +kernel : numericMixedCheck b5013 = true), Bool.true_or]

def b5014 : Bucket := ([3991, 312, 1116], [[9, 7, 4, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs5014 : b5014.2.all (fun w => decide (numericShortKey w = b5014.1)) = true := by decide +kernel

private theorem pass5014 : (mixedCheck b5014 || distinguishes numericPairs b5014) = true := by
  rw [show mixedCheck b5014 = true from (numericMixedCheck_eq b5014).symm.trans (by decide +kernel : numericMixedCheck b5014 = true), Bool.true_or]

def b5015 : Bucket := ([4000, 308, 1084], [[9, 8, 5, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs5015 : b5015.2.all (fun w => decide (numericShortKey w = b5015.1)) = true := by decide +kernel

private theorem pass5015 : (mixedCheck b5015 || distinguishes numericPairs b5015) = true := by
  rw [show mixedCheck b5015 = true from (numericMixedCheck_eq b5015).symm.trans (by decide +kernel : numericMixedCheck b5015 = true), Bool.true_or]

def b5016 : Bucket := ([4010, 309, 1099], [[9, 7, 4, 4, 2, 2, 2, 1, 1, 1]])

private theorem hs5016 : b5016.2.all (fun w => decide (numericShortKey w = b5016.1)) = true := by decide +kernel

private theorem pass5016 : (mixedCheck b5016 || distinguishes numericPairs b5016) = true := by
  rw [show mixedCheck b5016 = true from (numericMixedCheck_eq b5016).symm.trans (by decide +kernel : numericMixedCheck b5016 = true), Bool.true_or]

def b5017 : Bucket := ([4013, 309, 1103], [[9, 5, 4, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs5017 : b5017.2.all (fun w => decide (numericShortKey w = b5017.1)) = true := by decide +kernel

private theorem pass5017 : (mixedCheck b5017 || distinguishes numericPairs b5017) = true := by
  rw [show mixedCheck b5017 = true from (numericMixedCheck_eq b5017).symm.trans (by decide +kernel : numericMixedCheck b5017 = true), Bool.true_or]

def b5018 : Bucket := ([4015, 304, 1061], [[8, 7, 5, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs5018 : b5018.2.all (fun w => decide (numericShortKey w = b5018.1)) = true := by decide +kernel

private theorem pass5018 : (mixedCheck b5018 || distinguishes numericPairs b5018) = true := by
  rw [show mixedCheck b5018 = true from (numericMixedCheck_eq b5018).symm.trans (by decide +kernel : numericMixedCheck b5018 = true), Bool.true_or]

def b5019 : Bucket := ([4019, 298, 1023], [[8, 7, 5, 4, 3, 2, 2, 1, 1]])

private theorem hs5019 : b5019.2.all (fun w => decide (numericShortKey w = b5019.1)) = true := by decide +kernel

private theorem pass5019 : (mixedCheck b5019 || distinguishes numericPairs b5019) = true := by
  rw [show mixedCheck b5019 = true from (numericMixedCheck_eq b5019).symm.trans (by decide +kernel : numericMixedCheck b5019 = true), Bool.true_or]

def b5020 : Bucket := ([4019, 308, 1087], [[9, 6, 5, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs5020 : b5020.2.all (fun w => decide (numericShortKey w = b5020.1)) = true := by decide +kernel

private theorem pass5020 : (mixedCheck b5020 || distinguishes numericPairs b5020) = true := by
  rw [show mixedCheck b5020 = true from (numericMixedCheck_eq b5020).symm.trans (by decide +kernel : numericMixedCheck b5020 = true), Bool.true_or]

def b5021 : Bucket := ([4023, 317, 1140], [[9, 6, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5021 : b5021.2.all (fun w => decide (numericShortKey w = b5021.1)) = true := by decide +kernel

private theorem pass5021 : (mixedCheck b5021 || distinguishes numericPairs b5021) = true := by
  rw [show mixedCheck b5021 = true from (numericMixedCheck_eq b5021).symm.trans (by decide +kernel : numericMixedCheck b5021 = true), Bool.true_or]

def b5022 : Bucket := ([4030, 310, 1110], [[10, 5, 4, 4, 3, 2, 2, 1, 1, 1], [10, 7, 5, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs5022 : b5022.2.all (fun w => decide (numericShortKey w = b5022.1)) = true := by decide +kernel

private theorem pass5022 : (mixedCheck b5022 || distinguishes numericPairs b5022) = true := by
  rw [show mixedCheck b5022 = true from (numericMixedCheck_eq b5022).symm.trans (by decide +kernel : numericMixedCheck b5022 = true), Bool.true_or]

def b5023 : Bucket := ([4031, 318, 1157], [[10, 5, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs5023 : b5023.2.all (fun w => decide (numericShortKey w = b5023.1)) = true := by decide +kernel

private theorem pass5023 : (mixedCheck b5023 || distinguishes numericPairs b5023) = true := by
  rw [show mixedCheck b5023 = true from (numericMixedCheck_eq b5023).symm.trans (by decide +kernel : numericMixedCheck b5023 = true), Bool.true_or]

def b5024 : Bucket := ([4031, 319, 1160], [[11, 5, 4, 3, 2, 2, 2, 1, 1, 1, 1], [11, 7, 4, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs5024 : b5024.2.all (fun w => decide (numericShortKey w = b5024.1)) = true := by decide +kernel

private theorem pass5024 : (mixedCheck b5024 || distinguishes numericPairs b5024) = true := by
  rw [show mixedCheck b5024 = true from (numericMixedCheck_eq b5024).symm.trans (by decide +kernel : numericMixedCheck b5024 = true), Bool.true_or]

def b5025 : Bucket := ([4044, 306, 1080], [[8, 6, 4, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs5025 : b5025.2.all (fun w => decide (numericShortKey w = b5025.1)) = true := by decide +kernel

private theorem pass5025 : (mixedCheck b5025 || distinguishes numericPairs b5025) = true := by
  rw [show mixedCheck b5025 = true from (numericMixedCheck_eq b5025).symm.trans (by decide +kernel : numericMixedCheck b5025 = true), Bool.true_or]

def b5026 : Bucket := ([4045, 309, 1107], [[9, 5, 4, 4, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs5026 : b5026.2.all (fun w => decide (numericShortKey w = b5026.1)) = true := by decide +kernel

private theorem pass5026 : (mixedCheck b5026 || distinguishes numericPairs b5026) = true := by
  rw [show mixedCheck b5026 = true from (numericMixedCheck_eq b5026).symm.trans (by decide +kernel : numericMixedCheck b5026 = true), Bool.true_or]

def b5027 : Bucket := ([4050, 315, 1135], [[10, 7, 5, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs5027 : b5027.2.all (fun w => decide (numericShortKey w = b5027.1)) = true := by decide +kernel

private theorem pass5027 : (mixedCheck b5027 || distinguishes numericPairs b5027) = true := by
  rw [show mixedCheck b5027 = true from (numericMixedCheck_eq b5027).symm.trans (by decide +kernel : numericMixedCheck b5027 = true), Bool.true_or]

def b5028 : Bucket := ([4058, 302, 1053], [[8, 7, 5, 4, 3, 2, 1, 1, 1, 1]])

private theorem hs5028 : b5028.2.all (fun w => decide (numericShortKey w = b5028.1)) = true := by decide +kernel

private theorem pass5028 : (mixedCheck b5028 || distinguishes numericPairs b5028) = true := by
  rw [show mixedCheck b5028 = true from (numericMixedCheck_eq b5028).symm.trans (by decide +kernel : numericMixedCheck b5028 = true), Bool.true_or]

def b5029 : Bucket := ([4073, 306, 1085], [[9, 6, 4, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs5029 : b5029.2.all (fun w => decide (numericShortKey w = b5029.1)) = true := by decide +kernel

private theorem pass5029 : (mixedCheck b5029 || distinguishes numericPairs b5029) = true := by
  rw [show mixedCheck b5029 = true from (numericMixedCheck_eq b5029).symm.trans (by decide +kernel : numericMixedCheck b5029 = true), Bool.true_or]

def b5030 : Bucket := ([4074, 313, 1131], [[9, 5, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs5030 : b5030.2.all (fun w => decide (numericShortKey w = b5030.1)) = true := by decide +kernel

private theorem pass5030 : (mixedCheck b5030 || distinguishes numericPairs b5030) = true := by
  rw [show mixedCheck b5030 = true from (numericMixedCheck_eq b5030).symm.trans (by decide +kernel : numericMixedCheck b5030 = true), Bool.true_or]

def b5031 : Bucket := ([4076, 304, 1068], [[9, 7, 4, 4, 3, 2, 2, 1, 1], [9, 7, 5, 4, 2, 2, 2, 1, 1]])

private theorem hs5031 : b5031.2.all (fun w => decide (numericShortKey w = b5031.1)) = true := by decide +kernel

private theorem pass5031 : (mixedCheck b5031 || distinguishes numericPairs b5031) = true := by
  rw [show mixedCheck b5031 = true from (numericMixedCheck_eq b5031).symm.trans (by decide +kernel : numericMixedCheck b5031 = true), Bool.true_or]

def b5032 : Bucket := ([4088, 316, 1136], [[9, 7, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs5032 : b5032.2.all (fun w => decide (numericShortKey w = b5032.1)) = true := by decide +kernel

private theorem pass5032 : (mixedCheck b5032 || distinguishes numericPairs b5032) = true := by
  rw [show mixedCheck b5032 = true from (numericMixedCheck_eq b5032).symm.trans (by decide +kernel : numericMixedCheck b5032 = true), Bool.true_or]

def b5033 : Bucket := ([4097, 312, 1126], [[9, 6, 4, 4, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs5033 : b5033.2.all (fun w => decide (numericShortKey w = b5033.1)) = true := by decide +kernel

private theorem pass5033 : (mixedCheck b5033 || distinguishes numericPairs b5033) = true := by
  rw [show mixedCheck b5033 = true from (numericMixedCheck_eq b5033).symm.trans (by decide +kernel : numericMixedCheck b5033 = true), Bool.true_or]

def b5034 : Bucket := ([4102, 310, 1107], [[8, 6, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs5034 : b5034.2.all (fun w => decide (numericShortKey w = b5034.1)) = true := by decide +kernel

private theorem pass5034 : (mixedCheck b5034 || distinguishes numericPairs b5034) = true := by
  rw [show mixedCheck b5034 = true from (numericMixedCheck_eq b5034).symm.trans (by decide +kernel : numericMixedCheck b5034 = true), Bool.true_or]

def b5035 : Bucket := ([4103, 305, 1075], [[8, 6, 5, 4, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs5035 : b5035.2.all (fun w => decide (numericShortKey w = b5035.1)) = true := by decide +kernel

private theorem pass5035 : (mixedCheck b5035 || distinguishes numericPairs b5035) = true := by
  rw [show mixedCheck b5035 = true from (numericMixedCheck_eq b5035).symm.trans (by decide +kernel : numericMixedCheck b5035 = true), Bool.true_or]

def b5036 : Bucket := ([4112, 306, 1086], [[8, 6, 4, 4, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs5036 : b5036.2.all (fun w => decide (numericShortKey w = b5036.1)) = true := by decide +kernel

private theorem pass5036 : (mixedCheck b5036 || distinguishes numericPairs b5036) = true := by
  rw [show mixedCheck b5036 = true from (numericMixedCheck_eq b5036).symm.trans (by decide +kernel : numericMixedCheck b5036 = true), Bool.true_or]

def b5037 : Bucket := ([4123, 312, 1120], [[9, 6, 4, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs5037 : b5037.2.all (fun w => decide (numericShortKey w = b5037.1)) = true := by decide +kernel

private theorem pass5037 : (mixedCheck b5037 || distinguishes numericPairs b5037) = true := by
  rw [show mixedCheck b5037 = true from (numericMixedCheck_eq b5037).symm.trans (by decide +kernel : numericMixedCheck b5037 = true), Bool.true_or]

def b5038 : Bucket := ([4123, 313, 1123], [[10, 6, 4, 3, 2, 2, 2, 2, 1, 1], [10, 8, 4, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs5038 : b5038.2.all (fun w => decide (numericShortKey w = b5038.1)) = true := by decide +kernel

private theorem pass5038 : (mixedCheck b5038 || distinguishes numericPairs b5038) = true := by
  rw [show mixedCheck b5038 = true from (numericMixedCheck_eq b5038).symm.trans (by decide +kernel : numericMixedCheck b5038 = true), Bool.true_or]

def b5039 : Bucket := ([4127, 315, 1136], [[9, 6, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs5039 : b5039.2.all (fun w => decide (numericShortKey w = b5039.1)) = true := by decide +kernel

private theorem pass5039 : (mixedCheck b5039 || distinguishes numericPairs b5039) = true := by
  rw [show mixedCheck b5039 = true from (numericMixedCheck_eq b5039).symm.trans (by decide +kernel : numericMixedCheck b5039 = true), Bool.true_or]

def b5040 : Bucket := ([4133, 308, 1100], [[9, 7, 4, 4, 3, 2, 1, 1, 1, 1]])

private theorem hs5040 : b5040.2.all (fun w => decide (numericShortKey w = b5040.1)) = true := by decide +kernel

private theorem pass5040 : (mixedCheck b5040 || distinguishes numericPairs b5040) = true := by
  rw [show mixedCheck b5040 = true from (numericMixedCheck_eq b5040).symm.trans (by decide +kernel : numericMixedCheck b5040 = true), Bool.true_or]

def b5041 : Bucket := ([4133, 316, 1153], [[10, 6, 4, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs5041 : b5041.2.all (fun w => decide (numericShortKey w = b5041.1)) = true := by decide +kernel

private theorem pass5041 : (mixedCheck b5041 || distinguishes numericPairs b5041) = true := by
  rw [show mixedCheck b5041 = true from (numericMixedCheck_eq b5041).symm.trans (by decide +kernel : numericMixedCheck b5041 = true), Bool.true_or]

def b5042 : Bucket := ([4137, 307, 1090], [[8, 6, 5, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs5042 : b5042.2.all (fun w => decide (numericShortKey w = b5042.1)) = true := by decide +kernel

private theorem pass5042 : (mixedCheck b5042 || distinguishes numericPairs b5042) = true := by
  rw [show mixedCheck b5042 = true from (numericMixedCheck_eq b5042).symm.trans (by decide +kernel : numericMixedCheck b5042 = true), Bool.true_or]

def b5043 : Bucket := ([4147, 315, 1146], [[10, 5, 4, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs5043 : b5043.2.all (fun w => decide (numericShortKey w = b5043.1)) = true := by decide +kernel

private theorem pass5043 : (mixedCheck b5043 || distinguishes numericPairs b5043) = true := by
  rw [show mixedCheck b5043 = true from (numericMixedCheck_eq b5043).symm.trans (by decide +kernel : numericMixedCheck b5043 = true), Bool.true_or]

def b5044 : Bucket := ([4150, 311, 1119], [[9, 6, 5, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs5044 : b5044.2.all (fun w => decide (numericShortKey w = b5044.1)) = true := by decide +kernel

private theorem pass5044 : (mixedCheck b5044 || distinguishes numericPairs b5044) = true := by
  rw [show mixedCheck b5044 = true from (numericMixedCheck_eq b5044).symm.trans (by decide +kernel : numericMixedCheck b5044 = true), Bool.true_or]

def b5045 : Bucket := ([4150, 313, 1135], [[10, 6, 4, 4, 2, 2, 2, 1, 1, 1], [10, 7, 4, 4, 2, 2, 1, 1, 1, 1]])

private theorem hs5045 : b5045.2.all (fun w => decide (numericShortKey w = b5045.1)) = true := by decide +kernel

private theorem pass5045 : (mixedCheck b5045 || distinguishes numericPairs b5045) = true := by
  rw [show mixedCheck b5045 = true from (numericMixedCheck_eq b5045).symm.trans (by decide +kernel : numericMixedCheck b5045 = true), Bool.true_or]

def b5046 : Bucket := ([4160, 315, 1142], [[9, 6, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs5046 : b5046.2.all (fun w => decide (numericShortKey w = b5046.1)) = true := by decide +kernel

private theorem pass5046 : (mixedCheck b5046 || distinguishes numericPairs b5046) = true := by
  rw [show mixedCheck b5046 = true from (numericMixedCheck_eq b5046).symm.trans (by decide +kernel : numericMixedCheck b5046 = true), Bool.true_or]

def b5047 : Bucket := ([4163, 308, 1097], [[9, 6, 4, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs5047 : b5047.2.all (fun w => decide (numericShortKey w = b5047.1)) = true := by decide +kernel

private theorem pass5047 : (mixedCheck b5047 || distinguishes numericPairs b5047) = true := by
  rw [show mixedCheck b5047 = true from (numericMixedCheck_eq b5047).symm.trans (by decide +kernel : numericMixedCheck b5047 = true), Bool.true_or]

def b5048 : Bucket := ([4172, 313, 1128], [[9, 7, 4, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs5048 : b5048.2.all (fun w => decide (numericShortKey w = b5048.1)) = true := by decide +kernel

private theorem pass5048 : (mixedCheck b5048 || distinguishes numericPairs b5048) = true := by
  rw [show mixedCheck b5048 = true from (numericMixedCheck_eq b5048).symm.trans (by decide +kernel : numericMixedCheck b5048 = true), Bool.true_or]

def b5049 : Bucket := ([4178, 311, 1123], [[9, 6, 4, 4, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs5049 : b5049.2.all (fun w => decide (numericShortKey w = b5049.1)) = true := by decide +kernel

private theorem pass5049 : (mixedCheck b5049 || distinguishes numericPairs b5049) = true := by
  rw [show mixedCheck b5049 = true from (numericMixedCheck_eq b5049).symm.trans (by decide +kernel : numericMixedCheck b5049 = true), Bool.true_or]

def b5050 : Bucket := ([4181, 308, 1103], [[9, 6, 5, 4, 2, 2, 2, 1, 1, 1]])

private theorem hs5050 : b5050.2.all (fun w => decide (numericShortKey w = b5050.1)) = true := by decide +kernel

private theorem pass5050 : (mixedCheck b5050 || distinguishes numericPairs b5050) = true := by
  rw [show mixedCheck b5050 = true from (numericMixedCheck_eq b5050).symm.trans (by decide +kernel : numericMixedCheck b5050 = true), Bool.true_or]

def b5051 : Bucket := ([4196, 305, 1077], [[9, 7, 5, 3, 3, 2, 2, 1, 1]])

private theorem hs5051 : b5051.2.all (fun w => decide (numericShortKey w = b5051.1)) = true := by decide +kernel

private theorem pass5051 : (mixedCheck b5051 || distinguishes numericPairs b5051) = true := by
  rw [show mixedCheck b5051 = true from (numericMixedCheck_eq b5051).symm.trans (by decide +kernel : numericMixedCheck b5051 = true), Bool.true_or]

def b5052 : Bucket := ([4206, 308, 1102], [[9, 7, 5, 4, 2, 2, 1, 1, 1, 1]])

private theorem hs5052 : b5052.2.all (fun w => decide (numericShortKey w = b5052.1)) = true := by decide +kernel

private theorem pass5052 : (mixedCheck b5052 || distinguishes numericPairs b5052) = true := by
  rw [show mixedCheck b5052 = true from (numericMixedCheck_eq b5052).symm.trans (by decide +kernel : numericMixedCheck b5052 = true), Bool.true_or]

def b5053 : Bucket := ([4208, 314, 1133], [[9, 7, 4, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs5053 : b5053.2.all (fun w => decide (numericShortKey w = b5053.1)) = true := by decide +kernel

private theorem pass5053 : (mixedCheck b5053 || distinguishes numericPairs b5053) = true := by
  rw [show mixedCheck b5053 = true from (numericMixedCheck_eq b5053).symm.trans (by decide +kernel : numericMixedCheck b5053 = true), Bool.true_or]

def b5054 : Bucket := ([4225, 313, 1128], [[9, 7, 5, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs5054 : b5054.2.all (fun w => decide (numericShortKey w = b5054.1)) = true := by decide +kernel

private theorem pass5054 : (mixedCheck b5054 || distinguishes numericPairs b5054) = true := by
  rw [show mixedCheck b5054 = true from (numericMixedCheck_eq b5054).symm.trans (by decide +kernel : numericMixedCheck b5054 = true), Bool.true_or]

def b5055 : Bucket := ([4229, 316, 1151], [[9, 6, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs5055 : b5055.2.all (fun w => decide (numericShortKey w = b5055.1)) = true := by decide +kernel

private theorem pass5055 : (mixedCheck b5055 || distinguishes numericPairs b5055) = true := by
  rw [show mixedCheck b5055 = true from (numericMixedCheck_eq b5055).symm.trans (by decide +kernel : numericMixedCheck b5055 = true), Bool.true_or]

def b5056 : Bucket := ([4238, 302, 1063], [[8, 6, 5, 4, 3, 2, 2, 1, 1, 1]])

private theorem hs5056 : b5056.2.all (fun w => decide (numericShortKey w = b5056.1)) = true := by decide +kernel

private theorem pass5056 : (mixedCheck b5056 || distinguishes numericPairs b5056) = true := by
  rw [show mixedCheck b5056 = true from (numericMixedCheck_eq b5056).symm.trans (by decide +kernel : numericMixedCheck b5056 = true), Bool.true_or]

def b5057 : Bucket := ([4238, 310, 1110], [[9, 7, 5, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs5057 : b5057.2.all (fun w => decide (numericShortKey w = b5057.1)) = true := by decide +kernel

private theorem pass5057 : (mixedCheck b5057 || distinguishes numericPairs b5057) = true := by
  rw [show mixedCheck b5057 = true from (numericMixedCheck_eq b5057).symm.trans (by decide +kernel : numericMixedCheck b5057 = true), Bool.true_or]

def b5058 : Bucket := ([4244, 312, 1130], [[9, 6, 5, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs5058 : b5058.2.all (fun w => decide (numericShortKey w = b5058.1)) = true := by decide +kernel

private theorem pass5058 : (mixedCheck b5058 || distinguishes numericPairs b5058) = true := by
  rw [show mixedCheck b5058 = true from (numericMixedCheck_eq b5058).symm.trans (by decide +kernel : numericMixedCheck b5058 = true), Bool.true_or]

def b5059 : Bucket := ([4248, 320, 1176], [[10, 6, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs5059 : b5059.2.all (fun w => decide (numericShortKey w = b5059.1)) = true := by decide +kernel

private theorem pass5059 : (mixedCheck b5059 || distinguishes numericPairs b5059) = true := by
  rw [show mixedCheck b5059 = true from (numericMixedCheck_eq b5059).symm.trans (by decide +kernel : numericMixedCheck b5059 = true), Bool.true_or]

def b5060 : Bucket := ([4256, 313, 1134], [[9, 6, 5, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs5060 : b5060.2.all (fun w => decide (numericShortKey w = b5060.1)) = true := by decide +kernel

private theorem pass5060 : (mixedCheck b5060 || distinguishes numericPairs b5060) = true := by
  rw [show mixedCheck b5060 = true from (numericMixedCheck_eq b5060).symm.trans (by decide +kernel : numericMixedCheck b5060 = true), Bool.true_or]

def b5061 : Bucket := ([4259, 310, 1112], [[9, 7, 4, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs5061 : b5061.2.all (fun w => decide (numericShortKey w = b5061.1)) = true := by decide +kernel

private theorem pass5061 : (mixedCheck b5061 || distinguishes numericPairs b5061) = true := by
  rw [show mixedCheck b5061 = true from (numericMixedCheck_eq b5061).symm.trans (by decide +kernel : numericMixedCheck b5061 = true), Bool.true_or]

def b5062 : Bucket := ([4268, 312, 1135], [[10, 6, 4, 4, 3, 2, 1, 1, 1, 1], [10, 6, 5, 4, 2, 2, 1, 1, 1, 1]])

private theorem hs5062 : b5062.2.all (fun w => decide (numericShortKey w = b5062.1)) = true := by decide +kernel

private theorem pass5062 : (mixedCheck b5062 || distinguishes numericPairs b5062) = true := by
  rw [show mixedCheck b5062 = true from (numericMixedCheck_eq b5062).symm.trans (by decide +kernel : numericMixedCheck b5062 = true), Bool.true_or]

def b5063 : Bucket := ([4271, 309, 1110], [[9, 7, 5, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs5063 : b5063.2.all (fun w => decide (numericShortKey w = b5063.1)) = true := by decide +kernel

private theorem pass5063 : (mixedCheck b5063 || distinguishes numericPairs b5063) = true := by
  rw [show mixedCheck b5063 = true from (numericMixedCheck_eq b5063).symm.trans (by decide +kernel : numericMixedCheck b5063 = true), Bool.true_or]

def b5064 : Bucket := ([4295, 308, 1109], [[9, 6, 4, 4, 3, 2, 2, 1, 1, 1]])

private theorem hs5064 : b5064.2.all (fun w => decide (numericShortKey w = b5064.1)) = true := by decide +kernel

private theorem pass5064 : (mixedCheck b5064 || distinguishes numericPairs b5064) = true := by
  rw [show mixedCheck b5064 = true from (numericMixedCheck_eq b5064).symm.trans (by decide +kernel : numericMixedCheck b5064 = true), Bool.true_or]

def b5065 : Bucket := ([4316, 317, 1164], [[10, 6, 5, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs5065 : b5065.2.all (fun w => decide (numericShortKey w = b5065.1)) = true := by decide +kernel

private theorem pass5065 : (mixedCheck b5065 || distinguishes numericPairs b5065) = true := by
  rw [show mixedCheck b5065 = true from (numericMixedCheck_eq b5065).symm.trans (by decide +kernel : numericMixedCheck b5065 = true), Bool.true_or]

def b5066 : Bucket := ([4322, 303, 1074], [[9, 6, 5, 4, 3, 2, 2, 1, 1], [9, 7, 5, 4, 3, 2, 1, 1, 1]])

private theorem hs5066 : b5066.2.all (fun w => decide (numericShortKey w = b5066.1)) = true := by decide +kernel

private theorem pass5066 : (mixedCheck b5066 || distinguishes numericPairs b5066) = true := by
  rw [show mixedCheck b5066 = true from (numericMixedCheck_eq b5066).symm.trans (by decide +kernel : numericMixedCheck b5066 = true), Bool.true_or]

def b5067 : Bucket := ([4323, 318, 1167], [[10, 7, 4, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs5067 : b5067.2.all (fun w => decide (numericShortKey w = b5067.1)) = true := by decide +kernel

private theorem pass5067 : (mixedCheck b5067 || distinguishes numericPairs b5067) = true := by
  rw [show mixedCheck b5067 = true from (numericMixedCheck_eq b5067).symm.trans (by decide +kernel : numericMixedCheck b5067 = true), Bool.true_or]

def b5068 : Bucket := ([4323, 321, 1188], [[11, 6, 4, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs5068 : b5068.2.all (fun w => decide (numericShortKey w = b5068.1)) = true := by decide +kernel

private theorem pass5068 : (mixedCheck b5068 || distinguishes numericPairs b5068) = true := by
  rw [show mixedCheck b5068 = true from (numericMixedCheck_eq b5068).symm.trans (by decide +kernel : numericMixedCheck b5068 = true), Bool.true_or]

def b5069 : Bucket := ([4326, 314, 1145], [[10, 6, 5, 3, 2, 2, 2, 1, 1, 1], [10, 7, 4, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs5069 : b5069.2.all (fun w => decide (numericShortKey w = b5069.1)) = true := by decide +kernel

private theorem pass5069 : (mixedCheck b5069 || distinguishes numericPairs b5069) = true := by
  rw [show mixedCheck b5069 = true from (numericMixedCheck_eq b5069).symm.trans (by decide +kernel : numericMixedCheck b5069 = true), Bool.true_or]

def b5070 : Bucket := ([4326, 315, 1147], [[10, 7, 4, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs5070 : b5070.2.all (fun w => decide (numericShortKey w = b5070.1)) = true := by decide +kernel

private theorem pass5070 : (mixedCheck b5070 || distinguishes numericPairs b5070) = true := by
  rw [show mixedCheck b5070 = true from (numericMixedCheck_eq b5070).symm.trans (by decide +kernel : numericMixedCheck b5070 = true), Bool.true_or]

def b5071 : Bucket := ([4327, 317, 1166], [[10, 6, 4, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs5071 : b5071.2.all (fun w => decide (numericShortKey w = b5071.1)) = true := by decide +kernel

private theorem pass5071 : (mixedCheck b5071 || distinguishes numericPairs b5071) = true := by
  rw [show mixedCheck b5071 = true from (numericMixedCheck_eq b5071).symm.trans (by decide +kernel : numericMixedCheck b5071 = true), Bool.true_or]

def b5072 : Bucket := ([4343, 309, 1115], [[9, 6, 5, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs5072 : b5072.2.all (fun w => decide (numericShortKey w = b5072.1)) = true := by decide +kernel

private theorem pass5072 : (mixedCheck b5072 || distinguishes numericPairs b5072) = true := by
  rw [show mixedCheck b5072 = true from (numericMixedCheck_eq b5072).symm.trans (by decide +kernel : numericMixedCheck b5072 = true), Bool.true_or]

def b5073 : Bucket := ([4351, 313, 1144], [[10, 6, 5, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs5073 : b5073.2.all (fun w => decide (numericShortKey w = b5073.1)) = true := by decide +kernel

private theorem pass5073 : (mixedCheck b5073 || distinguishes numericPairs b5073) = true := by
  rw [show mixedCheck b5073 = true from (numericMixedCheck_eq b5073).symm.trans (by decide +kernel : numericMixedCheck b5073 = true), Bool.true_or]

def b5074 : Bucket := ([4367, 307, 1105], [[9, 6, 5, 4, 3, 2, 1, 1, 1, 1]])

private theorem hs5074 : b5074.2.all (fun w => decide (numericShortKey w = b5074.1)) = true := by decide +kernel

private theorem pass5074 : (mixedCheck b5074 || distinguishes numericPairs b5074) = true := by
  rw [show mixedCheck b5074 = true from (numericMixedCheck_eq b5074).symm.trans (by decide +kernel : numericMixedCheck b5074 = true), Bool.true_or]

def b5075 : Bucket := ([4370, 318, 1172], [[10, 6, 4, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs5075 : b5075.2.all (fun w => decide (numericShortKey w = b5075.1)) = true := by decide +kernel

private theorem pass5075 : (mixedCheck b5075 || distinguishes numericPairs b5075) = true := by
  rw [show mixedCheck b5075 = true from (numericMixedCheck_eq b5075).symm.trans (by decide +kernel : numericMixedCheck b5075 = true), Bool.true_or]

def b5076 : Bucket := ([4373, 313, 1142], [[9, 6, 4, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs5076 : b5076.2.all (fun w => decide (numericShortKey w = b5076.1)) = true := by decide +kernel

private theorem pass5076 : (mixedCheck b5076 || distinguishes numericPairs b5076) = true := by
  rw [show mixedCheck b5076 = true from (numericMixedCheck_eq b5076).symm.trans (by decide +kernel : numericMixedCheck b5076 = true), Bool.true_or]

def b5077 : Bucket := ([4414, 314, 1149], [[10, 6, 4, 3, 3, 2, 2, 1, 1, 1], [10, 7, 5, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs5077 : b5077.2.all (fun w => decide (numericShortKey w = b5077.1)) = true := by decide +kernel

private theorem pass5077 : (mixedCheck b5077 || distinguishes numericPairs b5077) = true := by
  rw [show mixedCheck b5077 = true from (numericMixedCheck_eq b5077).symm.trans (by decide +kernel : numericMixedCheck b5077 = true), Bool.true_or]

def chunk39 : List Bucket := [b4992, b4993, b4994, b4995, b4996, b4997, b4998, b4999, b5000, b5001, b5002, b5003, b5004, b5005, b5006, b5007, b5008, b5009, b5010, b5011, b5012, b5013, b5014, b5015, b5016, b5017, b5018, b5019, b5020, b5021, b5022, b5023, b5024, b5025, b5026, b5027, b5028, b5029, b5030, b5031, b5032, b5033, b5034, b5035, b5036, b5037, b5038, b5039, b5040, b5041, b5042, b5043, b5044, b5045, b5046, b5047, b5048, b5049, b5050, b5051, b5052, b5053, b5054, b5055, b5056, b5057, b5058, b5059, b5060, b5061, b5062, b5063, b5064, b5065, b5066, b5067, b5068, b5069, b5070, b5071, b5072, b5073, b5074, b5075, b5076, b5077]

theorem chunk39_checks : chunk39.all (fun g => mixedCheck g || distinguishes numericPairs g) = true := by
  simp only [chunk39, List.all_cons, List.all_nil, Bool.true_and, pass4992, pass4993, pass4994, pass4995, pass4996, pass4997, pass4998, pass4999, pass5000, pass5001, pass5002, pass5003, pass5004, pass5005, pass5006, pass5007, pass5008, pass5009, pass5010, pass5011, pass5012, pass5013, pass5014, pass5015, pass5016, pass5017, pass5018, pass5019, pass5020, pass5021, pass5022, pass5023, pass5024, pass5025, pass5026, pass5027, pass5028, pass5029, pass5030, pass5031, pass5032, pass5033, pass5034, pass5035, pass5036, pass5037, pass5038, pass5039, pass5040, pass5041, pass5042, pass5043, pass5044, pass5045, pass5046, pass5047, pass5048, pass5049, pass5050, pass5051, pass5052, pass5053, pass5054, pass5055, pass5056, pass5057, pass5058, pass5059, pass5060, pass5061, pass5062, pass5063, pass5064, pass5065, pass5066, pass5067, pass5068, pass5069, pass5070, pass5071, pass5072, pass5073, pass5074, pass5075, pass5076, pass5077]

theorem chunk39_keys : chunk39.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk39, List.all_cons, List.all_nil, Bool.true_and, hs4992, hs4993, hs4994, hs4995, hs4996, hs4997, hs4998, hs4999, hs5000, hs5001, hs5002, hs5003, hs5004, hs5005, hs5006, hs5007, hs5008, hs5009, hs5010, hs5011, hs5012, hs5013, hs5014, hs5015, hs5016, hs5017, hs5018, hs5019, hs5020, hs5021, hs5022, hs5023, hs5024, hs5025, hs5026, hs5027, hs5028, hs5029, hs5030, hs5031, hs5032, hs5033, hs5034, hs5035, hs5036, hs5037, hs5038, hs5039, hs5040, hs5041, hs5042, hs5043, hs5044, hs5045, hs5046, hs5047, hs5048, hs5049, hs5050, hs5051, hs5052, hs5053, hs5054, hs5055, hs5056, hs5057, hs5058, hs5059, hs5060, hs5061, hs5062, hs5063, hs5064, hs5065, hs5066, hs5067, hs5068, hs5069, hs5070, hs5071, hs5072, hs5073, hs5074, hs5075, hs5076, hs5077]

end AllDiagrams.NumericCompact33
