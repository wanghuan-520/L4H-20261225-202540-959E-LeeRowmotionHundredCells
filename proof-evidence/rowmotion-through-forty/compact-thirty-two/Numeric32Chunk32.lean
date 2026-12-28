import SingletonReturn

namespace AllDiagrams.NumericCompact32

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b4096 : Bucket := ([3351, 292, 1006], [[10, 5, 5, 3, 3, 2, 1, 1, 1, 1], [10, 6, 5, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs4096 : b4096.2.all (fun w => decide (numericShortKey w = b4096.1)) = true := by decide +kernel

private theorem baseline4096 : (mixedCheck b4096 || distinguishes numericPairs b4096) = true := by
  rw [show mixedCheck b4096 = true from (numericMixedCheck_eq b4096).symm.trans (by decide +kernel : numericMixedCheck b4096 = true), Bool.true_or]

private theorem pass4096 : (mixedCheck b4096 || distinguishes numericPairs b4096 || distinguishes (singletonReturnKey 26) b4096) = true := by
  rw [baseline4096, Bool.true_or]

def b4097 : Bucket := ([3351, 293, 1008], [[10, 5, 5, 3, 2, 2, 2, 1, 1, 1], [10, 7, 4, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs4097 : b4097.2.all (fun w => decide (numericShortKey w = b4097.1)) = true := by decide +kernel

private theorem baseline4097 : (mixedCheck b4097 || distinguishes numericPairs b4097) = true := by
  rw [show mixedCheck b4097 = true from (numericMixedCheck_eq b4097).symm.trans (by decide +kernel : numericMixedCheck b4097 = true), Bool.true_or]

private theorem pass4097 : (mixedCheck b4097 || distinguishes numericPairs b4097 || distinguishes (singletonReturnKey 26) b4097) = true := by
  rw [baseline4097, Bool.true_or]

def b4098 : Bucket := ([3351, 296, 1026], [[10, 5, 5, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs4098 : b4098.2.all (fun w => decide (numericShortKey w = b4098.1)) = true := by decide +kernel

private theorem baseline4098 : (mixedCheck b4098 || distinguishes numericPairs b4098) = true := by
  rw [show mixedCheck b4098 = true from (numericMixedCheck_eq b4098).symm.trans (by decide +kernel : numericMixedCheck b4098 = true), Bool.true_or]

private theorem pass4098 : (mixedCheck b4098 || distinguishes numericPairs b4098 || distinguishes (singletonReturnKey 26) b4098) = true := by
  rw [baseline4098, Bool.true_or]

def b4099 : Bucket := ([3356, 288, 976], [[8, 6, 4, 4, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs4099 : b4099.2.all (fun w => decide (numericShortKey w = b4099.1)) = true := by decide +kernel

private theorem baseline4099 : (mixedCheck b4099 || distinguishes numericPairs b4099) = true := by
  rw [show mixedCheck b4099 = true from (numericMixedCheck_eq b4099).symm.trans (by decide +kernel : numericMixedCheck b4099 = true), Bool.true_or]

private theorem pass4099 : (mixedCheck b4099 || distinguishes numericPairs b4099 || distinguishes (singletonReturnKey 26) b4099) = true := by
  rw [baseline4099, Bool.true_or]

def b4100 : Bucket := ([3361, 287, 973], [[9, 6, 4, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs4100 : b4100.2.all (fun w => decide (numericShortKey w = b4100.1)) = true := by decide +kernel

private theorem baseline4100 : (mixedCheck b4100 || distinguishes numericPairs b4100) = true := by
  rw [show mixedCheck b4100 = true from (numericMixedCheck_eq b4100).symm.trans (by decide +kernel : numericMixedCheck b4100 = true), Bool.true_or]

private theorem pass4100 : (mixedCheck b4100 || distinguishes numericPairs b4100 || distinguishes (singletonReturnKey 26) b4100) = true := by
  rw [baseline4100, Bool.true_or]

def b4101 : Bucket := ([3362, 289, 971], [[8, 7, 5, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs4101 : b4101.2.all (fun w => decide (numericShortKey w = b4101.1)) = true := by decide +kernel

private theorem baseline4101 : (mixedCheck b4101 || distinguishes numericPairs b4101) = true := by
  rw [show mixedCheck b4101 = true from (numericMixedCheck_eq b4101).symm.trans (by decide +kernel : numericMixedCheck b4101 = true), Bool.true_or]

private theorem pass4101 : (mixedCheck b4101 || distinguishes numericPairs b4101 || distinguishes (singletonReturnKey 26) b4101) = true := by
  rw [baseline4101, Bool.true_or]

def b4102 : Bucket := ([3366, 283, 945], [[9, 6, 4, 3, 3, 3, 2, 1, 1], [9, 7, 6, 3, 2, 2, 1, 1, 1]])

private theorem hs4102 : b4102.2.all (fun w => decide (numericShortKey w = b4102.1)) = true := by decide +kernel

private theorem baseline4102 : (mixedCheck b4102 || distinguishes numericPairs b4102) = true := by
  rw [show mixedCheck b4102 = true from (numericMixedCheck_eq b4102).symm.trans (by decide +kernel : numericMixedCheck b4102 = true), Bool.true_or]

private theorem pass4102 : (mixedCheck b4102 || distinguishes numericPairs b4102 || distinguishes (singletonReturnKey 26) b4102) = true := by
  rw [baseline4102, Bool.true_or]

def b4103 : Bucket := ([3367, 292, 992], [[9, 7, 5, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs4103 : b4103.2.all (fun w => decide (numericShortKey w = b4103.1)) = true := by decide +kernel

private theorem baseline4103 : (mixedCheck b4103 || distinguishes numericPairs b4103) = true := by
  rw [show mixedCheck b4103 = true from (numericMixedCheck_eq b4103).symm.trans (by decide +kernel : numericMixedCheck b4103 = true), Bool.true_or]

private theorem pass4103 : (mixedCheck b4103 || distinguishes numericPairs b4103 || distinguishes (singletonReturnKey 26) b4103) = true := by
  rw [baseline4103, Bool.true_or]

def b4104 : Bucket := ([3368, 291, 983], [[8, 6, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs4104 : b4104.2.all (fun w => decide (numericShortKey w = b4104.1)) = true := by decide +kernel

private theorem baseline4104 : (mixedCheck b4104 || distinguishes numericPairs b4104) = true := by
  rw [show mixedCheck b4104 = true from (numericMixedCheck_eq b4104).symm.trans (by decide +kernel : numericMixedCheck b4104 = true), Bool.true_or]

private theorem pass4104 : (mixedCheck b4104 || distinguishes numericPairs b4104 || distinguishes (singletonReturnKey 26) b4104) = true := by
  rw [baseline4104, Bool.true_or]

def b4105 : Bucket := ([3370, 286, 955], [[8, 7, 5, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs4105 : b4105.2.all (fun w => decide (numericShortKey w = b4105.1)) = true := by decide +kernel

private theorem baseline4105 : (mixedCheck b4105 || distinguishes numericPairs b4105) = true := by
  rw [show mixedCheck b4105 = true from (numericMixedCheck_eq b4105).symm.trans (by decide +kernel : numericMixedCheck b4105 = true), Bool.true_or]

private theorem pass4105 : (mixedCheck b4105 || distinguishes numericPairs b4105 || distinguishes (singletonReturnKey 26) b4105) = true := by
  rw [baseline4105, Bool.true_or]

def b4106 : Bucket := ([3370, 290, 993], [[9, 5, 4, 4, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs4106 : b4106.2.all (fun w => decide (numericShortKey w = b4106.1)) = true := by decide +kernel

private theorem baseline4106 : (mixedCheck b4106 || distinguishes numericPairs b4106) = true := by
  rw [show mixedCheck b4106 = true from (numericMixedCheck_eq b4106).symm.trans (by decide +kernel : numericMixedCheck b4106 = true), Bool.true_or]

private theorem pass4106 : (mixedCheck b4106 || distinguishes numericPairs b4106 || distinguishes (singletonReturnKey 26) b4106) = true := by
  rw [baseline4106, Bool.true_or]

def b4107 : Bucket := ([3371, 285, 963], [[8, 5, 4, 4, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs4107 : b4107.2.all (fun w => decide (numericShortKey w = b4107.1)) = true := by decide +kernel

private theorem baseline4107 : (mixedCheck b4107 || distinguishes numericPairs b4107) = true := by
  rw [show mixedCheck b4107 = true from (numericMixedCheck_eq b4107).symm.trans (by decide +kernel : numericMixedCheck b4107 = true), Bool.true_or]

private theorem pass4107 : (mixedCheck b4107 || distinguishes numericPairs b4107 || distinguishes (singletonReturnKey 26) b4107) = true := by
  rw [baseline4107, Bool.true_or]

def b4108 : Bucket := ([3375, 287, 967], [[8, 6, 5, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs4108 : b4108.2.all (fun w => decide (numericShortKey w = b4108.1)) = true := by decide +kernel

private theorem baseline4108 : (mixedCheck b4108 || distinguishes numericPairs b4108) = true := by
  rw [show mixedCheck b4108 = true from (numericMixedCheck_eq b4108).symm.trans (by decide +kernel : numericMixedCheck b4108 = true), Bool.true_or]

private theorem pass4108 : (mixedCheck b4108 || distinguishes numericPairs b4108 || distinguishes (singletonReturnKey 26) b4108) = true := by
  rw [baseline4108, Bool.true_or]

def b4109 : Bucket := ([3375, 291, 995], [[9, 5, 4, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs4109 : b4109.2.all (fun w => decide (numericShortKey w = b4109.1)) = true := by decide +kernel

private theorem baseline4109 : (mixedCheck b4109 || distinguishes numericPairs b4109) = true := by
  rw [show mixedCheck b4109 = true from (numericMixedCheck_eq b4109).symm.trans (by decide +kernel : numericMixedCheck b4109 = true), Bool.true_or]

private theorem pass4109 : (mixedCheck b4109 || distinguishes numericPairs b4109 || distinguishes (singletonReturnKey 26) b4109) = true := by
  rw [baseline4109, Bool.true_or]

def b4110 : Bucket := ([3378, 290, 978], [[8, 7, 4, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs4110 : b4110.2.all (fun w => decide (numericShortKey w = b4110.1)) = true := by decide +kernel

private theorem baseline4110 : (mixedCheck b4110 || distinguishes numericPairs b4110) = true := by
  rw [show mixedCheck b4110 = true from (numericMixedCheck_eq b4110).symm.trans (by decide +kernel : numericMixedCheck b4110 = true), Bool.true_or]

private theorem pass4110 : (mixedCheck b4110 || distinguishes numericPairs b4110 || distinguishes (singletonReturnKey 26) b4110) = true := by
  rw [baseline4110, Bool.true_or]

def b4111 : Bucket := ([3383, 288, 983], [[9, 5, 5, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs4111 : b4111.2.all (fun w => decide (numericShortKey w = b4111.1)) = true := by decide +kernel

private theorem baseline4111 : (mixedCheck b4111 || distinguishes numericPairs b4111) = true := by
  rw [show mixedCheck b4111 = true from (numericMixedCheck_eq b4111).symm.trans (by decide +kernel : numericMixedCheck b4111 = true), Bool.true_or]

private theorem pass4111 : (mixedCheck b4111 || distinguishes numericPairs b4111 || distinguishes (singletonReturnKey 26) b4111) = true := by
  rw [baseline4111, Bool.true_or]

def b4112 : Bucket := ([3384, 288, 972], [[8, 6, 4, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs4112 : b4112.2.all (fun w => decide (numericShortKey w = b4112.1)) = true := by decide +kernel

private theorem baseline4112 : (mixedCheck b4112 || distinguishes numericPairs b4112) = true := by
  rw [show mixedCheck b4112 = true from (numericMixedCheck_eq b4112).symm.trans (by decide +kernel : numericMixedCheck b4112 = true), Bool.true_or]

private theorem pass4112 : (mixedCheck b4112 || distinguishes numericPairs b4112 || distinguishes (singletonReturnKey 26) b4112) = true := by
  rw [baseline4112, Bool.true_or]

def b4113 : Bucket := ([3384, 290, 978], [[9, 8, 4, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs4113 : b4113.2.all (fun w => decide (numericShortKey w = b4113.1)) = true := by decide +kernel

private theorem baseline4113 : (mixedCheck b4113 || distinguishes numericPairs b4113) = true := by
  rw [show mixedCheck b4113 = true from (numericMixedCheck_eq b4113).symm.trans (by decide +kernel : numericMixedCheck b4113 = true), Bool.true_or]

private theorem pass4113 : (mixedCheck b4113 || distinguishes numericPairs b4113 || distinguishes (singletonReturnKey 26) b4113) = true := by
  rw [baseline4113, Bool.true_or]

def b4114 : Bucket := ([3387, 287, 972], [[9, 5, 4, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs4114 : b4114.2.all (fun w => decide (numericShortKey w = b4114.1)) = true := by decide +kernel

private theorem baseline4114 : (mixedCheck b4114 || distinguishes numericPairs b4114) = true := by
  rw [show mixedCheck b4114 = true from (numericMixedCheck_eq b4114).symm.trans (by decide +kernel : numericMixedCheck b4114 = true), Bool.true_or]

private theorem pass4114 : (mixedCheck b4114 || distinguishes numericPairs b4114 || distinguishes (singletonReturnKey 26) b4114) = true := by
  rw [baseline4114, Bool.true_or]

def b4115 : Bucket := ([3387, 299, 1035], [[10, 6, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4115 : b4115.2.all (fun w => decide (numericShortKey w = b4115.1)) = true := by decide +kernel

private theorem baseline4115 : (mixedCheck b4115 || distinguishes numericPairs b4115) = true := by
  rw [show mixedCheck b4115 = true from (numericMixedCheck_eq b4115).symm.trans (by decide +kernel : numericMixedCheck b4115 = true), Bool.true_or]

private theorem pass4115 : (mixedCheck b4115 || distinguishes numericPairs b4115 || distinguishes (singletonReturnKey 26) b4115) = true := by
  rw [baseline4115, Bool.true_or]

def b4116 : Bucket := ([3389, 285, 953], [[9, 6, 4, 3, 3, 2, 2, 2, 1], [9, 8, 5, 3, 2, 2, 1, 1, 1]])

private theorem hs4116 : b4116.2.all (fun w => decide (numericShortKey w = b4116.1)) = true := by decide +kernel

private theorem baseline4116 : (mixedCheck b4116 || distinguishes numericPairs b4116) = true := by
  rw [show mixedCheck b4116 = true from (numericMixedCheck_eq b4116).symm.trans (by decide +kernel : numericMixedCheck b4116 = true), Bool.true_or]

private theorem pass4116 : (mixedCheck b4116 || distinguishes numericPairs b4116 || distinguishes (singletonReturnKey 26) b4116) = true := by
  rw [baseline4116, Bool.true_or]

def b4117 : Bucket := ([3391, 285, 955], [[8, 7, 5, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs4117 : b4117.2.all (fun w => decide (numericShortKey w = b4117.1)) = true := by decide +kernel

private theorem baseline4117 : (mixedCheck b4117 || distinguishes numericPairs b4117) = true := by
  rw [show mixedCheck b4117 = true from (numericMixedCheck_eq b4117).symm.trans (by decide +kernel : numericMixedCheck b4117 = true), Bool.true_or]

private theorem pass4117 : (mixedCheck b4117 || distinguishes numericPairs b4117 || distinguishes (singletonReturnKey 26) b4117) = true := by
  rw [baseline4117, Bool.true_or]

def b4118 : Bucket := ([3396, 294, 1014], [[9, 5, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs4118 : b4118.2.all (fun w => decide (numericShortKey w = b4118.1)) = true := by decide +kernel

private theorem baseline4118 : (mixedCheck b4118 || distinguishes numericPairs b4118) = true := by
  rw [show mixedCheck b4118 = true from (numericMixedCheck_eq b4118).symm.trans (by decide +kernel : numericMixedCheck b4118 = true), Bool.true_or]

private theorem pass4118 : (mixedCheck b4118 || distinguishes numericPairs b4118 || distinguishes (singletonReturnKey 26) b4118) = true := by
  rw [baseline4118, Bool.true_or]

def b4119 : Bucket := ([3398, 284, 953], [[8, 6, 5, 4, 2, 2, 2, 1, 1, 1]])

private theorem hs4119 : b4119.2.all (fun w => decide (numericShortKey w = b4119.1)) = true := by decide +kernel

private theorem baseline4119 : (mixedCheck b4119 || distinguishes numericPairs b4119) = true := by
  rw [show mixedCheck b4119 = true from (numericMixedCheck_eq b4119).symm.trans (by decide +kernel : numericMixedCheck b4119 = true), Bool.true_or]

private theorem pass4119 : (mixedCheck b4119 || distinguishes numericPairs b4119 || distinguishes (singletonReturnKey 26) b4119) = true := by
  rw [baseline4119, Bool.true_or]

def b4120 : Bucket := ([3398, 291, 1000], [[10, 5, 4, 4, 3, 2, 1, 1, 1, 1], [10, 6, 5, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs4120 : b4120.2.all (fun w => decide (numericShortKey w = b4120.1)) = true := by decide +kernel

private theorem baseline4120 : (mixedCheck b4120 || distinguishes numericPairs b4120) = true := by
  rw [show mixedCheck b4120 = true from (numericMixedCheck_eq b4120).symm.trans (by decide +kernel : numericMixedCheck b4120 = true), Bool.true_or]

private theorem pass4120 : (mixedCheck b4120 || distinguishes numericPairs b4120 || distinguishes (singletonReturnKey 26) b4120) = true := by
  rw [baseline4120, Bool.true_or]

def b4121 : Bucket := ([3403, 289, 986], [[8, 5, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs4121 : b4121.2.all (fun w => decide (numericShortKey w = b4121.1)) = true := by decide +kernel

private theorem baseline4121 : (mixedCheck b4121 || distinguishes numericPairs b4121) = true := by
  rw [show mixedCheck b4121 = true from (numericMixedCheck_eq b4121).symm.trans (by decide +kernel : numericMixedCheck b4121 = true), Bool.true_or]

private theorem pass4121 : (mixedCheck b4121 || distinguishes numericPairs b4121 || distinguishes (singletonReturnKey 26) b4121) = true := by
  rw [baseline4121, Bool.true_or]

def b4122 : Bucket := ([3411, 284, 951], [[8, 6, 4, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs4122 : b4122.2.all (fun w => decide (numericShortKey w = b4122.1)) = true := by decide +kernel

private theorem baseline4122 : (mixedCheck b4122 || distinguishes numericPairs b4122) = true := by
  rw [show mixedCheck b4122 = true from (numericMixedCheck_eq b4122).symm.trans (by decide +kernel : numericMixedCheck b4122 = true), Bool.true_or]

private theorem pass4122 : (mixedCheck b4122 || distinguishes numericPairs b4122 || distinguishes (singletonReturnKey 26) b4122) = true := by
  rw [baseline4122, Bool.true_or]

def b4123 : Bucket := ([3412, 286, 959], [[8, 7, 4, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs4123 : b4123.2.all (fun w => decide (numericShortKey w = b4123.1)) = true := by decide +kernel

private theorem baseline4123 : (mixedCheck b4123 || distinguishes numericPairs b4123) = true := by
  rw [show mixedCheck b4123 = true from (numericMixedCheck_eq b4123).symm.trans (by decide +kernel : numericMixedCheck b4123 = true), Bool.true_or]

private theorem pass4123 : (mixedCheck b4123 || distinguishes numericPairs b4123 || distinguishes (singletonReturnKey 26) b4123) = true := by
  rw [baseline4123, Bool.true_or]

def b4124 : Bucket := ([3412, 291, 991], [[8, 6, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs4124 : b4124.2.all (fun w => decide (numericShortKey w = b4124.1)) = true := by decide +kernel

private theorem baseline4124 : (mixedCheck b4124 || distinguishes numericPairs b4124) = true := by
  rw [show mixedCheck b4124 = true from (numericMixedCheck_eq b4124).symm.trans (by decide +kernel : numericMixedCheck b4124 = true), Bool.true_or]

private theorem pass4124 : (mixedCheck b4124 || distinguishes numericPairs b4124 || distinguishes (singletonReturnKey 26) b4124) = true := by
  rw [baseline4124, Bool.true_or]

def b4125 : Bucket := ([3413, 279, 922], [[8, 7, 5, 4, 3, 2, 1, 1, 1]])

private theorem hs4125 : b4125.2.all (fun w => decide (numericShortKey w = b4125.1)) = true := by decide +kernel

private theorem baseline4125 : (mixedCheck b4125 || distinguishes numericPairs b4125) = true := by
  rw [show mixedCheck b4125 = true from (numericMixedCheck_eq b4125).symm.trans (by decide +kernel : numericMixedCheck b4125 = true), Bool.true_or]

private theorem pass4125 : (mixedCheck b4125 || distinguishes numericPairs b4125 || distinguishes (singletonReturnKey 26) b4125) = true := by
  rw [baseline4125, Bool.true_or]

def b4126 : Bucket := ([3417, 287, 973], [[8, 6, 4, 4, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs4126 : b4126.2.all (fun w => decide (numericShortKey w = b4126.1)) = true := by decide +kernel

private theorem baseline4126 : (mixedCheck b4126 || distinguishes numericPairs b4126) = true := by
  rw [show mixedCheck b4126 = true from (numericMixedCheck_eq b4126).symm.trans (by decide +kernel : numericMixedCheck b4126 = true), Bool.true_or]

private theorem pass4126 : (mixedCheck b4126 || distinguishes numericPairs b4126 || distinguishes (singletonReturnKey 26) b4126) = true := by
  rw [baseline4126, Bool.true_or]

def b4127 : Bucket := ([3443, 299, 1043], [[10, 5, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs4127 : b4127.2.all (fun w => decide (numericShortKey w = b4127.1)) = true := by decide +kernel

private theorem baseline4127 : (mixedCheck b4127 || distinguishes numericPairs b4127) = true := by
  rw [show mixedCheck b4127 = true from (numericMixedCheck_eq b4127).symm.trans (by decide +kernel : numericMixedCheck b4127 = true), Bool.true_or]

private theorem pass4127 : (mixedCheck b4127 || distinguishes numericPairs b4127 || distinguishes (singletonReturnKey 26) b4127) = true := by
  rw [baseline4127, Bool.true_or]

def b4128 : Bucket := ([3446, 296, 1026], [[10, 6, 5, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs4128 : b4128.2.all (fun w => decide (numericShortKey w = b4128.1)) = true := by decide +kernel

private theorem baseline4128 : (mixedCheck b4128 || distinguishes numericPairs b4128) = true := by
  rw [show mixedCheck b4128 = true from (numericMixedCheck_eq b4128).symm.trans (by decide +kernel : numericMixedCheck b4128 = true), Bool.true_or]

private theorem pass4128 : (mixedCheck b4128 || distinguishes numericPairs b4128 || distinguishes (singletonReturnKey 26) b4128) = true := by
  rw [baseline4128, Bool.true_or]

def b4129 : Bucket := ([3455, 287, 980], [[9, 5, 4, 4, 3, 2, 2, 1, 1, 1]])

private theorem hs4129 : b4129.2.all (fun w => decide (numericShortKey w = b4129.1)) = true := by decide +kernel

private theorem baseline4129 : (mixedCheck b4129 || distinguishes numericPairs b4129) = true := by
  rw [show mixedCheck b4129 = true from (numericMixedCheck_eq b4129).symm.trans (by decide +kernel : numericMixedCheck b4129 = true), Bool.true_or]

private theorem pass4129 : (mixedCheck b4129 || distinguishes numericPairs b4129 || distinguishes (singletonReturnKey 26) b4129) = true := by
  rw [baseline4129, Bool.true_or]

def b4130 : Bucket := ([3457, 288, 978], [[8, 6, 5, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs4130 : b4130.2.all (fun w => decide (numericShortKey w = b4130.1)) = true := by decide +kernel

private theorem baseline4130 : (mixedCheck b4130 || distinguishes numericPairs b4130) = true := by
  rw [show mixedCheck b4130 = true from (numericMixedCheck_eq b4130).symm.trans (by decide +kernel : numericMixedCheck b4130 = true), Bool.true_or]

private theorem pass4130 : (mixedCheck b4130 || distinguishes numericPairs b4130 || distinguishes (singletonReturnKey 26) b4130) = true := by
  rw [baseline4130, Bool.true_or]

def b4131 : Bucket := ([3462, 290, 994], [[9, 7, 4, 4, 2, 2, 1, 1, 1, 1]])

private theorem hs4131 : b4131.2.all (fun w => decide (numericShortKey w = b4131.1)) = true := by decide +kernel

private theorem baseline4131 : (mixedCheck b4131 || distinguishes numericPairs b4131) = true := by
  rw [show mixedCheck b4131 = true from (numericMixedCheck_eq b4131).symm.trans (by decide +kernel : numericMixedCheck b4131 = true), Bool.true_or]

private theorem pass4131 : (mixedCheck b4131 || distinguishes numericPairs b4131 || distinguishes (singletonReturnKey 26) b4131) = true := by
  rw [baseline4131, Bool.true_or]

def b4132 : Bucket := ([3465, 295, 1024], [[9, 5, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs4132 : b4132.2.all (fun w => decide (numericShortKey w = b4132.1)) = true := by decide +kernel

private theorem baseline4132 : (mixedCheck b4132 || distinguishes numericPairs b4132) = true := by
  rw [show mixedCheck b4132 = true from (numericMixedCheck_eq b4132).symm.trans (by decide +kernel : numericMixedCheck b4132 = true), Bool.true_or]

private theorem pass4132 : (mixedCheck b4132 || distinguishes numericPairs b4132 || distinguishes (singletonReturnKey 26) b4132) = true := by
  rw [baseline4132, Bool.true_or]

def b4133 : Bucket := ([3465, 297, 1030], [[10, 7, 4, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs4133 : b4133.2.all (fun w => decide (numericShortKey w = b4133.1)) = true := by decide +kernel

private theorem baseline4133 : (mixedCheck b4133 || distinguishes numericPairs b4133) = true := by
  rw [show mixedCheck b4133 = true from (numericMixedCheck_eq b4133).symm.trans (by decide +kernel : numericMixedCheck b4133 = true), Bool.true_or]

private theorem pass4133 : (mixedCheck b4133 || distinguishes numericPairs b4133 || distinguishes (singletonReturnKey 26) b4133) = true := by
  rw [baseline4133, Bool.true_or]

def b4134 : Bucket := ([3471, 289, 982], [[8, 6, 5, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs4134 : b4134.2.all (fun w => decide (numericShortKey w = b4134.1)) = true := by decide +kernel

private theorem baseline4134 : (mixedCheck b4134 || distinguishes numericPairs b4134) = true := by
  rw [show mixedCheck b4134 = true from (numericMixedCheck_eq b4134).symm.trans (by decide +kernel : numericMixedCheck b4134 = true), Bool.true_or]

private theorem pass4134 : (mixedCheck b4134 || distinguishes numericPairs b4134 || distinguishes (singletonReturnKey 26) b4134) = true := by
  rw [baseline4134, Bool.true_or]

def b4135 : Bucket := ([3471, 300, 1050], [[11, 5, 4, 3, 2, 2, 1, 1, 1, 1, 1], [11, 6, 4, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs4135 : b4135.2.all (fun w => decide (numericShortKey w = b4135.1)) = true := by decide +kernel

private theorem baseline4135 : (mixedCheck b4135 || distinguishes numericPairs b4135) = true := by
  rw [show mixedCheck b4135 = true from (numericMixedCheck_eq b4135).symm.trans (by decide +kernel : numericMixedCheck b4135 = true), Bool.true_or]

private theorem pass4135 : (mixedCheck b4135 || distinguishes numericPairs b4135 || distinguishes (singletonReturnKey 26) b4135) = true := by
  rw [baseline4135, Bool.true_or]

def b4136 : Bucket := ([3472, 292, 1000], [[8, 6, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs4136 : b4136.2.all (fun w => decide (numericShortKey w = b4136.1)) = true := by decide +kernel

private theorem baseline4136 : (mixedCheck b4136 || distinguishes numericPairs b4136) = true := by
  rw [show mixedCheck b4136 = true from (numericMixedCheck_eq b4136).symm.trans (by decide +kernel : numericMixedCheck b4136 = true), Bool.true_or]

private theorem pass4136 : (mixedCheck b4136 || distinguishes numericPairs b4136 || distinguishes (singletonReturnKey 26) b4136) = true := by
  rw [baseline4136, Bool.true_or]

def b4137 : Bucket := ([3482, 285, 965], [[9, 6, 5, 4, 2, 2, 2, 1, 1], [9, 7, 4, 4, 3, 2, 1, 1, 1]])

private theorem hs4137 : b4137.2.all (fun w => decide (numericShortKey w = b4137.1)) = true := by decide +kernel

private theorem baseline4137 : (mixedCheck b4137 || distinguishes numericPairs b4137) = true := by
  rw [show mixedCheck b4137 = true from (numericMixedCheck_eq b4137).symm.trans (by decide +kernel : numericMixedCheck b4137 = true), Bool.true_or]

private theorem pass4137 : (mixedCheck b4137 || distinguishes numericPairs b4137 || distinguishes (singletonReturnKey 26) b4137) = true := by
  rw [baseline4137, Bool.true_or]

def b4138 : Bucket := ([3487, 296, 1032], [[10, 5, 4, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs4138 : b4138.2.all (fun w => decide (numericShortKey w = b4138.1)) = true := by decide +kernel

private theorem baseline4138 : (mixedCheck b4138 || distinguishes numericPairs b4138) = true := by
  rw [show mixedCheck b4138 = true from (numericMixedCheck_eq b4138).symm.trans (by decide +kernel : numericMixedCheck b4138 = true), Bool.true_or]

private theorem pass4138 : (mixedCheck b4138 || distinguishes numericPairs b4138 || distinguishes (singletonReturnKey 26) b4138) = true := by
  rw [baseline4138, Bool.true_or]

def b4139 : Bucket := ([3497, 290, 989], [[9, 6, 4, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs4139 : b4139.2.all (fun w => decide (numericShortKey w = b4139.1)) = true := by decide +kernel

private theorem baseline4139 : (mixedCheck b4139 || distinguishes numericPairs b4139) = true := by
  rw [show mixedCheck b4139 = true from (numericMixedCheck_eq b4139).symm.trans (by decide +kernel : numericMixedCheck b4139 = true), Bool.true_or]

private theorem pass4139 : (mixedCheck b4139 || distinguishes numericPairs b4139 || distinguishes (singletonReturnKey 26) b4139) = true := by
  rw [baseline4139, Bool.true_or]

def b4140 : Bucket := ([3502, 293, 1015], [[9, 6, 4, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs4140 : b4140.2.all (fun w => decide (numericShortKey w = b4140.1)) = true := by decide +kernel

private theorem baseline4140 : (mixedCheck b4140 || distinguishes numericPairs b4140) = true := by
  rw [show mixedCheck b4140 = true from (numericMixedCheck_eq b4140).symm.trans (by decide +kernel : numericMixedCheck b4140 = true), Bool.true_or]

private theorem pass4140 : (mixedCheck b4140 || distinguishes numericPairs b4140 || distinguishes (singletonReturnKey 26) b4140) = true := by
  rw [baseline4140, Bool.true_or]

def b4141 : Bucket := ([3503, 279, 927], [[8, 6, 5, 4, 3, 2, 2, 1, 1]])

private theorem hs4141 : b4141.2.all (fun w => decide (numericShortKey w = b4141.1)) = true := by decide +kernel

private theorem baseline4141 : (mixedCheck b4141 || distinguishes numericPairs b4141) = true := by
  rw [show mixedCheck b4141 = true from (numericMixedCheck_eq b4141).symm.trans (by decide +kernel : numericMixedCheck b4141 = true), Bool.true_or]

private theorem pass4141 : (mixedCheck b4141 || distinguishes numericPairs b4141 || distinguishes (singletonReturnKey 26) b4141) = true := by
  rw [baseline4141, Bool.true_or]

def b4142 : Bucket := ([3510, 284, 961], [[8, 6, 4, 4, 3, 2, 2, 1, 1, 1]])

private theorem hs4142 : b4142.2.all (fun w => decide (numericShortKey w = b4142.1)) = true := by decide +kernel

private theorem baseline4142 : (mixedCheck b4142 || distinguishes numericPairs b4142) = true := by
  rw [show mixedCheck b4142 = true from (numericMixedCheck_eq b4142).symm.trans (by decide +kernel : numericMixedCheck b4142 = true), Bool.true_or]

private theorem pass4142 : (mixedCheck b4142 || distinguishes numericPairs b4142 || distinguishes (singletonReturnKey 26) b4142) = true := by
  rw [baseline4142, Bool.true_or]

def b4143 : Bucket := ([3515, 290, 999], [[9, 6, 4, 4, 2, 2, 2, 1, 1, 1]])

private theorem hs4143 : b4143.2.all (fun w => decide (numericShortKey w = b4143.1)) = true := by decide +kernel

private theorem baseline4143 : (mixedCheck b4143 || distinguishes numericPairs b4143) = true := by
  rw [show mixedCheck b4143 = true from (numericMixedCheck_eq b4143).symm.trans (by decide +kernel : numericMixedCheck b4143 = true), Bool.true_or]

private theorem pass4143 : (mixedCheck b4143 || distinguishes numericPairs b4143 || distinguishes (singletonReturnKey 26) b4143) = true := by
  rw [baseline4143, Bool.true_or]

def b4144 : Bucket := ([3535, 285, 965], [[8, 6, 5, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs4144 : b4144.2.all (fun w => decide (numericShortKey w = b4144.1)) = true := by decide +kernel

private theorem baseline4144 : (mixedCheck b4144 || distinguishes numericPairs b4144) = true := by
  rw [show mixedCheck b4144 = true from (numericMixedCheck_eq b4144).symm.trans (by decide +kernel : numericMixedCheck b4144 = true), Bool.true_or]

private theorem pass4144 : (mixedCheck b4144 || distinguishes numericPairs b4144 || distinguishes (singletonReturnKey 26) b4144) = true := by
  rw [baseline4144, Bool.true_or]

def b4145 : Bucket := ([3535, 297, 1039], [[10, 5, 4, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs4145 : b4145.2.all (fun w => decide (numericShortKey w = b4145.1)) = true := by decide +kernel

private theorem baseline4145 : (mixedCheck b4145 || distinguishes numericPairs b4145) = true := by
  rw [show mixedCheck b4145 = true from (numericMixedCheck_eq b4145).symm.trans (by decide +kernel : numericMixedCheck b4145 = true), Bool.true_or]

private theorem pass4145 : (mixedCheck b4145 || distinguishes numericPairs b4145 || distinguishes (singletonReturnKey 26) b4145) = true := by
  rw [baseline4145, Bool.true_or]

def b4146 : Bucket := ([3536, 287, 972], [[9, 7, 4, 3, 3, 2, 2, 1, 1], [9, 7, 5, 3, 2, 2, 2, 1, 1]])

private theorem hs4146 : b4146.2.all (fun w => decide (numericShortKey w = b4146.1)) = true := by decide +kernel

private theorem baseline4146 : (mixedCheck b4146 || distinguishes numericPairs b4146) = true := by
  rw [show mixedCheck b4146 = true from (numericMixedCheck_eq b4146).symm.trans (by decide +kernel : numericMixedCheck b4146 = true), Bool.true_or]

private theorem pass4146 : (mixedCheck b4146 || distinguishes numericPairs b4146 || distinguishes (singletonReturnKey 26) b4146) = true := by
  rw [baseline4146, Bool.true_or]

def b4147 : Bucket := ([3542, 283, 955], [[8, 6, 5, 4, 3, 2, 1, 1, 1, 1]])

private theorem hs4147 : b4147.2.all (fun w => decide (numericShortKey w = b4147.1)) = true := by decide +kernel

private theorem baseline4147 : (mixedCheck b4147 || distinguishes numericPairs b4147) = true := by
  rw [show mixedCheck b4147 = true from (numericMixedCheck_eq b4147).symm.trans (by decide +kernel : numericMixedCheck b4147 = true), Bool.true_or]

private theorem pass4147 : (mixedCheck b4147 || distinguishes numericPairs b4147 || distinguishes (singletonReturnKey 26) b4147) = true := by
  rw [baseline4147, Bool.true_or]

def b4148 : Bucket := ([3549, 293, 1016], [[10, 5, 4, 3, 3, 2, 2, 1, 1, 1], [10, 7, 5, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs4148 : b4148.2.all (fun w => decide (numericShortKey w = b4148.1)) = true := by decide +kernel

private theorem baseline4148 : (mixedCheck b4148 || distinguishes numericPairs b4148) = true := by
  rw [show mixedCheck b4148 = true from (numericMixedCheck_eq b4148).symm.trans (by decide +kernel : numericMixedCheck b4148 = true), Bool.true_or]

private theorem pass4148 : (mixedCheck b4148 || distinguishes numericPairs b4148 || distinguishes (singletonReturnKey 26) b4148) = true := by
  rw [baseline4148, Bool.true_or]

def b4149 : Bucket := ([3557, 285, 969], [[9, 6, 4, 4, 3, 2, 2, 1, 1], [9, 7, 5, 4, 2, 2, 1, 1, 1]])

private theorem hs4149 : b4149.2.all (fun w => decide (numericShortKey w = b4149.1)) = true := by decide +kernel

private theorem baseline4149 : (mixedCheck b4149 || distinguishes numericPairs b4149) = true := by
  rw [show mixedCheck b4149 = true from (numericMixedCheck_eq b4149).symm.trans (by decide +kernel : numericMixedCheck b4149 = true), Bool.true_or]

private theorem pass4149 : (mixedCheck b4149 || distinguishes numericPairs b4149 || distinguishes (singletonReturnKey 26) b4149) = true := by
  rw [baseline4149, Bool.true_or]

def b4150 : Bucket := ([3561, 292, 1014], [[9, 5, 4, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs4150 : b4150.2.all (fun w => decide (numericShortKey w = b4150.1)) = true := by decide +kernel

private theorem baseline4150 : (mixedCheck b4150 || distinguishes numericPairs b4150) = true := by
  rw [show mixedCheck b4150 = true from (numericMixedCheck_eq b4150).symm.trans (by decide +kernel : numericMixedCheck b4150 = true), Bool.true_or]

private theorem pass4150 : (mixedCheck b4150 || distinguishes numericPairs b4150 || distinguishes (singletonReturnKey 26) b4150) = true := by
  rw [baseline4150, Bool.true_or]

def b4151 : Bucket := ([3584, 289, 992], [[8, 6, 4, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs4151 : b4151.2.all (fun w => decide (numericShortKey w = b4151.1)) = true := by decide +kernel

private theorem baseline4151 : (mixedCheck b4151 || distinguishes numericPairs b4151) = true := by
  rw [show mixedCheck b4151 = true from (numericMixedCheck_eq b4151).symm.trans (by decide +kernel : numericMixedCheck b4151 = true), Bool.true_or]

private theorem pass4151 : (mixedCheck b4151 || distinguishes numericPairs b4151 || distinguishes (singletonReturnKey 26) b4151) = true := by
  rw [baseline4151, Bool.true_or]

def b4152 : Bucket := ([3586, 294, 1028], [[10, 6, 4, 4, 2, 2, 1, 1, 1, 1]])

private theorem hs4152 : b4152.2.all (fun w => decide (numericShortKey w = b4152.1)) = true := by decide +kernel

private theorem baseline4152 : (mixedCheck b4152 || distinguishes numericPairs b4152) = true := by
  rw [show mixedCheck b4152 = true from (numericMixedCheck_eq b4152).symm.trans (by decide +kernel : numericMixedCheck b4152 = true), Bool.true_or]

private theorem pass4152 : (mixedCheck b4152 || distinguishes numericPairs b4152 || distinguishes (singletonReturnKey 26) b4152) = true := by
  rw [baseline4152, Bool.true_or]

def b4153 : Bucket := ([3597, 289, 997], [[9, 6, 5, 4, 2, 2, 1, 1, 1, 1]])

private theorem hs4153 : b4153.2.all (fun w => decide (numericShortKey w = b4153.1)) = true := by decide +kernel

private theorem baseline4153 : (mixedCheck b4153 || distinguishes numericPairs b4153) = true := by
  rw [show mixedCheck b4153 = true from (numericMixedCheck_eq b4153).symm.trans (by decide +kernel : numericMixedCheck b4153 = true), Bool.true_or]

private theorem pass4153 : (mixedCheck b4153 || distinguishes numericPairs b4153 || distinguishes (singletonReturnKey 26) b4153) = true := by
  rw [baseline4153, Bool.true_or]

def b4154 : Bucket := ([3602, 286, 975], [[9, 6, 5, 3, 3, 2, 2, 1, 1], [9, 7, 5, 3, 3, 2, 1, 1, 1]])

private theorem hs4154 : b4154.2.all (fun w => decide (numericShortKey w = b4154.1)) = true := by decide +kernel

private theorem baseline4154 : (mixedCheck b4154 || distinguishes numericPairs b4154) = true := by
  rw [show mixedCheck b4154 = true from (numericMixedCheck_eq b4154).symm.trans (by decide +kernel : numericMixedCheck b4154 = true), Bool.true_or]

private theorem pass4154 : (mixedCheck b4154 || distinguishes numericPairs b4154 || distinguishes (singletonReturnKey 26) b4154) = true := by
  rw [baseline4154, Bool.true_or]

def b4155 : Bucket := ([3605, 297, 1037], [[9, 6, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs4155 : b4155.2.all (fun w => decide (numericShortKey w = b4155.1)) = true := by decide +kernel

private theorem baseline4155 : (mixedCheck b4155 || distinguishes numericPairs b4155) = true := by
  rw [show mixedCheck b4155 = true from (numericMixedCheck_eq b4155).symm.trans (by decide +kernel : numericMixedCheck b4155 = true), Bool.true_or]

private theorem pass4155 : (mixedCheck b4155 || distinguishes numericPairs b4155 || distinguishes (singletonReturnKey 26) b4155) = true := by
  rw [baseline4155, Bool.true_or]

def b4156 : Bucket := ([3611, 289, 999], [[9, 6, 4, 4, 3, 2, 1, 1, 1, 1]])

private theorem hs4156 : b4156.2.all (fun w => decide (numericShortKey w = b4156.1)) = true := by decide +kernel

private theorem baseline4156 : (mixedCheck b4156 || distinguishes numericPairs b4156) = true := by
  rw [show mixedCheck b4156 = true from (numericMixedCheck_eq b4156).symm.trans (by decide +kernel : numericMixedCheck b4156 = true), Bool.true_or]

private theorem pass4156 : (mixedCheck b4156 || distinguishes numericPairs b4156 || distinguishes (singletonReturnKey 26) b4156) = true := by
  rw [baseline4156, Bool.true_or]

def b4157 : Bucket := ([3611, 291, 1004], [[9, 7, 4, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs4157 : b4157.2.all (fun w => decide (numericShortKey w = b4157.1)) = true := by decide +kernel

private theorem baseline4157 : (mixedCheck b4157 || distinguishes numericPairs b4157) = true := by
  rw [show mixedCheck b4157 = true from (numericMixedCheck_eq b4157).symm.trans (by decide +kernel : numericMixedCheck b4157 = true), Bool.true_or]

private theorem pass4157 : (mixedCheck b4157 || distinguishes numericPairs b4157 || distinguishes (singletonReturnKey 26) b4157) = true := by
  rw [baseline4157, Bool.true_or]

def b4158 : Bucket := ([3613, 295, 1024], [[9, 7, 4, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs4158 : b4158.2.all (fun w => decide (numericShortKey w = b4158.1)) = true := by decide +kernel

private theorem baseline4158 : (mixedCheck b4158 || distinguishes numericPairs b4158) = true := by
  rw [show mixedCheck b4158 = true from (numericMixedCheck_eq b4158).symm.trans (by decide +kernel : numericMixedCheck b4158 = true), Bool.true_or]

private theorem pass4158 : (mixedCheck b4158 || distinguishes numericPairs b4158 || distinguishes (singletonReturnKey 26) b4158) = true := by
  rw [baseline4158, Bool.true_or]

def b4159 : Bucket := ([3614, 292, 1006], [[9, 7, 4, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs4159 : b4159.2.all (fun w => decide (numericShortKey w = b4159.1)) = true := by decide +kernel

private theorem baseline4159 : (mixedCheck b4159 || distinguishes numericPairs b4159) = true := by
  rw [show mixedCheck b4159 = true from (numericMixedCheck_eq b4159).symm.trans (by decide +kernel : numericMixedCheck b4159 = true), Bool.true_or]

private theorem pass4159 : (mixedCheck b4159 || distinguishes numericPairs b4159 || distinguishes (singletonReturnKey 26) b4159) = true := by
  rw [baseline4159, Bool.true_or]

def b4160 : Bucket := ([3646, 294, 1024], [[9, 6, 5, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs4160 : b4160.2.all (fun w => decide (numericShortKey w = b4160.1)) = true := by decide +kernel

private theorem baseline4160 : (mixedCheck b4160 || distinguishes numericPairs b4160) = true := by
  rw [show mixedCheck b4160 = true from (numericMixedCheck_eq b4160).symm.trans (by decide +kernel : numericMixedCheck b4160 = true), Bool.true_or]

private theorem pass4160 : (mixedCheck b4160 || distinguishes numericPairs b4160 || distinguishes (singletonReturnKey 26) b4160) = true := by
  rw [baseline4160, Bool.true_or]

def b4161 : Bucket := ([3653, 291, 1007], [[9, 6, 5, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs4161 : b4161.2.all (fun w => decide (numericShortKey w = b4161.1)) = true := by decide +kernel

private theorem baseline4161 : (mixedCheck b4161 || distinguishes numericPairs b4161) = true := by
  rw [show mixedCheck b4161 = true from (numericMixedCheck_eq b4161).symm.trans (by decide +kernel : numericMixedCheck b4161 = true), Bool.true_or]

private theorem pass4161 : (mixedCheck b4161 || distinguishes numericPairs b4161 || distinguishes (singletonReturnKey 26) b4161) = true := by
  rw [baseline4161, Bool.true_or]

def b4162 : Bucket := ([3666, 291, 1006], [[9, 7, 5, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs4162 : b4162.2.all (fun w => decide (numericShortKey w = b4162.1)) = true := by decide +kernel

private theorem baseline4162 : (mixedCheck b4162 || distinguishes numericPairs b4162) = true := by
  rw [show mixedCheck b4162 = true from (numericMixedCheck_eq b4162).symm.trans (by decide +kernel : numericMixedCheck b4162 = true), Bool.true_or]

private theorem pass4162 : (mixedCheck b4162 || distinguishes numericPairs b4162 || distinguishes (singletonReturnKey 26) b4162) = true := by
  rw [baseline4162, Bool.true_or]

def b4163 : Bucket := ([3668, 294, 1028], [[9, 6, 4, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs4163 : b4163.2.all (fun w => decide (numericShortKey w = b4163.1)) = true := by decide +kernel

private theorem baseline4163 : (mixedCheck b4163 || distinguishes numericPairs b4163) = true := by
  rw [show mixedCheck b4163 = true from (numericMixedCheck_eq b4163).symm.trans (by decide +kernel : numericMixedCheck b4163 = true), Bool.true_or]

private theorem pass4163 : (mixedCheck b4163 || distinguishes numericPairs b4163 || distinguishes (singletonReturnKey 26) b4163) = true := by
  rw [baseline4163, Bool.true_or]

def b4164 : Bucket := ([3671, 290, 1006], [[9, 6, 5, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs4164 : b4164.2.all (fun w => decide (numericShortKey w = b4164.1)) = true := by decide +kernel

private theorem baseline4164 : (mixedCheck b4164 || distinguishes numericPairs b4164) = true := by
  rw [show mixedCheck b4164 = true from (numericMixedCheck_eq b4164).symm.trans (by decide +kernel : numericMixedCheck b4164 = true), Bool.true_or]

private theorem pass4164 : (mixedCheck b4164 || distinguishes numericPairs b4164 || distinguishes (singletonReturnKey 26) b4164) = true := by
  rw [baseline4164, Bool.true_or]

def b4165 : Bucket := ([3674, 284, 970], [[9, 6, 5, 4, 3, 2, 1, 1, 1]])

private theorem hs4165 : b4165.2.all (fun w => decide (numericShortKey w = b4165.1)) = true := by decide +kernel

private theorem baseline4165 : (mixedCheck b4165 || distinguishes numericPairs b4165) = true := by
  rw [show mixedCheck b4165 = true from (numericMixedCheck_eq b4165).symm.trans (by decide +kernel : numericMixedCheck b4165 = true), Bool.true_or]

private theorem pass4165 : (mixedCheck b4165 || distinguishes numericPairs b4165 || distinguishes (singletonReturnKey 26) b4165) = true := by
  rw [baseline4165, Bool.true_or]

def b4166 : Bucket := ([3707, 295, 1034], [[9, 6, 4, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs4166 : b4166.2.all (fun w => decide (numericShortKey w = b4166.1)) = true := by decide +kernel

private theorem baseline4166 : (mixedCheck b4166 || distinguishes numericPairs b4166) = true := by
  rw [show mixedCheck b4166 = true from (numericMixedCheck_eq b4166).symm.trans (by decide +kernel : numericMixedCheck b4166 = true), Bool.true_or]

private theorem pass4166 : (mixedCheck b4166 || distinguishes numericPairs b4166 || distinguishes (singletonReturnKey 26) b4166) = true := by
  rw [baseline4166, Bool.true_or]

def b4167 : Bucket := ([3740, 291, 1013], [[9, 6, 4, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs4167 : b4167.2.all (fun w => decide (numericShortKey w = b4167.1)) = true := by decide +kernel

private theorem baseline4167 : (mixedCheck b4167 || distinguishes numericPairs b4167) = true := by
  rw [show mixedCheck b4167 = true from (numericMixedCheck_eq b4167).symm.trans (by decide +kernel : numericMixedCheck b4167 = true), Bool.true_or]

private theorem pass4167 : (mixedCheck b4167 || distinguishes numericPairs b4167 || distinguishes (singletonReturnKey 26) b4167) = true := by
  rw [baseline4167, Bool.true_or]

def b4168 : Bucket := ([3746, 295, 1039], [[10, 6, 4, 3, 3, 2, 1, 1, 1, 1], [10, 6, 5, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs4168 : b4168.2.all (fun w => decide (numericShortKey w = b4168.1)) = true := by decide +kernel

private theorem baseline4168 : (mixedCheck b4168 || distinguishes numericPairs b4168) = true := by
  rw [show mixedCheck b4168 = true from (numericMixedCheck_eq b4168).symm.trans (by decide +kernel : numericMixedCheck b4168 = true), Bool.true_or]

private theorem pass4168 : (mixedCheck b4168 || distinguishes numericPairs b4168 || distinguishes (singletonReturnKey 26) b4168) = true := by
  rw [baseline4168, Bool.true_or]

def b4169 : Bucket := ([3754, 296, 1042], [[10, 6, 4, 3, 2, 2, 2, 1, 1, 1], [10, 7, 4, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs4169 : b4169.2.all (fun w => decide (numericShortKey w = b4169.1)) = true := by decide +kernel

private theorem baseline4169 : (mixedCheck b4169 || distinguishes numericPairs b4169) = true := by
  rw [show mixedCheck b4169 = true from (numericMixedCheck_eq b4169).symm.trans (by decide +kernel : numericMixedCheck b4169 = true), Bool.true_or]

private theorem pass4169 : (mixedCheck b4169 || distinguishes numericPairs b4169 || distinguishes (singletonReturnKey 26) b4169) = true := by
  rw [baseline4169, Bool.true_or]

def b4170 : Bucket := ([3755, 299, 1061], [[10, 6, 4, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs4170 : b4170.2.all (fun w => decide (numericShortKey w = b4170.1)) = true := by decide +kernel

private theorem baseline4170 : (mixedCheck b4170 || distinguishes numericPairs b4170) = true := by
  rw [show mixedCheck b4170 = true from (numericMixedCheck_eq b4170).symm.trans (by decide +kernel : numericMixedCheck b4170 = true), Bool.true_or]

private theorem pass4170 : (mixedCheck b4170 || distinguishes numericPairs b4170 || distinguishes (singletonReturnKey 26) b4170) = true := by
  rw [baseline4170, Bool.true_or]

def chunk32 : List Bucket := [b4096, b4097, b4098, b4099, b4100, b4101, b4102, b4103, b4104, b4105, b4106, b4107, b4108, b4109, b4110, b4111, b4112, b4113, b4114, b4115, b4116, b4117, b4118, b4119, b4120, b4121, b4122, b4123, b4124, b4125, b4126, b4127, b4128, b4129, b4130, b4131, b4132, b4133, b4134, b4135, b4136, b4137, b4138, b4139, b4140, b4141, b4142, b4143, b4144, b4145, b4146, b4147, b4148, b4149, b4150, b4151, b4152, b4153, b4154, b4155, b4156, b4157, b4158, b4159, b4160, b4161, b4162, b4163, b4164, b4165, b4166, b4167, b4168, b4169, b4170]

theorem chunk32_checks : chunk32.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnKey 26) g) = true := by
  simp only [chunk32, List.all_cons, List.all_nil, Bool.true_and, pass4096, pass4097, pass4098, pass4099, pass4100, pass4101, pass4102, pass4103, pass4104, pass4105, pass4106, pass4107, pass4108, pass4109, pass4110, pass4111, pass4112, pass4113, pass4114, pass4115, pass4116, pass4117, pass4118, pass4119, pass4120, pass4121, pass4122, pass4123, pass4124, pass4125, pass4126, pass4127, pass4128, pass4129, pass4130, pass4131, pass4132, pass4133, pass4134, pass4135, pass4136, pass4137, pass4138, pass4139, pass4140, pass4141, pass4142, pass4143, pass4144, pass4145, pass4146, pass4147, pass4148, pass4149, pass4150, pass4151, pass4152, pass4153, pass4154, pass4155, pass4156, pass4157, pass4158, pass4159, pass4160, pass4161, pass4162, pass4163, pass4164, pass4165, pass4166, pass4167, pass4168, pass4169, pass4170]

theorem chunk32_keys : chunk32.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk32, List.all_cons, List.all_nil, Bool.true_and, hs4096, hs4097, hs4098, hs4099, hs4100, hs4101, hs4102, hs4103, hs4104, hs4105, hs4106, hs4107, hs4108, hs4109, hs4110, hs4111, hs4112, hs4113, hs4114, hs4115, hs4116, hs4117, hs4118, hs4119, hs4120, hs4121, hs4122, hs4123, hs4124, hs4125, hs4126, hs4127, hs4128, hs4129, hs4130, hs4131, hs4132, hs4133, hs4134, hs4135, hs4136, hs4137, hs4138, hs4139, hs4140, hs4141, hs4142, hs4143, hs4144, hs4145, hs4146, hs4147, hs4148, hs4149, hs4150, hs4151, hs4152, hs4153, hs4154, hs4155, hs4156, hs4157, hs4158, hs4159, hs4160, hs4161, hs4162, hs4163, hs4164, hs4165, hs4166, hs4167, hs4168, hs4169, hs4170]

end AllDiagrams.NumericCompact32
