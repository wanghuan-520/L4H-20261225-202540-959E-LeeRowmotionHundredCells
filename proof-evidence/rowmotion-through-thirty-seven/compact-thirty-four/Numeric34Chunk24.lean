import PeriodPrefix

namespace AllDiagrams.NumericCompact34

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b3072 : Bucket := ([2640, 289, 858], [[6, 6, 5, 4, 4, 3, 2, 2, 2], [6, 6, 6, 4, 4, 3, 2, 2, 1]])

private theorem hs3072 : b3072.2.all (fun w => decide (numericShortKey w = b3072.1)) = true := by decide +kernel

private theorem pass3072 : (mixedCheck b3072 || distinguishes numericPairs b3072) = true := by
  have pass : numericMixedCheck b3072 = true :=
    numericMixedCheck_of_doubleton (a := [6, 6, 5, 4, 4, 3, 2, 2, 2]) (b := [6, 6, 6, 4, 4, 3, 2, 2, 1]) rfl
      ((numericEmptyRows_ne_of_return [6, 6, 6, 4, 4, 3, 2, 2, 1] [6, 6, 5, 4, 4, 3, 2, 2, 2] 76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm)
  rw [← numericMixedCheck_eq b3072, pass, Bool.true_or]

def b3073 : Bucket := ([2640, 301, 906], [[6, 5, 5, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3073 : b3073.2.all (fun w => decide (numericShortKey w = b3073.1)) = true := by decide +kernel

private theorem pass3073 : (mixedCheck b3073 || distinguishes numericPairs b3073) = true := by
  rw [show mixedCheck b3073 = true from (numericMixedCheck_eq b3073).symm.trans (by decide +kernel : numericMixedCheck b3073 = true), Bool.true_or]

def b3074 : Bucket := ([2640, 301, 938], [[6, 5, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs3074 : b3074.2.all (fun w => decide (numericShortKey w = b3074.1)) = true := by decide +kernel

private theorem pass3074 : (mixedCheck b3074 || distinguishes numericPairs b3074) = true := by
  rw [show mixedCheck b3074 = true from (numericMixedCheck_eq b3074).symm.trans (by decide +kernel : numericMixedCheck b3074 = true), Bool.true_or]

def b3075 : Bucket := ([2640, 316, 997], [[7, 7, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs3075 : b3075.2.all (fun w => decide (numericShortKey w = b3075.1)) = true := by decide +kernel

private theorem pass3075 : (mixedCheck b3075 || distinguishes numericPairs b3075) = true := by
  rw [show mixedCheck b3075 = true from (numericMixedCheck_eq b3075).symm.trans (by decide +kernel : numericMixedCheck b3075 = true), Bool.true_or]

def b3076 : Bucket := ([2641, 297, 891], [[6, 6, 6, 3, 3, 3, 2, 2, 2, 1]])

private theorem hs3076 : b3076.2.all (fun w => decide (numericShortKey w = b3076.1)) = true := by decide +kernel

private theorem pass3076 : (mixedCheck b3076 || distinguishes numericPairs b3076) = true := by
  rw [show mixedCheck b3076 = true from (numericMixedCheck_eq b3076).symm.trans (by decide +kernel : numericMixedCheck b3076 = true), Bool.true_or]

def b3077 : Bucket := ([2641, 313, 955], [[6, 6, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3077 : b3077.2.all (fun w => decide (numericShortKey w = b3077.1)) = true := by decide +kernel

private theorem pass3077 : (mixedCheck b3077 || distinguishes numericPairs b3077) = true := by
  rw [show mixedCheck b3077 = true from (numericMixedCheck_eq b3077).symm.trans (by decide +kernel : numericMixedCheck b3077 = true), Bool.true_or]

def b3078 : Bucket := ([2641, 319, 998], [[8, 8, 6, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3078 : b3078.2.all (fun w => decide (numericShortKey w = b3078.1)) = true := by decide +kernel

private theorem pass3078 : (mixedCheck b3078 || distinguishes numericPairs b3078) = true := by
  rw [show mixedCheck b3078 = true from (numericMixedCheck_eq b3078).symm.trans (by decide +kernel : numericMixedCheck b3078 = true), Bool.true_or]

def b3079 : Bucket := ([2642, 286, 844], [[7, 7, 7, 5, 3, 3, 1, 1]])

private theorem hs3079 : b3079.2.all (fun w => decide (numericShortKey w = b3079.1)) = true := by decide +kernel

private theorem pass3079 : (mixedCheck b3079 || distinguishes numericPairs b3079) = true := by
  rw [show mixedCheck b3079 = true from (numericMixedCheck_eq b3079).symm.trans (by decide +kernel : numericMixedCheck b3079 = true), Bool.true_or]

def b3080 : Bucket := ([2642, 299, 912], [[6, 6, 6, 3, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs3080 : b3080.2.all (fun w => decide (numericShortKey w = b3080.1)) = true := by decide +kernel

private theorem pass3080 : (mixedCheck b3080 || distinguishes numericPairs b3080) = true := by
  rw [show mixedCheck b3080 = true from (numericMixedCheck_eq b3080).symm.trans (by decide +kernel : numericMixedCheck b3080 = true), Bool.true_or]

def b3081 : Bucket := ([2642, 332, 1072], [[11, 5, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3081 : b3081.2.all (fun w => decide (numericShortKey w = b3081.1)) = true := by decide +kernel

private theorem pass3081 : (mixedCheck b3081 || distinguishes numericPairs b3081) = true := by
  rw [show mixedCheck b3081 = true from (numericMixedCheck_eq b3081).symm.trans (by decide +kernel : numericMixedCheck b3081 = true), Bool.true_or]

def b3082 : Bucket := ([2643, 319, 1009], [[8, 5, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3082 : b3082.2.all (fun w => decide (numericShortKey w = b3082.1)) = true := by decide +kernel

private theorem pass3082 : (mixedCheck b3082 || distinguishes numericPairs b3082) = true := by
  rw [show mixedCheck b3082 = true from (numericMixedCheck_eq b3082).symm.trans (by decide +kernel : numericMixedCheck b3082 = true), Bool.true_or]

def b3083 : Bucket := ([2644, 337, 1132], [[12, 6, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3083 : b3083.2.all (fun w => decide (numericShortKey w = b3083.1)) = true := by decide +kernel

private theorem pass3083 : (mixedCheck b3083 || distinguishes numericPairs b3083) = true := by
  rw [show mixedCheck b3083 = true from (numericMixedCheck_eq b3083).symm.trans (by decide +kernel : numericMixedCheck b3083 = true), Bool.true_or]

def b3084 : Bucket := ([2645, 299, 944], [[8, 4, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs3084 : b3084.2.all (fun w => decide (numericShortKey w = b3084.1)) = true := by decide +kernel

private theorem pass3084 : (mixedCheck b3084 || distinguishes numericPairs b3084) = true := by
  rw [show mixedCheck b3084 = true from (numericMixedCheck_eq b3084).symm.trans (by decide +kernel : numericMixedCheck b3084 = true), Bool.true_or]

def b3085 : Bucket := ([2645, 302, 928], [[8, 7, 3, 3, 3, 3, 3, 2, 2]])

private theorem hs3085 : b3085.2.all (fun w => decide (numericShortKey w = b3085.1)) = true := by decide +kernel

private theorem pass3085 : (mixedCheck b3085 || distinguishes numericPairs b3085) = true := by
  rw [show mixedCheck b3085 = true from (numericMixedCheck_eq b3085).symm.trans (by decide +kernel : numericMixedCheck b3085 = true), Bool.true_or]

def b3086 : Bucket := ([2645, 306, 960], [[6, 5, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3086 : b3086.2.all (fun w => decide (numericShortKey w = b3086.1)) = true := by decide +kernel

private theorem pass3086 : (mixedCheck b3086 || distinguishes numericPairs b3086) = true := by
  rw [show mixedCheck b3086 = true from (numericMixedCheck_eq b3086).symm.trans (by decide +kernel : numericMixedCheck b3086 = true), Bool.true_or]

def b3087 : Bucket := ([2645, 324, 1041], [[9, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3087 : b3087.2.all (fun w => decide (numericShortKey w = b3087.1)) = true := by decide +kernel

private theorem pass3087 : (mixedCheck b3087 || distinguishes numericPairs b3087) = true := by
  rw [show mixedCheck b3087 = true from (numericMixedCheck_eq b3087).symm.trans (by decide +kernel : numericMixedCheck b3087 = true), Bool.true_or]

def b3088 : Bucket := ([2646, 281, 831], [[7, 7, 6, 6, 4, 2, 1, 1]])

private theorem hs3088 : b3088.2.all (fun w => decide (numericShortKey w = b3088.1)) = true := by decide +kernel

private theorem pass3088 : (mixedCheck b3088 || distinguishes numericPairs b3088) = true := by
  rw [show mixedCheck b3088 = true from (numericMixedCheck_eq b3088).symm.trans (by decide +kernel : numericMixedCheck b3088 = true), Bool.true_or]

def b3089 : Bucket := ([2646, 296, 920], [[7, 4, 4, 4, 4, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs3089 : b3089.2.all (fun w => decide (numericShortKey w = b3089.1)) = true := by decide +kernel

private theorem pass3089 : (mixedCheck b3089 || distinguishes numericPairs b3089) = true := by
  rw [show mixedCheck b3089 = true from (numericMixedCheck_eq b3089).symm.trans (by decide +kernel : numericMixedCheck b3089 = true), Bool.true_or]

def b3090 : Bucket := ([2646, 298, 928], [[8, 5, 5, 5, 5, 1, 1, 1, 1, 1, 1]])

private theorem hs3090 : b3090.2.all (fun w => decide (numericShortKey w = b3090.1)) = true := by decide +kernel

private theorem pass3090 : (mixedCheck b3090 || distinguishes numericPairs b3090) = true := by
  rw [show mixedCheck b3090 = true from (numericMixedCheck_eq b3090).symm.trans (by decide +kernel : numericMixedCheck b3090 = true), Bool.true_or]

def b3091 : Bucket := ([2646, 306, 980], [[10, 4, 4, 4, 4, 4, 1, 1, 1, 1], [10, 6, 6, 6, 1, 1, 1, 1, 1, 1]])

private theorem hs3091 : b3091.2.all (fun w => decide (numericShortKey w = b3091.1)) = true := by decide +kernel

private theorem pass3091 : (mixedCheck b3091 || distinguishes numericPairs b3091) = true := by
  rw [show mixedCheck b3091 = true from (numericMixedCheck_eq b3091).symm.trans (by decide +kernel : numericMixedCheck b3091 = true), Bool.true_or]

def b3092 : Bucket := ([2646, 307, 932], [[8, 6, 6, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs3092 : b3092.2.all (fun w => decide (numericShortKey w = b3092.1)) = true := by decide +kernel

private theorem pass3092 : (mixedCheck b3092 || distinguishes numericPairs b3092) = true := by
  rw [show mixedCheck b3092 = true from (numericMixedCheck_eq b3092).symm.trans (by decide +kernel : numericMixedCheck b3092 = true), Bool.true_or]

def b3093 : Bucket := ([2646, 310, 967], [[10, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs3093 : b3093.2.all (fun w => decide (numericShortKey w = b3093.1)) = true := by decide +kernel

private theorem pass3093 : (mixedCheck b3093 || distinguishes numericPairs b3093) = true := by
  rw [show mixedCheck b3093 = true from (numericMixedCheck_eq b3093).symm.trans (by decide +kernel : numericMixedCheck b3093 = true), Bool.true_or]

def b3094 : Bucket := ([2646, 313, 968], [[8, 8, 7, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3094 : b3094.2.all (fun w => decide (numericShortKey w = b3094.1)) = true := by decide +kernel

private theorem pass3094 : (mixedCheck b3094 || distinguishes numericPairs b3094) = true := by
  rw [show mixedCheck b3094 = true from (numericMixedCheck_eq b3094).symm.trans (by decide +kernel : numericMixedCheck b3094 = true), Bool.true_or]

def b3095 : Bucket := ([2647, 325, 1013], [[9, 6, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3095 : b3095.2.all (fun w => decide (numericShortKey w = b3095.1)) = true := by decide +kernel

private theorem pass3095 : (mixedCheck b3095 || distinguishes numericPairs b3095) = true := by
  rw [show mixedCheck b3095 = true from (numericMixedCheck_eq b3095).symm.trans (by decide +kernel : numericMixedCheck b3095 = true), Bool.true_or]

def b3096 : Bucket := ([2648, 312, 980], [[7, 4, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3096 : b3096.2.all (fun w => decide (numericShortKey w = b3096.1)) = true := by decide +kernel

private theorem pass3096 : (mixedCheck b3096 || distinguishes numericPairs b3096) = true := by
  rw [show mixedCheck b3096 = true from (numericMixedCheck_eq b3096).symm.trans (by decide +kernel : numericMixedCheck b3096 = true), Bool.true_or]

def b3097 : Bucket := ([2649, 287, 862], [[6, 6, 4, 4, 3, 3, 3, 3, 1, 1]])

private theorem hs3097 : b3097.2.all (fun w => decide (numericShortKey w = b3097.1)) = true := by decide +kernel

private theorem pass3097 : (mixedCheck b3097 || distinguishes numericPairs b3097) = true := by
  rw [show mixedCheck b3097 = true from (numericMixedCheck_eq b3097).symm.trans (by decide +kernel : numericMixedCheck b3097 = true), Bool.true_or]

def b3098 : Bucket := ([2649, 293, 896], [[6, 4, 4, 4, 3, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs3098 : b3098.2.all (fun w => decide (numericShortKey w = b3098.1)) = true := by decide +kernel

private theorem pass3098 : (mixedCheck b3098 || distinguishes numericPairs b3098) = true := by
  rw [show mixedCheck b3098 = true from (numericMixedCheck_eq b3098).symm.trans (by decide +kernel : numericMixedCheck b3098 = true), Bool.true_or]

def b3099 : Bucket := ([2649, 312, 945], [[7, 5, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3099 : b3099.2.all (fun w => decide (numericShortKey w = b3099.1)) = true := by decide +kernel

private theorem pass3099 : (mixedCheck b3099 || distinguishes numericPairs b3099) = true := by
  rw [show mixedCheck b3099 = true from (numericMixedCheck_eq b3099).symm.trans (by decide +kernel : numericMixedCheck b3099 = true), Bool.true_or]

def b3100 : Bucket := ([2649, 317, 999], [[8, 7, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3100 : b3100.2.all (fun w => decide (numericShortKey w = b3100.1)) = true := by decide +kernel

private theorem pass3100 : (mixedCheck b3100 || distinguishes numericPairs b3100) = true := by
  rw [show mixedCheck b3100 = true from (numericMixedCheck_eq b3100).symm.trans (by decide +kernel : numericMixedCheck b3100 = true), Bool.true_or]

def b3101 : Bucket := ([2650, 294, 899], [[7, 7, 6, 6, 3, 1, 1, 1, 1, 1]])

private theorem hs3101 : b3101.2.all (fun w => decide (numericShortKey w = b3101.1)) = true := by decide +kernel

private theorem pass3101 : (mixedCheck b3101 || distinguishes numericPairs b3101) = true := by
  rw [show mixedCheck b3101 = true from (numericMixedCheck_eq b3101).symm.trans (by decide +kernel : numericMixedCheck b3101 = true), Bool.true_or]

def b3102 : Bucket := ([2650, 312, 954], [[6, 6, 6, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3102 : b3102.2.all (fun w => decide (numericShortKey w = b3102.1)) = true := by decide +kernel

private theorem pass3102 : (mixedCheck b3102 || distinguishes numericPairs b3102) = true := by
  rw [show mixedCheck b3102 = true from (numericMixedCheck_eq b3102).symm.trans (by decide +kernel : numericMixedCheck b3102 = true), Bool.true_or]

def b3103 : Bucket := ([2650, 316, 993], [[7, 6, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3103 : b3103.2.all (fun w => decide (numericShortKey w = b3103.1)) = true := by decide +kernel

private theorem pass3103 : (mixedCheck b3103 || distinguishes numericPairs b3103) = true := by
  rw [show mixedCheck b3103 = true from (numericMixedCheck_eq b3103).symm.trans (by decide +kernel : numericMixedCheck b3103 = true), Bool.true_or]

def b3104 : Bucket := ([2650, 322, 1004], [[9, 9, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3104 : b3104.2.all (fun w => decide (numericShortKey w = b3104.1)) = true := by decide +kernel

private theorem pass3104 : (mixedCheck b3104 || distinguishes numericPairs b3104) = true := by
  rw [show mixedCheck b3104 = true from (numericMixedCheck_eq b3104).symm.trans (by decide +kernel : numericMixedCheck b3104 = true), Bool.true_or]

def b3105 : Bucket := ([2650, 323, 1045], [[9, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3105 : b3105.2.all (fun w => decide (numericShortKey w = b3105.1)) = true := by decide +kernel

private theorem pass3105 : (mixedCheck b3105 || distinguishes numericPairs b3105) = true := by
  rw [show mixedCheck b3105 = true from (numericMixedCheck_eq b3105).symm.trans (by decide +kernel : numericMixedCheck b3105 = true), Bool.true_or]

def b3106 : Bucket := ([2651, 296, 920], [[8, 4, 4, 3, 3, 3, 3, 2, 2, 2]])

private theorem hs3106 : b3106.2.all (fun w => decide (numericShortKey w = b3106.1)) = true := by decide +kernel

private theorem pass3106 : (mixedCheck b3106 || distinguishes numericPairs b3106) = true := by
  rw [show mixedCheck b3106 = true from (numericMixedCheck_eq b3106).symm.trans (by decide +kernel : numericMixedCheck b3106 = true), Bool.true_or]

def b3107 : Bucket := ([2651, 297, 925], [[6, 5, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs3107 : b3107.2.all (fun w => decide (numericShortKey w = b3107.1)) = true := by decide +kernel

private theorem pass3107 : (mixedCheck b3107 || distinguishes numericPairs b3107) = true := by
  rw [show mixedCheck b3107 = true from (numericMixedCheck_eq b3107).symm.trans (by decide +kernel : numericMixedCheck b3107 = true), Bool.true_or]

def b3108 : Bucket := ([2651, 312, 960], [[7, 5, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3108 : b3108.2.all (fun w => decide (numericShortKey w = b3108.1)) = true := by decide +kernel

private theorem pass3108 : (mixedCheck b3108 || distinguishes numericPairs b3108) = true := by
  rw [show mixedCheck b3108 = true from (numericMixedCheck_eq b3108).symm.trans (by decide +kernel : numericMixedCheck b3108 = true), Bool.true_or]

def b3109 : Bucket := ([2652, 305, 941], [[6, 4, 4, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3109 : b3109.2.all (fun w => decide (numericShortKey w = b3109.1)) = true := by decide +kernel

private theorem pass3109 : (mixedCheck b3109 || distinguishes numericPairs b3109) = true := by
  rw [show mixedCheck b3109 = true from (numericMixedCheck_eq b3109).symm.trans (by decide +kernel : numericMixedCheck b3109 = true), Bool.true_or]

def b3110 : Bucket := ([2653, 297, 886], [[7, 5, 5, 5, 2, 2, 2, 2, 2, 2]])

private theorem hs3110 : b3110.2.all (fun w => decide (numericShortKey w = b3110.1)) = true := by decide +kernel

private theorem pass3110 : (mixedCheck b3110 || distinguishes numericPairs b3110) = true := by
  rw [show mixedCheck b3110 = true from (numericMixedCheck_eq b3110).symm.trans (by decide +kernel : numericMixedCheck b3110 = true), Bool.true_or]

def b3111 : Bucket := ([2653, 332, 1116], [[11, 7, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs3111 : b3111.2.all (fun w => decide (numericShortKey w = b3111.1)) = true := by decide +kernel

private theorem pass3111 : (mixedCheck b3111 || distinguishes numericPairs b3111) = true := by
  rw [show mixedCheck b3111 = true from (numericMixedCheck_eq b3111).symm.trans (by decide +kernel : numericMixedCheck b3111 = true), Bool.true_or]

def b3112 : Bucket := ([2655, 315, 955], [[9, 9, 3, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs3112 : b3112.2.all (fun w => decide (numericShortKey w = b3112.1)) = true := by decide +kernel

private theorem pass3112 : (mixedCheck b3112 || distinguishes numericPairs b3112) = true := by
  rw [show mixedCheck b3112 = true from (numericMixedCheck_eq b3112).symm.trans (by decide +kernel : numericMixedCheck b3112 = true), Bool.true_or]

def b3113 : Bucket := ([2657, 284, 840], [[7, 7, 7, 5, 4, 2, 1, 1]])

private theorem hs3113 : b3113.2.all (fun w => decide (numericShortKey w = b3113.1)) = true := by decide +kernel

private theorem pass3113 : (mixedCheck b3113 || distinguishes numericPairs b3113) = true := by
  rw [show mixedCheck b3113 = true from (numericMixedCheck_eq b3113).symm.trans (by decide +kernel : numericMixedCheck b3113 = true), Bool.true_or]

def b3114 : Bucket := ([2657, 289, 864], [[6, 5, 4, 3, 3, 3, 2, 2, 2, 2, 2]])

private theorem hs3114 : b3114.2.all (fun w => decide (numericShortKey w = b3114.1)) = true := by decide +kernel

private theorem pass3114 : (mixedCheck b3114 || distinguishes numericPairs b3114) = true := by
  rw [show mixedCheck b3114 = true from (numericMixedCheck_eq b3114).symm.trans (by decide +kernel : numericMixedCheck b3114 = true), Bool.true_or]

def b3115 : Bucket := ([2657, 289, 873], [[6, 5, 5, 3, 3, 3, 3, 3, 1, 1, 1]])

private theorem hs3115 : b3115.2.all (fun w => decide (numericShortKey w = b3115.1)) = true := by decide +kernel

private theorem pass3115 : (mixedCheck b3115 || distinguishes numericPairs b3115) = true := by
  rw [show mixedCheck b3115 = true from (numericMixedCheck_eq b3115).symm.trans (by decide +kernel : numericMixedCheck b3115 = true), Bool.true_or]

def b3116 : Bucket := ([2657, 298, 915], [[6, 6, 6, 4, 4, 3, 1, 1, 1, 1, 1]])

private theorem hs3116 : b3116.2.all (fun w => decide (numericShortKey w = b3116.1)) = true := by decide +kernel

private theorem pass3116 : (mixedCheck b3116 || distinguishes numericPairs b3116) = true := by
  rw [show mixedCheck b3116 = true from (numericMixedCheck_eq b3116).symm.trans (by decide +kernel : numericMixedCheck b3116 = true), Bool.true_or]

def b3117 : Bucket := ([2658, 291, 900], [[7, 5, 3, 3, 3, 3, 3, 3, 2, 1, 1]])

private theorem hs3117 : b3117.2.all (fun w => decide (numericShortKey w = b3117.1)) = true := by decide +kernel

private theorem pass3117 : (mixedCheck b3117 || distinguishes numericPairs b3117) = true := by
  rw [show mixedCheck b3117 = true from (numericMixedCheck_eq b3117).symm.trans (by decide +kernel : numericMixedCheck b3117 = true), Bool.true_or]

def b3118 : Bucket := ([2658, 305, 938], [[6, 6, 6, 5, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs3118 : b3118.2.all (fun w => decide (numericShortKey w = b3118.1)) = true := by decide +kernel

private theorem pass3118 : (mixedCheck b3118 || distinguishes numericPairs b3118) = true := by
  rw [show mixedCheck b3118 = true from (numericMixedCheck_eq b3118).symm.trans (by decide +kernel : numericMixedCheck b3118 = true), Bool.true_or]

def b3119 : Bucket := ([2658, 312, 990], [[7, 5, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3119 : b3119.2.all (fun w => decide (numericShortKey w = b3119.1)) = true := by decide +kernel

private theorem pass3119 : (mixedCheck b3119 || distinguishes numericPairs b3119) = true := by
  rw [show mixedCheck b3119 = true from (numericMixedCheck_eq b3119).symm.trans (by decide +kernel : numericMixedCheck b3119 = true), Bool.true_or]

def b3120 : Bucket := ([2658, 331, 1057], [[11, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3120 : b3120.2.all (fun w => decide (numericShortKey w = b3120.1)) = true := by decide +kernel

private theorem pass3120 : (mixedCheck b3120 || distinguishes numericPairs b3120) = true := by
  rw [show mixedCheck b3120 = true from (numericMixedCheck_eq b3120).symm.trans (by decide +kernel : numericMixedCheck b3120 = true), Bool.true_or]

def b3121 : Bucket := ([2659, 312, 1014], [[8, 4, 4, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs3121 : b3121.2.all (fun w => decide (numericShortKey w = b3121.1)) = true := by decide +kernel

private theorem pass3121 : (mixedCheck b3121 || distinguishes numericPairs b3121) = true := by
  rw [show mixedCheck b3121 = true from (numericMixedCheck_eq b3121).symm.trans (by decide +kernel : numericMixedCheck b3121 = true), Bool.true_or]

def b3122 : Bucket := ([2659, 322, 1001], [[8, 6, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3122 : b3122.2.all (fun w => decide (numericShortKey w = b3122.1)) = true := by decide +kernel

private theorem pass3122 : (mixedCheck b3122 || distinguishes numericPairs b3122) = true := by
  rw [show mixedCheck b3122 = true from (numericMixedCheck_eq b3122).symm.trans (by decide +kernel : numericMixedCheck b3122 = true), Bool.true_or]

def b3123 : Bucket := ([2660, 305, 980], [[9, 4, 4, 4, 4, 4, 1, 1, 1, 1, 1]])

private theorem hs3123 : b3123.2.all (fun w => decide (numericShortKey w = b3123.1)) = true := by decide +kernel

private theorem pass3123 : (mixedCheck b3123 || distinguishes numericPairs b3123) = true := by
  rw [show mixedCheck b3123 = true from (numericMixedCheck_eq b3123).symm.trans (by decide +kernel : numericMixedCheck b3123 = true), Bool.true_or]

def b3124 : Bucket := ([2661, 292, 897], [[6, 4, 4, 4, 3, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs3124 : b3124.2.all (fun w => decide (numericShortKey w = b3124.1)) = true := by decide +kernel

private theorem pass3124 : (mixedCheck b3124 || distinguishes numericPairs b3124) = true := by
  rw [show mixedCheck b3124 = true from (numericMixedCheck_eq b3124).symm.trans (by decide +kernel : numericMixedCheck b3124 = true), Bool.true_or]

def b3125 : Bucket := ([2661, 325, 1045], [[10, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3125 : b3125.2.all (fun w => decide (numericShortKey w = b3125.1)) = true := by decide +kernel

private theorem pass3125 : (mixedCheck b3125 || distinguishes numericPairs b3125) = true := by
  rw [show mixedCheck b3125 = true from (numericMixedCheck_eq b3125).symm.trans (by decide +kernel : numericMixedCheck b3125 = true), Bool.true_or]

def b3126 : Bucket := ([2662, 335, 1094], [[12, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3126 : b3126.2.all (fun w => decide (numericShortKey w = b3126.1)) = true := by decide +kernel

private theorem pass3126 : (mixedCheck b3126 || distinguishes numericPairs b3126) = true := by
  rw [show mixedCheck b3126 = true from (numericMixedCheck_eq b3126).symm.trans (by decide +kernel : numericMixedCheck b3126 = true), Bool.true_or]

def b3127 : Bucket := ([2664, 314, 955], [[7, 5, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3127 : b3127.2.all (fun w => decide (numericShortKey w = b3127.1)) = true := by decide +kernel

private theorem pass3127 : (mixedCheck b3127 || distinguishes numericPairs b3127) = true := by
  rw [show mixedCheck b3127 = true from (numericMixedCheck_eq b3127).symm.trans (by decide +kernel : numericMixedCheck b3127 = true), Bool.true_or]

def b3128 : Bucket := ([2664, 314, 966], [[6, 6, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3128 : b3128.2.all (fun w => decide (numericShortKey w = b3128.1)) = true := by decide +kernel

private theorem pass3128 : (mixedCheck b3128 || distinguishes numericPairs b3128) = true := by
  rw [show mixedCheck b3128 = true from (numericMixedCheck_eq b3128).symm.trans (by decide +kernel : numericMixedCheck b3128 = true), Bool.true_or]

def b3129 : Bucket := ([2664, 333, 1126], [[11, 6, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs3129 : b3129.2.all (fun w => decide (numericShortKey w = b3129.1)) = true := by decide +kernel

private theorem pass3129 : (mixedCheck b3129 || distinguishes numericPairs b3129) = true := by
  rw [show mixedCheck b3129 = true from (numericMixedCheck_eq b3129).symm.trans (by decide +kernel : numericMixedCheck b3129 = true), Bool.true_or]

def b3130 : Bucket := ([2665, 316, 994], [[8, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3130 : b3130.2.all (fun w => decide (numericShortKey w = b3130.1)) = true := by decide +kernel

private theorem pass3130 : (mixedCheck b3130 || distinguishes numericPairs b3130) = true := by
  rw [show mixedCheck b3130 = true from (numericMixedCheck_eq b3130).symm.trans (by decide +kernel : numericMixedCheck b3130 = true), Bool.true_or]

def b3131 : Bucket := ([2665, 334, 1126], [[12, 6, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1], [12, 8, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs3131 : b3131.2.all (fun w => decide (numericShortKey w = b3131.1)) = true := by decide +kernel

private theorem pass3131 : (mixedCheck b3131 || distinguishes numericPairs b3131) = true := by
  rw [show mixedCheck b3131 = true from (numericMixedCheck_eq b3131).symm.trans (by decide +kernel : numericMixedCheck b3131 = true), Bool.true_or]

def b3132 : Bucket := ([2667, 292, 905], [[7, 4, 4, 4, 4, 4, 2, 2, 1, 1, 1]])

private theorem hs3132 : b3132.2.all (fun w => decide (numericShortKey w = b3132.1)) = true := by decide +kernel

private theorem pass3132 : (mixedCheck b3132 || distinguishes numericPairs b3132) = true := by
  rw [show mixedCheck b3132 = true from (numericMixedCheck_eq b3132).symm.trans (by decide +kernel : numericMixedCheck b3132 = true), Bool.true_or]

def b3133 : Bucket := ([2667, 331, 1051], [[11, 6, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3133 : b3133.2.all (fun w => decide (numericShortKey w = b3133.1)) = true := by decide +kernel

private theorem pass3133 : (mixedCheck b3133 || distinguishes numericPairs b3133) = true := by
  rw [show mixedCheck b3133 = true from (numericMixedCheck_eq b3133).symm.trans (by decide +kernel : numericMixedCheck b3133 = true), Bool.true_or]

def b3134 : Bucket := ([2668, 301, 917], [[6, 6, 5, 5, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs3134 : b3134.2.all (fun w => decide (numericShortKey w = b3134.1)) = true := by decide +kernel

private theorem pass3134 : (mixedCheck b3134 || distinguishes numericPairs b3134) = true := by
  rw [show mixedCheck b3134 = true from (numericMixedCheck_eq b3134).symm.trans (by decide +kernel : numericMixedCheck b3134 = true), Bool.true_or]

def b3135 : Bucket := ([2668, 319, 1012], [[7, 7, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3135 : b3135.2.all (fun w => decide (numericShortKey w = b3135.1)) = true := by decide +kernel

private theorem pass3135 : (mixedCheck b3135 || distinguishes numericPairs b3135) = true := by
  rw [show mixedCheck b3135 = true from (numericMixedCheck_eq b3135).symm.trans (by decide +kernel : numericMixedCheck b3135 = true), Bool.true_or]

def b3136 : Bucket := ([2668, 327, 1048], [[10, 9, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3136 : b3136.2.all (fun w => decide (numericShortKey w = b3136.1)) = true := by decide +kernel

private theorem pass3136 : (mixedCheck b3136 || distinguishes numericPairs b3136) = true := by
  rw [show mixedCheck b3136 = true from (numericMixedCheck_eq b3136).symm.trans (by decide +kernel : numericMixedCheck b3136 = true), Bool.true_or]

def b3137 : Bucket := ([2670, 301, 948], [[9, 4, 4, 4, 3, 3, 3, 2, 2], [9, 9, 7, 4, 1, 1, 1, 1, 1]])

private theorem hs3137 : b3137.2.all (fun w => decide (numericShortKey w = b3137.1)) = true := by decide +kernel

private theorem pass3137 : (mixedCheck b3137 || distinguishes numericPairs b3137) = true := by
  rw [show mixedCheck b3137 = true from (numericMixedCheck_eq b3137).symm.trans (by decide +kernel : numericMixedCheck b3137 = true), Bool.true_or]

def b3138 : Bucket := ([2670, 302, 953], [[9, 4, 4, 4, 4, 3, 2, 2, 2], [9, 9, 6, 5, 1, 1, 1, 1, 1]])

private theorem hs3138 : b3138.2.all (fun w => decide (numericShortKey w = b3138.1)) = true := by decide +kernel

private theorem pass3138 : (mixedCheck b3138 || distinguishes numericPairs b3138) = true := by
  rw [show mixedCheck b3138 = true from (numericMixedCheck_eq b3138).symm.trans (by decide +kernel : numericMixedCheck b3138 = true), Bool.true_or]

def b3139 : Bucket := ([2670, 338, 1141], [[13, 6, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3139 : b3139.2.all (fun w => decide (numericShortKey w = b3139.1)) = true := by decide +kernel

private theorem pass3139 : (mixedCheck b3139 || distinguishes numericPairs b3139) = true := by
  rw [show mixedCheck b3139 = true from (numericMixedCheck_eq b3139).symm.trans (by decide +kernel : numericMixedCheck b3139 = true), Bool.true_or]

def b3140 : Bucket := ([2671, 297, 912], [[7, 7, 7, 5, 3, 1, 1, 1, 1, 1]])

private theorem hs3140 : b3140.2.all (fun w => decide (numericShortKey w = b3140.1)) = true := by decide +kernel

private theorem pass3140 : (mixedCheck b3140 || distinguishes numericPairs b3140) = true := by
  rw [show mixedCheck b3140 = true from (numericMixedCheck_eq b3140).symm.trans (by decide +kernel : numericMixedCheck b3140 = true), Bool.true_or]

def b3141 : Bucket := ([2671, 310, 981], [[7, 6, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs3141 : b3141.2.all (fun w => decide (numericShortKey w = b3141.1)) = true := by decide +kernel

private theorem pass3141 : (mixedCheck b3141 || distinguishes numericPairs b3141) = true := by
  rw [show mixedCheck b3141 = true from (numericMixedCheck_eq b3141).symm.trans (by decide +kernel : numericMixedCheck b3141 = true), Bool.true_or]

def b3142 : Bucket := ([2671, 330, 1066], [[10, 6, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3142 : b3142.2.all (fun w => decide (numericShortKey w = b3142.1)) = true := by decide +kernel

private theorem pass3142 : (mixedCheck b3142 || distinguishes numericPairs b3142) = true := by
  rw [show mixedCheck b3142 = true from (numericMixedCheck_eq b3142).symm.trans (by decide +kernel : numericMixedCheck b3142 = true), Bool.true_or]

def b3143 : Bucket := ([2672, 284, 844], [[6, 5, 5, 4, 3, 3, 3, 3, 1, 1]])

private theorem hs3143 : b3143.2.all (fun w => decide (numericShortKey w = b3143.1)) = true := by decide +kernel

private theorem pass3143 : (mixedCheck b3143 || distinguishes numericPairs b3143) = true := by
  rw [show mixedCheck b3143 = true from (numericMixedCheck_eq b3143).symm.trans (by decide +kernel : numericMixedCheck b3143 = true), Bool.true_or]

def b3144 : Bucket := ([2672, 301, 914], [[6, 5, 5, 5, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs3144 : b3144.2.all (fun w => decide (numericShortKey w = b3144.1)) = true := by decide +kernel

private theorem pass3144 : (mixedCheck b3144 || distinguishes numericPairs b3144) = true := by
  rw [show mixedCheck b3144 = true from (numericMixedCheck_eq b3144).symm.trans (by decide +kernel : numericMixedCheck b3144 = true), Bool.true_or]

def b3145 : Bucket := ([2672, 305, 958], [[9, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2]])

private theorem hs3145 : b3145.2.all (fun w => decide (numericShortKey w = b3145.1)) = true := by decide +kernel

private theorem pass3145 : (mixedCheck b3145 || distinguishes numericPairs b3145) = true := by
  rw [show mixedCheck b3145 = true from (numericMixedCheck_eq b3145).symm.trans (by decide +kernel : numericMixedCheck b3145 = true), Bool.true_or]

def b3146 : Bucket := ([2672, 316, 1004], [[8, 8, 6, 4, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3146 : b3146.2.all (fun w => decide (numericShortKey w = b3146.1)) = true := by decide +kernel

private theorem pass3146 : (mixedCheck b3146 || distinguishes numericPairs b3146) = true := by
  rw [show mixedCheck b3146 = true from (numericMixedCheck_eq b3146).symm.trans (by decide +kernel : numericMixedCheck b3146 = true), Bool.true_or]

def b3147 : Bucket := ([2674, 284, 849], [[7, 5, 4, 4, 3, 3, 3, 3, 2]])

private theorem hs3147 : b3147.2.all (fun w => decide (numericShortKey w = b3147.1)) = true := by decide +kernel

private theorem pass3147 : (mixedCheck b3147 || distinguishes numericPairs b3147) = true := by
  rw [show mixedCheck b3147 = true from (numericMixedCheck_eq b3147).symm.trans (by decide +kernel : numericMixedCheck b3147 = true), Bool.true_or]

def b3148 : Bucket := ([2674, 291, 862], [[7, 6, 6, 6, 2, 2, 2, 2, 1]])

private theorem hs3148 : b3148.2.all (fun w => decide (numericShortKey w = b3148.1)) = true := by decide +kernel

private theorem pass3148 : (mixedCheck b3148 || distinguishes numericPairs b3148) = true := by
  rw [show mixedCheck b3148 = true from (numericMixedCheck_eq b3148).symm.trans (by decide +kernel : numericMixedCheck b3148 = true), Bool.true_or]

def b3149 : Bucket := ([2674, 324, 1072], [[10, 4, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3149 : b3149.2.all (fun w => decide (numericShortKey w = b3149.1)) = true := by decide +kernel

private theorem pass3149 : (mixedCheck b3149 || distinguishes numericPairs b3149) = true := by
  rw [show mixedCheck b3149 = true from (numericMixedCheck_eq b3149).symm.trans (by decide +kernel : numericMixedCheck b3149 = true), Bool.true_or]

def b3150 : Bucket := ([2675, 284, 831], [[7, 6, 5, 4, 3, 3, 3, 3]])

private theorem hs3150 : b3150.2.all (fun w => decide (numericShortKey w = b3150.1)) = true := by decide +kernel

private theorem pass3150 : (mixedCheck b3150 || distinguishes numericPairs b3150) = true := by
  rw [show mixedCheck b3150 = true from (numericMixedCheck_eq b3150).symm.trans (by decide +kernel : numericMixedCheck b3150 = true), Bool.true_or]

def b3151 : Bucket := ([2675, 299, 928], [[6, 4, 4, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs3151 : b3151.2.all (fun w => decide (numericShortKey w = b3151.1)) = true := by decide +kernel

private theorem pass3151 : (mixedCheck b3151 || distinguishes numericPairs b3151) = true := by
  rw [show mixedCheck b3151 = true from (numericMixedCheck_eq b3151).symm.trans (by decide +kernel : numericMixedCheck b3151 = true), Bool.true_or]

def b3152 : Bucket := ([2675, 335, 1135], [[11, 6, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3152 : b3152.2.all (fun w => decide (numericShortKey w = b3152.1)) = true := by decide +kernel

private theorem pass3152 : (mixedCheck b3152 || distinguishes numericPairs b3152) = true := by
  rw [show mixedCheck b3152 = true from (numericMixedCheck_eq b3152).symm.trans (by decide +kernel : numericMixedCheck b3152 = true), Bool.true_or]

def b3153 : Bucket := ([2676, 302, 956], [[9, 4, 3, 3, 3, 3, 3, 3, 1, 1, 1]])

private theorem hs3153 : b3153.2.all (fun w => decide (numericShortKey w = b3153.1)) = true := by decide +kernel

private theorem pass3153 : (mixedCheck b3153 || distinguishes numericPairs b3153) = true := by
  rw [show mixedCheck b3153 = true from (numericMixedCheck_eq b3153).symm.trans (by decide +kernel : numericMixedCheck b3153 = true), Bool.true_or]

def b3154 : Bucket := ([2676, 326, 1012], [[9, 8, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3154 : b3154.2.all (fun w => decide (numericShortKey w = b3154.1)) = true := by decide +kernel

private theorem pass3154 : (mixedCheck b3154 || distinguishes numericPairs b3154) = true := by
  rw [show mixedCheck b3154 = true from (numericMixedCheck_eq b3154).symm.trans (by decide +kernel : numericMixedCheck b3154 = true), Bool.true_or]

def b3155 : Bucket := ([2677, 303, 924], [[6, 6, 6, 4, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs3155 : b3155.2.all (fun w => decide (numericShortKey w = b3155.1)) = true := by decide +kernel

private theorem pass3155 : (mixedCheck b3155 || distinguishes numericPairs b3155) = true := by
  rw [show mixedCheck b3155 = true from (numericMixedCheck_eq b3155).symm.trans (by decide +kernel : numericMixedCheck b3155 = true), Bool.true_or]

def b3156 : Bucket := ([2677, 312, 970], [[7, 5, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3156 : b3156.2.all (fun w => decide (numericShortKey w = b3156.1)) = true := by decide +kernel

private theorem pass3156 : (mixedCheck b3156 || distinguishes numericPairs b3156) = true := by
  rw [show mixedCheck b3156 = true from (numericMixedCheck_eq b3156).symm.trans (by decide +kernel : numericMixedCheck b3156 = true), Bool.true_or]

def b3157 : Bucket := ([2678, 310, 980], [[7, 4, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3157 : b3157.2.all (fun w => decide (numericShortKey w = b3157.1)) = true := by decide +kernel

private theorem pass3157 : (mixedCheck b3157 || distinguishes numericPairs b3157) = true := by
  rw [show mixedCheck b3157 = true from (numericMixedCheck_eq b3157).symm.trans (by decide +kernel : numericMixedCheck b3157 = true), Bool.true_or]

def b3158 : Bucket := ([2680, 291, 905], [[7, 4, 4, 4, 3, 3, 3, 3, 1, 1, 1]])

private theorem hs3158 : b3158.2.all (fun w => decide (numericShortKey w = b3158.1)) = true := by decide +kernel

private theorem pass3158 : (mixedCheck b3158 || distinguishes numericPairs b3158) = true := by
  rw [show mixedCheck b3158 = true from (numericMixedCheck_eq b3158).symm.trans (by decide +kernel : numericMixedCheck b3158 = true), Bool.true_or]

def b3159 : Bucket := ([2680, 321, 1035], [[11, 4, 4, 2, 2, 2, 2, 2, 2, 2, 1], [11, 10, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3159 : b3159.2.all (fun w => decide (numericShortKey w = b3159.1)) = true := by decide +kernel

private theorem pass3159 : (mixedCheck b3159 || distinguishes numericPairs b3159) = true := by
  rw [show mixedCheck b3159 = true from (numericMixedCheck_eq b3159).symm.trans (by decide +kernel : numericMixedCheck b3159 = true), Bool.true_or]

def b3160 : Bucket := ([2681, 288, 872], [[6, 6, 4, 4, 4, 4, 2, 2, 1, 1]])

private theorem hs3160 : b3160.2.all (fun w => decide (numericShortKey w = b3160.1)) = true := by decide +kernel

private theorem pass3160 : (mixedCheck b3160 || distinguishes numericPairs b3160) = true := by
  rw [show mixedCheck b3160 = true from (numericMixedCheck_eq b3160).symm.trans (by decide +kernel : numericMixedCheck b3160 = true), Bool.true_or]

def b3161 : Bucket := ([2681, 298, 920], [[6, 4, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs3161 : b3161.2.all (fun w => decide (numericShortKey w = b3161.1)) = true := by decide +kernel

private theorem pass3161 : (mixedCheck b3161 || distinguishes numericPairs b3161) = true := by
  rw [show mixedCheck b3161 = true from (numericMixedCheck_eq b3161).symm.trans (by decide +kernel : numericMixedCheck b3161 = true), Bool.true_or]

def b3162 : Bucket := ([2681, 310, 980], [[10, 4, 3, 3, 3, 3, 2, 2, 2, 2], [10, 10, 6, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs3162 : b3162.2.all (fun w => decide (numericShortKey w = b3162.1)) = true := by decide +kernel

private theorem pass3162 : (mixedCheck b3162 || distinguishes numericPairs b3162) = true := by
  rw [show mixedCheck b3162 = true from (numericMixedCheck_eq b3162).symm.trans (by decide +kernel : numericMixedCheck b3162 = true), Bool.true_or]

def b3163 : Bucket := ([2682, 315, 958], [[7, 5, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3163 : b3163.2.all (fun w => decide (numericShortKey w = b3163.1)) = true := by decide +kernel

private theorem pass3163 : (mixedCheck b3163 || distinguishes numericPairs b3163) = true := by
  rw [show mixedCheck b3163 = true from (numericMixedCheck_eq b3163).symm.trans (by decide +kernel : numericMixedCheck b3163 = true), Bool.true_or]

def b3164 : Bucket := ([2682, 319, 998], [[7, 7, 6, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3164 : b3164.2.all (fun w => decide (numericShortKey w = b3164.1)) = true := by decide +kernel

private theorem pass3164 : (mixedCheck b3164 || distinguishes numericPairs b3164) = true := by
  rw [show mixedCheck b3164 = true from (numericMixedCheck_eq b3164).symm.trans (by decide +kernel : numericMixedCheck b3164 = true), Bool.true_or]

def b3165 : Bucket := ([2683, 291, 867], [[6, 5, 4, 4, 3, 2, 2, 2, 2, 2, 2]])

private theorem hs3165 : b3165.2.all (fun w => decide (numericShortKey w = b3165.1)) = true := by decide +kernel

private theorem pass3165 : (mixedCheck b3165 || distinguishes numericPairs b3165) = true := by
  rw [show mixedCheck b3165 = true from (numericMixedCheck_eq b3165).symm.trans (by decide +kernel : numericMixedCheck b3165 = true), Bool.true_or]

def b3166 : Bucket := ([2683, 323, 1035], [[9, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3166 : b3166.2.all (fun w => decide (numericShortKey w = b3166.1)) = true := by decide +kernel

private theorem pass3166 : (mixedCheck b3166 || distinguishes numericPairs b3166) = true := by
  rw [show mixedCheck b3166 = true from (numericMixedCheck_eq b3166).symm.trans (by decide +kernel : numericMixedCheck b3166 = true), Bool.true_or]

def b3167 : Bucket := ([2685, 285, 853], [[7, 5, 4, 4, 4, 4, 2, 2, 2]])

private theorem hs3167 : b3167.2.all (fun w => decide (numericShortKey w = b3167.1)) = true := by decide +kernel

private theorem pass3167 : (mixedCheck b3167 || distinguishes numericPairs b3167) = true := by
  rw [show mixedCheck b3167 = true from (numericMixedCheck_eq b3167).symm.trans (by decide +kernel : numericMixedCheck b3167 = true), Bool.true_or]

def b3168 : Bucket := ([2685, 304, 931], [[6, 5, 4, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3168 : b3168.2.all (fun w => decide (numericShortKey w = b3168.1)) = true := by decide +kernel

private theorem pass3168 : (mixedCheck b3168 || distinguishes numericPairs b3168) = true := by
  rw [show mixedCheck b3168 = true from (numericMixedCheck_eq b3168).symm.trans (by decide +kernel : numericMixedCheck b3168 = true), Bool.true_or]

def b3169 : Bucket := ([2685, 310, 940], [[8, 8, 3, 3, 2, 2, 2, 2, 2, 2]])

private theorem hs3169 : b3169.2.all (fun w => decide (numericShortKey w = b3169.1)) = true := by decide +kernel

private theorem pass3169 : (mixedCheck b3169 || distinguishes numericPairs b3169) = true := by
  rw [show mixedCheck b3169 = true from (numericMixedCheck_eq b3169).symm.trans (by decide +kernel : numericMixedCheck b3169 = true), Bool.true_or]

def b3170 : Bucket := ([2685, 323, 1015], [[8, 8, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3170 : b3170.2.all (fun w => decide (numericShortKey w = b3170.1)) = true := by decide +kernel

private theorem pass3170 : (mixedCheck b3170 || distinguishes numericPairs b3170) = true := by
  rw [show mixedCheck b3170 = true from (numericMixedCheck_eq b3170).symm.trans (by decide +kernel : numericMixedCheck b3170 = true), Bool.true_or]

def b3171 : Bucket := ([2686, 280, 826], [[7, 6, 6, 5, 5, 2, 2, 1]])

private theorem hs3171 : b3171.2.all (fun w => decide (numericShortKey w = b3171.1)) = true := by decide +kernel

private theorem pass3171 : (mixedCheck b3171 || distinguishes numericPairs b3171) = true := by
  rw [show mixedCheck b3171 = true from (numericMixedCheck_eq b3171).symm.trans (by decide +kernel : numericMixedCheck b3171 = true), Bool.true_or]

def b3172 : Bucket := ([2686, 318, 983], [[7, 6, 6, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3172 : b3172.2.all (fun w => decide (numericShortKey w = b3172.1)) = true := by decide +kernel

private theorem pass3172 : (mixedCheck b3172 || distinguishes numericPairs b3172) = true := by
  rw [show mixedCheck b3172 = true from (numericMixedCheck_eq b3172).symm.trans (by decide +kernel : numericMixedCheck b3172 = true), Bool.true_or]

def b3173 : Bucket := ([2687, 281, 826], [[7, 6, 6, 6, 4, 2, 2, 1]])

private theorem hs3173 : b3173.2.all (fun w => decide (numericShortKey w = b3173.1)) = true := by decide +kernel

private theorem pass3173 : (mixedCheck b3173 || distinguishes numericPairs b3173) = true := by
  rw [show mixedCheck b3173 = true from (numericMixedCheck_eq b3173).symm.trans (by decide +kernel : numericMixedCheck b3173 = true), Bool.true_or]

def b3174 : Bucket := ([2687, 298, 923], [[6, 4, 4, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs3174 : b3174.2.all (fun w => decide (numericShortKey w = b3174.1)) = true := by decide +kernel

private theorem pass3174 : (mixedCheck b3174 || distinguishes numericPairs b3174) = true := by
  rw [show mixedCheck b3174 = true from (numericMixedCheck_eq b3174).symm.trans (by decide +kernel : numericMixedCheck b3174 = true), Bool.true_or]

def b3175 : Bucket := ([2687, 303, 926], [[6, 5, 5, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3175 : b3175.2.all (fun w => decide (numericShortKey w = b3175.1)) = true := by decide +kernel

private theorem pass3175 : (mixedCheck b3175 || distinguishes numericPairs b3175) = true := by
  rw [show mixedCheck b3175 = true from (numericMixedCheck_eq b3175).symm.trans (by decide +kernel : numericMixedCheck b3175 = true), Bool.true_or]

def b3176 : Bucket := ([2687, 309, 949], [[6, 5, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3176 : b3176.2.all (fun w => decide (numericShortKey w = b3176.1)) = true := by decide +kernel

private theorem pass3176 : (mixedCheck b3176 || distinguishes numericPairs b3176) = true := by
  rw [show mixedCheck b3176 = true from (numericMixedCheck_eq b3176).symm.trans (by decide +kernel : numericMixedCheck b3176 = true), Bool.true_or]

def b3177 : Bucket := ([2687, 320, 1000], [[10, 10, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3177 : b3177.2.all (fun w => decide (numericShortKey w = b3177.1)) = true := by decide +kernel

private theorem pass3177 : (mixedCheck b3177 || distinguishes numericPairs b3177) = true := by
  rw [show mixedCheck b3177 = true from (numericMixedCheck_eq b3177).symm.trans (by decide +kernel : numericMixedCheck b3177 = true), Bool.true_or]

def b3178 : Bucket := ([2688, 297, 905], [[7, 6, 6, 6, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs3178 : b3178.2.all (fun w => decide (numericShortKey w = b3178.1)) = true := by decide +kernel

private theorem pass3178 : (mixedCheck b3178 || distinguishes numericPairs b3178) = true := by
  rw [show mixedCheck b3178 = true from (numericMixedCheck_eq b3178).symm.trans (by decide +kernel : numericMixedCheck b3178 = true), Bool.true_or]

def b3179 : Bucket := ([2688, 302, 956], [[9, 7, 6, 6, 1, 1, 1, 1, 1, 1]])

private theorem hs3179 : b3179.2.all (fun w => decide (numericShortKey w = b3179.1)) = true := by decide +kernel

private theorem pass3179 : (mixedCheck b3179 || distinguishes numericPairs b3179) = true := by
  rw [show mixedCheck b3179 = true from (numericMixedCheck_eq b3179).symm.trans (by decide +kernel : numericMixedCheck b3179 = true), Bool.true_or]

def b3180 : Bucket := ([2689, 286, 853], [[6, 6, 5, 4, 4, 3, 3, 2, 1]])

private theorem hs3180 : b3180.2.all (fun w => decide (numericShortKey w = b3180.1)) = true := by decide +kernel

private theorem pass3180 : (mixedCheck b3180 || distinguishes numericPairs b3180) = true := by
  rw [show mixedCheck b3180 = true from (numericMixedCheck_eq b3180).symm.trans (by decide +kernel : numericMixedCheck b3180 = true), Bool.true_or]

def b3181 : Bucket := ([2689, 298, 932], [[6, 5, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs3181 : b3181.2.all (fun w => decide (numericShortKey w = b3181.1)) = true := by decide +kernel

private theorem pass3181 : (mixedCheck b3181 || distinguishes numericPairs b3181) = true := by
  rw [show mixedCheck b3181 = true from (numericMixedCheck_eq b3181).symm.trans (by decide +kernel : numericMixedCheck b3181 = true), Bool.true_or]

def b3182 : Bucket := ([2689, 312, 946], [[7, 7, 7, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3182 : b3182.2.all (fun w => decide (numericShortKey w = b3182.1)) = true := by decide +kernel

private theorem pass3182 : (mixedCheck b3182 || distinguishes numericPairs b3182) = true := by
  rw [show mixedCheck b3182 = true from (numericMixedCheck_eq b3182).symm.trans (by decide +kernel : numericMixedCheck b3182 = true), Bool.true_or]

def b3183 : Bucket := ([2689, 335, 1100], [[12, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3183 : b3183.2.all (fun w => decide (numericShortKey w = b3183.1)) = true := by decide +kernel

private theorem pass3183 : (mixedCheck b3183 || distinguishes numericPairs b3183) = true := by
  rw [show mixedCheck b3183 = true from (numericMixedCheck_eq b3183).symm.trans (by decide +kernel : numericMixedCheck b3183 = true), Bool.true_or]

def b3184 : Bucket := ([2691, 310, 957], [[6, 5, 5, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3184 : b3184.2.all (fun w => decide (numericShortKey w = b3184.1)) = true := by decide +kernel

private theorem pass3184 : (mixedCheck b3184 || distinguishes numericPairs b3184) = true := by
  rw [show mixedCheck b3184 = true from (numericMixedCheck_eq b3184).symm.trans (by decide +kernel : numericMixedCheck b3184 = true), Bool.true_or]

def b3185 : Bucket := ([2692, 312, 989], [[7, 4, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3185 : b3185.2.all (fun w => decide (numericShortKey w = b3185.1)) = true := by decide +kernel

private theorem pass3185 : (mixedCheck b3185 || distinguishes numericPairs b3185) = true := by
  rw [show mixedCheck b3185 = true from (numericMixedCheck_eq b3185).symm.trans (by decide +kernel : numericMixedCheck b3185 = true), Bool.true_or]

def b3186 : Bucket := ([2692, 326, 1017], [[9, 7, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3186 : b3186.2.all (fun w => decide (numericShortKey w = b3186.1)) = true := by decide +kernel

private theorem pass3186 : (mixedCheck b3186 || distinguishes numericPairs b3186) = true := by
  rw [show mixedCheck b3186 = true from (numericMixedCheck_eq b3186).symm.trans (by decide +kernel : numericMixedCheck b3186 = true), Bool.true_or]

def b3187 : Bucket := ([2693, 288, 862], [[7, 6, 4, 3, 3, 3, 3, 3, 2]])

private theorem hs3187 : b3187.2.all (fun w => decide (numericShortKey w = b3187.1)) = true := by decide +kernel

private theorem pass3187 : (mixedCheck b3187 || distinguishes numericPairs b3187) = true := by
  rw [show mixedCheck b3187 = true from (numericMixedCheck_eq b3187).symm.trans (by decide +kernel : numericMixedCheck b3187 = true), Bool.true_or]

def b3188 : Bucket := ([2693, 301, 917], [[6, 6, 5, 4, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs3188 : b3188.2.all (fun w => decide (numericShortKey w = b3188.1)) = true := by decide +kernel

private theorem pass3188 : (mixedCheck b3188 || distinguishes numericPairs b3188) = true := by
  rw [show mixedCheck b3188 = true from (numericMixedCheck_eq b3188).symm.trans (by decide +kernel : numericMixedCheck b3188 = true), Bool.true_or]

def b3189 : Bucket := ([2693, 311, 995], [[7, 5, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3189 : b3189.2.all (fun w => decide (numericShortKey w = b3189.1)) = true := by decide +kernel

private theorem pass3189 : (mixedCheck b3189 || distinguishes numericPairs b3189) = true := by
  rw [show mixedCheck b3189 = true from (numericMixedCheck_eq b3189).symm.trans (by decide +kernel : numericMixedCheck b3189 = true), Bool.true_or]

def b3190 : Bucket := ([2693, 322, 1016], [[8, 6, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3190 : b3190.2.all (fun w => decide (numericShortKey w = b3190.1)) = true := by decide +kernel

private theorem pass3190 : (mixedCheck b3190 || distinguishes numericPairs b3190) = true := by
  rw [show mixedCheck b3190 = true from (numericMixedCheck_eq b3190).symm.trans (by decide +kernel : numericMixedCheck b3190 = true), Bool.true_or]

def b3191 : Bucket := ([2694, 307, 957], [[8, 6, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs3191 : b3191.2.all (fun w => decide (numericShortKey w = b3191.1)) = true := by decide +kernel

private theorem pass3191 : (mixedCheck b3191 || distinguishes numericPairs b3191) = true := by
  rw [show mixedCheck b3191 = true from (numericMixedCheck_eq b3191).symm.trans (by decide +kernel : numericMixedCheck b3191 = true), Bool.true_or]

def b3192 : Bucket := ([2694, 311, 984], [[7, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3192 : b3192.2.all (fun w => decide (numericShortKey w = b3192.1)) = true := by decide +kernel

private theorem pass3192 : (mixedCheck b3192 || distinguishes numericPairs b3192) = true := by
  rw [show mixedCheck b3192 = true from (numericMixedCheck_eq b3192).symm.trans (by decide +kernel : numericMixedCheck b3192 = true), Bool.true_or]

def b3193 : Bucket := ([2695, 295, 916], [[6, 4, 4, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs3193 : b3193.2.all (fun w => decide (numericShortKey w = b3193.1)) = true := by decide +kernel

private theorem pass3193 : (mixedCheck b3193 || distinguishes numericPairs b3193) = true := by
  rw [show mixedCheck b3193 = true from (numericMixedCheck_eq b3193).symm.trans (by decide +kernel : numericMixedCheck b3193 = true), Bool.true_or]

def b3194 : Bucket := ([2695, 317, 1013], [[8, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3194 : b3194.2.all (fun w => decide (numericShortKey w = b3194.1)) = true := by decide +kernel

private theorem pass3194 : (mixedCheck b3194 || distinguishes numericPairs b3194) = true := by
  rw [show mixedCheck b3194 = true from (numericMixedCheck_eq b3194).symm.trans (by decide +kernel : numericMixedCheck b3194 = true), Bool.true_or]

def b3195 : Bucket := ([2697, 297, 922], [[6, 4, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs3195 : b3195.2.all (fun w => decide (numericShortKey w = b3195.1)) = true := by decide +kernel

private theorem pass3195 : (mixedCheck b3195 || distinguishes numericPairs b3195) = true := by
  rw [show mixedCheck b3195 = true from (numericMixedCheck_eq b3195).symm.trans (by decide +kernel : numericMixedCheck b3195 = true), Bool.true_or]

def b3196 : Bucket := ([2698, 299, 944], [[9, 4, 4, 4, 4, 3, 3, 2, 1], [9, 8, 7, 5, 1, 1, 1, 1, 1]])

private theorem hs3196 : b3196.2.all (fun w => decide (numericShortKey w = b3196.1)) = true := by decide +kernel

private theorem pass3196 : (mixedCheck b3196 || distinguishes numericPairs b3196) = true := by
  rw [show mixedCheck b3196 = true from (numericMixedCheck_eq b3196).symm.trans (by decide +kernel : numericMixedCheck b3196 = true), Bool.true_or]

def b3197 : Bucket := ([2699, 294, 914], [[8, 5, 3, 3, 3, 3, 3, 3, 2, 1]])

private theorem hs3197 : b3197.2.all (fun w => decide (numericShortKey w = b3197.1)) = true := by decide +kernel

private theorem pass3197 : (mixedCheck b3197 || distinguishes numericPairs b3197) = true := by
  rw [show mixedCheck b3197 = true from (numericMixedCheck_eq b3197).symm.trans (by decide +kernel : numericMixedCheck b3197 = true), Bool.true_or]

def b3198 : Bucket := ([2700, 306, 969], [[8, 5, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs3198 : b3198.2.all (fun w => decide (numericShortKey w = b3198.1)) = true := by decide +kernel

private theorem pass3198 : (mixedCheck b3198 || distinguishes numericPairs b3198) = true := by
  rw [show mixedCheck b3198 = true from (numericMixedCheck_eq b3198).symm.trans (by decide +kernel : numericMixedCheck b3198 = true), Bool.true_or]

def b3199 : Bucket := ([2700, 310, 988], [[7, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3199 : b3199.2.all (fun w => decide (numericShortKey w = b3199.1)) = true := by decide +kernel

private theorem pass3199 : (mixedCheck b3199 || distinguishes numericPairs b3199) = true := by
  rw [show mixedCheck b3199 = true from (numericMixedCheck_eq b3199).symm.trans (by decide +kernel : numericMixedCheck b3199 = true), Bool.true_or]

def chunk24 : List Bucket := [b3072, b3073, b3074, b3075, b3076, b3077, b3078, b3079, b3080, b3081, b3082, b3083, b3084, b3085, b3086, b3087, b3088, b3089, b3090, b3091, b3092, b3093, b3094, b3095, b3096, b3097, b3098, b3099, b3100, b3101, b3102, b3103, b3104, b3105, b3106, b3107, b3108, b3109, b3110, b3111, b3112, b3113, b3114, b3115, b3116, b3117, b3118, b3119, b3120, b3121, b3122, b3123, b3124, b3125, b3126, b3127, b3128, b3129, b3130, b3131, b3132, b3133, b3134, b3135, b3136, b3137, b3138, b3139, b3140, b3141, b3142, b3143, b3144, b3145, b3146, b3147, b3148, b3149, b3150, b3151, b3152, b3153, b3154, b3155, b3156, b3157, b3158, b3159, b3160, b3161, b3162, b3163, b3164, b3165, b3166, b3167, b3168, b3169, b3170, b3171, b3172, b3173, b3174, b3175, b3176, b3177, b3178, b3179, b3180, b3181, b3182, b3183, b3184, b3185, b3186, b3187, b3188, b3189, b3190, b3191, b3192, b3193, b3194, b3195, b3196, b3197, b3198, b3199]

theorem chunk24_checks : chunk24.all (fun g => mixedCheck g || distinguishes numericPairs g) = true := by
  simp only [chunk24, List.all_cons, List.all_nil, Bool.true_and, pass3072, pass3073, pass3074, pass3075, pass3076, pass3077, pass3078, pass3079, pass3080, pass3081, pass3082, pass3083, pass3084, pass3085, pass3086, pass3087, pass3088, pass3089, pass3090, pass3091, pass3092, pass3093, pass3094, pass3095, pass3096, pass3097, pass3098, pass3099, pass3100, pass3101, pass3102, pass3103, pass3104, pass3105, pass3106, pass3107, pass3108, pass3109, pass3110, pass3111, pass3112, pass3113, pass3114, pass3115, pass3116, pass3117, pass3118, pass3119, pass3120, pass3121, pass3122, pass3123, pass3124, pass3125, pass3126, pass3127, pass3128, pass3129, pass3130, pass3131, pass3132, pass3133, pass3134, pass3135, pass3136, pass3137, pass3138, pass3139, pass3140, pass3141, pass3142, pass3143, pass3144, pass3145, pass3146, pass3147, pass3148, pass3149, pass3150, pass3151, pass3152, pass3153, pass3154, pass3155, pass3156, pass3157, pass3158, pass3159, pass3160, pass3161, pass3162, pass3163, pass3164, pass3165, pass3166, pass3167, pass3168, pass3169, pass3170, pass3171, pass3172, pass3173, pass3174, pass3175, pass3176, pass3177, pass3178, pass3179, pass3180, pass3181, pass3182, pass3183, pass3184, pass3185, pass3186, pass3187, pass3188, pass3189, pass3190, pass3191, pass3192, pass3193, pass3194, pass3195, pass3196, pass3197, pass3198, pass3199]

theorem chunk24_keys : chunk24.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk24, List.all_cons, List.all_nil, Bool.true_and, hs3072, hs3073, hs3074, hs3075, hs3076, hs3077, hs3078, hs3079, hs3080, hs3081, hs3082, hs3083, hs3084, hs3085, hs3086, hs3087, hs3088, hs3089, hs3090, hs3091, hs3092, hs3093, hs3094, hs3095, hs3096, hs3097, hs3098, hs3099, hs3100, hs3101, hs3102, hs3103, hs3104, hs3105, hs3106, hs3107, hs3108, hs3109, hs3110, hs3111, hs3112, hs3113, hs3114, hs3115, hs3116, hs3117, hs3118, hs3119, hs3120, hs3121, hs3122, hs3123, hs3124, hs3125, hs3126, hs3127, hs3128, hs3129, hs3130, hs3131, hs3132, hs3133, hs3134, hs3135, hs3136, hs3137, hs3138, hs3139, hs3140, hs3141, hs3142, hs3143, hs3144, hs3145, hs3146, hs3147, hs3148, hs3149, hs3150, hs3151, hs3152, hs3153, hs3154, hs3155, hs3156, hs3157, hs3158, hs3159, hs3160, hs3161, hs3162, hs3163, hs3164, hs3165, hs3166, hs3167, hs3168, hs3169, hs3170, hs3171, hs3172, hs3173, hs3174, hs3175, hs3176, hs3177, hs3178, hs3179, hs3180, hs3181, hs3182, hs3183, hs3184, hs3185, hs3186, hs3187, hs3188, hs3189, hs3190, hs3191, hs3192, hs3193, hs3194, hs3195, hs3196, hs3197, hs3198, hs3199]

end AllDiagrams.NumericCompact34
