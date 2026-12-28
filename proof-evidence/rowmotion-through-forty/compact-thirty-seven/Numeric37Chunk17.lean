import ReturnFeature

import ListCornerPeriodComparison

import MemoKey

namespace AllDiagrams.NumericCompact37

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b2176 : Bucket := ([2548, 329, 945], [[5, 5, 5, 5, 5, 3, 2, 2, 2, 2, 1]])

private theorem hs2176 : b2176.2.all (fun w => decide (numericShortKey w = b2176.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2176 : (mixedCheck b2176 || distinguishes numericPairs b2176) = true := by
  rw [show mixedCheck b2176 = true from (numericMixedCheck_eq b2176).symm.trans (by decide +kernel : numericMixedCheck b2176 = true), Bool.true_or]

private theorem pass2176 : (mixedCheck b2176 || distinguishes numericPairs b2176 || distinguishes (singletonReturnSignature [32]) b2176) = true := by
  rw [baseline2176, Bool.true_or]

def b2177 : Bucket := ([2549, 316, 900], [[6, 6, 6, 5, 5, 4, 3, 2]])

private theorem hs2177 : b2177.2.all (fun w => decide (numericShortKey w = b2177.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2177 : (mixedCheck b2177 || distinguishes numericPairs b2177) = true := by
  rw [show mixedCheck b2177 = true from (numericMixedCheck_eq b2177).symm.trans (by decide +kernel : numericMixedCheck b2177 = true), Bool.true_or]

private theorem pass2177 : (mixedCheck b2177 || distinguishes numericPairs b2177 || distinguishes (singletonReturnSignature [32]) b2177) = true := by
  rw [baseline2177, Bool.true_or]

def b2178 : Bucket := ([2549, 334, 968], [[5, 5, 5, 4, 4, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs2178 : b2178.2.all (fun w => decide (numericShortKey w = b2178.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2178 : (mixedCheck b2178 || distinguishes numericPairs b2178) = true := by
  rw [show mixedCheck b2178 = true from (numericMixedCheck_eq b2178).symm.trans (by decide +kernel : numericMixedCheck b2178 = true), Bool.true_or]

private theorem pass2178 : (mixedCheck b2178 || distinguishes numericPairs b2178 || distinguishes (singletonReturnSignature [32]) b2178) = true := by
  rw [baseline2178, Bool.true_or]

def b2179 : Bucket := ([2549, 354, 1137], [[8, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs2179 : b2179.2.all (fun w => decide (numericShortKey w = b2179.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2179 : (mixedCheck b2179 || distinguishes numericPairs b2179) = true := by
  rw [show mixedCheck b2179 = true from (numericMixedCheck_eq b2179).symm.trans (by decide +kernel : numericMixedCheck b2179 = true), Bool.true_or]

private theorem pass2179 : (mixedCheck b2179 || distinguishes numericPairs b2179 || distinguishes (singletonReturnSignature [32]) b2179) = true := by
  rw [baseline2179, Bool.true_or]

def b2180 : Bucket := ([2550, 346, 1057], [[5, 5, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2180 : b2180.2.all (fun w => decide (numericShortKey w = b2180.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2180 : (mixedCheck b2180 || distinguishes numericPairs b2180) = true := by
  rw [show mixedCheck b2180 = true from (numericMixedCheck_eq b2180).symm.trans (by decide +kernel : numericMixedCheck b2180 = true), Bool.true_or]

private theorem pass2180 : (mixedCheck b2180 || distinguishes numericPairs b2180 || distinguishes (singletonReturnSignature [32]) b2180) = true := by
  rw [baseline2180, Bool.true_or]

def b2181 : Bucket := ([2551, 383, 1173], [[11, 8, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2181 : b2181.2.all (fun w => decide (numericShortKey w = b2181.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2181 : (mixedCheck b2181 || distinguishes numericPairs b2181) = true := by
  rw [show mixedCheck b2181 = true from (numericMixedCheck_eq b2181).symm.trans (by decide +kernel : numericMixedCheck b2181 = true), Bool.true_or]

private theorem pass2181 : (mixedCheck b2181 || distinguishes numericPairs b2181 || distinguishes (singletonReturnSignature [32]) b2181) = true := by
  rw [baseline2181, Bool.true_or]

def b2182 : Bucket := ([2552, 353, 1057], [[6, 6, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2182 : b2182.2.all (fun w => decide (numericShortKey w = b2182.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2182 : (mixedCheck b2182 || distinguishes numericPairs b2182) = true := by
  rw [show mixedCheck b2182 = true from (numericMixedCheck_eq b2182).symm.trans (by decide +kernel : numericMixedCheck b2182 = true), Bool.true_or]

private theorem pass2182 : (mixedCheck b2182 || distinguishes numericPairs b2182 || distinguishes (singletonReturnSignature [32]) b2182) = true := by
  rw [baseline2182, Bool.true_or]

def b2183 : Bucket := ([2552, 356, 1037], [[5, 5, 5, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2183 : b2183.2.all (fun w => decide (numericShortKey w = b2183.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2183 : (mixedCheck b2183 || distinguishes numericPairs b2183) = true := by
  rw [show mixedCheck b2183 = true from (numericMixedCheck_eq b2183).symm.trans (by decide +kernel : numericMixedCheck b2183 = true), Bool.true_or]

private theorem pass2183 : (mixedCheck b2183 || distinguishes numericPairs b2183 || distinguishes (singletonReturnSignature [32]) b2183) = true := by
  rw [baseline2183, Bool.true_or]

def b2184 : Bucket := ([2553, 322, 932], [[5, 5, 4, 4, 4, 3, 3, 3, 2, 2, 2]])

private theorem hs2184 : b2184.2.all (fun w => decide (numericShortKey w = b2184.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2184 : (mixedCheck b2184 || distinguishes numericPairs b2184) = true := by
  rw [show mixedCheck b2184 = true from (numericMixedCheck_eq b2184).symm.trans (by decide +kernel : numericMixedCheck b2184 = true), Bool.true_or]

private theorem pass2184 : (mixedCheck b2184 || distinguishes numericPairs b2184 || distinguishes (singletonReturnSignature [32]) b2184) = true := by
  rw [baseline2184, Bool.true_or]

def b2185 : Bucket := ([2553, 331, 1001], [[5, 5, 3, 3, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs2185 : b2185.2.all (fun w => decide (numericShortKey w = b2185.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2185 : (mixedCheck b2185 || distinguishes numericPairs b2185) = true := by
  rw [show mixedCheck b2185 = true from (numericMixedCheck_eq b2185).symm.trans (by decide +kernel : numericMixedCheck b2185 = true), Bool.true_or]

private theorem pass2185 : (mixedCheck b2185 || distinguishes numericPairs b2185 || distinguishes (singletonReturnSignature [32]) b2185) = true := by
  rw [baseline2185, Bool.true_or]

def b2186 : Bucket := ([2553, 342, 1039], [[6, 4, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2186 : b2186.2.all (fun w => decide (numericShortKey w = b2186.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2186 : (mixedCheck b2186 || distinguishes numericPairs b2186) = true := by
  rw [show mixedCheck b2186 = true from (numericMixedCheck_eq b2186).symm.trans (by decide +kernel : numericMixedCheck b2186 = true), Bool.true_or]

private theorem pass2186 : (mixedCheck b2186 || distinguishes numericPairs b2186 || distinguishes (singletonReturnSignature [32]) b2186) = true := by
  rw [baseline2186, Bool.true_or]

def b2187 : Bucket := ([2553, 343, 993], [[6, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2187 : b2187.2.all (fun w => decide (numericShortKey w = b2187.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2187 : (mixedCheck b2187 || distinguishes numericPairs b2187) = true := by
  rw [show mixedCheck b2187 = true from (numericMixedCheck_eq b2187).symm.trans (by decide +kernel : numericMixedCheck b2187 = true), Bool.true_or]

private theorem pass2187 : (mixedCheck b2187 || distinguishes numericPairs b2187 || distinguishes (singletonReturnSignature [32]) b2187) = true := by
  rw [baseline2187, Bool.true_or]

def b2188 : Bucket := ([2553, 358, 1038], [[7, 6, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2188 : b2188.2.all (fun w => decide (numericShortKey w = b2188.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2188 : (mixedCheck b2188 || distinguishes numericPairs b2188) = true := by
  rw [show mixedCheck b2188 = true from (numericMixedCheck_eq b2188).symm.trans (by decide +kernel : numericMixedCheck b2188 = true), Bool.true_or]

private theorem pass2188 : (mixedCheck b2188 || distinguishes numericPairs b2188 || distinguishes (singletonReturnSignature [32]) b2188) = true := by
  rw [baseline2188, Bool.true_or]

def b2189 : Bucket := ([2554, 340, 1036], [[6, 4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2189 : b2189.2.all (fun w => decide (numericShortKey w = b2189.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2189 : (mixedCheck b2189 || distinguishes numericPairs b2189) = true := by
  rw [show mixedCheck b2189 = true from (numericMixedCheck_eq b2189).symm.trans (by decide +kernel : numericMixedCheck b2189 = true), Bool.true_or]

private theorem pass2189 : (mixedCheck b2189 || distinguishes numericPairs b2189 || distinguishes (singletonReturnSignature [32]) b2189) = true := by
  rw [baseline2189, Bool.true_or]

def b2190 : Bucket := ([2554, 348, 1004], [[5, 4, 4, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2190 : b2190.2.all (fun w => decide (numericShortKey w = b2190.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2190 : (mixedCheck b2190 || distinguishes numericPairs b2190) = true := by
  rw [show mixedCheck b2190 = true from (numericMixedCheck_eq b2190).symm.trans (by decide +kernel : numericMixedCheck b2190 = true), Bool.true_or]

private theorem pass2190 : (mixedCheck b2190 || distinguishes numericPairs b2190 || distinguishes (singletonReturnSignature [32]) b2190) = true := by
  rw [baseline2190, Bool.true_or]

def b2191 : Bucket := ([2554, 375, 1152], [[11, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2191 : b2191.2.all (fun w => decide (numericShortKey w = b2191.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2191 : (mixedCheck b2191 || distinguishes numericPairs b2191) = true := by
  rw [show mixedCheck b2191 = true from (numericMixedCheck_eq b2191).symm.trans (by decide +kernel : numericMixedCheck b2191 = true), Bool.true_or]

private theorem pass2191 : (mixedCheck b2191 || distinguishes numericPairs b2191 || distinguishes (singletonReturnSignature [32]) b2191) = true := by
  rw [baseline2191, Bool.true_or]

def b2192 : Bucket := ([2555, 348, 1039], [[5, 4, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2192 : b2192.2.all (fun w => decide (numericShortKey w = b2192.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2192 : (mixedCheck b2192 || distinguishes numericPairs b2192) = true := by
  rw [show mixedCheck b2192 = true from (numericMixedCheck_eq b2192).symm.trans (by decide +kernel : numericMixedCheck b2192 = true), Bool.true_or]

private theorem pass2192 : (mixedCheck b2192 || distinguishes numericPairs b2192 || distinguishes (singletonReturnSignature [32]) b2192) = true := by
  rw [baseline2192, Bool.true_or]

def b2193 : Bucket := ([2555, 352, 1036], [[5, 5, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2193 : b2193.2.all (fun w => decide (numericShortKey w = b2193.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2193 : (mixedCheck b2193 || distinguishes numericPairs b2193) = true := by
  rw [show mixedCheck b2193 = true from (numericMixedCheck_eq b2193).symm.trans (by decide +kernel : numericMixedCheck b2193 = true), Bool.true_or]

private theorem pass2193 : (mixedCheck b2193 || distinguishes numericPairs b2193 || distinguishes (singletonReturnSignature [32]) b2193) = true := by
  rw [baseline2193, Bool.true_or]

def b2194 : Bucket := ([2555, 354, 1035], [[7, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2194 : b2194.2.all (fun w => decide (numericShortKey w = b2194.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2194 : (mixedCheck b2194 || distinguishes numericPairs b2194) = true := by
  rw [show mixedCheck b2194 = true from (numericMixedCheck_eq b2194).symm.trans (by decide +kernel : numericMixedCheck b2194 = true), Bool.true_or]

private theorem pass2194 : (mixedCheck b2194 || distinguishes numericPairs b2194 || distinguishes (singletonReturnSignature [32]) b2194) = true := by
  rw [baseline2194, Bool.true_or]

def b2195 : Bucket := ([2555, 357, 1145], [[10, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2]])

private theorem hs2195 : b2195.2.all (fun w => decide (numericShortKey w = b2195.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2195 : (mixedCheck b2195 || distinguishes numericPairs b2195) = true := by
  rw [show mixedCheck b2195 = true from (numericMixedCheck_eq b2195).symm.trans (by decide +kernel : numericMixedCheck b2195 = true), Bool.true_or]

private theorem pass2195 : (mixedCheck b2195 || distinguishes numericPairs b2195 || distinguishes (singletonReturnSignature [32]) b2195) = true := by
  rw [baseline2195, Bool.true_or]

def b2196 : Bucket := ([2555, 362, 1075], [[7, 7, 6, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2196 : b2196.2.all (fun w => decide (numericShortKey w = b2196.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2196 : (mixedCheck b2196 || distinguishes numericPairs b2196) = true := by
  rw [show mixedCheck b2196 = true from (numericMixedCheck_eq b2196).symm.trans (by decide +kernel : numericMixedCheck b2196 = true), Bool.true_or]

private theorem pass2196 : (mixedCheck b2196 || distinguishes numericPairs b2196 || distinguishes (singletonReturnSignature [32]) b2196) = true := by
  rw [baseline2196, Bool.true_or]

def b2197 : Bucket := ([2555, 363, 1058], [[6, 6, 6, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2197 : b2197.2.all (fun w => decide (numericShortKey w = b2197.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2197 : (mixedCheck b2197 || distinguishes numericPairs b2197) = true := by
  rw [show mixedCheck b2197 = true from (numericMixedCheck_eq b2197).symm.trans (by decide +kernel : numericMixedCheck b2197 = true), Bool.true_or]

private theorem pass2197 : (mixedCheck b2197 || distinguishes numericPairs b2197 || distinguishes (singletonReturnSignature [32]) b2197) = true := by
  rw [baseline2197, Bool.true_or]

def b2198 : Bucket := ([2556, 331, 959], [[5, 5, 5, 5, 3, 3, 3, 2, 2, 2, 2]])

private theorem hs2198 : b2198.2.all (fun w => decide (numericShortKey w = b2198.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2198 : (mixedCheck b2198 || distinguishes numericPairs b2198) = true := by
  rw [show mixedCheck b2198 = true from (numericMixedCheck_eq b2198).symm.trans (by decide +kernel : numericMixedCheck b2198 = true), Bool.true_or]

private theorem pass2198 : (mixedCheck b2198 || distinguishes numericPairs b2198 || distinguishes (singletonReturnSignature [32]) b2198) = true := by
  rw [baseline2198, Bool.true_or]

def b2199 : Bucket := ([2558, 372, 1196], [[10, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2199 : b2199.2.all (fun w => decide (numericShortKey w = b2199.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2199 : (mixedCheck b2199 || distinguishes numericPairs b2199) = true := by
  rw [show mixedCheck b2199 = true from (numericMixedCheck_eq b2199).symm.trans (by decide +kernel : numericMixedCheck b2199 = true), Bool.true_or]

private theorem pass2199 : (mixedCheck b2199 || distinguishes numericPairs b2199 || distinguishes (singletonReturnSignature [32]) b2199) = true := by
  rw [baseline2199, Bool.true_or]

def b2200 : Bucket := ([2558, 383, 1189], [[12, 10, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2200 : b2200.2.all (fun w => decide (numericShortKey w = b2200.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2200 : (mixedCheck b2200 || distinguishes numericPairs b2200) = true := by
  rw [show mixedCheck b2200 = true from (numericMixedCheck_eq b2200).symm.trans (by decide +kernel : numericMixedCheck b2200 = true), Bool.true_or]

private theorem pass2200 : (mixedCheck b2200 || distinguishes numericPairs b2200 || distinguishes (singletonReturnSignature [32]) b2200) = true := by
  rw [baseline2200, Bool.true_or]

def b2201 : Bucket := ([2561, 324, 949], [[5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs2201 : b2201.2.all (fun w => decide (numericShortKey w = b2201.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2201 : (mixedCheck b2201 || distinguishes numericPairs b2201) = true := by
  rw [show mixedCheck b2201 = true from (numericMixedCheck_eq b2201).symm.trans (by decide +kernel : numericMixedCheck b2201 = true), Bool.true_or]

private theorem pass2201 : (mixedCheck b2201 || distinguishes numericPairs b2201 || distinguishes (singletonReturnSignature [32]) b2201) = true := by
  rw [baseline2201, Bool.true_or]

def b2202 : Bucket := ([2561, 344, 1025], [[5, 4, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2202 : b2202.2.all (fun w => decide (numericShortKey w = b2202.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2202 : (mixedCheck b2202 || distinguishes numericPairs b2202) = true := by
  rw [show mixedCheck b2202 = true from (numericMixedCheck_eq b2202).symm.trans (by decide +kernel : numericMixedCheck b2202 = true), Bool.true_or]

private theorem pass2202 : (mixedCheck b2202 || distinguishes numericPairs b2202 || distinguishes (singletonReturnSignature [32]) b2202) = true := by
  rw [baseline2202, Bool.true_or]

def b2203 : Bucket := ([2562, 310, 867], [[6, 5, 5, 5, 5, 5, 2, 2, 2]])

private theorem hs2203 : b2203.2.all (fun w => decide (numericShortKey w = b2203.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2203 : (mixedCheck b2203 || distinguishes numericPairs b2203) = true := by
  rw [show mixedCheck b2203 = true from (numericMixedCheck_eq b2203).symm.trans (by decide +kernel : numericMixedCheck b2203 = true), Bool.true_or]

private theorem pass2203 : (mixedCheck b2203 || distinguishes numericPairs b2203 || distinguishes (singletonReturnSignature [32]) b2203) = true := by
  rw [baseline2203, Bool.true_or]

def b2204 : Bucket := ([2562, 337, 1001], [[5, 5, 5, 5, 5, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs2204 : b2204.2.all (fun w => decide (numericShortKey w = b2204.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2204 : (mixedCheck b2204 || distinguishes numericPairs b2204) = true := by
  rw [show mixedCheck b2204 = true from (numericMixedCheck_eq b2204).symm.trans (by decide +kernel : numericMixedCheck b2204 = true), Bool.true_or]

private theorem pass2204 : (mixedCheck b2204 || distinguishes numericPairs b2204 || distinguishes (singletonReturnSignature [32]) b2204) = true := by
  rw [baseline2204, Bool.true_or]

def b2205 : Bucket := ([2562, 357, 1012], [[6, 6, 6, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2205 : b2205.2.all (fun w => decide (numericShortKey w = b2205.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2205 : (mixedCheck b2205 || distinguishes numericPairs b2205) = true := by
  rw [show mixedCheck b2205 = true from (numericMixedCheck_eq b2205).symm.trans (by decide +kernel : numericMixedCheck b2205 = true), Bool.true_or]

private theorem pass2205 : (mixedCheck b2205 || distinguishes numericPairs b2205 || distinguishes (singletonReturnSignature [32]) b2205) = true := by
  rw [baseline2205, Bool.true_or]

def b2206 : Bucket := ([2563, 332, 993], [[5, 5, 4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs2206 : b2206.2.all (fun w => decide (numericShortKey w = b2206.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2206 : (mixedCheck b2206 || distinguishes numericPairs b2206) = true := by
  rw [show mixedCheck b2206 = true from (numericMixedCheck_eq b2206).symm.trans (by decide +kernel : numericMixedCheck b2206 = true), Bool.true_or]

private theorem pass2206 : (mixedCheck b2206 || distinguishes numericPairs b2206 || distinguishes (singletonReturnSignature [32]) b2206) = true := by
  rw [baseline2206, Bool.true_or]

def b2207 : Bucket := ([2563, 375, 1161], [[11, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2207 : b2207.2.all (fun w => decide (numericShortKey w = b2207.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2207 : (mixedCheck b2207 || distinguishes numericPairs b2207) = true := by
  rw [show mixedCheck b2207 = true from (numericMixedCheck_eq b2207).symm.trans (by decide +kernel : numericMixedCheck b2207 = true), Bool.true_or]

private theorem pass2207 : (mixedCheck b2207 || distinguishes numericPairs b2207 || distinguishes (singletonReturnSignature [32]) b2207) = true := by
  rw [baseline2207, Bool.true_or]

def b2208 : Bucket := ([2565, 357, 1155], [[8, 3, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2208 : b2208.2.all (fun w => decide (numericShortKey w = b2208.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2208 : (mixedCheck b2208 || distinguishes numericPairs b2208) = true := by
  rw [show mixedCheck b2208 = true from (numericMixedCheck_eq b2208).symm.trans (by decide +kernel : numericMixedCheck b2208 = true), Bool.true_or]

private theorem pass2208 : (mixedCheck b2208 || distinguishes numericPairs b2208 || distinguishes (singletonReturnSignature [32]) b2208) = true := by
  rw [baseline2208, Bool.true_or]

def b2209 : Bucket := ([2569, 328, 949], [[5, 4, 4, 4, 4, 3, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs2209 : b2209.2.all (fun w => decide (numericShortKey w = b2209.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2209 : (mixedCheck b2209 || distinguishes numericPairs b2209) = true := by
  rw [show mixedCheck b2209 = true from (numericMixedCheck_eq b2209).symm.trans (by decide +kernel : numericMixedCheck b2209 = true), Bool.true_or]

private theorem pass2209 : (mixedCheck b2209 || distinguishes numericPairs b2209 || distinguishes (singletonReturnSignature [32]) b2209) = true := by
  rw [baseline2209, Bool.true_or]

def b2210 : Bucket := ([2569, 357, 1061], [[5, 5, 5, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2210 : b2210.2.all (fun w => decide (numericShortKey w = b2210.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2210 : (mixedCheck b2210 || distinguishes numericPairs b2210) = true := by
  rw [show mixedCheck b2210 = true from (numericMixedCheck_eq b2210).symm.trans (by decide +kernel : numericMixedCheck b2210 = true), Bool.true_or]

private theorem pass2210 : (mixedCheck b2210 || distinguishes numericPairs b2210 || distinguishes (singletonReturnSignature [32]) b2210) = true := by
  rw [baseline2210, Bool.true_or]

def b2211 : Bucket := ([2569, 362, 1179], [[9, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2211 : b2211.2.all (fun w => decide (numericShortKey w = b2211.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2211 : (mixedCheck b2211 || distinguishes numericPairs b2211) = true := by
  rw [show mixedCheck b2211 = true from (numericMixedCheck_eq b2211).symm.trans (by decide +kernel : numericMixedCheck b2211 = true), Bool.true_or]

private theorem pass2211 : (mixedCheck b2211 || distinguishes numericPairs b2211 || distinguishes (singletonReturnSignature [32]) b2211) = true := by
  rw [baseline2211, Bool.true_or]

def b2212 : Bucket := ([2570, 320, 946], [[6, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs2212 : b2212.2.all (fun w => decide (numericShortKey w = b2212.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2212 : (mixedCheck b2212 || distinguishes numericPairs b2212) = true := by
  rw [show mixedCheck b2212 = true from (numericMixedCheck_eq b2212).symm.trans (by decide +kernel : numericMixedCheck b2212 = true), Bool.true_or]

private theorem pass2212 : (mixedCheck b2212 || distinguishes numericPairs b2212 || distinguishes (singletonReturnSignature [32]) b2212) = true := by
  rw [baseline2212, Bool.true_or]

def b2213 : Bucket := ([2570, 343, 1036], [[5, 4, 4, 4, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2213 : b2213.2.all (fun w => decide (numericShortKey w = b2213.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2213 : (mixedCheck b2213 || distinguishes numericPairs b2213) = true := by
  rw [show mixedCheck b2213 = true from (numericMixedCheck_eq b2213).symm.trans (by decide +kernel : numericMixedCheck b2213 = true), Bool.true_or]

private theorem pass2213 : (mixedCheck b2213 || distinguishes numericPairs b2213 || distinguishes (singletonReturnSignature [32]) b2213) = true := by
  rw [baseline2213, Bool.true_or]

def b2214 : Bucket := ([2570, 349, 1010], [[6, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2214 : b2214.2.all (fun w => decide (numericShortKey w = b2214.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2214 : (mixedCheck b2214 || distinguishes numericPairs b2214) = true := by
  rw [show mixedCheck b2214 = true from (numericMixedCheck_eq b2214).symm.trans (by decide +kernel : numericMixedCheck b2214 = true), Bool.true_or]

private theorem pass2214 : (mixedCheck b2214 || distinguishes numericPairs b2214 || distinguishes (singletonReturnSignature [32]) b2214) = true := by
  rw [baseline2214, Bool.true_or]

def b2215 : Bucket := ([2570, 362, 1160], [[8, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2215 : b2215.2.all (fun w => decide (numericShortKey w = b2215.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2215 : (mixedCheck b2215 || distinguishes numericPairs b2215) = true := by
  rw [show mixedCheck b2215 = true from (numericMixedCheck_eq b2215).symm.trans (by decide +kernel : numericMixedCheck b2215 = true), Bool.true_or]

private theorem pass2215 : (mixedCheck b2215 || distinguishes numericPairs b2215 || distinguishes (singletonReturnSignature [32]) b2215) = true := by
  rw [baseline2215, Bool.true_or]

def b2216 : Bucket := ([2570, 363, 1066], [[7, 6, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2216 : b2216.2.all (fun w => decide (numericShortKey w = b2216.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2216 : (mixedCheck b2216 || distinguishes numericPairs b2216) = true := by
  rw [show mixedCheck b2216 = true from (numericMixedCheck_eq b2216).symm.trans (by decide +kernel : numericMixedCheck b2216 = true), Bool.true_or]

private theorem pass2216 : (mixedCheck b2216 || distinguishes numericPairs b2216 || distinguishes (singletonReturnSignature [32]) b2216) = true := by
  rw [baseline2216, Bool.true_or]

def b2217 : Bucket := ([2570, 368, 1064], [[7, 7, 7, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2217 : b2217.2.all (fun w => decide (numericShortKey w = b2217.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2217 : (mixedCheck b2217 || distinguishes numericPairs b2217) = true := by
  rw [show mixedCheck b2217 = true from (numericMixedCheck_eq b2217).symm.trans (by decide +kernel : numericMixedCheck b2217 = true), Bool.true_or]

private theorem pass2217 : (mixedCheck b2217 || distinguishes numericPairs b2217 || distinguishes (singletonReturnSignature [32]) b2217) = true := by
  rw [baseline2217, Bool.true_or]

def b2218 : Bucket := ([2571, 331, 975], [[5, 5, 5, 3, 3, 3, 3, 2, 2, 2, 2, 2]])

private theorem hs2218 : b2218.2.all (fun w => decide (numericShortKey w = b2218.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2218 : (mixedCheck b2218 || distinguishes numericPairs b2218) = true := by
  rw [show mixedCheck b2218 = true from (numericMixedCheck_eq b2218).symm.trans (by decide +kernel : numericMixedCheck b2218 = true), Bool.true_or]

private theorem pass2218 : (mixedCheck b2218 || distinguishes numericPairs b2218 || distinguishes (singletonReturnSignature [32]) b2218) = true := by
  rw [baseline2218, Bool.true_or]

def b2219 : Bucket := ([2571, 331, 991], [[5, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs2219 : b2219.2.all (fun w => decide (numericShortKey w = b2219.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2219 : (mixedCheck b2219 || distinguishes numericPairs b2219) = true := by
  rw [show mixedCheck b2219 = true from (numericMixedCheck_eq b2219).symm.trans (by decide +kernel : numericMixedCheck b2219 = true), Bool.true_or]

private theorem pass2219 : (mixedCheck b2219 || distinguishes numericPairs b2219 || distinguishes (singletonReturnSignature [32]) b2219) = true := by
  rw [baseline2219, Bool.true_or]

def b2220 : Bucket := ([2572, 361, 1177], [[9, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2220 : b2220.2.all (fun w => decide (numericShortKey w = b2220.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2220 : (mixedCheck b2220 || distinguishes numericPairs b2220) = true := by
  rw [show mixedCheck b2220 = true from (numericMixedCheck_eq b2220).symm.trans (by decide +kernel : numericMixedCheck b2220 = true), Bool.true_or]

private theorem pass2220 : (mixedCheck b2220 || distinguishes numericPairs b2220 || distinguishes (singletonReturnSignature [32]) b2220) = true := by
  rw [baseline2220, Bool.true_or]

def b2221 : Bucket := ([2574, 364, 1172], [[8, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2221 : b2221.2.all (fun w => decide (numericShortKey w = b2221.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2221 : (mixedCheck b2221 || distinguishes numericPairs b2221) = true := by
  rw [show mixedCheck b2221 = true from (numericMixedCheck_eq b2221).symm.trans (by decide +kernel : numericMixedCheck b2221 = true), Bool.true_or]

private theorem pass2221 : (mixedCheck b2221 || distinguishes numericPairs b2221 || distinguishes (singletonReturnSignature [32]) b2221) = true := by
  rw [baseline2221, Bool.true_or]

def b2222 : Bucket := ([2574, 391, 1235], [[14, 6, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2222 : b2222.2.all (fun w => decide (numericShortKey w = b2222.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2222 : (mixedCheck b2222 || distinguishes numericPairs b2222) = true := by
  rw [show mixedCheck b2222 = true from (numericMixedCheck_eq b2222).symm.trans (by decide +kernel : numericMixedCheck b2222 = true), Bool.true_or]

private theorem pass2222 : (mixedCheck b2222 || distinguishes numericPairs b2222 || distinguishes (singletonReturnSignature [32]) b2222) = true := by
  rw [baseline2222, Bool.true_or]

def b2223 : Bucket := ([2575, 325, 951], [[5, 4, 4, 4, 4, 4, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs2223 : b2223.2.all (fun w => decide (numericShortKey w = b2223.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2223 : (mixedCheck b2223 || distinguishes numericPairs b2223) = true := by
  rw [show mixedCheck b2223 = true from (numericMixedCheck_eq b2223).symm.trans (by decide +kernel : numericMixedCheck b2223 = true), Bool.true_or]

private theorem pass2223 : (mixedCheck b2223 || distinguishes numericPairs b2223 || distinguishes (singletonReturnSignature [32]) b2223) = true := by
  rw [baseline2223, Bool.true_or]

def b2224 : Bucket := ([2575, 365, 1069], [[7, 7, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2224 : b2224.2.all (fun w => decide (numericShortKey w = b2224.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2224 : (mixedCheck b2224 || distinguishes numericPairs b2224) = true := by
  rw [show mixedCheck b2224 = true from (numericMixedCheck_eq b2224).symm.trans (by decide +kernel : numericMixedCheck b2224 = true), Bool.true_or]

private theorem pass2224 : (mixedCheck b2224 || distinguishes numericPairs b2224 || distinguishes (singletonReturnSignature [32]) b2224) = true := by
  rw [baseline2224, Bool.true_or]

def b2225 : Bucket := ([2576, 322, 941], [[5, 5, 5, 4, 3, 3, 3, 3, 3, 2, 1]])

private theorem hs2225 : b2225.2.all (fun w => decide (numericShortKey w = b2225.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2225 : (mixedCheck b2225 || distinguishes numericPairs b2225) = true := by
  rw [show mixedCheck b2225 = true from (numericMixedCheck_eq b2225).symm.trans (by decide +kernel : numericMixedCheck b2225 = true), Bool.true_or]

private theorem pass2225 : (mixedCheck b2225 || distinguishes numericPairs b2225 || distinguishes (singletonReturnSignature [32]) b2225) = true := by
  rw [baseline2225, Bool.true_or]

def b2226 : Bucket := ([2576, 327, 969], [[5, 4, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs2226 : b2226.2.all (fun w => decide (numericShortKey w = b2226.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2226 : (mixedCheck b2226 || distinguishes numericPairs b2226) = true := by
  rw [show mixedCheck b2226 = true from (numericMixedCheck_eq b2226).symm.trans (by decide +kernel : numericMixedCheck b2226 = true), Bool.true_or]

private theorem pass2226 : (mixedCheck b2226 || distinguishes numericPairs b2226 || distinguishes (singletonReturnSignature [32]) b2226) = true := by
  rw [baseline2226, Bool.true_or]

def b2227 : Bucket := ([2576, 332, 960], [[5, 5, 5, 5, 4, 3, 2, 2, 2, 2, 2]])

private theorem hs2227 : b2227.2.all (fun w => decide (numericShortKey w = b2227.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2227 : (mixedCheck b2227 || distinguishes numericPairs b2227) = true := by
  rw [show mixedCheck b2227 = true from (numericMixedCheck_eq b2227).symm.trans (by decide +kernel : numericMixedCheck b2227 = true), Bool.true_or]

private theorem pass2227 : (mixedCheck b2227 || distinguishes numericPairs b2227 || distinguishes (singletonReturnSignature [32]) b2227) = true := by
  rw [baseline2227, Bool.true_or]

def b2228 : Bucket := ([2576, 345, 1105], [[7, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs2228 : b2228.2.all (fun w => decide (numericShortKey w = b2228.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2228 : (mixedCheck b2228 || distinguishes numericPairs b2228) = true := by
  rw [show mixedCheck b2228 = true from (numericMixedCheck_eq b2228).symm.trans (by decide +kernel : numericMixedCheck b2228 = true), Bool.true_or]

private theorem pass2228 : (mixedCheck b2228 || distinguishes numericPairs b2228 || distinguishes (singletonReturnSignature [32]) b2228) = true := by
  rw [baseline2228, Bool.true_or]

def b2229 : Bucket := ([2576, 347, 1015], [[5, 5, 5, 5, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2229 : b2229.2.all (fun w => decide (numericShortKey w = b2229.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2229 : (mixedCheck b2229 || distinguishes numericPairs b2229) = true := by
  rw [show mixedCheck b2229 = true from (numericMixedCheck_eq b2229).symm.trans (by decide +kernel : numericMixedCheck b2229 = true), Bool.true_or]

private theorem pass2229 : (mixedCheck b2229 || distinguishes numericPairs b2229 || distinguishes (singletonReturnSignature [32]) b2229) = true := by
  rw [baseline2229, Bool.true_or]

def b2230 : Bucket := ([2576, 378, 1250], [[10, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2230 : b2230.2.all (fun w => decide (numericShortKey w = b2230.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2230 : (mixedCheck b2230 || distinguishes numericPairs b2230) = true := by
  rw [show mixedCheck b2230 = true from (numericMixedCheck_eq b2230).symm.trans (by decide +kernel : numericMixedCheck b2230 = true), Bool.true_or]

private theorem pass2230 : (mixedCheck b2230 || distinguishes numericPairs b2230 || distinguishes (singletonReturnSignature [32]) b2230) = true := by
  rw [baseline2230, Bool.true_or]

def b2231 : Bucket := ([2577, 338, 1006], [[6, 5, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs2231 : b2231.2.all (fun w => decide (numericShortKey w = b2231.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2231 : (mixedCheck b2231 || distinguishes numericPairs b2231) = true := by
  rw [show mixedCheck b2231 = true from (numericMixedCheck_eq b2231).symm.trans (by decide +kernel : numericMixedCheck b2231 = true), Bool.true_or]

private theorem pass2231 : (mixedCheck b2231 || distinguishes numericPairs b2231 || distinguishes (singletonReturnSignature [32]) b2231) = true := by
  rw [baseline2231, Bool.true_or]

def b2232 : Bucket := ([2577, 349, 1054], [[5, 5, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2232 : b2232.2.all (fun w => decide (numericShortKey w = b2232.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2232 : (mixedCheck b2232 || distinguishes numericPairs b2232) = true := by
  rw [show mixedCheck b2232 = true from (numericMixedCheck_eq b2232).symm.trans (by decide +kernel : numericMixedCheck b2232 = true), Bool.true_or]

private theorem pass2232 : (mixedCheck b2232 || distinguishes numericPairs b2232 || distinguishes (singletonReturnSignature [32]) b2232) = true := by
  rw [baseline2232, Bool.true_or]

def b2233 : Bucket := ([2577, 371, 1193], [[10, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2233 : b2233.2.all (fun w => decide (numericShortKey w = b2233.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2233 : (mixedCheck b2233 || distinguishes numericPairs b2233) = true := by
  rw [show mixedCheck b2233 = true from (numericMixedCheck_eq b2233).symm.trans (by decide +kernel : numericMixedCheck b2233 = true), Bool.true_or]

private theorem pass2233 : (mixedCheck b2233 || distinguishes numericPairs b2233 || distinguishes (singletonReturnSignature [32]) b2233) = true := by
  rw [baseline2233, Bool.true_or]

def b2234 : Bucket := ([2578, 355, 1066], [[9, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2234 : b2234.2.all (fun w => decide (numericShortKey w = b2234.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2234 : (mixedCheck b2234 || distinguishes numericPairs b2234) = true := by
  rw [show mixedCheck b2234 = true from (numericMixedCheck_eq b2234).symm.trans (by decide +kernel : numericMixedCheck b2234 = true), Bool.true_or]

private theorem pass2234 : (mixedCheck b2234 || distinguishes numericPairs b2234 || distinguishes (singletonReturnSignature [32]) b2234) = true := by
  rw [baseline2234, Bool.true_or]

def b2235 : Bucket := ([2580, 365, 1097], [[7, 7, 7, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2235 : b2235.2.all (fun w => decide (numericShortKey w = b2235.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2235 : (mixedCheck b2235 || distinguishes numericPairs b2235) = true := by
  rw [show mixedCheck b2235 = true from (numericMixedCheck_eq b2235).symm.trans (by decide +kernel : numericMixedCheck b2235 = true), Bool.true_or]

private theorem pass2235 : (mixedCheck b2235 || distinguishes numericPairs b2235 || distinguishes (singletonReturnSignature [32]) b2235) = true := by
  rw [baseline2235, Bool.true_or]

def b2236 : Bucket := ([2580, 372, 1190], [[11, 8, 8, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2236 : b2236.2.all (fun w => decide (numericShortKey w = b2236.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2236 : (mixedCheck b2236 || distinguishes numericPairs b2236) = true := by
  rw [show mixedCheck b2236 = true from (numericMixedCheck_eq b2236).symm.trans (by decide +kernel : numericMixedCheck b2236 = true), Bool.true_or]

private theorem pass2236 : (mixedCheck b2236 || distinguishes numericPairs b2236 || distinguishes (singletonReturnSignature [32]) b2236) = true := by
  rw [baseline2236, Bool.true_or]

def b2237 : Bucket := ([2581, 326, 969], [[5, 5, 5, 3, 3, 3, 3, 3, 3, 2, 1, 1]])

private theorem hs2237 : b2237.2.all (fun w => decide (numericShortKey w = b2237.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2237 : (mixedCheck b2237 || distinguishes numericPairs b2237) = true := by
  rw [show mixedCheck b2237 = true from (numericMixedCheck_eq b2237).symm.trans (by decide +kernel : numericMixedCheck b2237 = true), Bool.true_or]

private theorem pass2237 : (mixedCheck b2237 || distinguishes numericPairs b2237 || distinguishes (singletonReturnSignature [32]) b2237) = true := by
  rw [baseline2237, Bool.true_or]

def b2238 : Bucket := ([2581, 377, 1191], [[8, 8, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2238 : b2238.2.all (fun w => decide (numericShortKey w = b2238.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2238 : (mixedCheck b2238 || distinguishes numericPairs b2238) = true := by
  rw [show mixedCheck b2238 = true from (numericMixedCheck_eq b2238).symm.trans (by decide +kernel : numericMixedCheck b2238 = true), Bool.true_or]

private theorem pass2238 : (mixedCheck b2238 || distinguishes numericPairs b2238 || distinguishes (singletonReturnSignature [32]) b2238) = true := by
  rw [baseline2238, Bool.true_or]

def b2239 : Bucket := ([2582, 357, 999], [[6, 5, 5, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2239 : b2239.2.all (fun w => decide (numericShortKey w = b2239.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2239 : (mixedCheck b2239 || distinguishes numericPairs b2239) = true := by
  rw [show mixedCheck b2239 = true from (numericMixedCheck_eq b2239).symm.trans (by decide +kernel : numericMixedCheck b2239 = true), Bool.true_or]

private theorem pass2239 : (mixedCheck b2239 || distinguishes numericPairs b2239 || distinguishes (singletonReturnSignature [32]) b2239) = true := by
  rw [baseline2239, Bool.true_or]

def b2240 : Bucket := ([2583, 342, 1028], [[5, 5, 5, 4, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs2240 : b2240.2.all (fun w => decide (numericShortKey w = b2240.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2240 : (mixedCheck b2240 || distinguishes numericPairs b2240) = true := by
  rw [show mixedCheck b2240 = true from (numericMixedCheck_eq b2240).symm.trans (by decide +kernel : numericMixedCheck b2240 = true), Bool.true_or]

private theorem pass2240 : (mixedCheck b2240 || distinguishes numericPairs b2240 || distinguishes (singletonReturnSignature [32]) b2240) = true := by
  rw [baseline2240, Bool.true_or]

def b2241 : Bucket := ([2584, 334, 1015], [[6, 5, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs2241 : b2241.2.all (fun w => decide (numericShortKey w = b2241.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2241 : (mixedCheck b2241 || distinguishes numericPairs b2241) = true := by
  rw [show mixedCheck b2241 = true from (numericMixedCheck_eq b2241).symm.trans (by decide +kernel : numericMixedCheck b2241 = true), Bool.true_or]

private theorem pass2241 : (mixedCheck b2241 || distinguishes numericPairs b2241 || distinguishes (singletonReturnSignature [32]) b2241) = true := by
  rw [baseline2241, Bool.true_or]

def b2242 : Bucket := ([2584, 351, 996], [[6, 5, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2242 : b2242.2.all (fun w => decide (numericShortKey w = b2242.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2242 : (mixedCheck b2242 || distinguishes numericPairs b2242) = true := by
  rw [show mixedCheck b2242 = true from (numericMixedCheck_eq b2242).symm.trans (by decide +kernel : numericMixedCheck b2242 = true), Bool.true_or]

private theorem pass2242 : (mixedCheck b2242 || distinguishes numericPairs b2242 || distinguishes (singletonReturnSignature [32]) b2242) = true := by
  rw [baseline2242, Bool.true_or]

def b2243 : Bucket := ([2584, 362, 1081], [[8, 6, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2243 : b2243.2.all (fun w => decide (numericShortKey w = b2243.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2243 : (mixedCheck b2243 || distinguishes numericPairs b2243) = true := by
  rw [show mixedCheck b2243 = true from (numericMixedCheck_eq b2243).symm.trans (by decide +kernel : numericMixedCheck b2243 = true), Bool.true_or]

private theorem pass2243 : (mixedCheck b2243 || distinguishes numericPairs b2243 || distinguishes (singletonReturnSignature [32]) b2243) = true := by
  rw [baseline2243, Bool.true_or]

def b2244 : Bucket := ([2585, 341, 1009], [[6, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2244 : b2244.2.all (fun w => decide (numericShortKey w = b2244.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2244 : (mixedCheck b2244 || distinguishes numericPairs b2244) = true := by
  rw [show mixedCheck b2244 = true from (numericMixedCheck_eq b2244).symm.trans (by decide +kernel : numericMixedCheck b2244 = true), Bool.true_or]

private theorem pass2244 : (mixedCheck b2244 || distinguishes numericPairs b2244 || distinguishes (singletonReturnSignature [32]) b2244) = true := by
  rw [baseline2244, Bool.true_or]

def b2245 : Bucket := ([2585, 383, 1202], [[10, 9, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2245 : b2245.2.all (fun w => decide (numericShortKey w = b2245.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2245 : (mixedCheck b2245 || distinguishes numericPairs b2245) = true := by
  rw [show mixedCheck b2245 = true from (numericMixedCheck_eq b2245).symm.trans (by decide +kernel : numericMixedCheck b2245 = true), Bool.true_or]

private theorem pass2245 : (mixedCheck b2245 || distinguishes numericPairs b2245 || distinguishes (singletonReturnSignature [32]) b2245) = true := by
  rw [baseline2245, Bool.true_or]

def b2246 : Bucket := ([2587, 352, 997], [[6, 5, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2246 : b2246.2.all (fun w => decide (numericShortKey w = b2246.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2246 : (mixedCheck b2246 || distinguishes numericPairs b2246) = true := by
  rw [show mixedCheck b2246 = true from (numericMixedCheck_eq b2246).symm.trans (by decide +kernel : numericMixedCheck b2246 = true), Bool.true_or]

private theorem pass2246 : (mixedCheck b2246 || distinguishes numericPairs b2246 || distinguishes (singletonReturnSignature [32]) b2246) = true := by
  rw [baseline2246, Bool.true_or]

def b2247 : Bucket := ([2587, 381, 1208], [[10, 9, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2247 : b2247.2.all (fun w => decide (numericShortKey w = b2247.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2247 : (mixedCheck b2247 || distinguishes numericPairs b2247) = true := by
  rw [show mixedCheck b2247 = true from (numericMixedCheck_eq b2247).symm.trans (by decide +kernel : numericMixedCheck b2247 = true), Bool.true_or]

private theorem pass2247 : (mixedCheck b2247 || distinguishes numericPairs b2247 || distinguishes (singletonReturnSignature [32]) b2247) = true := by
  rw [baseline2247, Bool.true_or]

def b2248 : Bucket := ([2588, 341, 1012], [[5, 4, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2248 : b2248.2.all (fun w => decide (numericShortKey w = b2248.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2248 : (mixedCheck b2248 || distinguishes numericPairs b2248) = true := by
  rw [show mixedCheck b2248 = true from (numericMixedCheck_eq b2248).symm.trans (by decide +kernel : numericMixedCheck b2248 = true), Bool.true_or]

private theorem pass2248 : (mixedCheck b2248 || distinguishes numericPairs b2248 || distinguishes (singletonReturnSignature [32]) b2248) = true := by
  rw [baseline2248, Bool.true_or]

def b2249 : Bucket := ([2588, 357, 1063], [[5, 5, 5, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2249 : b2249.2.all (fun w => decide (numericShortKey w = b2249.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2249 : (mixedCheck b2249 || distinguishes numericPairs b2249) = true := by
  rw [show mixedCheck b2249 = true from (numericMixedCheck_eq b2249).symm.trans (by decide +kernel : numericMixedCheck b2249 = true), Bool.true_or]

private theorem pass2249 : (mixedCheck b2249 || distinguishes numericPairs b2249 || distinguishes (singletonReturnSignature [32]) b2249) = true := by
  rw [baseline2249, Bool.true_or]

def b2250 : Bucket := ([2588, 370, 1190], [[11, 11, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2250 : b2250.2.all (fun w => decide (numericShortKey w = b2250.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2250 : (mixedCheck b2250 || distinguishes numericPairs b2250) = true := by
  rw [show mixedCheck b2250 = true from (numericMixedCheck_eq b2250).symm.trans (by decide +kernel : numericMixedCheck b2250 = true), Bool.true_or]

private theorem pass2250 : (mixedCheck b2250 || distinguishes numericPairs b2250 || distinguishes (singletonReturnSignature [32]) b2250) = true := by
  rw [baseline2250, Bool.true_or]

def b2251 : Bucket := ([2588, 377, 1193], [[13, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1], [13, 11, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2251 : b2251.2.all (fun w => decide (numericShortKey w = b2251.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2251 : (mixedCheck b2251 || distinguishes numericPairs b2251) = true := by
  rw [show mixedCheck b2251 = true from (numericMixedCheck_eq b2251).symm.trans (by decide +kernel : numericMixedCheck b2251 = true), Bool.true_or]

private theorem pass2251 : (mixedCheck b2251 || distinguishes numericPairs b2251 || distinguishes (singletonReturnSignature [32]) b2251) = true := by
  rw [baseline2251, Bool.true_or]

def b2252 : Bucket := ([2590, 360, 1072], [[7, 4, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2252 : b2252.2.all (fun w => decide (numericShortKey w = b2252.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2252 : (mixedCheck b2252 || distinguishes numericPairs b2252) = true := by
  rw [show mixedCheck b2252 = true from (numericMixedCheck_eq b2252).symm.trans (by decide +kernel : numericMixedCheck b2252 = true), Bool.true_or]

private theorem pass2252 : (mixedCheck b2252 || distinguishes numericPairs b2252 || distinguishes (singletonReturnSignature [32]) b2252) = true := by
  rw [baseline2252, Bool.true_or]

def b2253 : Bucket := ([2590, 369, 1102], [[7, 7, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2253 : b2253.2.all (fun w => decide (numericShortKey w = b2253.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2253 : (mixedCheck b2253 || distinguishes numericPairs b2253) = true := by
  rw [show mixedCheck b2253 = true from (numericMixedCheck_eq b2253).symm.trans (by decide +kernel : numericMixedCheck b2253 = true), Bool.true_or]

private theorem pass2253 : (mixedCheck b2253 || distinguishes numericPairs b2253 || distinguishes (singletonReturnSignature [32]) b2253) = true := by
  rw [baseline2253, Bool.true_or]

def b2254 : Bucket := ([2591, 320, 931], [[5, 5, 4, 4, 4, 4, 3, 3, 2, 2, 1]])

private theorem hs2254 : b2254.2.all (fun w => decide (numericShortKey w = b2254.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2254 : (mixedCheck b2254 || distinguishes numericPairs b2254) = true := by
  rw [show mixedCheck b2254 = true from (numericMixedCheck_eq b2254).symm.trans (by decide +kernel : numericMixedCheck b2254 = true), Bool.true_or]

private theorem pass2254 : (mixedCheck b2254 || distinguishes numericPairs b2254 || distinguishes (singletonReturnSignature [32]) b2254) = true := by
  rw [baseline2254, Bool.true_or]

def b2255 : Bucket := ([2591, 381, 1164], [[10, 10, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2255 : b2255.2.all (fun w => decide (numericShortKey w = b2255.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2255 : (mixedCheck b2255 || distinguishes numericPairs b2255) = true := by
  rw [show mixedCheck b2255 = true from (numericMixedCheck_eq b2255).symm.trans (by decide +kernel : numericMixedCheck b2255 = true), Bool.true_or]

private theorem pass2255 : (mixedCheck b2255 || distinguishes numericPairs b2255 || distinguishes (singletonReturnSignature [32]) b2255) = true := by
  rw [baseline2255, Bool.true_or]

def b2256 : Bucket := ([2595, 367, 1182], [[11, 9, 8, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2256 : b2256.2.all (fun w => decide (numericShortKey w = b2256.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2256 : (mixedCheck b2256 || distinguishes numericPairs b2256) = true := by
  rw [show mixedCheck b2256 = true from (numericMixedCheck_eq b2256).symm.trans (by decide +kernel : numericMixedCheck b2256 = true), Bool.true_or]

private theorem pass2256 : (mixedCheck b2256 || distinguishes numericPairs b2256 || distinguishes (singletonReturnSignature [32]) b2256) = true := by
  rw [baseline2256, Bool.true_or]

def b2257 : Bucket := ([2596, 326, 972], [[9, 4, 3, 3, 3, 3, 3, 3, 3, 3]])

private theorem hs2257 : b2257.2.all (fun w => decide (numericShortKey w = b2257.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2257 : (mixedCheck b2257 || distinguishes numericPairs b2257) = true := by
  rw [show mixedCheck b2257 = true from (numericMixedCheck_eq b2257).symm.trans (by decide +kernel : numericMixedCheck b2257 = true), Bool.true_or]

private theorem pass2257 : (mixedCheck b2257 || distinguishes numericPairs b2257 || distinguishes (singletonReturnSignature [32]) b2257) = true := by
  rw [baseline2257, Bool.true_or]

def b2258 : Bucket := ([2596, 327, 959], [[5, 5, 5, 4, 3, 3, 3, 3, 2, 2, 2]])

private theorem hs2258 : b2258.2.all (fun w => decide (numericShortKey w = b2258.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2258 : (mixedCheck b2258 || distinguishes numericPairs b2258) = true := by
  rw [show mixedCheck b2258 = true from (numericMixedCheck_eq b2258).symm.trans (by decide +kernel : numericMixedCheck b2258 = true), Bool.true_or]

private theorem pass2258 : (mixedCheck b2258 || distinguishes numericPairs b2258 || distinguishes (singletonReturnSignature [32]) b2258) = true := by
  rw [baseline2258, Bool.true_or]

def b2259 : Bucket := ([2596, 329, 975], [[5, 4, 4, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs2259 : b2259.2.all (fun w => decide (numericShortKey w = b2259.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2259 : (mixedCheck b2259 || distinguishes numericPairs b2259) = true := by
  rw [show mixedCheck b2259 = true from (numericMixedCheck_eq b2259).symm.trans (by decide +kernel : numericMixedCheck b2259 = true), Bool.true_or]

private theorem pass2259 : (mixedCheck b2259 || distinguishes numericPairs b2259 || distinguishes (singletonReturnSignature [32]) b2259) = true := by
  rw [baseline2259, Bool.true_or]

def b2260 : Bucket := ([2596, 358, 1150], [[8, 6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs2260 : b2260.2.all (fun w => decide (numericShortKey w = b2260.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2260 : (mixedCheck b2260 || distinguishes numericPairs b2260) = true := by
  rw [show mixedCheck b2260 = true from (numericMixedCheck_eq b2260).symm.trans (by decide +kernel : numericMixedCheck b2260 = true), Bool.true_or]

private theorem pass2260 : (mixedCheck b2260 || distinguishes numericPairs b2260 || distinguishes (singletonReturnSignature [32]) b2260) = true := by
  rw [baseline2260, Bool.true_or]

def b2261 : Bucket := ([2597, 355, 1052], [[6, 6, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2261 : b2261.2.all (fun w => decide (numericShortKey w = b2261.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2261 : (mixedCheck b2261 || distinguishes numericPairs b2261) = true := by
  rw [show mixedCheck b2261 = true from (numericMixedCheck_eq b2261).symm.trans (by decide +kernel : numericMixedCheck b2261 = true), Bool.true_or]

private theorem pass2261 : (mixedCheck b2261 || distinguishes numericPairs b2261 || distinguishes (singletonReturnSignature [32]) b2261) = true := by
  rw [baseline2261, Bool.true_or]

def b2262 : Bucket := ([2598, 366, 1198], [[9, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2262 : b2262.2.all (fun w => decide (numericShortKey w = b2262.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2262 : (mixedCheck b2262 || distinguishes numericPairs b2262) = true := by
  rw [show mixedCheck b2262 = true from (numericMixedCheck_eq b2262).symm.trans (by decide +kernel : numericMixedCheck b2262 = true), Bool.true_or]

private theorem pass2262 : (mixedCheck b2262 || distinguishes numericPairs b2262 || distinguishes (singletonReturnSignature [32]) b2262) = true := by
  rw [baseline2262, Bool.true_or]

def b2263 : Bucket := ([2598, 387, 1243], [[13, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2263 : b2263.2.all (fun w => decide (numericShortKey w = b2263.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2263 : (mixedCheck b2263 || distinguishes numericPairs b2263) = true := by
  rw [show mixedCheck b2263 = true from (numericMixedCheck_eq b2263).symm.trans (by decide +kernel : numericMixedCheck b2263 = true), Bool.true_or]

private theorem pass2263 : (mixedCheck b2263 || distinguishes numericPairs b2263 || distinguishes (singletonReturnSignature [32]) b2263) = true := by
  rw [baseline2263, Bool.true_or]

def b2264 : Bucket := ([2600, 341, 1026], [[5, 4, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2264 : b2264.2.all (fun w => decide (numericShortKey w = b2264.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2264 : (mixedCheck b2264 || distinguishes numericPairs b2264) = true := by
  rw [show mixedCheck b2264 = true from (numericMixedCheck_eq b2264).symm.trans (by decide +kernel : numericMixedCheck b2264 = true), Bool.true_or]

private theorem pass2264 : (mixedCheck b2264 || distinguishes numericPairs b2264 || distinguishes (singletonReturnSignature [32]) b2264) = true := by
  rw [baseline2264, Bool.true_or]

def b2265 : Bucket := ([2600, 347, 1051], [[5, 4, 4, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2265 : b2265.2.all (fun w => decide (numericShortKey w = b2265.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2265 : (mixedCheck b2265 || distinguishes numericPairs b2265) = true := by
  rw [show mixedCheck b2265 = true from (numericMixedCheck_eq b2265).symm.trans (by decide +kernel : numericMixedCheck b2265 = true), Bool.true_or]

private theorem pass2265 : (mixedCheck b2265 || distinguishes numericPairs b2265 || distinguishes (singletonReturnSignature [32]) b2265) = true := by
  rw [baseline2265, Bool.true_or]

def b2266 : Bucket := ([2601, 330, 967], [[5, 5, 5, 5, 4, 4, 2, 2, 2, 2, 1]])

private theorem hs2266 : b2266.2.all (fun w => decide (numericShortKey w = b2266.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2266 : (mixedCheck b2266 || distinguishes numericPairs b2266) = true := by
  rw [show mixedCheck b2266 = true from (numericMixedCheck_eq b2266).symm.trans (by decide +kernel : numericMixedCheck b2266 = true), Bool.true_or]

private theorem pass2266 : (mixedCheck b2266 || distinguishes numericPairs b2266 || distinguishes (singletonReturnSignature [32]) b2266) = true := by
  rw [baseline2266, Bool.true_or]

def b2267 : Bucket := ([2601, 338, 1021], [[5, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2267 : b2267.2.all (fun w => decide (numericShortKey w = b2267.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2267 : (mixedCheck b2267 || distinguishes numericPairs b2267) = true := by
  rw [show mixedCheck b2267 = true from (numericMixedCheck_eq b2267).symm.trans (by decide +kernel : numericMixedCheck b2267 = true), Bool.true_or]

private theorem pass2267 : (mixedCheck b2267 || distinguishes numericPairs b2267 || distinguishes (singletonReturnSignature [32]) b2267) = true := by
  rw [baseline2267, Bool.true_or]

def b2268 : Bucket := ([2601, 349, 1019], [[5, 4, 4, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2268 : b2268.2.all (fun w => decide (numericShortKey w = b2268.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2268 : (mixedCheck b2268 || distinguishes numericPairs b2268) = true := by
  rw [show mixedCheck b2268 = true from (numericMixedCheck_eq b2268).symm.trans (by decide +kernel : numericMixedCheck b2268 = true), Bool.true_or]

private theorem pass2268 : (mixedCheck b2268 || distinguishes numericPairs b2268 || distinguishes (singletonReturnSignature [32]) b2268) = true := by
  rw [baseline2268, Bool.true_or]

def b2269 : Bucket := ([2601, 349, 1059], [[5, 5, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2269 : b2269.2.all (fun w => decide (numericShortKey w = b2269.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2269 : (mixedCheck b2269 || distinguishes numericPairs b2269) = true := by
  rw [show mixedCheck b2269 = true from (numericMixedCheck_eq b2269).symm.trans (by decide +kernel : numericMixedCheck b2269 = true), Bool.true_or]

private theorem pass2269 : (mixedCheck b2269 || distinguishes numericPairs b2269 || distinguishes (singletonReturnSignature [32]) b2269) = true := by
  rw [baseline2269, Bool.true_or]

def b2270 : Bucket := ([2601, 376, 1179], [[11, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2270 : b2270.2.all (fun w => decide (numericShortKey w = b2270.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2270 : (mixedCheck b2270 || distinguishes numericPairs b2270) = true := by
  rw [show mixedCheck b2270 = true from (numericMixedCheck_eq b2270).symm.trans (by decide +kernel : numericMixedCheck b2270 = true), Bool.true_or]

private theorem pass2270 : (mixedCheck b2270 || distinguishes numericPairs b2270 || distinguishes (singletonReturnSignature [32]) b2270) = true := by
  rw [baseline2270, Bool.true_or]

def b2271 : Bucket := ([2604, 316, 900], [[6, 6, 6, 6, 6, 2, 2, 2, 1]])

private theorem hs2271 : b2271.2.all (fun w => decide (numericShortKey w = b2271.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2271 : (mixedCheck b2271 || distinguishes numericPairs b2271) = true := by
  rw [show mixedCheck b2271 = true from (numericMixedCheck_eq b2271).symm.trans (by decide +kernel : numericMixedCheck b2271 = true), Bool.true_or]

private theorem pass2271 : (mixedCheck b2271 || distinguishes numericPairs b2271 || distinguishes (singletonReturnSignature [32]) b2271) = true := by
  rw [baseline2271, Bool.true_or]

def b2272 : Bucket := ([2604, 316, 930], [[7, 7, 7, 6, 6, 1, 1, 1, 1]])

private theorem hs2272 : b2272.2.all (fun w => decide (numericShortKey w = b2272.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2272 : (mixedCheck b2272 || distinguishes numericPairs b2272) = true := by
  rw [show mixedCheck b2272 = true from (numericMixedCheck_eq b2272).symm.trans (by decide +kernel : numericMixedCheck b2272 = true), Bool.true_or]

private theorem pass2272 : (mixedCheck b2272 || distinguishes numericPairs b2272 || distinguishes (singletonReturnSignature [32]) b2272) = true := by
  rw [baseline2272, Bool.true_or]

def b2273 : Bucket := ([2605, 316, 910], [[6, 6, 4, 4, 4, 4, 3, 3, 3]])

private theorem hs2273 : b2273.2.all (fun w => decide (numericShortKey w = b2273.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2273 : (mixedCheck b2273 || distinguishes numericPairs b2273) = true := by
  rw [show mixedCheck b2273 = true from (numericMixedCheck_eq b2273).symm.trans (by decide +kernel : numericMixedCheck b2273 = true), Bool.true_or]

private theorem pass2273 : (mixedCheck b2273 || distinguishes numericPairs b2273 || distinguishes (singletonReturnSignature [32]) b2273) = true := by
  rw [baseline2273, Bool.true_or]

def b2274 : Bucket := ([2605, 341, 1057], [[6, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2274 : b2274.2.all (fun w => decide (numericShortKey w = b2274.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2274 : (mixedCheck b2274 || distinguishes numericPairs b2274) = true := by
  rw [show mixedCheck b2274 = true from (numericMixedCheck_eq b2274).symm.trans (by decide +kernel : numericMixedCheck b2274 = true), Bool.true_or]

private theorem pass2274 : (mixedCheck b2274 || distinguishes numericPairs b2274 || distinguishes (singletonReturnSignature [32]) b2274) = true := by
  rw [baseline2274, Bool.true_or]

def b2275 : Bucket := ([2605, 378, 1204], [[10, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2275 : b2275.2.all (fun w => decide (numericShortKey w = b2275.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2275 : (mixedCheck b2275 || distinguishes numericPairs b2275) = true := by
  rw [show mixedCheck b2275 = true from (numericMixedCheck_eq b2275).symm.trans (by decide +kernel : numericMixedCheck b2275 = true), Bool.true_or]

private theorem pass2275 : (mixedCheck b2275 || distinguishes numericPairs b2275 || distinguishes (singletonReturnSignature [32]) b2275) = true := by
  rw [baseline2275, Bool.true_or]

def b2276 : Bucket := ([2608, 367, 1202], [[9, 4, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2276 : b2276.2.all (fun w => decide (numericShortKey w = b2276.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2276 : (mixedCheck b2276 || distinguishes numericPairs b2276) = true := by
  rw [show mixedCheck b2276 = true from (numericMixedCheck_eq b2276).symm.trans (by decide +kernel : numericMixedCheck b2276 = true), Bool.true_or]

private theorem pass2276 : (mixedCheck b2276 || distinguishes numericPairs b2276 || distinguishes (singletonReturnSignature [32]) b2276) = true := by
  rw [baseline2276, Bool.true_or]

def b2277 : Bucket := ([2608, 375, 1195], [[11, 11, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2277 : b2277.2.all (fun w => decide (numericShortKey w = b2277.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2277 : (mixedCheck b2277 || distinguishes numericPairs b2277) = true := by
  rw [show mixedCheck b2277 = true from (numericMixedCheck_eq b2277).symm.trans (by decide +kernel : numericMixedCheck b2277 = true), Bool.true_or]

private theorem pass2277 : (mixedCheck b2277 || distinguishes numericPairs b2277 || distinguishes (singletonReturnSignature [32]) b2277) = true := by
  rw [baseline2277, Bool.true_or]

def b2278 : Bucket := ([2609, 332, 1007], [[8, 4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs2278 : b2278.2.all (fun w => decide (numericShortKey w = b2278.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2278 : (mixedCheck b2278 || distinguishes numericPairs b2278) = true := by
  rw [show mixedCheck b2278 = true from (numericMixedCheck_eq b2278).symm.trans (by decide +kernel : numericMixedCheck b2278 = true), Bool.true_or]

private theorem pass2278 : (mixedCheck b2278 || distinguishes numericPairs b2278 || distinguishes (singletonReturnSignature [32]) b2278) = true := by
  rw [baseline2278, Bool.true_or]

def b2279 : Bucket := ([2610, 318, 934], [[7, 7, 7, 7, 5, 1, 1, 1, 1]])

private theorem hs2279 : b2279.2.all (fun w => decide (numericShortKey w = b2279.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2279 : (mixedCheck b2279 || distinguishes numericPairs b2279) = true := by
  rw [show mixedCheck b2279 = true from (numericMixedCheck_eq b2279).symm.trans (by decide +kernel : numericMixedCheck b2279 = true), Bool.true_or]

private theorem pass2279 : (mixedCheck b2279 || distinguishes numericPairs b2279 || distinguishes (singletonReturnSignature [32]) b2279) = true := by
  rw [baseline2279, Bool.true_or]

def b2280 : Bucket := ([2610, 322, 951], [[5, 4, 4, 4, 3, 3, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs2280 : b2280.2.all (fun w => decide (numericShortKey w = b2280.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2280 : (mixedCheck b2280 || distinguishes numericPairs b2280) = true := by
  rw [show mixedCheck b2280 = true from (numericMixedCheck_eq b2280).symm.trans (by decide +kernel : numericMixedCheck b2280 = true), Bool.true_or]

private theorem pass2280 : (mixedCheck b2280 || distinguishes numericPairs b2280 || distinguishes (singletonReturnSignature [32]) b2280) = true := by
  rw [baseline2280, Bool.true_or]

def b2281 : Bucket := ([2610, 343, 1024], [[5, 4, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2281 : b2281.2.all (fun w => decide (numericShortKey w = b2281.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2281 : (mixedCheck b2281 || distinguishes numericPairs b2281) = true := by
  rw [show mixedCheck b2281 = true from (numericMixedCheck_eq b2281).symm.trans (by decide +kernel : numericMixedCheck b2281 = true), Bool.true_or]

private theorem pass2281 : (mixedCheck b2281 || distinguishes numericPairs b2281 || distinguishes (singletonReturnSignature [32]) b2281) = true := by
  rw [baseline2281, Bool.true_or]

def b2282 : Bucket := ([2610, 373, 1114], [[8, 8, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2282 : b2282.2.all (fun w => decide (numericShortKey w = b2282.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2282 : (mixedCheck b2282 || distinguishes numericPairs b2282) = true := by
  rw [show mixedCheck b2282 = true from (numericMixedCheck_eq b2282).symm.trans (by decide +kernel : numericMixedCheck b2282 = true), Bool.true_or]

private theorem pass2282 : (mixedCheck b2282 || distinguishes numericPairs b2282 || distinguishes (singletonReturnSignature [32]) b2282) = true := by
  rw [baseline2282, Bool.true_or]

def b2283 : Bucket := ([2611, 311, 909], [[6, 4, 4, 4, 3, 3, 3, 3, 3, 3, 1]])

private theorem hs2283 : b2283.2.all (fun w => decide (numericShortKey w = b2283.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2283 : (mixedCheck b2283 || distinguishes numericPairs b2283) = true := by
  rw [show mixedCheck b2283 = true from (numericMixedCheck_eq b2283).symm.trans (by decide +kernel : numericMixedCheck b2283 = true), Bool.true_or]

private theorem pass2283 : (mixedCheck b2283 || distinguishes numericPairs b2283 || distinguishes (singletonReturnSignature [32]) b2283) = true := by
  rw [baseline2283, Bool.true_or]

def b2284 : Bucket := ([2611, 313, 895], [[6, 5, 5, 3, 3, 3, 3, 3, 3, 3]])

private theorem hs2284 : b2284.2.all (fun w => decide (numericShortKey w = b2284.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2284 : (mixedCheck b2284 || distinguishes numericPairs b2284) = true := by
  rw [show mixedCheck b2284 = true from (numericMixedCheck_eq b2284).symm.trans (by decide +kernel : numericMixedCheck b2284 = true), Bool.true_or]

private theorem pass2284 : (mixedCheck b2284 || distinguishes numericPairs b2284 || distinguishes (singletonReturnSignature [32]) b2284) = true := by
  rw [baseline2284, Bool.true_or]

def b2285 : Bucket := ([2611, 329, 966], [[5, 5, 5, 5, 3, 3, 3, 3, 2, 2, 1]])

private theorem hs2285 : b2285.2.all (fun w => decide (numericShortKey w = b2285.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2285 : (mixedCheck b2285 || distinguishes numericPairs b2285) = true := by
  rw [show mixedCheck b2285 = true from (numericMixedCheck_eq b2285).symm.trans (by decide +kernel : numericMixedCheck b2285 = true), Bool.true_or]

private theorem pass2285 : (mixedCheck b2285 || distinguishes numericPairs b2285 || distinguishes (singletonReturnSignature [32]) b2285) = true := by
  rw [baseline2285, Bool.true_or]

def b2286 : Bucket := ([2611, 338, 994], [[5, 5, 5, 5, 4, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs2286 : b2286.2.all (fun w => decide (numericShortKey w = b2286.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2286 : (mixedCheck b2286 || distinguishes numericPairs b2286) = true := by
  rw [show mixedCheck b2286 = true from (numericMixedCheck_eq b2286).symm.trans (by decide +kernel : numericMixedCheck b2286 = true), Bool.true_or]

private theorem pass2286 : (mixedCheck b2286 || distinguishes numericPairs b2286 || distinguishes (singletonReturnSignature [32]) b2286) = true := by
  rw [baseline2286, Bool.true_or]

def b2287 : Bucket := ([2611, 364, 1169], [[11, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs2287 : b2287.2.all (fun w => decide (numericShortKey w = b2287.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2287 : (mixedCheck b2287 || distinguishes numericPairs b2287) = true := by
  rw [show mixedCheck b2287 = true from (numericMixedCheck_eq b2287).symm.trans (by decide +kernel : numericMixedCheck b2287 = true), Bool.true_or]

private theorem pass2287 : (mixedCheck b2287 || distinguishes numericPairs b2287 || distinguishes (singletonReturnSignature [32]) b2287) = true := by
  rw [baseline2287, Bool.true_or]

def b2288 : Bucket := ([2611, 383, 1215], [[10, 8, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2288 : b2288.2.all (fun w => decide (numericShortKey w = b2288.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2288 : (mixedCheck b2288 || distinguishes numericPairs b2288) = true := by
  rw [show mixedCheck b2288 = true from (numericMixedCheck_eq b2288).symm.trans (by decide +kernel : numericMixedCheck b2288 = true), Bool.true_or]

private theorem pass2288 : (mixedCheck b2288 || distinguishes numericPairs b2288 || distinguishes (singletonReturnSignature [32]) b2288) = true := by
  rw [baseline2288, Bool.true_or]

def b2289 : Bucket := ([2613, 324, 962], [[5, 4, 4, 3, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs2289 : b2289.2.all (fun w => decide (numericShortKey w = b2289.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2289 : (mixedCheck b2289 || distinguishes numericPairs b2289) = true := by
  rw [show mixedCheck b2289 = true from (numericMixedCheck_eq b2289).symm.trans (by decide +kernel : numericMixedCheck b2289 = true), Bool.true_or]

private theorem pass2289 : (mixedCheck b2289 || distinguishes numericPairs b2289 || distinguishes (singletonReturnSignature [32]) b2289) = true := by
  rw [baseline2289, Bool.true_or]

def b2290 : Bucket := ([2613, 365, 1055], [[8, 8, 8, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2290 : b2290.2.all (fun w => decide (numericShortKey w = b2290.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2290 : (mixedCheck b2290 || distinguishes numericPairs b2290) = true := by
  rw [show mixedCheck b2290 = true from (numericMixedCheck_eq b2290).symm.trans (by decide +kernel : numericMixedCheck b2290 = true), Bool.true_or]

private theorem pass2290 : (mixedCheck b2290 || distinguishes numericPairs b2290 || distinguishes (singletonReturnSignature [32]) b2290) = true := by
  rw [baseline2290, Bool.true_or]

def b2291 : Bucket := ([2613, 384, 1211], [[10, 8, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2291 : b2291.2.all (fun w => decide (numericShortKey w = b2291.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2291 : (mixedCheck b2291 || distinguishes numericPairs b2291) = true := by
  rw [show mixedCheck b2291 = true from (numericMixedCheck_eq b2291).symm.trans (by decide +kernel : numericMixedCheck b2291 = true), Bool.true_or]

private theorem pass2291 : (mixedCheck b2291 || distinguishes numericPairs b2291 || distinguishes (singletonReturnSignature [32]) b2291) = true := by
  rw [baseline2291, Bool.true_or]

def b2292 : Bucket := ([2615, 345, 1014], [[6, 5, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2292 : b2292.2.all (fun w => decide (numericShortKey w = b2292.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2292 : (mixedCheck b2292 || distinguishes numericPairs b2292) = true := by
  rw [show mixedCheck b2292 = true from (numericMixedCheck_eq b2292).symm.trans (by decide +kernel : numericMixedCheck b2292 = true), Bool.true_or]

private theorem pass2292 : (mixedCheck b2292 || distinguishes numericPairs b2292 || distinguishes (singletonReturnSignature [32]) b2292) = true := by
  rw [baseline2292, Bool.true_or]

def b2293 : Bucket := ([2615, 351, 1141], [[8, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs2293 : b2293.2.all (fun w => decide (numericShortKey w = b2293.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2293 : (mixedCheck b2293 || distinguishes numericPairs b2293) = true := by
  rw [show mixedCheck b2293 = true from (numericMixedCheck_eq b2293).symm.trans (by decide +kernel : numericMixedCheck b2293 = true), Bool.true_or]

private theorem pass2293 : (mixedCheck b2293 || distinguishes numericPairs b2293 || distinguishes (singletonReturnSignature [32]) b2293) = true := by
  rw [baseline2293, Bool.true_or]

def b2294 : Bucket := ([2615, 352, 1059], [[8, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2294 : b2294.2.all (fun w => decide (numericShortKey w = b2294.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2294 : (mixedCheck b2294 || distinguishes numericPairs b2294) = true := by
  rw [show mixedCheck b2294 = true from (numericMixedCheck_eq b2294).symm.trans (by decide +kernel : numericMixedCheck b2294 = true), Bool.true_or]

private theorem pass2294 : (mixedCheck b2294 || distinguishes numericPairs b2294 || distinguishes (singletonReturnSignature [32]) b2294) = true := by
  rw [baseline2294, Bool.true_or]

def b2295 : Bucket := ([2616, 321, 945], [[5, 5, 5, 4, 4, 4, 4, 2, 2, 1, 1]])

private theorem hs2295 : b2295.2.all (fun w => decide (numericShortKey w = b2295.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2295 : (mixedCheck b2295 || distinguishes numericPairs b2295) = true := by
  rw [show mixedCheck b2295 = true from (numericMixedCheck_eq b2295).symm.trans (by decide +kernel : numericMixedCheck b2295 = true), Bool.true_or]

private theorem pass2295 : (mixedCheck b2295 || distinguishes numericPairs b2295 || distinguishes (singletonReturnSignature [32]) b2295) = true := by
  rw [baseline2295, Bool.true_or]

def b2296 : Bucket := ([2616, 341, 1035], [[5, 4, 4, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2296 : b2296.2.all (fun w => decide (numericShortKey w = b2296.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2296 : (mixedCheck b2296 || distinguishes numericPairs b2296) = true := by
  rw [show mixedCheck b2296 = true from (numericMixedCheck_eq b2296).symm.trans (by decide +kernel : numericMixedCheck b2296 = true), Bool.true_or]

private theorem pass2296 : (mixedCheck b2296 || distinguishes numericPairs b2296 || distinguishes (singletonReturnSignature [32]) b2296) = true := by
  rw [baseline2296, Bool.true_or]

def b2297 : Bucket := ([2616, 383, 1235], [[11, 7, 7, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2297 : b2297.2.all (fun w => decide (numericShortKey w = b2297.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2297 : (mixedCheck b2297 || distinguishes numericPairs b2297) = true := by
  rw [show mixedCheck b2297 = true from (numericMixedCheck_eq b2297).symm.trans (by decide +kernel : numericMixedCheck b2297 = true), Bool.true_or]

private theorem pass2297 : (mixedCheck b2297 || distinguishes numericPairs b2297 || distinguishes (singletonReturnSignature [32]) b2297) = true := by
  rw [baseline2297, Bool.true_or]

def b2298 : Bucket := ([2616, 388, 1224], [[12, 8, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2298 : b2298.2.all (fun w => decide (numericShortKey w = b2298.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2298 : (mixedCheck b2298 || distinguishes numericPairs b2298) = true := by
  rw [show mixedCheck b2298 = true from (numericMixedCheck_eq b2298).symm.trans (by decide +kernel : numericMixedCheck b2298 = true), Bool.true_or]

private theorem pass2298 : (mixedCheck b2298 || distinguishes numericPairs b2298 || distinguishes (singletonReturnSignature [32]) b2298) = true := by
  rw [baseline2298, Bool.true_or]

def b2299 : Bucket := ([2617, 323, 957], [[6, 4, 4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs2299 : b2299.2.all (fun w => decide (numericShortKey w = b2299.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2299 : (mixedCheck b2299 || distinguishes numericPairs b2299) = true := by
  rw [show mixedCheck b2299 = true from (numericMixedCheck_eq b2299).symm.trans (by decide +kernel : numericMixedCheck b2299 = true), Bool.true_or]

private theorem pass2299 : (mixedCheck b2299 || distinguishes numericPairs b2299 || distinguishes (singletonReturnSignature [32]) b2299) = true := by
  rw [baseline2299, Bool.true_or]

def b2300 : Bucket := ([2618, 350, 1025], [[6, 4, 4, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2300 : b2300.2.all (fun w => decide (numericShortKey w = b2300.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2300 : (mixedCheck b2300 || distinguishes numericPairs b2300) = true := by
  rw [show mixedCheck b2300 = true from (numericMixedCheck_eq b2300).symm.trans (by decide +kernel : numericMixedCheck b2300 = true), Bool.true_or]

private theorem pass2300 : (mixedCheck b2300 || distinguishes numericPairs b2300 || distinguishes (singletonReturnSignature [32]) b2300) = true := by
  rw [baseline2300, Bool.true_or]

def b2301 : Bucket := ([2618, 365, 1201], [[9, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2301 : b2301.2.all (fun w => decide (numericShortKey w = b2301.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2301 : (mixedCheck b2301 || distinguishes numericPairs b2301) = true := by
  rw [show mixedCheck b2301 = true from (numericMixedCheck_eq b2301).symm.trans (by decide +kernel : numericMixedCheck b2301 = true), Bool.true_or]

private theorem pass2301 : (mixedCheck b2301 || distinguishes numericPairs b2301 || distinguishes (singletonReturnSignature [32]) b2301) = true := by
  rw [baseline2301, Bool.true_or]

def b2302 : Bucket := ([2618, 390, 1280], [[12, 6, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2302 : b2302.2.all (fun w => decide (numericShortKey w = b2302.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2302 : (mixedCheck b2302 || distinguishes numericPairs b2302) = true := by
  rw [show mixedCheck b2302 = true from (numericMixedCheck_eq b2302).symm.trans (by decide +kernel : numericMixedCheck b2302 = true), Bool.true_or]

private theorem pass2302 : (mixedCheck b2302 || distinguishes numericPairs b2302 || distinguishes (singletonReturnSignature [32]) b2302) = true := by
  rw [baseline2302, Bool.true_or]

def b2303 : Bucket := ([2619, 387, 1219], [[12, 9, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2303 : b2303.2.all (fun w => decide (numericShortKey w = b2303.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline2303 : (mixedCheck b2303 || distinguishes numericPairs b2303) = true := by
  rw [show mixedCheck b2303 = true from (numericMixedCheck_eq b2303).symm.trans (by decide +kernel : numericMixedCheck b2303 = true), Bool.true_or]

private theorem pass2303 : (mixedCheck b2303 || distinguishes numericPairs b2303 || distinguishes (singletonReturnSignature [32]) b2303) = true := by
  rw [baseline2303, Bool.true_or]

def chunk17 : List Bucket := [b2176, b2177, b2178, b2179, b2180, b2181, b2182, b2183, b2184, b2185, b2186, b2187, b2188, b2189, b2190, b2191, b2192, b2193, b2194, b2195, b2196, b2197, b2198, b2199, b2200, b2201, b2202, b2203, b2204, b2205, b2206, b2207, b2208, b2209, b2210, b2211, b2212, b2213, b2214, b2215, b2216, b2217, b2218, b2219, b2220, b2221, b2222, b2223, b2224, b2225, b2226, b2227, b2228, b2229, b2230, b2231, b2232, b2233, b2234, b2235, b2236, b2237, b2238, b2239, b2240, b2241, b2242, b2243, b2244, b2245, b2246, b2247, b2248, b2249, b2250, b2251, b2252, b2253, b2254, b2255, b2256, b2257, b2258, b2259, b2260, b2261, b2262, b2263, b2264, b2265, b2266, b2267, b2268, b2269, b2270, b2271, b2272, b2273, b2274, b2275, b2276, b2277, b2278, b2279, b2280, b2281, b2282, b2283, b2284, b2285, b2286, b2287, b2288, b2289, b2290, b2291, b2292, b2293, b2294, b2295, b2296, b2297, b2298, b2299, b2300, b2301, b2302, b2303]

theorem chunk17_checks : chunk17.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnSignature [32]) g) = true := by
  simp only [chunk17, List.all_cons, List.all_nil, Bool.true_and, pass2176, pass2177, pass2178, pass2179, pass2180, pass2181, pass2182, pass2183, pass2184, pass2185, pass2186, pass2187, pass2188, pass2189, pass2190, pass2191, pass2192, pass2193, pass2194, pass2195, pass2196, pass2197, pass2198, pass2199, pass2200, pass2201, pass2202, pass2203, pass2204, pass2205, pass2206, pass2207, pass2208, pass2209, pass2210, pass2211, pass2212, pass2213, pass2214, pass2215, pass2216, pass2217, pass2218, pass2219, pass2220, pass2221, pass2222, pass2223, pass2224, pass2225, pass2226, pass2227, pass2228, pass2229, pass2230, pass2231, pass2232, pass2233, pass2234, pass2235, pass2236, pass2237, pass2238, pass2239, pass2240, pass2241, pass2242, pass2243, pass2244, pass2245, pass2246, pass2247, pass2248, pass2249, pass2250, pass2251, pass2252, pass2253, pass2254, pass2255, pass2256, pass2257, pass2258, pass2259, pass2260, pass2261, pass2262, pass2263, pass2264, pass2265, pass2266, pass2267, pass2268, pass2269, pass2270, pass2271, pass2272, pass2273, pass2274, pass2275, pass2276, pass2277, pass2278, pass2279, pass2280, pass2281, pass2282, pass2283, pass2284, pass2285, pass2286, pass2287, pass2288, pass2289, pass2290, pass2291, pass2292, pass2293, pass2294, pass2295, pass2296, pass2297, pass2298, pass2299, pass2300, pass2301, pass2302, pass2303]

theorem chunk17_keys : chunk17.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk17, List.all_cons, List.all_nil, Bool.true_and, hs2176, hs2177, hs2178, hs2179, hs2180, hs2181, hs2182, hs2183, hs2184, hs2185, hs2186, hs2187, hs2188, hs2189, hs2190, hs2191, hs2192, hs2193, hs2194, hs2195, hs2196, hs2197, hs2198, hs2199, hs2200, hs2201, hs2202, hs2203, hs2204, hs2205, hs2206, hs2207, hs2208, hs2209, hs2210, hs2211, hs2212, hs2213, hs2214, hs2215, hs2216, hs2217, hs2218, hs2219, hs2220, hs2221, hs2222, hs2223, hs2224, hs2225, hs2226, hs2227, hs2228, hs2229, hs2230, hs2231, hs2232, hs2233, hs2234, hs2235, hs2236, hs2237, hs2238, hs2239, hs2240, hs2241, hs2242, hs2243, hs2244, hs2245, hs2246, hs2247, hs2248, hs2249, hs2250, hs2251, hs2252, hs2253, hs2254, hs2255, hs2256, hs2257, hs2258, hs2259, hs2260, hs2261, hs2262, hs2263, hs2264, hs2265, hs2266, hs2267, hs2268, hs2269, hs2270, hs2271, hs2272, hs2273, hs2274, hs2275, hs2276, hs2277, hs2278, hs2279, hs2280, hs2281, hs2282, hs2283, hs2284, hs2285, hs2286, hs2287, hs2288, hs2289, hs2290, hs2291, hs2292, hs2293, hs2294, hs2295, hs2296, hs2297, hs2298, hs2299, hs2300, hs2301, hs2302, hs2303]

end AllDiagrams.NumericCompact37
