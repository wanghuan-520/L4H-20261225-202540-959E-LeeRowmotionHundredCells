import Area38Feature

import ListCornerPeriodComparison

import MemoKey

namespace AllDiagrams.NumericCompact38

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b5248 : Bucket := ([4223, 404, 1470], [[7, 7, 6, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5248 : b5248.2.all (fun w => decide (numericShortKey w = b5248.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5248 : (mixedCheck b5248 || distinguishes numericPairs b5248) = true := by
  rw [show mixedCheck b5248 = true from (numericMixedCheck_eq b5248).symm.trans (by decide +kernel : numericMixedCheck b5248 = true), Bool.true_or]

private theorem pass5248 : (mixedCheck b5248 || distinguishes numericPairs b5248 || distinguishes area38Feature b5248) = true := by
  rw [baseline5248, Bool.true_or]

def b5249 : Bucket := ([4223, 413, 1479], [[10, 9, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5249 : b5249.2.all (fun w => decide (numericShortKey w = b5249.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5249 : (mixedCheck b5249 || distinguishes numericPairs b5249) = true := by
  rw [show mixedCheck b5249 = true from (numericMixedCheck_eq b5249).symm.trans (by decide +kernel : numericMixedCheck b5249 = true), Bool.true_or]

private theorem pass5249 : (mixedCheck b5249 || distinguishes numericPairs b5249 || distinguishes area38Feature b5249) = true := by
  rw [baseline5249, Bool.true_or]

def b5250 : Bucket := ([4224, 379, 1314], [[6, 6, 6, 6, 4, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs5250 : b5250.2.all (fun w => decide (numericShortKey w = b5250.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5250 : (mixedCheck b5250 || distinguishes numericPairs b5250) = true := by
  rw [show mixedCheck b5250 = true from (numericMixedCheck_eq b5250).symm.trans (by decide +kernel : numericMixedCheck b5250 = true), Bool.true_or]

private theorem pass5250 : (mixedCheck b5250 || distinguishes numericPairs b5250 || distinguishes area38Feature b5250) = true := by
  rw [baseline5250, Bool.true_or]

def b5251 : Bucket := ([4224, 384, 1393], [[7, 4, 4, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs5251 : b5251.2.all (fun w => decide (numericShortKey w = b5251.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5251 : (mixedCheck b5251 || distinguishes numericPairs b5251) = true := by
  rw [show mixedCheck b5251 = true from (numericMixedCheck_eq b5251).symm.trans (by decide +kernel : numericMixedCheck b5251 = true), Bool.true_or]

private theorem pass5251 : (mixedCheck b5251 || distinguishes numericPairs b5251 || distinguishes area38Feature b5251) = true := by
  rw [baseline5251, Bool.true_or]

def b5252 : Bucket := ([4225, 424, 1613], [[13, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5252 : b5252.2.all (fun w => decide (numericShortKey w = b5252.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5252 : (mixedCheck b5252 || distinguishes numericPairs b5252) = true := by
  rw [show mixedCheck b5252 = true from (numericMixedCheck_eq b5252).symm.trans (by decide +kernel : numericMixedCheck b5252 = true), Bool.true_or]

private theorem pass5252 : (mixedCheck b5252 || distinguishes numericPairs b5252 || distinguishes area38Feature b5252) = true := by
  rw [baseline5252, Bool.true_or]

def b5253 : Bucket := ([4226, 356, 1206], [[7, 5, 4, 4, 4, 4, 3, 3, 2, 2]])

private theorem hs5253 : b5253.2.all (fun w => decide (numericShortKey w = b5253.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5253 : (mixedCheck b5253 || distinguishes numericPairs b5253) = true := by
  rw [show mixedCheck b5253 = true from (numericMixedCheck_eq b5253).symm.trans (by decide +kernel : numericMixedCheck b5253 = true), Bool.true_or]

private theorem pass5253 : (mixedCheck b5253 || distinguishes numericPairs b5253 || distinguishes area38Feature b5253) = true := by
  rw [baseline5253, Bool.true_or]

def b5254 : Bucket := ([4226, 388, 1398], [[10, 10, 8, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5254 : b5254.2.all (fun w => decide (numericShortKey w = b5254.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5254 : (mixedCheck b5254 || distinguishes numericPairs b5254) = true := by
  rw [show mixedCheck b5254 = true from (numericMixedCheck_eq b5254).symm.trans (by decide +kernel : numericMixedCheck b5254 = true), Bool.true_or]

private theorem pass5254 : (mixedCheck b5254 || distinguishes numericPairs b5254 || distinguishes area38Feature b5254) = true := by
  rw [baseline5254, Bool.true_or]

def b5255 : Bucket := ([4226, 391, 1392], [[6, 6, 6, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5255 : b5255.2.all (fun w => decide (numericShortKey w = b5255.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5255 : (mixedCheck b5255 || distinguishes numericPairs b5255) = true := by
  rw [show mixedCheck b5255 = true from (numericMixedCheck_eq b5255).symm.trans (by decide +kernel : numericMixedCheck b5255 = true), Bool.true_or]

private theorem pass5255 : (mixedCheck b5255 || distinguishes numericPairs b5255 || distinguishes area38Feature b5255) = true := by
  rw [baseline5255, Bool.true_or]

def b5256 : Bucket := ([4227, 394, 1423], [[11, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs5256 : b5256.2.all (fun w => decide (numericShortKey w = b5256.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5256 : (mixedCheck b5256 || distinguishes numericPairs b5256) = true := by
  rw [show mixedCheck b5256 = true from (numericMixedCheck_eq b5256).symm.trans (by decide +kernel : numericMixedCheck b5256 = true), Bool.true_or]

private theorem pass5256 : (mixedCheck b5256 || distinguishes numericPairs b5256 || distinguishes area38Feature b5256) = true := by
  rw [baseline5256, Bool.true_or]

def b5257 : Bucket := ([4228, 356, 1215], [[7, 6, 5, 5, 5, 5, 1, 1, 1, 1, 1]])

private theorem hs5257 : b5257.2.all (fun w => decide (numericShortKey w = b5257.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5257 : (mixedCheck b5257 || distinguishes numericPairs b5257) = true := by
  rw [show mixedCheck b5257 = true from (numericMixedCheck_eq b5257).symm.trans (by decide +kernel : numericMixedCheck b5257 = true), Bool.true_or]

private theorem pass5257 : (mixedCheck b5257 || distinguishes numericPairs b5257 || distinguishes area38Feature b5257) = true := by
  rw [baseline5257, Bool.true_or]

def b5258 : Bucket := ([4230, 360, 1194], [[8, 6, 6, 6, 3, 3, 3, 3], [8, 8, 8, 4, 4, 4, 1, 1]])

private theorem hs5258 : b5258.2.all (fun w => decide (numericShortKey w = b5258.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5258 : (mixedCheck b5258 || distinguishes numericPairs b5258) = true := by
  rw [show mixedCheck b5258 = true from (numericMixedCheck_eq b5258).symm.trans (by decide +kernel : numericMixedCheck b5258 = true), Bool.true_or]

private theorem pass5258 : (mixedCheck b5258 || distinguishes numericPairs b5258 || distinguishes area38Feature b5258) = true := by
  rw [baseline5258, Bool.true_or]

def b5259 : Bucket := ([4232, 369, 1296], [[7, 4, 4, 4, 4, 3, 3, 2, 2, 2, 2, 1]])

private theorem hs5259 : b5259.2.all (fun w => decide (numericShortKey w = b5259.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5259 : (mixedCheck b5259 || distinguishes numericPairs b5259) = true := by
  rw [show mixedCheck b5259 = true from (numericMixedCheck_eq b5259).symm.trans (by decide +kernel : numericMixedCheck b5259 = true), Bool.true_or]

private theorem pass5259 : (mixedCheck b5259 || distinguishes numericPairs b5259 || distinguishes area38Feature b5259) = true := by
  rw [baseline5259, Bool.true_or]

def b5260 : Bucket := ([4232, 392, 1401], [[7, 5, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5260 : b5260.2.all (fun w => decide (numericShortKey w = b5260.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5260 : (mixedCheck b5260 || distinguishes numericPairs b5260) = true := by
  rw [show mixedCheck b5260 = true from (numericMixedCheck_eq b5260).symm.trans (by decide +kernel : numericMixedCheck b5260 = true), Bool.true_or]

private theorem pass5260 : (mixedCheck b5260 || distinguishes numericPairs b5260 || distinguishes area38Feature b5260) = true := by
  rw [baseline5260, Bool.true_or]

def b5261 : Bucket := ([4232, 422, 1556], [[13, 8, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5261 : b5261.2.all (fun w => decide (numericShortKey w = b5261.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5261 : (mixedCheck b5261 || distinguishes numericPairs b5261) = true := by
  rw [show mixedCheck b5261 = true from (numericMixedCheck_eq b5261).symm.trans (by decide +kernel : numericMixedCheck b5261 = true), Bool.true_or]

private theorem pass5261 : (mixedCheck b5261 || distinguishes numericPairs b5261 || distinguishes area38Feature b5261) = true := by
  rw [baseline5261, Bool.true_or]

def b5262 : Bucket := ([4233, 378, 1327], [[8, 6, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs5262 : b5262.2.all (fun w => decide (numericShortKey w = b5262.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5262 : (mixedCheck b5262 || distinguishes numericPairs b5262) = true := by
  rw [show mixedCheck b5262 = true from (numericMixedCheck_eq b5262).symm.trans (by decide +kernel : numericMixedCheck b5262 = true), Bool.true_or]

private theorem pass5262 : (mixedCheck b5262 || distinguishes numericPairs b5262 || distinguishes area38Feature b5262) = true := by
  rw [baseline5262, Bool.true_or]

def b5263 : Bucket := ([4234, 363, 1234], [[6, 5, 5, 5, 5, 4, 2, 2, 1, 1, 1, 1]])

private theorem hs5263 : b5263.2.all (fun w => decide (numericShortKey w = b5263.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5263 : (mixedCheck b5263 || distinguishes numericPairs b5263) = true := by
  rw [show mixedCheck b5263 = true from (numericMixedCheck_eq b5263).symm.trans (by decide +kernel : numericMixedCheck b5263 = true), Bool.true_or]

private theorem pass5263 : (mixedCheck b5263 || distinguishes numericPairs b5263 || distinguishes area38Feature b5263) = true := by
  rw [baseline5263, Bool.true_or]

def b5264 : Bucket := ([4235, 368, 1286], [[6, 6, 4, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs5264 : b5264.2.all (fun w => decide (numericShortKey w = b5264.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5264 : (mixedCheck b5264 || distinguishes numericPairs b5264) = true := by
  rw [show mixedCheck b5264 = true from (numericMixedCheck_eq b5264).symm.trans (by decide +kernel : numericMixedCheck b5264 = true), Bool.true_or]

private theorem pass5264 : (mixedCheck b5264 || distinguishes numericPairs b5264 || distinguishes area38Feature b5264) = true := by
  rw [baseline5264, Bool.true_or]

def b5265 : Bucket := ([4235, 393, 1388], [[7, 7, 7, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5265 : b5265.2.all (fun w => decide (numericShortKey w = b5265.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5265 : (mixedCheck b5265 || distinguishes numericPairs b5265) = true := by
  rw [show mixedCheck b5265 = true from (numericMixedCheck_eq b5265).symm.trans (by decide +kernel : numericMixedCheck b5265 = true), Bool.true_or]

private theorem pass5265 : (mixedCheck b5265 || distinguishes numericPairs b5265 || distinguishes area38Feature b5265) = true := by
  rw [baseline5265, Bool.true_or]

def b5266 : Bucket := ([4235, 397, 1435], [[7, 6, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5266 : b5266.2.all (fun w => decide (numericShortKey w = b5266.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5266 : (mixedCheck b5266 || distinguishes numericPairs b5266) = true := by
  rw [show mixedCheck b5266 = true from (numericMixedCheck_eq b5266).symm.trans (by decide +kernel : numericMixedCheck b5266 = true), Bool.true_or]

private theorem pass5266 : (mixedCheck b5266 || distinguishes numericPairs b5266 || distinguishes area38Feature b5266) = true := by
  rw [baseline5266, Bool.true_or]

def b5267 : Bucket := ([4237, 362, 1227], [[6, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2]])

private theorem hs5267 : b5267.2.all (fun w => decide (numericShortKey w = b5267.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5267 : (mixedCheck b5267 || distinguishes numericPairs b5267) = true := by
  rw [show mixedCheck b5267 = true from (numericMixedCheck_eq b5267).symm.trans (by decide +kernel : numericMixedCheck b5267 = true), Bool.true_or]

private theorem pass5267 : (mixedCheck b5267 || distinguishes numericPairs b5267 || distinguishes area38Feature b5267) = true := by
  rw [baseline5267, Bool.true_or]

def b5268 : Bucket := ([4237, 401, 1428], [[8, 5, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5268 : b5268.2.all (fun w => decide (numericShortKey w = b5268.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5268 : (mixedCheck b5268 || distinguishes numericPairs b5268) = true := by
  rw [show mixedCheck b5268 = true from (numericMixedCheck_eq b5268).symm.trans (by decide +kernel : numericMixedCheck b5268 = true), Bool.true_or]

private theorem pass5268 : (mixedCheck b5268 || distinguishes numericPairs b5268 || distinguishes area38Feature b5268) = true := by
  rw [baseline5268, Bool.true_or]

def b5269 : Bucket := ([4237, 403, 1465], [[8, 8, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs5269 : b5269.2.all (fun w => decide (numericShortKey w = b5269.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5269 : (mixedCheck b5269 || distinguishes numericPairs b5269) = true := by
  rw [show mixedCheck b5269 = true from (numericMixedCheck_eq b5269).symm.trans (by decide +kernel : numericMixedCheck b5269 = true), Bool.true_or]

private theorem pass5269 : (mixedCheck b5269 || distinguishes numericPairs b5269 || distinguishes area38Feature b5269) = true := by
  rw [baseline5269, Bool.true_or]

def b5270 : Bucket := ([4238, 370, 1314], [[7, 5, 3, 3, 3, 3, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs5270 : b5270.2.all (fun w => decide (numericShortKey w = b5270.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5270 : (mixedCheck b5270 || distinguishes numericPairs b5270) = true := by
  rw [show mixedCheck b5270 = true from (numericMixedCheck_eq b5270).symm.trans (by decide +kernel : numericMixedCheck b5270 = true), Bool.true_or]

private theorem pass5270 : (mixedCheck b5270 || distinguishes numericPairs b5270 || distinguishes area38Feature b5270) = true := by
  rw [baseline5270, Bool.true_or]

def b5271 : Bucket := ([4238, 375, 1325], [[6, 4, 4, 4, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs5271 : b5271.2.all (fun w => decide (numericShortKey w = b5271.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5271 : (mixedCheck b5271 || distinguishes numericPairs b5271) = true := by
  rw [show mixedCheck b5271 = true from (numericMixedCheck_eq b5271).symm.trans (by decide +kernel : numericMixedCheck b5271 = true), Bool.true_or]

private theorem pass5271 : (mixedCheck b5271 || distinguishes numericPairs b5271 || distinguishes area38Feature b5271) = true := by
  rw [baseline5271, Bool.true_or]

def b5272 : Bucket := ([4238, 378, 1316], [[6, 6, 6, 5, 5, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs5272 : b5272.2.all (fun w => decide (numericShortKey w = b5272.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5272 : (mixedCheck b5272 || distinguishes numericPairs b5272) = true := by
  rw [show mixedCheck b5272 = true from (numericMixedCheck_eq b5272).symm.trans (by decide +kernel : numericMixedCheck b5272 = true), Bool.true_or]

private theorem pass5272 : (mixedCheck b5272 || distinguishes numericPairs b5272 || distinguishes area38Feature b5272) = true := by
  rw [baseline5272, Bool.true_or]

def b5273 : Bucket := ([4238, 399, 1460], [[7, 7, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5273 : b5273.2.all (fun w => decide (numericShortKey w = b5273.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5273 : (mixedCheck b5273 || distinguishes numericPairs b5273) = true := by
  rw [show mixedCheck b5273 = true from (numericMixedCheck_eq b5273).symm.trans (by decide +kernel : numericMixedCheck b5273 = true), Bool.true_or]

private theorem pass5273 : (mixedCheck b5273 || distinguishes numericPairs b5273 || distinguishes area38Feature b5273) = true := by
  rw [baseline5273, Bool.true_or]

def b5274 : Bucket := ([4240, 390, 1426], [[9, 5, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs5274 : b5274.2.all (fun w => decide (numericShortKey w = b5274.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5274 : (mixedCheck b5274 || distinguishes numericPairs b5274) = true := by
  rw [show mixedCheck b5274 = true from (numericMixedCheck_eq b5274).symm.trans (by decide +kernel : numericMixedCheck b5274 = true), Bool.true_or]

private theorem pass5274 : (mixedCheck b5274 || distinguishes numericPairs b5274 || distinguishes area38Feature b5274) = true := by
  rw [baseline5274, Bool.true_or]

def b5275 : Bucket := ([4241, 393, 1383], [[7, 6, 6, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5275 : b5275.2.all (fun w => decide (numericShortKey w = b5275.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5275 : (mixedCheck b5275 || distinguishes numericPairs b5275) = true := by
  rw [show mixedCheck b5275 = true from (numericMixedCheck_eq b5275).symm.trans (by decide +kernel : numericMixedCheck b5275 = true), Bool.true_or]

private theorem pass5275 : (mixedCheck b5275 || distinguishes numericPairs b5275 || distinguishes area38Feature b5275) = true := by
  rw [baseline5275, Bool.true_or]

def b5276 : Bucket := ([4241, 421, 1600], [[12, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5276 : b5276.2.all (fun w => decide (numericShortKey w = b5276.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5276 : (mixedCheck b5276 || distinguishes numericPairs b5276) = true := by
  rw [show mixedCheck b5276 = true from (numericMixedCheck_eq b5276).symm.trans (by decide +kernel : numericMixedCheck b5276 = true), Bool.true_or]

private theorem pass5276 : (mixedCheck b5276 || distinguishes numericPairs b5276 || distinguishes area38Feature b5276) = true := by
  rw [baseline5276, Bool.true_or]

def b5277 : Bucket := ([4242, 351, 1193], [[8, 5, 5, 5, 5, 5, 2, 2, 1]])

private theorem hs5277 : b5277.2.all (fun w => decide (numericShortKey w = b5277.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5277 : (mixedCheck b5277 || distinguishes numericPairs b5277) = true := by
  rw [show mixedCheck b5277 = true from (numericMixedCheck_eq b5277).symm.trans (by decide +kernel : numericMixedCheck b5277 = true), Bool.true_or]

private theorem pass5277 : (mixedCheck b5277 || distinguishes numericPairs b5277 || distinguishes area38Feature b5277) = true := by
  rw [baseline5277, Bool.true_or]

def b5278 : Bucket := ([4242, 362, 1270], [[9, 6, 6, 6, 6, 1, 1, 1, 1, 1]])

private theorem hs5278 : b5278.2.all (fun w => decide (numericShortKey w = b5278.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5278 : (mixedCheck b5278 || distinguishes numericPairs b5278) = true := by
  rw [show mixedCheck b5278 = true from (numericMixedCheck_eq b5278).symm.trans (by decide +kernel : numericMixedCheck b5278 = true), Bool.true_or]

private theorem pass5278 : (mixedCheck b5278 || distinguishes numericPairs b5278 || distinguishes area38Feature b5278) = true := by
  rw [baseline5278, Bool.true_or]

def b5279 : Bucket := ([4242, 369, 1260], [[6, 6, 6, 6, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs5279 : b5279.2.all (fun w => decide (numericShortKey w = b5279.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5279 : (mixedCheck b5279 || distinguishes numericPairs b5279) = true := by
  rw [show mixedCheck b5279 = true from (numericMixedCheck_eq b5279).symm.trans (by decide +kernel : numericMixedCheck b5279 = true), Bool.true_or]

private theorem pass5279 : (mixedCheck b5279 || distinguishes numericPairs b5279 || distinguishes area38Feature b5279) = true := by
  rw [baseline5279, Bool.true_or]

def b5280 : Bucket := ([4243, 360, 1221], [[6, 6, 6, 5, 4, 4, 3, 2, 1, 1]])

private theorem hs5280 : b5280.2.all (fun w => decide (numericShortKey w = b5280.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5280 : (mixedCheck b5280 || distinguishes numericPairs b5280) = true := by
  rw [show mixedCheck b5280 = true from (numericMixedCheck_eq b5280).symm.trans (by decide +kernel : numericMixedCheck b5280 = true), Bool.true_or]

private theorem pass5280 : (mixedCheck b5280 || distinguishes numericPairs b5280 || distinguishes area38Feature b5280) = true := by
  rw [baseline5280, Bool.true_or]

def b5281 : Bucket := ([4243, 374, 1283], [[6, 6, 6, 5, 4, 2, 2, 2, 2, 2, 1]])

private theorem hs5281 : b5281.2.all (fun w => decide (numericShortKey w = b5281.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5281 : (mixedCheck b5281 || distinguishes numericPairs b5281) = true := by
  rw [show mixedCheck b5281 = true from (numericMixedCheck_eq b5281).symm.trans (by decide +kernel : numericMixedCheck b5281 = true), Bool.true_or]

private theorem pass5281 : (mixedCheck b5281 || distinguishes numericPairs b5281 || distinguishes area38Feature b5281) = true := by
  rw [baseline5281, Bool.true_or]

def b5282 : Bucket := ([4243, 420, 1562], [[12, 6, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5282 : b5282.2.all (fun w => decide (numericShortKey w = b5282.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5282 : (mixedCheck b5282 || distinguishes numericPairs b5282) = true := by
  rw [show mixedCheck b5282 = true from (numericMixedCheck_eq b5282).symm.trans (by decide +kernel : numericMixedCheck b5282 = true), Bool.true_or]

private theorem pass5282 : (mixedCheck b5282 || distinguishes numericPairs b5282 || distinguishes area38Feature b5282) = true := by
  rw [baseline5282, Bool.true_or]

def b5283 : Bucket := ([4244, 372, 1340], [[9, 4, 4, 4, 4, 4, 4, 2, 1, 1, 1]])

private theorem hs5283 : b5283.2.all (fun w => decide (numericShortKey w = b5283.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5283 : (mixedCheck b5283 || distinguishes numericPairs b5283) = true := by
  rw [show mixedCheck b5283 = true from (numericMixedCheck_eq b5283).symm.trans (by decide +kernel : numericMixedCheck b5283 = true), Bool.true_or]

private theorem pass5283 : (mixedCheck b5283 || distinguishes numericPairs b5283 || distinguishes area38Feature b5283) = true := by
  rw [baseline5283, Bool.true_or]

def b5284 : Bucket := ([4244, 380, 1340], [[6, 6, 6, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs5284 : b5284.2.all (fun w => decide (numericShortKey w = b5284.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5284 : (mixedCheck b5284 || distinguishes numericPairs b5284) = true := by
  rw [show mixedCheck b5284 = true from (numericMixedCheck_eq b5284).symm.trans (by decide +kernel : numericMixedCheck b5284 = true), Bool.true_or]

private theorem pass5284 : (mixedCheck b5284 || distinguishes numericPairs b5284 || distinguishes area38Feature b5284) = true := by
  rw [baseline5284, Bool.true_or]

def b5285 : Bucket := ([4244, 388, 1360], [[8, 7, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs5285 : b5285.2.all (fun w => decide (numericShortKey w = b5285.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5285 : (mixedCheck b5285 || distinguishes numericPairs b5285) = true := by
  rw [show mixedCheck b5285 = true from (numericMixedCheck_eq b5285).symm.trans (by decide +kernel : numericMixedCheck b5285 = true), Bool.true_or]

private theorem pass5285 : (mixedCheck b5285 || distinguishes numericPairs b5285 || distinguishes area38Feature b5285) = true := by
  rw [baseline5285, Bool.true_or]

def b5286 : Bucket := ([4245, 362, 1241], [[7, 7, 7, 6, 5, 2, 1, 1, 1, 1]])

private theorem hs5286 : b5286.2.all (fun w => decide (numericShortKey w = b5286.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5286 : (mixedCheck b5286 || distinguishes numericPairs b5286) = true := by
  rw [show mixedCheck b5286 = true from (numericMixedCheck_eq b5286).symm.trans (by decide +kernel : numericMixedCheck b5286 = true), Bool.true_or]

private theorem pass5286 : (mixedCheck b5286 || distinguishes numericPairs b5286 || distinguishes area38Feature b5286) = true := by
  rw [baseline5286, Bool.true_or]

def b5287 : Bucket := ([4245, 373, 1326], [[8, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2]])

private theorem hs5287 : b5287.2.all (fun w => decide (numericShortKey w = b5287.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5287 : (mixedCheck b5287 || distinguishes numericPairs b5287) = true := by
  rw [show mixedCheck b5287 = true from (numericMixedCheck_eq b5287).symm.trans (by decide +kernel : numericMixedCheck b5287 = true), Bool.true_or]

private theorem pass5287 : (mixedCheck b5287 || distinguishes numericPairs b5287 || distinguishes area38Feature b5287) = true := by
  rw [baseline5287, Bool.true_or]

def b5288 : Bucket := ([4245, 386, 1365], [[6, 5, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5288 : b5288.2.all (fun w => decide (numericShortKey w = b5288.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5288 : (mixedCheck b5288 || distinguishes numericPairs b5288) = true := by
  rw [show mixedCheck b5288 = true from (numericMixedCheck_eq b5288).symm.trans (by decide +kernel : numericMixedCheck b5288 = true), Bool.true_or]

private theorem pass5288 : (mixedCheck b5288 || distinguishes numericPairs b5288 || distinguishes area38Feature b5288) = true := by
  rw [baseline5288, Bool.true_or]

def b5289 : Bucket := ([4245, 387, 1344], [[6, 5, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5289 : b5289.2.all (fun w => decide (numericShortKey w = b5289.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5289 : (mixedCheck b5289 || distinguishes numericPairs b5289) = true := by
  rw [show mixedCheck b5289 = true from (numericMixedCheck_eq b5289).symm.trans (by decide +kernel : numericMixedCheck b5289 = true), Bool.true_or]

private theorem pass5289 : (mixedCheck b5289 || distinguishes numericPairs b5289 || distinguishes area38Feature b5289) = true := by
  rw [baseline5289, Bool.true_or]

def b5290 : Bucket := ([4245, 390, 1426], [[7, 4, 4, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5290 : b5290.2.all (fun w => decide (numericShortKey w = b5290.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5290 : (mixedCheck b5290 || distinguishes numericPairs b5290) = true := by
  rw [show mixedCheck b5290 = true from (numericMixedCheck_eq b5290).symm.trans (by decide +kernel : numericMixedCheck b5290 = true), Bool.true_or]

private theorem pass5290 : (mixedCheck b5290 || distinguishes numericPairs b5290 || distinguishes area38Feature b5290) = true := by
  rw [baseline5290, Bool.true_or]

def b5291 : Bucket := ([4245, 399, 1456], [[8, 4, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5291 : b5291.2.all (fun w => decide (numericShortKey w = b5291.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5291 : (mixedCheck b5291 || distinguishes numericPairs b5291) = true := by
  rw [show mixedCheck b5291 = true from (numericMixedCheck_eq b5291).symm.trans (by decide +kernel : numericMixedCheck b5291 = true), Bool.true_or]

private theorem pass5291 : (mixedCheck b5291 || distinguishes numericPairs b5291 || distinguishes area38Feature b5291) = true := by
  rw [baseline5291, Bool.true_or]

def b5292 : Bucket := ([4245, 411, 1510], [[10, 10, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5292 : b5292.2.all (fun w => decide (numericShortKey w = b5292.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5292 : (mixedCheck b5292 || distinguishes numericPairs b5292) = true := by
  rw [show mixedCheck b5292 = true from (numericMixedCheck_eq b5292).symm.trans (by decide +kernel : numericMixedCheck b5292 = true), Bool.true_or]

private theorem pass5292 : (mixedCheck b5292 || distinguishes numericPairs b5292 || distinguishes area38Feature b5292) = true := by
  rw [baseline5292, Bool.true_or]

def b5293 : Bucket := ([4246, 368, 1303], [[7, 4, 4, 3, 3, 3, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs5293 : b5293.2.all (fun w => decide (numericShortKey w = b5293.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5293 : (mixedCheck b5293 || distinguishes numericPairs b5293) = true := by
  rw [show mixedCheck b5293 = true from (numericMixedCheck_eq b5293).symm.trans (by decide +kernel : numericMixedCheck b5293 = true), Bool.true_or]

private theorem pass5293 : (mixedCheck b5293 || distinguishes numericPairs b5293 || distinguishes area38Feature b5293) = true := by
  rw [baseline5293, Bool.true_or]

def b5294 : Bucket := ([4246, 396, 1438], [[11, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs5294 : b5294.2.all (fun w => decide (numericShortKey w = b5294.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5294 : (mixedCheck b5294 || distinguishes numericPairs b5294) = true := by
  rw [show mixedCheck b5294 = true from (numericMixedCheck_eq b5294).symm.trans (by decide +kernel : numericMixedCheck b5294 = true), Bool.true_or]

private theorem pass5294 : (mixedCheck b5294 || distinguishes numericPairs b5294 || distinguishes area38Feature b5294) = true := by
  rw [baseline5294, Bool.true_or]

def b5295 : Bucket := ([4247, 413, 1483], [[11, 10, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5295 : b5295.2.all (fun w => decide (numericShortKey w = b5295.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5295 : (mixedCheck b5295 || distinguishes numericPairs b5295) = true := by
  rw [show mixedCheck b5295 = true from (numericMixedCheck_eq b5295).symm.trans (by decide +kernel : numericMixedCheck b5295 = true), Bool.true_or]

private theorem pass5295 : (mixedCheck b5295 || distinguishes numericPairs b5295 || distinguishes area38Feature b5295) = true := by
  rw [baseline5295, Bool.true_or]

def b5296 : Bucket := ([4248, 378, 1308], [[6, 6, 6, 3, 3, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs5296 : b5296.2.all (fun w => decide (numericShortKey w = b5296.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5296 : (mixedCheck b5296 || distinguishes numericPairs b5296) = true := by
  rw [show mixedCheck b5296 = true from (numericMixedCheck_eq b5296).symm.trans (by decide +kernel : numericMixedCheck b5296 = true), Bool.true_or]

private theorem pass5296 : (mixedCheck b5296 || distinguishes numericPairs b5296 || distinguishes area38Feature b5296) = true := by
  rw [baseline5296, Bool.true_or]

def b5297 : Bucket := ([4248, 405, 1462], [[11, 11, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5297 : b5297.2.all (fun w => decide (numericShortKey w = b5297.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5297 : (mixedCheck b5297 || distinguishes numericPairs b5297) = true := by
  rw [show mixedCheck b5297 = true from (numericMixedCheck_eq b5297).symm.trans (by decide +kernel : numericMixedCheck b5297 = true), Bool.true_or]

private theorem pass5297 : (mixedCheck b5297 || distinguishes numericPairs b5297 || distinguishes area38Feature b5297) = true := by
  rw [baseline5297, Bool.true_or]

def b5298 : Bucket := ([4248, 420, 1550], [[13, 9, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5298 : b5298.2.all (fun w => decide (numericShortKey w = b5298.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5298 : (mixedCheck b5298 || distinguishes numericPairs b5298) = true := by
  rw [show mixedCheck b5298 = true from (numericMixedCheck_eq b5298).symm.trans (by decide +kernel : numericMixedCheck b5298 = true), Bool.true_or]

private theorem pass5298 : (mixedCheck b5298 || distinguishes numericPairs b5298 || distinguishes area38Feature b5298) = true := by
  rw [baseline5298, Bool.true_or]

def b5299 : Bucket := ([4249, 379, 1374], [[8, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs5299 : b5299.2.all (fun w => decide (numericShortKey w = b5299.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5299 : (mixedCheck b5299 || distinguishes numericPairs b5299) = true := by
  rw [show mixedCheck b5299 = true from (numericMixedCheck_eq b5299).symm.trans (by decide +kernel : numericMixedCheck b5299 = true), Bool.true_or]

private theorem pass5299 : (mixedCheck b5299 || distinguishes numericPairs b5299 || distinguishes area38Feature b5299) = true := by
  rw [baseline5299, Bool.true_or]

def b5300 : Bucket := ([4250, 402, 1469], [[7, 7, 6, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs5300 : b5300.2.all (fun w => decide (numericShortKey w = b5300.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5300 : (mixedCheck b5300 || distinguishes numericPairs b5300) = true := by
  rw [show mixedCheck b5300 = true from (numericMixedCheck_eq b5300).symm.trans (by decide +kernel : numericMixedCheck b5300 = true), Bool.true_or]

private theorem pass5300 : (mixedCheck b5300 || distinguishes numericPairs b5300 || distinguishes area38Feature b5300) = true := by
  rw [baseline5300, Bool.true_or]

def b5301 : Bucket := ([4250, 406, 1531], [[11, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs5301 : b5301.2.all (fun w => decide (numericShortKey w = b5301.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5301 : (mixedCheck b5301 || distinguishes numericPairs b5301) = true := by
  rw [show mixedCheck b5301 = true from (numericMixedCheck_eq b5301).symm.trans (by decide +kernel : numericMixedCheck b5301 = true), Bool.true_or]

private theorem pass5301 : (mixedCheck b5301 || distinguishes numericPairs b5301 || distinguishes area38Feature b5301) = true := by
  rw [baseline5301, Bool.true_or]

def b5302 : Bucket := ([4250, 416, 1507], [[11, 7, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5302 : b5302.2.all (fun w => decide (numericShortKey w = b5302.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5302 : (mixedCheck b5302 || distinguishes numericPairs b5302) = true := by
  rw [show mixedCheck b5302 = true from (numericMixedCheck_eq b5302).symm.trans (by decide +kernel : numericMixedCheck b5302 = true), Bool.true_or]

private theorem pass5302 : (mixedCheck b5302 || distinguishes numericPairs b5302 || distinguishes area38Feature b5302) = true := by
  rw [baseline5302, Bool.true_or]

def b5303 : Bucket := ([4251, 358, 1200], [[7, 7, 6, 5, 4, 4, 3, 2]])

private theorem hs5303 : b5303.2.all (fun w => decide (numericShortKey w = b5303.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5303 : (mixedCheck b5303 || distinguishes numericPairs b5303) = true := by
  rw [show mixedCheck b5303 = true from (numericMixedCheck_eq b5303).symm.trans (by decide +kernel : numericMixedCheck b5303 = true), Bool.true_or]

private theorem pass5303 : (mixedCheck b5303 || distinguishes numericPairs b5303 || distinguishes area38Feature b5303) = true := by
  rw [baseline5303, Bool.true_or]

def b5304 : Bucket := ([4252, 395, 1386], [[7, 6, 5, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5304 : b5304.2.all (fun w => decide (numericShortKey w = b5304.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5304 : (mixedCheck b5304 || distinguishes numericPairs b5304) = true := by
  rw [show mixedCheck b5304 = true from (numericMixedCheck_eq b5304).symm.trans (by decide +kernel : numericMixedCheck b5304 = true), Bool.true_or]

private theorem pass5304 : (mixedCheck b5304 || distinguishes numericPairs b5304 || distinguishes area38Feature b5304) = true := by
  rw [baseline5304, Bool.true_or]

def b5305 : Bucket := ([4253, 375, 1309], [[6, 6, 6, 3, 3, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs5305 : b5305.2.all (fun w => decide (numericShortKey w = b5305.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5305 : (mixedCheck b5305 || distinguishes numericPairs b5305) = true := by
  rw [show mixedCheck b5305 = true from (numericMixedCheck_eq b5305).symm.trans (by decide +kernel : numericMixedCheck b5305 = true), Bool.true_or]

private theorem pass5305 : (mixedCheck b5305 || distinguishes numericPairs b5305 || distinguishes area38Feature b5305) = true := by
  rw [baseline5305, Bool.true_or]

def b5306 : Bucket := ([4253, 400, 1454], [[11, 11, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5306 : b5306.2.all (fun w => decide (numericShortKey w = b5306.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5306 : (mixedCheck b5306 || distinguishes numericPairs b5306) = true := by
  rw [show mixedCheck b5306 = true from (numericMixedCheck_eq b5306).symm.trans (by decide +kernel : numericMixedCheck b5306 = true), Bool.true_or]

private theorem pass5306 : (mixedCheck b5306 || distinguishes numericPairs b5306 || distinguishes area38Feature b5306) = true := by
  rw [baseline5306, Bool.true_or]

def b5307 : Bucket := ([4254, 375, 1331], [[8, 6, 3, 3, 3, 3, 3, 3, 2, 2, 2]])

private theorem hs5307 : b5307.2.all (fun w => decide (numericShortKey w = b5307.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5307 : (mixedCheck b5307 || distinguishes numericPairs b5307) = true := by
  rw [show mixedCheck b5307 = true from (numericMixedCheck_eq b5307).symm.trans (by decide +kernel : numericMixedCheck b5307 = true), Bool.true_or]

private theorem pass5307 : (mixedCheck b5307 || distinguishes numericPairs b5307 || distinguishes area38Feature b5307) = true := by
  rw [baseline5307, Bool.true_or]

def b5308 : Bucket := ([4255, 368, 1311], [[8, 4, 4, 3, 3, 3, 3, 3, 3, 2, 1, 1]])

private theorem hs5308 : b5308.2.all (fun w => decide (numericShortKey w = b5308.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5308 : (mixedCheck b5308 || distinguishes numericPairs b5308) = true := by
  rw [show mixedCheck b5308 = true from (numericMixedCheck_eq b5308).symm.trans (by decide +kernel : numericMixedCheck b5308 = true), Bool.true_or]

private theorem pass5308 : (mixedCheck b5308 || distinguishes numericPairs b5308 || distinguishes area38Feature b5308) = true := by
  rw [baseline5308, Bool.true_or]

def b5309 : Bucket := ([4255, 426, 1627], [[14, 5, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5309 : b5309.2.all (fun w => decide (numericShortKey w = b5309.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5309 : (mixedCheck b5309 || distinguishes numericPairs b5309) = true := by
  rw [show mixedCheck b5309 = true from (numericMixedCheck_eq b5309).symm.trans (by decide +kernel : numericMixedCheck b5309 = true), Bool.true_or]

private theorem pass5309 : (mixedCheck b5309 || distinguishes numericPairs b5309 || distinguishes area38Feature b5309) = true := by
  rw [baseline5309, Bool.true_or]

def b5310 : Bucket := ([4256, 354, 1205], [[7, 5, 5, 5, 5, 5, 2, 1, 1, 1, 1]])

private theorem hs5310 : b5310.2.all (fun w => decide (numericShortKey w = b5310.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5310 : (mixedCheck b5310 || distinguishes numericPairs b5310) = true := by
  rw [show mixedCheck b5310 = true from (numericMixedCheck_eq b5310).symm.trans (by decide +kernel : numericMixedCheck b5310 = true), Bool.true_or]

private theorem pass5310 : (mixedCheck b5310 || distinguishes numericPairs b5310 || distinguishes area38Feature b5310) = true := by
  rw [baseline5310, Bool.true_or]

def b5311 : Bucket := ([4256, 371, 1321], [[8, 4, 4, 4, 4, 4, 3, 2, 2, 2, 1]])

private theorem hs5311 : b5311.2.all (fun w => decide (numericShortKey w = b5311.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5311 : (mixedCheck b5311 || distinguishes numericPairs b5311) = true := by
  rw [show mixedCheck b5311 = true from (numericMixedCheck_eq b5311).symm.trans (by decide +kernel : numericMixedCheck b5311 = true), Bool.true_or]

private theorem pass5311 : (mixedCheck b5311 || distinguishes numericPairs b5311 || distinguishes area38Feature b5311) = true := by
  rw [baseline5311, Bool.true_or]

def b5312 : Bucket := ([4256, 388, 1424], [[9, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs5312 : b5312.2.all (fun w => decide (numericShortKey w = b5312.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5312 : (mixedCheck b5312 || distinguishes numericPairs b5312) = true := by
  rw [show mixedCheck b5312 = true from (numericMixedCheck_eq b5312).symm.trans (by decide +kernel : numericMixedCheck b5312 = true), Bool.true_or]

private theorem pass5312 : (mixedCheck b5312 || distinguishes numericPairs b5312 || distinguishes area38Feature b5312) = true := by
  rw [baseline5312, Bool.true_or]

def b5313 : Bucket := ([4256, 396, 1397], [[6, 6, 5, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5313 : b5313.2.all (fun w => decide (numericShortKey w = b5313.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5313 : (mixedCheck b5313 || distinguishes numericPairs b5313) = true := by
  rw [show mixedCheck b5313 = true from (numericMixedCheck_eq b5313).symm.trans (by decide +kernel : numericMixedCheck b5313 = true), Bool.true_or]

private theorem pass5313 : (mixedCheck b5313 || distinguishes numericPairs b5313 || distinguishes area38Feature b5313) = true := by
  rw [baseline5313, Bool.true_or]

def b5314 : Bucket := ([4257, 397, 1398], [[7, 6, 6, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5314 : b5314.2.all (fun w => decide (numericShortKey w = b5314.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5314 : (mixedCheck b5314 || distinguishes numericPairs b5314) = true := by
  rw [show mixedCheck b5314 = true from (numericMixedCheck_eq b5314).symm.trans (by decide +kernel : numericMixedCheck b5314 = true), Bool.true_or]

private theorem pass5314 : (mixedCheck b5314 || distinguishes numericPairs b5314 || distinguishes area38Feature b5314) = true := by
  rw [baseline5314, Bool.true_or]

def b5315 : Bucket := ([4258, 375, 1289], [[8, 7, 7, 7, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5315 : b5315.2.all (fun w => decide (numericShortKey w = b5315.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5315 : (mixedCheck b5315 || distinguishes numericPairs b5315) = true := by
  rw [show mixedCheck b5315 = true from (numericMixedCheck_eq b5315).symm.trans (by decide +kernel : numericMixedCheck b5315 = true), Bool.true_or]

private theorem pass5315 : (mixedCheck b5315 || distinguishes numericPairs b5315 || distinguishes area38Feature b5315) = true := by
  rw [baseline5315, Bool.true_or]

def b5316 : Bucket := ([4259, 397, 1437], [[8, 5, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5316 : b5316.2.all (fun w => decide (numericShortKey w = b5316.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5316 : (mixedCheck b5316 || distinguishes numericPairs b5316) = true := by
  rw [show mixedCheck b5316 = true from (numericMixedCheck_eq b5316).symm.trans (by decide +kernel : numericMixedCheck b5316 = true), Bool.true_or]

private theorem pass5316 : (mixedCheck b5316 || distinguishes numericPairs b5316 || distinguishes area38Feature b5316) = true := by
  rw [baseline5316, Bool.true_or]

def b5317 : Bucket := ([4260, 357, 1218], [[6, 5, 4, 4, 4, 3, 3, 3, 3, 1, 1, 1]])

private theorem hs5317 : b5317.2.all (fun w => decide (numericShortKey w = b5317.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5317 : (mixedCheck b5317 || distinguishes numericPairs b5317) = true := by
  rw [show mixedCheck b5317 = true from (numericMixedCheck_eq b5317).symm.trans (by decide +kernel : numericMixedCheck b5317 = true), Bool.true_or]

private theorem pass5317 : (mixedCheck b5317 || distinguishes numericPairs b5317 || distinguishes area38Feature b5317) = true := by
  rw [baseline5317, Bool.true_or]

def b5318 : Bucket := ([4260, 401, 1490], [[9, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5318 : b5318.2.all (fun w => decide (numericShortKey w = b5318.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5318 : (mixedCheck b5318 || distinguishes numericPairs b5318) = true := by
  rw [show mixedCheck b5318 = true from (numericMixedCheck_eq b5318).symm.trans (by decide +kernel : numericMixedCheck b5318 = true), Bool.true_or]

private theorem pass5318 : (mixedCheck b5318 || distinguishes numericPairs b5318 || distinguishes area38Feature b5318) = true := by
  rw [baseline5318, Bool.true_or]

def b5319 : Bucket := ([4260, 402, 1460], [[11, 8, 8, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5319 : b5319.2.all (fun w => decide (numericShortKey w = b5319.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5319 : (mixedCheck b5319 || distinguishes numericPairs b5319) = true := by
  rw [show mixedCheck b5319 = true from (numericMixedCheck_eq b5319).symm.trans (by decide +kernel : numericMixedCheck b5319 = true), Bool.true_or]

private theorem pass5319 : (mixedCheck b5319 || distinguishes numericPairs b5319 || distinguishes area38Feature b5319) = true := by
  rw [baseline5319, Bool.true_or]

def b5320 : Bucket := ([4260, 408, 1488], [[8, 8, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5320 : b5320.2.all (fun w => decide (numericShortKey w = b5320.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5320 : (mixedCheck b5320 || distinguishes numericPairs b5320) = true := by
  rw [show mixedCheck b5320 = true from (numericMixedCheck_eq b5320).symm.trans (by decide +kernel : numericMixedCheck b5320 = true), Bool.true_or]

private theorem pass5320 : (mixedCheck b5320 || distinguishes numericPairs b5320 || distinguishes area38Feature b5320) = true := by
  rw [baseline5320, Bool.true_or]

def b5321 : Bucket := ([4260, 421, 1578], [[13, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5321 : b5321.2.all (fun w => decide (numericShortKey w = b5321.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5321 : (mixedCheck b5321 || distinguishes numericPairs b5321) = true := by
  rw [show mixedCheck b5321 = true from (numericMixedCheck_eq b5321).symm.trans (by decide +kernel : numericMixedCheck b5321 = true), Bool.true_or]

private theorem pass5321 : (mixedCheck b5321 || distinguishes numericPairs b5321 || distinguishes area38Feature b5321) = true := by
  rw [baseline5321, Bool.true_or]

def b5322 : Bucket := ([4262, 381, 1311], [[6, 5, 4, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5322 : b5322.2.all (fun w => decide (numericShortKey w = b5322.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5322 : (mixedCheck b5322 || distinguishes numericPairs b5322) = true := by
  rw [show mixedCheck b5322 = true from (numericMixedCheck_eq b5322).symm.trans (by decide +kernel : numericMixedCheck b5322 = true), Bool.true_or]

private theorem pass5322 : (mixedCheck b5322 || distinguishes numericPairs b5322 || distinguishes area38Feature b5322) = true := by
  rw [baseline5322, Bool.true_or]

def b5323 : Bucket := ([4263, 348, 1166], [[8, 6, 5, 5, 5, 5, 2, 2], [8, 8, 6, 6, 6, 2, 1, 1]])

private theorem hs5323 : b5323.2.all (fun w => decide (numericShortKey w = b5323.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5323 : (mixedCheck b5323 || distinguishes numericPairs b5323) = true := by
  rw [show mixedCheck b5323 = true from (numericMixedCheck_eq b5323).symm.trans (by decide +kernel : numericMixedCheck b5323 = true), Bool.true_or]

private theorem pass5323 : (mixedCheck b5323 || distinguishes numericPairs b5323 || distinguishes area38Feature b5323) = true := by
  rw [baseline5323, Bool.true_or]

def b5324 : Bucket := ([4263, 349, 1173], [[7, 7, 5, 5, 5, 5, 2, 1, 1]])

private theorem hs5324 : b5324.2.all (fun w => decide (numericShortKey w = b5324.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5324 : (mixedCheck b5324 || distinguishes numericPairs b5324) = true := by
  rw [show mixedCheck b5324 = true from (numericMixedCheck_eq b5324).symm.trans (by decide +kernel : numericMixedCheck b5324 = true), Bool.true_or]

private theorem pass5324 : (mixedCheck b5324 || distinguishes numericPairs b5324 || distinguishes area38Feature b5324) = true := by
  rw [baseline5324, Bool.true_or]

def b5325 : Bucket := ([4263, 364, 1251], [[6, 6, 4, 4, 4, 4, 3, 2, 2, 2, 1]])

private theorem hs5325 : b5325.2.all (fun w => decide (numericShortKey w = b5325.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5325 : (mixedCheck b5325 || distinguishes numericPairs b5325) = true := by
  rw [show mixedCheck b5325 = true from (numericMixedCheck_eq b5325).symm.trans (by decide +kernel : numericMixedCheck b5325 = true), Bool.true_or]

private theorem pass5325 : (mixedCheck b5325 || distinguishes numericPairs b5325 || distinguishes area38Feature b5325) = true := by
  rw [baseline5325, Bool.true_or]

def b5326 : Bucket := ([4263, 400, 1452], [[7, 6, 6, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5326 : b5326.2.all (fun w => decide (numericShortKey w = b5326.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5326 : (mixedCheck b5326 || distinguishes numericPairs b5326) = true := by
  rw [show mixedCheck b5326 = true from (numericMixedCheck_eq b5326).symm.trans (by decide +kernel : numericMixedCheck b5326 = true), Bool.true_or]

private theorem pass5326 : (mixedCheck b5326 || distinguishes numericPairs b5326 || distinguishes area38Feature b5326) = true := by
  rw [baseline5326, Bool.true_or]

def b5327 : Bucket := ([4264, 345, 1147], [[7, 6, 6, 5, 5, 5, 2, 1, 1]])

private theorem hs5327 : b5327.2.all (fun w => decide (numericShortKey w = b5327.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5327 : (mixedCheck b5327 || distinguishes numericPairs b5327) = true := by
  rw [show mixedCheck b5327 = true from (numericMixedCheck_eq b5327).symm.trans (by decide +kernel : numericMixedCheck b5327 = true), Bool.true_or]

private theorem pass5327 : (mixedCheck b5327 || distinguishes numericPairs b5327 || distinguishes area38Feature b5327) = true := by
  rw [baseline5327, Bool.true_or]

def b5328 : Bucket := ([4265, 414, 1489], [[10, 8, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5328 : b5328.2.all (fun w => decide (numericShortKey w = b5328.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5328 : (mixedCheck b5328 || distinguishes numericPairs b5328) = true := by
  rw [show mixedCheck b5328 = true from (numericMixedCheck_eq b5328).symm.trans (by decide +kernel : numericMixedCheck b5328 = true), Bool.true_or]

private theorem pass5328 : (mixedCheck b5328 || distinguishes numericPairs b5328 || distinguishes area38Feature b5328) = true := by
  rw [baseline5328, Bool.true_or]

def b5329 : Bucket := ([4265, 426, 1618], [[14, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5329 : b5329.2.all (fun w => decide (numericShortKey w = b5329.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5329 : (mixedCheck b5329 || distinguishes numericPairs b5329) = true := by
  rw [show mixedCheck b5329 = true from (numericMixedCheck_eq b5329).symm.trans (by decide +kernel : numericMixedCheck b5329 = true), Bool.true_or]

private theorem pass5329 : (mixedCheck b5329 || distinguishes numericPairs b5329 || distinguishes area38Feature b5329) = true := by
  rw [baseline5329, Bool.true_or]

def b5330 : Bucket := ([4266, 363, 1256], [[8, 7, 7, 7, 4, 1, 1, 1, 1, 1]])

private theorem hs5330 : b5330.2.all (fun w => decide (numericShortKey w = b5330.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5330 : (mixedCheck b5330 || distinguishes numericPairs b5330) = true := by
  rw [show mixedCheck b5330 = true from (numericMixedCheck_eq b5330).symm.trans (by decide +kernel : numericMixedCheck b5330 = true), Bool.true_or]

private theorem pass5330 : (mixedCheck b5330 || distinguishes numericPairs b5330 || distinguishes area38Feature b5330) = true := by
  rw [baseline5330, Bool.true_or]

def b5331 : Bucket := ([4266, 364, 1232], [[6, 6, 5, 5, 4, 3, 3, 2, 2, 2]])

private theorem hs5331 : b5331.2.all (fun w => decide (numericShortKey w = b5331.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5331 : (mixedCheck b5331 || distinguishes numericPairs b5331) = true := by
  rw [show mixedCheck b5331 = true from (numericMixedCheck_eq b5331).symm.trans (by decide +kernel : numericMixedCheck b5331 = true), Bool.true_or]

private theorem pass5331 : (mixedCheck b5331 || distinguishes numericPairs b5331 || distinguishes area38Feature b5331) = true := by
  rw [baseline5331, Bool.true_or]

def b5332 : Bucket := ([4266, 399, 1420], [[8, 6, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5332 : b5332.2.all (fun w => decide (numericShortKey w = b5332.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5332 : (mixedCheck b5332 || distinguishes numericPairs b5332) = true := by
  rw [show mixedCheck b5332 = true from (numericMixedCheck_eq b5332).symm.trans (by decide +kernel : numericMixedCheck b5332 = true), Bool.true_or]

private theorem pass5332 : (mixedCheck b5332 || distinguishes numericPairs b5332 || distinguishes area38Feature b5332) = true := by
  rw [baseline5332, Bool.true_or]

def b5333 : Bucket := ([4267, 411, 1485], [[10, 9, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5333 : b5333.2.all (fun w => decide (numericShortKey w = b5333.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5333 : (mixedCheck b5333 || distinguishes numericPairs b5333) = true := by
  rw [show mixedCheck b5333 = true from (numericMixedCheck_eq b5333).symm.trans (by decide +kernel : numericMixedCheck b5333 = true), Bool.true_or]

private theorem pass5333 : (mixedCheck b5333 || distinguishes numericPairs b5333 || distinguishes area38Feature b5333) = true := by
  rw [baseline5333, Bool.true_or]

def b5334 : Bucket := ([4268, 367, 1296], [[7, 4, 4, 4, 4, 3, 3, 3, 2, 2, 1, 1]])

private theorem hs5334 : b5334.2.all (fun w => decide (numericShortKey w = b5334.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5334 : (mixedCheck b5334 || distinguishes numericPairs b5334) = true := by
  rw [show mixedCheck b5334 = true from (numericMixedCheck_eq b5334).symm.trans (by decide +kernel : numericMixedCheck b5334 = true), Bool.true_or]

private theorem pass5334 : (mixedCheck b5334 || distinguishes numericPairs b5334 || distinguishes area38Feature b5334) = true := by
  rw [baseline5334, Bool.true_or]

def b5335 : Bucket := ([4268, 395, 1375], [[6, 6, 5, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5335 : b5335.2.all (fun w => decide (numericShortKey w = b5335.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5335 : (mixedCheck b5335 || distinguishes numericPairs b5335) = true := by
  rw [show mixedCheck b5335 = true from (numericMixedCheck_eq b5335).symm.trans (by decide +kernel : numericMixedCheck b5335 = true), Bool.true_or]

private theorem pass5335 : (mixedCheck b5335 || distinguishes numericPairs b5335 || distinguishes area38Feature b5335) = true := by
  rw [baseline5335, Bool.true_or]

def b5336 : Bucket := ([4268, 427, 1621], [[15, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], [15, 6, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5336 : b5336.2.all (fun w => decide (numericShortKey w = b5336.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5336 : (mixedCheck b5336 || distinguishes numericPairs b5336) = true := by
  rw [show mixedCheck b5336 = true from (numericMixedCheck_eq b5336).symm.trans (by decide +kernel : numericMixedCheck b5336 = true), Bool.true_or]

private theorem pass5336 : (mixedCheck b5336 || distinguishes numericPairs b5336 || distinguishes area38Feature b5336) = true := by
  rw [baseline5336, Bool.true_or]

def b5337 : Bucket := ([4269, 388, 1339], [[6, 5, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5337 : b5337.2.all (fun w => decide (numericShortKey w = b5337.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5337 : (mixedCheck b5337 || distinguishes numericPairs b5337) = true := by
  rw [show mixedCheck b5337 = true from (numericMixedCheck_eq b5337).symm.trans (by decide +kernel : numericMixedCheck b5337 = true), Bool.true_or]

private theorem pass5337 : (mixedCheck b5337 || distinguishes numericPairs b5337 || distinguishes area38Feature b5337) = true := by
  rw [baseline5337, Bool.true_or]

def b5338 : Bucket := ([4269, 391, 1399], [[7, 4, 4, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5338 : b5338.2.all (fun w => decide (numericShortKey w = b5338.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5338 : (mixedCheck b5338 || distinguishes numericPairs b5338) = true := by
  rw [show mixedCheck b5338 = true from (numericMixedCheck_eq b5338).symm.trans (by decide +kernel : numericMixedCheck b5338 = true), Bool.true_or]

private theorem pass5338 : (mixedCheck b5338 || distinguishes numericPairs b5338 || distinguishes area38Feature b5338) = true := by
  rw [baseline5338, Bool.true_or]

def b5339 : Bucket := ([4270, 413, 1480], [[10, 8, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5339 : b5339.2.all (fun w => decide (numericShortKey w = b5339.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5339 : (mixedCheck b5339 || distinguishes numericPairs b5339) = true := by
  rw [show mixedCheck b5339 = true from (numericMixedCheck_eq b5339).symm.trans (by decide +kernel : numericMixedCheck b5339 = true), Bool.true_or]

private theorem pass5339 : (mixedCheck b5339 || distinguishes numericPairs b5339 || distinguishes area38Feature b5339) = true := by
  rw [baseline5339, Bool.true_or]

def b5340 : Bucket := ([4270, 426, 1630], [[14, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5340 : b5340.2.all (fun w => decide (numericShortKey w = b5340.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5340 : (mixedCheck b5340 || distinguishes numericPairs b5340) = true := by
  rw [show mixedCheck b5340 = true from (numericMixedCheck_eq b5340).symm.trans (by decide +kernel : numericMixedCheck b5340 = true), Bool.true_or]

private theorem pass5340 : (mixedCheck b5340 || distinguishes numericPairs b5340 || distinguishes area38Feature b5340) = true := by
  rw [baseline5340, Bool.true_or]

def b5341 : Bucket := ([4271, 382, 1359], [[6, 5, 4, 4, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs5341 : b5341.2.all (fun w => decide (numericShortKey w = b5341.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5341 : (mixedCheck b5341 || distinguishes numericPairs b5341) = true := by
  rw [show mixedCheck b5341 = true from (numericMixedCheck_eq b5341).symm.trans (by decide +kernel : numericMixedCheck b5341 = true), Bool.true_or]

private theorem pass5341 : (mixedCheck b5341 || distinguishes numericPairs b5341 || distinguishes area38Feature b5341) = true := by
  rw [baseline5341, Bool.true_or]

def b5342 : Bucket := ([4272, 360, 1212], [[6, 5, 5, 5, 5, 3, 3, 2, 2, 1, 1]])

private theorem hs5342 : b5342.2.all (fun w => decide (numericShortKey w = b5342.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5342 : (mixedCheck b5342 || distinguishes numericPairs b5342) = true := by
  rw [show mixedCheck b5342 = true from (numericMixedCheck_eq b5342).symm.trans (by decide +kernel : numericMixedCheck b5342 = true), Bool.true_or]

private theorem pass5342 : (mixedCheck b5342 || distinguishes numericPairs b5342 || distinguishes area38Feature b5342) = true := by
  rw [baseline5342, Bool.true_or]

def b5343 : Bucket := ([4272, 379, 1341], [[6, 6, 4, 4, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5343 : b5343.2.all (fun w => decide (numericShortKey w = b5343.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5343 : (mixedCheck b5343 || distinguishes numericPairs b5343) = true := by
  rw [show mixedCheck b5343 = true from (numericMixedCheck_eq b5343).symm.trans (by decide +kernel : numericMixedCheck b5343 = true), Bool.true_or]

private theorem pass5343 : (mixedCheck b5343 || distinguishes numericPairs b5343 || distinguishes area38Feature b5343) = true := by
  rw [baseline5343, Bool.true_or]

def b5344 : Bucket := ([4272, 392, 1384], [[6, 5, 5, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5344 : b5344.2.all (fun w => decide (numericShortKey w = b5344.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5344 : (mixedCheck b5344 || distinguishes numericPairs b5344) = true := by
  rw [show mixedCheck b5344 = true from (numericMixedCheck_eq b5344).symm.trans (by decide +kernel : numericMixedCheck b5344 = true), Bool.true_or]

private theorem pass5344 : (mixedCheck b5344 || distinguishes numericPairs b5344 || distinguishes area38Feature b5344) = true := by
  rw [baseline5344, Bool.true_or]

def b5345 : Bucket := ([4273, 408, 1454], [[9, 6, 6, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5345 : b5345.2.all (fun w => decide (numericShortKey w = b5345.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5345 : (mixedCheck b5345 || distinguishes numericPairs b5345) = true := by
  rw [show mixedCheck b5345 = true from (numericMixedCheck_eq b5345).symm.trans (by decide +kernel : numericMixedCheck b5345 = true), Bool.true_or]

private theorem pass5345 : (mixedCheck b5345 || distinguishes numericPairs b5345 || distinguishes area38Feature b5345) = true := by
  rw [baseline5345, Bool.true_or]

def b5346 : Bucket := ([4274, 388, 1414], [[7, 4, 4, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5346 : b5346.2.all (fun w => decide (numericShortKey w = b5346.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5346 : (mixedCheck b5346 || distinguishes numericPairs b5346) = true := by
  rw [show mixedCheck b5346 = true from (numericMixedCheck_eq b5346).symm.trans (by decide +kernel : numericMixedCheck b5346 = true), Bool.true_or]

private theorem pass5346 : (mixedCheck b5346 || distinguishes numericPairs b5346 || distinguishes area38Feature b5346) = true := by
  rw [baseline5346, Bool.true_or]

def b5347 : Bucket := ([4274, 392, 1423], [[7, 6, 5, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs5347 : b5347.2.all (fun w => decide (numericShortKey w = b5347.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5347 : (mixedCheck b5347 || distinguishes numericPairs b5347) = true := by
  rw [show mixedCheck b5347 = true from (numericMixedCheck_eq b5347).symm.trans (by decide +kernel : numericMixedCheck b5347 = true), Bool.true_or]

private theorem pass5347 : (mixedCheck b5347 || distinguishes numericPairs b5347 || distinguishes area38Feature b5347) = true := by
  rw [baseline5347, Bool.true_or]

def b5348 : Bucket := ([4274, 412, 1486], [[10, 10, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5348 : b5348.2.all (fun w => decide (numericShortKey w = b5348.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5348 : (mixedCheck b5348 || distinguishes numericPairs b5348) = true := by
  rw [show mixedCheck b5348 = true from (numericMixedCheck_eq b5348).symm.trans (by decide +kernel : numericMixedCheck b5348 = true), Bool.true_or]

private theorem pass5348 : (mixedCheck b5348 || distinguishes numericPairs b5348 || distinguishes area38Feature b5348) = true := by
  rw [baseline5348, Bool.true_or]

def b5349 : Bucket := ([4274, 422, 1626], [[12, 4, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5349 : b5349.2.all (fun w => decide (numericShortKey w = b5349.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5349 : (mixedCheck b5349 || distinguishes numericPairs b5349) = true := by
  rw [show mixedCheck b5349 = true from (numericMixedCheck_eq b5349).symm.trans (by decide +kernel : numericMixedCheck b5349 = true), Bool.true_or]

private theorem pass5349 : (mixedCheck b5349 || distinguishes numericPairs b5349 || distinguishes area38Feature b5349) = true := by
  rw [baseline5349, Bool.true_or]

def b5350 : Bucket := ([4275, 381, 1355], [[6, 5, 4, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs5350 : b5350.2.all (fun w => decide (numericShortKey w = b5350.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5350 : (mixedCheck b5350 || distinguishes numericPairs b5350) = true := by
  rw [show mixedCheck b5350 = true from (numericMixedCheck_eq b5350).symm.trans (by decide +kernel : numericMixedCheck b5350 = true), Bool.true_or]

private theorem pass5350 : (mixedCheck b5350 || distinguishes numericPairs b5350 || distinguishes area38Feature b5350) = true := by
  rw [baseline5350, Bool.true_or]

def b5351 : Bucket := ([4275, 392, 1448], [[8, 4, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5351 : b5351.2.all (fun w => decide (numericShortKey w = b5351.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5351 : (mixedCheck b5351 || distinguishes numericPairs b5351) = true := by
  rw [show mixedCheck b5351 = true from (numericMixedCheck_eq b5351).symm.trans (by decide +kernel : numericMixedCheck b5351 = true), Bool.true_or]

private theorem pass5351 : (mixedCheck b5351 || distinguishes numericPairs b5351 || distinguishes area38Feature b5351) = true := by
  rw [baseline5351, Bool.true_or]

def b5352 : Bucket := ([4275, 400, 1425], [[8, 5, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5352 : b5352.2.all (fun w => decide (numericShortKey w = b5352.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5352 : (mixedCheck b5352 || distinguishes numericPairs b5352) = true := by
  rw [show mixedCheck b5352 = true from (numericMixedCheck_eq b5352).symm.trans (by decide +kernel : numericMixedCheck b5352 = true), Bool.true_or]

private theorem pass5352 : (mixedCheck b5352 || distinguishes numericPairs b5352 || distinguishes area38Feature b5352) = true := by
  rw [baseline5352, Bool.true_or]

def b5353 : Bucket := ([4275, 423, 1591], [[13, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5353 : b5353.2.all (fun w => decide (numericShortKey w = b5353.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5353 : (mixedCheck b5353 || distinguishes numericPairs b5353) = true := by
  rw [show mixedCheck b5353 = true from (numericMixedCheck_eq b5353).symm.trans (by decide +kernel : numericMixedCheck b5353 = true), Bool.true_or]

private theorem pass5353 : (mixedCheck b5353 || distinguishes numericPairs b5353 || distinguishes area38Feature b5353) = true := by
  rw [baseline5353, Bool.true_or]

def b5354 : Bucket := ([4276, 373, 1329], [[9, 5, 3, 3, 3, 3, 3, 3, 3, 2, 1]])

private theorem hs5354 : b5354.2.all (fun w => decide (numericShortKey w = b5354.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5354 : (mixedCheck b5354 || distinguishes numericPairs b5354) = true := by
  rw [show mixedCheck b5354 = true from (numericMixedCheck_eq b5354).symm.trans (by decide +kernel : numericMixedCheck b5354 = true), Bool.true_or]

private theorem pass5354 : (mixedCheck b5354 || distinguishes numericPairs b5354 || distinguishes area38Feature b5354) = true := by
  rw [baseline5354, Bool.true_or]

def b5355 : Bucket := ([4276, 406, 1454], [[9, 8, 7, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5355 : b5355.2.all (fun w => decide (numericShortKey w = b5355.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5355 : (mixedCheck b5355 || distinguishes numericPairs b5355) = true := by
  rw [show mixedCheck b5355 = true from (numericMixedCheck_eq b5355).symm.trans (by decide +kernel : numericMixedCheck b5355 = true), Bool.true_or]

private theorem pass5355 : (mixedCheck b5355 || distinguishes numericPairs b5355 || distinguishes area38Feature b5355) = true := by
  rw [baseline5355, Bool.true_or]

def b5356 : Bucket := ([4277, 390, 1385], [[6, 5, 5, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5356 : b5356.2.all (fun w => decide (numericShortKey w = b5356.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5356 : (mixedCheck b5356 || distinguishes numericPairs b5356) = true := by
  rw [show mixedCheck b5356 = true from (numericMixedCheck_eq b5356).symm.trans (by decide +kernel : numericMixedCheck b5356 = true), Bool.true_or]

private theorem pass5356 : (mixedCheck b5356 || distinguishes numericPairs b5356 || distinguishes area38Feature b5356) = true := by
  rw [baseline5356, Bool.true_or]

def b5357 : Bucket := ([4277, 395, 1409], [[6, 6, 6, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5357 : b5357.2.all (fun w => decide (numericShortKey w = b5357.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5357 : (mixedCheck b5357 || distinguishes numericPairs b5357) = true := by
  rw [show mixedCheck b5357 = true from (numericMixedCheck_eq b5357).symm.trans (by decide +kernel : numericMixedCheck b5357 = true), Bool.true_or]

private theorem pass5357 : (mixedCheck b5357 || distinguishes numericPairs b5357 || distinguishes area38Feature b5357) = true := by
  rw [baseline5357, Bool.true_or]

def b5358 : Bucket := ([4277, 409, 1490], [[9, 7, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5358 : b5358.2.all (fun w => decide (numericShortKey w = b5358.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5358 : (mixedCheck b5358 || distinguishes numericPairs b5358) = true := by
  rw [show mixedCheck b5358 = true from (numericMixedCheck_eq b5358).symm.trans (by decide +kernel : numericMixedCheck b5358 = true), Bool.true_or]

private theorem pass5358 : (mixedCheck b5358 || distinguishes numericPairs b5358 || distinguishes area38Feature b5358) = true := by
  rw [baseline5358, Bool.true_or]

def b5359 : Bucket := ([4277, 410, 1470], [[9, 7, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5359 : b5359.2.all (fun w => decide (numericShortKey w = b5359.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5359 : (mixedCheck b5359 || distinguishes numericPairs b5359) = true := by
  rw [show mixedCheck b5359 = true from (numericMixedCheck_eq b5359).symm.trans (by decide +kernel : numericMixedCheck b5359 = true), Bool.true_or]

private theorem pass5359 : (mixedCheck b5359 || distinguishes numericPairs b5359 || distinguishes area38Feature b5359) = true := by
  rw [baseline5359, Bool.true_or]

def b5360 : Bucket := ([4278, 358, 1214], [[7, 7, 7, 6, 5, 2, 2, 1, 1]])

private theorem hs5360 : b5360.2.all (fun w => decide (numericShortKey w = b5360.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5360 : (mixedCheck b5360 || distinguishes numericPairs b5360) = true := by
  rw [show mixedCheck b5360 = true from (numericMixedCheck_eq b5360).symm.trans (by decide +kernel : numericMixedCheck b5360 = true), Bool.true_or]

private theorem pass5360 : (mixedCheck b5360 || distinguishes numericPairs b5360 || distinguishes area38Feature b5360) = true := by
  rw [baseline5360, Bool.true_or]

def b5361 : Bucket := ([4278, 385, 1402], [[7, 4, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5361 : b5361.2.all (fun w => decide (numericShortKey w = b5361.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5361 : (mixedCheck b5361 || distinguishes numericPairs b5361) = true := by
  rw [show mixedCheck b5361 = true from (numericMixedCheck_eq b5361).symm.trans (by decide +kernel : numericMixedCheck b5361 = true), Bool.true_or]

private theorem pass5361 : (mixedCheck b5361 || distinguishes numericPairs b5361 || distinguishes area38Feature b5361) = true := by
  rw [baseline5361, Bool.true_or]

def b5362 : Bucket := ([4278, 391, 1392], [[6, 6, 4, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5362 : b5362.2.all (fun w => decide (numericShortKey w = b5362.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5362 : (mixedCheck b5362 || distinguishes numericPairs b5362) = true := by
  rw [show mixedCheck b5362 = true from (numericMixedCheck_eq b5362).symm.trans (by decide +kernel : numericMixedCheck b5362 = true), Bool.true_or]

private theorem pass5362 : (mixedCheck b5362 || distinguishes numericPairs b5362 || distinguishes area38Feature b5362) = true := by
  rw [baseline5362, Bool.true_or]

def b5363 : Bucket := ([4278, 399, 1406], [[9, 8, 8, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5363 : b5363.2.all (fun w => decide (numericShortKey w = b5363.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5363 : (mixedCheck b5363 || distinguishes numericPairs b5363) = true := by
  rw [show mixedCheck b5363 = true from (numericMixedCheck_eq b5363).symm.trans (by decide +kernel : numericMixedCheck b5363 = true), Bool.true_or]

private theorem pass5363 : (mixedCheck b5363 || distinguishes numericPairs b5363 || distinguishes area38Feature b5363) = true := by
  rw [baseline5363, Bool.true_or]

def b5364 : Bucket := ([4278, 399, 1435], [[8, 5, 5, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5364 : b5364.2.all (fun w => decide (numericShortKey w = b5364.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5364 : (mixedCheck b5364 || distinguishes numericPairs b5364) = true := by
  rw [show mixedCheck b5364 = true from (numericMixedCheck_eq b5364).symm.trans (by decide +kernel : numericMixedCheck b5364 = true), Bool.true_or]

private theorem pass5364 : (mixedCheck b5364 || distinguishes numericPairs b5364 || distinguishes area38Feature b5364) = true := by
  rw [baseline5364, Bool.true_or]

def b5365 : Bucket := ([4278, 409, 1478], [[9, 9, 6, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5365 : b5365.2.all (fun w => decide (numericShortKey w = b5365.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5365 : (mixedCheck b5365 || distinguishes numericPairs b5365) = true := by
  rw [show mixedCheck b5365 = true from (numericMixedCheck_eq b5365).symm.trans (by decide +kernel : numericMixedCheck b5365 = true), Bool.true_or]

private theorem pass5365 : (mixedCheck b5365 || distinguishes numericPairs b5365 || distinguishes area38Feature b5365) = true := by
  rw [baseline5365, Bool.true_or]

def b5366 : Bucket := ([4278, 409, 1542], [[11, 4, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs5366 : b5366.2.all (fun w => decide (numericShortKey w = b5366.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5366 : (mixedCheck b5366 || distinguishes numericPairs b5366) = true := by
  rw [show mixedCheck b5366 = true from (numericMixedCheck_eq b5366).symm.trans (by decide +kernel : numericMixedCheck b5366 = true), Bool.true_or]

private theorem pass5366 : (mixedCheck b5366 || distinguishes numericPairs b5366 || distinguishes area38Feature b5366) = true := by
  rw [baseline5366, Bool.true_or]

def b5367 : Bucket := ([4281, 383, 1357], [[6, 5, 5, 4, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs5367 : b5367.2.all (fun w => decide (numericShortKey w = b5367.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5367 : (mixedCheck b5367 || distinguishes numericPairs b5367) = true := by
  rw [show mixedCheck b5367 = true from (numericMixedCheck_eq b5367).symm.trans (by decide +kernel : numericMixedCheck b5367 = true), Bool.true_or]

private theorem pass5367 : (mixedCheck b5367 || distinguishes numericPairs b5367 || distinguishes area38Feature b5367) = true := by
  rw [baseline5367, Bool.true_or]

def b5368 : Bucket := ([4283, 391, 1426], [[7, 6, 4, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs5368 : b5368.2.all (fun w => decide (numericShortKey w = b5368.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5368 : (mixedCheck b5368 || distinguishes numericPairs b5368) = true := by
  rw [show mixedCheck b5368 = true from (numericMixedCheck_eq b5368).symm.trans (by decide +kernel : numericMixedCheck b5368 = true), Bool.true_or]

private theorem pass5368 : (mixedCheck b5368 || distinguishes numericPairs b5368 || distinguishes area38Feature b5368) = true := by
  rw [baseline5368, Bool.true_or]

def b5369 : Bucket := ([4284, 369, 1242], [[7, 7, 7, 6, 3, 2, 2, 2, 2]])

private theorem hs5369 : b5369.2.all (fun w => decide (numericShortKey w = b5369.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5369 : (mixedCheck b5369 || distinguishes numericPairs b5369) = true := by
  rw [show mixedCheck b5369 = true from (numericMixedCheck_eq b5369).symm.trans (by decide +kernel : numericMixedCheck b5369 = true), Bool.true_or]

private theorem pass5369 : (mixedCheck b5369 || distinguishes numericPairs b5369 || distinguishes area38Feature b5369) = true := by
  rw [baseline5369, Bool.true_or]

def b5370 : Bucket := ([4284, 383, 1377], [[7, 6, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs5370 : b5370.2.all (fun w => decide (numericShortKey w = b5370.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5370 : (mixedCheck b5370 || distinguishes numericPairs b5370) = true := by
  rw [show mixedCheck b5370 = true from (numericMixedCheck_eq b5370).symm.trans (by decide +kernel : numericMixedCheck b5370 = true), Bool.true_or]

private theorem pass5370 : (mixedCheck b5370 || distinguishes numericPairs b5370 || distinguishes area38Feature b5370) = true := by
  rw [baseline5370, Bool.true_or]

def b5371 : Bucket := ([4284, 393, 1406], [[9, 7, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs5371 : b5371.2.all (fun w => decide (numericShortKey w = b5371.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5371 : (mixedCheck b5371 || distinguishes numericPairs b5371) = true := by
  rw [show mixedCheck b5371 = true from (numericMixedCheck_eq b5371).symm.trans (by decide +kernel : numericMixedCheck b5371 = true), Bool.true_or]

private theorem pass5371 : (mixedCheck b5371 || distinguishes numericPairs b5371 || distinguishes area38Feature b5371) = true := by
  rw [baseline5371, Bool.true_or]

def b5372 : Bucket := ([4284, 405, 1520], [[11, 6, 6, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5372 : b5372.2.all (fun w => decide (numericShortKey w = b5372.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5372 : (mixedCheck b5372 || distinguishes numericPairs b5372) = true := by
  rw [show mixedCheck b5372 = true from (numericMixedCheck_eq b5372).symm.trans (by decide +kernel : numericMixedCheck b5372 = true), Bool.true_or]

private theorem pass5372 : (mixedCheck b5372 || distinguishes numericPairs b5372 || distinguishes area38Feature b5372) = true := by
  rw [baseline5372, Bool.true_or]

def b5373 : Bucket := ([4284, 415, 1548], [[13, 4, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs5373 : b5373.2.all (fun w => decide (numericShortKey w = b5373.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5373 : (mixedCheck b5373 || distinguishes numericPairs b5373) = true := by
  rw [show mixedCheck b5373 = true from (numericMixedCheck_eq b5373).symm.trans (by decide +kernel : numericMixedCheck b5373 = true), Bool.true_or]

private theorem pass5373 : (mixedCheck b5373 || distinguishes numericPairs b5373 || distinguishes area38Feature b5373) = true := by
  rw [baseline5373, Bool.true_or]

def b5374 : Bucket := ([4285, 366, 1275], [[6, 5, 4, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs5374 : b5374.2.all (fun w => decide (numericShortKey w = b5374.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5374 : (mixedCheck b5374 || distinguishes numericPairs b5374) = true := by
  rw [show mixedCheck b5374 = true from (numericMixedCheck_eq b5374).symm.trans (by decide +kernel : numericMixedCheck b5374 = true), Bool.true_or]

private theorem pass5374 : (mixedCheck b5374 || distinguishes numericPairs b5374 || distinguishes area38Feature b5374) = true := by
  rw [baseline5374, Bool.true_or]

def b5375 : Bucket := ([4285, 380, 1349], [[6, 4, 4, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5375 : b5375.2.all (fun w => decide (numericShortKey w = b5375.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5375 : (mixedCheck b5375 || distinguishes numericPairs b5375) = true := by
  rw [show mixedCheck b5375 = true from (numericMixedCheck_eq b5375).symm.trans (by decide +kernel : numericMixedCheck b5375 = true), Bool.true_or]

private theorem pass5375 : (mixedCheck b5375 || distinguishes numericPairs b5375 || distinguishes area38Feature b5375) = true := by
  rw [baseline5375, Bool.true_or]

def chunk41 : List Bucket := [b5248, b5249, b5250, b5251, b5252, b5253, b5254, b5255, b5256, b5257, b5258, b5259, b5260, b5261, b5262, b5263, b5264, b5265, b5266, b5267, b5268, b5269, b5270, b5271, b5272, b5273, b5274, b5275, b5276, b5277, b5278, b5279, b5280, b5281, b5282, b5283, b5284, b5285, b5286, b5287, b5288, b5289, b5290, b5291, b5292, b5293, b5294, b5295, b5296, b5297, b5298, b5299, b5300, b5301, b5302, b5303, b5304, b5305, b5306, b5307, b5308, b5309, b5310, b5311, b5312, b5313, b5314, b5315, b5316, b5317, b5318, b5319, b5320, b5321, b5322, b5323, b5324, b5325, b5326, b5327, b5328, b5329, b5330, b5331, b5332, b5333, b5334, b5335, b5336, b5337, b5338, b5339, b5340, b5341, b5342, b5343, b5344, b5345, b5346, b5347, b5348, b5349, b5350, b5351, b5352, b5353, b5354, b5355, b5356, b5357, b5358, b5359, b5360, b5361, b5362, b5363, b5364, b5365, b5366, b5367, b5368, b5369, b5370, b5371, b5372, b5373, b5374, b5375]

theorem chunk41_checks : chunk41.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes area38Feature g) = true := by
  simp only [chunk41, List.all_cons, List.all_nil, Bool.true_and, pass5248, pass5249, pass5250, pass5251, pass5252, pass5253, pass5254, pass5255, pass5256, pass5257, pass5258, pass5259, pass5260, pass5261, pass5262, pass5263, pass5264, pass5265, pass5266, pass5267, pass5268, pass5269, pass5270, pass5271, pass5272, pass5273, pass5274, pass5275, pass5276, pass5277, pass5278, pass5279, pass5280, pass5281, pass5282, pass5283, pass5284, pass5285, pass5286, pass5287, pass5288, pass5289, pass5290, pass5291, pass5292, pass5293, pass5294, pass5295, pass5296, pass5297, pass5298, pass5299, pass5300, pass5301, pass5302, pass5303, pass5304, pass5305, pass5306, pass5307, pass5308, pass5309, pass5310, pass5311, pass5312, pass5313, pass5314, pass5315, pass5316, pass5317, pass5318, pass5319, pass5320, pass5321, pass5322, pass5323, pass5324, pass5325, pass5326, pass5327, pass5328, pass5329, pass5330, pass5331, pass5332, pass5333, pass5334, pass5335, pass5336, pass5337, pass5338, pass5339, pass5340, pass5341, pass5342, pass5343, pass5344, pass5345, pass5346, pass5347, pass5348, pass5349, pass5350, pass5351, pass5352, pass5353, pass5354, pass5355, pass5356, pass5357, pass5358, pass5359, pass5360, pass5361, pass5362, pass5363, pass5364, pass5365, pass5366, pass5367, pass5368, pass5369, pass5370, pass5371, pass5372, pass5373, pass5374, pass5375]

theorem chunk41_keys : chunk41.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk41, List.all_cons, List.all_nil, Bool.true_and, hs5248, hs5249, hs5250, hs5251, hs5252, hs5253, hs5254, hs5255, hs5256, hs5257, hs5258, hs5259, hs5260, hs5261, hs5262, hs5263, hs5264, hs5265, hs5266, hs5267, hs5268, hs5269, hs5270, hs5271, hs5272, hs5273, hs5274, hs5275, hs5276, hs5277, hs5278, hs5279, hs5280, hs5281, hs5282, hs5283, hs5284, hs5285, hs5286, hs5287, hs5288, hs5289, hs5290, hs5291, hs5292, hs5293, hs5294, hs5295, hs5296, hs5297, hs5298, hs5299, hs5300, hs5301, hs5302, hs5303, hs5304, hs5305, hs5306, hs5307, hs5308, hs5309, hs5310, hs5311, hs5312, hs5313, hs5314, hs5315, hs5316, hs5317, hs5318, hs5319, hs5320, hs5321, hs5322, hs5323, hs5324, hs5325, hs5326, hs5327, hs5328, hs5329, hs5330, hs5331, hs5332, hs5333, hs5334, hs5335, hs5336, hs5337, hs5338, hs5339, hs5340, hs5341, hs5342, hs5343, hs5344, hs5345, hs5346, hs5347, hs5348, hs5349, hs5350, hs5351, hs5352, hs5353, hs5354, hs5355, hs5356, hs5357, hs5358, hs5359, hs5360, hs5361, hs5362, hs5363, hs5364, hs5365, hs5366, hs5367, hs5368, hs5369, hs5370, hs5371, hs5372, hs5373, hs5374, hs5375]

end AllDiagrams.NumericCompact38
