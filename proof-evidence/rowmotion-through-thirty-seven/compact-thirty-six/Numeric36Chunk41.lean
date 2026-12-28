import ListCornerPeriodComparison

import MemoKey

namespace AllDiagrams.NumericCompact36

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b5248 : Bucket := ([3898, 336, 1146], [[8, 7, 7, 6, 3, 1, 1, 1, 1, 1]])

private theorem hs5248 : b5248.2.all (fun w => decide (numericShortKey w = b5248.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5248 : (mixedCheck b5248 || distinguishes numericPairs b5248) = true := by
  rw [show mixedCheck b5248 = true from (numericMixedCheck_eq b5248).symm.trans (by decide +kernel : numericMixedCheck b5248 = true), Bool.true_or]

def b5249 : Bucket := ([3898, 343, 1174], [[6, 6, 6, 4, 4, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs5249 : b5249.2.all (fun w => decide (numericShortKey w = b5249.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5249 : (mixedCheck b5249 || distinguishes numericPairs b5249) = true := by
  rw [show mixedCheck b5249 = true from (numericMixedCheck_eq b5249).symm.trans (by decide +kernel : numericMixedCheck b5249 = true), Bool.true_or]

def b5250 : Bucket := ([3898, 349, 1179], [[7, 7, 6, 3, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs5250 : b5250.2.all (fun w => decide (numericShortKey w = b5250.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5250 : (mixedCheck b5250 || distinguishes numericPairs b5250) = true := by
  rw [show mixedCheck b5250 = true from (numericMixedCheck_eq b5250).symm.trans (by decide +kernel : numericMixedCheck b5250 = true), Bool.true_or]

def b5251 : Bucket := ([3898, 349, 1208], [[6, 6, 4, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5251 : b5251.2.all (fun w => decide (numericShortKey w = b5251.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5251 : (mixedCheck b5251 || distinguishes numericPairs b5251) = true := by
  rw [show mixedCheck b5251 = true from (numericMixedCheck_eq b5251).symm.trans (by decide +kernel : numericMixedCheck b5251 = true), Bool.true_or]

def b5252 : Bucket := ([3898, 366, 1307], [[10, 7, 7, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5252 : b5252.2.all (fun w => decide (numericShortKey w = b5252.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5252 : (mixedCheck b5252 || distinguishes numericPairs b5252) = true := by
  rw [show mixedCheck b5252 = true from (numericMixedCheck_eq b5252).symm.trans (by decide +kernel : numericMixedCheck b5252 = true), Bool.true_or]

def b5253 : Bucket := ([3899, 336, 1136], [[6, 6, 5, 5, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs5253 : b5253.2.all (fun w => decide (numericShortKey w = b5253.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5253 : (mixedCheck b5253 || distinguishes numericPairs b5253) = true := by
  rw [show mixedCheck b5253 = true from (numericMixedCheck_eq b5253).symm.trans (by decide +kernel : numericMixedCheck b5253 = true), Bool.true_or]

def b5254 : Bucket := ([3899, 345, 1187], [[6, 5, 4, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5254 : b5254.2.all (fun w => decide (numericShortKey w = b5254.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5254 : (mixedCheck b5254 || distinguishes numericPairs b5254) = true := by
  rw [show mixedCheck b5254 = true from (numericMixedCheck_eq b5254).symm.trans (by decide +kernel : numericMixedCheck b5254 = true), Bool.true_or]

def b5255 : Bucket := ([3899, 355, 1280], [[8, 4, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs5255 : b5255.2.all (fun w => decide (numericShortKey w = b5255.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5255 : (mixedCheck b5255 || distinguishes numericPairs b5255) = true := by
  rw [show mixedCheck b5255 = true from (numericMixedCheck_eq b5255).symm.trans (by decide +kernel : numericMixedCheck b5255 = true), Bool.true_or]

def b5256 : Bucket := ([3899, 374, 1358], [[10, 6, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5256 : b5256.2.all (fun w => decide (numericShortKey w = b5256.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5256 : (mixedCheck b5256 || distinguishes numericPairs b5256) = true := by
  rw [show mixedCheck b5256 = true from (numericMixedCheck_eq b5256).symm.trans (by decide +kernel : numericMixedCheck b5256 = true), Bool.true_or]

def b5257 : Bucket := ([3900, 335, 1134], [[7, 7, 6, 6, 3, 3, 1, 1, 1, 1]])

private theorem hs5257 : b5257.2.all (fun w => decide (numericShortKey w = b5257.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5257 : (mixedCheck b5257 || distinguishes numericPairs b5257) = true := by
  rw [show mixedCheck b5257 = true from (numericMixedCheck_eq b5257).symm.trans (by decide +kernel : numericMixedCheck b5257 = true), Bool.true_or]

def b5258 : Bucket := ([3900, 348, 1184], [[7, 7, 4, 3, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs5258 : b5258.2.all (fun w => decide (numericShortKey w = b5258.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5258 : (mixedCheck b5258 || distinguishes numericPairs b5258) = true := by
  rw [show mixedCheck b5258 = true from (numericMixedCheck_eq b5258).symm.trans (by decide +kernel : numericMixedCheck b5258 = true), Bool.true_or]

def b5259 : Bucket := ([3900, 355, 1237], [[6, 6, 5, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5259 : b5259.2.all (fun w => decide (numericShortKey w = b5259.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5259 : (mixedCheck b5259 || distinguishes numericPairs b5259) = true := by
  rw [show mixedCheck b5259 = true from (numericMixedCheck_eq b5259).symm.trans (by decide +kernel : numericMixedCheck b5259 = true), Bool.true_or]

def b5260 : Bucket := ([3900, 362, 1312], [[8, 4, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5260 : b5260.2.all (fun w => decide (numericShortKey w = b5260.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5260 : (mixedCheck b5260 || distinguishes numericPairs b5260) = true := by
  rw [show mixedCheck b5260 = true from (numericMixedCheck_eq b5260).symm.trans (by decide +kernel : numericMixedCheck b5260 = true), Bool.true_or]

def b5261 : Bucket := ([3900, 374, 1360], [[10, 8, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5261 : b5261.2.all (fun w => decide (numericShortKey w = b5261.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5261 : (mixedCheck b5261 || distinguishes numericPairs b5261) = true := by
  rw [show mixedCheck b5261 = true from (numericMixedCheck_eq b5261).symm.trans (by decide +kernel : numericMixedCheck b5261 = true), Bool.true_or]

def b5262 : Bucket := ([3901, 369, 1315], [[8, 8, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5262 : b5262.2.all (fun w => decide (numericShortKey w = b5262.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5262 : (mixedCheck b5262 || distinguishes numericPairs b5262) = true := by
  rw [show mixedCheck b5262 = true from (numericMixedCheck_eq b5262).symm.trans (by decide +kernel : numericMixedCheck b5262 = true), Bool.true_or]

def b5263 : Bucket := ([3903, 343, 1173], [[7, 7, 6, 6, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs5263 : b5263.2.all (fun w => decide (numericShortKey w = b5263.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5263 : (mixedCheck b5263 || distinguishes numericPairs b5263) = true := by
  rw [show mixedCheck b5263 = true from (numericMixedCheck_eq b5263).symm.trans (by decide +kernel : numericMixedCheck b5263 = true), Bool.true_or]

def b5264 : Bucket := ([3903, 345, 1184], [[6, 6, 6, 4, 4, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs5264 : b5264.2.all (fun w => decide (numericShortKey w = b5264.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5264 : (mixedCheck b5264 || distinguishes numericPairs b5264) = true := by
  rw [show mixedCheck b5264 = true from (numericMixedCheck_eq b5264).symm.trans (by decide +kernel : numericMixedCheck b5264 = true), Bool.true_or]

def b5265 : Bucket := ([3904, 332, 1119], [[8, 5, 5, 4, 3, 3, 3, 3, 2]])

private theorem hs5265 : b5265.2.all (fun w => decide (numericShortKey w = b5265.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5265 : (mixedCheck b5265 || distinguishes numericPairs b5265) = true := by
  rw [show mixedCheck b5265 = true from (numericMixedCheck_eq b5265).symm.trans (by decide +kernel : numericMixedCheck b5265 = true), Bool.true_or]

def b5266 : Bucket := ([3904, 345, 1216], [[7, 4, 4, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs5266 : b5266.2.all (fun w => decide (numericShortKey w = b5266.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5266 : (mixedCheck b5266 || distinguishes numericPairs b5266) = true := by
  rw [show mixedCheck b5266 = true from (numericMixedCheck_eq b5266).symm.trans (by decide +kernel : numericMixedCheck b5266 = true), Bool.true_or]

def b5267 : Bucket := ([3905, 351, 1250], [[10, 4, 4, 3, 3, 3, 3, 3, 1, 1, 1]])

private theorem hs5267 : b5267.2.all (fun w => decide (numericShortKey w = b5267.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5267 : (mixedCheck b5267 || distinguishes numericPairs b5267) = true := by
  rw [show mixedCheck b5267 = true from (numericMixedCheck_eq b5267).symm.trans (by decide +kernel : numericMixedCheck b5267 = true), Bool.true_or]

def b5268 : Bucket := ([3905, 359, 1286], [[8, 4, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5268 : b5268.2.all (fun w => decide (numericShortKey w = b5268.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5268 : (mixedCheck b5268 || distinguishes numericPairs b5268) = true := by
  rw [show mixedCheck b5268 = true from (numericMixedCheck_eq b5268).symm.trans (by decide +kernel : numericMixedCheck b5268 = true), Bool.true_or]

def b5269 : Bucket := ([3906, 325, 1071], [[8, 6, 6, 4, 4, 4, 3, 1], [8, 7, 7, 6, 3, 3, 1, 1]])

private theorem hs5269 : b5269.2.all (fun w => decide (numericShortKey w = b5269.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5269 : (mixedCheck b5269 || distinguishes numericPairs b5269) = true := by
  rw [show mixedCheck b5269 = true from (numericMixedCheck_eq b5269).symm.trans (by decide +kernel : numericMixedCheck b5269 = true), Bool.true_or]

def b5270 : Bucket := ([3906, 338, 1146], [[7, 7, 7, 4, 4, 3, 1, 1, 1, 1]])

private theorem hs5270 : b5270.2.all (fun w => decide (numericShortKey w = b5270.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5270 : (mixedCheck b5270 || distinguishes numericPairs b5270) = true := by
  rw [show mixedCheck b5270 = true from (numericMixedCheck_eq b5270).symm.trans (by decide +kernel : numericMixedCheck b5270 = true), Bool.true_or]

def b5271 : Bucket := ([3906, 343, 1177], [[6, 6, 5, 3, 3, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs5271 : b5271.2.all (fun w => decide (numericShortKey w = b5271.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5271 : (mixedCheck b5271 || distinguishes numericPairs b5271) = true := by
  rw [show mixedCheck b5271 = true from (numericMixedCheck_eq b5271).symm.trans (by decide +kernel : numericMixedCheck b5271 = true), Bool.true_or]

def b5272 : Bucket := ([3906, 345, 1157], [[7, 7, 6, 3, 3, 2, 2, 2, 2, 2]])

private theorem hs5272 : b5272.2.all (fun w => decide (numericShortKey w = b5272.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5272 : (mixedCheck b5272 || distinguishes numericPairs b5272) = true := by
  rw [show mixedCheck b5272 = true from (numericMixedCheck_eq b5272).symm.trans (by decide +kernel : numericMixedCheck b5272 = true), Bool.true_or]

def b5273 : Bucket := ([3906, 347, 1232], [[8, 5, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs5273 : b5273.2.all (fun w => decide (numericShortKey w = b5273.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5273 : (mixedCheck b5273 || distinguishes numericPairs b5273) = true := by
  rw [show mixedCheck b5273 = true from (numericMixedCheck_eq b5273).symm.trans (by decide +kernel : numericMixedCheck b5273 = true), Bool.true_or]

def b5274 : Bucket := ([3907, 359, 1277], [[10, 5, 4, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs5274 : b5274.2.all (fun w => decide (numericShortKey w = b5274.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5274 : (mixedCheck b5274 || distinguishes numericPairs b5274) = true := by
  rw [show mixedCheck b5274 = true from (numericMixedCheck_eq b5274).symm.trans (by decide +kernel : numericMixedCheck b5274 = true), Bool.true_or]

def b5275 : Bucket := ([3909, 365, 1321], [[8, 5, 5, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5275 : b5275.2.all (fun w => decide (numericShortKey w = b5275.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5275 : (mixedCheck b5275 || distinguishes numericPairs b5275) = true := by
  rw [show mixedCheck b5275 = true from (numericMixedCheck_eq b5275).symm.trans (by decide +kernel : numericMixedCheck b5275 = true), Bool.true_or]

def b5276 : Bucket := ([3909, 381, 1405], [[13, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5276 : b5276.2.all (fun w => decide (numericShortKey w = b5276.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5276 : (mixedCheck b5276 || distinguishes numericPairs b5276) = true := by
  rw [show mixedCheck b5276 = true from (numericMixedCheck_eq b5276).symm.trans (by decide +kernel : numericMixedCheck b5276 = true), Bool.true_or]

def b5277 : Bucket := ([3911, 328, 1095], [[7, 7, 6, 5, 5, 2, 2, 1, 1]])

private theorem hs5277 : b5277.2.all (fun w => decide (numericShortKey w = b5277.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5277 : (mixedCheck b5277 || distinguishes numericPairs b5277) = true := by
  rw [show mixedCheck b5277 = true from (numericMixedCheck_eq b5277).symm.trans (by decide +kernel : numericMixedCheck b5277 = true), Bool.true_or]

def b5278 : Bucket := ([3911, 341, 1172], [[6, 5, 5, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs5278 : b5278.2.all (fun w => decide (numericShortKey w = b5278.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5278 : (mixedCheck b5278 || distinguishes numericPairs b5278) = true := by
  rw [show mixedCheck b5278 = true from (numericMixedCheck_eq b5278).symm.trans (by decide +kernel : numericMixedCheck b5278 = true), Bool.true_or]

def b5279 : Bucket := ([3911, 351, 1211], [[6, 5, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5279 : b5279.2.all (fun w => decide (numericShortKey w = b5279.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5279 : (mixedCheck b5279 || distinguishes numericPairs b5279) = true := by
  rw [show mixedCheck b5279 = true from (numericMixedCheck_eq b5279).symm.trans (by decide +kernel : numericMixedCheck b5279 = true), Bool.true_or]

def b5280 : Bucket := ([3912, 322, 1061], [[7, 6, 5, 5, 4, 4, 3, 1, 1]])

private theorem hs5280 : b5280.2.all (fun w => decide (numericShortKey w = b5280.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5280 : (mixedCheck b5280 || distinguishes numericPairs b5280) = true := by
  rw [show mixedCheck b5280 = true from (numericMixedCheck_eq b5280).symm.trans (by decide +kernel : numericMixedCheck b5280 = true), Bool.true_or]

def b5281 : Bucket := ([3913, 335, 1118], [[7, 5, 5, 5, 3, 3, 2, 2, 2, 2]])

private theorem hs5281 : b5281.2.all (fun w => decide (numericShortKey w = b5281.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5281 : (mixedCheck b5281 || distinguishes numericPairs b5281) = true := by
  rw [show mixedCheck b5281 = true from (numericMixedCheck_eq b5281).symm.trans (by decide +kernel : numericMixedCheck b5281 = true), Bool.true_or]

def b5282 : Bucket := ([3913, 348, 1193], [[6, 5, 4, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5282 : b5282.2.all (fun w => decide (numericShortKey w = b5282.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5282 : (mixedCheck b5282 || distinguishes numericPairs b5282) = true := by
  rw [show mixedCheck b5282 = true from (numericMixedCheck_eq b5282).symm.trans (by decide +kernel : numericMixedCheck b5282 = true), Bool.true_or]

def b5283 : Bucket := ([3913, 358, 1276], [[7, 6, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5283 : b5283.2.all (fun w => decide (numericShortKey w = b5283.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5283 : (mixedCheck b5283 || distinguishes numericPairs b5283) = true := by
  rw [show mixedCheck b5283 = true from (numericMixedCheck_eq b5283).symm.trans (by decide +kernel : numericMixedCheck b5283 = true), Bool.true_or]

def b5284 : Bucket := ([3913, 358, 1290], [[10, 4, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs5284 : b5284.2.all (fun w => decide (numericShortKey w = b5284.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5284 : (mixedCheck b5284 || distinguishes numericPairs b5284) = true := by
  rw [show mixedCheck b5284 = true from (numericMixedCheck_eq b5284).symm.trans (by decide +kernel : numericMixedCheck b5284 = true), Bool.true_or]

def b5285 : Bucket := ([3913, 366, 1306], [[9, 5, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5285 : b5285.2.all (fun w => decide (numericShortKey w = b5285.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5285 : (mixedCheck b5285 || distinguishes numericPairs b5285) = true := by
  rw [show mixedCheck b5285 = true from (numericMixedCheck_eq b5285).symm.trans (by decide +kernel : numericMixedCheck b5285 = true), Bool.true_or]

def b5286 : Bucket := ([3914, 365, 1312], [[8, 6, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5286 : b5286.2.all (fun w => decide (numericShortKey w = b5286.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5286 : (mixedCheck b5286 || distinguishes numericPairs b5286) = true := by
  rw [show mixedCheck b5286 = true from (numericMixedCheck_eq b5286).symm.trans (by decide +kernel : numericMixedCheck b5286 = true), Bool.true_or]

def b5287 : Bucket := ([3915, 348, 1230], [[7, 4, 4, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs5287 : b5287.2.all (fun w => decide (numericShortKey w = b5287.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5287 : (mixedCheck b5287 || distinguishes numericPairs b5287) = true := by
  rw [show mixedCheck b5287 = true from (numericMixedCheck_eq b5287).symm.trans (by decide +kernel : numericMixedCheck b5287 = true), Bool.true_or]

def b5288 : Bucket := ([3915, 359, 1247], [[9, 9, 5, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs5288 : b5288.2.all (fun w => decide (numericShortKey w = b5288.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5288 : (mixedCheck b5288 || distinguishes numericPairs b5288) = true := by
  rw [show mixedCheck b5288 = true from (numericMixedCheck_eq b5288).symm.trans (by decide +kernel : numericMixedCheck b5288 = true), Bool.true_or]

def b5289 : Bucket := ([3915, 363, 1251], [[8, 6, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5289 : b5289.2.all (fun w => decide (numericShortKey w = b5289.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5289 : (mixedCheck b5289 || distinguishes numericPairs b5289) = true := by
  rw [show mixedCheck b5289 = true from (numericMixedCheck_eq b5289).symm.trans (by decide +kernel : numericMixedCheck b5289 = true), Bool.true_or]

def b5290 : Bucket := ([3915, 363, 1254], [[7, 7, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5290 : b5290.2.all (fun w => decide (numericShortKey w = b5290.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5290 : (mixedCheck b5290 || distinguishes numericPairs b5290) = true := by
  rw [show mixedCheck b5290 = true from (numericMixedCheck_eq b5290).symm.trans (by decide +kernel : numericMixedCheck b5290 = true), Bool.true_or]

def b5291 : Bucket := ([3916, 333, 1125], [[7, 7, 6, 6, 4, 2, 1, 1, 1, 1]])

private theorem hs5291 : b5291.2.all (fun w => decide (numericShortKey w = b5291.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5291 : (mixedCheck b5291 || distinguishes numericPairs b5291) = true := by
  rw [show mixedCheck b5291 = true from (numericMixedCheck_eq b5291).symm.trans (by decide +kernel : numericMixedCheck b5291 = true), Bool.true_or]

def b5292 : Bucket := ([3917, 369, 1306], [[8, 8, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5292 : b5292.2.all (fun w => decide (numericShortKey w = b5292.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5292 : (mixedCheck b5292 || distinguishes numericPairs b5292) = true := by
  rw [show mixedCheck b5292 = true from (numericMixedCheck_eq b5292).symm.trans (by decide +kernel : numericMixedCheck b5292 = true), Bool.true_or]

def b5293 : Bucket := ([3918, 340, 1167], [[6, 6, 5, 4, 4, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs5293 : b5293.2.all (fun w => decide (numericShortKey w = b5293.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5293 : (mixedCheck b5293 || distinguishes numericPairs b5293) = true := by
  rw [show mixedCheck b5293 = true from (numericMixedCheck_eq b5293).symm.trans (by decide +kernel : numericMixedCheck b5293 = true), Bool.true_or]

def b5294 : Bucket := ([3918, 342, 1179], [[6, 6, 5, 3, 3, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs5294 : b5294.2.all (fun w => decide (numericShortKey w = b5294.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5294 : (mixedCheck b5294 || distinguishes numericPairs b5294) = true := by
  rw [show mixedCheck b5294 = true from (numericMixedCheck_eq b5294).symm.trans (by decide +kernel : numericMixedCheck b5294 = true), Bool.true_or]

def b5295 : Bucket := ([3918, 345, 1216], [[9, 5, 3, 3, 3, 3, 3, 3, 2, 1, 1]])

private theorem hs5295 : b5295.2.all (fun w => decide (numericShortKey w = b5295.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5295 : (mixedCheck b5295 || distinguishes numericPairs b5295) = true := by
  rw [show mixedCheck b5295 = true from (numericMixedCheck_eq b5295).symm.trans (by decide +kernel : numericMixedCheck b5295 = true), Bool.true_or]

def b5296 : Bucket := ([3918, 372, 1369], [[11, 6, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5296 : b5296.2.all (fun w => decide (numericShortKey w = b5296.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5296 : (mixedCheck b5296 || distinguishes numericPairs b5296) = true := by
  rw [show mixedCheck b5296 = true from (numericMixedCheck_eq b5296).symm.trans (by decide +kernel : numericMixedCheck b5296 = true), Bool.true_or]

def b5297 : Bucket := ([3919, 355, 1258], [[7, 4, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5297 : b5297.2.all (fun w => decide (numericShortKey w = b5297.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5297 : (mixedCheck b5297 || distinguishes numericPairs b5297) = true := by
  rw [show mixedCheck b5297 = true from (numericMixedCheck_eq b5297).symm.trans (by decide +kernel : numericMixedCheck b5297 = true), Bool.true_or]

def b5298 : Bucket := ([3919, 361, 1285], [[8, 5, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5298 : b5298.2.all (fun w => decide (numericShortKey w = b5298.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5298 : (mixedCheck b5298 || distinguishes numericPairs b5298) = true := by
  rw [show mixedCheck b5298 = true from (numericMixedCheck_eq b5298).symm.trans (by decide +kernel : numericMixedCheck b5298 = true), Bool.true_or]

def b5299 : Bucket := ([3920, 356, 1235], [[6, 6, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5299 : b5299.2.all (fun w => decide (numericShortKey w = b5299.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5299 : (mixedCheck b5299 || distinguishes numericPairs b5299) = true := by
  rw [show mixedCheck b5299 = true from (numericMixedCheck_eq b5299).symm.trans (by decide +kernel : numericMixedCheck b5299 = true), Bool.true_or]

def b5300 : Bucket := ([3920, 358, 1259], [[9, 6, 6, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs5300 : b5300.2.all (fun w => decide (numericShortKey w = b5300.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5300 : (mixedCheck b5300 || distinguishes numericPairs b5300) = true := by
  rw [show mixedCheck b5300 = true from (numericMixedCheck_eq b5300).symm.trans (by decide +kernel : numericMixedCheck b5300 = true), Bool.true_or]

def b5301 : Bucket := ([3920, 380, 1378], [[12, 7, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5301 : b5301.2.all (fun w => decide (numericShortKey w = b5301.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5301 : (mixedCheck b5301 || distinguishes numericPairs b5301) = true := by
  rw [show mixedCheck b5301 = true from (numericMixedCheck_eq b5301).symm.trans (by decide +kernel : numericMixedCheck b5301 = true), Bool.true_or]

def b5302 : Bucket := ([3921, 353, 1250], [[7, 4, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5302 : b5302.2.all (fun w => decide (numericShortKey w = b5302.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5302 : (mixedCheck b5302 || distinguishes numericPairs b5302) = true := by
  rw [show mixedCheck b5302 = true from (numericMixedCheck_eq b5302).symm.trans (by decide +kernel : numericMixedCheck b5302 = true), Bool.true_or]

def b5303 : Bucket := ([3921, 366, 1285], [[9, 5, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5303 : b5303.2.all (fun w => decide (numericShortKey w = b5303.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5303 : (mixedCheck b5303 || distinguishes numericPairs b5303) = true := by
  rw [show mixedCheck b5303 = true from (numericMixedCheck_eq b5303).symm.trans (by decide +kernel : numericMixedCheck b5303 = true), Bool.true_or]

def b5304 : Bucket := ([3923, 346, 1194], [[6, 5, 5, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs5304 : b5304.2.all (fun w => decide (numericShortKey w = b5304.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5304 : (mixedCheck b5304 || distinguishes numericPairs b5304) = true := by
  rw [show mixedCheck b5304 = true from (numericMixedCheck_eq b5304).symm.trans (by decide +kernel : numericMixedCheck b5304 = true), Bool.true_or]

def b5305 : Bucket := ([3923, 358, 1250], [[7, 5, 5, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5305 : b5305.2.all (fun w => decide (numericShortKey w = b5305.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5305 : (mixedCheck b5305 || distinguishes numericPairs b5305) = true := by
  rw [show mixedCheck b5305 = true from (numericMixedCheck_eq b5305).symm.trans (by decide +kernel : numericMixedCheck b5305 = true), Bool.true_or]

def b5306 : Bucket := ([3923, 365, 1331], [[9, 5, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5306 : b5306.2.all (fun w => decide (numericShortKey w = b5306.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5306 : (mixedCheck b5306 || distinguishes numericPairs b5306) = true := by
  rw [show mixedCheck b5306 = true from (numericMixedCheck_eq b5306).symm.trans (by decide +kernel : numericMixedCheck b5306 = true), Bool.true_or]

def b5307 : Bucket := ([3924, 328, 1092], [[7, 7, 5, 4, 4, 4, 3, 1, 1]])

private theorem hs5307 : b5307.2.all (fun w => decide (numericShortKey w = b5307.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5307 : (mixedCheck b5307 || distinguishes numericPairs b5307) = true := by
  rw [show mixedCheck b5307 = true from (numericMixedCheck_eq b5307).symm.trans (by decide +kernel : numericMixedCheck b5307 = true), Bool.true_or]

def b5308 : Bucket := ([3924, 353, 1206], [[6, 5, 5, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5308 : b5308.2.all (fun w => decide (numericShortKey w = b5308.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5308 : (mixedCheck b5308 || distinguishes numericPairs b5308) = true := by
  rw [show mixedCheck b5308 = true from (numericMixedCheck_eq b5308).symm.trans (by decide +kernel : numericMixedCheck b5308 = true), Bool.true_or]

def b5309 : Bucket := ([3924, 357, 1272], [[10, 9, 7, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5309 : b5309.2.all (fun w => decide (numericShortKey w = b5309.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5309 : (mixedCheck b5309 || distinguishes numericPairs b5309) = true := by
  rw [show mixedCheck b5309 = true from (numericMixedCheck_eq b5309).symm.trans (by decide +kernel : numericMixedCheck b5309 = true), Bool.true_or]

def b5310 : Bucket := ([3924, 362, 1288], [[8, 8, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5310 : b5310.2.all (fun w => decide (numericShortKey w = b5310.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5310 : (mixedCheck b5310 || distinguishes numericPairs b5310) = true := by
  rw [show mixedCheck b5310 = true from (numericMixedCheck_eq b5310).symm.trans (by decide +kernel : numericMixedCheck b5310 = true), Bool.true_or]

def b5311 : Bucket := ([3925, 333, 1125], [[6, 5, 4, 4, 3, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs5311 : b5311.2.all (fun w => decide (numericShortKey w = b5311.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5311 : (mixedCheck b5311 || distinguishes numericPairs b5311) = true := by
  rw [show mixedCheck b5311 = true from (numericMixedCheck_eq b5311).symm.trans (by decide +kernel : numericMixedCheck b5311 = true), Bool.true_or]

def b5312 : Bucket := ([3925, 358, 1292], [[8, 5, 4, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs5312 : b5312.2.all (fun w => decide (numericShortKey w = b5312.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5312 : (mixedCheck b5312 || distinguishes numericPairs b5312) = true := by
  rw [show mixedCheck b5312 = true from (numericMixedCheck_eq b5312).symm.trans (by decide +kernel : numericMixedCheck b5312 = true), Bool.true_or]

def b5313 : Bucket := ([3925, 366, 1298], [[9, 5, 5, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5313 : b5313.2.all (fun w => decide (numericShortKey w = b5313.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5313 : (mixedCheck b5313 || distinguishes numericPairs b5313) = true := by
  rw [show mixedCheck b5313 = true from (numericMixedCheck_eq b5313).symm.trans (by decide +kernel : numericMixedCheck b5313 = true), Bool.true_or]

def b5314 : Bucket := ([3926, 337, 1130], [[7, 7, 5, 5, 4, 2, 2, 2, 2]])

private theorem hs5314 : b5314.2.all (fun w => decide (numericShortKey w = b5314.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5314 : (mixedCheck b5314 || distinguishes numericPairs b5314) = true := by
  rw [show mixedCheck b5314 = true from (numericMixedCheck_eq b5314).symm.trans (by decide +kernel : numericMixedCheck b5314 = true), Bool.true_or]

def b5315 : Bucket := ([3926, 338, 1148], [[7, 7, 7, 5, 3, 3, 1, 1, 1, 1]])

private theorem hs5315 : b5315.2.all (fun w => decide (numericShortKey w = b5315.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5315 : (mixedCheck b5315 || distinguishes numericPairs b5315) = true := by
  rw [show mixedCheck b5315 = true from (numericMixedCheck_eq b5315).symm.trans (by decide +kernel : numericMixedCheck b5315 = true), Bool.true_or]

def b5316 : Bucket := ([3926, 349, 1239], [[7, 4, 4, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs5316 : b5316.2.all (fun w => decide (numericShortKey w = b5316.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5316 : (mixedCheck b5316 || distinguishes numericPairs b5316) = true := by
  rw [show mixedCheck b5316 = true from (numericMixedCheck_eq b5316).symm.trans (by decide +kernel : numericMixedCheck b5316 = true), Bool.true_or]

def b5317 : Bucket := ([3926, 364, 1285], [[8, 5, 5, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5317 : b5317.2.all (fun w => decide (numericShortKey w = b5317.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5317 : (mixedCheck b5317 || distinguishes numericPairs b5317) = true := by
  rw [show mixedCheck b5317 = true from (numericMixedCheck_eq b5317).symm.trans (by decide +kernel : numericMixedCheck b5317 = true), Bool.true_or]

def b5318 : Bucket := ([3927, 333, 1106], [[7, 7, 6, 6, 3, 2, 2, 2, 1]])

private theorem hs5318 : b5318.2.all (fun w => decide (numericShortKey w = b5318.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5318 : (mixedCheck b5318 || distinguishes numericPairs b5318) = true := by
  rw [show mixedCheck b5318 = true from (numericMixedCheck_eq b5318).symm.trans (by decide +kernel : numericMixedCheck b5318 = true), Bool.true_or]

def b5319 : Bucket := ([3927, 344, 1169], [[6, 5, 5, 5, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs5319 : b5319.2.all (fun w => decide (numericShortKey w = b5319.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5319 : (mixedCheck b5319 || distinguishes numericPairs b5319) = true := by
  rw [show mixedCheck b5319 = true from (numericMixedCheck_eq b5319).symm.trans (by decide +kernel : numericMixedCheck b5319 = true), Bool.true_or]

def b5320 : Bucket := ([3927, 345, 1213], [[8, 5, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs5320 : b5320.2.all (fun w => decide (numericShortKey w = b5320.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5320 : (mixedCheck b5320 || distinguishes numericPairs b5320) = true := by
  rw [show mixedCheck b5320 = true from (numericMixedCheck_eq b5320).symm.trans (by decide +kernel : numericMixedCheck b5320 = true), Bool.true_or]

def b5321 : Bucket := ([3927, 346, 1199], [[7, 6, 4, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5321 : b5321.2.all (fun w => decide (numericShortKey w = b5321.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5321 : (mixedCheck b5321 || distinguishes numericPairs b5321) = true := by
  rw [show mixedCheck b5321 = true from (numericMixedCheck_eq b5321).symm.trans (by decide +kernel : numericMixedCheck b5321 = true), Bool.true_or]

def b5322 : Bucket := ([3927, 347, 1229], [[7, 5, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs5322 : b5322.2.all (fun w => decide (numericShortKey w = b5322.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5322 : (mixedCheck b5322 || distinguishes numericPairs b5322) = true := by
  rw [show mixedCheck b5322 = true from (numericMixedCheck_eq b5322).symm.trans (by decide +kernel : numericMixedCheck b5322 = true), Bool.true_or]

def b5323 : Bucket := ([3927, 348, 1214], [[9, 7, 3, 3, 3, 3, 3, 3, 1, 1]])

private theorem hs5323 : b5323.2.all (fun w => decide (numericShortKey w = b5323.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5323 : (mixedCheck b5323 || distinguishes numericPairs b5323) = true := by
  rw [show mixedCheck b5323 = true from (numericMixedCheck_eq b5323).symm.trans (by decide +kernel : numericMixedCheck b5323 = true), Bool.true_or]

def b5324 : Bucket := ([3927, 359, 1233], [[7, 6, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5324 : b5324.2.all (fun w => decide (numericShortKey w = b5324.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5324 : (mixedCheck b5324 || distinguishes numericPairs b5324) = true := by
  rw [show mixedCheck b5324 = true from (numericMixedCheck_eq b5324).symm.trans (by decide +kernel : numericMixedCheck b5324 = true), Bool.true_or]

def b5325 : Bucket := ([3928, 338, 1145], [[7, 5, 5, 3, 3, 3, 2, 2, 2, 2, 2]])

private theorem hs5325 : b5325.2.all (fun w => decide (numericShortKey w = b5325.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5325 : (mixedCheck b5325 || distinguishes numericPairs b5325) = true := by
  rw [show mixedCheck b5325 = true from (numericMixedCheck_eq b5325).symm.trans (by decide +kernel : numericMixedCheck b5325 = true), Bool.true_or]

def b5326 : Bucket := ([3928, 355, 1219], [[7, 5, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5326 : b5326.2.all (fun w => decide (numericShortKey w = b5326.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5326 : (mixedCheck b5326 || distinguishes numericPairs b5326) = true := by
  rw [show mixedCheck b5326 = true from (numericMixedCheck_eq b5326).symm.trans (by decide +kernel : numericMixedCheck b5326 = true), Bool.true_or]

def b5327 : Bucket := ([3929, 329, 1098], [[7, 7, 6, 6, 4, 2, 2, 1, 1]])

private theorem hs5327 : b5327.2.all (fun w => decide (numericShortKey w = b5327.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5327 : (mixedCheck b5327 || distinguishes numericPairs b5327) = true := by
  rw [show mixedCheck b5327 = true from (numericMixedCheck_eq b5327).symm.trans (by decide +kernel : numericMixedCheck b5327 = true), Bool.true_or]

def b5328 : Bucket := ([3929, 353, 1222], [[6, 5, 5, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5328 : b5328.2.all (fun w => decide (numericShortKey w = b5328.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5328 : (mixedCheck b5328 || distinguishes numericPairs b5328) = true := by
  rw [show mixedCheck b5328 = true from (numericMixedCheck_eq b5328).symm.trans (by decide +kernel : numericMixedCheck b5328 = true), Bool.true_or]

def b5329 : Bucket := ([3929, 363, 1318], [[8, 5, 5, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs5329 : b5329.2.all (fun w => decide (numericShortKey w = b5329.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5329 : (mixedCheck b5329 || distinguishes numericPairs b5329) = true := by
  rw [show mixedCheck b5329 = true from (numericMixedCheck_eq b5329).symm.trans (by decide +kernel : numericMixedCheck b5329 = true), Bool.true_or]

def b5330 : Bucket := ([3930, 330, 1094], [[8, 6, 6, 6, 3, 3, 2, 2], [8, 8, 6, 4, 4, 4, 1, 1]])

private theorem hs5330 : b5330.2.all (fun w => decide (numericShortKey w = b5330.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5330 : (mixedCheck b5330 || distinguishes numericPairs b5330) = true := by
  rw [show mixedCheck b5330 = true from (numericMixedCheck_eq b5330).symm.trans (by decide +kernel : numericMixedCheck b5330 = true), Bool.true_or]

def b5331 : Bucket := ([3930, 353, 1280], [[9, 4, 4, 4, 4, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs5331 : b5331.2.all (fun w => decide (numericShortKey w = b5331.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5331 : (mixedCheck b5331 || distinguishes numericPairs b5331) = true := by
  rw [show mixedCheck b5331 = true from (numericMixedCheck_eq b5331).symm.trans (by decide +kernel : numericMixedCheck b5331 = true), Bool.true_or]

def b5332 : Bucket := ([3930, 356, 1264], [[7, 5, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5332 : b5332.2.all (fun w => decide (numericShortKey w = b5332.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5332 : (mixedCheck b5332 || distinguishes numericPairs b5332) = true := by
  rw [show mixedCheck b5332 = true from (numericMixedCheck_eq b5332).symm.trans (by decide +kernel : numericMixedCheck b5332 = true), Bool.true_or]

def b5333 : Bucket := ([3931, 336, 1138], [[7, 7, 7, 5, 4, 2, 1, 1, 1, 1]])

private theorem hs5333 : b5333.2.all (fun w => decide (numericShortKey w = b5333.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5333 : (mixedCheck b5333 || distinguishes numericPairs b5333) = true := by
  rw [show mixedCheck b5333 = true from (numericMixedCheck_eq b5333).symm.trans (by decide +kernel : numericMixedCheck b5333 = true), Bool.true_or]

def b5334 : Bucket := ([3933, 375, 1341], [[11, 9, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5334 : b5334.2.all (fun w => decide (numericShortKey w = b5334.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5334 : (mixedCheck b5334 || distinguishes numericPairs b5334) = true := by
  rw [show mixedCheck b5334 = true from (numericMixedCheck_eq b5334).symm.trans (by decide +kernel : numericMixedCheck b5334 = true), Bool.true_or]

def b5335 : Bucket := ([3934, 353, 1265], [[10, 4, 4, 4, 4, 3, 2, 2, 2, 1], [10, 9, 6, 5, 1, 1, 1, 1, 1, 1]])

private theorem hs5335 : b5335.2.all (fun w => decide (numericShortKey w = b5335.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5335 : (mixedCheck b5335 || distinguishes numericPairs b5335) = true := by
  rw [show mixedCheck b5335 = true from (numericMixedCheck_eq b5335).symm.trans (by decide +kernel : numericMixedCheck b5335 = true), Bool.true_or]

def b5336 : Bucket := ([3935, 324, 1085], [[8, 6, 6, 6, 5, 2, 1, 1, 1]])

private theorem hs5336 : b5336.2.all (fun w => decide (numericShortKey w = b5336.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5336 : (mixedCheck b5336 || distinguishes numericPairs b5336) = true := by
  rw [show mixedCheck b5336 = true from (numericMixedCheck_eq b5336).symm.trans (by decide +kernel : numericMixedCheck b5336 = true), Bool.true_or]

def b5337 : Bucket := ([3935, 342, 1175], [[6, 5, 5, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs5337 : b5337.2.all (fun w => decide (numericShortKey w = b5337.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5337 : (mixedCheck b5337 || distinguishes numericPairs b5337) = true := by
  rw [show mixedCheck b5337 = true from (numericMixedCheck_eq b5337).symm.trans (by decide +kernel : numericMixedCheck b5337 = true), Bool.true_or]

def b5338 : Bucket := ([3935, 348, 1214], [[6, 6, 4, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs5338 : b5338.2.all (fun w => decide (numericShortKey w = b5338.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5338 : (mixedCheck b5338 || distinguishes numericPairs b5338) = true := by
  rw [show mixedCheck b5338 = true from (numericMixedCheck_eq b5338).symm.trans (by decide +kernel : numericMixedCheck b5338 = true), Bool.true_or]

def b5339 : Bucket := ([3935, 361, 1304], [[8, 4, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5339 : b5339.2.all (fun w => decide (numericShortKey w = b5339.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5339 : (mixedCheck b5339 || distinguishes numericPairs b5339) = true := by
  rw [show mixedCheck b5339 = true from (numericMixedCheck_eq b5339).symm.trans (by decide +kernel : numericMixedCheck b5339 = true), Bool.true_or]

def b5340 : Bucket := ([3935, 367, 1324], [[11, 9, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5340 : b5340.2.all (fun w => decide (numericShortKey w = b5340.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5340 : (mixedCheck b5340 || distinguishes numericPairs b5340) = true := by
  rw [show mixedCheck b5340 = true from (numericMixedCheck_eq b5340).symm.trans (by decide +kernel : numericMixedCheck b5340 = true), Bool.true_or]

def b5341 : Bucket := ([3935, 368, 1340], [[9, 4, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5341 : b5341.2.all (fun w => decide (numericShortKey w = b5341.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5341 : (mixedCheck b5341 || distinguishes numericPairs b5341) = true := by
  rw [show mixedCheck b5341 = true from (numericMixedCheck_eq b5341).symm.trans (by decide +kernel : numericMixedCheck b5341 = true), Bool.true_or]

def b5342 : Bucket := ([3935, 375, 1346], [[10, 8, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5342 : b5342.2.all (fun w => decide (numericShortKey w = b5342.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5342 : (mixedCheck b5342 || distinguishes numericPairs b5342) = true := by
  rw [show mixedCheck b5342 = true from (numericMixedCheck_eq b5342).symm.trans (by decide +kernel : numericMixedCheck b5342 = true), Bool.true_or]

def b5343 : Bucket := ([3936, 360, 1266], [[11, 5, 3, 3, 2, 2, 2, 2, 2, 2, 2], [11, 11, 4, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs5343 : b5343.2.all (fun w => decide (numericShortKey w = b5343.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5343 : (mixedCheck b5343 || distinguishes numericPairs b5343) = true := by
  rw [show mixedCheck b5343 = true from (numericMixedCheck_eq b5343).symm.trans (by decide +kernel : numericMixedCheck b5343 = true), Bool.true_or]

def b5344 : Bucket := ([3937, 355, 1280], [[8, 4, 4, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5344 : b5344.2.all (fun w => decide (numericShortKey w = b5344.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5344 : (mixedCheck b5344 || distinguishes numericPairs b5344) = true := by
  rw [show mixedCheck b5344 = true from (numericMixedCheck_eq b5344).symm.trans (by decide +kernel : numericMixedCheck b5344 = true), Bool.true_or]

def b5345 : Bucket := ([3938, 346, 1190], [[7, 7, 7, 5, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs5345 : b5345.2.all (fun w => decide (numericShortKey w = b5345.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5345 : (mixedCheck b5345 || distinguishes numericPairs b5345) = true := by
  rw [show mixedCheck b5345 = true from (numericMixedCheck_eq b5345).symm.trans (by decide +kernel : numericMixedCheck b5345 = true), Bool.true_or]

def b5346 : Bucket := ([3939, 329, 1081], [[7, 6, 6, 6, 3, 3, 2, 2, 1]])

private theorem hs5346 : b5346.2.all (fun w => decide (numericShortKey w = b5346.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5346 : (mixedCheck b5346 || distinguishes numericPairs b5346) = true := by
  rw [show mixedCheck b5346 = true from (numericMixedCheck_eq b5346).symm.trans (by decide +kernel : numericMixedCheck b5346 = true), Bool.true_or]

def b5347 : Bucket := ([3939, 355, 1290], [[10, 4, 4, 4, 4, 3, 3, 1, 1, 1, 1]])

private theorem hs5347 : b5347.2.all (fun w => decide (numericShortKey w = b5347.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5347 : (mixedCheck b5347 || distinguishes numericPairs b5347) = true := by
  rw [show mixedCheck b5347 = true from (numericMixedCheck_eq b5347).symm.trans (by decide +kernel : numericMixedCheck b5347 = true), Bool.true_or]

def b5348 : Bucket := ([3939, 363, 1311], [[8, 5, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5348 : b5348.2.all (fun w => decide (numericShortKey w = b5348.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5348 : (mixedCheck b5348 || distinguishes numericPairs b5348) = true := by
  rw [show mixedCheck b5348 = true from (numericMixedCheck_eq b5348).symm.trans (by decide +kernel : numericMixedCheck b5348 = true), Bool.true_or]

def b5349 : Bucket := ([3939, 369, 1360], [[10, 4, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5349 : b5349.2.all (fun w => decide (numericShortKey w = b5349.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5349 : (mixedCheck b5349 || distinguishes numericPairs b5349) = true := by
  rw [show mixedCheck b5349 = true from (numericMixedCheck_eq b5349).symm.trans (by decide +kernel : numericMixedCheck b5349 = true), Bool.true_or]

def b5350 : Bucket := ([3940, 355, 1232], [[9, 7, 3, 3, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs5350 : b5350.2.all (fun w => decide (numericShortKey w = b5350.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5350 : (mixedCheck b5350 || distinguishes numericPairs b5350) = true := by
  rw [show mixedCheck b5350 = true from (numericMixedCheck_eq b5350).symm.trans (by decide +kernel : numericMixedCheck b5350 = true), Bool.true_or]

def b5351 : Bucket := ([3940, 357, 1265], [[9, 9, 7, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs5351 : b5351.2.all (fun w => decide (numericShortKey w = b5351.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5351 : (mixedCheck b5351 || distinguishes numericPairs b5351) = true := by
  rw [show mixedCheck b5351 = true from (numericMixedCheck_eq b5351).symm.trans (by decide +kernel : numericMixedCheck b5351 = true), Bool.true_or]

def b5352 : Bucket := ([3940, 364, 1324], [[11, 4, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs5352 : b5352.2.all (fun w => decide (numericShortKey w = b5352.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5352 : (mixedCheck b5352 || distinguishes numericPairs b5352) = true := by
  rw [show mixedCheck b5352 = true from (numericMixedCheck_eq b5352).symm.trans (by decide +kernel : numericMixedCheck b5352 = true), Bool.true_or]

def b5353 : Bucket := ([3941, 353, 1226], [[7, 5, 4, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5353 : b5353.2.all (fun w => decide (numericShortKey w = b5353.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5353 : (mixedCheck b5353 || distinguishes numericPairs b5353) = true := by
  rw [show mixedCheck b5353 = true from (numericMixedCheck_eq b5353).symm.trans (by decide +kernel : numericMixedCheck b5353 = true), Bool.true_or]

def b5354 : Bucket := ([3941, 367, 1325], [[8, 7, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5354 : b5354.2.all (fun w => decide (numericShortKey w = b5354.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5354 : (mixedCheck b5354 || distinguishes numericPairs b5354) = true := by
  rw [show mixedCheck b5354 = true from (numericMixedCheck_eq b5354).symm.trans (by decide +kernel : numericMixedCheck b5354 = true), Bool.true_or]

def b5355 : Bucket := ([3941, 367, 1333], [[11, 4, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs5355 : b5355.2.all (fun w => decide (numericShortKey w = b5355.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5355 : (mixedCheck b5355 || distinguishes numericPairs b5355) = true := by
  rw [show mixedCheck b5355 = true from (numericMixedCheck_eq b5355).symm.trans (by decide +kernel : numericMixedCheck b5355 = true), Bool.true_or]

def b5356 : Bucket := ([3941, 368, 1294], [[10, 10, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5356 : b5356.2.all (fun w => decide (numericShortKey w = b5356.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5356 : (mixedCheck b5356 || distinguishes numericPairs b5356) = true := by
  rw [show mixedCheck b5356 = true from (numericMixedCheck_eq b5356).symm.trans (by decide +kernel : numericMixedCheck b5356 = true), Bool.true_or]

def b5357 : Bucket := ([3942, 332, 1110], [[7, 7, 7, 5, 4, 2, 2, 1, 1]])

private theorem hs5357 : b5357.2.all (fun w => decide (numericShortKey w = b5357.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5357 : (mixedCheck b5357 || distinguishes numericPairs b5357) = true := by
  rw [show mixedCheck b5357 = true from (numericMixedCheck_eq b5357).symm.trans (by decide +kernel : numericMixedCheck b5357 = true), Bool.true_or]

def b5358 : Bucket := ([3943, 339, 1167], [[6, 6, 4, 4, 4, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs5358 : b5358.2.all (fun w => decide (numericShortKey w = b5358.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5358 : (mixedCheck b5358 || distinguishes numericPairs b5358) = true := by
  rw [show mixedCheck b5358 = true from (numericMixedCheck_eq b5358).symm.trans (by decide +kernel : numericMixedCheck b5358 = true), Bool.true_or]

def b5359 : Bucket := ([3943, 370, 1330], [[12, 5, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1], [12, 10, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5359 : b5359.2.all (fun w => decide (numericShortKey w = b5359.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5359 : (mixedCheck b5359 || distinguishes numericPairs b5359) = true := by
  rw [show mixedCheck b5359 = true from (numericMixedCheck_eq b5359).symm.trans (by decide +kernel : numericMixedCheck b5359 = true), Bool.true_or]

def b5360 : Bucket := ([3944, 355, 1284], [[9, 4, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs5360 : b5360.2.all (fun w => decide (numericShortKey w = b5360.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5360 : (mixedCheck b5360 || distinguishes numericPairs b5360) = true := by
  rw [show mixedCheck b5360 = true from (numericMixedCheck_eq b5360).symm.trans (by decide +kernel : numericMixedCheck b5360 = true), Bool.true_or]

def b5361 : Bucket := ([3945, 336, 1156], [[8, 7, 6, 5, 5, 1, 1, 1, 1, 1]])

private theorem hs5361 : b5361.2.all (fun w => decide (numericShortKey w = b5361.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5361 : (mixedCheck b5361 || distinguishes numericPairs b5361) = true := by
  rw [show mixedCheck b5361 = true from (numericMixedCheck_eq b5361).symm.trans (by decide +kernel : numericMixedCheck b5361 = true), Bool.true_or]

def b5362 : Bucket := ([3945, 349, 1250], [[9, 4, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs5362 : b5362.2.all (fun w => decide (numericShortKey w = b5362.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5362 : (mixedCheck b5362 || distinguishes numericPairs b5362) = true := by
  rw [show mixedCheck b5362 = true from (numericMixedCheck_eq b5362).symm.trans (by decide +kernel : numericMixedCheck b5362 = true), Bool.true_or]

def b5363 : Bucket := ([3945, 364, 1328], [[10, 4, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs5363 : b5363.2.all (fun w => decide (numericShortKey w = b5363.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5363 : (mixedCheck b5363 || distinguishes numericPairs b5363) = true := by
  rw [show mixedCheck b5363 = true from (numericMixedCheck_eq b5363).symm.trans (by decide +kernel : numericMixedCheck b5363 = true), Bool.true_or]

def b5364 : Bucket := ([3945, 368, 1275], [[8, 8, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5364 : b5364.2.all (fun w => decide (numericShortKey w = b5364.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5364 : (mixedCheck b5364 || distinguishes numericPairs b5364) = true := by
  rw [show mixedCheck b5364 = true from (numericMixedCheck_eq b5364).symm.trans (by decide +kernel : numericMixedCheck b5364 = true), Bool.true_or]

def b5365 : Bucket := ([3948, 333, 1127], [[6, 5, 4, 4, 4, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs5365 : b5365.2.all (fun w => decide (numericShortKey w = b5365.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5365 : (mixedCheck b5365 || distinguishes numericPairs b5365) = true := by
  rw [show mixedCheck b5365 = true from (numericMixedCheck_eq b5365).symm.trans (by decide +kernel : numericMixedCheck b5365 = true), Bool.true_or]

def b5366 : Bucket := ([3948, 337, 1139], [[6, 5, 5, 5, 4, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs5366 : b5366.2.all (fun w => decide (numericShortKey w = b5366.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5366 : (mixedCheck b5366 || distinguishes numericPairs b5366) = true := by
  rw [show mixedCheck b5366 = true from (numericMixedCheck_eq b5366).symm.trans (by decide +kernel : numericMixedCheck b5366 = true), Bool.true_or]

def b5367 : Bucket := ([3948, 343, 1208], [[7, 4, 4, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs5367 : b5367.2.all (fun w => decide (numericShortKey w = b5367.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5367 : (mixedCheck b5367 || distinguishes numericPairs b5367) = true := by
  rw [show mixedCheck b5367 = true from (numericMixedCheck_eq b5367).symm.trans (by decide +kernel : numericMixedCheck b5367 = true), Bool.true_or]

def b5368 : Bucket := ([3949, 342, 1171], [[8, 5, 4, 3, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs5368 : b5368.2.all (fun w => decide (numericShortKey w = b5368.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5368 : (mixedCheck b5368 || distinguishes numericPairs b5368) = true := by
  rw [show mixedCheck b5368 = true from (numericMixedCheck_eq b5368).symm.trans (by decide +kernel : numericMixedCheck b5368 = true), Bool.true_or]

def b5369 : Bucket := ([3949, 353, 1259], [[7, 6, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs5369 : b5369.2.all (fun w => decide (numericShortKey w = b5369.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5369 : (mixedCheck b5369 || distinguishes numericPairs b5369) = true := by
  rw [show mixedCheck b5369 = true from (numericMixedCheck_eq b5369).symm.trans (by decide +kernel : numericMixedCheck b5369 = true), Bool.true_or]

def b5370 : Bucket := ([3949, 367, 1295], [[8, 7, 6, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5370 : b5370.2.all (fun w => decide (numericShortKey w = b5370.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5370 : (mixedCheck b5370 || distinguishes numericPairs b5370) = true := by
  rw [show mixedCheck b5370 = true from (numericMixedCheck_eq b5370).symm.trans (by decide +kernel : numericMixedCheck b5370 = true), Bool.true_or]

def b5371 : Bucket := ([3949, 380, 1378], [[12, 6, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5371 : b5371.2.all (fun w => decide (numericShortKey w = b5371.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5371 : (mixedCheck b5371 || distinguishes numericPairs b5371) = true := by
  rw [show mixedCheck b5371 = true from (numericMixedCheck_eq b5371).symm.trans (by decide +kernel : numericMixedCheck b5371 = true), Bool.true_or]

def b5372 : Bucket := ([3950, 343, 1155], [[7, 6, 5, 4, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs5372 : b5372.2.all (fun w => decide (numericShortKey w = b5372.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5372 : (mixedCheck b5372 || distinguishes numericPairs b5372) = true := by
  rw [show mixedCheck b5372 = true from (numericMixedCheck_eq b5372).symm.trans (by decide +kernel : numericMixedCheck b5372 = true), Bool.true_or]

def b5373 : Bucket := ([3950, 356, 1271], [[7, 7, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs5373 : b5373.2.all (fun w => decide (numericShortKey w = b5373.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5373 : (mixedCheck b5373 || distinguishes numericPairs b5373) = true := by
  rw [show mixedCheck b5373 = true from (numericMixedCheck_eq b5373).symm.trans (by decide +kernel : numericMixedCheck b5373 = true), Bool.true_or]

def b5374 : Bucket := ([3950, 360, 1312], [[8, 4, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs5374 : b5374.2.all (fun w => decide (numericShortKey w = b5374.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5374 : (mixedCheck b5374 || distinguishes numericPairs b5374) = true := by
  rw [show mixedCheck b5374 = true from (numericMixedCheck_eq b5374).symm.trans (by decide +kernel : numericMixedCheck b5374 = true), Bool.true_or]

def b5375 : Bucket := ([3951, 344, 1218], [[8, 4, 4, 3, 3, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs5375 : b5375.2.all (fun w => decide (numericShortKey w = b5375.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5375 : (mixedCheck b5375 || distinguishes numericPairs b5375) = true := by
  rw [show mixedCheck b5375 = true from (numericMixedCheck_eq b5375).symm.trans (by decide +kernel : numericMixedCheck b5375 = true), Bool.true_or]

def chunk41 : List Bucket := [b5248, b5249, b5250, b5251, b5252, b5253, b5254, b5255, b5256, b5257, b5258, b5259, b5260, b5261, b5262, b5263, b5264, b5265, b5266, b5267, b5268, b5269, b5270, b5271, b5272, b5273, b5274, b5275, b5276, b5277, b5278, b5279, b5280, b5281, b5282, b5283, b5284, b5285, b5286, b5287, b5288, b5289, b5290, b5291, b5292, b5293, b5294, b5295, b5296, b5297, b5298, b5299, b5300, b5301, b5302, b5303, b5304, b5305, b5306, b5307, b5308, b5309, b5310, b5311, b5312, b5313, b5314, b5315, b5316, b5317, b5318, b5319, b5320, b5321, b5322, b5323, b5324, b5325, b5326, b5327, b5328, b5329, b5330, b5331, b5332, b5333, b5334, b5335, b5336, b5337, b5338, b5339, b5340, b5341, b5342, b5343, b5344, b5345, b5346, b5347, b5348, b5349, b5350, b5351, b5352, b5353, b5354, b5355, b5356, b5357, b5358, b5359, b5360, b5361, b5362, b5363, b5364, b5365, b5366, b5367, b5368, b5369, b5370, b5371, b5372, b5373, b5374, b5375]

theorem chunk41_checks : chunk41.all (fun g => mixedCheck g || distinguishes numericPairs g) = true := by
  simp only [chunk41, List.all_cons, List.all_nil, Bool.true_and, pass5248, pass5249, pass5250, pass5251, pass5252, pass5253, pass5254, pass5255, pass5256, pass5257, pass5258, pass5259, pass5260, pass5261, pass5262, pass5263, pass5264, pass5265, pass5266, pass5267, pass5268, pass5269, pass5270, pass5271, pass5272, pass5273, pass5274, pass5275, pass5276, pass5277, pass5278, pass5279, pass5280, pass5281, pass5282, pass5283, pass5284, pass5285, pass5286, pass5287, pass5288, pass5289, pass5290, pass5291, pass5292, pass5293, pass5294, pass5295, pass5296, pass5297, pass5298, pass5299, pass5300, pass5301, pass5302, pass5303, pass5304, pass5305, pass5306, pass5307, pass5308, pass5309, pass5310, pass5311, pass5312, pass5313, pass5314, pass5315, pass5316, pass5317, pass5318, pass5319, pass5320, pass5321, pass5322, pass5323, pass5324, pass5325, pass5326, pass5327, pass5328, pass5329, pass5330, pass5331, pass5332, pass5333, pass5334, pass5335, pass5336, pass5337, pass5338, pass5339, pass5340, pass5341, pass5342, pass5343, pass5344, pass5345, pass5346, pass5347, pass5348, pass5349, pass5350, pass5351, pass5352, pass5353, pass5354, pass5355, pass5356, pass5357, pass5358, pass5359, pass5360, pass5361, pass5362, pass5363, pass5364, pass5365, pass5366, pass5367, pass5368, pass5369, pass5370, pass5371, pass5372, pass5373, pass5374, pass5375]

theorem chunk41_keys : chunk41.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk41, List.all_cons, List.all_nil, Bool.true_and, hs5248, hs5249, hs5250, hs5251, hs5252, hs5253, hs5254, hs5255, hs5256, hs5257, hs5258, hs5259, hs5260, hs5261, hs5262, hs5263, hs5264, hs5265, hs5266, hs5267, hs5268, hs5269, hs5270, hs5271, hs5272, hs5273, hs5274, hs5275, hs5276, hs5277, hs5278, hs5279, hs5280, hs5281, hs5282, hs5283, hs5284, hs5285, hs5286, hs5287, hs5288, hs5289, hs5290, hs5291, hs5292, hs5293, hs5294, hs5295, hs5296, hs5297, hs5298, hs5299, hs5300, hs5301, hs5302, hs5303, hs5304, hs5305, hs5306, hs5307, hs5308, hs5309, hs5310, hs5311, hs5312, hs5313, hs5314, hs5315, hs5316, hs5317, hs5318, hs5319, hs5320, hs5321, hs5322, hs5323, hs5324, hs5325, hs5326, hs5327, hs5328, hs5329, hs5330, hs5331, hs5332, hs5333, hs5334, hs5335, hs5336, hs5337, hs5338, hs5339, hs5340, hs5341, hs5342, hs5343, hs5344, hs5345, hs5346, hs5347, hs5348, hs5349, hs5350, hs5351, hs5352, hs5353, hs5354, hs5355, hs5356, hs5357, hs5358, hs5359, hs5360, hs5361, hs5362, hs5363, hs5364, hs5365, hs5366, hs5367, hs5368, hs5369, hs5370, hs5371, hs5372, hs5373, hs5374, hs5375]

end AllDiagrams.NumericCompact36
