import ReturnFeature

import ListCornerPeriodComparison

import MemoKey

namespace AllDiagrams.NumericCompact37

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b256 : Bucket := ([832, 278, 516], [[6, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs256 : b256.2.all (fun w => decide (numericShortKey w = b256.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline256 : (mixedCheck b256 || distinguishes numericPairs b256) = true := by
  rw [show mixedCheck b256 = true from (numericMixedCheck_eq b256).symm.trans (by decide +kernel : numericMixedCheck b256 = true), Bool.true_or]

private theorem pass256 : (mixedCheck b256 || distinguishes numericPairs b256 || distinguishes (singletonReturnSignature [32]) b256) = true := by
  rw [baseline256, Bool.true_or]

def b257 : Bucket := ([833, 270, 525], [[7, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs257 : b257.2.all (fun w => decide (numericShortKey w = b257.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline257 : (mixedCheck b257 || distinguishes numericPairs b257) = true := by
  rw [show mixedCheck b257 = true from (numericMixedCheck_eq b257).symm.trans (by decide +kernel : numericMixedCheck b257 = true), Bool.true_or]

private theorem pass257 : (mixedCheck b257 || distinguishes numericPairs b257 || distinguishes (singletonReturnSignature [32]) b257) = true := by
  rw [baseline257, Bool.true_or]

def b258 : Bucket := ([834, 336, 460], [[14, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs258 : b258.2.all (fun w => decide (numericShortKey w = b258.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline258 : (mixedCheck b258 || distinguishes numericPairs b258) = true := by
  rw [show mixedCheck b258 = true from (numericMixedCheck_eq b258).symm.trans (by decide +kernel : numericMixedCheck b258 = true), Bool.true_or]

private theorem pass258 : (mixedCheck b258 || distinguishes numericPairs b258 || distinguishes (singletonReturnSignature [32]) b258) = true := by
  rw [baseline258, Bool.true_or]

def b259 : Bucket := ([837, 261, 402], [[4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs259 : b259.2.all (fun w => decide (numericShortKey w = b259.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline259 : (mixedCheck b259 || distinguishes numericPairs b259) = true := by
  rw [show mixedCheck b259 = true from (numericMixedCheck_eq b259).symm.trans (by decide +kernel : numericMixedCheck b259 = true), Bool.true_or]

private theorem pass259 : (mixedCheck b259 || distinguishes numericPairs b259 || distinguishes (singletonReturnSignature [32]) b259) = true := by
  rw [baseline259, Bool.true_or]

def b260 : Bucket := ([837, 283, 424], [[5, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs260 : b260.2.all (fun w => decide (numericShortKey w = b260.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline260 : (mixedCheck b260 || distinguishes numericPairs b260) = true := by
  rw [show mixedCheck b260 = true from (numericMixedCheck_eq b260).symm.trans (by decide +kernel : numericMixedCheck b260 = true), Bool.true_or]

private theorem pass260 : (mixedCheck b260 || distinguishes numericPairs b260 || distinguishes (singletonReturnSignature [32]) b260) = true := by
  rw [baseline260, Bool.true_or]

def b261 : Bucket := ([840, 250, 406], [[5, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs261 : b261.2.all (fun w => decide (numericShortKey w = b261.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline261 : (mixedCheck b261 || distinguishes numericPairs b261) = true := by
  rw [show mixedCheck b261 = true from (numericMixedCheck_eq b261).symm.trans (by decide +kernel : numericMixedCheck b261 = true), Bool.true_or]

private theorem pass261 : (mixedCheck b261 || distinguishes numericPairs b261 || distinguishes (singletonReturnSignature [32]) b261) = true := by
  rw [baseline261, Bool.true_or]

def b262 : Bucket := ([840, 284, 518], [[3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs262 : b262.2.all (fun w => decide (numericShortKey w = b262.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline262 : (mixedCheck b262 || distinguishes numericPairs b262) = true := by
  rw [show mixedCheck b262 = true from (numericMixedCheck_eq b262).symm.trans (by decide +kernel : numericMixedCheck b262 = true), Bool.true_or]

private theorem pass262 : (mixedCheck b262 || distinguishes numericPairs b262 || distinguishes (singletonReturnSignature [32]) b262) = true := by
  rw [baseline262, Bool.true_or]

def b263 : Bucket := ([840, 286, 516], [[3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs263 : b263.2.all (fun w => decide (numericShortKey w = b263.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline263 : (mixedCheck b263 || distinguishes numericPairs b263) = true := by
  rw [show mixedCheck b263 = true from (numericMixedCheck_eq b263).symm.trans (by decide +kernel : numericMixedCheck b263 = true), Bool.true_or]

private theorem pass263 : (mixedCheck b263 || distinguishes numericPairs b263 || distinguishes (singletonReturnSignature [32]) b263) = true := by
  rw [baseline263, Bool.true_or]

def b264 : Bucket := ([840, 298, 504], [[3, 3, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs264 : b264.2.all (fun w => decide (numericShortKey w = b264.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline264 : (mixedCheck b264 || distinguishes numericPairs b264) = true := by
  rw [show mixedCheck b264 = true from (numericMixedCheck_eq b264).symm.trans (by decide +kernel : numericMixedCheck b264 = true), Bool.true_or]

private theorem pass264 : (mixedCheck b264 || distinguishes numericPairs b264 || distinguishes (singletonReturnSignature [32]) b264) = true := by
  rw [baseline264, Bool.true_or]

def b265 : Bucket := ([842, 336, 468], [[14, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs265 : b265.2.all (fun w => decide (numericShortKey w = b265.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline265 : (mixedCheck b265 || distinguishes numericPairs b265) = true := by
  rw [show mixedCheck b265 = true from (numericMixedCheck_eq b265).symm.trans (by decide +kernel : numericMixedCheck b265 = true), Bool.true_or]

private theorem pass265 : (mixedCheck b265 || distinguishes numericPairs b265 || distinguishes (singletonReturnSignature [32]) b265) = true := by
  rw [baseline265, Bool.true_or]

def b266 : Bucket := ([843, 251, 407], [[5, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs266 : b266.2.all (fun w => decide (numericShortKey w = b266.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline266 : (mixedCheck b266 || distinguishes numericPairs b266) = true := by
  rw [show mixedCheck b266 = true from (numericMixedCheck_eq b266).symm.trans (by decide +kernel : numericMixedCheck b266 = true), Bool.true_or]

private theorem pass266 : (mixedCheck b266 || distinguishes numericPairs b266 || distinguishes (singletonReturnSignature [32]) b266) = true := by
  rw [baseline266, Bool.true_or]

def b267 : Bucket := ([844, 274, 532], [[6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs267 : b267.2.all (fun w => decide (numericShortKey w = b267.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline267 : (mixedCheck b267 || distinguishes numericPairs b267) = true := by
  rw [show mixedCheck b267 = true from (numericMixedCheck_eq b267).symm.trans (by decide +kernel : numericMixedCheck b267 = true), Bool.true_or]

private theorem pass267 : (mixedCheck b267 || distinguishes numericPairs b267 || distinguishes (singletonReturnSignature [32]) b267) = true := by
  rw [baseline267, Bool.true_or]

def b268 : Bucket := ([847, 273, 406], [[4, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs268 : b268.2.all (fun w => decide (numericShortKey w = b268.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline268 : (mixedCheck b268 || distinguishes numericPairs b268) = true := by
  rw [show mixedCheck b268 = true from (numericMixedCheck_eq b268).symm.trans (by decide +kernel : numericMixedCheck b268 = true), Bool.true_or]

private theorem pass268 : (mixedCheck b268 || distinguishes numericPairs b268 || distinguishes (singletonReturnSignature [32]) b268) = true := by
  rw [baseline268, Bool.true_or]

def b269 : Bucket := ([847, 297, 512], [[3, 3, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs269 : b269.2.all (fun w => decide (numericShortKey w = b269.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline269 : (mixedCheck b269 || distinguishes numericPairs b269) = true := by
  rw [show mixedCheck b269 = true from (numericMixedCheck_eq b269).symm.trans (by decide +kernel : numericMixedCheck b269 = true), Bool.true_or]

private theorem pass269 : (mixedCheck b269 || distinguishes numericPairs b269 || distinguishes (singletonReturnSignature [32]) b269) = true := by
  rw [baseline269, Bool.true_or]

def b270 : Bucket := ([849, 295, 516], [[3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs270 : b270.2.all (fun w => decide (numericShortKey w = b270.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline270 : (mixedCheck b270 || distinguishes numericPairs b270) = true := by
  rw [show mixedCheck b270 = true from (numericMixedCheck_eq b270).symm.trans (by decide +kernel : numericMixedCheck b270 = true), Bool.true_or]

private theorem pass270 : (mixedCheck b270 || distinguishes numericPairs b270 || distinguishes (singletonReturnSignature [32]) b270) = true := by
  rw [baseline270, Bool.true_or]

def b271 : Bucket := ([850, 306, 506], [[9, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs271 : b271.2.all (fun w => decide (numericShortKey w = b271.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline271 : (mixedCheck b271 || distinguishes numericPairs b271) = true := by
  rw [show mixedCheck b271 = true from (numericMixedCheck_eq b271).symm.trans (by decide +kernel : numericMixedCheck b271 = true), Bool.true_or]

private theorem pass271 : (mixedCheck b271 || distinguishes numericPairs b271 || distinguishes (singletonReturnSignature [32]) b271) = true := by
  rw [baseline271, Bool.true_or]

def b272 : Bucket := ([854, 286, 530], [[3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs272 : b272.2.all (fun w => decide (numericShortKey w = b272.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline272 : (mixedCheck b272 || distinguishes numericPairs b272) = true := by
  rw [show mixedCheck b272 = true from (numericMixedCheck_eq b272).symm.trans (by decide +kernel : numericMixedCheck b272 = true), Bool.true_or]

private theorem pass272 : (mixedCheck b272 || distinguishes numericPairs b272 || distinguishes (singletonReturnSignature [32]) b272) = true := by
  rw [baseline272, Bool.true_or]

def b273 : Bucket := ([855, 249, 424], [[5, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs273 : b273.2.all (fun w => decide (numericShortKey w = b273.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline273 : (mixedCheck b273 || distinguishes numericPairs b273) = true := by
  rw [show mixedCheck b273 = true from (numericMixedCheck_eq b273).symm.trans (by decide +kernel : numericMixedCheck b273 = true), Bool.true_or]

private theorem pass273 : (mixedCheck b273 || distinguishes numericPairs b273 || distinguishes (singletonReturnSignature [32]) b273) = true := by
  rw [baseline273, Bool.true_or]

def b274 : Bucket := ([856, 343, 475], [[15, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs274 : b274.2.all (fun w => decide (numericShortKey w = b274.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline274 : (mixedCheck b274 || distinguishes numericPairs b274) = true := by
  rw [show mixedCheck b274 = true from (numericMixedCheck_eq b274).symm.trans (by decide +kernel : numericMixedCheck b274 = true), Bool.true_or]

private theorem pass274 : (mixedCheck b274 || distinguishes numericPairs b274 || distinguishes (singletonReturnSignature [32]) b274) = true := by
  rw [baseline274, Bool.true_or]

def b275 : Bucket := ([858, 292, 528], [[3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs275 : b275.2.all (fun w => decide (numericShortKey w = b275.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline275 : (mixedCheck b275 || distinguishes numericPairs b275) = true := by
  rw [show mixedCheck b275 = true from (numericMixedCheck_eq b275).symm.trans (by decide +kernel : numericMixedCheck b275 = true), Bool.true_or]

private theorem pass275 : (mixedCheck b275 || distinguishes numericPairs b275 || distinguishes (singletonReturnSignature [32]) b275) = true := by
  rw [baseline275, Bool.true_or]

def b276 : Bucket := ([861, 287, 536], [[3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs276 : b276.2.all (fun w => decide (numericShortKey w = b276.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline276 : (mixedCheck b276 || distinguishes numericPairs b276) = true := by
  rw [show mixedCheck b276 = true from (numericMixedCheck_eq b276).symm.trans (by decide +kernel : numericMixedCheck b276 = true), Bool.true_or]

private theorem pass276 : (mixedCheck b276 || distinguishes numericPairs b276 || distinguishes (singletonReturnSignature [32]) b276) = true := by
  rw [baseline276, Bool.true_or]

def b277 : Bucket := ([862, 343, 481], [[15, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs277 : b277.2.all (fun w => decide (numericShortKey w = b277.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline277 : (mixedCheck b277 || distinguishes numericPairs b277) = true := by
  rw [show mixedCheck b277 = true from (numericMixedCheck_eq b277).symm.trans (by decide +kernel : numericMixedCheck b277 = true), Bool.true_or]

private theorem pass277 : (mixedCheck b277 || distinguishes numericPairs b277 || distinguishes (singletonReturnSignature [32]) b277) = true := by
  rw [baseline277, Bool.true_or]

def b278 : Bucket := ([863, 295, 530], [[3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs278 : b278.2.all (fun w => decide (numericShortKey w = b278.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline278 : (mixedCheck b278 || distinguishes numericPairs b278) = true := by
  rw [show mixedCheck b278 = true from (numericMixedCheck_eq b278).symm.trans (by decide +kernel : numericMixedCheck b278 = true), Bool.true_or]

private theorem pass278 : (mixedCheck b278 || distinguishes numericPairs b278 || distinguishes (singletonReturnSignature [32]) b278) = true := by
  rw [baseline278, Bool.true_or]

def b279 : Bucket := ([867, 289, 540], [[8, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs279 : b279.2.all (fun w => decide (numericShortKey w = b279.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline279 : (mixedCheck b279 || distinguishes numericPairs b279) = true := by
  rw [show mixedCheck b279 = true from (numericMixedCheck_eq b279).symm.trans (by decide +kernel : numericMixedCheck b279 = true), Bool.true_or]

private theorem pass279 : (mixedCheck b279 || distinguishes numericPairs b279 || distinguishes (singletonReturnSignature [32]) b279) = true := by
  rw [baseline279, Bool.true_or]

def b280 : Bucket := ([871, 253, 433], [[6, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs280 : b280.2.all (fun w => decide (numericShortKey w = b280.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline280 : (mixedCheck b280 || distinguishes numericPairs b280) = true := by
  rw [show mixedCheck b280 = true from (numericMixedCheck_eq b280).symm.trans (by decide +kernel : numericMixedCheck b280 = true), Bool.true_or]

private theorem pass280 : (mixedCheck b280 || distinguishes numericPairs b280 || distinguishes (singletonReturnSignature [32]) b280) = true := by
  rw [baseline280, Bool.true_or]

def b281 : Bucket := ([872, 306, 528], [[10, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs281 : b281.2.all (fun w => decide (numericShortKey w = b281.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline281 : (mixedCheck b281 || distinguishes numericPairs b281) = true := by
  rw [show mixedCheck b281 = true from (numericMixedCheck_eq b281).symm.trans (by decide +kernel : numericMixedCheck b281 = true), Bool.true_or]

private theorem pass281 : (mixedCheck b281 || distinguishes numericPairs b281 || distinguishes (singletonReturnSignature [32]) b281) = true := by
  rw [baseline281, Bool.true_or]

def b282 : Bucket := ([872, 348, 486], [[16, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs282 : b282.2.all (fun w => decide (numericShortKey w = b282.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline282 : (mixedCheck b282 || distinguishes numericPairs b282) = true := by
  rw [show mixedCheck b282 = true from (numericMixedCheck_eq b282).symm.trans (by decide +kernel : numericMixedCheck b282 = true), Bool.true_or]

private theorem pass282 : (mixedCheck b282 || distinguishes numericPairs b282 || distinguishes (singletonReturnSignature [32]) b282) = true := by
  rw [baseline282, Bool.true_or]

def b283 : Bucket := ([873, 285, 550], [[7, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs283 : b283.2.all (fun w => decide (numericShortKey w = b283.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline283 : (mixedCheck b283 || distinguishes numericPairs b283) = true := by
  rw [show mixedCheck b283 = true from (numericMixedCheck_eq b283).symm.trans (by decide +kernel : numericMixedCheck b283 = true), Bool.true_or]

private theorem pass283 : (mixedCheck b283 || distinguishes numericPairs b283 || distinguishes (singletonReturnSignature [32]) b283) = true := by
  rw [baseline283, Bool.true_or]

def b284 : Bucket := ([875, 267, 447], [[4, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs284 : b284.2.all (fun w => decide (numericShortKey w = b284.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline284 : (mixedCheck b284 || distinguishes numericPairs b284) = true := by
  rw [show mixedCheck b284 = true from (numericMixedCheck_eq b284).symm.trans (by decide +kernel : numericMixedCheck b284 = true), Bool.true_or]

private theorem pass284 : (mixedCheck b284 || distinguishes numericPairs b284 || distinguishes (singletonReturnSignature [32]) b284) = true := by
  rw [baseline284, Bool.true_or]

def b285 : Bucket := ([875, 292, 545], [[3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs285 : b285.2.all (fun w => decide (numericShortKey w = b285.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline285 : (mixedCheck b285 || distinguishes numericPairs b285) = true := by
  rw [show mixedCheck b285 = true from (numericMixedCheck_eq b285).symm.trans (by decide +kernel : numericMixedCheck b285 = true), Bool.true_or]

private theorem pass285 : (mixedCheck b285 || distinguishes numericPairs b285 || distinguishes (singletonReturnSignature [32]) b285) = true := by
  rw [baseline285, Bool.true_or]

def b286 : Bucket := ([876, 273, 469], [[7, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs286 : b286.2.all (fun w => decide (numericShortKey w = b286.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline286 : (mixedCheck b286 || distinguishes numericPairs b286) = true := by
  rw [show mixedCheck b286 = true from (numericMixedCheck_eq b286).symm.trans (by decide +kernel : numericMixedCheck b286 = true), Bool.true_or]

private theorem pass286 : (mixedCheck b286 || distinguishes numericPairs b286 || distinguishes (singletonReturnSignature [32]) b286) = true := by
  rw [baseline286, Bool.true_or]

def b287 : Bucket := ([876, 292, 546], [[3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs287 : b287.2.all (fun w => decide (numericShortKey w = b287.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline287 : (mixedCheck b287 || distinguishes numericPairs b287) = true := by
  rw [show mixedCheck b287 = true from (numericMixedCheck_eq b287).symm.trans (by decide +kernel : numericMixedCheck b287 = true), Bool.true_or]

private theorem pass287 : (mixedCheck b287 || distinguishes numericPairs b287 || distinguishes (singletonReturnSignature [32]) b287) = true := by
  rw [baseline287, Bool.true_or]

def b288 : Bucket := ([876, 299, 539], [[3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs288 : b288.2.all (fun w => decide (numericShortKey w = b288.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline288 : (mixedCheck b288 || distinguishes numericPairs b288) = true := by
  rw [show mixedCheck b288 = true from (numericMixedCheck_eq b288).symm.trans (by decide +kernel : numericMixedCheck b288 = true), Bool.true_or]

private theorem pass288 : (mixedCheck b288 || distinguishes numericPairs b288 || distinguishes (singletonReturnSignature [32]) b288) = true := by
  rw [baseline288, Bool.true_or]

def b289 : Bucket := ([876, 348, 490], [[16, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs289 : b289.2.all (fun w => decide (numericShortKey w = b289.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline289 : (mixedCheck b289 || distinguishes numericPairs b289) = true := by
  rw [show mixedCheck b289 = true from (numericMixedCheck_eq b289).symm.trans (by decide +kernel : numericMixedCheck b289 = true), Bool.true_or]

private theorem pass289 : (mixedCheck b289 || distinguishes numericPairs b289 || distinguishes (singletonReturnSignature [32]) b289) = true := by
  rw [baseline289, Bool.true_or]

def b290 : Bucket := ([877, 271, 424], [[6, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs290 : b290.2.all (fun w => decide (numericShortKey w = b290.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline290 : (mixedCheck b290 || distinguishes numericPairs b290) = true := by
  rw [show mixedCheck b290 = true from (numericMixedCheck_eq b290).symm.trans (by decide +kernel : numericMixedCheck b290 = true), Bool.true_or]

private theorem pass290 : (mixedCheck b290 || distinguishes numericPairs b290 || distinguishes (singletonReturnSignature [32]) b290) = true := by
  rw [baseline290, Bool.true_or]

def b291 : Bucket := ([878, 295, 545], [[3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs291 : b291.2.all (fun w => decide (numericShortKey w = b291.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline291 : (mixedCheck b291 || distinguishes numericPairs b291) = true := by
  rw [show mixedCheck b291 = true from (numericMixedCheck_eq b291).symm.trans (by decide +kernel : numericMixedCheck b291 = true), Bool.true_or]

private theorem pass291 : (mixedCheck b291 || distinguishes numericPairs b291 || distinguishes (singletonReturnSignature [32]) b291) = true := by
  rw [baseline291, Bool.true_or]

def b292 : Bucket := ([879, 257, 479], [[4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs292 : b292.2.all (fun w => decide (numericShortKey w = b292.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline292 : (mixedCheck b292 || distinguishes numericPairs b292) = true := by
  rw [show mixedCheck b292 = true from (numericMixedCheck_eq b292).symm.trans (by decide +kernel : numericMixedCheck b292 = true), Bool.true_or]

private theorem pass292 : (mixedCheck b292 || distinguishes numericPairs b292 || distinguishes (singletonReturnSignature [32]) b292) = true := by
  rw [baseline292, Bool.true_or]

def b293 : Bucket := ([880, 266, 436], [[5, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs293 : b293.2.all (fun w => decide (numericShortKey w = b293.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline293 : (mixedCheck b293 || distinguishes numericPairs b293) = true := by
  rw [show mixedCheck b293 = true from (numericMixedCheck_eq b293).symm.trans (by decide +kernel : numericMixedCheck b293 = true), Bool.true_or]

private theorem pass293 : (mixedCheck b293 || distinguishes numericPairs b293 || distinguishes (singletonReturnSignature [32]) b293) = true := by
  rw [baseline293, Bool.true_or]

def b294 : Bucket := ([880, 274, 448], [[8, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs294 : b294.2.all (fun w => decide (numericShortKey w = b294.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline294 : (mixedCheck b294 || distinguishes numericPairs b294) = true := by
  rw [show mixedCheck b294 = true from (numericMixedCheck_eq b294).symm.trans (by decide +kernel : numericMixedCheck b294 = true), Bool.true_or]

private theorem pass294 : (mixedCheck b294 || distinguishes numericPairs b294 || distinguishes (singletonReturnSignature [32]) b294) = true := by
  rw [baseline294, Bool.true_or]

def b295 : Bucket := ([882, 260, 454], [[4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs295 : b295.2.all (fun w => decide (numericShortKey w = b295.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline295 : (mixedCheck b295 || distinguishes numericPairs b295) = true := by
  rw [show mixedCheck b295 = true from (numericMixedCheck_eq b295).symm.trans (by decide +kernel : numericMixedCheck b295 = true), Bool.true_or]

private theorem pass295 : (mixedCheck b295 || distinguishes numericPairs b295 || distinguishes (singletonReturnSignature [32]) b295) = true := by
  rw [baseline295, Bool.true_or]

def b296 : Bucket := ([882, 299, 545], [[3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs296 : b296.2.all (fun w => decide (numericShortKey w = b296.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline296 : (mixedCheck b296 || distinguishes numericPairs b296) = true := by
  rw [show mixedCheck b296 = true from (numericMixedCheck_eq b296).symm.trans (by decide +kernel : numericMixedCheck b296 = true), Bool.true_or]

private theorem pass296 : (mixedCheck b296 || distinguishes numericPairs b296 || distinguishes (singletonReturnSignature [32]) b296) = true := by
  rw [baseline296, Bool.true_or]

def b297 : Bucket := ([882, 351, 493], [[17, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs297 : b297.2.all (fun w => decide (numericShortKey w = b297.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline297 : (mixedCheck b297 || distinguishes numericPairs b297) = true := by
  rw [show mixedCheck b297 = true from (numericMixedCheck_eq b297).symm.trans (by decide +kernel : numericMixedCheck b297 = true), Bool.true_or]

private theorem pass297 : (mixedCheck b297 || distinguishes numericPairs b297 || distinguishes (singletonReturnSignature [32]) b297) = true := by
  rw [baseline297, Bool.true_or]

def b298 : Bucket := ([884, 351, 495], [[17, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs298 : b298.2.all (fun w => decide (numericShortKey w = b298.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline298 : (mixedCheck b298 || distinguishes numericPairs b298) = true := by
  rw [show mixedCheck b298 = true from (numericMixedCheck_eq b298).symm.trans (by decide +kernel : numericMixedCheck b298 = true), Bool.true_or]

private theorem pass298 : (mixedCheck b298 || distinguishes numericPairs b298 || distinguishes (singletonReturnSignature [32]) b298) = true := by
  rw [baseline298, Bool.true_or]

def b299 : Bucket := ([886, 269, 438], [[5, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs299 : b299.2.all (fun w => decide (numericShortKey w = b299.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline299 : (mixedCheck b299 || distinguishes numericPairs b299) = true := by
  rw [show mixedCheck b299 = true from (numericMixedCheck_eq b299).symm.trans (by decide +kernel : numericMixedCheck b299 = true), Bool.true_or]

private theorem pass299 : (mixedCheck b299 || distinguishes numericPairs b299 || distinguishes (singletonReturnSignature [32]) b299) = true := by
  rw [baseline299, Bool.true_or]

def b300 : Bucket := ([886, 288, 560], [[6, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs300 : b300.2.all (fun w => decide (numericShortKey w = b300.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline300 : (mixedCheck b300 || distinguishes numericPairs b300) = true := by
  rw [show mixedCheck b300 = true from (numericMixedCheck_eq b300).symm.trans (by decide +kernel : numericMixedCheck b300 = true), Bool.true_or]

private theorem pass300 : (mixedCheck b300 || distinguishes numericPairs b300 || distinguishes (singletonReturnSignature [32]) b300) = true := by
  rw [baseline300, Bool.true_or]

def b301 : Bucket := ([886, 320, 528], [[11, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs301 : b301.2.all (fun w => decide (numericShortKey w = b301.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline301 : (mixedCheck b301 || distinguishes numericPairs b301) = true := by
  rw [show mixedCheck b301 = true from (numericMixedCheck_eq b301).symm.trans (by decide +kernel : numericMixedCheck b301 = true), Bool.true_or]

private theorem pass301 : (mixedCheck b301 || distinguishes numericPairs b301 || distinguishes (singletonReturnSignature [32]) b301) = true := by
  rw [baseline301, Bool.true_or]

def b302 : Bucket := ([886, 352, 496], [[18, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [18, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs302 : b302.2.all (fun w => decide (numericShortKey w = b302.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline302 : (mixedCheck b302 || distinguishes numericPairs b302) = true := by
  rw [show mixedCheck b302 = true from (numericMixedCheck_eq b302).symm.trans (by decide +kernel : numericMixedCheck b302 = true), Bool.true_or]

private theorem pass302 : (mixedCheck b302 || distinguishes numericPairs b302 || distinguishes (singletonReturnSignature [32]) b302) = true := by
  rw [baseline302, Bool.true_or]

def b303 : Bucket := ([888, 297, 553], [[3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs303 : b303.2.all (fun w => decide (numericShortKey w = b303.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline303 : (mixedCheck b303 || distinguishes numericPairs b303) = true := by
  rw [show mixedCheck b303 = true from (numericMixedCheck_eq b303).symm.trans (by decide +kernel : numericMixedCheck b303 = true), Bool.true_or]

private theorem pass303 : (mixedCheck b303 || distinguishes numericPairs b303 || distinguishes (singletonReturnSignature [32]) b303) = true := by
  rw [baseline303, Bool.true_or]

def b304 : Bucket := ([889, 294, 557], [[3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs304 : b304.2.all (fun w => decide (numericShortKey w = b304.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline304 : (mixedCheck b304 || distinguishes numericPairs b304) = true := by
  rw [show mixedCheck b304 = true from (numericMixedCheck_eq b304).symm.trans (by decide +kernel : numericMixedCheck b304 = true), Bool.true_or]

private theorem pass304 : (mixedCheck b304 || distinguishes numericPairs b304 || distinguishes (singletonReturnSignature [32]) b304) = true := by
  rw [baseline304, Bool.true_or]

def b305 : Bucket := ([892, 286, 430], [[6, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs305 : b305.2.all (fun w => decide (numericShortKey w = b305.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline305 : (mixedCheck b305 || distinguishes numericPairs b305) = true := by
  rw [show mixedCheck b305 = true from (numericMixedCheck_eq b305).symm.trans (by decide +kernel : numericMixedCheck b305 = true), Bool.true_or]

private theorem pass305 : (mixedCheck b305 || distinguishes numericPairs b305 || distinguishes (singletonReturnSignature [32]) b305) = true := by
  rw [baseline305, Bool.true_or]

def b306 : Bucket := ([895, 285, 572], [[6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs306 : b306.2.all (fun w => decide (numericShortKey w = b306.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline306 : (mixedCheck b306 || distinguishes numericPairs b306) = true := by
  rw [show mixedCheck b306 = true from (numericMixedCheck_eq b306).symm.trans (by decide +kernel : numericMixedCheck b306 = true), Bool.true_or]

private theorem pass306 : (mixedCheck b306 || distinguishes numericPairs b306 || distinguishes (singletonReturnSignature [32]) b306) = true := by
  rw [baseline306, Bool.true_or]

def b307 : Bucket := ([896, 298, 560], [[3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs307 : b307.2.all (fun w => decide (numericShortKey w = b307.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline307 : (mixedCheck b307 || distinguishes numericPairs b307) = true := by
  rw [show mixedCheck b307 = true from (numericMixedCheck_eq b307).symm.trans (by decide +kernel : numericMixedCheck b307 = true), Bool.true_or]

private theorem pass307 : (mixedCheck b307 || distinguishes numericPairs b307 || distinguishes (singletonReturnSignature [32]) b307) = true := by
  rw [baseline307, Bool.true_or]

def b308 : Bucket := ([897, 261, 442], [[4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs308 : b308.2.all (fun w => decide (numericShortKey w = b308.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline308 : (mixedCheck b308 || distinguishes numericPairs b308) = true := by
  rw [show mixedCheck b308 = true from (numericMixedCheck_eq b308).symm.trans (by decide +kernel : numericMixedCheck b308 = true), Bool.true_or]

private theorem pass308 : (mixedCheck b308 || distinguishes numericPairs b308 || distinguishes (singletonReturnSignature [32]) b308) = true := by
  rw [baseline308, Bool.true_or]

def b309 : Bucket := ([907, 319, 550], [[9, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs309 : b309.2.all (fun w => decide (numericShortKey w = b309.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline309 : (mixedCheck b309 || distinguishes numericPairs b309) = true := by
  rw [show mixedCheck b309 = true from (numericMixedCheck_eq b309).symm.trans (by decide +kernel : numericMixedCheck b309 = true), Bool.true_or]

private theorem pass309 : (mixedCheck b309 || distinguishes numericPairs b309 || distinguishes (singletonReturnSignature [32]) b309) = true := by
  rw [baseline309, Bool.true_or]

def b310 : Bucket := ([910, 340, 532], [[9, 9, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs310 : b310.2.all (fun w => decide (numericShortKey w = b310.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline310 : (mixedCheck b310 || distinguishes numericPairs b310) = true := by
  rw [show mixedCheck b310 = true from (numericMixedCheck_eq b310).symm.trans (by decide +kernel : numericMixedCheck b310 = true), Bool.true_or]

private theorem pass310 : (mixedCheck b310 || distinguishes numericPairs b310 || distinguishes (singletonReturnSignature [32]) b310) = true := by
  rw [baseline310, Bool.true_or]

def b311 : Bucket := ([913, 265, 451], [[4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs311 : b311.2.all (fun w => decide (numericShortKey w = b311.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline311 : (mixedCheck b311 || distinguishes numericPairs b311) = true := by
  rw [show mixedCheck b311 = true from (numericMixedCheck_eq b311).symm.trans (by decide +kernel : numericMixedCheck b311 = true), Bool.true_or]

private theorem pass311 : (mixedCheck b311 || distinguishes numericPairs b311 || distinguishes (singletonReturnSignature [32]) b311) = true := by
  rw [baseline311, Bool.true_or]

def b312 : Bucket := ([915, 275, 497], [[4, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs312 : b312.2.all (fun w => decide (numericShortKey w = b312.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline312 : (mixedCheck b312 || distinguishes numericPairs b312) = true := by
  rw [show mixedCheck b312 = true from (numericMixedCheck_eq b312).symm.trans (by decide +kernel : numericMixedCheck b312 = true), Bool.true_or]

private theorem pass312 : (mixedCheck b312 || distinguishes numericPairs b312 || distinguishes (singletonReturnSignature [32]) b312) = true := by
  rw [baseline312, Bool.true_or]

def b313 : Bucket := ([918, 285, 595], [[7, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs313 : b313.2.all (fun w => decide (numericShortKey w = b313.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline313 : (mixedCheck b313 || distinguishes numericPairs b313) = true := by
  rw [show mixedCheck b313 = true from (numericMixedCheck_eq b313).symm.trans (by decide +kernel : numericMixedCheck b313 = true), Bool.true_or]

private theorem pass313 : (mixedCheck b313 || distinguishes numericPairs b313 || distinguishes (singletonReturnSignature [32]) b313) = true := by
  rw [baseline313, Bool.true_or]

def b314 : Bucket := ([921, 275, 475], [[4, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs314 : b314.2.all (fun w => decide (numericShortKey w = b314.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline314 : (mixedCheck b314 || distinguishes numericPairs b314) = true := by
  rw [show mixedCheck b314 = true from (numericMixedCheck_eq b314).symm.trans (by decide +kernel : numericMixedCheck b314 = true), Bool.true_or]

private theorem pass314 : (mixedCheck b314 || distinguishes numericPairs b314 || distinguishes (singletonReturnSignature [32]) b314) = true := by
  rw [baseline314, Bool.true_or]

def b315 : Bucket := ([925, 295, 592], [[6, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs315 : b315.2.all (fun w => decide (numericShortKey w = b315.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline315 : (mixedCheck b315 || distinguishes numericPairs b315) = true := by
  rw [show mixedCheck b315 = true from (numericMixedCheck_eq b315).symm.trans (by decide +kernel : numericMixedCheck b315 = true), Bool.true_or]

private theorem pass315 : (mixedCheck b315 || distinguishes numericPairs b315 || distinguishes (singletonReturnSignature [32]) b315) = true := by
  rw [baseline315, Bool.true_or]

def b316 : Bucket := ([925, 320, 567], [[11, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs316 : b316.2.all (fun w => decide (numericShortKey w = b316.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline316 : (mixedCheck b316 || distinguishes numericPairs b316) = true := by
  rw [show mixedCheck b316 = true from (numericMixedCheck_eq b316).symm.trans (by decide +kernel : numericMixedCheck b316 = true), Bool.true_or]

private theorem pass316 : (mixedCheck b316 || distinguishes numericPairs b316 || distinguishes (singletonReturnSignature [32]) b316) = true := by
  rw [baseline316, Bool.true_or]

def b317 : Bucket := ([926, 270, 480], [[4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs317 : b317.2.all (fun w => decide (numericShortKey w = b317.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline317 : (mixedCheck b317 || distinguishes numericPairs b317) = true := by
  rw [show mixedCheck b317 = true from (numericMixedCheck_eq b317).symm.trans (by decide +kernel : numericMixedCheck b317 = true), Bool.true_or]

private theorem pass317 : (mixedCheck b317 || distinguishes numericPairs b317 || distinguishes (singletonReturnSignature [32]) b317) = true := by
  rw [baseline317, Bool.true_or]

def b318 : Bucket := ([931, 293, 600], [[6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs318 : b318.2.all (fun w => decide (numericShortKey w = b318.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline318 : (mixedCheck b318 || distinguishes numericPairs b318) = true := by
  rw [show mixedCheck b318 = true from (numericMixedCheck_eq b318).symm.trans (by decide +kernel : numericMixedCheck b318 = true), Bool.true_or]

private theorem pass318 : (mixedCheck b318 || distinguishes numericPairs b318 || distinguishes (singletonReturnSignature [32]) b318) = true := by
  rw [baseline318, Bool.true_or]

def b319 : Bucket := ([931, 321, 572], [[10, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs319 : b319.2.all (fun w => decide (numericShortKey w = b319.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline319 : (mixedCheck b319 || distinguishes numericPairs b319) = true := by
  rw [show mixedCheck b319 = true from (numericMixedCheck_eq b319).symm.trans (by decide +kernel : numericMixedCheck b319 = true), Bool.true_or]

private theorem pass319 : (mixedCheck b319 || distinguishes numericPairs b319 || distinguishes (singletonReturnSignature [32]) b319) = true := by
  rw [baseline319, Bool.true_or]

def b320 : Bucket := ([934, 329, 567], [[9, 7, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs320 : b320.2.all (fun w => decide (numericShortKey w = b320.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline320 : (mixedCheck b320 || distinguishes numericPairs b320) = true := by
  rw [show mixedCheck b320 = true from (numericMixedCheck_eq b320).symm.trans (by decide +kernel : numericMixedCheck b320 = true), Bool.true_or]

private theorem pass320 : (mixedCheck b320 || distinguishes numericPairs b320 || distinguishes (singletonReturnSignature [32]) b320) = true := by
  rw [baseline320, Bool.true_or]

def b321 : Bucket := ([934, 336, 560], [[9, 8, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs321 : b321.2.all (fun w => decide (numericShortKey w = b321.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline321 : (mixedCheck b321 || distinguishes numericPairs b321) = true := by
  rw [show mixedCheck b321 = true from (numericMixedCheck_eq b321).symm.trans (by decide +kernel : numericMixedCheck b321 = true), Bool.true_or]

private theorem pass321 : (mixedCheck b321 || distinguishes numericPairs b321 || distinguishes (singletonReturnSignature [32]) b321) = true := by
  rw [baseline321, Bool.true_or]

def b322 : Bucket := ([935, 243, 444], [[4, 4, 4, 4, 4, 4, 4, 4, 4, 1]])

private theorem hs322 : b322.2.all (fun w => decide (numericShortKey w = b322.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline322 : (mixedCheck b322 || distinguishes numericPairs b322) = true := by
  rw [show mixedCheck b322 = true from (numericMixedCheck_eq b322).symm.trans (by decide +kernel : numericMixedCheck b322 = true), Bool.true_or]

private theorem pass322 : (mixedCheck b322 || distinguishes numericPairs b322 || distinguishes (singletonReturnSignature [32]) b322) = true := by
  rw [baseline322, Bool.true_or]

def b323 : Bucket := ([937, 332, 567], [[12, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs323 : b323.2.all (fun w => decide (numericShortKey w = b323.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline323 : (mixedCheck b323 || distinguishes numericPairs b323) = true := by
  rw [show mixedCheck b323 = true from (numericMixedCheck_eq b323).symm.trans (by decide +kernel : numericMixedCheck b323 = true), Bool.true_or]

private theorem pass323 : (mixedCheck b323 || distinguishes numericPairs b323 || distinguishes (singletonReturnSignature [32]) b323) = true := by
  rw [baseline323, Bool.true_or]

def b324 : Bucket := ([945, 280, 475], [[4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs324 : b324.2.all (fun w => decide (numericShortKey w = b324.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline324 : (mixedCheck b324 || distinguishes numericPairs b324) = true := by
  rw [show mixedCheck b324 = true from (numericMixedCheck_eq b324).symm.trans (by decide +kernel : numericMixedCheck b324 = true), Bool.true_or]

private theorem pass324 : (mixedCheck b324 || distinguishes numericPairs b324 || distinguishes (singletonReturnSignature [32]) b324) = true := by
  rw [baseline324, Bool.true_or]

def b325 : Bucket := ([946, 306, 602], [[9, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs325 : b325.2.all (fun w => decide (numericShortKey w = b325.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline325 : (mixedCheck b325 || distinguishes numericPairs b325) = true := by
  rw [show mixedCheck b325 = true from (numericMixedCheck_eq b325).symm.trans (by decide +kernel : numericMixedCheck b325 = true), Bool.true_or]

private theorem pass325 : (mixedCheck b325 || distinguishes numericPairs b325 || distinguishes (singletonReturnSignature [32]) b325) = true := by
  rw [baseline325, Bool.true_or]

def b326 : Bucket := ([949, 299, 612], [[6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs326 : b326.2.all (fun w => decide (numericShortKey w = b326.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline326 : (mixedCheck b326 || distinguishes numericPairs b326) = true := by
  rw [show mixedCheck b326 = true from (numericMixedCheck_eq b326).symm.trans (by decide +kernel : numericMixedCheck b326 = true), Bool.true_or]

private theorem pass326 : (mixedCheck b326 || distinguishes numericPairs b326 || distinguishes (singletonReturnSignature [32]) b326) = true := by
  rw [baseline326, Bool.true_or]

def b327 : Bucket := ([950, 272, 472], [[6, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs327 : b327.2.all (fun w => decide (numericShortKey w = b327.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline327 : (mixedCheck b327 || distinguishes numericPairs b327) = true := by
  rw [show mixedCheck b327 = true from (numericMixedCheck_eq b327).symm.trans (by decide +kernel : numericMixedCheck b327 = true), Bool.true_or]

private theorem pass327 : (mixedCheck b327 || distinguishes numericPairs b327 || distinguishes (singletonReturnSignature [32]) b327) = true := by
  rw [baseline327, Bool.true_or]

def b328 : Bucket := ([950, 297, 615], [[7, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs328 : b328.2.all (fun w => decide (numericShortKey w = b328.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline328 : (mixedCheck b328 || distinguishes numericPairs b328) = true := by
  rw [show mixedCheck b328 = true from (numericMixedCheck_eq b328).symm.trans (by decide +kernel : numericMixedCheck b328 = true), Bool.true_or]

private theorem pass328 : (mixedCheck b328 || distinguishes numericPairs b328 || distinguishes (singletonReturnSignature [32]) b328) = true := by
  rw [baseline328, Bool.true_or]

def b329 : Bucket := ([952, 280, 494], [[4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs329 : b329.2.all (fun w => decide (numericShortKey w = b329.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline329 : (mixedCheck b329 || distinguishes numericPairs b329) = true := by
  rw [show mixedCheck b329 = true from (numericMixedCheck_eq b329).symm.trans (by decide +kernel : numericMixedCheck b329 = true), Bool.true_or]

private theorem pass329 : (mixedCheck b329 || distinguishes numericPairs b329 || distinguishes (singletonReturnSignature [32]) b329) = true := by
  rw [baseline329, Bool.true_or]

def b330 : Bucket := ([952, 298, 616], [[6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs330 : b330.2.all (fun w => decide (numericShortKey w = b330.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline330 : (mixedCheck b330 || distinguishes numericPairs b330) = true := by
  rw [show mixedCheck b330 = true from (numericMixedCheck_eq b330).symm.trans (by decide +kernel : numericMixedCheck b330 = true), Bool.true_or]

private theorem pass330 : (mixedCheck b330 || distinguishes numericPairs b330 || distinguishes (singletonReturnSignature [32]) b330) = true := by
  rw [baseline330, Bool.true_or]

def b331 : Bucket := ([955, 271, 529], [[4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs331 : b331.2.all (fun w => decide (numericShortKey w = b331.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline331 : (mixedCheck b331 || distinguishes numericPairs b331) = true := by
  rw [show mixedCheck b331 = true from (numericMixedCheck_eq b331).symm.trans (by decide +kernel : numericMixedCheck b331 = true), Bool.true_or]

private theorem pass331 : (mixedCheck b331 || distinguishes numericPairs b331 || distinguishes (singletonReturnSignature [32]) b331) = true := by
  rw [baseline331, Bool.true_or]

def b332 : Bucket := ([955, 274, 475], [[7, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs332 : b332.2.all (fun w => decide (numericShortKey w = b332.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline332 : (mixedCheck b332 || distinguishes numericPairs b332) = true := by
  rw [show mixedCheck b332 = true from (numericMixedCheck_eq b332).symm.trans (by decide +kernel : numericMixedCheck b332 = true), Bool.true_or]

private theorem pass332 : (mixedCheck b332 || distinguishes numericPairs b332 || distinguishes (singletonReturnSignature [32]) b332) = true := by
  rw [baseline332, Bool.true_or]

def b333 : Bucket := ([955, 277, 497], [[4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs333 : b333.2.all (fun w => decide (numericShortKey w = b333.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline333 : (mixedCheck b333 || distinguishes numericPairs b333) = true := by
  rw [show mixedCheck b333 = true from (numericMixedCheck_eq b333).symm.trans (by decide +kernel : numericMixedCheck b333 = true), Bool.true_or]

private theorem pass333 : (mixedCheck b333 || distinguishes numericPairs b333 || distinguishes (singletonReturnSignature [32]) b333) = true := by
  rw [baseline333, Bool.true_or]

def b334 : Bucket := ([958, 300, 620], [[6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs334 : b334.2.all (fun w => decide (numericShortKey w = b334.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline334 : (mixedCheck b334 || distinguishes numericPairs b334) = true := by
  rw [show mixedCheck b334 = true from (numericMixedCheck_eq b334).symm.trans (by decide +kernel : numericMixedCheck b334 = true), Bool.true_or]

private theorem pass334 : (mixedCheck b334 || distinguishes numericPairs b334 || distinguishes (singletonReturnSignature [32]) b334) = true := by
  rw [baseline334, Bool.true_or]

def b335 : Bucket := ([962, 294, 630], [[8, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs335 : b335.2.all (fun w => decide (numericShortKey w = b335.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline335 : (mixedCheck b335 || distinguishes numericPairs b335) = true := by
  rw [show mixedCheck b335 = true from (numericMixedCheck_eq b335).symm.trans (by decide +kernel : numericMixedCheck b335 = true), Bool.true_or]

private theorem pass335 : (mixedCheck b335 || distinguishes numericPairs b335 || distinguishes (singletonReturnSignature [32]) b335) = true := by
  rw [baseline335, Bool.true_or]

def b336 : Bucket := ([968, 282, 504], [[4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs336 : b336.2.all (fun w => decide (numericShortKey w = b336.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline336 : (mixedCheck b336 || distinguishes numericPairs b336) = true := by
  rw [show mixedCheck b336 = true from (numericMixedCheck_eq b336).symm.trans (by decide +kernel : numericMixedCheck b336 = true), Bool.true_or]

private theorem pass336 : (mixedCheck b336 || distinguishes numericPairs b336 || distinguishes (singletonReturnSignature [32]) b336) = true := by
  rw [baseline336, Bool.true_or]

def b337 : Bucket := ([969, 281, 505], [[4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs337 : b337.2.all (fun w => decide (numericShortKey w = b337.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline337 : (mixedCheck b337 || distinguishes numericPairs b337) = true := by
  rw [show mixedCheck b337 = true from (numericMixedCheck_eq b337).symm.trans (by decide +kernel : numericMixedCheck b337 = true), Bool.true_or]

private theorem pass337 : (mixedCheck b337 || distinguishes numericPairs b337 || distinguishes (singletonReturnSignature [32]) b337) = true := by
  rw [baseline337, Bool.true_or]

def b338 : Bucket := ([970, 292, 502], [[9, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs338 : b338.2.all (fun w => decide (numericShortKey w = b338.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline338 : (mixedCheck b338 || distinguishes numericPairs b338) = true := by
  rw [show mixedCheck b338 = true from (numericMixedCheck_eq b338).symm.trans (by decide +kernel : numericMixedCheck b338 = true), Bool.true_or]

private theorem pass338 : (mixedCheck b338 || distinguishes numericPairs b338 || distinguishes (singletonReturnSignature [32]) b338) = true := by
  rw [baseline338, Bool.true_or]

def b339 : Bucket := ([970, 332, 600], [[12, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs339 : b339.2.all (fun w => decide (numericShortKey w = b339.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline339 : (mixedCheck b339 || distinguishes numericPairs b339) = true := by
  rw [show mixedCheck b339 = true from (numericMixedCheck_eq b339).symm.trans (by decide +kernel : numericMixedCheck b339 = true), Bool.true_or]

private theorem pass339 : (mixedCheck b339 || distinguishes numericPairs b339 || distinguishes (singletonReturnSignature [32]) b339) = true := by
  rw [baseline339, Bool.true_or]

def b340 : Bucket := ([971, 303, 630], [[8, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs340 : b340.2.all (fun w => decide (numericShortKey w = b340.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline340 : (mixedCheck b340 || distinguishes numericPairs b340) = true := by
  rw [show mixedCheck b340 = true from (numericMixedCheck_eq b340).symm.trans (by decide +kernel : numericMixedCheck b340 = true), Bool.true_or]

private theorem pass340 : (mixedCheck b340 || distinguishes numericPairs b340 || distinguishes (singletonReturnSignature [32]) b340) = true := by
  rw [baseline340, Bool.true_or]

def b341 : Bucket := ([976, 265, 493], [[5, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs341 : b341.2.all (fun w => decide (numericShortKey w = b341.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline341 : (mixedCheck b341 || distinguishes numericPairs b341) = true := by
  rw [show mixedCheck b341 = true from (numericMixedCheck_eq b341).symm.trans (by decide +kernel : numericMixedCheck b341 = true), Bool.true_or]

private theorem pass341 : (mixedCheck b341 || distinguishes numericPairs b341 || distinguishes (singletonReturnSignature [32]) b341) = true := by
  rw [baseline341, Bool.true_or]

def b342 : Bucket := ([976, 301, 637], [[9, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs342 : b342.2.all (fun w => decide (numericShortKey w = b342.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline342 : (mixedCheck b342 || distinguishes numericPairs b342) = true := by
  rw [show mixedCheck b342 = true from (numericMixedCheck_eq b342).symm.trans (by decide +kernel : numericMixedCheck b342 = true), Bool.true_or]

private theorem pass342 : (mixedCheck b342 || distinguishes numericPairs b342 || distinguishes (singletonReturnSignature [32]) b342) = true := by
  rw [baseline342, Bool.true_or]

def b343 : Bucket := ([980, 342, 600], [[13, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs343 : b343.2.all (fun w => decide (numericShortKey w = b343.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline343 : (mixedCheck b343 || distinguishes numericPairs b343) = true := by
  rw [show mixedCheck b343 = true from (numericMixedCheck_eq b343).symm.trans (by decide +kernel : numericMixedCheck b343 = true), Bool.true_or]

private theorem pass343 : (mixedCheck b343 || distinguishes numericPairs b343 || distinguishes (singletonReturnSignature [32]) b343) = true := by
  rw [baseline343, Bool.true_or]

def b344 : Bucket := ([982, 256, 492], [[4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs344 : b344.2.all (fun w => decide (numericShortKey w = b344.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline344 : (mixedCheck b344 || distinguishes numericPairs b344) = true := by
  rw [show mixedCheck b344 = true from (numericMixedCheck_eq b344).symm.trans (by decide +kernel : numericMixedCheck b344 = true), Bool.true_or]

private theorem pass344 : (mixedCheck b344 || distinguishes numericPairs b344 || distinguishes (singletonReturnSignature [32]) b344) = true := by
  rw [baseline344, Bool.true_or]

def b345 : Bucket := ([983, 285, 543], [[4, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs345 : b345.2.all (fun w => decide (numericShortKey w = b345.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline345 : (mixedCheck b345 || distinguishes numericPairs b345) = true := by
  rw [show mixedCheck b345 = true from (numericMixedCheck_eq b345).symm.trans (by decide +kernel : numericMixedCheck b345 = true), Bool.true_or]

private theorem pass345 : (mixedCheck b345 || distinguishes numericPairs b345 || distinguishes (singletonReturnSignature [32]) b345) = true := by
  rw [baseline345, Bool.true_or]

def b346 : Bucket := ([984, 254, 472], [[4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 1]])

private theorem hs346 : b346.2.all (fun w => decide (numericShortKey w = b346.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline346 : (mixedCheck b346 || distinguishes numericPairs b346) = true := by
  rw [show mixedCheck b346 = true from (numericMixedCheck_eq b346).symm.trans (by decide +kernel : numericMixedCheck b346 = true), Bool.true_or]

private theorem pass346 : (mixedCheck b346 || distinguishes numericPairs b346 || distinguishes (singletonReturnSignature [32]) b346) = true := by
  rw [baseline346, Bool.true_or]

def b347 : Bucket := ([985, 287, 499], [[6, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs347 : b347.2.all (fun w => decide (numericShortKey w = b347.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline347 : (mixedCheck b347 || distinguishes numericPairs b347) = true := by
  rw [show mixedCheck b347 = true from (numericMixedCheck_eq b347).symm.trans (by decide +kernel : numericMixedCheck b347 = true), Bool.true_or]

private theorem pass347 : (mixedCheck b347 || distinguishes numericPairs b347 || distinguishes (singletonReturnSignature [32]) b347) = true := by
  rw [baseline347, Bool.true_or]

def b348 : Bucket := ([985, 297, 650], [[7, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs348 : b348.2.all (fun w => decide (numericShortKey w = b348.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline348 : (mixedCheck b348 || distinguishes numericPairs b348) = true := by
  rw [show mixedCheck b348 = true from (numericMixedCheck_eq b348).symm.trans (by decide +kernel : numericMixedCheck b348 = true), Bool.true_or]

private theorem pass348 : (mixedCheck b348 || distinguishes numericPairs b348 || distinguishes (singletonReturnSignature [32]) b348) = true := by
  rw [baseline348, Bool.true_or]

def b349 : Bucket := ([986, 261, 477], [[4, 4, 4, 4, 4, 4, 4, 3, 3, 3]])

private theorem hs349 : b349.2.all (fun w => decide (numericShortKey w = b349.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline349 : (mixedCheck b349 || distinguishes numericPairs b349) = true := by
  rw [show mixedCheck b349 = true from (numericMixedCheck_eq b349).symm.trans (by decide +kernel : numericMixedCheck b349 = true), Bool.true_or]

private theorem pass349 : (mixedCheck b349 || distinguishes numericPairs b349 || distinguishes (singletonReturnSignature [32]) b349) = true := by
  rw [baseline349, Bool.true_or]

def b350 : Bucket := ([987, 259, 480], [[4, 4, 4, 4, 4, 4, 4, 4, 3, 2]])

private theorem hs350 : b350.2.all (fun w => decide (numericShortKey w = b350.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline350 : (mixedCheck b350 || distinguishes numericPairs b350) = true := by
  rw [show mixedCheck b350 = true from (numericMixedCheck_eq b350).symm.trans (by decide +kernel : numericMixedCheck b350 = true), Bool.true_or]

private theorem pass350 : (mixedCheck b350 || distinguishes numericPairs b350 || distinguishes (singletonReturnSignature [32]) b350) = true := by
  rw [baseline350, Bool.true_or]

def b351 : Bucket := ([990, 292, 545], [[8, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs351 : b351.2.all (fun w => decide (numericShortKey w = b351.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline351 : (mixedCheck b351 || distinguishes numericPairs b351) = true := by
  rw [show mixedCheck b351 = true from (numericMixedCheck_eq b351).symm.trans (by decide +kernel : numericMixedCheck b351 = true), Bool.true_or]

private theorem pass351 : (mixedCheck b351 || distinguishes numericPairs b351 || distinguishes (singletonReturnSignature [32]) b351) = true := by
  rw [baseline351, Bool.true_or]

def b352 : Bucket := ([992, 276, 488], [[4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs352 : b352.2.all (fun w => decide (numericShortKey w = b352.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline352 : (mixedCheck b352 || distinguishes numericPairs b352) = true := by
  rw [show mixedCheck b352 = true from (numericMixedCheck_eq b352).symm.trans (by decide +kernel : numericMixedCheck b352 = true), Bool.true_or]

private theorem pass352 : (mixedCheck b352 || distinguishes numericPairs b352 || distinguishes (singletonReturnSignature [32]) b352) = true := by
  rw [baseline352, Bool.true_or]

def b353 : Bucket := ([995, 261, 477], [[4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2]])

private theorem hs353 : b353.2.all (fun w => decide (numericShortKey w = b353.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline353 : (mixedCheck b353 || distinguishes numericPairs b353) = true := by
  rw [show mixedCheck b353 = true from (numericMixedCheck_eq b353).symm.trans (by decide +kernel : numericMixedCheck b353 = true), Bool.true_or]

private theorem pass353 : (mixedCheck b353 || distinguishes numericPairs b353 || distinguishes (singletonReturnSignature [32]) b353) = true := by
  rw [baseline353, Bool.true_or]

def b354 : Bucket := ([1000, 274, 501], [[4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs354 : b354.2.all (fun w => decide (numericShortKey w = b354.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline354 : (mixedCheck b354 || distinguishes numericPairs b354) = true := by
  rw [show mixedCheck b354 = true from (numericMixedCheck_eq b354).symm.trans (by decide +kernel : numericMixedCheck b354 = true), Bool.true_or]

private theorem pass354 : (mixedCheck b354 || distinguishes numericPairs b354 || distinguishes (singletonReturnSignature [32]) b354) = true := by
  rw [baseline354, Bool.true_or]

def b355 : Bucket := ([1001, 333, 630], [[10, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs355 : b355.2.all (fun w => decide (numericShortKey w = b355.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline355 : (mixedCheck b355 || distinguishes numericPairs b355) = true := by
  rw [show mixedCheck b355 = true from (numericMixedCheck_eq b355).symm.trans (by decide +kernel : numericMixedCheck b355 = true), Bool.true_or]

private theorem pass355 : (mixedCheck b355 || distinguishes numericPairs b355 || distinguishes (singletonReturnSignature [32]) b355) = true := by
  rw [baseline355, Bool.true_or]

def b356 : Bucket := ([1001, 351, 612], [[10, 10, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs356 : b356.2.all (fun w => decide (numericShortKey w = b356.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline356 : (mixedCheck b356 || distinguishes numericPairs b356) = true := by
  rw [show mixedCheck b356 = true from (numericMixedCheck_eq b356).symm.trans (by decide +kernel : numericMixedCheck b356 = true), Bool.true_or]

private theorem pass356 : (mixedCheck b356 || distinguishes numericPairs b356 || distinguishes (singletonReturnSignature [32]) b356) = true := by
  rw [baseline356, Bool.true_or]

def b357 : Bucket := ([1002, 334, 630], [[11, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs357 : b357.2.all (fun w => decide (numericShortKey w = b357.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline357 : (mixedCheck b357 || distinguishes numericPairs b357) = true := by
  rw [show mixedCheck b357 = true from (numericMixedCheck_eq b357).symm.trans (by decide +kernel : numericMixedCheck b357 = true), Bool.true_or]

private theorem pass357 : (mixedCheck b357 || distinguishes numericPairs b357 || distinguishes (singletonReturnSignature [32]) b357) = true := by
  rw [baseline357, Bool.true_or]

def b358 : Bucket := ([1007, 342, 627], [[13, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs358 : b358.2.all (fun w => decide (numericShortKey w = b358.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline358 : (mixedCheck b358 || distinguishes numericPairs b358) = true := by
  rw [show mixedCheck b358 = true from (numericMixedCheck_eq b358).symm.trans (by decide +kernel : numericMixedCheck b358 = true), Bool.true_or]

private theorem pass358 : (mixedCheck b358 || distinguishes numericPairs b358 || distinguishes (singletonReturnSignature [32]) b358) = true := by
  rw [baseline358, Bool.true_or]

def b359 : Bucket := ([1009, 306, 665], [[7, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs359 : b359.2.all (fun w => decide (numericShortKey w = b359.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline359 : (mixedCheck b359 || distinguishes numericPairs b359) = true := by
  rw [show mixedCheck b359 = true from (numericMixedCheck_eq b359).symm.trans (by decide +kernel : numericMixedCheck b359 = true), Bool.true_or]

private theorem pass359 : (mixedCheck b359 || distinguishes numericPairs b359 || distinguishes (singletonReturnSignature [32]) b359) = true := by
  rw [baseline359, Bool.true_or]

def b360 : Bucket := ([1011, 280, 499], [[4, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs360 : b360.2.all (fun w => decide (numericShortKey w = b360.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline360 : (mixedCheck b360 || distinguishes numericPairs b360) = true := by
  rw [show mixedCheck b360 = true from (numericMixedCheck_eq b360).symm.trans (by decide +kernel : numericMixedCheck b360 = true), Bool.true_or]

private theorem pass360 : (mixedCheck b360 || distinguishes numericPairs b360 || distinguishes (singletonReturnSignature [32]) b360) = true := by
  rw [baseline360, Bool.true_or]

def b361 : Bucket := ([1013, 282, 567], [[4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs361 : b361.2.all (fun w => decide (numericShortKey w = b361.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline361 : (mixedCheck b361 || distinguishes numericPairs b361) = true := by
  rw [show mixedCheck b361 = true from (numericMixedCheck_eq b361).symm.trans (by decide +kernel : numericMixedCheck b361 = true), Bool.true_or]

private theorem pass361 : (mixedCheck b361 || distinguishes numericPairs b361 || distinguishes (singletonReturnSignature [32]) b361) = true := by
  rw [baseline361, Bool.true_or]

def b362 : Bucket := ([1015, 274, 515], [[7, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs362 : b362.2.all (fun w => decide (numericShortKey w = b362.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline362 : (mixedCheck b362 || distinguishes numericPairs b362) = true := by
  rw [show mixedCheck b362 = true from (numericMixedCheck_eq b362).symm.trans (by decide +kernel : numericMixedCheck b362 = true), Bool.true_or]

private theorem pass362 : (mixedCheck b362 || distinguishes numericPairs b362 || distinguishes (singletonReturnSignature [32]) b362) = true := by
  rw [baseline362, Bool.true_or]

def b363 : Bucket := ([1015, 321, 656], [[10, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs363 : b363.2.all (fun w => decide (numericShortKey w = b363.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline363 : (mixedCheck b363 || distinguishes numericPairs b363) = true := by
  rw [show mixedCheck b363 = true from (numericMixedCheck_eq b363).symm.trans (by decide +kernel : numericMixedCheck b363 = true), Bool.true_or]

private theorem pass363 : (mixedCheck b363 || distinguishes numericPairs b363 || distinguishes (singletonReturnSignature [32]) b363) = true := by
  rw [baseline363, Bool.true_or]

def b364 : Bucket := ([1015, 350, 627], [[14, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs364 : b364.2.all (fun w => decide (numericShortKey w = b364.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline364 : (mixedCheck b364 || distinguishes numericPairs b364) = true := by
  rw [show mixedCheck b364 = true from (numericMixedCheck_eq b364).symm.trans (by decide +kernel : numericMixedCheck b364 = true), Bool.true_or]

private theorem pass364 : (mixedCheck b364 || distinguishes numericPairs b364 || distinguishes (singletonReturnSignature [32]) b364) = true := by
  rw [baseline364, Bool.true_or]

def b365 : Bucket := ([1018, 269, 504], [[5, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs365 : b365.2.all (fun w => decide (numericShortKey w = b365.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline365 : (mixedCheck b365 || distinguishes numericPairs b365) = true := by
  rw [show mixedCheck b365 = true from (numericMixedCheck_eq b365).symm.trans (by decide +kernel : numericMixedCheck b365 = true), Bool.true_or]

private theorem pass365 : (mixedCheck b365 || distinguishes numericPairs b365 || distinguishes (singletonReturnSignature [32]) b365) = true := by
  rw [baseline365, Bool.true_or]

def b366 : Bucket := ([1022, 294, 500], [[4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs366 : b366.2.all (fun w => decide (numericShortKey w = b366.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline366 : (mixedCheck b366 || distinguishes numericPairs b366) = true := by
  rw [show mixedCheck b366 = true from (numericMixedCheck_eq b366).symm.trans (by decide +kernel : numericMixedCheck b366 = true), Bool.true_or]

private theorem pass366 : (mixedCheck b366 || distinguishes numericPairs b366 || distinguishes (singletonReturnSignature [32]) b366) = true := by
  rw [baseline366, Bool.true_or]

def b367 : Bucket := ([1031, 260, 523], [[5, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs367 : b367.2.all (fun w => decide (numericShortKey w = b367.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline367 : (mixedCheck b367 || distinguishes numericPairs b367) = true := by
  rw [show mixedCheck b367 = true from (numericMixedCheck_eq b367).symm.trans (by decide +kernel : numericMixedCheck b367 = true), Bool.true_or]

private theorem pass367 : (mixedCheck b367 || distinguishes numericPairs b367 || distinguishes (singletonReturnSignature [32]) b367) = true := by
  rw [baseline367, Bool.true_or]

def b368 : Bucket := ([1031, 287, 506], [[4, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs368 : b368.2.all (fun w => decide (numericShortKey w = b368.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline368 : (mixedCheck b368 || distinguishes numericPairs b368) = true := by
  rw [show mixedCheck b368 = true from (numericMixedCheck_eq b368).symm.trans (by decide +kernel : numericMixedCheck b368 = true), Bool.true_or]

private theorem pass368 : (mixedCheck b368 || distinguishes numericPairs b368 || distinguishes (singletonReturnSignature [32]) b368) = true := by
  rw [baseline368, Bool.true_or]

def b369 : Bucket := ([1031, 291, 517], [[4, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs369 : b369.2.all (fun w => decide (numericShortKey w = b369.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline369 : (mixedCheck b369 || distinguishes numericPairs b369) = true := by
  rw [show mixedCheck b369 = true from (numericMixedCheck_eq b369).symm.trans (by decide +kernel : numericMixedCheck b369 = true), Bool.true_or]

private theorem pass369 : (mixedCheck b369 || distinguishes numericPairs b369 || distinguishes (singletonReturnSignature [32]) b369) = true := by
  rw [baseline369, Bool.true_or]

def b370 : Bucket := ([1033, 292, 577], [[4, 4, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs370 : b370.2.all (fun w => decide (numericShortKey w = b370.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline370 : (mixedCheck b370 || distinguishes numericPairs b370) = true := by
  rw [show mixedCheck b370 = true from (numericMixedCheck_eq b370).symm.trans (by decide +kernel : numericMixedCheck b370 = true), Bool.true_or]

private theorem pass370 : (mixedCheck b370 || distinguishes numericPairs b370 || distinguishes (singletonReturnSignature [32]) b370) = true := by
  rw [baseline370, Bool.true_or]

def b371 : Bucket := ([1034, 272, 514], [[6, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs371 : b371.2.all (fun w => decide (numericShortKey w = b371.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline371 : (mixedCheck b371 || distinguishes numericPairs b371) = true := by
  rw [show mixedCheck b371 = true from (numericMixedCheck_eq b371).symm.trans (by decide +kernel : numericMixedCheck b371 = true), Bool.true_or]

private theorem pass371 : (mixedCheck b371 || distinguishes numericPairs b371 || distinguishes (singletonReturnSignature [32]) b371) = true := by
  rw [baseline371, Bool.true_or]

def b372 : Bucket := ([1034, 306, 690], [[7, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs372 : b372.2.all (fun w => decide (numericShortKey w = b372.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline372 : (mixedCheck b372 || distinguishes numericPairs b372) = true := by
  rw [show mixedCheck b372 = true from (numericMixedCheck_eq b372).symm.trans (by decide +kernel : numericMixedCheck b372 = true), Bool.true_or]

private theorem pass372 : (mixedCheck b372 || distinguishes numericPairs b372 || distinguishes (singletonReturnSignature [32]) b372) = true := by
  rw [baseline372, Bool.true_or]

def b373 : Bucket := ([1036, 350, 648], [[14, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs373 : b373.2.all (fun w => decide (numericShortKey w = b373.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline373 : (mixedCheck b373 || distinguishes numericPairs b373) = true := by
  rw [show mixedCheck b373 = true from (numericMixedCheck_eq b373).symm.trans (by decide +kernel : numericMixedCheck b373 = true), Bool.true_or]

private theorem pass373 : (mixedCheck b373 || distinguishes numericPairs b373 || distinguishes (singletonReturnSignature [32]) b373) = true := by
  rw [baseline373, Bool.true_or]

def b374 : Bucket := ([1037, 351, 648], [[10, 9, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs374 : b374.2.all (fun w => decide (numericShortKey w = b374.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline374 : (mixedCheck b374 || distinguishes numericPairs b374) = true := by
  rw [show mixedCheck b374 = true from (numericMixedCheck_eq b374).symm.trans (by decide +kernel : numericMixedCheck b374 = true), Bool.true_or]

private theorem pass374 : (mixedCheck b374 || distinguishes numericPairs b374 || distinguishes (singletonReturnSignature [32]) b374) = true := by
  rw [baseline374, Bool.true_or]

def b375 : Bucket := ([1038, 268, 504], [[5, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs375 : b375.2.all (fun w => decide (numericShortKey w = b375.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline375 : (mixedCheck b375 || distinguishes numericPairs b375) = true := by
  rw [show mixedCheck b375 = true from (numericMixedCheck_eq b375).symm.trans (by decide +kernel : numericMixedCheck b375 = true), Bool.true_or]

private theorem pass375 : (mixedCheck b375 || distinguishes numericPairs b375 || distinguishes (singletonReturnSignature [32]) b375) = true := by
  rw [baseline375, Bool.true_or]

def b376 : Bucket := ([1040, 342, 660], [[10, 7, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs376 : b376.2.all (fun w => decide (numericShortKey w = b376.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline376 : (mixedCheck b376 || distinguishes numericPairs b376) = true := by
  rw [show mixedCheck b376 = true from (numericMixedCheck_eq b376).symm.trans (by decide +kernel : numericMixedCheck b376 = true), Bool.true_or]

private theorem pass376 : (mixedCheck b376 || distinguishes numericPairs b376 || distinguishes (singletonReturnSignature [32]) b376) = true := by
  rw [baseline376, Bool.true_or]

def b377 : Bucket := ([1042, 356, 648], [[15, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs377 : b377.2.all (fun w => decide (numericShortKey w = b377.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline377 : (mixedCheck b377 || distinguishes numericPairs b377) = true := by
  rw [show mixedCheck b377 = true from (numericMixedCheck_eq b377).symm.trans (by decide +kernel : numericMixedCheck b377 = true), Bool.true_or]

private theorem pass377 : (mixedCheck b377 || distinguishes numericPairs b377 || distinguishes (singletonReturnSignature [32]) b377) = true := by
  rw [baseline377, Bool.true_or]

def b378 : Bucket := ([1045, 271, 529], [[6, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs378 : b378.2.all (fun w => decide (numericShortKey w = b378.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline378 : (mixedCheck b378 || distinguishes numericPairs b378) = true := by
  rw [show mixedCheck b378 = true from (numericMixedCheck_eq b378).symm.trans (by decide +kernel : numericMixedCheck b378 = true), Bool.true_or]

private theorem pass378 : (mixedCheck b378 || distinguishes numericPairs b378 || distinguishes (singletonReturnSignature [32]) b378) = true := by
  rw [baseline378, Bool.true_or]

def b379 : Bucket := ([1047, 307, 702], [[8, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs379 : b379.2.all (fun w => decide (numericShortKey w = b379.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline379 : (mixedCheck b379 || distinguishes numericPairs b379) = true := by
  rw [show mixedCheck b379 = true from (numericMixedCheck_eq b379).symm.trans (by decide +kernel : numericMixedCheck b379 = true), Bool.true_or]

private theorem pass379 : (mixedCheck b379 || distinguishes numericPairs b379 || distinguishes (singletonReturnSignature [32]) b379) = true := by
  rw [baseline379, Bool.true_or]

def b380 : Bucket := ([1050, 308, 550], [[10, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs380 : b380.2.all (fun w => decide (numericShortKey w = b380.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline380 : (mixedCheck b380 || distinguishes numericPairs b380) = true := by
  rw [show mixedCheck b380 = true from (numericMixedCheck_eq b380).symm.trans (by decide +kernel : numericMixedCheck b380 = true), Bool.true_or]

private theorem pass380 : (mixedCheck b380 || distinguishes numericPairs b380 || distinguishes (singletonReturnSignature [32]) b380) = true := by
  rw [baseline380, Bool.true_or]

def b381 : Bucket := ([1050, 312, 700], [[7, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs381 : b381.2.all (fun w => decide (numericShortKey w = b381.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline381 : (mixedCheck b381 || distinguishes numericPairs b381) = true := by
  rw [show mixedCheck b381 = true from (numericMixedCheck_eq b381).symm.trans (by decide +kernel : numericMixedCheck b381 = true), Bool.true_or]

private theorem pass381 : (mixedCheck b381 || distinguishes numericPairs b381 || distinguishes (singletonReturnSignature [32]) b381) = true := by
  rw [baseline381, Bool.true_or]

def b382 : Bucket := ([1051, 348, 665], [[10, 8, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs382 : b382.2.all (fun w => decide (numericShortKey w = b382.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline382 : (mixedCheck b382 || distinguishes numericPairs b382) = true := by
  rw [show mixedCheck b382 = true from (numericMixedCheck_eq b382).symm.trans (by decide +kernel : numericMixedCheck b382 = true), Bool.true_or]

private theorem pass382 : (mixedCheck b382 || distinguishes numericPairs b382 || distinguishes (singletonReturnSignature [32]) b382) = true := by
  rw [baseline382, Bool.true_or]

def b383 : Bucket := ([1053, 290, 593], [[4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs383 : b383.2.all (fun w => decide (numericShortKey w = b383.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline383 : (mixedCheck b383 || distinguishes numericPairs b383) = true := by
  rw [show mixedCheck b383 = true from (numericMixedCheck_eq b383).symm.trans (by decide +kernel : numericMixedCheck b383 = true), Bool.true_or]

private theorem pass383 : (mixedCheck b383 || distinguishes numericPairs b383 || distinguishes (singletonReturnSignature [32]) b383) = true := by
  rw [baseline383, Bool.true_or]

def chunk02 : List Bucket := [b256, b257, b258, b259, b260, b261, b262, b263, b264, b265, b266, b267, b268, b269, b270, b271, b272, b273, b274, b275, b276, b277, b278, b279, b280, b281, b282, b283, b284, b285, b286, b287, b288, b289, b290, b291, b292, b293, b294, b295, b296, b297, b298, b299, b300, b301, b302, b303, b304, b305, b306, b307, b308, b309, b310, b311, b312, b313, b314, b315, b316, b317, b318, b319, b320, b321, b322, b323, b324, b325, b326, b327, b328, b329, b330, b331, b332, b333, b334, b335, b336, b337, b338, b339, b340, b341, b342, b343, b344, b345, b346, b347, b348, b349, b350, b351, b352, b353, b354, b355, b356, b357, b358, b359, b360, b361, b362, b363, b364, b365, b366, b367, b368, b369, b370, b371, b372, b373, b374, b375, b376, b377, b378, b379, b380, b381, b382, b383]

theorem chunk02_checks : chunk02.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnSignature [32]) g) = true := by
  simp only [chunk02, List.all_cons, List.all_nil, Bool.true_and, pass256, pass257, pass258, pass259, pass260, pass261, pass262, pass263, pass264, pass265, pass266, pass267, pass268, pass269, pass270, pass271, pass272, pass273, pass274, pass275, pass276, pass277, pass278, pass279, pass280, pass281, pass282, pass283, pass284, pass285, pass286, pass287, pass288, pass289, pass290, pass291, pass292, pass293, pass294, pass295, pass296, pass297, pass298, pass299, pass300, pass301, pass302, pass303, pass304, pass305, pass306, pass307, pass308, pass309, pass310, pass311, pass312, pass313, pass314, pass315, pass316, pass317, pass318, pass319, pass320, pass321, pass322, pass323, pass324, pass325, pass326, pass327, pass328, pass329, pass330, pass331, pass332, pass333, pass334, pass335, pass336, pass337, pass338, pass339, pass340, pass341, pass342, pass343, pass344, pass345, pass346, pass347, pass348, pass349, pass350, pass351, pass352, pass353, pass354, pass355, pass356, pass357, pass358, pass359, pass360, pass361, pass362, pass363, pass364, pass365, pass366, pass367, pass368, pass369, pass370, pass371, pass372, pass373, pass374, pass375, pass376, pass377, pass378, pass379, pass380, pass381, pass382, pass383]

theorem chunk02_keys : chunk02.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk02, List.all_cons, List.all_nil, Bool.true_and, hs256, hs257, hs258, hs259, hs260, hs261, hs262, hs263, hs264, hs265, hs266, hs267, hs268, hs269, hs270, hs271, hs272, hs273, hs274, hs275, hs276, hs277, hs278, hs279, hs280, hs281, hs282, hs283, hs284, hs285, hs286, hs287, hs288, hs289, hs290, hs291, hs292, hs293, hs294, hs295, hs296, hs297, hs298, hs299, hs300, hs301, hs302, hs303, hs304, hs305, hs306, hs307, hs308, hs309, hs310, hs311, hs312, hs313, hs314, hs315, hs316, hs317, hs318, hs319, hs320, hs321, hs322, hs323, hs324, hs325, hs326, hs327, hs328, hs329, hs330, hs331, hs332, hs333, hs334, hs335, hs336, hs337, hs338, hs339, hs340, hs341, hs342, hs343, hs344, hs345, hs346, hs347, hs348, hs349, hs350, hs351, hs352, hs353, hs354, hs355, hs356, hs357, hs358, hs359, hs360, hs361, hs362, hs363, hs364, hs365, hs366, hs367, hs368, hs369, hs370, hs371, hs372, hs373, hs374, hs375, hs376, hs377, hs378, hs379, hs380, hs381, hs382, hs383]

end AllDiagrams.NumericCompact37
