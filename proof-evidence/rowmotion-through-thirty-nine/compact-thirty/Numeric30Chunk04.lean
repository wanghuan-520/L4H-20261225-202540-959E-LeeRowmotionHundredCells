import PeriodPrefix

namespace AllDiagrams.NumericCompact30

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b256 : Bucket := ([626, 231, 364], [[9, 8, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs256 : b256.2.all (fun w => decide (numericShortKey w = b256.1)) = true := by decide +kernel

private theorem pass256 : (mixedCheck b256 || distinguishes numericPairs b256) = true := by
  rw [show mixedCheck b256 = true from (numericMixedCheck_eq b256).symm.trans (by decide +kernel : numericMixedCheck b256 = true), Bool.true_or]

def b257 : Bucket := ([629, 213, 385], [[9, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs257 : b257.2.all (fun w => decide (numericShortKey w = b257.1)) = true := by decide +kernel

private theorem pass257 : (mixedCheck b257 || distinguishes numericPairs b257) = true := by
  rw [show mixedCheck b257 = true from (numericMixedCheck_eq b257).symm.trans (by decide +kernel : numericMixedCheck b257 = true), Bool.true_or]

def b258 : Bucket := ([630, 183, 296], [[4, 4, 4, 4, 4, 4, 2, 2, 2]])

private theorem hs258 : b258.2.all (fun w => decide (numericShortKey w = b258.1)) = true := by decide +kernel

private theorem pass258 : (mixedCheck b258 || distinguishes numericPairs b258) = true := by
  rw [show mixedCheck b258 = true from (numericMixedCheck_eq b258).symm.trans (by decide +kernel : numericMixedCheck b258 = true), Bool.true_or]

def b259 : Bucket := ([630, 209, 390], [[8, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs259 : b259.2.all (fun w => decide (numericShortKey w = b259.1)) = true := by decide +kernel

private theorem pass259 : (mixedCheck b259 || distinguishes numericPairs b259) = true := by
  rw [show mixedCheck b259 = true from (numericMixedCheck_eq b259).symm.trans (by decide +kernel : numericMixedCheck b259 = true), Bool.true_or]

def b260 : Bucket := ([631, 192, 336], [[4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs260 : b260.2.all (fun w => decide (numericShortKey w = b260.1)) = true := by decide +kernel

private theorem pass260 : (mixedCheck b260 || distinguishes numericPairs b260) = true := by
  rw [show mixedCheck b260 = true from (numericMixedCheck_eq b260).symm.trans (by decide +kernel : numericMixedCheck b260 = true), Bool.true_or]

def b261 : Bucket := ([634, 228, 375], [[9, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs261 : b261.2.all (fun w => decide (numericShortKey w = b261.1)) = true := by decide +kernel

private theorem pass261 : (mixedCheck b261 || distinguishes numericPairs b261) = true := by
  rw [show mixedCheck b261 = true from (numericMixedCheck_eq b261).symm.trans (by decide +kernel : numericMixedCheck b261 = true), Bool.true_or]

def b262 : Bucket := ([635, 180, 299], [[4, 4, 4, 4, 4, 3, 3, 3, 1]])

private theorem hs262 : b262.2.all (fun w => decide (numericShortKey w = b262.1)) = true := by decide +kernel

private theorem pass262 : (mixedCheck b262 || distinguishes numericPairs b262) = true := by
  rw [show mixedCheck b262 = true from (numericMixedCheck_eq b262).symm.trans (by decide +kernel : numericMixedCheck b262 = true), Bool.true_or]

def b263 : Bucket := ([635, 196, 310], [[5, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs263 : b263.2.all (fun w => decide (numericShortKey w = b263.1)) = true := by decide +kernel

private theorem pass263 : (mixedCheck b263 || distinguishes numericPairs b263) = true := by
  rw [show mixedCheck b263 = true from (numericMixedCheck_eq b263).symm.trans (by decide +kernel : numericMixedCheck b263 = true), Bool.true_or]

def b264 : Bucket := ([635, 198, 336], [[4, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs264 : b264.2.all (fun w => decide (numericShortKey w = b264.1)) = true := by decide +kernel

private theorem pass264 : (mixedCheck b264 || distinguishes numericPairs b264) = true := by
  rw [show mixedCheck b264 = true from (numericMixedCheck_eq b264).symm.trans (by decide +kernel : numericMixedCheck b264 = true), Bool.true_or]

def b265 : Bucket := ([637, 180, 300], [[4, 4, 4, 4, 4, 4, 3, 2, 1]])

private theorem hs265 : b265.2.all (fun w => decide (numericShortKey w = b265.1)) = true := by decide +kernel

private theorem pass265 : (mixedCheck b265 || distinguishes numericPairs b265) = true := by
  rw [show mixedCheck b265 = true from (numericMixedCheck_eq b265).symm.trans (by decide +kernel : numericMixedCheck b265 = true), Bool.true_or]

def b266 : Bucket := ([638, 191, 309], [[4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs266 : b266.2.all (fun w => decide (numericShortKey w = b266.1)) = true := by decide +kernel

private theorem pass266 : (mixedCheck b266 || distinguishes numericPairs b266) = true := by
  rw [show mixedCheck b266 = true from (numericMixedCheck_eq b266).symm.trans (by decide +kernel : numericMixedCheck b266 = true), Bool.true_or]

def b267 : Bucket := ([638, 203, 336], [[7, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs267 : b267.2.all (fun w => decide (numericShortKey w = b267.1)) = true := by decide +kernel

private theorem pass267 : (mixedCheck b267 || distinguishes numericPairs b267) = true := by
  rw [show mixedCheck b267 = true from (numericMixedCheck_eq b267).symm.trans (by decide +kernel : numericMixedCheck b267 = true), Bool.true_or]

def b268 : Bucket := ([638, 229, 378], [[11, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs268 : b268.2.all (fun w => decide (numericShortKey w = b268.1)) = true := by decide +kernel

private theorem pass268 : (mixedCheck b268 || distinguishes numericPairs b268) = true := by
  rw [show mixedCheck b268 = true from (numericMixedCheck_eq b268).symm.trans (by decide +kernel : numericMixedCheck b268 = true), Bool.true_or]

def b269 : Bucket := ([639, 201, 305], [[6, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs269 : b269.2.all (fun w => decide (numericShortKey w = b269.1)) = true := by decide +kernel

private theorem pass269 : (mixedCheck b269 || distinguishes numericPairs b269) = true := by
  rw [show mixedCheck b269 = true from (numericMixedCheck_eq b269).symm.trans (by decide +kernel : numericMixedCheck b269 = true), Bool.true_or]

def b270 : Bucket := ([640, 182, 306], [[4, 4, 4, 4, 3, 3, 3, 3, 2]])

private theorem hs270 : b270.2.all (fun w => decide (numericShortKey w = b270.1)) = true := by decide +kernel

private theorem pass270 : (mixedCheck b270 || distinguishes numericPairs b270) = true := by
  rw [show mixedCheck b270 = true from (numericMixedCheck_eq b270).symm.trans (by decide +kernel : numericMixedCheck b270 = true), Bool.true_or]

def b271 : Bucket := ([640, 190, 314], [[6, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs271 : b271.2.all (fun w => decide (numericShortKey w = b271.1)) = true := by decide +kernel

private theorem pass271 : (mixedCheck b271 || distinguishes numericPairs b271) = true := by
  rw [show mixedCheck b271 = true from (numericMixedCheck_eq b271).symm.trans (by decide +kernel : numericMixedCheck b271 = true), Bool.true_or]

def b272 : Bucket := ([640, 209, 304], [[6, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs272 : b272.2.all (fun w => decide (numericShortKey w = b272.1)) = true := by decide +kernel

private theorem pass272 : (mixedCheck b272 || distinguishes numericPairs b272) = true := by
  rw [show mixedCheck b272 = true from (numericMixedCheck_eq b272).symm.trans (by decide +kernel : numericMixedCheck b272 = true), Bool.true_or]

def b273 : Bucket := ([640, 231, 378], [[9, 7, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs273 : b273.2.all (fun w => decide (numericShortKey w = b273.1)) = true := by decide +kernel

private theorem pass273 : (mixedCheck b273 || distinguishes numericPairs b273) = true := by
  rw [show mixedCheck b273 = true from (numericMixedCheck_eq b273).symm.trans (by decide +kernel : numericMixedCheck b273 = true), Bool.true_or]

def b274 : Bucket := ([641, 173, 297], [[4, 4, 3, 3, 3, 3, 3, 3, 3, 1]])

private theorem hs274 : b274.2.all (fun w => decide (numericShortKey w = b274.1)) = true := by decide +kernel

private theorem pass274 : (mixedCheck b274 || distinguishes numericPairs b274) = true := by
  rw [show mixedCheck b274 = true from (numericMixedCheck_eq b274).symm.trans (by decide +kernel : numericMixedCheck b274 = true), Bool.true_or]

def b275 : Bucket := ([641, 199, 312], [[5, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs275 : b275.2.all (fun w => decide (numericShortKey w = b275.1)) = true := by decide +kernel

private theorem pass275 : (mixedCheck b275 || distinguishes numericPairs b275) = true := by
  rw [show mixedCheck b275 = true from (numericMixedCheck_eq b275).symm.trans (by decide +kernel : numericMixedCheck b275 = true), Bool.true_or]

def b276 : Bucket := ([642, 204, 322], [[8, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs276 : b276.2.all (fun w => decide (numericShortKey w = b276.1)) = true := by decide +kernel

private theorem pass276 : (mixedCheck b276 || distinguishes numericPairs b276) = true := by
  rw [show mixedCheck b276 = true from (numericMixedCheck_eq b276).symm.trans (by decide +kernel : numericMixedCheck b276 = true), Bool.true_or]

def b277 : Bucket := ([643, 234, 378], [[12, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs277 : b277.2.all (fun w => decide (numericShortKey w = b277.1)) = true := by decide +kernel

private theorem pass277 : (mixedCheck b277 || distinguishes numericPairs b277) = true := by
  rw [show mixedCheck b277 = true from (numericMixedCheck_eq b277).symm.trans (by decide +kernel : numericMixedCheck b277 = true), Bool.true_or]

def b278 : Bucket := ([646, 210, 405], [[7, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs278 : b278.2.all (fun w => decide (numericShortKey w = b278.1)) = true := by decide +kernel

private theorem pass278 : (mixedCheck b278 || distinguishes numericPairs b278) = true := by
  rw [show mixedCheck b278 = true from (numericMixedCheck_eq b278).symm.trans (by decide +kernel : numericMixedCheck b278 = true), Bool.true_or]

def b279 : Bucket := ([647, 182, 315], [[4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs279 : b279.2.all (fun w => decide (numericShortKey w = b279.1)) = true := by decide +kernel

private theorem pass279 : (mixedCheck b279 || distinguishes numericPairs b279) = true := by
  rw [show mixedCheck b279 = true from (numericMixedCheck_eq b279).symm.trans (by decide +kernel : numericMixedCheck b279 = true), Bool.true_or]

def b280 : Bucket := ([649, 213, 405], [[7, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs280 : b280.2.all (fun w => decide (numericShortKey w = b280.1)) = true := by decide +kernel

private theorem pass280 : (mixedCheck b280 || distinguishes numericPairs b280) = true := by
  rw [show mixedCheck b280 = true from (numericMixedCheck_eq b280).symm.trans (by decide +kernel : numericMixedCheck b280 = true), Bool.true_or]

def b281 : Bucket := ([651, 182, 308], [[4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs281 : b281.2.all (fun w => decide (numericShortKey w = b281.1)) = true := by decide +kernel

private theorem pass281 : (mixedCheck b281 || distinguishes numericPairs b281) = true := by
  rw [show mixedCheck b281 = true from (numericMixedCheck_eq b281).symm.trans (by decide +kernel : numericMixedCheck b281 = true), Bool.true_or]

def b282 : Bucket := ([651, 230, 390], [[10, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs282 : b282.2.all (fun w => decide (numericShortKey w = b282.1)) = true := by decide +kernel

private theorem pass282 : (mixedCheck b282 || distinguishes numericPairs b282) = true := by
  rw [show mixedCheck b282 = true from (numericMixedCheck_eq b282).symm.trans (by decide +kernel : numericMixedCheck b282 = true), Bool.true_or]

def b283 : Bucket := ([654, 195, 318], [[4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs283 : b283.2.all (fun w => decide (numericShortKey w = b283.1)) = true := by decide +kernel

private theorem pass283 : (mixedCheck b283 || distinguishes numericPairs b283) = true := by
  rw [show mixedCheck b283 = true from (numericMixedCheck_eq b283).symm.trans (by decide +kernel : numericMixedCheck b283 = true), Bool.true_or]

def b284 : Bucket := ([655, 234, 390], [[12, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs284 : b284.2.all (fun w => decide (numericShortKey w = b284.1)) = true := by decide +kernel

private theorem pass284 : (mixedCheck b284 || distinguishes numericPairs b284) = true := by
  rw [show mixedCheck b284 = true from (numericMixedCheck_eq b284).symm.trans (by decide +kernel : numericMixedCheck b284 = true), Bool.true_or]

def b285 : Bucket := ([656, 186, 314], [[4, 4, 4, 4, 4, 3, 3, 2, 2]])

private theorem hs285 : b285.2.all (fun w => decide (numericShortKey w = b285.1)) = true := by decide +kernel

private theorem pass285 : (mixedCheck b285 || distinguishes numericPairs b285) = true := by
  rw [show mixedCheck b285 = true from (numericMixedCheck_eq b285).symm.trans (by decide +kernel : numericMixedCheck b285 = true), Bool.true_or]

def b286 : Bucket := ([658, 237, 390], [[13, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs286 : b286.2.all (fun w => decide (numericShortKey w = b286.1)) = true := by decide +kernel

private theorem pass286 : (mixedCheck b286 || distinguishes numericPairs b286) = true := by
  rw [show mixedCheck b286 = true from (numericMixedCheck_eq b286).symm.trans (by decide +kernel : numericMixedCheck b286 = true), Bool.true_or]

def b287 : Bucket := ([659, 180, 308], [[4, 4, 3, 3, 3, 3, 3, 3, 2, 2]])

private theorem hs287 : b287.2.all (fun w => decide (numericShortKey w = b287.1)) = true := by decide +kernel

private theorem pass287 : (mixedCheck b287 || distinguishes numericPairs b287) = true := by
  rw [show mixedCheck b287 = true from (numericMixedCheck_eq b287).symm.trans (by decide +kernel : numericMixedCheck b287 = true), Bool.true_or]

def b288 : Bucket := ([659, 198, 354], [[4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs288 : b288.2.all (fun w => decide (numericShortKey w = b288.1)) = true := by decide +kernel

private theorem pass288 : (mixedCheck b288 || distinguishes numericPairs b288) = true := by
  rw [show mixedCheck b288 = true from (numericMixedCheck_eq b288).symm.trans (by decide +kernel : numericMixedCheck b288 = true), Bool.true_or]

def b289 : Bucket := ([659, 222, 406], [[9, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs289 : b289.2.all (fun w => decide (numericShortKey w = b289.1)) = true := by decide +kernel

private theorem pass289 : (mixedCheck b289 || distinguishes numericPairs b289) = true := by
  rw [show mixedCheck b289 = true from (numericMixedCheck_eq b289).symm.trans (by decide +kernel : numericMixedCheck b289 = true), Bool.true_or]

def b290 : Bucket := ([659, 232, 396], [[10, 9, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs290 : b290.2.all (fun w => decide (numericShortKey w = b290.1)) = true := by decide +kernel

private theorem pass290 : (mixedCheck b290 || distinguishes numericPairs b290) = true := by
  rw [show mixedCheck b290 = true from (numericMixedCheck_eq b290).symm.trans (by decide +kernel : numericMixedCheck b290 = true), Bool.true_or]

def b291 : Bucket := ([661, 201, 354], [[4, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs291 : b291.2.all (fun w => decide (numericShortKey w = b291.1)) = true := by decide +kernel

private theorem pass291 : (mixedCheck b291 || distinguishes numericPairs b291) = true := by
  rw [show mixedCheck b291 = true from (numericMixedCheck_eq b291).symm.trans (by decide +kernel : numericMixedCheck b291 = true), Bool.true_or]

def b292 : Bucket := ([662, 226, 405], [[11, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1], [11, 10, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs292 : b292.2.all (fun w => decide (numericShortKey w = b292.1)) = true := by decide +kernel

private theorem pass292 : (mixedCheck b292 || distinguishes numericPairs b292) = true := by
  rw [show mixedCheck b292 = true from (numericMixedCheck_eq b292).symm.trans (by decide +kernel : numericMixedCheck b292 = true), Bool.true_or]

def b293 : Bucket := ([664, 237, 396], [[13, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs293 : b293.2.all (fun w => decide (numericShortKey w = b293.1)) = true := by decide +kernel

private theorem pass293 : (mixedCheck b293 || distinguishes numericPairs b293) = true := by
  rw [show mixedCheck b293 = true from (numericMixedCheck_eq b293).symm.trans (by decide +kernel : numericMixedCheck b293 = true), Bool.true_or]

def b294 : Bucket := ([665, 189, 328], [[4, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs294 : b294.2.all (fun w => decide (numericShortKey w = b294.1)) = true := by decide +kernel

private theorem pass294 : (mixedCheck b294 || distinguishes numericPairs b294) = true := by
  rw [show mixedCheck b294 = true from (numericMixedCheck_eq b294).symm.trans (by decide +kernel : numericMixedCheck b294 = true), Bool.true_or]

def b295 : Bucket := ([665, 203, 328], [[4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs295 : b295.2.all (fun w => decide (numericShortKey w = b295.1)) = true := by decide +kernel

private theorem pass295 : (mixedCheck b295 || distinguishes numericPairs b295) = true := by
  rw [show mixedCheck b295 = true from (numericMixedCheck_eq b295).symm.trans (by decide +kernel : numericMixedCheck b295 = true), Bool.true_or]

def b296 : Bucket := ([665, 214, 420], [[7, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs296 : b296.2.all (fun w => decide (numericShortKey w = b296.1)) = true := by decide +kernel

private theorem pass296 : (mixedCheck b296 || distinguishes numericPairs b296) = true := by
  rw [show mixedCheck b296 = true from (numericMixedCheck_eq b296).symm.trans (by decide +kernel : numericMixedCheck b296 = true), Bool.true_or]

def b297 : Bucket := ([665, 238, 396], [[14, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [14, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs297 : b297.2.all (fun w => decide (numericShortKey w = b297.1)) = true := by decide +kernel

private theorem pass297 : (mixedCheck b297 || distinguishes numericPairs b297) = true := by
  rw [show mixedCheck b297 = true from (numericMixedCheck_eq b297).symm.trans (by decide +kernel : numericMixedCheck b297 = true), Bool.true_or]

def b298 : Bucket := ([666, 170, 290], [[5, 5, 4, 4, 4, 4, 4]])

private theorem hs298 : b298.2.all (fun w => decide (numericShortKey w = b298.1)) = true := by decide +kernel

private theorem pass298 : (mixedCheck b298 || distinguishes numericPairs b298) = true := by
  rw [show mixedCheck b298 = true from (numericMixedCheck_eq b298).symm.trans (by decide +kernel : numericMixedCheck b298 = true), Bool.true_or]

def b299 : Bucket := ([666, 215, 420], [[7, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs299 : b299.2.all (fun w => decide (numericShortKey w = b299.1)) = true := by decide +kernel

private theorem pass299 : (mixedCheck b299 || distinguishes numericPairs b299) = true := by
  rw [show mixedCheck b299 = true from (numericMixedCheck_eq b299).symm.trans (by decide +kernel : numericMixedCheck b299 = true), Bool.true_or]

def b300 : Bucket := ([669, 201, 360], [[4, 4, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs300 : b300.2.all (fun w => decide (numericShortKey w = b300.1)) = true := by decide +kernel

private theorem pass300 : (mixedCheck b300 || distinguishes numericPairs b300) = true := by
  rw [show mixedCheck b300 = true from (numericMixedCheck_eq b300).symm.trans (by decide +kernel : numericMixedCheck b300 = true), Bool.true_or]

def b301 : Bucket := ([670, 173, 290], [[5, 5, 5, 5, 5, 4, 1]])

private theorem hs301 : b301.2.all (fun w => decide (numericShortKey w = b301.1)) = true := by decide +kernel

private theorem pass301 : (mixedCheck b301 || distinguishes numericPairs b301) = true := by
  rw [show mixedCheck b301 = true from (numericMixedCheck_eq b301).symm.trans (by decide +kernel : numericMixedCheck b301 = true), Bool.true_or]

def b302 : Bucket := ([670, 219, 420], [[8, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs302 : b302.2.all (fun w => decide (numericShortKey w = b302.1)) = true := by decide +kernel

private theorem pass302 : (mixedCheck b302 || distinguishes numericPairs b302) = true := by
  rw [show mixedCheck b302 = true from (numericMixedCheck_eq b302).symm.trans (by decide +kernel : numericMixedCheck b302 = true), Bool.true_or]

def b303 : Bucket := ([676, 184, 325], [[4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs303 : b303.2.all (fun w => decide (numericShortKey w = b303.1)) = true := by decide +kernel

private theorem pass303 : (mixedCheck b303 || distinguishes numericPairs b303) = true := by
  rw [show mixedCheck b303 = true from (numericMixedCheck_eq b303).symm.trans (by decide +kernel : numericMixedCheck b303 = true), Bool.true_or]

def b304 : Bucket := ([677, 185, 321], [[4, 3, 3, 3, 3, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs304 : b304.2.all (fun w => decide (numericShortKey w = b304.1)) = true := by decide +kernel

private theorem pass304 : (mixedCheck b304 || distinguishes numericPairs b304) = true := by
  rw [show mixedCheck b304 = true from (numericMixedCheck_eq b304).symm.trans (by decide +kernel : numericMixedCheck b304 = true), Bool.true_or]

def b305 : Bucket := ([679, 203, 325], [[4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs305 : b305.2.all (fun w => decide (numericShortKey w = b305.1)) = true := by decide +kernel

private theorem pass305 : (mixedCheck b305 || distinguishes numericPairs b305) = true := by
  rw [show mixedCheck b305 = true from (numericMixedCheck_eq b305).symm.trans (by decide +kernel : numericMixedCheck b305 = true), Bool.true_or]

def b306 : Bucket := ([680, 217, 432], [[8, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs306 : b306.2.all (fun w => decide (numericShortKey w = b306.1)) = true := by decide +kernel

private theorem pass306 : (mixedCheck b306 || distinguishes numericPairs b306) = true := by
  rw [show mixedCheck b306 = true from (numericMixedCheck_eq b306).symm.trans (by decide +kernel : numericMixedCheck b306 = true), Bool.true_or]

def b307 : Bucket := ([686, 186, 329], [[4, 4, 4, 4, 4, 4, 3, 1, 1, 1]])

private theorem hs307 : b307.2.all (fun w => decide (numericShortKey w = b307.1)) = true := by decide +kernel

private theorem pass307 : (mixedCheck b307 || distinguishes numericPairs b307) = true := by
  rw [show mixedCheck b307 = true from (numericMixedCheck_eq b307).symm.trans (by decide +kernel : numericMixedCheck b307 = true), Bool.true_or]

def b308 : Bucket := ([686, 210, 340], [[4, 4, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs308 : b308.2.all (fun w => decide (numericShortKey w = b308.1)) = true := by decide +kernel

private theorem pass308 : (mixedCheck b308 || distinguishes numericPairs b308) = true := by
  rw [show mixedCheck b308 = true from (numericMixedCheck_eq b308).symm.trans (by decide +kernel : numericMixedCheck b308 = true), Bool.true_or]

def b309 : Bucket := ([686, 235, 420], [[10, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs309 : b309.2.all (fun w => decide (numericShortKey w = b309.1)) = true := by decide +kernel

private theorem pass309 : (mixedCheck b309 || distinguishes numericPairs b309) = true := by
  rw [show mixedCheck b309 = true from (numericMixedCheck_eq b309).symm.trans (by decide +kernel : numericMixedCheck b309 = true), Bool.true_or]

def b310 : Bucket := ([687, 186, 340], [[5, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs310 : b310.2.all (fun w => decide (numericShortKey w = b310.1)) = true := by decide +kernel

private theorem pass310 : (mixedCheck b310 || distinguishes numericPairs b310) = true := by
  rw [show mixedCheck b310 = true from (numericMixedCheck_eq b310).symm.trans (by decide +kernel : numericMixedCheck b310 = true), Bool.true_or]

def b311 : Bucket := ([687, 236, 420], [[10, 8, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [11, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs311 : b311.2.all (fun w => decide (numericShortKey w = b311.1)) = true := by decide +kernel

private theorem pass311 : (mixedCheck b311 || distinguishes numericPairs b311) = true := by
  have pass : numericMixedCheck b311 = true :=
    numericMixedCheck_of_doubleton (a := [10, 8, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]) (b := [11, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]) rfl
      (numericEmptyRows_ne_of_return [10, 8, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] [11, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 173 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  rw [← numericMixedCheck_eq b311, pass, Bool.true_or]

def b312 : Bucket := ([688, 225, 432], [[10, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs312 : b312.2.all (fun w => decide (numericShortKey w = b312.1)) = true := by decide +kernel

private theorem pass312 : (mixedCheck b312 || distinguishes numericPairs b312) = true := by
  rw [show mixedCheck b312 = true from (numericMixedCheck_eq b312).symm.trans (by decide +kernel : numericMixedCheck b312 = true), Bool.true_or]

def b313 : Bucket := ([690, 190, 329], [[4, 3, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs313 : b313.2.all (fun w => decide (numericShortKey w = b313.1)) = true := by decide +kernel

private theorem pass313 : (mixedCheck b313 || distinguishes numericPairs b313) = true := by
  rw [show mixedCheck b313 = true from (numericMixedCheck_eq b313).symm.trans (by decide +kernel : numericMixedCheck b313 = true), Bool.true_or]

def b314 : Bucket := ([691, 199, 334], [[4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs314 : b314.2.all (fun w => decide (numericShortKey w = b314.1)) = true := by decide +kernel

private theorem pass314 : (mixedCheck b314 || distinguishes numericPairs b314) = true := by
  rw [show mixedCheck b314 = true from (numericMixedCheck_eq b314).symm.trans (by decide +kernel : numericMixedCheck b314 = true), Bool.true_or]

def b315 : Bucket := ([691, 202, 339], [[6, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs315 : b315.2.all (fun w => decide (numericShortKey w = b315.1)) = true := by decide +kernel

private theorem pass315 : (mixedCheck b315 || distinguishes numericPairs b315) = true := by
  rw [show mixedCheck b315 = true from (numericMixedCheck_eq b315).symm.trans (by decide +kernel : numericMixedCheck b315 = true), Bool.true_or]

def b316 : Bucket := ([692, 197, 340], [[4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs316 : b316.2.all (fun w => decide (numericShortKey w = b316.1)) = true := by decide +kernel

private theorem pass316 : (mixedCheck b316 || distinguishes numericPairs b316) = true := by
  rw [show mixedCheck b316 = true from (numericMixedCheck_eq b316).symm.trans (by decide +kernel : numericMixedCheck b316 = true), Bool.true_or]

def b317 : Bucket := ([693, 230, 432], [[10, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs317 : b317.2.all (fun w => decide (numericShortKey w = b317.1)) = true := by decide +kernel

private theorem pass317 : (mixedCheck b317 || distinguishes numericPairs b317) = true := by
  rw [show mixedCheck b317 = true from (numericMixedCheck_eq b317).symm.trans (by decide +kernel : numericMixedCheck b317 = true), Bool.true_or]

def b318 : Bucket := ([694, 188, 330], [[4, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs318 : b318.2.all (fun w => decide (numericShortKey w = b318.1)) = true := by decide +kernel

private theorem pass318 : (mixedCheck b318 || distinguishes numericPairs b318) = true := by
  rw [show mixedCheck b318 = true from (numericMixedCheck_eq b318).symm.trans (by decide +kernel : numericMixedCheck b318 = true), Bool.true_or]

def b319 : Bucket := ([694, 222, 441], [[9, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs319 : b319.2.all (fun w => decide (numericShortKey w = b319.1)) = true := by decide +kernel

private theorem pass319 : (mixedCheck b319 || distinguishes numericPairs b319) = true := by
  rw [show mixedCheck b319 = true from (numericMixedCheck_eq b319).symm.trans (by decide +kernel : numericMixedCheck b319 = true), Bool.true_or]

def chunk04 : List Bucket := [b256, b257, b258, b259, b260, b261, b262, b263, b264, b265, b266, b267, b268, b269, b270, b271, b272, b273, b274, b275, b276, b277, b278, b279, b280, b281, b282, b283, b284, b285, b286, b287, b288, b289, b290, b291, b292, b293, b294, b295, b296, b297, b298, b299, b300, b301, b302, b303, b304, b305, b306, b307, b308, b309, b310, b311, b312, b313, b314, b315, b316, b317, b318, b319]

theorem chunk04_checks : chunk04.all (fun g => mixedCheck g || distinguishes numericPairs g) = true := by
  simp only [chunk04, List.all_cons, List.all_nil, Bool.true_and, pass256, pass257, pass258, pass259, pass260, pass261, pass262, pass263, pass264, pass265, pass266, pass267, pass268, pass269, pass270, pass271, pass272, pass273, pass274, pass275, pass276, pass277, pass278, pass279, pass280, pass281, pass282, pass283, pass284, pass285, pass286, pass287, pass288, pass289, pass290, pass291, pass292, pass293, pass294, pass295, pass296, pass297, pass298, pass299, pass300, pass301, pass302, pass303, pass304, pass305, pass306, pass307, pass308, pass309, pass310, pass311, pass312, pass313, pass314, pass315, pass316, pass317, pass318, pass319]

theorem chunk04_keys : chunk04.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk04, List.all_cons, List.all_nil, Bool.true_and, hs256, hs257, hs258, hs259, hs260, hs261, hs262, hs263, hs264, hs265, hs266, hs267, hs268, hs269, hs270, hs271, hs272, hs273, hs274, hs275, hs276, hs277, hs278, hs279, hs280, hs281, hs282, hs283, hs284, hs285, hs286, hs287, hs288, hs289, hs290, hs291, hs292, hs293, hs294, hs295, hs296, hs297, hs298, hs299, hs300, hs301, hs302, hs303, hs304, hs305, hs306, hs307, hs308, hs309, hs310, hs311, hs312, hs313, hs314, hs315, hs316, hs317, hs318, hs319]

end AllDiagrams.NumericCompact30
