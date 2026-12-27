import PeriodPrefix

namespace AllDiagrams.NumericCompact28

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b448 : Bucket := ([713, 186, 350], [[4, 4, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs448 : b448.2.all (fun w => decide (numericShortKey w = b448.1)) = true := by decide +kernel

private theorem pass448 : (mixedCheck b448 || distinguishes numericPairs b448) = true := by
  rw [show mixedCheck b448 = true from (numericMixedCheck_eq b448).symm.trans (by decide +kernel : numericMixedCheck b448 = true), Bool.true_or]

def b449 : Bucket := ([714, 162, 298], [[5, 4, 4, 4, 4, 4, 2, 1]])

private theorem hs449 : b449.2.all (fun w => decide (numericShortKey w = b449.1)) = true := by decide +kernel

private theorem pass449 : (mixedCheck b449 || distinguishes numericPairs b449) = true := by
  rw [show mixedCheck b449 = true from (numericMixedCheck_eq b449).symm.trans (by decide +kernel : numericMixedCheck b449 = true), Bool.true_or]

def b450 : Bucket := ([714, 170, 320], [[6, 6, 6, 6, 1, 1, 1, 1]])

private theorem hs450 : b450.2.all (fun w => decide (numericShortKey w = b450.1)) = true := by decide +kernel

private theorem pass450 : (mixedCheck b450 || distinguishes numericPairs b450) = true := by
  rw [show mixedCheck b450 = true from (numericMixedCheck_eq b450).symm.trans (by decide +kernel : numericMixedCheck b450 = true), Bool.true_or]

def b451 : Bucket := ([714, 179, 350], [[5, 4, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs451 : b451.2.all (fun w => decide (numericShortKey w = b451.1)) = true := by decide +kernel

private theorem pass451 : (mixedCheck b451 || distinguishes numericPairs b451) = true := by
  rw [show mixedCheck b451 = true from (numericMixedCheck_eq b451).symm.trans (by decide +kernel : numericMixedCheck b451 = true), Bool.true_or]

def b452 : Bucket := ([714, 207, 394], [[10, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs452 : b452.2.all (fun w => decide (numericShortKey w = b452.1)) = true := by decide +kernel

private theorem pass452 : (mixedCheck b452 || distinguishes numericPairs b452) = true := by
  rw [show mixedCheck b452 = true from (numericMixedCheck_eq b452).symm.trans (by decide +kernel : numericMixedCheck b452 = true), Bool.true_or]

def b453 : Bucket := ([716, 185, 352], [[5, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs453 : b453.2.all (fun w => decide (numericShortKey w = b453.1)) = true := by decide +kernel

private theorem pass453 : (mixedCheck b453 || distinguishes numericPairs b453) = true := by
  rw [show mixedCheck b453 = true from (numericMixedCheck_eq b453).symm.trans (by decide +kernel : numericMixedCheck b453 = true), Bool.true_or]

def b454 : Bucket := ([716, 194, 334], [[5, 5, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs454 : b454.2.all (fun w => decide (numericShortKey w = b454.1)) = true := by decide +kernel

private theorem pass454 : (mixedCheck b454 || distinguishes numericPairs b454) = true := by
  rw [show mixedCheck b454 = true from (numericMixedCheck_eq b454).symm.trans (by decide +kernel : numericMixedCheck b454 = true), Bool.true_or]

def b455 : Bucket := ([720, 193, 358], [[7, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs455 : b455.2.all (fun w => decide (numericShortKey w = b455.1)) = true := by decide +kernel

private theorem pass455 : (mixedCheck b455 || distinguishes numericPairs b455) = true := by
  rw [show mixedCheck b455 = true from (numericMixedCheck_eq b455).symm.trans (by decide +kernel : numericMixedCheck b455 = true), Bool.true_or]

def b456 : Bucket := ([721, 187, 347], [[4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs456 : b456.2.all (fun w => decide (numericShortKey w = b456.1)) = true := by decide +kernel

private theorem pass456 : (mixedCheck b456 || distinguishes numericPairs b456) = true := by
  rw [show mixedCheck b456 = true from (numericMixedCheck_eq b456).symm.trans (by decide +kernel : numericMixedCheck b456 = true), Bool.true_or]

def b457 : Bucket := ([722, 194, 364], [[8, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs457 : b457.2.all (fun w => decide (numericShortKey w = b457.1)) = true := by decide +kernel

private theorem pass457 : (mixedCheck b457 || distinguishes numericPairs b457) = true := by
  rw [show mixedCheck b457 = true from (numericMixedCheck_eq b457).symm.trans (by decide +kernel : numericMixedCheck b457 = true), Bool.true_or]

def b458 : Bucket := ([725, 188, 353], [[4, 4, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs458 : b458.2.all (fun w => decide (numericShortKey w = b458.1)) = true := by decide +kernel

private theorem pass458 : (mixedCheck b458 || distinguishes numericPairs b458) = true := by
  rw [show mixedCheck b458 = true from (numericMixedCheck_eq b458).symm.trans (by decide +kernel : numericMixedCheck b458 = true), Bool.true_or]

def b459 : Bucket := ([726, 165, 304], [[5, 4, 4, 4, 4, 3, 3, 1]])

private theorem hs459 : b459.2.all (fun w => decide (numericShortKey w = b459.1)) = true := by decide +kernel

private theorem pass459 : (mixedCheck b459 || distinguishes numericPairs b459) = true := by
  rw [show mixedCheck b459 = true from (numericMixedCheck_eq b459).symm.trans (by decide +kernel : numericMixedCheck b459 = true), Bool.true_or]

def b460 : Bucket := ([727, 176, 342], [[6, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs460 : b460.2.all (fun w => decide (numericShortKey w = b460.1)) = true := by decide +kernel

private theorem pass460 : (mixedCheck b460 || distinguishes numericPairs b460) = true := by
  rw [show mixedCheck b460 = true from (numericMixedCheck_eq b460).symm.trans (by decide +kernel : numericMixedCheck b460 = true), Bool.true_or]

def b461 : Bucket := ([727, 181, 361], [[6, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs461 : b461.2.all (fun w => decide (numericShortKey w = b461.1)) = true := by decide +kernel

private theorem pass461 : (mixedCheck b461 || distinguishes numericPairs b461) = true := by
  rw [show mixedCheck b461 = true from (numericMixedCheck_eq b461).symm.trans (by decide +kernel : numericMixedCheck b461 = true), Bool.true_or]

def b462 : Bucket := ([727, 196, 352], [[6, 6, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs462 : b462.2.all (fun w => decide (numericShortKey w = b462.1)) = true := by decide +kernel

private theorem pass462 : (mixedCheck b462 || distinguishes numericPairs b462) = true := by
  rw [show mixedCheck b462 = true from (numericMixedCheck_eq b462).symm.trans (by decide +kernel : numericMixedCheck b462 = true), Bool.true_or]

def b463 : Bucket := ([728, 164, 310], [[6, 4, 4, 4, 4, 4, 2]])

private theorem hs463 : b463.2.all (fun w => decide (numericShortKey w = b463.1)) = true := by decide +kernel

private theorem pass463 : (mixedCheck b463 || distinguishes numericPairs b463) = true := by
  rw [show mixedCheck b463 = true from (numericMixedCheck_eq b463).symm.trans (by decide +kernel : numericMixedCheck b463 = true), Bool.true_or]

def b464 : Bucket := ([730, 181, 349], [[4, 4, 4, 4, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs464 : b464.2.all (fun w => decide (numericShortKey w = b464.1)) = true := by decide +kernel

private theorem pass464 : (mixedCheck b464 || distinguishes numericPairs b464) = true := by
  rw [show mixedCheck b464 = true from (numericMixedCheck_eq b464).symm.trans (by decide +kernel : numericMixedCheck b464 = true), Bool.true_or]

def b465 : Bucket := ([730, 198, 373], [[7, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs465 : b465.2.all (fun w => decide (numericShortKey w = b465.1)) = true := by decide +kernel

private theorem pass465 : (mixedCheck b465 || distinguishes numericPairs b465) = true := by
  rw [show mixedCheck b465 = true from (numericMixedCheck_eq b465).symm.trans (by decide +kernel : numericMixedCheck b465 = true), Bool.true_or]

def b466 : Bucket := ([731, 192, 372], [[5, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs466 : b466.2.all (fun w => decide (numericShortKey w = b466.1)) = true := by decide +kernel

private theorem pass466 : (mixedCheck b466 || distinguishes numericPairs b466) = true := by
  rw [show mixedCheck b466 = true from (numericMixedCheck_eq b466).symm.trans (by decide +kernel : numericMixedCheck b466 = true), Bool.true_or]

def b467 : Bucket := ([733, 187, 367], [[6, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs467 : b467.2.all (fun w => decide (numericShortKey w = b467.1)) = true := by decide +kernel

private theorem pass467 : (mixedCheck b467 || distinguishes numericPairs b467) = true := by
  rw [show mixedCheck b467 = true from (numericMixedCheck_eq b467).symm.trans (by decide +kernel : numericMixedCheck b467 = true), Bool.true_or]

def b468 : Bucket := ([733, 191, 351], [[6, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs468 : b468.2.all (fun w => decide (numericShortKey w = b468.1)) = true := by decide +kernel

private theorem pass468 : (mixedCheck b468 || distinguishes numericPairs b468) = true := by
  rw [show mixedCheck b468 = true from (numericMixedCheck_eq b468).symm.trans (by decide +kernel : numericMixedCheck b468 = true), Bool.true_or]

def b469 : Bucket := ([735, 167, 314], [[6, 4, 4, 4, 4, 3, 3]])

private theorem hs469 : b469.2.all (fun w => decide (numericShortKey w = b469.1)) = true := by decide +kernel

private theorem pass469 : (mixedCheck b469 || distinguishes numericPairs b469) = true := by
  rw [show mixedCheck b469 = true from (numericMixedCheck_eq b469).symm.trans (by decide +kernel : numericMixedCheck b469 = true), Bool.true_or]

def b470 : Bucket := ([736, 187, 352], [[6, 6, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs470 : b470.2.all (fun w => decide (numericShortKey w = b470.1)) = true := by decide +kernel

private theorem pass470 : (mixedCheck b470 || distinguishes numericPairs b470) = true := by
  rw [show mixedCheck b470 = true from (numericMixedCheck_eq b470).symm.trans (by decide +kernel : numericMixedCheck b470 = true), Bool.true_or]

def b471 : Bucket := ([737, 190, 359], [[4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs471 : b471.2.all (fun w => decide (numericShortKey w = b471.1)) = true := by decide +kernel

private theorem pass471 : (mixedCheck b471 || distinguishes numericPairs b471) = true := by
  rw [show mixedCheck b471 = true from (numericMixedCheck_eq b471).symm.trans (by decide +kernel : numericMixedCheck b471 = true), Bool.true_or]

def b472 : Bucket := ([738, 184, 353], [[5, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs472 : b472.2.all (fun w => decide (numericShortKey w = b472.1)) = true := by decide +kernel

private theorem pass472 : (mixedCheck b472 || distinguishes numericPairs b472) = true := by
  rw [show mixedCheck b472 = true from (numericMixedCheck_eq b472).symm.trans (by decide +kernel : numericMixedCheck b472 = true), Bool.true_or]

def b473 : Bucket := ([738, 211, 410], [[11, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs473 : b473.2.all (fun w => decide (numericShortKey w = b473.1)) = true := by decide +kernel

private theorem pass473 : (mixedCheck b473 || distinguishes numericPairs b473) = true := by
  rw [show mixedCheck b473 = true from (numericMixedCheck_eq b473).symm.trans (by decide +kernel : numericMixedCheck b473 = true), Bool.true_or]

def b474 : Bucket := ([739, 191, 346], [[5, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs474 : b474.2.all (fun w => decide (numericShortKey w = b474.1)) = true := by decide +kernel

private theorem pass474 : (mixedCheck b474 || distinguishes numericPairs b474) = true := by
  rw [show mixedCheck b474 = true from (numericMixedCheck_eq b474).symm.trans (by decide +kernel : numericMixedCheck b474 = true), Bool.true_or]

def b475 : Bucket := ([740, 186, 360], [[4, 4, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs475 : b475.2.all (fun w => decide (numericShortKey w = b475.1)) = true := by decide +kernel

private theorem pass475 : (mixedCheck b475 || distinguishes numericPairs b475) = true := by
  rw [show mixedCheck b475 = true from (numericMixedCheck_eq b475).symm.trans (by decide +kernel : numericMixedCheck b475 = true), Bool.true_or]

def b476 : Bucket := ([741, 193, 358], [[5, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs476 : b476.2.all (fun w => decide (numericShortKey w = b476.1)) = true := by decide +kernel

private theorem pass476 : (mixedCheck b476 || distinguishes numericPairs b476) = true := by
  rw [show mixedCheck b476 = true from (numericMixedCheck_eq b476).symm.trans (by decide +kernel : numericMixedCheck b476 = true), Bool.true_or]

def b477 : Bucket := ([742, 175, 346], [[6, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs477 : b477.2.all (fun w => decide (numericShortKey w = b477.1)) = true := by decide +kernel

private theorem pass477 : (mixedCheck b477 || distinguishes numericPairs b477) = true := by
  rw [show mixedCheck b477 = true from (numericMixedCheck_eq b477).symm.trans (by decide +kernel : numericMixedCheck b477 = true), Bool.true_or]

def b478 : Bucket := ([744, 175, 344], [[5, 3, 3, 3, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs478 : b478.2.all (fun w => decide (numericShortKey w = b478.1)) = true := by decide +kernel

private theorem pass478 : (mixedCheck b478 || distinguishes numericPairs b478) = true := by
  rw [show mixedCheck b478 = true from (numericMixedCheck_eq b478).symm.trans (by decide +kernel : numericMixedCheck b478 = true), Bool.true_or]

def b479 : Bucket := ([744, 193, 349], [[5, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs479 : b479.2.all (fun w => decide (numericShortKey w = b479.1)) = true := by decide +kernel

private theorem pass479 : (mixedCheck b479 || distinguishes numericPairs b479) = true := by
  rw [show mixedCheck b479 = true from (numericMixedCheck_eq b479).symm.trans (by decide +kernel : numericMixedCheck b479 = true), Bool.true_or]

def b480 : Bucket := ([745, 189, 364], [[4, 4, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs480 : b480.2.all (fun w => decide (numericShortKey w = b480.1)) = true := by decide +kernel

private theorem pass480 : (mixedCheck b480 || distinguishes numericPairs b480) = true := by
  rw [show mixedCheck b480 = true from (numericMixedCheck_eq b480).symm.trans (by decide +kernel : numericMixedCheck b480 = true), Bool.true_or]

def b481 : Bucket := ([746, 164, 314], [[5, 4, 3, 3, 3, 3, 3, 3, 1]])

private theorem hs481 : b481.2.all (fun w => decide (numericShortKey w = b481.1)) = true := by decide +kernel

private theorem pass481 : (mixedCheck b481 || distinguishes numericPairs b481) = true := by
  rw [show mixedCheck b481 = true from (numericMixedCheck_eq b481).symm.trans (by decide +kernel : numericMixedCheck b481 = true), Bool.true_or]

def b482 : Bucket := ([746, 169, 317], [[5, 4, 4, 4, 3, 3, 3, 2]])

private theorem hs482 : b482.2.all (fun w => decide (numericShortKey w = b482.1)) = true := by decide +kernel

private theorem pass482 : (mixedCheck b482 || distinguishes numericPairs b482) = true := by
  rw [show mixedCheck b482 = true from (numericMixedCheck_eq b482).symm.trans (by decide +kernel : numericMixedCheck b482 = true), Bool.true_or]

def b483 : Bucket := ([746, 189, 381], [[5, 5, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs483 : b483.2.all (fun w => decide (numericShortKey w = b483.1)) = true := by decide +kernel

private theorem pass483 : (mixedCheck b483 || distinguishes numericPairs b483) = true := by
  rw [show mixedCheck b483 = true from (numericMixedCheck_eq b483).symm.trans (by decide +kernel : numericMixedCheck b483 = true), Bool.true_or]

def b484 : Bucket := ([746, 195, 364], [[5, 5, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs484 : b484.2.all (fun w => decide (numericShortKey w = b484.1)) = true := by decide +kernel

private theorem pass484 : (mixedCheck b484 || distinguishes numericPairs b484) = true := by
  rw [show mixedCheck b484 = true from (numericMixedCheck_eq b484).symm.trans (by decide +kernel : numericMixedCheck b484 = true), Bool.true_or]

def b485 : Bucket := ([748, 179, 350], [[5, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs485 : b485.2.all (fun w => decide (numericShortKey w = b485.1)) = true := by decide +kernel

private theorem pass485 : (mixedCheck b485 || distinguishes numericPairs b485) = true := by
  rw [show mixedCheck b485 = true from (numericMixedCheck_eq b485).symm.trans (by decide +kernel : numericMixedCheck b485 = true), Bool.true_or]

def b486 : Bucket := ([749, 184, 356], [[4, 4, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs486 : b486.2.all (fun w => decide (numericShortKey w = b486.1)) = true := by decide +kernel

private theorem pass486 : (mixedCheck b486 || distinguishes numericPairs b486) = true := by
  rw [show mixedCheck b486 = true from (numericMixedCheck_eq b486).symm.trans (by decide +kernel : numericMixedCheck b486 = true), Bool.true_or]

def b487 : Bucket := ([749, 204, 366], [[8, 8, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs487 : b487.2.all (fun w => decide (numericShortKey w = b487.1)) = true := by decide +kernel

private theorem pass487 : (mixedCheck b487 || distinguishes numericPairs b487) = true := by
  rw [show mixedCheck b487 = true from (numericMixedCheck_eq b487).symm.trans (by decide +kernel : numericMixedCheck b487 = true), Bool.true_or]

def b488 : Bucket := ([750, 178, 355], [[5, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs488 : b488.2.all (fun w => decide (numericShortKey w = b488.1)) = true := by decide +kernel

private theorem pass488 : (mixedCheck b488 || distinguishes numericPairs b488) = true := by
  rw [show mixedCheck b488 = true from (numericMixedCheck_eq b488).symm.trans (by decide +kernel : numericMixedCheck b488 = true), Bool.true_or]

def b489 : Bucket := ([750, 213, 418], [[12, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs489 : b489.2.all (fun w => decide (numericShortKey w = b489.1)) = true := by decide +kernel

private theorem pass489 : (mixedCheck b489 || distinguishes numericPairs b489) = true := by
  rw [show mixedCheck b489 = true from (numericMixedCheck_eq b489).symm.trans (by decide +kernel : numericMixedCheck b489 = true), Bool.true_or]

def b490 : Bucket := ([751, 170, 318], [[5, 4, 4, 4, 4, 3, 2, 2]])

private theorem hs490 : b490.2.all (fun w => decide (numericShortKey w = b490.1)) = true := by decide +kernel

private theorem pass490 : (mixedCheck b490 || distinguishes numericPairs b490) = true := by
  rw [show mixedCheck b490 = true from (numericMixedCheck_eq b490).symm.trans (by decide +kernel : numericMixedCheck b490 = true), Bool.true_or]

def b491 : Bucket := ([751, 176, 340], [[5, 5, 5, 5, 4, 1, 1, 1, 1]])

private theorem hs491 : b491.2.all (fun w => decide (numericShortKey w = b491.1)) = true := by decide +kernel

private theorem pass491 : (mixedCheck b491 || distinguishes numericPairs b491) = true := by
  rw [show mixedCheck b491 = true from (numericMixedCheck_eq b491).symm.trans (by decide +kernel : numericMixedCheck b491 = true), Bool.true_or]

def b492 : Bucket := ([751, 190, 365], [[4, 4, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs492 : b492.2.all (fun w => decide (numericShortKey w = b492.1)) = true := by decide +kernel

private theorem pass492 : (mixedCheck b492 || distinguishes numericPairs b492) = true := by
  rw [show mixedCheck b492 = true from (numericMixedCheck_eq b492).symm.trans (by decide +kernel : numericMixedCheck b492 = true), Bool.true_or]

def b493 : Bucket := ([752, 176, 347], [[5, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs493 : b493.2.all (fun w => decide (numericShortKey w = b493.1)) = true := by decide +kernel

private theorem pass493 : (mixedCheck b493 || distinguishes numericPairs b493) = true := by
  rw [show mixedCheck b493 = true from (numericMixedCheck_eq b493).symm.trans (by decide +kernel : numericMixedCheck b493 = true), Bool.true_or]

def b494 : Bucket := ([754, 202, 380], [[9, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs494 : b494.2.all (fun w => decide (numericShortKey w = b494.1)) = true := by decide +kernel

private theorem pass494 : (mixedCheck b494 || distinguishes numericPairs b494) = true := by
  rw [show mixedCheck b494 = true from (numericMixedCheck_eq b494).symm.trans (by decide +kernel : numericMixedCheck b494 = true), Bool.true_or]

def b495 : Bucket := ([755, 183, 358], [[4, 4, 4, 4, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs495 : b495.2.all (fun w => decide (numericShortKey w = b495.1)) = true := by decide +kernel

private theorem pass495 : (mixedCheck b495 || distinguishes numericPairs b495) = true := by
  rw [show mixedCheck b495 = true from (numericMixedCheck_eq b495).symm.trans (by decide +kernel : numericMixedCheck b495 = true), Bool.true_or]

def b496 : Bucket := ([755, 185, 373], [[5, 4, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs496 : b496.2.all (fun w => decide (numericShortKey w = b496.1)) = true := by decide +kernel

private theorem pass496 : (mixedCheck b496 || distinguishes numericPairs b496) = true := by
  rw [show mixedCheck b496 = true from (numericMixedCheck_eq b496).symm.trans (by decide +kernel : numericMixedCheck b496 = true), Bool.true_or]

def b497 : Bucket := ([756, 166, 320], [[5, 5, 4, 4, 4, 4, 1, 1]])

private theorem hs497 : b497.2.all (fun w => decide (numericShortKey w = b497.1)) = true := by decide +kernel

private theorem pass497 : (mixedCheck b497 || distinguishes numericPairs b497) = true := by
  rw [show mixedCheck b497 = true from (numericMixedCheck_eq b497).symm.trans (by decide +kernel : numericMixedCheck b497 = true), Bool.true_or]

def b498 : Bucket := ([756, 167, 320], [[5, 4, 4, 4, 4, 4, 1, 1, 1]])

private theorem hs498 : b498.2.all (fun w => decide (numericShortKey w = b498.1)) = true := by decide +kernel

private theorem pass498 : (mixedCheck b498 || distinguishes numericPairs b498) = true := by
  rw [show mixedCheck b498 = true from (numericMixedCheck_eq b498).symm.trans (by decide +kernel : numericMixedCheck b498 = true), Bool.true_or]

def b499 : Bucket := ([756, 178, 328], [[5, 5, 5, 5, 2, 2, 2, 2]])

private theorem hs499 : b499.2.all (fun w => decide (numericShortKey w = b499.1)) = true := by decide +kernel

private theorem pass499 : (mixedCheck b499 || distinguishes numericPairs b499) = true := by
  rw [show mixedCheck b499 = true from (numericMixedCheck_eq b499).symm.trans (by decide +kernel : numericMixedCheck b499 = true), Bool.true_or]

def b500 : Bucket := ([756, 187, 360], [[5, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs500 : b500.2.all (fun w => decide (numericShortKey w = b500.1)) = true := by decide +kernel

private theorem pass500 : (mixedCheck b500 || distinguishes numericPairs b500) = true := by
  rw [show mixedCheck b500 = true from (numericMixedCheck_eq b500).symm.trans (by decide +kernel : numericMixedCheck b500 = true), Bool.true_or]

def b501 : Bucket := ([756, 188, 374], [[5, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs501 : b501.2.all (fun w => decide (numericShortKey w = b501.1)) = true := by decide +kernel

private theorem pass501 : (mixedCheck b501 || distinguishes numericPairs b501) = true := by
  rw [show mixedCheck b501 = true from (numericMixedCheck_eq b501).symm.trans (by decide +kernel : numericMixedCheck b501 = true), Bool.true_or]

def b502 : Bucket := ([757, 181, 356], [[4, 4, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1], [4, 4, 4, 3, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs502 : b502.2.all (fun w => decide (numericShortKey w = b502.1)) = true := by decide +kernel

private theorem pass502 : (mixedCheck b502 || distinguishes numericPairs b502) = true := by
  have pass : numericMixedCheck b502 = true :=
    numericMixedCheck_of_doubleton (a := [4, 4, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1]) (b := [4, 4, 4, 3, 3, 2, 2, 2, 2, 1, 1]) rfl
      ((numericEmptyRows_ne_of_return [4, 4, 4, 3, 3, 2, 2, 2, 2, 1, 1] [4, 4, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1] 19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm)
  rw [← numericMixedCheck_eq b502, pass, Bool.true_or]

def b503 : Bucket := ([758, 192, 381], [[7, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs503 : b503.2.all (fun w => decide (numericShortKey w = b503.1)) = true := by decide +kernel

private theorem pass503 : (mixedCheck b503 || distinguishes numericPairs b503) = true := by
  rw [show mixedCheck b503 = true from (numericMixedCheck_eq b503).symm.trans (by decide +kernel : numericMixedCheck b503 = true), Bool.true_or]

def b504 : Bucket := ([759, 184, 371], [[8, 3, 3, 3, 3, 3, 3, 2], [8, 8, 7, 1, 1, 1, 1, 1]])

private theorem hs504 : b504.2.all (fun w => decide (numericShortKey w = b504.1)) = true := by decide +kernel

private theorem pass504 : (mixedCheck b504 || distinguishes numericPairs b504) = true := by
  rw [show mixedCheck b504 = true from (numericMixedCheck_eq b504).symm.trans (by decide +kernel : numericMixedCheck b504 = true), Bool.true_or]

def b505 : Bucket := ([760, 193, 378], [[7, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs505 : b505.2.all (fun w => decide (numericShortKey w = b505.1)) = true := by decide +kernel

private theorem pass505 : (mixedCheck b505 || distinguishes numericPairs b505) = true := by
  rw [show mixedCheck b505 = true from (numericMixedCheck_eq b505).symm.trans (by decide +kernel : numericMixedCheck b505 = true), Bool.true_or]

def b506 : Bucket := ([761, 184, 365], [[4, 4, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs506 : b506.2.all (fun w => decide (numericShortKey w = b506.1)) = true := by decide +kernel

private theorem pass506 : (mixedCheck b506 || distinguishes numericPairs b506) = true := by
  rw [show mixedCheck b506 = true from (numericMixedCheck_eq b506).symm.trans (by decide +kernel : numericMixedCheck b506 = true), Bool.true_or]

def b507 : Bucket := ([762, 172, 324], [[6, 6, 5, 5, 3, 3], [6, 6, 6, 4, 4, 2]])

private theorem hs507 : b507.2.all (fun w => decide (numericShortKey w = b507.1)) = true := by decide +kernel

private theorem pass507 : (mixedCheck b507 || distinguishes numericPairs b507) = true := by
  rw [show mixedCheck b507 = true from (numericMixedCheck_eq b507).symm.trans (by decide +kernel : numericMixedCheck b507 = true), Bool.true_or]

def b508 : Bucket := ([762, 174, 324], [[6, 6, 6, 4, 3, 3]])

private theorem hs508 : b508.2.all (fun w => decide (numericShortKey w = b508.1)) = true := by decide +kernel

private theorem pass508 : (mixedCheck b508 || distinguishes numericPairs b508) = true := by
  rw [show mixedCheck b508 = true from (numericMixedCheck_eq b508).symm.trans (by decide +kernel : numericMixedCheck b508 = true), Bool.true_or]

def b509 : Bucket := ([763, 181, 359], [[4, 4, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1], [4, 4, 4, 3, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs509 : b509.2.all (fun w => decide (numericShortKey w = b509.1)) = true := by decide +kernel

private theorem pass509 : (mixedCheck b509 || distinguishes numericPairs b509) = true := by
  have pass : numericMixedCheck b509 = true :=
    numericMixedCheck_of_doubleton (a := [4, 4, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1]) (b := [4, 4, 4, 3, 3, 3, 2, 2, 1, 1, 1]) rfl
      ((numericEmptyRows_ne_of_return [4, 4, 4, 3, 3, 3, 2, 2, 1, 1, 1] [4, 4, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1] 19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm)
  rw [← numericMixedCheck_eq b509, pass, Bool.true_or]

def b510 : Bucket := ([764, 183, 365], [[4, 4, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs510 : b510.2.all (fun w => decide (numericShortKey w = b510.1)) = true := by decide +kernel

private theorem pass510 : (mixedCheck b510 || distinguishes numericPairs b510) = true := by
  rw [show mixedCheck b510 = true from (numericMixedCheck_eq b510).symm.trans (by decide +kernel : numericMixedCheck b510 = true), Bool.true_or]

def b511 : Bucket := ([766, 188, 369], [[4, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs511 : b511.2.all (fun w => decide (numericShortKey w = b511.1)) = true := by decide +kernel

private theorem pass511 : (mixedCheck b511 || distinguishes numericPairs b511) = true := by
  rw [show mixedCheck b511 = true from (numericMixedCheck_eq b511).symm.trans (by decide +kernel : numericMixedCheck b511 = true), Bool.true_or]

def chunk07 : List Bucket := [b448, b449, b450, b451, b452, b453, b454, b455, b456, b457, b458, b459, b460, b461, b462, b463, b464, b465, b466, b467, b468, b469, b470, b471, b472, b473, b474, b475, b476, b477, b478, b479, b480, b481, b482, b483, b484, b485, b486, b487, b488, b489, b490, b491, b492, b493, b494, b495, b496, b497, b498, b499, b500, b501, b502, b503, b504, b505, b506, b507, b508, b509, b510, b511]

theorem chunk07_checks : chunk07.all (fun g => mixedCheck g || distinguishes numericPairs g) = true := by
  simp only [chunk07, List.all_cons, List.all_nil, Bool.true_and, pass448, pass449, pass450, pass451, pass452, pass453, pass454, pass455, pass456, pass457, pass458, pass459, pass460, pass461, pass462, pass463, pass464, pass465, pass466, pass467, pass468, pass469, pass470, pass471, pass472, pass473, pass474, pass475, pass476, pass477, pass478, pass479, pass480, pass481, pass482, pass483, pass484, pass485, pass486, pass487, pass488, pass489, pass490, pass491, pass492, pass493, pass494, pass495, pass496, pass497, pass498, pass499, pass500, pass501, pass502, pass503, pass504, pass505, pass506, pass507, pass508, pass509, pass510, pass511]

theorem chunk07_keys : chunk07.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk07, List.all_cons, List.all_nil, Bool.true_and, hs448, hs449, hs450, hs451, hs452, hs453, hs454, hs455, hs456, hs457, hs458, hs459, hs460, hs461, hs462, hs463, hs464, hs465, hs466, hs467, hs468, hs469, hs470, hs471, hs472, hs473, hs474, hs475, hs476, hs477, hs478, hs479, hs480, hs481, hs482, hs483, hs484, hs485, hs486, hs487, hs488, hs489, hs490, hs491, hs492, hs493, hs494, hs495, hs496, hs497, hs498, hs499, hs500, hs501, hs502, hs503, hs504, hs505, hs506, hs507, hs508, hs509, hs510, hs511]

end AllDiagrams.NumericCompact28
