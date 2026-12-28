import ReturnFeature

import ListCornerPeriodComparison

import MemoKey

namespace AllDiagrams.NumericCompact37

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b3456 : Bucket := ([3194, 390, 1362], [[13, 5, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1], [13, 10, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3456 : b3456.2.all (fun w => decide (numericShortKey w = b3456.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3456 : (mixedCheck b3456 || distinguishes numericPairs b3456) = true := by
  rw [show mixedCheck b3456 = true from (numericMixedCheck_eq b3456).symm.trans (by decide +kernel : numericMixedCheck b3456 = true), Bool.true_or]

private theorem pass3456 : (mixedCheck b3456 || distinguishes numericPairs b3456 || distinguishes (singletonReturnSignature [32]) b3456) = true := by
  rw [baseline3456, Bool.true_or]

def b3457 : Bucket := ([3195, 326, 1000], [[6, 6, 5, 5, 4, 4, 3, 3, 1]])

private theorem hs3457 : b3457.2.all (fun w => decide (numericShortKey w = b3457.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3457 : (mixedCheck b3457 || distinguishes numericPairs b3457) = true := by
  rw [show mixedCheck b3457 = true from (numericMixedCheck_eq b3457).symm.trans (by decide +kernel : numericMixedCheck b3457 = true), Bool.true_or]

private theorem pass3457 : (mixedCheck b3457 || distinguishes numericPairs b3457 || distinguishes (singletonReturnSignature [32]) b3457) = true := by
  rw [baseline3457, Bool.true_or]

def b3458 : Bucket := ([3195, 348, 1134], [[9, 9, 9, 4, 1, 1, 1, 1, 1, 1]])

private theorem hs3458 : b3458.2.all (fun w => decide (numericShortKey w = b3458.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3458 : (mixedCheck b3458 || distinguishes numericPairs b3458) = true := by
  rw [show mixedCheck b3458 = true from (numericMixedCheck_eq b3458).symm.trans (by decide +kernel : numericMixedCheck b3458 = true), Bool.true_or]

private theorem pass3458 : (mixedCheck b3458 || distinguishes numericPairs b3458 || distinguishes (singletonReturnSignature [32]) b3458) = true := by
  rw [baseline3458, Bool.true_or]

def b3459 : Bucket := ([3195, 365, 1224], [[6, 6, 4, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3459 : b3459.2.all (fun w => decide (numericShortKey w = b3459.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3459 : (mixedCheck b3459 || distinguishes numericPairs b3459) = true := by
  rw [show mixedCheck b3459 = true from (numericMixedCheck_eq b3459).symm.trans (by decide +kernel : numericMixedCheck b3459 = true), Bool.true_or]

private theorem pass3459 : (mixedCheck b3459 || distinguishes numericPairs b3459 || distinguishes (singletonReturnSignature [32]) b3459) = true := by
  rw [baseline3459, Bool.true_or]

def b3460 : Bucket := ([3195, 376, 1226], [[8, 6, 6, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3460 : b3460.2.all (fun w => decide (numericShortKey w = b3460.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3460 : (mixedCheck b3460 || distinguishes numericPairs b3460) = true := by
  rw [show mixedCheck b3460 = true from (numericMixedCheck_eq b3460).symm.trans (by decide +kernel : numericMixedCheck b3460 = true), Bool.true_or]

private theorem pass3460 : (mixedCheck b3460 || distinguishes numericPairs b3460 || distinguishes (singletonReturnSignature [32]) b3460) = true := by
  rw [baseline3460, Bool.true_or]

def b3461 : Bucket := ([3195, 383, 1221], [[9, 9, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3461 : b3461.2.all (fun w => decide (numericShortKey w = b3461.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3461 : (mixedCheck b3461 || distinguishes numericPairs b3461) = true := by
  rw [show mixedCheck b3461 = true from (numericMixedCheck_eq b3461).symm.trans (by decide +kernel : numericMixedCheck b3461 = true), Bool.true_or]

private theorem pass3461 : (mixedCheck b3461 || distinguishes numericPairs b3461 || distinguishes (singletonReturnSignature [32]) b3461) = true := by
  rw [baseline3461, Bool.true_or]

def b3462 : Bucket := ([3195, 399, 1390], [[14, 6, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3462 : b3462.2.all (fun w => decide (numericShortKey w = b3462.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3462 : (mixedCheck b3462 || distinguishes numericPairs b3462) = true := by
  rw [show mixedCheck b3462 = true from (numericMixedCheck_eq b3462).symm.trans (by decide +kernel : numericMixedCheck b3462 = true), Bool.true_or]

private theorem pass3462 : (mixedCheck b3462 || distinguishes numericPairs b3462 || distinguishes (singletonReturnSignature [32]) b3462) = true := by
  rw [baseline3462, Bool.true_or]

def b3463 : Bucket := ([3196, 330, 1032], [[6, 6, 6, 4, 4, 4, 4, 1, 1, 1]])

private theorem hs3463 : b3463.2.all (fun w => decide (numericShortKey w = b3463.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3463 : (mixedCheck b3463 || distinguishes numericPairs b3463) = true := by
  rw [show mixedCheck b3463 = true from (numericMixedCheck_eq b3463).symm.trans (by decide +kernel : numericMixedCheck b3463 = true), Bool.true_or]

private theorem pass3463 : (mixedCheck b3463 || distinguishes numericPairs b3463 || distinguishes (singletonReturnSignature [32]) b3463) = true := by
  rw [baseline3463, Bool.true_or]

def b3464 : Bucket := ([3196, 344, 1110], [[5, 5, 5, 4, 3, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs3464 : b3464.2.all (fun w => decide (numericShortKey w = b3464.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3464 : (mixedCheck b3464 || distinguishes numericPairs b3464) = true := by
  rw [show mixedCheck b3464 = true from (numericMixedCheck_eq b3464).symm.trans (by decide +kernel : numericMixedCheck b3464 = true), Bool.true_or]

private theorem pass3464 : (mixedCheck b3464 || distinguishes numericPairs b3464 || distinguishes (singletonReturnSignature [32]) b3464) = true := by
  rw [baseline3464, Bool.true_or]

def b3465 : Bucket := ([3196, 377, 1213], [[8, 7, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3465 : b3465.2.all (fun w => decide (numericShortKey w = b3465.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3465 : (mixedCheck b3465 || distinguishes numericPairs b3465) = true := by
  rw [show mixedCheck b3465 = true from (numericMixedCheck_eq b3465).symm.trans (by decide +kernel : numericMixedCheck b3465 = true), Bool.true_or]

private theorem pass3465 : (mixedCheck b3465 || distinguishes numericPairs b3465 || distinguishes (singletonReturnSignature [32]) b3465) = true := by
  rw [baseline3465, Bool.true_or]

def b3466 : Bucket := ([3197, 393, 1407], [[12, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3466 : b3466.2.all (fun w => decide (numericShortKey w = b3466.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3466 : (mixedCheck b3466 || distinguishes numericPairs b3466) = true := by
  rw [show mixedCheck b3466 = true from (numericMixedCheck_eq b3466).symm.trans (by decide +kernel : numericMixedCheck b3466 = true), Bool.true_or]

private theorem pass3466 : (mixedCheck b3466 || distinguishes numericPairs b3466 || distinguishes (singletonReturnSignature [32]) b3466) = true := by
  rw [baseline3466, Bool.true_or]

def b3467 : Bucket := ([3199, 364, 1186], [[8, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3467 : b3467.2.all (fun w => decide (numericShortKey w = b3467.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3467 : (mixedCheck b3467 || distinguishes numericPairs b3467) = true := by
  rw [show mixedCheck b3467 = true from (numericMixedCheck_eq b3467).symm.trans (by decide +kernel : numericMixedCheck b3467 = true), Bool.true_or]

private theorem pass3467 : (mixedCheck b3467 || distinguishes numericPairs b3467 || distinguishes (singletonReturnSignature [32]) b3467) = true := by
  rw [baseline3467, Bool.true_or]

def b3468 : Bucket := ([3199, 370, 1241], [[6, 6, 5, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3468 : b3468.2.all (fun w => decide (numericShortKey w = b3468.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3468 : (mixedCheck b3468 || distinguishes numericPairs b3468) = true := by
  rw [show mixedCheck b3468 = true from (numericMixedCheck_eq b3468).symm.trans (by decide +kernel : numericMixedCheck b3468 = true), Bool.true_or]

private theorem pass3468 : (mixedCheck b3468 || distinguishes numericPairs b3468 || distinguishes (singletonReturnSignature [32]) b3468) = true := by
  rw [baseline3468, Bool.true_or]

def b3469 : Bucket := ([3199, 391, 1366], [[11, 6, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3469 : b3469.2.all (fun w => decide (numericShortKey w = b3469.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3469 : (mixedCheck b3469 || distinguishes numericPairs b3469) = true := by
  rw [show mixedCheck b3469 = true from (numericMixedCheck_eq b3469).symm.trans (by decide +kernel : numericMixedCheck b3469 = true), Bool.true_or]

private theorem pass3469 : (mixedCheck b3469 || distinguishes numericPairs b3469 || distinguishes (singletonReturnSignature [32]) b3469) = true := by
  rw [baseline3469, Bool.true_or]

def b3470 : Bucket := ([3200, 357, 1159], [[5, 5, 4, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3470 : b3470.2.all (fun w => decide (numericShortKey w = b3470.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3470 : (mixedCheck b3470 || distinguishes numericPairs b3470) = true := by
  rw [show mixedCheck b3470 = true from (numericMixedCheck_eq b3470).symm.trans (by decide +kernel : numericMixedCheck b3470 = true), Bool.true_or]

private theorem pass3470 : (mixedCheck b3470 || distinguishes numericPairs b3470 || distinguishes (singletonReturnSignature [32]) b3470) = true := by
  rw [baseline3470, Bool.true_or]

def b3471 : Bucket := ([3200, 365, 1226], [[8, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3471 : b3471.2.all (fun w => decide (numericShortKey w = b3471.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3471 : (mixedCheck b3471 || distinguishes numericPairs b3471) = true := by
  rw [show mixedCheck b3471 = true from (numericMixedCheck_eq b3471).symm.trans (by decide +kernel : numericMixedCheck b3471 = true), Bool.true_or]

private theorem pass3471 : (mixedCheck b3471 || distinguishes numericPairs b3471 || distinguishes (singletonReturnSignature [32]) b3471) = true := by
  rw [baseline3471, Bool.true_or]

def b3472 : Bucket := ([3201, 349, 1123], [[5, 5, 5, 5, 4, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs3472 : b3472.2.all (fun w => decide (numericShortKey w = b3472.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3472 : (mixedCheck b3472 || distinguishes numericPairs b3472) = true := by
  rw [show mixedCheck b3472 = true from (numericMixedCheck_eq b3472).symm.trans (by decide +kernel : numericMixedCheck b3472 = true), Bool.true_or]

private theorem pass3472 : (mixedCheck b3472 || distinguishes numericPairs b3472 || distinguishes (singletonReturnSignature [32]) b3472) = true := by
  rw [baseline3472, Bool.true_or]

def b3473 : Bucket := ([3201, 358, 1159], [[5, 5, 5, 5, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3473 : b3473.2.all (fun w => decide (numericShortKey w = b3473.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3473 : (mixedCheck b3473 || distinguishes numericPairs b3473) = true := by
  rw [show mixedCheck b3473 = true from (numericMixedCheck_eq b3473).symm.trans (by decide +kernel : numericMixedCheck b3473 = true), Bool.true_or]

private theorem pass3473 : (mixedCheck b3473 || distinguishes numericPairs b3473 || distinguishes (singletonReturnSignature [32]) b3473) = true := by
  rw [baseline3473, Bool.true_or]

def b3474 : Bucket := ([3201, 358, 1165], [[6, 5, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3474 : b3474.2.all (fun w => decide (numericShortKey w = b3474.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3474 : (mixedCheck b3474 || distinguishes numericPairs b3474) = true := by
  rw [show mixedCheck b3474 = true from (numericMixedCheck_eq b3474).symm.trans (by decide +kernel : numericMixedCheck b3474 = true), Bool.true_or]

private theorem pass3474 : (mixedCheck b3474 || distinguishes numericPairs b3474 || distinguishes (singletonReturnSignature [32]) b3474) = true := by
  rw [baseline3474, Bool.true_or]

def b3475 : Bucket := ([3201, 370, 1216], [[8, 5, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3475 : b3475.2.all (fun w => decide (numericShortKey w = b3475.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3475 : (mixedCheck b3475 || distinguishes numericPairs b3475) = true := by
  rw [show mixedCheck b3475 = true from (numericMixedCheck_eq b3475).symm.trans (by decide +kernel : numericMixedCheck b3475 = true), Bool.true_or]

private theorem pass3475 : (mixedCheck b3475 || distinguishes numericPairs b3475 || distinguishes (singletonReturnSignature [32]) b3475) = true := by
  rw [baseline3475, Bool.true_or]

def b3476 : Bucket := ([3201, 379, 1356], [[10, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs3476 : b3476.2.all (fun w => decide (numericShortKey w = b3476.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3476 : (mixedCheck b3476 || distinguishes numericPairs b3476) = true := by
  rw [show mixedCheck b3476 = true from (numericMixedCheck_eq b3476).symm.trans (by decide +kernel : numericMixedCheck b3476 = true), Bool.true_or]

private theorem pass3476 : (mixedCheck b3476 || distinguishes numericPairs b3476 || distinguishes (singletonReturnSignature [32]) b3476) = true := by
  rw [baseline3476, Bool.true_or]

def b3477 : Bucket := ([3203, 355, 1151], [[10, 9, 9, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3477 : b3477.2.all (fun w => decide (numericShortKey w = b3477.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3477 : (mixedCheck b3477 || distinguishes numericPairs b3477) = true := by
  rw [show mixedCheck b3477 = true from (numericMixedCheck_eq b3477).symm.trans (by decide +kernel : numericMixedCheck b3477 = true), Bool.true_or]

private theorem pass3477 : (mixedCheck b3477 || distinguishes numericPairs b3477 || distinguishes (singletonReturnSignature [32]) b3477) = true := by
  rw [baseline3477, Bool.true_or]

def b3478 : Bucket := ([3204, 331, 1020], [[6, 6, 5, 5, 5, 3, 3, 2, 2]])

private theorem hs3478 : b3478.2.all (fun w => decide (numericShortKey w = b3478.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3478 : (mixedCheck b3478 || distinguishes numericPairs b3478) = true := by
  rw [show mixedCheck b3478 = true from (numericMixedCheck_eq b3478).symm.trans (by decide +kernel : numericMixedCheck b3478 = true), Bool.true_or]

private theorem pass3478 : (mixedCheck b3478 || distinguishes numericPairs b3478 || distinguishes (singletonReturnSignature [32]) b3478) = true := by
  rw [baseline3478, Bool.true_or]

def b3479 : Bucket := ([3205, 358, 1169], [[5, 5, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3479 : b3479.2.all (fun w => decide (numericShortKey w = b3479.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3479 : (mixedCheck b3479 || distinguishes numericPairs b3479) = true := by
  rw [show mixedCheck b3479 = true from (numericMixedCheck_eq b3479).symm.trans (by decide +kernel : numericMixedCheck b3479 = true), Bool.true_or]

private theorem pass3479 : (mixedCheck b3479 || distinguishes numericPairs b3479 || distinguishes (singletonReturnSignature [32]) b3479) = true := by
  rw [baseline3479, Bool.true_or]

def b3480 : Bucket := ([3205, 387, 1385], [[12, 3, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs3480 : b3480.2.all (fun w => decide (numericShortKey w = b3480.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3480 : (mixedCheck b3480 || distinguishes numericPairs b3480) = true := by
  rw [show mixedCheck b3480 = true from (numericMixedCheck_eq b3480).symm.trans (by decide +kernel : numericMixedCheck b3480 = true), Bool.true_or]

private theorem pass3480 : (mixedCheck b3480 || distinguishes numericPairs b3480 || distinguishes (singletonReturnSignature [32]) b3480) = true := by
  rw [baseline3480, Bool.true_or]

def b3481 : Bucket := ([3207, 341, 1091], [[5, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs3481 : b3481.2.all (fun w => decide (numericShortKey w = b3481.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3481 : (mixedCheck b3481 || distinguishes numericPairs b3481) = true := by
  rw [show mixedCheck b3481 = true from (numericMixedCheck_eq b3481).symm.trans (by decide +kernel : numericMixedCheck b3481 = true), Bool.true_or]

private theorem pass3481 : (mixedCheck b3481 || distinguishes numericPairs b3481 || distinguishes (singletonReturnSignature [32]) b3481) = true := by
  rw [baseline3481, Bool.true_or]

def b3482 : Bucket := ([3209, 335, 1041], [[6, 6, 6, 5, 4, 4, 2, 2, 2]])

private theorem hs3482 : b3482.2.all (fun w => decide (numericShortKey w = b3482.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3482 : (mixedCheck b3482 || distinguishes numericPairs b3482) = true := by
  rw [show mixedCheck b3482 = true from (numericMixedCheck_eq b3482).symm.trans (by decide +kernel : numericMixedCheck b3482 = true), Bool.true_or]

private theorem pass3482 : (mixedCheck b3482 || distinguishes numericPairs b3482 || distinguishes (singletonReturnSignature [32]) b3482) = true := by
  rw [baseline3482, Bool.true_or]

def b3483 : Bucket := ([3210, 325, 1001], [[7, 7, 7, 6, 5, 3, 1, 1]])

private theorem hs3483 : b3483.2.all (fun w => decide (numericShortKey w = b3483.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3483 : (mixedCheck b3483 || distinguishes numericPairs b3483) = true := by
  rw [show mixedCheck b3483 = true from (numericMixedCheck_eq b3483).symm.trans (by decide +kernel : numericMixedCheck b3483 = true), Bool.true_or]

private theorem pass3483 : (mixedCheck b3483 || distinguishes numericPairs b3483 || distinguishes (singletonReturnSignature [32]) b3483) = true := by
  rw [baseline3483, Bool.true_or]

def b3484 : Bucket := ([3210, 337, 1092], [[8, 4, 4, 4, 3, 3, 3, 3, 3, 2]])

private theorem hs3484 : b3484.2.all (fun w => decide (numericShortKey w = b3484.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3484 : (mixedCheck b3484 || distinguishes numericPairs b3484) = true := by
  rw [show mixedCheck b3484 = true from (numericMixedCheck_eq b3484).symm.trans (by decide +kernel : numericMixedCheck b3484 = true), Bool.true_or]

private theorem pass3484 : (mixedCheck b3484 || distinguishes numericPairs b3484 || distinguishes (singletonReturnSignature [32]) b3484) = true := by
  rw [baseline3484, Bool.true_or]

def b3485 : Bucket := ([3210, 396, 1412], [[13, 8, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3485 : b3485.2.all (fun w => decide (numericShortKey w = b3485.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3485 : (mixedCheck b3485 || distinguishes numericPairs b3485) = true := by
  rw [show mixedCheck b3485 = true from (numericMixedCheck_eq b3485).symm.trans (by decide +kernel : numericMixedCheck b3485 = true), Bool.true_or]

private theorem pass3485 : (mixedCheck b3485 || distinguishes numericPairs b3485 || distinguishes (singletonReturnSignature [32]) b3485) = true := by
  rw [baseline3485, Bool.true_or]

def b3486 : Bucket := ([3210, 396, 1416], [[13, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3486 : b3486.2.all (fun w => decide (numericShortKey w = b3486.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3486 : (mixedCheck b3486 || distinguishes numericPairs b3486) = true := by
  rw [show mixedCheck b3486 = true from (numericMixedCheck_eq b3486).symm.trans (by decide +kernel : numericMixedCheck b3486 = true), Bool.true_or]

private theorem pass3486 : (mixedCheck b3486 || distinguishes numericPairs b3486 || distinguishes (singletonReturnSignature [32]) b3486) = true := by
  rw [baseline3486, Bool.true_or]

def b3487 : Bucket := ([3211, 325, 1000], [[6, 6, 5, 5, 5, 4, 3, 2, 1]])

private theorem hs3487 : b3487.2.all (fun w => decide (numericShortKey w = b3487.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3487 : (mixedCheck b3487 || distinguishes numericPairs b3487) = true := by
  rw [show mixedCheck b3487 = true from (numericMixedCheck_eq b3487).symm.trans (by decide +kernel : numericMixedCheck b3487 = true), Bool.true_or]

private theorem pass3487 : (mixedCheck b3487 || distinguishes numericPairs b3487 || distinguishes (singletonReturnSignature [32]) b3487) = true := by
  rw [baseline3487, Bool.true_or]

def b3488 : Bucket := ([3212, 373, 1225], [[7, 7, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3488 : b3488.2.all (fun w => decide (numericShortKey w = b3488.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3488 : (mixedCheck b3488 || distinguishes numericPairs b3488) = true := by
  rw [show mixedCheck b3488 = true from (numericMixedCheck_eq b3488).symm.trans (by decide +kernel : numericMixedCheck b3488 = true), Bool.true_or]

private theorem pass3488 : (mixedCheck b3488 || distinguishes numericPairs b3488 || distinguishes (singletonReturnSignature [32]) b3488) = true := by
  rw [baseline3488, Bool.true_or]

def b3489 : Bucket := ([3213, 320, 982], [[7, 7, 6, 6, 6, 2, 2, 1]])

private theorem hs3489 : b3489.2.all (fun w => decide (numericShortKey w = b3489.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3489 : (mixedCheck b3489 || distinguishes numericPairs b3489) = true := by
  rw [show mixedCheck b3489 = true from (numericMixedCheck_eq b3489).symm.trans (by decide +kernel : numericMixedCheck b3489 = true), Bool.true_or]

private theorem pass3489 : (mixedCheck b3489 || distinguishes numericPairs b3489 || distinguishes (singletonReturnSignature [32]) b3489) = true := by
  rw [baseline3489, Bool.true_or]

def b3490 : Bucket := ([3213, 334, 1062], [[6, 4, 4, 4, 3, 3, 3, 3, 2, 2, 2, 1]])

private theorem hs3490 : b3490.2.all (fun w => decide (numericShortKey w = b3490.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3490 : (mixedCheck b3490 || distinguishes numericPairs b3490) = true := by
  rw [show mixedCheck b3490 = true from (numericMixedCheck_eq b3490).symm.trans (by decide +kernel : numericMixedCheck b3490 = true), Bool.true_or]

private theorem pass3490 : (mixedCheck b3490 || distinguishes numericPairs b3490 || distinguishes (singletonReturnSignature [32]) b3490) = true := by
  rw [baseline3490, Bool.true_or]

def b3491 : Bucket := ([3213, 340, 1085], [[7, 4, 4, 4, 4, 4, 2, 2, 2, 2, 2]])

private theorem hs3491 : b3491.2.all (fun w => decide (numericShortKey w = b3491.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3491 : (mixedCheck b3491 || distinguishes numericPairs b3491) = true := by
  rw [show mixedCheck b3491 = true from (numericMixedCheck_eq b3491).symm.trans (by decide +kernel : numericMixedCheck b3491 = true), Bool.true_or]

private theorem pass3491 : (mixedCheck b3491 || distinguishes numericPairs b3491 || distinguishes (singletonReturnSignature [32]) b3491) = true := by
  rw [baseline3491, Bool.true_or]

def b3492 : Bucket := ([3213, 341, 1113], [[7, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs3492 : b3492.2.all (fun w => decide (numericShortKey w = b3492.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3492 : (mixedCheck b3492 || distinguishes numericPairs b3492) = true := by
  rw [show mixedCheck b3492 = true from (numericMixedCheck_eq b3492).symm.trans (by decide +kernel : numericMixedCheck b3492 = true), Bool.true_or]

private theorem pass3492 : (mixedCheck b3492 || distinguishes numericPairs b3492 || distinguishes (singletonReturnSignature [32]) b3492) = true := by
  rw [baseline3492, Bool.true_or]

def b3493 : Bucket := ([3214, 348, 1136], [[6, 6, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs3493 : b3493.2.all (fun w => decide (numericShortKey w = b3493.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3493 : (mixedCheck b3493 || distinguishes numericPairs b3493) = true := by
  rw [show mixedCheck b3493 = true from (numericMixedCheck_eq b3493).symm.trans (by decide +kernel : numericMixedCheck b3493 = true), Bool.true_or]

private theorem pass3493 : (mixedCheck b3493 || distinguishes numericPairs b3493 || distinguishes (singletonReturnSignature [32]) b3493) = true := by
  rw [baseline3493, Bool.true_or]

def b3494 : Bucket := ([3215, 355, 1161], [[6, 4, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3494 : b3494.2.all (fun w => decide (numericShortKey w = b3494.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3494 : (mixedCheck b3494 || distinguishes numericPairs b3494) = true := by
  rw [show mixedCheck b3494 = true from (numericMixedCheck_eq b3494).symm.trans (by decide +kernel : numericMixedCheck b3494 = true), Bool.true_or]

private theorem pass3494 : (mixedCheck b3494 || distinguishes numericPairs b3494 || distinguishes (singletonReturnSignature [32]) b3494) = true := by
  rw [baseline3494, Bool.true_or]

def b3495 : Bucket := ([3215, 380, 1246], [[8, 7, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3495 : b3495.2.all (fun w => decide (numericShortKey w = b3495.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3495 : (mixedCheck b3495 || distinguishes numericPairs b3495) = true := by
  rw [show mixedCheck b3495 = true from (numericMixedCheck_eq b3495).symm.trans (by decide +kernel : numericMixedCheck b3495 = true), Bool.true_or]

private theorem pass3495 : (mixedCheck b3495 || distinguishes numericPairs b3495 || distinguishes (singletonReturnSignature [32]) b3495) = true := by
  rw [baseline3495, Bool.true_or]

def b3496 : Bucket := ([3215, 382, 1280], [[9, 5, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3496 : b3496.2.all (fun w => decide (numericShortKey w = b3496.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3496 : (mixedCheck b3496 || distinguishes numericPairs b3496) = true := by
  rw [show mixedCheck b3496 = true from (numericMixedCheck_eq b3496).symm.trans (by decide +kernel : numericMixedCheck b3496 = true), Bool.true_or]

private theorem pass3496 : (mixedCheck b3496 || distinguishes numericPairs b3496 || distinguishes (singletonReturnSignature [32]) b3496) = true := by
  rw [baseline3496, Bool.true_or]

def b3497 : Bucket := ([3215, 383, 1370], [[11, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs3497 : b3497.2.all (fun w => decide (numericShortKey w = b3497.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3497 : (mixedCheck b3497 || distinguishes numericPairs b3497) = true := by
  rw [show mixedCheck b3497 = true from (numericMixedCheck_eq b3497).symm.trans (by decide +kernel : numericMixedCheck b3497 = true), Bool.true_or]

private theorem pass3497 : (mixedCheck b3497 || distinguishes numericPairs b3497 || distinguishes (singletonReturnSignature [32]) b3497) = true := by
  rw [baseline3497, Bool.true_or]

def b3498 : Bucket := ([3215, 391, 1400], [[12, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs3498 : b3498.2.all (fun w => decide (numericShortKey w = b3498.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3498 : (mixedCheck b3498 || distinguishes numericPairs b3498) = true := by
  rw [show mixedCheck b3498 = true from (numericMixedCheck_eq b3498).symm.trans (by decide +kernel : numericMixedCheck b3498 = true), Bool.true_or]

private theorem pass3498 : (mixedCheck b3498 || distinguishes numericPairs b3498 || distinguishes (singletonReturnSignature [32]) b3498) = true := by
  rw [baseline3498, Bool.true_or]

def b3499 : Bucket := ([3215, 399, 1398], [[14, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3499 : b3499.2.all (fun w => decide (numericShortKey w = b3499.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3499 : (mixedCheck b3499 || distinguishes numericPairs b3499) = true := by
  rw [show mixedCheck b3499 = true from (numericMixedCheck_eq b3499).symm.trans (by decide +kernel : numericMixedCheck b3499 = true), Bool.true_or]

private theorem pass3499 : (mixedCheck b3499 || distinguishes numericPairs b3499 || distinguishes (singletonReturnSignature [32]) b3499) = true := by
  rw [baseline3499, Bool.true_or]

def b3500 : Bucket := ([3216, 336, 1051], [[6, 6, 6, 6, 5, 2, 2, 2, 1, 1]])

private theorem hs3500 : b3500.2.all (fun w => decide (numericShortKey w = b3500.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3500 : (mixedCheck b3500 || distinguishes numericPairs b3500) = true := by
  rw [show mixedCheck b3500 = true from (numericMixedCheck_eq b3500).symm.trans (by decide +kernel : numericMixedCheck b3500 = true), Bool.true_or]

private theorem pass3500 : (mixedCheck b3500 || distinguishes numericPairs b3500 || distinguishes (singletonReturnSignature [32]) b3500) = true := by
  rw [baseline3500, Bool.true_or]

def b3501 : Bucket := ([3216, 350, 1148], [[9, 7, 7, 7, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3501 : b3501.2.all (fun w => decide (numericShortKey w = b3501.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3501 : (mixedCheck b3501 || distinguishes numericPairs b3501) = true := by
  rw [show mixedCheck b3501 = true from (numericMixedCheck_eq b3501).symm.trans (by decide +kernel : numericMixedCheck b3501 = true), Bool.true_or]

private theorem pass3501 : (mixedCheck b3501 || distinguishes numericPairs b3501 || distinguishes (singletonReturnSignature [32]) b3501) = true := by
  rw [baseline3501, Bool.true_or]

def b3502 : Bucket := ([3216, 355, 1167], [[5, 5, 5, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs3502 : b3502.2.all (fun w => decide (numericShortKey w = b3502.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3502 : (mixedCheck b3502 || distinguishes numericPairs b3502) = true := by
  rw [show mixedCheck b3502 = true from (numericMixedCheck_eq b3502).symm.trans (by decide +kernel : numericMixedCheck b3502 = true), Bool.true_or]

private theorem pass3502 : (mixedCheck b3502 || distinguishes numericPairs b3502 || distinguishes (singletonReturnSignature [32]) b3502) = true := by
  rw [baseline3502, Bool.true_or]

def b3503 : Bucket := ([3217, 377, 1226], [[8, 6, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3503 : b3503.2.all (fun w => decide (numericShortKey w = b3503.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3503 : (mixedCheck b3503 || distinguishes numericPairs b3503) = true := by
  rw [show mixedCheck b3503 = true from (numericMixedCheck_eq b3503).symm.trans (by decide +kernel : numericMixedCheck b3503 = true), Bool.true_or]

private theorem pass3503 : (mixedCheck b3503 || distinguishes numericPairs b3503 || distinguishes (singletonReturnSignature [32]) b3503) = true := by
  rw [baseline3503, Bool.true_or]

def b3504 : Bucket := ([3217, 396, 1379], [[12, 8, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3504 : b3504.2.all (fun w => decide (numericShortKey w = b3504.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3504 : (mixedCheck b3504 || distinguishes numericPairs b3504) = true := by
  rw [show mixedCheck b3504 = true from (numericMixedCheck_eq b3504).symm.trans (by decide +kernel : numericMixedCheck b3504 = true), Bool.true_or]

private theorem pass3504 : (mixedCheck b3504 || distinguishes numericPairs b3504 || distinguishes (singletonReturnSignature [32]) b3504) = true := by
  rw [baseline3504, Bool.true_or]

def b3505 : Bucket := ([3219, 356, 1151], [[6, 4, 4, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3505 : b3505.2.all (fun w => decide (numericShortKey w = b3505.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3505 : (mixedCheck b3505 || distinguishes numericPairs b3505) = true := by
  rw [show mixedCheck b3505 = true from (numericMixedCheck_eq b3505).symm.trans (by decide +kernel : numericMixedCheck b3505 = true), Bool.true_or]

private theorem pass3505 : (mixedCheck b3505 || distinguishes numericPairs b3505 || distinguishes (singletonReturnSignature [32]) b3505) = true := by
  rw [baseline3505, Bool.true_or]

def b3506 : Bucket := ([3220, 318, 971], [[7, 6, 5, 5, 5, 5, 2, 2]])

private theorem hs3506 : b3506.2.all (fun w => decide (numericShortKey w = b3506.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3506 : (mixedCheck b3506 || distinguishes numericPairs b3506) = true := by
  rw [show mixedCheck b3506 = true from (numericMixedCheck_eq b3506).symm.trans (by decide +kernel : numericMixedCheck b3506 = true), Bool.true_or]

private theorem pass3506 : (mixedCheck b3506 || distinguishes numericPairs b3506 || distinguishes (singletonReturnSignature [32]) b3506) = true := by
  rw [baseline3506, Bool.true_or]

def b3507 : Bucket := ([3220, 332, 1020], [[6, 6, 6, 6, 4, 3, 3, 2, 1]])

private theorem hs3507 : b3507.2.all (fun w => decide (numericShortKey w = b3507.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3507 : (mixedCheck b3507 || distinguishes numericPairs b3507) = true := by
  rw [show mixedCheck b3507 = true from (numericMixedCheck_eq b3507).symm.trans (by decide +kernel : numericMixedCheck b3507 = true), Bool.true_or]

private theorem pass3507 : (mixedCheck b3507 || distinguishes numericPairs b3507 || distinguishes (singletonReturnSignature [32]) b3507) = true := by
  rw [baseline3507, Bool.true_or]

def b3508 : Bucket := ([3220, 360, 1159], [[7, 5, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3508 : b3508.2.all (fun w => decide (numericShortKey w = b3508.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3508 : (mixedCheck b3508 || distinguishes numericPairs b3508) = true := by
  rw [show mixedCheck b3508 = true from (numericMixedCheck_eq b3508).symm.trans (by decide +kernel : numericMixedCheck b3508 = true), Bool.true_or]

private theorem pass3508 : (mixedCheck b3508 || distinguishes numericPairs b3508 || distinguishes (singletonReturnSignature [32]) b3508) = true := by
  rw [baseline3508, Bool.true_or]

def b3509 : Bucket := ([3220, 364, 1156], [[6, 6, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3509 : b3509.2.all (fun w => decide (numericShortKey w = b3509.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3509 : (mixedCheck b3509 || distinguishes numericPairs b3509) = true := by
  rw [show mixedCheck b3509 = true from (numericMixedCheck_eq b3509).symm.trans (by decide +kernel : numericMixedCheck b3509 = true), Bool.true_or]

private theorem pass3509 : (mixedCheck b3509 || distinguishes numericPairs b3509 || distinguishes (singletonReturnSignature [32]) b3509) = true := by
  rw [baseline3509, Bool.true_or]

def b3510 : Bucket := ([3220, 374, 1261], [[9, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3510 : b3510.2.all (fun w => decide (numericShortKey w = b3510.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3510 : (mixedCheck b3510 || distinguishes numericPairs b3510) = true := by
  rw [show mixedCheck b3510 = true from (numericMixedCheck_eq b3510).symm.trans (by decide +kernel : numericMixedCheck b3510 = true), Bool.true_or]

private theorem pass3510 : (mixedCheck b3510 || distinguishes numericPairs b3510 || distinguishes (singletonReturnSignature [32]) b3510) = true := by
  rw [baseline3510, Bool.true_or]

def b3511 : Bucket := ([3220, 379, 1226], [[9, 6, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3511 : b3511.2.all (fun w => decide (numericShortKey w = b3511.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3511 : (mixedCheck b3511 || distinguishes numericPairs b3511) = true := by
  rw [show mixedCheck b3511 = true from (numericMixedCheck_eq b3511).symm.trans (by decide +kernel : numericMixedCheck b3511 = true), Bool.true_or]

private theorem pass3511 : (mixedCheck b3511 || distinguishes numericPairs b3511 || distinguishes (singletonReturnSignature [32]) b3511) = true := by
  rw [baseline3511, Bool.true_or]

def b3512 : Bucket := ([3220, 385, 1246], [[10, 8, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3512 : b3512.2.all (fun w => decide (numericShortKey w = b3512.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3512 : (mixedCheck b3512 || distinguishes numericPairs b3512) = true := by
  rw [show mixedCheck b3512 = true from (numericMixedCheck_eq b3512).symm.trans (by decide +kernel : numericMixedCheck b3512 = true), Bool.true_or]

private theorem pass3512 : (mixedCheck b3512 || distinguishes numericPairs b3512 || distinguishes (singletonReturnSignature [32]) b3512) = true := by
  rw [baseline3512, Bool.true_or]

def b3513 : Bucket := ([3220, 386, 1344], [[11, 8, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs3513 : b3513.2.all (fun w => decide (numericShortKey w = b3513.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3513 : (mixedCheck b3513 || distinguishes numericPairs b3513) = true := by
  rw [show mixedCheck b3513 = true from (numericMixedCheck_eq b3513).symm.trans (by decide +kernel : numericMixedCheck b3513 = true), Bool.true_or]

private theorem pass3513 : (mixedCheck b3513 || distinguishes numericPairs b3513 || distinguishes (singletonReturnSignature [32]) b3513) = true := by
  rw [baseline3513, Bool.true_or]

def b3514 : Bucket := ([3221, 348, 1143], [[6, 5, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs3514 : b3514.2.all (fun w => decide (numericShortKey w = b3514.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3514 : (mixedCheck b3514 || distinguishes numericPairs b3514) = true := by
  rw [show mixedCheck b3514 = true from (numericMixedCheck_eq b3514).symm.trans (by decide +kernel : numericMixedCheck b3514 = true), Bool.true_or]

private theorem pass3514 : (mixedCheck b3514 || distinguishes numericPairs b3514 || distinguishes (singletonReturnSignature [32]) b3514) = true := by
  rw [baseline3514, Bool.true_or]

def b3515 : Bucket := ([3221, 390, 1365], [[10, 9, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs3515 : b3515.2.all (fun w => decide (numericShortKey w = b3515.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3515 : (mixedCheck b3515 || distinguishes numericPairs b3515) = true := by
  rw [show mixedCheck b3515 = true from (numericMixedCheck_eq b3515).symm.trans (by decide +kernel : numericMixedCheck b3515 = true), Bool.true_or]

private theorem pass3515 : (mixedCheck b3515 || distinguishes numericPairs b3515 || distinguishes (singletonReturnSignature [32]) b3515) = true := by
  rw [baseline3515, Bool.true_or]

def b3516 : Bucket := ([3222, 389, 1355], [[11, 10, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs3516 : b3516.2.all (fun w => decide (numericShortKey w = b3516.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3516 : (mixedCheck b3516 || distinguishes numericPairs b3516) = true := by
  rw [show mixedCheck b3516 = true from (numericMixedCheck_eq b3516).symm.trans (by decide +kernel : numericMixedCheck b3516 = true), Bool.true_or]

private theorem pass3516 : (mixedCheck b3516 || distinguishes numericPairs b3516 || distinguishes (singletonReturnSignature [32]) b3516) = true := by
  rw [baseline3516, Bool.true_or]

def b3517 : Bucket := ([3223, 369, 1245], [[8, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3517 : b3517.2.all (fun w => decide (numericShortKey w = b3517.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3517 : (mixedCheck b3517 || distinguishes numericPairs b3517) = true := by
  rw [show mixedCheck b3517 = true from (numericMixedCheck_eq b3517).symm.trans (by decide +kernel : numericMixedCheck b3517 = true), Bool.true_or]

private theorem pass3517 : (mixedCheck b3517 || distinguishes numericPairs b3517 || distinguishes (singletonReturnSignature [32]) b3517) = true := by
  rw [baseline3517, Bool.true_or]

def b3518 : Bucket := ([3224, 347, 1116], [[5, 5, 5, 4, 3, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs3518 : b3518.2.all (fun w => decide (numericShortKey w = b3518.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3518 : (mixedCheck b3518 || distinguishes numericPairs b3518) = true := by
  rw [show mixedCheck b3518 = true from (numericMixedCheck_eq b3518).symm.trans (by decide +kernel : numericMixedCheck b3518 = true), Bool.true_or]

private theorem pass3518 : (mixedCheck b3518 || distinguishes numericPairs b3518 || distinguishes (singletonReturnSignature [32]) b3518) = true := by
  rw [baseline3518, Bool.true_or]

def b3519 : Bucket := ([3224, 358, 1172], [[5, 5, 5, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs3519 : b3519.2.all (fun w => decide (numericShortKey w = b3519.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3519 : (mixedCheck b3519 || distinguishes numericPairs b3519) = true := by
  rw [show mixedCheck b3519 = true from (numericMixedCheck_eq b3519).symm.trans (by decide +kernel : numericMixedCheck b3519 = true), Bool.true_or]

private theorem pass3519 : (mixedCheck b3519 || distinguishes numericPairs b3519 || distinguishes (singletonReturnSignature [32]) b3519) = true := by
  rw [baseline3519, Bool.true_or]

def b3520 : Bucket := ([3226, 339, 1099], [[6, 5, 3, 3, 3, 3, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs3520 : b3520.2.all (fun w => decide (numericShortKey w = b3520.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3520 : (mixedCheck b3520 || distinguishes numericPairs b3520) = true := by
  rw [show mixedCheck b3520 = true from (numericMixedCheck_eq b3520).symm.trans (by decide +kernel : numericMixedCheck b3520 = true), Bool.true_or]

private theorem pass3520 : (mixedCheck b3520 || distinguishes numericPairs b3520 || distinguishes (singletonReturnSignature [32]) b3520) = true := by
  rw [baseline3520, Bool.true_or]

def b3521 : Bucket := ([3226, 344, 1124], [[6, 4, 3, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs3521 : b3521.2.all (fun w => decide (numericShortKey w = b3521.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3521 : (mixedCheck b3521 || distinguishes numericPairs b3521) = true := by
  rw [show mixedCheck b3521 = true from (numericMixedCheck_eq b3521).symm.trans (by decide +kernel : numericMixedCheck b3521 = true), Bool.true_or]

private theorem pass3521 : (mixedCheck b3521 || distinguishes numericPairs b3521 || distinguishes (singletonReturnSignature [32]) b3521) = true := by
  rw [baseline3521, Bool.true_or]

def b3522 : Bucket := ([3226, 386, 1374], [[11, 5, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs3522 : b3522.2.all (fun w => decide (numericShortKey w = b3522.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3522 : (mixedCheck b3522 || distinguishes numericPairs b3522) = true := by
  rw [show mixedCheck b3522 = true from (numericMixedCheck_eq b3522).symm.trans (by decide +kernel : numericMixedCheck b3522 = true), Bool.true_or]

private theorem pass3522 : (mixedCheck b3522 || distinguishes numericPairs b3522 || distinguishes (singletonReturnSignature [32]) b3522) = true := by
  rw [baseline3522, Bool.true_or]

def b3523 : Bucket := ([3226, 388, 1370], [[10, 6, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3523 : b3523.2.all (fun w => decide (numericShortKey w = b3523.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3523 : (mixedCheck b3523 || distinguishes numericPairs b3523) = true := by
  rw [show mixedCheck b3523 = true from (numericMixedCheck_eq b3523).symm.trans (by decide +kernel : numericMixedCheck b3523 = true), Bool.true_or]

private theorem pass3523 : (mixedCheck b3523 || distinguishes numericPairs b3523 || distinguishes (singletonReturnSignature [32]) b3523) = true := by
  rw [baseline3523, Bool.true_or]

def b3524 : Bucket := ([3226, 391, 1306], [[13, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3524 : b3524.2.all (fun w => decide (numericShortKey w = b3524.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3524 : (mixedCheck b3524 || distinguishes numericPairs b3524) = true := by
  rw [show mixedCheck b3524 = true from (numericMixedCheck_eq b3524).symm.trans (by decide +kernel : numericMixedCheck b3524 = true), Bool.true_or]

private theorem pass3524 : (mixedCheck b3524 || distinguishes numericPairs b3524 || distinguishes (singletonReturnSignature [32]) b3524) = true := by
  rw [baseline3524, Bool.true_or]

def b3525 : Bucket := ([3226, 400, 1402], [[15, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], [15, 6, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3525 : b3525.2.all (fun w => decide (numericShortKey w = b3525.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3525 : (mixedCheck b3525 || distinguishes numericPairs b3525) = true := by
  rw [show mixedCheck b3525 = true from (numericMixedCheck_eq b3525).symm.trans (by decide +kernel : numericMixedCheck b3525 = true), Bool.true_or]

private theorem pass3525 : (mixedCheck b3525 || distinguishes numericPairs b3525 || distinguishes (singletonReturnSignature [32]) b3525) = true := by
  rw [baseline3525, Bool.true_or]

def b3526 : Bucket := ([3227, 381, 1373], [[10, 3, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs3526 : b3526.2.all (fun w => decide (numericShortKey w = b3526.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3526 : (mixedCheck b3526 || distinguishes numericPairs b3526) = true := by
  rw [show mixedCheck b3526 = true from (numericMixedCheck_eq b3526).symm.trans (by decide +kernel : numericMixedCheck b3526 = true), Bool.true_or]

private theorem pass3526 : (mixedCheck b3526 || distinguishes numericPairs b3526 || distinguishes (singletonReturnSignature [32]) b3526) = true := by
  rw [baseline3526, Bool.true_or]

def b3527 : Bucket := ([3228, 365, 1150], [[7, 5, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3527 : b3527.2.all (fun w => decide (numericShortKey w = b3527.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3527 : (mixedCheck b3527 || distinguishes numericPairs b3527) = true := by
  rw [show mixedCheck b3527 = true from (numericMixedCheck_eq b3527).symm.trans (by decide +kernel : numericMixedCheck b3527 = true), Bool.true_or]

private theorem pass3527 : (mixedCheck b3527 || distinguishes numericPairs b3527 || distinguishes (singletonReturnSignature [32]) b3527) = true := by
  rw [baseline3527, Bool.true_or]

def b3528 : Bucket := ([3228, 365, 1175], [[7, 7, 7, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs3528 : b3528.2.all (fun w => decide (numericShortKey w = b3528.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3528 : (mixedCheck b3528 || distinguishes numericPairs b3528) = true := by
  rw [show mixedCheck b3528 = true from (numericMixedCheck_eq b3528).symm.trans (by decide +kernel : numericMixedCheck b3528 = true), Bool.true_or]

private theorem pass3528 : (mixedCheck b3528 || distinguishes numericPairs b3528 || distinguishes (singletonReturnSignature [32]) b3528) = true := by
  rw [baseline3528, Bool.true_or]

def b3529 : Bucket := ([3228, 375, 1205], [[7, 7, 7, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3529 : b3529.2.all (fun w => decide (numericShortKey w = b3529.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3529 : (mixedCheck b3529 || distinguishes numericPairs b3529) = true := by
  rw [show mixedCheck b3529 = true from (numericMixedCheck_eq b3529).symm.trans (by decide +kernel : numericMixedCheck b3529 = true), Bool.true_or]

private theorem pass3529 : (mixedCheck b3529 || distinguishes numericPairs b3529 || distinguishes (singletonReturnSignature [32]) b3529) = true := by
  rw [baseline3529, Bool.true_or]

def b3530 : Bucket := ([3230, 363, 1183], [[5, 5, 5, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3530 : b3530.2.all (fun w => decide (numericShortKey w = b3530.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3530 : (mixedCheck b3530 || distinguishes numericPairs b3530) = true := by
  rw [show mixedCheck b3530 = true from (numericMixedCheck_eq b3530).symm.trans (by decide +kernel : numericMixedCheck b3530 = true), Bool.true_or]

private theorem pass3530 : (mixedCheck b3530 || distinguishes numericPairs b3530 || distinguishes (singletonReturnSignature [32]) b3530) = true := by
  rw [baseline3530, Bool.true_or]

def b3531 : Bucket := ([3230, 392, 1400], [[13, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1], [13, 9, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3531 : b3531.2.all (fun w => decide (numericShortKey w = b3531.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3531 : (mixedCheck b3531 || distinguishes numericPairs b3531) = true := by
  rw [show mixedCheck b3531 = true from (numericMixedCheck_eq b3531).symm.trans (by decide +kernel : numericMixedCheck b3531 = true), Bool.true_or]

private theorem pass3531 : (mixedCheck b3531 || distinguishes numericPairs b3531 || distinguishes (singletonReturnSignature [32]) b3531) = true := by
  rw [baseline3531, Bool.true_or]

def b3532 : Bucket := ([3231, 376, 1261], [[10, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3532 : b3532.2.all (fun w => decide (numericShortKey w = b3532.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3532 : (mixedCheck b3532 || distinguishes numericPairs b3532) = true := by
  rw [show mixedCheck b3532 = true from (numericMixedCheck_eq b3532).symm.trans (by decide +kernel : numericMixedCheck b3532 = true), Bool.true_or]

private theorem pass3532 : (mixedCheck b3532 || distinguishes numericPairs b3532 || distinguishes (singletonReturnSignature [32]) b3532) = true := by
  rw [baseline3532, Bool.true_or]

def b3533 : Bucket := ([3231, 385, 1279], [[11, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3533 : b3533.2.all (fun w => decide (numericShortKey w = b3533.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3533 : (mixedCheck b3533 || distinguishes numericPairs b3533) = true := by
  rw [show mixedCheck b3533 = true from (numericMixedCheck_eq b3533).symm.trans (by decide +kernel : numericMixedCheck b3533 = true), Bool.true_or]

private theorem pass3533 : (mixedCheck b3533 || distinguishes numericPairs b3533 || distinguishes (singletonReturnSignature [32]) b3533) = true := by
  rw [baseline3533, Bool.true_or]

def b3534 : Bucket := ([3231, 388, 1405], [[11, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3534 : b3534.2.all (fun w => decide (numericShortKey w = b3534.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3534 : (mixedCheck b3534 || distinguishes numericPairs b3534) = true := by
  rw [show mixedCheck b3534 = true from (numericMixedCheck_eq b3534).symm.trans (by decide +kernel : numericMixedCheck b3534 = true), Bool.true_or]

private theorem pass3534 : (mixedCheck b3534 || distinguishes numericPairs b3534 || distinguishes (singletonReturnSignature [32]) b3534) = true := by
  rw [baseline3534, Bool.true_or]

def b3535 : Bucket := ([3232, 362, 1192], [[7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3535 : b3535.2.all (fun w => decide (numericShortKey w = b3535.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3535 : (mixedCheck b3535 || distinguishes numericPairs b3535) = true := by
  rw [show mixedCheck b3535 = true from (numericMixedCheck_eq b3535).symm.trans (by decide +kernel : numericMixedCheck b3535 = true), Bool.true_or]

private theorem pass3535 : (mixedCheck b3535 || distinguishes numericPairs b3535 || distinguishes (singletonReturnSignature [32]) b3535) = true := by
  rw [baseline3535, Bool.true_or]

def b3536 : Bucket := ([3233, 353, 1175], [[7, 5, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs3536 : b3536.2.all (fun w => decide (numericShortKey w = b3536.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3536 : (mixedCheck b3536 || distinguishes numericPairs b3536) = true := by
  rw [show mixedCheck b3536 = true from (numericMixedCheck_eq b3536).symm.trans (by decide +kernel : numericMixedCheck b3536 = true), Bool.true_or]

private theorem pass3536 : (mixedCheck b3536 || distinguishes numericPairs b3536 || distinguishes (singletonReturnSignature [32]) b3536) = true := by
  rw [baseline3536, Bool.true_or]

def b3537 : Bucket := ([3234, 369, 1207], [[8, 7, 6, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3537 : b3537.2.all (fun w => decide (numericShortKey w = b3537.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3537 : (mixedCheck b3537 || distinguishes numericPairs b3537) = true := by
  rw [show mixedCheck b3537 = true from (numericMixedCheck_eq b3537).symm.trans (by decide +kernel : numericMixedCheck b3537 = true), Bool.true_or]

private theorem pass3537 : (mixedCheck b3537 || distinguishes numericPairs b3537 || distinguishes (singletonReturnSignature [32]) b3537) = true := by
  rw [baseline3537, Bool.true_or]

def b3538 : Bucket := ([3234, 370, 1170], [[6, 6, 6, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3538 : b3538.2.all (fun w => decide (numericShortKey w = b3538.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3538 : (mixedCheck b3538 || distinguishes numericPairs b3538) = true := by
  rw [show mixedCheck b3538 = true from (numericMixedCheck_eq b3538).symm.trans (by decide +kernel : numericMixedCheck b3538 = true), Bool.true_or]

private theorem pass3538 : (mixedCheck b3538 || distinguishes numericPairs b3538 || distinguishes (singletonReturnSignature [32]) b3538) = true := by
  rw [baseline3538, Bool.true_or]

def b3539 : Bucket := ([3235, 361, 1172], [[6, 5, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3539 : b3539.2.all (fun w => decide (numericShortKey w = b3539.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3539 : (mixedCheck b3539 || distinguishes numericPairs b3539) = true := by
  rw [show mixedCheck b3539 = true from (numericMixedCheck_eq b3539).symm.trans (by decide +kernel : numericMixedCheck b3539 = true), Bool.true_or]

private theorem pass3539 : (mixedCheck b3539 || distinguishes numericPairs b3539 || distinguishes (singletonReturnSignature [32]) b3539) = true := by
  rw [baseline3539, Bool.true_or]

def b3540 : Bucket := ([3236, 345, 1134], [[9, 4, 3, 3, 3, 3, 3, 3, 3, 2, 1]])

private theorem hs3540 : b3540.2.all (fun w => decide (numericShortKey w = b3540.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3540 : (mixedCheck b3540 || distinguishes numericPairs b3540) = true := by
  rw [show mixedCheck b3540 = true from (numericMixedCheck_eq b3540).symm.trans (by decide +kernel : numericMixedCheck b3540 = true), Bool.true_or]

private theorem pass3540 : (mixedCheck b3540 || distinguishes numericPairs b3540 || distinguishes (singletonReturnSignature [32]) b3540) = true := by
  rw [baseline3540, Bool.true_or]

def b3541 : Bucket := ([3237, 338, 1092], [[6, 4, 4, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs3541 : b3541.2.all (fun w => decide (numericShortKey w = b3541.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3541 : (mixedCheck b3541 || distinguishes numericPairs b3541) = true := by
  rw [show mixedCheck b3541 = true from (numericMixedCheck_eq b3541).symm.trans (by decide +kernel : numericMixedCheck b3541 = true), Bool.true_or]

private theorem pass3541 : (mixedCheck b3541 || distinguishes numericPairs b3541 || distinguishes (singletonReturnSignature [32]) b3541) = true := by
  rw [baseline3541, Bool.true_or]

def b3542 : Bucket := ([3238, 386, 1281], [[10, 10, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3542 : b3542.2.all (fun w => decide (numericShortKey w = b3542.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3542 : (mixedCheck b3542 || distinguishes numericPairs b3542) = true := by
  rw [show mixedCheck b3542 = true from (numericMixedCheck_eq b3542).symm.trans (by decide +kernel : numericMixedCheck b3542 = true), Bool.true_or]

private theorem pass3542 : (mixedCheck b3542 || distinguishes numericPairs b3542 || distinguishes (singletonReturnSignature [32]) b3542) = true := by
  rw [baseline3542, Bool.true_or]

def b3543 : Bucket := ([3239, 391, 1415], [[12, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs3543 : b3543.2.all (fun w => decide (numericShortKey w = b3543.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3543 : (mixedCheck b3543 || distinguishes numericPairs b3543) = true := by
  rw [show mixedCheck b3543 = true from (numericMixedCheck_eq b3543).symm.trans (by decide +kernel : numericMixedCheck b3543 = true), Bool.true_or]

private theorem pass3543 : (mixedCheck b3543 || distinguishes numericPairs b3543 || distinguishes (singletonReturnSignature [32]) b3543) = true := by
  rw [baseline3543, Bool.true_or]

def b3544 : Bucket := ([3240, 332, 1023], [[6, 6, 6, 5, 4, 3, 3, 3, 1]])

private theorem hs3544 : b3544.2.all (fun w => decide (numericShortKey w = b3544.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3544 : (mixedCheck b3544 || distinguishes numericPairs b3544) = true := by
  rw [show mixedCheck b3544 = true from (numericMixedCheck_eq b3544).symm.trans (by decide +kernel : numericMixedCheck b3544 = true), Bool.true_or]

private theorem pass3544 : (mixedCheck b3544 || distinguishes numericPairs b3544 || distinguishes (singletonReturnSignature [32]) b3544) = true := by
  rw [baseline3544, Bool.true_or]

def b3545 : Bucket := ([3240, 332, 1028], [[6, 6, 5, 5, 4, 3, 3, 3, 2]])

private theorem hs3545 : b3545.2.all (fun w => decide (numericShortKey w = b3545.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3545 : (mixedCheck b3545 || distinguishes numericPairs b3545) = true := by
  rw [show mixedCheck b3545 = true from (numericMixedCheck_eq b3545).symm.trans (by decide +kernel : numericMixedCheck b3545 = true), Bool.true_or]

private theorem pass3545 : (mixedCheck b3545 || distinguishes numericPairs b3545 || distinguishes (singletonReturnSignature [32]) b3545) = true := by
  rw [baseline3545, Bool.true_or]

def b3546 : Bucket := ([3240, 336, 1069], [[6, 4, 4, 4, 4, 4, 3, 2, 2, 2, 1, 1]])

private theorem hs3546 : b3546.2.all (fun w => decide (numericShortKey w = b3546.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3546 : (mixedCheck b3546 || distinguishes numericPairs b3546) = true := by
  rw [show mixedCheck b3546 = true from (numericMixedCheck_eq b3546).symm.trans (by decide +kernel : numericMixedCheck b3546 = true), Bool.true_or]

private theorem pass3546 : (mixedCheck b3546 || distinguishes numericPairs b3546 || distinguishes (singletonReturnSignature [32]) b3546) = true := by
  rw [baseline3546, Bool.true_or]

def b3547 : Bucket := ([3240, 385, 1270], [[11, 6, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3547 : b3547.2.all (fun w => decide (numericShortKey w = b3547.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3547 : (mixedCheck b3547 || distinguishes numericPairs b3547) = true := by
  rw [show mixedCheck b3547 = true from (numericMixedCheck_eq b3547).symm.trans (by decide +kernel : numericMixedCheck b3547 = true), Bool.true_or]

private theorem pass3547 : (mixedCheck b3547 || distinguishes numericPairs b3547 || distinguishes (singletonReturnSignature [32]) b3547) = true := by
  rw [baseline3547, Bool.true_or]

def b3548 : Bucket := ([3241, 316, 956], [[7, 6, 6, 6, 6, 3, 2, 1]])

private theorem hs3548 : b3548.2.all (fun w => decide (numericShortKey w = b3548.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3548 : (mixedCheck b3548 || distinguishes numericPairs b3548) = true := by
  rw [show mixedCheck b3548 = true from (numericMixedCheck_eq b3548).symm.trans (by decide +kernel : numericMixedCheck b3548 = true), Bool.true_or]

private theorem pass3548 : (mixedCheck b3548 || distinguishes numericPairs b3548 || distinguishes (singletonReturnSignature [32]) b3548) = true := by
  rw [baseline3548, Bool.true_or]

def b3549 : Bucket := ([3241, 367, 1206], [[7, 6, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3549 : b3549.2.all (fun w => decide (numericShortKey w = b3549.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3549 : (mixedCheck b3549 || distinguishes numericPairs b3549) = true := by
  rw [show mixedCheck b3549 = true from (numericMixedCheck_eq b3549).symm.trans (by decide +kernel : numericMixedCheck b3549 = true), Bool.true_or]

private theorem pass3549 : (mixedCheck b3549 || distinguishes numericPairs b3549 || distinguishes (singletonReturnSignature [32]) b3549) = true := by
  rw [baseline3549, Bool.true_or]

def b3550 : Bucket := ([3241, 376, 1214], [[8, 6, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3550 : b3550.2.all (fun w => decide (numericShortKey w = b3550.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3550 : (mixedCheck b3550 || distinguishes numericPairs b3550) = true := by
  rw [show mixedCheck b3550 = true from (numericMixedCheck_eq b3550).symm.trans (by decide +kernel : numericMixedCheck b3550 = true), Bool.true_or]

private theorem pass3550 : (mixedCheck b3550 || distinguishes numericPairs b3550 || distinguishes (singletonReturnSignature [32]) b3550) = true := by
  rw [baseline3550, Bool.true_or]

def b3551 : Bucket := ([3242, 327, 1003], [[6, 5, 5, 5, 5, 3, 3, 3, 1, 1]])

private theorem hs3551 : b3551.2.all (fun w => decide (numericShortKey w = b3551.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3551 : (mixedCheck b3551 || distinguishes numericPairs b3551) = true := by
  rw [show mixedCheck b3551 = true from (numericMixedCheck_eq b3551).symm.trans (by decide +kernel : numericMixedCheck b3551 = true), Bool.true_or]

private theorem pass3551 : (mixedCheck b3551 || distinguishes numericPairs b3551 || distinguishes (singletonReturnSignature [32]) b3551) = true := by
  rw [baseline3551, Bool.true_or]

def b3552 : Bucket := ([3243, 351, 1145], [[5, 5, 4, 4, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs3552 : b3552.2.all (fun w => decide (numericShortKey w = b3552.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3552 : (mixedCheck b3552 || distinguishes numericPairs b3552) = true := by
  rw [show mixedCheck b3552 = true from (numericMixedCheck_eq b3552).symm.trans (by decide +kernel : numericMixedCheck b3552 = true), Bool.true_or]

private theorem pass3552 : (mixedCheck b3552 || distinguishes numericPairs b3552 || distinguishes (singletonReturnSignature [32]) b3552) = true := by
  rw [baseline3552, Bool.true_or]

def b3553 : Bucket := ([3243, 352, 1138], [[8, 6, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs3553 : b3553.2.all (fun w => decide (numericShortKey w = b3553.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3553 : (mixedCheck b3553 || distinguishes numericPairs b3553) = true := by
  rw [show mixedCheck b3553 = true from (numericMixedCheck_eq b3553).symm.trans (by decide +kernel : numericMixedCheck b3553 = true), Bool.true_or]

private theorem pass3553 : (mixedCheck b3553 || distinguishes numericPairs b3553 || distinguishes (singletonReturnSignature [32]) b3553) = true := by
  rw [baseline3553, Bool.true_or]

def b3554 : Bucket := ([3243, 352, 1140], [[5, 5, 4, 4, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3554 : b3554.2.all (fun w => decide (numericShortKey w = b3554.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3554 : (mixedCheck b3554 || distinguishes numericPairs b3554) = true := by
  rw [show mixedCheck b3554 = true from (numericMixedCheck_eq b3554).symm.trans (by decide +kernel : numericMixedCheck b3554 = true), Bool.true_or]

private theorem pass3554 : (mixedCheck b3554 || distinguishes numericPairs b3554 || distinguishes (singletonReturnSignature [32]) b3554) = true := by
  rw [baseline3554, Bool.true_or]

def b3555 : Bucket := ([3243, 370, 1237], [[8, 4, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3555 : b3555.2.all (fun w => decide (numericShortKey w = b3555.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3555 : (mixedCheck b3555 || distinguishes numericPairs b3555) = true := by
  rw [show mixedCheck b3555 = true from (numericMixedCheck_eq b3555).symm.trans (by decide +kernel : numericMixedCheck b3555 = true), Bool.true_or]

private theorem pass3555 : (mixedCheck b3555 || distinguishes numericPairs b3555 || distinguishes (singletonReturnSignature [32]) b3555) = true := by
  rw [baseline3555, Bool.true_or]

def b3556 : Bucket := ([3245, 354, 1170], [[6, 4, 4, 4, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs3556 : b3556.2.all (fun w => decide (numericShortKey w = b3556.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3556 : (mixedCheck b3556 || distinguishes numericPairs b3556) = true := by
  rw [show mixedCheck b3556 = true from (numericMixedCheck_eq b3556).symm.trans (by decide +kernel : numericMixedCheck b3556 = true), Bool.true_or]

private theorem pass3556 : (mixedCheck b3556 || distinguishes numericPairs b3556 || distinguishes (singletonReturnSignature [32]) b3556) = true := by
  rw [baseline3556, Bool.true_or]

def b3557 : Bucket := ([3245, 378, 1269], [[9, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3557 : b3557.2.all (fun w => decide (numericShortKey w = b3557.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3557 : (mixedCheck b3557 || distinguishes numericPairs b3557) = true := by
  rw [show mixedCheck b3557 = true from (numericMixedCheck_eq b3557).symm.trans (by decide +kernel : numericMixedCheck b3557 = true), Bool.true_or]

private theorem pass3557 : (mixedCheck b3557 || distinguishes numericPairs b3557 || distinguishes (singletonReturnSignature [32]) b3557) = true := by
  rw [baseline3557, Bool.true_or]

def b3558 : Bucket := ([3245, 383, 1382], [[10, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3558 : b3558.2.all (fun w => decide (numericShortKey w = b3558.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3558 : (mixedCheck b3558 || distinguishes numericPairs b3558) = true := by
  rw [show mixedCheck b3558 = true from (numericMixedCheck_eq b3558).symm.trans (by decide +kernel : numericMixedCheck b3558 = true), Bool.true_or]

private theorem pass3558 : (mixedCheck b3558 || distinguishes numericPairs b3558 || distinguishes (singletonReturnSignature [32]) b3558) = true := by
  rw [baseline3558, Bool.true_or]

def b3559 : Bucket := ([3246, 345, 1135], [[9, 8, 7, 7, 1, 1, 1, 1, 1, 1]])

private theorem hs3559 : b3559.2.all (fun w => decide (numericShortKey w = b3559.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3559 : (mixedCheck b3559 || distinguishes numericPairs b3559) = true := by
  rw [show mixedCheck b3559 = true from (numericMixedCheck_eq b3559).symm.trans (by decide +kernel : numericMixedCheck b3559 = true), Bool.true_or]

private theorem pass3559 : (mixedCheck b3559 || distinguishes numericPairs b3559 || distinguishes (singletonReturnSignature [32]) b3559) = true := by
  rw [baseline3559, Bool.true_or]

def b3560 : Bucket := ([3247, 374, 1245], [[9, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3560 : b3560.2.all (fun w => decide (numericShortKey w = b3560.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3560 : (mixedCheck b3560 || distinguishes numericPairs b3560) = true := by
  rw [show mixedCheck b3560 = true from (numericMixedCheck_eq b3560).symm.trans (by decide +kernel : numericMixedCheck b3560 = true), Bool.true_or]

private theorem pass3560 : (mixedCheck b3560 || distinguishes numericPairs b3560 || distinguishes (singletonReturnSignature [32]) b3560) = true := by
  rw [baseline3560, Bool.true_or]

def b3561 : Bucket := ([3247, 389, 1380], [[12, 5, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs3561 : b3561.2.all (fun w => decide (numericShortKey w = b3561.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3561 : (mixedCheck b3561 || distinguishes numericPairs b3561) = true := by
  rw [show mixedCheck b3561 = true from (numericMixedCheck_eq b3561).symm.trans (by decide +kernel : numericMixedCheck b3561 = true), Bool.true_or]

private theorem pass3561 : (mixedCheck b3561 || distinguishes numericPairs b3561 || distinguishes (singletonReturnSignature [32]) b3561) = true := by
  rw [baseline3561, Bool.true_or]

def b3562 : Bucket := ([3248, 350, 1151], [[8, 5, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs3562 : b3562.2.all (fun w => decide (numericShortKey w = b3562.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3562 : (mixedCheck b3562 || distinguishes numericPairs b3562) = true := by
  rw [show mixedCheck b3562 = true from (numericMixedCheck_eq b3562).symm.trans (by decide +kernel : numericMixedCheck b3562 = true), Bool.true_or]

private theorem pass3562 : (mixedCheck b3562 || distinguishes numericPairs b3562 || distinguishes (singletonReturnSignature [32]) b3562) = true := by
  rw [baseline3562, Bool.true_or]

def b3563 : Bucket := ([3248, 355, 1106], [[6, 5, 5, 5, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3563 : b3563.2.all (fun w => decide (numericShortKey w = b3563.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3563 : (mixedCheck b3563 || distinguishes numericPairs b3563) = true := by
  rw [show mixedCheck b3563 = true from (numericMixedCheck_eq b3563).symm.trans (by decide +kernel : numericMixedCheck b3563 = true), Bool.true_or]

private theorem pass3563 : (mixedCheck b3563 || distinguishes numericPairs b3563 || distinguishes (singletonReturnSignature [32]) b3563) = true := by
  rw [baseline3563, Bool.true_or]

def b3564 : Bucket := ([3248, 369, 1158], [[7, 5, 5, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3564 : b3564.2.all (fun w => decide (numericShortKey w = b3564.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3564 : (mixedCheck b3564 || distinguishes numericPairs b3564) = true := by
  rw [show mixedCheck b3564 = true from (numericMixedCheck_eq b3564).symm.trans (by decide +kernel : numericMixedCheck b3564 = true), Bool.true_or]

private theorem pass3564 : (mixedCheck b3564 || distinguishes numericPairs b3564 || distinguishes (singletonReturnSignature [32]) b3564) = true := by
  rw [baseline3564, Bool.true_or]

def b3565 : Bucket := ([3248, 377, 1228], [[8, 8, 7, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3565 : b3565.2.all (fun w => decide (numericShortKey w = b3565.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3565 : (mixedCheck b3565 || distinguishes numericPairs b3565) = true := by
  rw [show mixedCheck b3565 = true from (numericMixedCheck_eq b3565).symm.trans (by decide +kernel : numericMixedCheck b3565 = true), Bool.true_or]

private theorem pass3565 : (mixedCheck b3565 || distinguishes numericPairs b3565 || distinguishes (singletonReturnSignature [32]) b3565) = true := by
  rw [baseline3565, Bool.true_or]

def b3566 : Bucket := ([3248, 380, 1300], [[9, 4, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3566 : b3566.2.all (fun w => decide (numericShortKey w = b3566.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3566 : (mixedCheck b3566 || distinguishes numericPairs b3566) = true := by
  rw [show mixedCheck b3566 = true from (numericMixedCheck_eq b3566).symm.trans (by decide +kernel : numericMixedCheck b3566 = true), Bool.true_or]

private theorem pass3566 : (mixedCheck b3566 || distinguishes numericPairs b3566 || distinguishes (singletonReturnSignature [32]) b3566) = true := by
  rw [baseline3566, Bool.true_or]

def b3567 : Bucket := ([3249, 326, 1000], [[7, 7, 7, 7, 4, 2, 2, 1]])

private theorem hs3567 : b3567.2.all (fun w => decide (numericShortKey w = b3567.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3567 : (mixedCheck b3567 || distinguishes numericPairs b3567) = true := by
  rw [show mixedCheck b3567 = true from (numericMixedCheck_eq b3567).symm.trans (by decide +kernel : numericMixedCheck b3567 = true), Bool.true_or]

private theorem pass3567 : (mixedCheck b3567 || distinguishes numericPairs b3567 || distinguishes (singletonReturnSignature [32]) b3567) = true := by
  rw [baseline3567, Bool.true_or]

def b3568 : Bucket := ([3249, 346, 1080], [[7, 7, 7, 6, 2, 2, 2, 2, 2]])

private theorem hs3568 : b3568.2.all (fun w => decide (numericShortKey w = b3568.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3568 : (mixedCheck b3568 || distinguishes numericPairs b3568) = true := by
  rw [show mixedCheck b3568 = true from (numericMixedCheck_eq b3568).symm.trans (by decide +kernel : numericMixedCheck b3568 = true), Bool.true_or]

private theorem pass3568 : (mixedCheck b3568 || distinguishes numericPairs b3568 || distinguishes (singletonReturnSignature [32]) b3568) = true := by
  rw [baseline3568, Bool.true_or]

def b3569 : Bucket := ([3249, 366, 1153], [[7, 5, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3569 : b3569.2.all (fun w => decide (numericShortKey w = b3569.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3569 : (mixedCheck b3569 || distinguishes numericPairs b3569) = true := by
  rw [show mixedCheck b3569 = true from (numericMixedCheck_eq b3569).symm.trans (by decide +kernel : numericMixedCheck b3569 = true), Bool.true_or]

private theorem pass3569 : (mixedCheck b3569 || distinguishes numericPairs b3569 || distinguishes (singletonReturnSignature [32]) b3569) = true := by
  rw [baseline3569, Bool.true_or]

def b3570 : Bucket := ([3249, 370, 1181], [[8, 8, 8, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3570 : b3570.2.all (fun w => decide (numericShortKey w = b3570.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3570 : (mixedCheck b3570 || distinguishes numericPairs b3570) = true := by
  rw [show mixedCheck b3570 = true from (numericMixedCheck_eq b3570).symm.trans (by decide +kernel : numericMixedCheck b3570 = true), Bool.true_or]

private theorem pass3570 : (mixedCheck b3570 || distinguishes numericPairs b3570 || distinguishes (singletonReturnSignature [32]) b3570) = true := by
  rw [baseline3570, Bool.true_or]

def b3571 : Bucket := ([3250, 384, 1291], [[10, 6, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3571 : b3571.2.all (fun w => decide (numericShortKey w = b3571.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3571 : (mixedCheck b3571 || distinguishes numericPairs b3571) = true := by
  rw [show mixedCheck b3571 = true from (numericMixedCheck_eq b3571).symm.trans (by decide +kernel : numericMixedCheck b3571 = true), Bool.true_or]

private theorem pass3571 : (mixedCheck b3571 || distinguishes numericPairs b3571 || distinguishes (singletonReturnSignature [32]) b3571) = true := by
  rw [baseline3571, Bool.true_or]

def b3572 : Bucket := ([3251, 359, 1156], [[6, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3572 : b3572.2.all (fun w => decide (numericShortKey w = b3572.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3572 : (mixedCheck b3572 || distinguishes numericPairs b3572) = true := by
  rw [show mixedCheck b3572 = true from (numericMixedCheck_eq b3572).symm.trans (by decide +kernel : numericMixedCheck b3572 = true), Bool.true_or]

private theorem pass3572 : (mixedCheck b3572 || distinguishes numericPairs b3572 || distinguishes (singletonReturnSignature [32]) b3572) = true := by
  rw [baseline3572, Bool.true_or]

def b3573 : Bucket := ([3252, 329, 1034], [[6, 5, 5, 5, 4, 4, 4, 1, 1, 1, 1]])

private theorem hs3573 : b3573.2.all (fun w => decide (numericShortKey w = b3573.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3573 : (mixedCheck b3573 || distinguishes numericPairs b3573) = true := by
  rw [show mixedCheck b3573 = true from (numericMixedCheck_eq b3573).symm.trans (by decide +kernel : numericMixedCheck b3573 = true), Bool.true_or]

private theorem pass3573 : (mixedCheck b3573 || distinguishes numericPairs b3573 || distinguishes (singletonReturnSignature [32]) b3573) = true := by
  rw [baseline3573, Bool.true_or]

def b3574 : Bucket := ([3253, 337, 1081], [[6, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs3574 : b3574.2.all (fun w => decide (numericShortKey w = b3574.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3574 : (mixedCheck b3574 || distinguishes numericPairs b3574) = true := by
  rw [show mixedCheck b3574 = true from (numericMixedCheck_eq b3574).symm.trans (by decide +kernel : numericMixedCheck b3574 = true), Bool.true_or]

private theorem pass3574 : (mixedCheck b3574 || distinguishes numericPairs b3574 || distinguishes (singletonReturnSignature [32]) b3574) = true := by
  rw [baseline3574, Bool.true_or]

def b3575 : Bucket := ([3253, 388, 1357], [[11, 9, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs3575 : b3575.2.all (fun w => decide (numericShortKey w = b3575.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3575 : (mixedCheck b3575 || distinguishes numericPairs b3575) = true := by
  rw [show mixedCheck b3575 = true from (numericMixedCheck_eq b3575).symm.trans (by decide +kernel : numericMixedCheck b3575 = true), Bool.true_or]

private theorem pass3575 : (mixedCheck b3575 || distinguishes numericPairs b3575 || distinguishes (singletonReturnSignature [32]) b3575) = true := by
  rw [baseline3575, Bool.true_or]

def b3576 : Bucket := ([3254, 340, 1055], [[6, 6, 5, 5, 5, 2, 2, 2, 2, 2]])

private theorem hs3576 : b3576.2.all (fun w => decide (numericShortKey w = b3576.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3576 : (mixedCheck b3576 || distinguishes numericPairs b3576) = true := by
  rw [show mixedCheck b3576 = true from (numericMixedCheck_eq b3576).symm.trans (by decide +kernel : numericMixedCheck b3576 = true), Bool.true_or]

private theorem pass3576 : (mixedCheck b3576 || distinguishes numericPairs b3576 || distinguishes (singletonReturnSignature [32]) b3576) = true := by
  rw [baseline3576, Bool.true_or]

def b3577 : Bucket := ([3254, 350, 1156], [[6, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs3577 : b3577.2.all (fun w => decide (numericShortKey w = b3577.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3577 : (mixedCheck b3577 || distinguishes numericPairs b3577) = true := by
  rw [show mixedCheck b3577 = true from (numericMixedCheck_eq b3577).symm.trans (by decide +kernel : numericMixedCheck b3577 = true), Bool.true_or]

private theorem pass3577 : (mixedCheck b3577 || distinguishes numericPairs b3577 || distinguishes (singletonReturnSignature [32]) b3577) = true := by
  rw [baseline3577, Bool.true_or]

def b3578 : Bucket := ([3254, 356, 1173], [[5, 5, 4, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3578 : b3578.2.all (fun w => decide (numericShortKey w = b3578.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3578 : (mixedCheck b3578 || distinguishes numericPairs b3578) = true := by
  rw [show mixedCheck b3578 = true from (numericMixedCheck_eq b3578).symm.trans (by decide +kernel : numericMixedCheck b3578 = true), Bool.true_or]

private theorem pass3578 : (mixedCheck b3578 || distinguishes numericPairs b3578 || distinguishes (singletonReturnSignature [32]) b3578) = true := by
  rw [baseline3578, Bool.true_or]

def b3579 : Bucket := ([3255, 343, 1104], [[6, 6, 5, 5, 5, 4, 1, 1, 1, 1, 1, 1]])

private theorem hs3579 : b3579.2.all (fun w => decide (numericShortKey w = b3579.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3579 : (mixedCheck b3579 || distinguishes numericPairs b3579) = true := by
  rw [show mixedCheck b3579 = true from (numericMixedCheck_eq b3579).symm.trans (by decide +kernel : numericMixedCheck b3579 = true), Bool.true_or]

private theorem pass3579 : (mixedCheck b3579 || distinguishes numericPairs b3579 || distinguishes (singletonReturnSignature [32]) b3579) = true := by
  rw [baseline3579, Bool.true_or]

def b3580 : Bucket := ([3255, 343, 1131], [[7, 4, 3, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs3580 : b3580.2.all (fun w => decide (numericShortKey w = b3580.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3580 : (mixedCheck b3580 || distinguishes numericPairs b3580) = true := by
  rw [show mixedCheck b3580 = true from (numericMixedCheck_eq b3580).symm.trans (by decide +kernel : numericMixedCheck b3580 = true), Bool.true_or]

private theorem pass3580 : (mixedCheck b3580 || distinguishes numericPairs b3580 || distinguishes (singletonReturnSignature [32]) b3580) = true := by
  rw [baseline3580, Bool.true_or]

def b3581 : Bucket := ([3255, 385, 1392], [[11, 3, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs3581 : b3581.2.all (fun w => decide (numericShortKey w = b3581.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3581 : (mixedCheck b3581 || distinguishes numericPairs b3581) = true := by
  rw [show mixedCheck b3581 = true from (numericMixedCheck_eq b3581).symm.trans (by decide +kernel : numericMixedCheck b3581 = true), Bool.true_or]

private theorem pass3581 : (mixedCheck b3581 || distinguishes numericPairs b3581 || distinguishes (singletonReturnSignature [32]) b3581) = true := by
  rw [baseline3581, Bool.true_or]

def b3582 : Bucket := ([3256, 331, 1027], [[6, 6, 6, 5, 5, 3, 3, 2, 1]])

private theorem hs3582 : b3582.2.all (fun w => decide (numericShortKey w = b3582.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3582 : (mixedCheck b3582 || distinguishes numericPairs b3582) = true := by
  rw [show mixedCheck b3582 = true from (numericMixedCheck_eq b3582).symm.trans (by decide +kernel : numericMixedCheck b3582 = true), Bool.true_or]

private theorem pass3582 : (mixedCheck b3582 || distinguishes numericPairs b3582 || distinguishes (singletonReturnSignature [32]) b3582) = true := by
  rw [baseline3582, Bool.true_or]

def b3583 : Bucket := ([3257, 389, 1315], [[11, 5, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3583 : b3583.2.all (fun w => decide (numericShortKey w = b3583.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3583 : (mixedCheck b3583 || distinguishes numericPairs b3583) = true := by
  rw [show mixedCheck b3583 = true from (numericMixedCheck_eq b3583).symm.trans (by decide +kernel : numericMixedCheck b3583 = true), Bool.true_or]

private theorem pass3583 : (mixedCheck b3583 || distinguishes numericPairs b3583 || distinguishes (singletonReturnSignature [32]) b3583) = true := by
  rw [baseline3583, Bool.true_or]

def chunk27 : List Bucket := [b3456, b3457, b3458, b3459, b3460, b3461, b3462, b3463, b3464, b3465, b3466, b3467, b3468, b3469, b3470, b3471, b3472, b3473, b3474, b3475, b3476, b3477, b3478, b3479, b3480, b3481, b3482, b3483, b3484, b3485, b3486, b3487, b3488, b3489, b3490, b3491, b3492, b3493, b3494, b3495, b3496, b3497, b3498, b3499, b3500, b3501, b3502, b3503, b3504, b3505, b3506, b3507, b3508, b3509, b3510, b3511, b3512, b3513, b3514, b3515, b3516, b3517, b3518, b3519, b3520, b3521, b3522, b3523, b3524, b3525, b3526, b3527, b3528, b3529, b3530, b3531, b3532, b3533, b3534, b3535, b3536, b3537, b3538, b3539, b3540, b3541, b3542, b3543, b3544, b3545, b3546, b3547, b3548, b3549, b3550, b3551, b3552, b3553, b3554, b3555, b3556, b3557, b3558, b3559, b3560, b3561, b3562, b3563, b3564, b3565, b3566, b3567, b3568, b3569, b3570, b3571, b3572, b3573, b3574, b3575, b3576, b3577, b3578, b3579, b3580, b3581, b3582, b3583]

theorem chunk27_checks : chunk27.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnSignature [32]) g) = true := by
  simp only [chunk27, List.all_cons, List.all_nil, Bool.true_and, pass3456, pass3457, pass3458, pass3459, pass3460, pass3461, pass3462, pass3463, pass3464, pass3465, pass3466, pass3467, pass3468, pass3469, pass3470, pass3471, pass3472, pass3473, pass3474, pass3475, pass3476, pass3477, pass3478, pass3479, pass3480, pass3481, pass3482, pass3483, pass3484, pass3485, pass3486, pass3487, pass3488, pass3489, pass3490, pass3491, pass3492, pass3493, pass3494, pass3495, pass3496, pass3497, pass3498, pass3499, pass3500, pass3501, pass3502, pass3503, pass3504, pass3505, pass3506, pass3507, pass3508, pass3509, pass3510, pass3511, pass3512, pass3513, pass3514, pass3515, pass3516, pass3517, pass3518, pass3519, pass3520, pass3521, pass3522, pass3523, pass3524, pass3525, pass3526, pass3527, pass3528, pass3529, pass3530, pass3531, pass3532, pass3533, pass3534, pass3535, pass3536, pass3537, pass3538, pass3539, pass3540, pass3541, pass3542, pass3543, pass3544, pass3545, pass3546, pass3547, pass3548, pass3549, pass3550, pass3551, pass3552, pass3553, pass3554, pass3555, pass3556, pass3557, pass3558, pass3559, pass3560, pass3561, pass3562, pass3563, pass3564, pass3565, pass3566, pass3567, pass3568, pass3569, pass3570, pass3571, pass3572, pass3573, pass3574, pass3575, pass3576, pass3577, pass3578, pass3579, pass3580, pass3581, pass3582, pass3583]

theorem chunk27_keys : chunk27.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk27, List.all_cons, List.all_nil, Bool.true_and, hs3456, hs3457, hs3458, hs3459, hs3460, hs3461, hs3462, hs3463, hs3464, hs3465, hs3466, hs3467, hs3468, hs3469, hs3470, hs3471, hs3472, hs3473, hs3474, hs3475, hs3476, hs3477, hs3478, hs3479, hs3480, hs3481, hs3482, hs3483, hs3484, hs3485, hs3486, hs3487, hs3488, hs3489, hs3490, hs3491, hs3492, hs3493, hs3494, hs3495, hs3496, hs3497, hs3498, hs3499, hs3500, hs3501, hs3502, hs3503, hs3504, hs3505, hs3506, hs3507, hs3508, hs3509, hs3510, hs3511, hs3512, hs3513, hs3514, hs3515, hs3516, hs3517, hs3518, hs3519, hs3520, hs3521, hs3522, hs3523, hs3524, hs3525, hs3526, hs3527, hs3528, hs3529, hs3530, hs3531, hs3532, hs3533, hs3534, hs3535, hs3536, hs3537, hs3538, hs3539, hs3540, hs3541, hs3542, hs3543, hs3544, hs3545, hs3546, hs3547, hs3548, hs3549, hs3550, hs3551, hs3552, hs3553, hs3554, hs3555, hs3556, hs3557, hs3558, hs3559, hs3560, hs3561, hs3562, hs3563, hs3564, hs3565, hs3566, hs3567, hs3568, hs3569, hs3570, hs3571, hs3572, hs3573, hs3574, hs3575, hs3576, hs3577, hs3578, hs3579, hs3580, hs3581, hs3582, hs3583]

end AllDiagrams.NumericCompact37
