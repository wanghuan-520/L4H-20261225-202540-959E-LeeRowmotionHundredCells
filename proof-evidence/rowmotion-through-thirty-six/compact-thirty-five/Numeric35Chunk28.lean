import ReturnFeature

import MemoKey

namespace AllDiagrams.NumericCompact35

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b3584 : Bucket := ([3014, 335, 1128], [[9, 4, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs3584 : b3584.2.all (fun w => decide (numericShortKey w = b3584.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3584 : (mixedCheck b3584 || distinguishes numericPairs b3584) = true := by
  rw [show mixedCheck b3584 = true from (numericMixedCheck_eq b3584).symm.trans (by decide +kernel : numericMixedCheck b3584 = true), Bool.true_or]

private theorem pass3584 : (mixedCheck b3584 || distinguishes numericPairs b3584 || distinguishes (singletonReturnSignature [10,15]) b3584) = true := by
  rw [baseline3584, Bool.true_or]

def b3585 : Bucket := ([3016, 315, 1005], [[6, 4, 4, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs3585 : b3585.2.all (fun w => decide (numericShortKey w = b3585.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3585 : (mixedCheck b3585 || distinguishes numericPairs b3585) = true := by
  rw [show mixedCheck b3585 = true from (numericMixedCheck_eq b3585).symm.trans (by decide +kernel : numericMixedCheck b3585 = true), Bool.true_or]

private theorem pass3585 : (mixedCheck b3585 || distinguishes numericPairs b3585 || distinguishes (singletonReturnSignature [10,15]) b3585) = true := by
  rw [baseline3585, Bool.true_or]

def b3586 : Bucket := ([3016, 324, 1062], [[7, 4, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3586 : b3586.2.all (fun w => decide (numericShortKey w = b3586.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3586 : (mixedCheck b3586 || distinguishes numericPairs b3586) = true := by
  rw [show mixedCheck b3586 = true from (numericMixedCheck_eq b3586).symm.trans (by decide +kernel : numericMixedCheck b3586 = true), Bool.true_or]

private theorem pass3586 : (mixedCheck b3586 || distinguishes numericPairs b3586 || distinguishes (singletonReturnSignature [10,15]) b3586) = true := by
  rw [baseline3586, Bool.true_or]

def b3587 : Bucket := ([3016, 339, 1121], [[7, 7, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3587 : b3587.2.all (fun w => decide (numericShortKey w = b3587.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3587 : (mixedCheck b3587 || distinguishes numericPairs b3587) = true := by
  rw [show mixedCheck b3587 = true from (numericMixedCheck_eq b3587).symm.trans (by decide +kernel : numericMixedCheck b3587 = true), Bool.true_or]

private theorem pass3587 : (mixedCheck b3587 || distinguishes numericPairs b3587 || distinguishes (singletonReturnSignature [10,15]) b3587) = true := by
  rw [baseline3587, Bool.true_or]

def b3588 : Bucket := ([3016, 346, 1118], [[9, 7, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3588 : b3588.2.all (fun w => decide (numericShortKey w = b3588.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3588 : (mixedCheck b3588 || distinguishes numericPairs b3588) = true := by
  rw [show mixedCheck b3588 = true from (numericMixedCheck_eq b3588).symm.trans (by decide +kernel : numericMixedCheck b3588 = true), Bool.true_or]

private theorem pass3588 : (mixedCheck b3588 || distinguishes numericPairs b3588 || distinguishes (singletonReturnSignature [10,15]) b3588) = true := by
  rw [baseline3588, Bool.true_or]

def b3589 : Bucket := ([3016, 348, 1146], [[10, 6, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3589 : b3589.2.all (fun w => decide (numericShortKey w = b3589.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3589 : (mixedCheck b3589 || distinguishes numericPairs b3589) = true := by
  rw [show mixedCheck b3589 = true from (numericMixedCheck_eq b3589).symm.trans (by decide +kernel : numericMixedCheck b3589 = true), Bool.true_or]

private theorem pass3589 : (mixedCheck b3589 || distinguishes numericPairs b3589 || distinguishes (singletonReturnSignature [10,15]) b3589) = true := by
  rw [baseline3589, Bool.true_or]

def b3590 : Bucket := ([3017, 312, 969], [[7, 7, 6, 6, 2, 2, 2, 2, 1]])

private theorem hs3590 : b3590.2.all (fun w => decide (numericShortKey w = b3590.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3590 : (mixedCheck b3590 || distinguishes numericPairs b3590) = true := by
  rw [show mixedCheck b3590 = true from (numericMixedCheck_eq b3590).symm.trans (by decide +kernel : numericMixedCheck b3590 = true), Bool.true_or]

private theorem pass3590 : (mixedCheck b3590 || distinguishes numericPairs b3590 || distinguishes (singletonReturnSignature [10,15]) b3590) = true := by
  rw [baseline3590, Bool.true_or]

def b3591 : Bucket := ([3017, 327, 1019], [[6, 5, 5, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3591 : b3591.2.all (fun w => decide (numericShortKey w = b3591.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3591 : (mixedCheck b3591 || distinguishes numericPairs b3591) = true := by
  rw [show mixedCheck b3591 = true from (numericMixedCheck_eq b3591).symm.trans (by decide +kernel : numericMixedCheck b3591 = true), Bool.true_or]

private theorem pass3591 : (mixedCheck b3591 || distinguishes numericPairs b3591 || distinguishes (singletonReturnSignature [10,15]) b3591) = true := by
  rw [baseline3591, Bool.true_or]

def b3592 : Bucket := ([3017, 332, 1092], [[6, 6, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3592 : b3592.2.all (fun w => decide (numericShortKey w = b3592.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3592 : (mixedCheck b3592 || distinguishes numericPairs b3592) = true := by
  rw [show mixedCheck b3592 = true from (numericMixedCheck_eq b3592).symm.trans (by decide +kernel : numericMixedCheck b3592 = true), Bool.true_or]

private theorem pass3592 : (mixedCheck b3592 || distinguishes numericPairs b3592 || distinguishes (singletonReturnSignature [10,15]) b3592) = true := by
  rw [baseline3592, Bool.true_or]

def b3593 : Bucket := ([3017, 336, 1141], [[8, 4, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3593 : b3593.2.all (fun w => decide (numericShortKey w = b3593.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3593 : (mixedCheck b3593 || distinguishes numericPairs b3593) = true := by
  rw [show mixedCheck b3593 = true from (numericMixedCheck_eq b3593).symm.trans (by decide +kernel : numericMixedCheck b3593 = true), Bool.true_or]

private theorem pass3593 : (mixedCheck b3593 || distinguishes numericPairs b3593 || distinguishes (singletonReturnSignature [10,15]) b3593) = true := by
  rw [baseline3593, Bool.true_or]

def b3594 : Bucket := ([3019, 308, 987], [[7, 4, 4, 4, 3, 3, 3, 3, 2, 1, 1]])

private theorem hs3594 : b3594.2.all (fun w => decide (numericShortKey w = b3594.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3594 : (mixedCheck b3594 || distinguishes numericPairs b3594) = true := by
  rw [show mixedCheck b3594 = true from (numericMixedCheck_eq b3594).symm.trans (by decide +kernel : numericMixedCheck b3594 = true), Bool.true_or]

private theorem pass3594 : (mixedCheck b3594 || distinguishes numericPairs b3594 || distinguishes (singletonReturnSignature [10,15]) b3594) = true := by
  rw [baseline3594, Bool.true_or]

def b3595 : Bucket := ([3019, 314, 972], [[6, 6, 6, 5, 3, 2, 2, 2, 2, 1]])

private theorem hs3595 : b3595.2.all (fun w => decide (numericShortKey w = b3595.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3595 : (mixedCheck b3595 || distinguishes numericPairs b3595) = true := by
  rw [show mixedCheck b3595 = true from (numericMixedCheck_eq b3595).symm.trans (by decide +kernel : numericMixedCheck b3595 = true), Bool.true_or]

private theorem pass3595 : (mixedCheck b3595 || distinguishes numericPairs b3595 || distinguishes (singletonReturnSignature [10,15]) b3595) = true := by
  rw [baseline3595, Bool.true_or]

def b3596 : Bucket := ([3019, 327, 1031], [[8, 7, 7, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs3596 : b3596.2.all (fun w => decide (numericShortKey w = b3596.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3596 : (mixedCheck b3596 || distinguishes numericPairs b3596) = true := by
  rw [show mixedCheck b3596 = true from (numericMixedCheck_eq b3596).symm.trans (by decide +kernel : numericMixedCheck b3596 = true), Bool.true_or]

private theorem pass3596 : (mixedCheck b3596 || distinguishes numericPairs b3596 || distinguishes (singletonReturnSignature [10,15]) b3596) = true := by
  rw [baseline3596, Bool.true_or]

def b3597 : Bucket := ([3020, 314, 978], [[6, 6, 4, 4, 3, 2, 2, 2, 2, 2, 2]])

private theorem hs3597 : b3597.2.all (fun w => decide (numericShortKey w = b3597.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3597 : (mixedCheck b3597 || distinguishes numericPairs b3597) = true := by
  rw [show mixedCheck b3597 = true from (numericMixedCheck_eq b3597).symm.trans (by decide +kernel : numericMixedCheck b3597 = true), Bool.true_or]

private theorem pass3597 : (mixedCheck b3597 || distinguishes numericPairs b3597 || distinguishes (singletonReturnSignature [10,15]) b3597) = true := by
  rw [baseline3597, Bool.true_or]

def b3598 : Bucket := ([3020, 331, 1073], [[7, 7, 5, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs3598 : b3598.2.all (fun w => decide (numericShortKey w = b3598.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3598 : (mixedCheck b3598 || distinguishes numericPairs b3598) = true := by
  rw [show mixedCheck b3598 = true from (numericMixedCheck_eq b3598).symm.trans (by decide +kernel : numericMixedCheck b3598 = true), Bool.true_or]

private theorem pass3598 : (mixedCheck b3598 || distinguishes numericPairs b3598 || distinguishes (singletonReturnSignature [10,15]) b3598) = true := by
  rw [baseline3598, Bool.true_or]

def b3599 : Bucket := ([3020, 359, 1265], [[13, 6, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1], [13, 7, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3599 : b3599.2.all (fun w => decide (numericShortKey w = b3599.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3599 : (mixedCheck b3599 || distinguishes numericPairs b3599) = true := by
  rw [show mixedCheck b3599 = true from (numericMixedCheck_eq b3599).symm.trans (by decide +kernel : numericMixedCheck b3599 = true), Bool.true_or]

private theorem pass3599 : (mixedCheck b3599 || distinguishes numericPairs b3599 || distinguishes (singletonReturnSignature [10,15]) b3599) = true := by
  rw [baseline3599, Bool.true_or]

def b3600 : Bucket := ([3021, 315, 1019], [[8, 4, 4, 4, 3, 3, 3, 2, 2, 2]])

private theorem hs3600 : b3600.2.all (fun w => decide (numericShortKey w = b3600.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3600 : (mixedCheck b3600 || distinguishes numericPairs b3600) = true := by
  rw [show mixedCheck b3600 = true from (numericMixedCheck_eq b3600).symm.trans (by decide +kernel : numericMixedCheck b3600 = true), Bool.true_or]

private theorem pass3600 : (mixedCheck b3600 || distinguishes numericPairs b3600 || distinguishes (singletonReturnSignature [10,15]) b3600) = true := by
  rw [baseline3600, Bool.true_or]

def b3601 : Bucket := ([3021, 350, 1176], [[10, 5, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3601 : b3601.2.all (fun w => decide (numericShortKey w = b3601.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3601 : (mixedCheck b3601 || distinguishes numericPairs b3601) = true := by
  rw [show mixedCheck b3601 = true from (numericMixedCheck_eq b3601).symm.trans (by decide +kernel : numericMixedCheck b3601 = true), Bool.true_or]

private theorem pass3601 : (mixedCheck b3601 || distinguishes numericPairs b3601 || distinguishes (singletonReturnSignature [10,15]) b3601) = true := by
  rw [baseline3601, Bool.true_or]

def b3602 : Bucket := ([3022, 301, 918], [[7, 7, 5, 4, 4, 4, 3, 1]])

private theorem hs3602 : b3602.2.all (fun w => decide (numericShortKey w = b3602.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3602 : (mixedCheck b3602 || distinguishes numericPairs b3602) = true := by
  rw [show mixedCheck b3602 = true from (numericMixedCheck_eq b3602).symm.trans (by decide +kernel : numericMixedCheck b3602 = true), Bool.true_or]

private theorem pass3602 : (mixedCheck b3602 || distinguishes numericPairs b3602 || distinguishes (singletonReturnSignature [10,15]) b3602) = true := by
  rw [baseline3602, Bool.true_or]

def b3603 : Bucket := ([3022, 348, 1138], [[10, 6, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3603 : b3603.2.all (fun w => decide (numericShortKey w = b3603.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3603 : (mixedCheck b3603 || distinguishes numericPairs b3603) = true := by
  rw [show mixedCheck b3603 = true from (numericMixedCheck_eq b3603).symm.trans (by decide +kernel : numericMixedCheck b3603 = true), Bool.true_or]

private theorem pass3603 : (mixedCheck b3603 || distinguishes numericPairs b3603 || distinguishes (singletonReturnSignature [10,15]) b3603) = true := by
  rw [baseline3603, Bool.true_or]

def b3604 : Bucket := ([3023, 333, 1086], [[7, 5, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3604 : b3604.2.all (fun w => decide (numericShortKey w = b3604.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3604 : (mixedCheck b3604 || distinguishes numericPairs b3604) = true := by
  rw [show mixedCheck b3604 = true from (numericMixedCheck_eq b3604).symm.trans (by decide +kernel : numericMixedCheck b3604 = true), Bool.true_or]

private theorem pass3604 : (mixedCheck b3604 || distinguishes numericPairs b3604 || distinguishes (singletonReturnSignature [10,15]) b3604) = true := by
  rw [baseline3604, Bool.true_or]

def b3605 : Bucket := ([3023, 344, 1137], [[12, 4, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1], [12, 10, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3605 : b3605.2.all (fun w => decide (numericShortKey w = b3605.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3605 : (mixedCheck b3605 || distinguishes numericPairs b3605) = true := by
  rw [show mixedCheck b3605 = true from (numericMixedCheck_eq b3605).symm.trans (by decide +kernel : numericMixedCheck b3605 = true), Bool.true_or]

private theorem pass3605 : (mixedCheck b3605 || distinguishes numericPairs b3605 || distinguishes (singletonReturnSignature [10,15]) b3605) = true := by
  rw [baseline3605, Bool.true_or]

def b3606 : Bucket := ([3024, 298, 920], [[7, 5, 5, 5, 4, 4, 3, 1, 1]])

private theorem hs3606 : b3606.2.all (fun w => decide (numericShortKey w = b3606.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3606 : (mixedCheck b3606 || distinguishes numericPairs b3606) = true := by
  rw [show mixedCheck b3606 = true from (numericMixedCheck_eq b3606).symm.trans (by decide +kernel : numericMixedCheck b3606 = true), Bool.true_or]

private theorem pass3606 : (mixedCheck b3606 || distinguishes numericPairs b3606 || distinguishes (singletonReturnSignature [10,15]) b3606) = true := by
  rw [baseline3606, Bool.true_or]

def b3607 : Bucket := ([3024, 328, 1036], [[8, 7, 6, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs3607 : b3607.2.all (fun w => decide (numericShortKey w = b3607.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3607 : (mixedCheck b3607 || distinguishes numericPairs b3607) = true := by
  rw [show mixedCheck b3607 = true from (numericMixedCheck_eq b3607).symm.trans (by decide +kernel : numericMixedCheck b3607 = true), Bool.true_or]

private theorem pass3607 : (mixedCheck b3607 || distinguishes numericPairs b3607 || distinguishes (singletonReturnSignature [10,15]) b3607) = true := by
  rw [baseline3607, Bool.true_or]

def b3608 : Bucket := ([3024, 328, 1100], [[9, 4, 4, 4, 4, 4, 1, 1, 1, 1, 1, 1]])

private theorem hs3608 : b3608.2.all (fun w => decide (numericShortKey w = b3608.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3608 : (mixedCheck b3608 || distinguishes numericPairs b3608) = true := by
  rw [show mixedCheck b3608 = true from (numericMixedCheck_eq b3608).symm.trans (by decide +kernel : numericMixedCheck b3608 = true), Bool.true_or]

private theorem pass3608 : (mixedCheck b3608 || distinguishes numericPairs b3608 || distinguishes (singletonReturnSignature [10,15]) b3608) = true := by
  rw [baseline3608, Bool.true_or]

def b3609 : Bucket := ([3024, 348, 1204], [[11, 4, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3609 : b3609.2.all (fun w => decide (numericShortKey w = b3609.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3609 : (mixedCheck b3609 || distinguishes numericPairs b3609) = true := by
  rw [show mixedCheck b3609 = true from (numericMixedCheck_eq b3609).symm.trans (by decide +kernel : numericMixedCheck b3609 = true), Bool.true_or]

private theorem pass3609 : (mixedCheck b3609 || distinguishes numericPairs b3609 || distinguishes (singletonReturnSignature [10,15]) b3609) = true := by
  rw [baseline3609, Bool.true_or]

def b3610 : Bucket := ([3025, 299, 913], [[7, 6, 5, 4, 4, 4, 3, 2]])

private theorem hs3610 : b3610.2.all (fun w => decide (numericShortKey w = b3610.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3610 : (mixedCheck b3610 || distinguishes numericPairs b3610) = true := by
  rw [show mixedCheck b3610 = true from (numericMixedCheck_eq b3610).symm.trans (by decide +kernel : numericMixedCheck b3610 = true), Bool.true_or]

private theorem pass3610 : (mixedCheck b3610 || distinguishes numericPairs b3610 || distinguishes (singletonReturnSignature [10,15]) b3610) = true := by
  rw [baseline3610, Bool.true_or]

def b3611 : Bucket := ([3025, 302, 922], [[7, 6, 6, 4, 4, 4, 2, 2]])

private theorem hs3611 : b3611.2.all (fun w => decide (numericShortKey w = b3611.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3611 : (mixedCheck b3611 || distinguishes numericPairs b3611) = true := by
  rw [show mixedCheck b3611 = true from (numericMixedCheck_eq b3611).symm.trans (by decide +kernel : numericMixedCheck b3611 = true), Bool.true_or]

private theorem pass3611 : (mixedCheck b3611 || distinguishes numericPairs b3611 || distinguishes (singletonReturnSignature [10,15]) b3611) = true := by
  rw [baseline3611, Bool.true_or]

def b3612 : Bucket := ([3025, 340, 1110], [[8, 7, 6, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3612 : b3612.2.all (fun w => decide (numericShortKey w = b3612.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3612 : (mixedCheck b3612 || distinguishes numericPairs b3612) = true := by
  rw [show mixedCheck b3612 = true from (numericMixedCheck_eq b3612).symm.trans (by decide +kernel : numericMixedCheck b3612 = true), Bool.true_or]

private theorem pass3612 : (mixedCheck b3612 || distinguishes numericPairs b3612 || distinguishes (singletonReturnSignature [10,15]) b3612) = true := by
  rw [baseline3612, Bool.true_or]

def b3613 : Bucket := ([3026, 309, 966], [[6, 6, 6, 4, 4, 3, 3, 1, 1, 1]])

private theorem hs3613 : b3613.2.all (fun w => decide (numericShortKey w = b3613.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3613 : (mixedCheck b3613 || distinguishes numericPairs b3613) = true := by
  rw [show mixedCheck b3613 = true from (numericMixedCheck_eq b3613).symm.trans (by decide +kernel : numericMixedCheck b3613 = true), Bool.true_or]

private theorem pass3613 : (mixedCheck b3613 || distinguishes numericPairs b3613 || distinguishes (singletonReturnSignature [10,15]) b3613) = true := by
  rw [baseline3613, Bool.true_or]

def b3614 : Bucket := ([3026, 327, 1055], [[6, 6, 4, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3614 : b3614.2.all (fun w => decide (numericShortKey w = b3614.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3614 : (mixedCheck b3614 || distinguishes numericPairs b3614) = true := by
  rw [show mixedCheck b3614 = true from (numericMixedCheck_eq b3614).symm.trans (by decide +kernel : numericMixedCheck b3614 = true), Bool.true_or]

private theorem pass3614 : (mixedCheck b3614 || distinguishes numericPairs b3614 || distinguishes (singletonReturnSignature [10,15]) b3614) = true := by
  rw [baseline3614, Bool.true_or]

def b3615 : Bucket := ([3026, 330, 1088], [[6, 6, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3615 : b3615.2.all (fun w => decide (numericShortKey w = b3615.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3615 : (mixedCheck b3615 || distinguishes numericPairs b3615) = true := by
  rw [show mixedCheck b3615 = true from (numericMixedCheck_eq b3615).symm.trans (by decide +kernel : numericMixedCheck b3615 = true), Bool.true_or]

private theorem pass3615 : (mixedCheck b3615 || distinguishes numericPairs b3615 || distinguishes (singletonReturnSignature [10,15]) b3615) = true := by
  rw [baseline3615, Bool.true_or]

def b3616 : Bucket := ([3026, 334, 1096], [[10, 10, 6, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3616 : b3616.2.all (fun w => decide (numericShortKey w = b3616.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3616 : (mixedCheck b3616 || distinguishes numericPairs b3616) = true := by
  rw [show mixedCheck b3616 = true from (numericMixedCheck_eq b3616).symm.trans (by decide +kernel : numericMixedCheck b3616 = true), Bool.true_or]

private theorem pass3616 : (mixedCheck b3616 || distinguishes numericPairs b3616 || distinguishes (singletonReturnSignature [10,15]) b3616) = true := by
  rw [baseline3616, Bool.true_or]

def b3617 : Bucket := ([3026, 346, 1120], [[9, 8, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3617 : b3617.2.all (fun w => decide (numericShortKey w = b3617.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3617 : (mixedCheck b3617 || distinguishes numericPairs b3617) = true := by
  rw [show mixedCheck b3617 = true from (numericMixedCheck_eq b3617).symm.trans (by decide +kernel : numericMixedCheck b3617 = true), Bool.true_or]

private theorem pass3617 : (mixedCheck b3617 || distinguishes numericPairs b3617 || distinguishes (singletonReturnSignature [10,15]) b3617) = true := by
  rw [baseline3617, Bool.true_or]

def b3618 : Bucket := ([3027, 303, 947], [[8, 5, 5, 4, 4, 4, 3, 2], [8, 8, 7, 6, 3, 1, 1, 1]])

private theorem hs3618 : b3618.2.all (fun w => decide (numericShortKey w = b3618.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3618 : (mixedCheck b3618 || distinguishes numericPairs b3618) = true := by
  rw [show mixedCheck b3618 = true from (numericMixedCheck_eq b3618).symm.trans (by decide +kernel : numericMixedCheck b3618 = true), Bool.true_or]

private theorem pass3618 : (mixedCheck b3618 || distinguishes numericPairs b3618 || distinguishes (singletonReturnSignature [10,15]) b3618) = true := by
  rw [baseline3618, Bool.true_or]

def b3619 : Bucket := ([3027, 319, 1043], [[8, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs3619 : b3619.2.all (fun w => decide (numericShortKey w = b3619.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3619 : (mixedCheck b3619 || distinguishes numericPairs b3619) = true := by
  rw [show mixedCheck b3619 = true from (numericMixedCheck_eq b3619).symm.trans (by decide +kernel : numericMixedCheck b3619 = true), Bool.true_or]

private theorem pass3619 : (mixedCheck b3619 || distinguishes numericPairs b3619 || distinguishes (singletonReturnSignature [10,15]) b3619) = true := by
  rw [baseline3619, Bool.true_or]

def b3620 : Bucket := ([3027, 335, 1080], [[7, 6, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3620 : b3620.2.all (fun w => decide (numericShortKey w = b3620.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3620 : (mixedCheck b3620 || distinguishes numericPairs b3620) = true := by
  rw [show mixedCheck b3620 = true from (numericMixedCheck_eq b3620).symm.trans (by decide +kernel : numericMixedCheck b3620 = true), Bool.true_or]

private theorem pass3620 : (mixedCheck b3620 || distinguishes numericPairs b3620 || distinguishes (singletonReturnSignature [10,15]) b3620) = true := by
  rw [baseline3620, Bool.true_or]

def b3621 : Bucket := ([3027, 339, 1096], [[8, 6, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3621 : b3621.2.all (fun w => decide (numericShortKey w = b3621.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3621 : (mixedCheck b3621 || distinguishes numericPairs b3621) = true := by
  rw [show mixedCheck b3621 = true from (numericMixedCheck_eq b3621).symm.trans (by decide +kernel : numericMixedCheck b3621 = true), Bool.true_or]

private theorem pass3621 : (mixedCheck b3621 || distinguishes numericPairs b3621 || distinguishes (singletonReturnSignature [10,15]) b3621) = true := by
  rw [baseline3621, Bool.true_or]

def b3622 : Bucket := ([3028, 321, 1029], [[6, 6, 6, 4, 4, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs3622 : b3622.2.all (fun w => decide (numericShortKey w = b3622.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3622 : (mixedCheck b3622 || distinguishes numericPairs b3622) = true := by
  rw [show mixedCheck b3622 = true from (numericMixedCheck_eq b3622).symm.trans (by decide +kernel : numericMixedCheck b3622 = true), Bool.true_or]

private theorem pass3622 : (mixedCheck b3622 || distinguishes numericPairs b3622 || distinguishes (singletonReturnSignature [10,15]) b3622) = true := by
  rw [baseline3622, Bool.true_or]

def b3623 : Bucket := ([3028, 341, 1107], [[7, 7, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3623 : b3623.2.all (fun w => decide (numericShortKey w = b3623.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3623 : (mixedCheck b3623 || distinguishes numericPairs b3623) = true := by
  rw [show mixedCheck b3623 = true from (numericMixedCheck_eq b3623).symm.trans (by decide +kernel : numericMixedCheck b3623 = true), Bool.true_or]

private theorem pass3623 : (mixedCheck b3623 || distinguishes numericPairs b3623 || distinguishes (singletonReturnSignature [10,15]) b3623) = true := by
  rw [baseline3623, Bool.true_or]

def b3624 : Bucket := ([3029, 311, 955], [[6, 5, 5, 4, 3, 2, 2, 2, 2, 2, 2]])

private theorem hs3624 : b3624.2.all (fun w => decide (numericShortKey w = b3624.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3624 : (mixedCheck b3624 || distinguishes numericPairs b3624) = true := by
  rw [show mixedCheck b3624 = true from (numericMixedCheck_eq b3624).symm.trans (by decide +kernel : numericMixedCheck b3624 = true), Bool.true_or]

private theorem pass3624 : (mixedCheck b3624 || distinguishes numericPairs b3624 || distinguishes (singletonReturnSignature [10,15]) b3624) = true := by
  rw [baseline3624, Bool.true_or]

def b3625 : Bucket := ([3029, 318, 1022], [[6, 4, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs3625 : b3625.2.all (fun w => decide (numericShortKey w = b3625.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3625 : (mixedCheck b3625 || distinguishes numericPairs b3625) = true := by
  rw [show mixedCheck b3625 = true from (numericMixedCheck_eq b3625).symm.trans (by decide +kernel : numericMixedCheck b3625 = true), Bool.true_or]

private theorem pass3625 : (mixedCheck b3625 || distinguishes numericPairs b3625 || distinguishes (singletonReturnSignature [10,15]) b3625) = true := by
  rw [baseline3625, Bool.true_or]

def b3626 : Bucket := ([3029, 350, 1191], [[10, 5, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3626 : b3626.2.all (fun w => decide (numericShortKey w = b3626.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3626 : (mixedCheck b3626 || distinguishes numericPairs b3626) = true := by
  rw [show mixedCheck b3626 = true from (numericMixedCheck_eq b3626).symm.trans (by decide +kernel : numericMixedCheck b3626 = true), Bool.true_or]

private theorem pass3626 : (mixedCheck b3626 || distinguishes numericPairs b3626 || distinguishes (singletonReturnSignature [10,15]) b3626) = true := by
  rw [baseline3626, Bool.true_or]

def b3627 : Bucket := ([3029, 354, 1191], [[12, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3627 : b3627.2.all (fun w => decide (numericShortKey w = b3627.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3627 : (mixedCheck b3627 || distinguishes numericPairs b3627) = true := by
  rw [show mixedCheck b3627 = true from (numericMixedCheck_eq b3627).symm.trans (by decide +kernel : numericMixedCheck b3627 = true), Bool.true_or]

private theorem pass3627 : (mixedCheck b3627 || distinguishes numericPairs b3627 || distinguishes (singletonReturnSignature [10,15]) b3627) = true := by
  rw [baseline3627, Bool.true_or]

def b3628 : Bucket := ([3029, 357, 1219], [[13, 5, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3628 : b3628.2.all (fun w => decide (numericShortKey w = b3628.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3628 : (mixedCheck b3628 || distinguishes numericPairs b3628) = true := by
  rw [show mixedCheck b3628 = true from (numericMixedCheck_eq b3628).symm.trans (by decide +kernel : numericMixedCheck b3628 = true), Bool.true_or]

private theorem pass3628 : (mixedCheck b3628 || distinguishes numericPairs b3628 || distinguishes (singletonReturnSignature [10,15]) b3628) = true := by
  rw [baseline3628, Bool.true_or]

def b3629 : Bucket := ([3030, 309, 971], [[8, 8, 8, 5, 2, 1, 1, 1, 1]])

private theorem hs3629 : b3629.2.all (fun w => decide (numericShortKey w = b3629.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3629 : (mixedCheck b3629 || distinguishes numericPairs b3629) = true := by
  rw [show mixedCheck b3629 = true from (numericMixedCheck_eq b3629).symm.trans (by decide +kernel : numericMixedCheck b3629 = true), Bool.true_or]

private theorem pass3629 : (mixedCheck b3629 || distinguishes numericPairs b3629 || distinguishes (singletonReturnSignature [10,15]) b3629) = true := by
  rw [baseline3629, Bool.true_or]

def b3630 : Bucket := ([3030, 320, 1010], [[7, 6, 6, 6, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3630 : b3630.2.all (fun w => decide (numericShortKey w = b3630.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3630 : (mixedCheck b3630 || distinguishes numericPairs b3630) = true := by
  rw [show mixedCheck b3630 = true from (numericMixedCheck_eq b3630).symm.trans (by decide +kernel : numericMixedCheck b3630 = true), Bool.true_or]

private theorem pass3630 : (mixedCheck b3630 || distinguishes numericPairs b3630 || distinguishes (singletonReturnSignature [10,15]) b3630) = true := by
  rw [baseline3630, Bool.true_or]

def b3631 : Bucket := ([3030, 333, 1090], [[7, 4, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3631 : b3631.2.all (fun w => decide (numericShortKey w = b3631.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3631 : (mixedCheck b3631 || distinguishes numericPairs b3631) = true := by
  rw [show mixedCheck b3631 = true from (numericMixedCheck_eq b3631).symm.trans (by decide +kernel : numericMixedCheck b3631 = true), Bool.true_or]

private theorem pass3631 : (mixedCheck b3631 || distinguishes numericPairs b3631 || distinguishes (singletonReturnSignature [10,15]) b3631) = true := by
  rw [baseline3631, Bool.true_or]

def b3632 : Bucket := ([3030, 334, 1063], [[6, 6, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3632 : b3632.2.all (fun w => decide (numericShortKey w = b3632.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3632 : (mixedCheck b3632 || distinguishes numericPairs b3632) = true := by
  rw [show mixedCheck b3632 = true from (numericMixedCheck_eq b3632).symm.trans (by decide +kernel : numericMixedCheck b3632 = true), Bool.true_or]

private theorem pass3632 : (mixedCheck b3632 || distinguishes numericPairs b3632 || distinguishes (singletonReturnSignature [10,15]) b3632) = true := by
  rw [baseline3632, Bool.true_or]

def b3633 : Bucket := ([3031, 314, 979], [[6, 6, 6, 4, 4, 2, 2, 2, 2, 1]])

private theorem hs3633 : b3633.2.all (fun w => decide (numericShortKey w = b3633.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3633 : (mixedCheck b3633 || distinguishes numericPairs b3633) = true := by
  rw [show mixedCheck b3633 = true from (numericMixedCheck_eq b3633).symm.trans (by decide +kernel : numericMixedCheck b3633 = true), Bool.true_or]

private theorem pass3633 : (mixedCheck b3633 || distinguishes numericPairs b3633 || distinguishes (singletonReturnSignature [10,15]) b3633) = true := by
  rw [baseline3633, Bool.true_or]

def b3634 : Bucket := ([3031, 334, 1106], [[7, 6, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3634 : b3634.2.all (fun w => decide (numericShortKey w = b3634.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3634 : (mixedCheck b3634 || distinguishes numericPairs b3634) = true := by
  rw [show mixedCheck b3634 = true from (numericMixedCheck_eq b3634).symm.trans (by decide +kernel : numericMixedCheck b3634 = true), Bool.true_or]

private theorem pass3634 : (mixedCheck b3634 || distinguishes numericPairs b3634 || distinguishes (singletonReturnSignature [10,15]) b3634) = true := by
  rw [baseline3634, Bool.true_or]

def b3635 : Bucket := ([3032, 313, 963], [[7, 7, 7, 3, 3, 3, 3, 1, 1]])

private theorem hs3635 : b3635.2.all (fun w => decide (numericShortKey w = b3635.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3635 : (mixedCheck b3635 || distinguishes numericPairs b3635) = true := by
  rw [show mixedCheck b3635 = true from (numericMixedCheck_eq b3635).symm.trans (by decide +kernel : numericMixedCheck b3635 = true), Bool.true_or]

private theorem pass3635 : (mixedCheck b3635 || distinguishes numericPairs b3635 || distinguishes (singletonReturnSignature [10,15]) b3635) = true := by
  rw [baseline3635, Bool.true_or]

def b3636 : Bucket := ([3032, 338, 1088], [[7, 6, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3636 : b3636.2.all (fun w => decide (numericShortKey w = b3636.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3636 : (mixedCheck b3636 || distinguishes numericPairs b3636) = true := by
  rw [show mixedCheck b3636 = true from (numericMixedCheck_eq b3636).symm.trans (by decide +kernel : numericMixedCheck b3636 = true), Bool.true_or]

private theorem pass3636 : (mixedCheck b3636 || distinguishes numericPairs b3636 || distinguishes (singletonReturnSignature [10,15]) b3636) = true := by
  rw [baseline3636, Bool.true_or]

def b3637 : Bucket := ([3034, 297, 926], [[8, 5, 4, 4, 4, 4, 4, 1, 1]])

private theorem hs3637 : b3637.2.all (fun w => decide (numericShortKey w = b3637.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3637 : (mixedCheck b3637 || distinguishes numericPairs b3637) = true := by
  rw [show mixedCheck b3637 = true from (numericMixedCheck_eq b3637).symm.trans (by decide +kernel : numericMixedCheck b3637 = true), Bool.true_or]

private theorem pass3637 : (mixedCheck b3637 || distinguishes numericPairs b3637 || distinguishes (singletonReturnSignature [10,15]) b3637) = true := by
  rw [baseline3637, Bool.true_or]

def b3638 : Bucket := ([3035, 344, 1143], [[9, 9, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3638 : b3638.2.all (fun w => decide (numericShortKey w = b3638.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3638 : (mixedCheck b3638 || distinguishes numericPairs b3638) = true := by
  rw [show mixedCheck b3638 = true from (numericMixedCheck_eq b3638).symm.trans (by decide +kernel : numericMixedCheck b3638 = true), Bool.true_or]

private theorem pass3638 : (mixedCheck b3638 || distinguishes numericPairs b3638 || distinguishes (singletonReturnSignature [10,15]) b3638) = true := by
  rw [baseline3638, Bool.true_or]

def b3639 : Bucket := ([3036, 314, 1011], [[7, 6, 3, 3, 3, 3, 3, 3, 2, 1, 1]])

private theorem hs3639 : b3639.2.all (fun w => decide (numericShortKey w = b3639.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3639 : (mixedCheck b3639 || distinguishes numericPairs b3639) = true := by
  rw [show mixedCheck b3639 = true from (numericMixedCheck_eq b3639).symm.trans (by decide +kernel : numericMixedCheck b3639 = true), Bool.true_or]

private theorem pass3639 : (mixedCheck b3639 || distinguishes numericPairs b3639 || distinguishes (singletonReturnSignature [10,15]) b3639) = true := by
  rw [baseline3639, Bool.true_or]

def b3640 : Bucket := ([3037, 326, 1061], [[6, 5, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3640 : b3640.2.all (fun w => decide (numericShortKey w = b3640.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3640 : (mixedCheck b3640 || distinguishes numericPairs b3640) = true := by
  rw [show mixedCheck b3640 = true from (numericMixedCheck_eq b3640).symm.trans (by decide +kernel : numericMixedCheck b3640 = true), Bool.true_or]

private theorem pass3640 : (mixedCheck b3640 || distinguishes numericPairs b3640 || distinguishes (singletonReturnSignature [10,15]) b3640) = true := by
  rw [baseline3640, Bool.true_or]

def b3641 : Bucket := ([3037, 328, 1041], [[6, 5, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3641 : b3641.2.all (fun w => decide (numericShortKey w = b3641.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3641 : (mixedCheck b3641 || distinguishes numericPairs b3641) = true := by
  rw [show mixedCheck b3641 = true from (numericMixedCheck_eq b3641).symm.trans (by decide +kernel : numericMixedCheck b3641 = true), Bool.true_or]

private theorem pass3641 : (mixedCheck b3641 || distinguishes numericPairs b3641 || distinguishes (singletonReturnSignature [10,15]) b3641) = true := by
  rw [baseline3641, Bool.true_or]

def b3642 : Bucket := ([3038, 302, 926], [[7, 5, 5, 5, 3, 3, 3, 3, 1]])

private theorem hs3642 : b3642.2.all (fun w => decide (numericShortKey w = b3642.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3642 : (mixedCheck b3642 || distinguishes numericPairs b3642) = true := by
  rw [show mixedCheck b3642 = true from (numericMixedCheck_eq b3642).symm.trans (by decide +kernel : numericMixedCheck b3642 = true), Bool.true_or]

private theorem pass3642 : (mixedCheck b3642 || distinguishes numericPairs b3642 || distinguishes (singletonReturnSignature [10,15]) b3642) = true := by
  rw [baseline3642, Bool.true_or]

def b3643 : Bucket := ([3038, 304, 948], [[6, 6, 5, 5, 4, 4, 2, 1, 1, 1]])

private theorem hs3643 : b3643.2.all (fun w => decide (numericShortKey w = b3643.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3643 : (mixedCheck b3643 || distinguishes numericPairs b3643) = true := by
  rw [show mixedCheck b3643 = true from (numericMixedCheck_eq b3643).symm.trans (by decide +kernel : numericMixedCheck b3643 = true), Bool.true_or]

private theorem pass3643 : (mixedCheck b3643 || distinguishes numericPairs b3643 || distinguishes (singletonReturnSignature [10,15]) b3643) = true := by
  rw [baseline3643, Bool.true_or]

def b3644 : Bucket := ([3038, 304, 953], [[8, 5, 5, 5, 4, 4, 2, 2], [8, 8, 6, 6, 4, 1, 1, 1]])

private theorem hs3644 : b3644.2.all (fun w => decide (numericShortKey w = b3644.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3644 : (mixedCheck b3644 || distinguishes numericPairs b3644) = true := by
  rw [show mixedCheck b3644 = true from (numericMixedCheck_eq b3644).symm.trans (by decide +kernel : numericMixedCheck b3644 = true), Bool.true_or]

private theorem pass3644 : (mixedCheck b3644 || distinguishes numericPairs b3644 || distinguishes (singletonReturnSignature [10,15]) b3644) = true := by
  rw [baseline3644, Bool.true_or]

def b3645 : Bucket := ([3038, 318, 1016], [[7, 7, 6, 6, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs3645 : b3645.2.all (fun w => decide (numericShortKey w = b3645.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3645 : (mixedCheck b3645 || distinguishes numericPairs b3645) = true := by
  rw [show mixedCheck b3645 = true from (numericMixedCheck_eq b3645).symm.trans (by decide +kernel : numericMixedCheck b3645 = true), Bool.true_or]

private theorem pass3645 : (mixedCheck b3645 || distinguishes numericPairs b3645 || distinguishes (singletonReturnSignature [10,15]) b3645) = true := by
  rw [baseline3645, Bool.true_or]

def b3646 : Bucket := ([3038, 322, 1032], [[6, 6, 6, 3, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs3646 : b3646.2.all (fun w => decide (numericShortKey w = b3646.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3646 : (mixedCheck b3646 || distinguishes numericPairs b3646) = true := by
  rw [show mixedCheck b3646 = true from (numericMixedCheck_eq b3646).symm.trans (by decide +kernel : numericMixedCheck b3646 = true), Bool.true_or]

private theorem pass3646 : (mixedCheck b3646 || distinguishes numericPairs b3646 || distinguishes (singletonReturnSignature [10,15]) b3646) = true := by
  rw [baseline3646, Bool.true_or]

def b3647 : Bucket := ([3038, 340, 1130], [[9, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3647 : b3647.2.all (fun w => decide (numericShortKey w = b3647.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3647 : (mixedCheck b3647 || distinguishes numericPairs b3647) = true := by
  rw [show mixedCheck b3647 = true from (numericMixedCheck_eq b3647).symm.trans (by decide +kernel : numericMixedCheck b3647 = true), Bool.true_or]

private theorem pass3647 : (mixedCheck b3647 || distinguishes numericPairs b3647 || distinguishes (singletonReturnSignature [10,15]) b3647) = true := by
  rw [baseline3647, Bool.true_or]

def b3648 : Bucket := ([3038, 349, 1210], [[12, 4, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1], [12, 5, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3648 : b3648.2.all (fun w => decide (numericShortKey w = b3648.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3648 : (mixedCheck b3648 || distinguishes numericPairs b3648) = true := by
  rw [show mixedCheck b3648 = true from (numericMixedCheck_eq b3648).symm.trans (by decide +kernel : numericMixedCheck b3648 = true), Bool.true_or]

private theorem pass3648 : (mixedCheck b3648 || distinguishes numericPairs b3648 || distinguishes (singletonReturnSignature [10,15]) b3648) = true := by
  rw [baseline3648, Bool.true_or]

def b3649 : Bucket := ([3039, 309, 975], [[6, 6, 4, 3, 3, 3, 3, 3, 2, 1, 1]])

private theorem hs3649 : b3649.2.all (fun w => decide (numericShortKey w = b3649.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3649 : (mixedCheck b3649 || distinguishes numericPairs b3649) = true := by
  rw [show mixedCheck b3649 = true from (numericMixedCheck_eq b3649).symm.trans (by decide +kernel : numericMixedCheck b3649 = true), Bool.true_or]

private theorem pass3649 : (mixedCheck b3649 || distinguishes numericPairs b3649 || distinguishes (singletonReturnSignature [10,15]) b3649) = true := by
  rw [baseline3649, Bool.true_or]

def b3650 : Bucket := ([3039, 327, 1066], [[8, 5, 5, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs3650 : b3650.2.all (fun w => decide (numericShortKey w = b3650.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3650 : (mixedCheck b3650 || distinguishes numericPairs b3650) = true := by
  rw [show mixedCheck b3650 = true from (numericMixedCheck_eq b3650).symm.trans (by decide +kernel : numericMixedCheck b3650 = true), Bool.true_or]

private theorem pass3650 : (mixedCheck b3650 || distinguishes numericPairs b3650 || distinguishes (singletonReturnSignature [10,15]) b3650) = true := by
  rw [baseline3650, Bool.true_or]

def b3651 : Bucket := ([3039, 341, 1090], [[8, 6, 6, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3651 : b3651.2.all (fun w => decide (numericShortKey w = b3651.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3651 : (mixedCheck b3651 || distinguishes numericPairs b3651) = true := by
  rw [show mixedCheck b3651 = true from (numericMixedCheck_eq b3651).symm.trans (by decide +kernel : numericMixedCheck b3651 = true), Bool.true_or]

private theorem pass3651 : (mixedCheck b3651 || distinguishes numericPairs b3651 || distinguishes (singletonReturnSignature [10,15]) b3651) = true := by
  rw [baseline3651, Bool.true_or]

def b3652 : Bucket := ([3039, 348, 1183], [[10, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3652 : b3652.2.all (fun w => decide (numericShortKey w = b3652.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3652 : (mixedCheck b3652 || distinguishes numericPairs b3652) = true := by
  rw [show mixedCheck b3652 = true from (numericMixedCheck_eq b3652).symm.trans (by decide +kernel : numericMixedCheck b3652 = true), Bool.true_or]

private theorem pass3652 : (mixedCheck b3652 || distinguishes numericPairs b3652 || distinguishes (singletonReturnSignature [10,15]) b3652) = true := by
  rw [baseline3652, Bool.true_or]

def b3653 : Bucket := ([3040, 331, 1057], [[9, 7, 3, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs3653 : b3653.2.all (fun w => decide (numericShortKey w = b3653.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3653 : (mixedCheck b3653 || distinguishes numericPairs b3653) = true := by
  rw [show mixedCheck b3653 = true from (numericMixedCheck_eq b3653).symm.trans (by decide +kernel : numericMixedCheck b3653 = true), Bool.true_or]

private theorem pass3653 : (mixedCheck b3653 || distinguishes numericPairs b3653 || distinguishes (singletonReturnSignature [10,15]) b3653) = true := by
  rw [baseline3653, Bool.true_or]

def b3654 : Bucket := ([3040, 340, 1150], [[9, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3654 : b3654.2.all (fun w => decide (numericShortKey w = b3654.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3654 : (mixedCheck b3654 || distinguishes numericPairs b3654) = true := by
  rw [show mixedCheck b3654 = true from (numericMixedCheck_eq b3654).symm.trans (by decide +kernel : numericMixedCheck b3654 = true), Bool.true_or]

private theorem pass3654 : (mixedCheck b3654 || distinguishes numericPairs b3654 || distinguishes (singletonReturnSignature [10,15]) b3654) = true := by
  rw [baseline3654, Bool.true_or]

def b3655 : Bucket := ([3040, 349, 1184], [[10, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3655 : b3655.2.all (fun w => decide (numericShortKey w = b3655.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3655 : (mixedCheck b3655 || distinguishes numericPairs b3655) = true := by
  rw [show mixedCheck b3655 = true from (numericMixedCheck_eq b3655).symm.trans (by decide +kernel : numericMixedCheck b3655 = true), Bool.true_or]

private theorem pass3655 : (mixedCheck b3655 || distinguishes numericPairs b3655 || distinguishes (singletonReturnSignature [10,15]) b3655) = true := by
  rw [baseline3655, Bool.true_or]

def b3656 : Bucket := ([3041, 310, 973], [[6, 6, 5, 5, 5, 2, 2, 1, 1, 1, 1]])

private theorem hs3656 : b3656.2.all (fun w => decide (numericShortKey w = b3656.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3656 : (mixedCheck b3656 || distinguishes numericPairs b3656) = true := by
  rw [show mixedCheck b3656 = true from (numericMixedCheck_eq b3656).symm.trans (by decide +kernel : numericMixedCheck b3656 = true), Bool.true_or]

private theorem pass3656 : (mixedCheck b3656 || distinguishes numericPairs b3656 || distinguishes (singletonReturnSignature [10,15]) b3656) = true := by
  rw [baseline3656, Bool.true_or]

def b3657 : Bucket := ([3041, 325, 1054], [[7, 6, 4, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs3657 : b3657.2.all (fun w => decide (numericShortKey w = b3657.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3657 : (mixedCheck b3657 || distinguishes numericPairs b3657) = true := by
  rw [show mixedCheck b3657 = true from (numericMixedCheck_eq b3657).symm.trans (by decide +kernel : numericMixedCheck b3657 = true), Bool.true_or]

private theorem pass3657 : (mixedCheck b3657 || distinguishes numericPairs b3657 || distinguishes (singletonReturnSignature [10,15]) b3657) = true := by
  rw [baseline3657, Bool.true_or]

def b3658 : Bucket := ([3041, 330, 1055], [[6, 6, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3658 : b3658.2.all (fun w => decide (numericShortKey w = b3658.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3658 : (mixedCheck b3658 || distinguishes numericPairs b3658) = true := by
  rw [show mixedCheck b3658 = true from (numericMixedCheck_eq b3658).symm.trans (by decide +kernel : numericMixedCheck b3658 = true), Bool.true_or]

private theorem pass3658 : (mixedCheck b3658 || distinguishes numericPairs b3658 || distinguishes (singletonReturnSignature [10,15]) b3658) = true := by
  rw [baseline3658, Bool.true_or]

def b3659 : Bucket := ([3041, 333, 1064], [[6, 6, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3659 : b3659.2.all (fun w => decide (numericShortKey w = b3659.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3659 : (mixedCheck b3659 || distinguishes numericPairs b3659) = true := by
  rw [show mixedCheck b3659 = true from (numericMixedCheck_eq b3659).symm.trans (by decide +kernel : numericMixedCheck b3659 = true), Bool.true_or]

private theorem pass3659 : (mixedCheck b3659 || distinguishes numericPairs b3659 || distinguishes (singletonReturnSignature [10,15]) b3659) = true := by
  rw [baseline3659, Bool.true_or]

def b3660 : Bucket := ([3041, 343, 1123], [[8, 7, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3660 : b3660.2.all (fun w => decide (numericShortKey w = b3660.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3660 : (mixedCheck b3660 || distinguishes numericPairs b3660) = true := by
  rw [show mixedCheck b3660 = true from (numericMixedCheck_eq b3660).symm.trans (by decide +kernel : numericMixedCheck b3660 = true), Bool.true_or]

private theorem pass3660 : (mixedCheck b3660 || distinguishes numericPairs b3660 || distinguishes (singletonReturnSignature [10,15]) b3660) = true := by
  rw [baseline3660, Bool.true_or]

def b3661 : Bucket := ([3042, 313, 1003], [[7, 4, 4, 4, 4, 3, 2, 2, 2, 2, 1]])

private theorem hs3661 : b3661.2.all (fun w => decide (numericShortKey w = b3661.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3661 : (mixedCheck b3661 || distinguishes numericPairs b3661) = true := by
  rw [show mixedCheck b3661 = true from (numericMixedCheck_eq b3661).symm.trans (by decide +kernel : numericMixedCheck b3661 = true), Bool.true_or]

private theorem pass3661 : (mixedCheck b3661 || distinguishes numericPairs b3661 || distinguishes (singletonReturnSignature [10,15]) b3661) = true := by
  rw [baseline3661, Bool.true_or]

def b3662 : Bucket := ([3044, 315, 983], [[7, 7, 7, 5, 2, 2, 2, 2, 1]])

private theorem hs3662 : b3662.2.all (fun w => decide (numericShortKey w = b3662.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3662 : (mixedCheck b3662 || distinguishes numericPairs b3662) = true := by
  rw [show mixedCheck b3662 = true from (numericMixedCheck_eq b3662).symm.trans (by decide +kernel : numericMixedCheck b3662 = true), Bool.true_or]

private theorem pass3662 : (mixedCheck b3662 || distinguishes numericPairs b3662 || distinguishes (singletonReturnSignature [10,15]) b3662) = true := by
  rw [baseline3662, Bool.true_or]

def b3663 : Bucket := ([3044, 320, 1022], [[6, 6, 4, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs3663 : b3663.2.all (fun w => decide (numericShortKey w = b3663.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3663 : (mixedCheck b3663 || distinguishes numericPairs b3663) = true := by
  rw [show mixedCheck b3663 = true from (numericMixedCheck_eq b3663).symm.trans (by decide +kernel : numericMixedCheck b3663 = true), Bool.true_or]

private theorem pass3663 : (mixedCheck b3663 || distinguishes numericPairs b3663 || distinguishes (singletonReturnSignature [10,15]) b3663) = true := by
  rw [baseline3663, Bool.true_or]

def b3664 : Bucket := ([3044, 331, 1081], [[7, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3664 : b3664.2.all (fun w => decide (numericShortKey w = b3664.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3664 : (mixedCheck b3664 || distinguishes numericPairs b3664) = true := by
  rw [show mixedCheck b3664 = true from (numericMixedCheck_eq b3664).symm.trans (by decide +kernel : numericMixedCheck b3664 = true), Bool.true_or]

private theorem pass3664 : (mixedCheck b3664 || distinguishes numericPairs b3664 || distinguishes (singletonReturnSignature [10,15]) b3664) = true := by
  rw [baseline3664, Bool.true_or]

def b3665 : Bucket := ([3045, 326, 1073], [[9, 7, 6, 6, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3665 : b3665.2.all (fun w => decide (numericShortKey w = b3665.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3665 : (mixedCheck b3665 || distinguishes numericPairs b3665) = true := by
  rw [show mixedCheck b3665 = true from (numericMixedCheck_eq b3665).symm.trans (by decide +kernel : numericMixedCheck b3665 = true), Bool.true_or]

private theorem pass3665 : (mixedCheck b3665 || distinguishes numericPairs b3665 || distinguishes (singletonReturnSignature [10,15]) b3665) = true := by
  rw [baseline3665, Bool.true_or]

def b3666 : Bucket := ([3045, 339, 1088], [[8, 6, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3666 : b3666.2.all (fun w => decide (numericShortKey w = b3666.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3666 : (mixedCheck b3666 || distinguishes numericPairs b3666) = true := by
  rw [show mixedCheck b3666 = true from (numericMixedCheck_eq b3666).symm.trans (by decide +kernel : numericMixedCheck b3666 = true), Bool.true_or]

private theorem pass3666 : (mixedCheck b3666 || distinguishes numericPairs b3666 || distinguishes (singletonReturnSignature [10,15]) b3666) = true := by
  rw [baseline3666, Bool.true_or]

def b3667 : Bucket := ([3045, 344, 1103], [[8, 8, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3667 : b3667.2.all (fun w => decide (numericShortKey w = b3667.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3667 : (mixedCheck b3667 || distinguishes numericPairs b3667) = true := by
  rw [show mixedCheck b3667 = true from (numericMixedCheck_eq b3667).symm.trans (by decide +kernel : numericMixedCheck b3667 = true), Bool.true_or]

private theorem pass3667 : (mixedCheck b3667 || distinguishes numericPairs b3667 || distinguishes (singletonReturnSignature [10,15]) b3667) = true := by
  rw [baseline3667, Bool.true_or]

def b3668 : Bucket := ([3045, 357, 1225], [[13, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3668 : b3668.2.all (fun w => decide (numericShortKey w = b3668.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3668 : (mixedCheck b3668 || distinguishes numericPairs b3668) = true := by
  rw [show mixedCheck b3668 = true from (numericMixedCheck_eq b3668).symm.trans (by decide +kernel : numericMixedCheck b3668 = true), Bool.true_or]

private theorem pass3668 : (mixedCheck b3668 || distinguishes numericPairs b3668 || distinguishes (singletonReturnSignature [10,15]) b3668) = true := by
  rw [baseline3668, Bool.true_or]

def b3669 : Bucket := ([3046, 299, 912], [[7, 6, 5, 5, 5, 3, 2, 2]])

private theorem hs3669 : b3669.2.all (fun w => decide (numericShortKey w = b3669.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3669 : (mixedCheck b3669 || distinguishes numericPairs b3669) = true := by
  rw [show mixedCheck b3669 = true from (numericMixedCheck_eq b3669).symm.trans (by decide +kernel : numericMixedCheck b3669 = true), Bool.true_or]

private theorem pass3669 : (mixedCheck b3669 || distinguishes numericPairs b3669 || distinguishes (singletonReturnSignature [10,15]) b3669) = true := by
  rw [baseline3669, Bool.true_or]

def b3670 : Bucket := ([3047, 316, 1019], [[6, 4, 4, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs3670 : b3670.2.all (fun w => decide (numericShortKey w = b3670.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3670 : (mixedCheck b3670 || distinguishes numericPairs b3670) = true := by
  rw [show mixedCheck b3670 = true from (numericMixedCheck_eq b3670).symm.trans (by decide +kernel : numericMixedCheck b3670 = true), Bool.true_or]

private theorem pass3670 : (mixedCheck b3670 || distinguishes numericPairs b3670 || distinguishes (singletonReturnSignature [10,15]) b3670) = true := by
  rw [baseline3670, Bool.true_or]

def b3671 : Bucket := ([3049, 305, 931], [[7, 6, 6, 5, 3, 3, 3, 2]])

private theorem hs3671 : b3671.2.all (fun w => decide (numericShortKey w = b3671.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3671 : (mixedCheck b3671 || distinguishes numericPairs b3671) = true := by
  rw [show mixedCheck b3671 = true from (numericMixedCheck_eq b3671).symm.trans (by decide +kernel : numericMixedCheck b3671 = true), Bool.true_or]

private theorem pass3671 : (mixedCheck b3671 || distinguishes numericPairs b3671 || distinguishes (singletonReturnSignature [10,15]) b3671) = true := by
  rw [baseline3671, Bool.true_or]

def b3672 : Bucket := ([3049, 318, 1021], [[8, 5, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs3672 : b3672.2.all (fun w => decide (numericShortKey w = b3672.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3672 : (mixedCheck b3672 || distinguishes numericPairs b3672) = true := by
  rw [show mixedCheck b3672 = true from (numericMixedCheck_eq b3672).symm.trans (by decide +kernel : numericMixedCheck b3672 = true), Bool.true_or]

private theorem pass3672 : (mixedCheck b3672 || distinguishes numericPairs b3672 || distinguishes (singletonReturnSignature [10,15]) b3672) = true := by
  rw [baseline3672, Bool.true_or]

def b3673 : Bucket := ([3050, 319, 1030], [[6, 4, 4, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs3673 : b3673.2.all (fun w => decide (numericShortKey w = b3673.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3673 : (mixedCheck b3673 || distinguishes numericPairs b3673) = true := by
  rw [show mixedCheck b3673 = true from (numericMixedCheck_eq b3673).symm.trans (by decide +kernel : numericMixedCheck b3673 = true), Bool.true_or]

private theorem pass3673 : (mixedCheck b3673 || distinguishes numericPairs b3673 || distinguishes (singletonReturnSignature [10,15]) b3673) = true := by
  rw [baseline3673, Bool.true_or]

def b3674 : Bucket := ([3052, 323, 1027], [[6, 5, 5, 5, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs3674 : b3674.2.all (fun w => decide (numericShortKey w = b3674.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3674 : (mixedCheck b3674 || distinguishes numericPairs b3674) = true := by
  rw [show mixedCheck b3674 = true from (numericMixedCheck_eq b3674).symm.trans (by decide +kernel : numericMixedCheck b3674 = true), Bool.true_or]

private theorem pass3674 : (mixedCheck b3674 || distinguishes numericPairs b3674 || distinguishes (singletonReturnSignature [10,15]) b3674) = true := by
  rw [baseline3674, Bool.true_or]

def b3675 : Bucket := ([3052, 352, 1162], [[11, 8, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3675 : b3675.2.all (fun w => decide (numericShortKey w = b3675.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3675 : (mixedCheck b3675 || distinguishes numericPairs b3675) = true := by
  rw [show mixedCheck b3675 = true from (numericMixedCheck_eq b3675).symm.trans (by decide +kernel : numericMixedCheck b3675 = true), Bool.true_or]

private theorem pass3675 : (mixedCheck b3675 || distinguishes numericPairs b3675 || distinguishes (singletonReturnSignature [10,15]) b3675) = true := by
  rw [baseline3675, Bool.true_or]

def b3676 : Bucket := ([3053, 330, 1090], [[7, 5, 5, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs3676 : b3676.2.all (fun w => decide (numericShortKey w = b3676.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3676 : (mixedCheck b3676 || distinguishes numericPairs b3676) = true := by
  rw [show mixedCheck b3676 = true from (numericMixedCheck_eq b3676).symm.trans (by decide +kernel : numericMixedCheck b3676 = true), Bool.true_or]

private theorem pass3676 : (mixedCheck b3676 || distinguishes numericPairs b3676 || distinguishes (singletonReturnSignature [10,15]) b3676) = true := by
  rw [baseline3676, Bool.true_or]

def b3677 : Bucket := ([3054, 323, 1064], [[9, 4, 3, 3, 3, 3, 3, 2, 2, 2, 1]])

private theorem hs3677 : b3677.2.all (fun w => decide (numericShortKey w = b3677.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3677 : (mixedCheck b3677 || distinguishes numericPairs b3677) = true := by
  rw [show mixedCheck b3677 = true from (numericMixedCheck_eq b3677).symm.trans (by decide +kernel : numericMixedCheck b3677 = true), Bool.true_or]

private theorem pass3677 : (mixedCheck b3677 || distinguishes numericPairs b3677 || distinguishes (singletonReturnSignature [10,15]) b3677) = true := by
  rw [baseline3677, Bool.true_or]

def b3678 : Bucket := ([3055, 319, 1040], [[6, 5, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs3678 : b3678.2.all (fun w => decide (numericShortKey w = b3678.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3678 : (mixedCheck b3678 || distinguishes numericPairs b3678) = true := by
  rw [show mixedCheck b3678 = true from (numericMixedCheck_eq b3678).symm.trans (by decide +kernel : numericMixedCheck b3678 = true), Bool.true_or]

private theorem pass3678 : (mixedCheck b3678 || distinguishes numericPairs b3678 || distinguishes (singletonReturnSignature [10,15]) b3678) = true := by
  rw [baseline3678, Bool.true_or]

def b3679 : Bucket := ([3055, 324, 1066], [[8, 4, 4, 4, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs3679 : b3679.2.all (fun w => decide (numericShortKey w = b3679.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3679 : (mixedCheck b3679 || distinguishes numericPairs b3679) = true := by
  rw [show mixedCheck b3679 = true from (numericMixedCheck_eq b3679).symm.trans (by decide +kernel : numericMixedCheck b3679 = true), Bool.true_or]

private theorem pass3679 : (mixedCheck b3679 || distinguishes numericPairs b3679 || distinguishes (singletonReturnSignature [10,15]) b3679) = true := by
  rw [baseline3679, Bool.true_or]

def b3680 : Bucket := ([3055, 329, 1035], [[6, 5, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3680 : b3680.2.all (fun w => decide (numericShortKey w = b3680.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3680 : (mixedCheck b3680 || distinguishes numericPairs b3680) = true := by
  rw [show mixedCheck b3680 = true from (numericMixedCheck_eq b3680).symm.trans (by decide +kernel : numericMixedCheck b3680 = true), Bool.true_or]

private theorem pass3680 : (mixedCheck b3680 || distinguishes numericPairs b3680 || distinguishes (singletonReturnSignature [10,15]) b3680) = true := by
  rw [baseline3680, Bool.true_or]

def b3681 : Bucket := ([3056, 326, 1053], [[6, 4, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3681 : b3681.2.all (fun w => decide (numericShortKey w = b3681.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3681 : (mixedCheck b3681 || distinguishes numericPairs b3681) = true := by
  rw [show mixedCheck b3681 = true from (numericMixedCheck_eq b3681).symm.trans (by decide +kernel : numericMixedCheck b3681 = true), Bool.true_or]

private theorem pass3681 : (mixedCheck b3681 || distinguishes numericPairs b3681 || distinguishes (singletonReturnSignature [10,15]) b3681) = true := by
  rw [baseline3681, Bool.true_or]

def b3682 : Bucket := ([3056, 327, 1030], [[6, 5, 5, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3682 : b3682.2.all (fun w => decide (numericShortKey w = b3682.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3682 : (mixedCheck b3682 || distinguishes numericPairs b3682) = true := by
  rw [show mixedCheck b3682 = true from (numericMixedCheck_eq b3682).symm.trans (by decide +kernel : numericMixedCheck b3682 = true), Bool.true_or]

private theorem pass3682 : (mixedCheck b3682 || distinguishes numericPairs b3682 || distinguishes (singletonReturnSignature [10,15]) b3682) = true := by
  rw [baseline3682, Bool.true_or]

def b3683 : Bucket := ([3057, 324, 1032], [[6, 5, 5, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3683 : b3683.2.all (fun w => decide (numericShortKey w = b3683.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3683 : (mixedCheck b3683 || distinguishes numericPairs b3683) = true := by
  rw [show mixedCheck b3683 = true from (numericMixedCheck_eq b3683).symm.trans (by decide +kernel : numericMixedCheck b3683 = true), Bool.true_or]

private theorem pass3683 : (mixedCheck b3683 || distinguishes numericPairs b3683 || distinguishes (singletonReturnSignature [10,15]) b3683) = true := by
  rw [baseline3683, Bool.true_or]

def b3684 : Bucket := ([3057, 354, 1201], [[11, 6, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3684 : b3684.2.all (fun w => decide (numericShortKey w = b3684.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3684 : (mixedCheck b3684 || distinguishes numericPairs b3684) = true := by
  rw [show mixedCheck b3684 = true from (numericMixedCheck_eq b3684).symm.trans (by decide +kernel : numericMixedCheck b3684 = true), Bool.true_or]

private theorem pass3684 : (mixedCheck b3684 || distinguishes numericPairs b3684 || distinguishes (singletonReturnSignature [10,15]) b3684) = true := by
  rw [baseline3684, Bool.true_or]

def b3685 : Bucket := ([3059, 357, 1203], [[13, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3685 : b3685.2.all (fun w => decide (numericShortKey w = b3685.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3685 : (mixedCheck b3685 || distinguishes numericPairs b3685) = true := by
  rw [show mixedCheck b3685 = true from (numericMixedCheck_eq b3685).symm.trans (by decide +kernel : numericMixedCheck b3685 = true), Bool.true_or]

private theorem pass3685 : (mixedCheck b3685 || distinguishes numericPairs b3685 || distinguishes (singletonReturnSignature [10,15]) b3685) = true := by
  rw [baseline3685, Bool.true_or]

def b3686 : Bucket := ([3060, 303, 934], [[6, 5, 5, 5, 4, 3, 3, 2, 1, 1]])

private theorem hs3686 : b3686.2.all (fun w => decide (numericShortKey w = b3686.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3686 : (mixedCheck b3686 || distinguishes numericPairs b3686) = true := by
  rw [show mixedCheck b3686 = true from (numericMixedCheck_eq b3686).symm.trans (by decide +kernel : numericMixedCheck b3686 = true), Bool.true_or]

private theorem pass3686 : (mixedCheck b3686 || distinguishes numericPairs b3686 || distinguishes (singletonReturnSignature [10,15]) b3686) = true := by
  rw [baseline3686, Bool.true_or]

def b3687 : Bucket := ([3060, 318, 978], [[7, 7, 7, 3, 3, 2, 2, 2, 2]])

private theorem hs3687 : b3687.2.all (fun w => decide (numericShortKey w = b3687.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3687 : (mixedCheck b3687 || distinguishes numericPairs b3687) = true := by
  rw [show mixedCheck b3687 = true from (numericMixedCheck_eq b3687).symm.trans (by decide +kernel : numericMixedCheck b3687 = true), Bool.true_or]

private theorem pass3687 : (mixedCheck b3687 || distinguishes numericPairs b3687 || distinguishes (singletonReturnSignature [10,15]) b3687) = true := by
  rw [baseline3687, Bool.true_or]

def b3688 : Bucket := ([3060, 330, 1078], [[9, 5, 5, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs3688 : b3688.2.all (fun w => decide (numericShortKey w = b3688.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3688 : (mixedCheck b3688 || distinguishes numericPairs b3688) = true := by
  rw [show mixedCheck b3688 = true from (numericMixedCheck_eq b3688).symm.trans (by decide +kernel : numericMixedCheck b3688 = true), Bool.true_or]

private theorem pass3688 : (mixedCheck b3688 || distinguishes numericPairs b3688 || distinguishes (singletonReturnSignature [10,15]) b3688) = true := by
  rw [baseline3688, Bool.true_or]

def b3689 : Bucket := ([3061, 322, 1054], [[6, 5, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs3689 : b3689.2.all (fun w => decide (numericShortKey w = b3689.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3689 : (mixedCheck b3689 || distinguishes numericPairs b3689) = true := by
  rw [show mixedCheck b3689 = true from (numericMixedCheck_eq b3689).symm.trans (by decide +kernel : numericMixedCheck b3689 = true), Bool.true_or]

private theorem pass3689 : (mixedCheck b3689 || distinguishes numericPairs b3689 || distinguishes (singletonReturnSignature [10,15]) b3689) = true := by
  rw [baseline3689, Bool.true_or]

def b3690 : Bucket := ([3062, 321, 1031], [[7, 7, 7, 5, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs3690 : b3690.2.all (fun w => decide (numericShortKey w = b3690.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3690 : (mixedCheck b3690 || distinguishes numericPairs b3690) = true := by
  rw [show mixedCheck b3690 = true from (numericMixedCheck_eq b3690).symm.trans (by decide +kernel : numericMixedCheck b3690 = true), Bool.true_or]

private theorem pass3690 : (mixedCheck b3690 || distinguishes numericPairs b3690 || distinguishes (singletonReturnSignature [10,15]) b3690) = true := by
  rw [baseline3690, Bool.true_or]

def b3691 : Bucket := ([3063, 301, 928], [[7, 7, 6, 5, 5, 2, 2, 1]])

private theorem hs3691 : b3691.2.all (fun w => decide (numericShortKey w = b3691.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3691 : (mixedCheck b3691 || distinguishes numericPairs b3691) = true := by
  rw [show mixedCheck b3691 = true from (numericMixedCheck_eq b3691).symm.trans (by decide +kernel : numericMixedCheck b3691 = true), Bool.true_or]

private theorem pass3691 : (mixedCheck b3691 || distinguishes numericPairs b3691 || distinguishes (singletonReturnSignature [10,15]) b3691) = true := by
  rw [baseline3691, Bool.true_or]

def b3692 : Bucket := ([3063, 308, 965], [[6, 5, 5, 5, 4, 3, 3, 1, 1, 1, 1]])

private theorem hs3692 : b3692.2.all (fun w => decide (numericShortKey w = b3692.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3692 : (mixedCheck b3692 || distinguishes numericPairs b3692) = true := by
  rw [show mixedCheck b3692 = true from (numericMixedCheck_eq b3692).symm.trans (by decide +kernel : numericMixedCheck b3692 = true), Bool.true_or]

private theorem pass3692 : (mixedCheck b3692 || distinguishes numericPairs b3692 || distinguishes (singletonReturnSignature [10,15]) b3692) = true := by
  rw [baseline3692, Bool.true_or]

def b3693 : Bucket := ([3063, 310, 973], [[6, 5, 5, 3, 3, 3, 3, 2, 2, 2, 1]])

private theorem hs3693 : b3693.2.all (fun w => decide (numericShortKey w = b3693.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3693 : (mixedCheck b3693 || distinguishes numericPairs b3693) = true := by
  rw [show mixedCheck b3693 = true from (numericMixedCheck_eq b3693).symm.trans (by decide +kernel : numericMixedCheck b3693 = true), Bool.true_or]

private theorem pass3693 : (mixedCheck b3693 || distinguishes numericPairs b3693 || distinguishes (singletonReturnSignature [10,15]) b3693) = true := by
  rw [baseline3693, Bool.true_or]

def b3694 : Bucket := ([3063, 312, 990], [[6, 6, 5, 3, 3, 3, 3, 3, 1, 1, 1]])

private theorem hs3694 : b3694.2.all (fun w => decide (numericShortKey w = b3694.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3694 : (mixedCheck b3694 || distinguishes numericPairs b3694) = true := by
  rw [show mixedCheck b3694 = true from (numericMixedCheck_eq b3694).symm.trans (by decide +kernel : numericMixedCheck b3694 = true), Bool.true_or]

private theorem pass3694 : (mixedCheck b3694 || distinguishes numericPairs b3694 || distinguishes (singletonReturnSignature [10,15]) b3694) = true := by
  rw [baseline3694, Bool.true_or]

def b3695 : Bucket := ([3063, 327, 1083], [[8, 5, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs3695 : b3695.2.all (fun w => decide (numericShortKey w = b3695.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3695 : (mixedCheck b3695 || distinguishes numericPairs b3695) = true := by
  rw [show mixedCheck b3695 = true from (numericMixedCheck_eq b3695).symm.trans (by decide +kernel : numericMixedCheck b3695 = true), Bool.true_or]

private theorem pass3695 : (mixedCheck b3695 || distinguishes numericPairs b3695 || distinguishes (singletonReturnSignature [10,15]) b3695) = true := by
  rw [baseline3695, Bool.true_or]

def b3696 : Bucket := ([3063, 328, 1045], [[6, 5, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3696 : b3696.2.all (fun w => decide (numericShortKey w = b3696.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3696 : (mixedCheck b3696 || distinguishes numericPairs b3696) = true := by
  rw [show mixedCheck b3696 = true from (numericMixedCheck_eq b3696).symm.trans (by decide +kernel : numericMixedCheck b3696 = true), Bool.true_or]

private theorem pass3696 : (mixedCheck b3696 || distinguishes numericPairs b3696 || distinguishes (singletonReturnSignature [10,15]) b3696) = true := by
  rw [baseline3696, Bool.true_or]

def b3697 : Bucket := ([3063, 339, 1078], [[7, 7, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3697 : b3697.2.all (fun w => decide (numericShortKey w = b3697.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3697 : (mixedCheck b3697 || distinguishes numericPairs b3697) = true := by
  rw [show mixedCheck b3697 = true from (numericMixedCheck_eq b3697).symm.trans (by decide +kernel : numericMixedCheck b3697 = true), Bool.true_or]

private theorem pass3697 : (mixedCheck b3697 || distinguishes numericPairs b3697 || distinguishes (singletonReturnSignature [10,15]) b3697) = true := by
  rw [baseline3697, Bool.true_or]

def b3698 : Bucket := ([3063, 342, 1132], [[8, 6, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3698 : b3698.2.all (fun w => decide (numericShortKey w = b3698.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3698 : (mixedCheck b3698 || distinguishes numericPairs b3698) = true := by
  rw [show mixedCheck b3698 = true from (numericMixedCheck_eq b3698).symm.trans (by decide +kernel : numericMixedCheck b3698 = true), Bool.true_or]

private theorem pass3698 : (mixedCheck b3698 || distinguishes numericPairs b3698 || distinguishes (singletonReturnSignature [10,15]) b3698) = true := by
  rw [baseline3698, Bool.true_or]

def b3699 : Bucket := ([3064, 339, 1108], [[8, 6, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3699 : b3699.2.all (fun w => decide (numericShortKey w = b3699.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3699 : (mixedCheck b3699 || distinguishes numericPairs b3699) = true := by
  rw [show mixedCheck b3699 = true from (numericMixedCheck_eq b3699).symm.trans (by decide +kernel : numericMixedCheck b3699 = true), Bool.true_or]

private theorem pass3699 : (mixedCheck b3699 || distinguishes numericPairs b3699 || distinguishes (singletonReturnSignature [10,15]) b3699) = true := by
  rw [baseline3699, Bool.true_or]

def b3700 : Bucket := ([3064, 358, 1270], [[12, 7, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs3700 : b3700.2.all (fun w => decide (numericShortKey w = b3700.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3700 : (mixedCheck b3700 || distinguishes numericPairs b3700) = true := by
  rw [show mixedCheck b3700 = true from (numericMixedCheck_eq b3700).symm.trans (by decide +kernel : numericMixedCheck b3700 = true), Bool.true_or]

private theorem pass3700 : (mixedCheck b3700 || distinguishes numericPairs b3700 || distinguishes (singletonReturnSignature [10,15]) b3700) = true := by
  rw [baseline3700, Bool.true_or]

def b3701 : Bucket := ([3065, 312, 980], [[6, 6, 6, 5, 4, 2, 2, 2, 1, 1]])

private theorem hs3701 : b3701.2.all (fun w => decide (numericShortKey w = b3701.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3701 : (mixedCheck b3701 || distinguishes numericPairs b3701) = true := by
  rw [show mixedCheck b3701 = true from (numericMixedCheck_eq b3701).symm.trans (by decide +kernel : numericMixedCheck b3701 = true), Bool.true_or]

private theorem pass3701 : (mixedCheck b3701 || distinguishes numericPairs b3701 || distinguishes (singletonReturnSignature [10,15]) b3701) = true := by
  rw [baseline3701, Bool.true_or]

def b3702 : Bucket := ([3065, 324, 1048], [[6, 4, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3702 : b3702.2.all (fun w => decide (numericShortKey w = b3702.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3702 : (mixedCheck b3702 || distinguishes numericPairs b3702) = true := by
  rw [show mixedCheck b3702 = true from (numericMixedCheck_eq b3702).symm.trans (by decide +kernel : numericMixedCheck b3702 = true), Bool.true_or]

private theorem pass3702 : (mixedCheck b3702 || distinguishes numericPairs b3702 || distinguishes (singletonReturnSignature [10,15]) b3702) = true := by
  rw [baseline3702, Bool.true_or]

def b3703 : Bucket := ([3065, 327, 1082], [[6, 6, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs3703 : b3703.2.all (fun w => decide (numericShortKey w = b3703.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3703 : (mixedCheck b3703 || distinguishes numericPairs b3703) = true := by
  rw [show mixedCheck b3703 = true from (numericMixedCheck_eq b3703).symm.trans (by decide +kernel : numericMixedCheck b3703 = true), Bool.true_or]

private theorem pass3703 : (mixedCheck b3703 || distinguishes numericPairs b3703 || distinguishes (singletonReturnSignature [10,15]) b3703) = true := by
  rw [baseline3703, Bool.true_or]

def b3704 : Bucket := ([3066, 330, 1084], [[10, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2]])

private theorem hs3704 : b3704.2.all (fun w => decide (numericShortKey w = b3704.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3704 : (mixedCheck b3704 || distinguishes numericPairs b3704) = true := by
  rw [show mixedCheck b3704 = true from (numericMixedCheck_eq b3704).symm.trans (by decide +kernel : numericMixedCheck b3704 = true), Bool.true_or]

private theorem pass3704 : (mixedCheck b3704 || distinguishes numericPairs b3704 || distinguishes (singletonReturnSignature [10,15]) b3704) = true := by
  rw [baseline3704, Bool.true_or]

def b3705 : Bucket := ([3066, 330, 1115], [[10, 4, 4, 4, 4, 4, 1, 1, 1, 1, 1]])

private theorem hs3705 : b3705.2.all (fun w => decide (numericShortKey w = b3705.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3705 : (mixedCheck b3705 || distinguishes numericPairs b3705) = true := by
  rw [show mixedCheck b3705 = true from (numericMixedCheck_eq b3705).symm.trans (by decide +kernel : numericMixedCheck b3705 = true), Bool.true_or]

private theorem pass3705 : (mixedCheck b3705 || distinguishes numericPairs b3705 || distinguishes (singletonReturnSignature [10,15]) b3705) = true := by
  rw [baseline3705, Bool.true_or]

def b3706 : Bucket := ([3066, 334, 1070], [[6, 6, 6, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3706 : b3706.2.all (fun w => decide (numericShortKey w = b3706.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3706 : (mixedCheck b3706 || distinguishes numericPairs b3706) = true := by
  rw [show mixedCheck b3706 = true from (numericMixedCheck_eq b3706).symm.trans (by decide +kernel : numericMixedCheck b3706 = true), Bool.true_or]

private theorem pass3706 : (mixedCheck b3706 || distinguishes numericPairs b3706 || distinguishes (singletonReturnSignature [10,15]) b3706) = true := by
  rw [baseline3706, Bool.true_or]

def b3707 : Bucket := ([3067, 314, 1010], [[6, 4, 4, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs3707 : b3707.2.all (fun w => decide (numericShortKey w = b3707.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3707 : (mixedCheck b3707 || distinguishes numericPairs b3707) = true := by
  rw [show mixedCheck b3707 = true from (numericMixedCheck_eq b3707).symm.trans (by decide +kernel : numericMixedCheck b3707 = true), Bool.true_or]

private theorem pass3707 : (mixedCheck b3707 || distinguishes numericPairs b3707 || distinguishes (singletonReturnSignature [10,15]) b3707) = true := by
  rw [baseline3707, Bool.true_or]

def b3708 : Bucket := ([3068, 306, 942], [[6, 5, 5, 5, 4, 3, 2, 2, 2, 1]])

private theorem hs3708 : b3708.2.all (fun w => decide (numericShortKey w = b3708.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3708 : (mixedCheck b3708 || distinguishes numericPairs b3708) = true := by
  rw [show mixedCheck b3708 = true from (numericMixedCheck_eq b3708).symm.trans (by decide +kernel : numericMixedCheck b3708 = true), Bool.true_or]

private theorem pass3708 : (mixedCheck b3708 || distinguishes numericPairs b3708 || distinguishes (singletonReturnSignature [10,15]) b3708) = true := by
  rw [baseline3708, Bool.true_or]

def b3709 : Bucket := ([3068, 332, 1110], [[8, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3709 : b3709.2.all (fun w => decide (numericShortKey w = b3709.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3709 : (mixedCheck b3709 || distinguishes numericPairs b3709) = true := by
  rw [show mixedCheck b3709 = true from (numericMixedCheck_eq b3709).symm.trans (by decide +kernel : numericMixedCheck b3709 = true), Bool.true_or]

private theorem pass3709 : (mixedCheck b3709 || distinguishes numericPairs b3709 || distinguishes (singletonReturnSignature [10,15]) b3709) = true := by
  rw [baseline3709, Bool.true_or]

def b3710 : Bucket := ([3068, 339, 1133], [[9, 6, 6, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3710 : b3710.2.all (fun w => decide (numericShortKey w = b3710.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3710 : (mixedCheck b3710 || distinguishes numericPairs b3710) = true := by
  rw [show mixedCheck b3710 = true from (numericMixedCheck_eq b3710).symm.trans (by decide +kernel : numericMixedCheck b3710 = true), Bool.true_or]

private theorem pass3710 : (mixedCheck b3710 || distinguishes numericPairs b3710 || distinguishes (singletonReturnSignature [10,15]) b3710) = true := by
  rw [baseline3710, Bool.true_or]

def b3711 : Bucket := ([3069, 303, 947], [[6, 5, 4, 4, 4, 3, 3, 3, 1, 1, 1]])

private theorem hs3711 : b3711.2.all (fun w => decide (numericShortKey w = b3711.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3711 : (mixedCheck b3711 || distinguishes numericPairs b3711) = true := by
  rw [show mixedCheck b3711 = true from (numericMixedCheck_eq b3711).symm.trans (by decide +kernel : numericMixedCheck b3711 = true), Bool.true_or]

private theorem pass3711 : (mixedCheck b3711 || distinguishes numericPairs b3711 || distinguishes (singletonReturnSignature [10,15]) b3711) = true := by
  rw [baseline3711, Bool.true_or]

def chunk28 : List Bucket := [b3584, b3585, b3586, b3587, b3588, b3589, b3590, b3591, b3592, b3593, b3594, b3595, b3596, b3597, b3598, b3599, b3600, b3601, b3602, b3603, b3604, b3605, b3606, b3607, b3608, b3609, b3610, b3611, b3612, b3613, b3614, b3615, b3616, b3617, b3618, b3619, b3620, b3621, b3622, b3623, b3624, b3625, b3626, b3627, b3628, b3629, b3630, b3631, b3632, b3633, b3634, b3635, b3636, b3637, b3638, b3639, b3640, b3641, b3642, b3643, b3644, b3645, b3646, b3647, b3648, b3649, b3650, b3651, b3652, b3653, b3654, b3655, b3656, b3657, b3658, b3659, b3660, b3661, b3662, b3663, b3664, b3665, b3666, b3667, b3668, b3669, b3670, b3671, b3672, b3673, b3674, b3675, b3676, b3677, b3678, b3679, b3680, b3681, b3682, b3683, b3684, b3685, b3686, b3687, b3688, b3689, b3690, b3691, b3692, b3693, b3694, b3695, b3696, b3697, b3698, b3699, b3700, b3701, b3702, b3703, b3704, b3705, b3706, b3707, b3708, b3709, b3710, b3711]

theorem chunk28_checks : chunk28.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnSignature [10,15]) g) = true := by
  simp only [chunk28, List.all_cons, List.all_nil, Bool.true_and, pass3584, pass3585, pass3586, pass3587, pass3588, pass3589, pass3590, pass3591, pass3592, pass3593, pass3594, pass3595, pass3596, pass3597, pass3598, pass3599, pass3600, pass3601, pass3602, pass3603, pass3604, pass3605, pass3606, pass3607, pass3608, pass3609, pass3610, pass3611, pass3612, pass3613, pass3614, pass3615, pass3616, pass3617, pass3618, pass3619, pass3620, pass3621, pass3622, pass3623, pass3624, pass3625, pass3626, pass3627, pass3628, pass3629, pass3630, pass3631, pass3632, pass3633, pass3634, pass3635, pass3636, pass3637, pass3638, pass3639, pass3640, pass3641, pass3642, pass3643, pass3644, pass3645, pass3646, pass3647, pass3648, pass3649, pass3650, pass3651, pass3652, pass3653, pass3654, pass3655, pass3656, pass3657, pass3658, pass3659, pass3660, pass3661, pass3662, pass3663, pass3664, pass3665, pass3666, pass3667, pass3668, pass3669, pass3670, pass3671, pass3672, pass3673, pass3674, pass3675, pass3676, pass3677, pass3678, pass3679, pass3680, pass3681, pass3682, pass3683, pass3684, pass3685, pass3686, pass3687, pass3688, pass3689, pass3690, pass3691, pass3692, pass3693, pass3694, pass3695, pass3696, pass3697, pass3698, pass3699, pass3700, pass3701, pass3702, pass3703, pass3704, pass3705, pass3706, pass3707, pass3708, pass3709, pass3710, pass3711]

theorem chunk28_keys : chunk28.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk28, List.all_cons, List.all_nil, Bool.true_and, hs3584, hs3585, hs3586, hs3587, hs3588, hs3589, hs3590, hs3591, hs3592, hs3593, hs3594, hs3595, hs3596, hs3597, hs3598, hs3599, hs3600, hs3601, hs3602, hs3603, hs3604, hs3605, hs3606, hs3607, hs3608, hs3609, hs3610, hs3611, hs3612, hs3613, hs3614, hs3615, hs3616, hs3617, hs3618, hs3619, hs3620, hs3621, hs3622, hs3623, hs3624, hs3625, hs3626, hs3627, hs3628, hs3629, hs3630, hs3631, hs3632, hs3633, hs3634, hs3635, hs3636, hs3637, hs3638, hs3639, hs3640, hs3641, hs3642, hs3643, hs3644, hs3645, hs3646, hs3647, hs3648, hs3649, hs3650, hs3651, hs3652, hs3653, hs3654, hs3655, hs3656, hs3657, hs3658, hs3659, hs3660, hs3661, hs3662, hs3663, hs3664, hs3665, hs3666, hs3667, hs3668, hs3669, hs3670, hs3671, hs3672, hs3673, hs3674, hs3675, hs3676, hs3677, hs3678, hs3679, hs3680, hs3681, hs3682, hs3683, hs3684, hs3685, hs3686, hs3687, hs3688, hs3689, hs3690, hs3691, hs3692, hs3693, hs3694, hs3695, hs3696, hs3697, hs3698, hs3699, hs3700, hs3701, hs3702, hs3703, hs3704, hs3705, hs3706, hs3707, hs3708, hs3709, hs3710, hs3711]

end AllDiagrams.NumericCompact35
