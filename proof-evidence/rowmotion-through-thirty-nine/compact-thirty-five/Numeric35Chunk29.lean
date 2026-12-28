import ReturnFeature

import MemoKey

namespace AllDiagrams.NumericCompact35

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b3712 : Bucket := ([3069, 331, 1053], [[7, 7, 7, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3712 : b3712.2.all (fun w => decide (numericShortKey w = b3712.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3712 : (mixedCheck b3712 || distinguishes numericPairs b3712) = true := by
  rw [show mixedCheck b3712 = true from (numericMixedCheck_eq b3712).symm.trans (by decide +kernel : numericMixedCheck b3712 = true), Bool.true_or]

private theorem pass3712 : (mixedCheck b3712 || distinguishes numericPairs b3712 || distinguishes (singletonReturnSignature [10,15]) b3712) = true := by
  rw [baseline3712, Bool.true_or]

def b3713 : Bucket := ([3069, 335, 1059], [[7, 6, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3713 : b3713.2.all (fun w => decide (numericShortKey w = b3713.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3713 : (mixedCheck b3713 || distinguishes numericPairs b3713) = true := by
  rw [show mixedCheck b3713 = true from (numericMixedCheck_eq b3713).symm.trans (by decide +kernel : numericMixedCheck b3713 = true), Bool.true_or]

private theorem pass3713 : (mixedCheck b3713 || distinguishes numericPairs b3713 || distinguishes (singletonReturnSignature [10,15]) b3713) = true := by
  rw [baseline3713, Bool.true_or]

def b3714 : Bucket := ([3070, 342, 1158], [[9, 4, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3714 : b3714.2.all (fun w => decide (numericShortKey w = b3714.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3714 : (mixedCheck b3714 || distinguishes numericPairs b3714) = true := by
  rw [show mixedCheck b3714 = true from (numericMixedCheck_eq b3714).symm.trans (by decide +kernel : numericMixedCheck b3714 = true), Bool.true_or]

private theorem pass3714 : (mixedCheck b3714 || distinguishes numericPairs b3714 || distinguishes (singletonReturnSignature [10,15]) b3714) = true := by
  rw [baseline3714, Bool.true_or]

def b3715 : Bucket := ([3071, 320, 1041], [[6, 4, 4, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs3715 : b3715.2.all (fun w => decide (numericShortKey w = b3715.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3715 : (mixedCheck b3715 || distinguishes numericPairs b3715) = true := by
  rw [show mixedCheck b3715 = true from (numericMixedCheck_eq b3715).symm.trans (by decide +kernel : numericMixedCheck b3715 = true), Bool.true_or]

private theorem pass3715 : (mixedCheck b3715 || distinguishes numericPairs b3715 || distinguishes (singletonReturnSignature [10,15]) b3715) = true := by
  rw [baseline3715, Bool.true_or]

def b3716 : Bucket := ([3071, 325, 1070], [[9, 4, 4, 4, 4, 2, 2, 2, 2, 2]])

private theorem hs3716 : b3716.2.all (fun w => decide (numericShortKey w = b3716.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3716 : (mixedCheck b3716 || distinguishes numericPairs b3716) = true := by
  rw [show mixedCheck b3716 = true from (numericMixedCheck_eq b3716).symm.trans (by decide +kernel : numericMixedCheck b3716 = true), Bool.true_or]

private theorem pass3716 : (mixedCheck b3716 || distinguishes numericPairs b3716 || distinguishes (singletonReturnSignature [10,15]) b3716) = true := by
  rw [baseline3716, Bool.true_or]

def b3717 : Bucket := ([3071, 330, 1094], [[6, 6, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs3717 : b3717.2.all (fun w => decide (numericShortKey w = b3717.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3717 : (mixedCheck b3717 || distinguishes numericPairs b3717) = true := by
  rw [show mixedCheck b3717 = true from (numericMixedCheck_eq b3717).symm.trans (by decide +kernel : numericMixedCheck b3717 = true), Bool.true_or]

private theorem pass3717 : (mixedCheck b3717 || distinguishes numericPairs b3717 || distinguishes (singletonReturnSignature [10,15]) b3717) = true := by
  rw [baseline3717, Bool.true_or]

def b3718 : Bucket := ([3072, 327, 1082], [[10, 4, 3, 3, 3, 3, 3, 3, 1, 1, 1]])

private theorem hs3718 : b3718.2.all (fun w => decide (numericShortKey w = b3718.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3718 : (mixedCheck b3718 || distinguishes numericPairs b3718) = true := by
  rw [show mixedCheck b3718 = true from (numericMixedCheck_eq b3718).symm.trans (by decide +kernel : numericMixedCheck b3718 = true), Bool.true_or]

private theorem pass3718 : (mixedCheck b3718 || distinguishes numericPairs b3718 || distinguishes (singletonReturnSignature [10,15]) b3718) = true := by
  rw [baseline3718, Bool.true_or]

def b3719 : Bucket := ([3072, 329, 1062], [[8, 8, 7, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs3719 : b3719.2.all (fun w => decide (numericShortKey w = b3719.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3719 : (mixedCheck b3719 || distinguishes numericPairs b3719) = true := by
  rw [show mixedCheck b3719 = true from (numericMixedCheck_eq b3719).symm.trans (by decide +kernel : numericMixedCheck b3719 = true), Bool.true_or]

private theorem pass3719 : (mixedCheck b3719 || distinguishes numericPairs b3719 || distinguishes (singletonReturnSignature [10,15]) b3719) = true := by
  rw [baseline3719, Bool.true_or]

def b3720 : Bucket := ([3072, 331, 1089], [[9, 9, 7, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3720 : b3720.2.all (fun w => decide (numericShortKey w = b3720.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3720 : (mixedCheck b3720 || distinguishes numericPairs b3720) = true := by
  rw [show mixedCheck b3720 = true from (numericMixedCheck_eq b3720).symm.trans (by decide +kernel : numericMixedCheck b3720 = true), Bool.true_or]

private theorem pass3720 : (mixedCheck b3720 || distinguishes numericPairs b3720 || distinguishes (singletonReturnSignature [10,15]) b3720) = true := by
  rw [baseline3720, Bool.true_or]

def b3721 : Bucket := ([3072, 336, 1092], [[11, 5, 3, 2, 2, 2, 2, 2, 2, 2, 2], [11, 11, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs3721 : b3721.2.all (fun w => decide (numericShortKey w = b3721.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3721 : (mixedCheck b3721 || distinguishes numericPairs b3721) = true := by
  rw [show mixedCheck b3721 = true from (numericMixedCheck_eq b3721).symm.trans (by decide +kernel : numericMixedCheck b3721 = true), Bool.true_or]

private theorem pass3721 : (mixedCheck b3721 || distinguishes numericPairs b3721 || distinguishes (singletonReturnSignature [10,15]) b3721) = true := by
  rw [baseline3721, Bool.true_or]

def b3722 : Bucket := ([3074, 308, 945], [[7, 6, 6, 3, 3, 3, 3, 3, 1]])

private theorem hs3722 : b3722.2.all (fun w => decide (numericShortKey w = b3722.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3722 : (mixedCheck b3722 || distinguishes numericPairs b3722) = true := by
  rw [show mixedCheck b3722 = true from (numericMixedCheck_eq b3722).symm.trans (by decide +kernel : numericMixedCheck b3722 = true), Bool.true_or]

private theorem pass3722 : (mixedCheck b3722 || distinguishes numericPairs b3722 || distinguishes (singletonReturnSignature [10,15]) b3722) = true := by
  rw [baseline3722, Bool.true_or]

def b3723 : Bucket := ([3074, 318, 995], [[7, 7, 6, 5, 2, 2, 2, 2, 2]])

private theorem hs3723 : b3723.2.all (fun w => decide (numericShortKey w = b3723.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3723 : (mixedCheck b3723 || distinguishes numericPairs b3723) = true := by
  rw [show mixedCheck b3723 = true from (numericMixedCheck_eq b3723).symm.trans (by decide +kernel : numericMixedCheck b3723 = true), Bool.true_or]

private theorem pass3723 : (mixedCheck b3723 || distinguishes numericPairs b3723 || distinguishes (singletonReturnSignature [10,15]) b3723) = true := by
  rw [baseline3723, Bool.true_or]

def b3724 : Bucket := ([3075, 335, 1115], [[8, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3724 : b3724.2.all (fun w => decide (numericShortKey w = b3724.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3724 : (mixedCheck b3724 || distinguishes numericPairs b3724) = true := by
  rw [show mixedCheck b3724 = true from (numericMixedCheck_eq b3724).symm.trans (by decide +kernel : numericMixedCheck b3724 = true), Bool.true_or]

private theorem pass3724 : (mixedCheck b3724 || distinguishes numericPairs b3724 || distinguishes (singletonReturnSignature [10,15]) b3724) = true := by
  rw [baseline3724, Bool.true_or]

def b3725 : Bucket := ([3075, 336, 1102], [[7, 7, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3725 : b3725.2.all (fun w => decide (numericShortKey w = b3725.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3725 : (mixedCheck b3725 || distinguishes numericPairs b3725) = true := by
  rw [show mixedCheck b3725 = true from (numericMixedCheck_eq b3725).symm.trans (by decide +kernel : numericMixedCheck b3725 = true), Bool.true_or]

private theorem pass3725 : (mixedCheck b3725 || distinguishes numericPairs b3725 || distinguishes (singletonReturnSignature [10,15]) b3725) = true := by
  rw [baseline3725, Bool.true_or]

def b3726 : Bucket := ([3076, 321, 1055], [[7, 4, 4, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs3726 : b3726.2.all (fun w => decide (numericShortKey w = b3726.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3726 : (mixedCheck b3726 || distinguishes numericPairs b3726) = true := by
  rw [show mixedCheck b3726 = true from (numericMixedCheck_eq b3726).symm.trans (by decide +kernel : numericMixedCheck b3726 = true), Bool.true_or]

private theorem pass3726 : (mixedCheck b3726 || distinguishes numericPairs b3726 || distinguishes (singletonReturnSignature [10,15]) b3726) = true := by
  rw [baseline3726, Bool.true_or]

def b3727 : Bucket := ([3077, 313, 967], [[6, 5, 5, 5, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs3727 : b3727.2.all (fun w => decide (numericShortKey w = b3727.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3727 : (mixedCheck b3727 || distinguishes numericPairs b3727) = true := by
  rw [show mixedCheck b3727 = true from (numericMixedCheck_eq b3727).symm.trans (by decide +kernel : numericMixedCheck b3727 = true), Bool.true_or]

private theorem pass3727 : (mixedCheck b3727 || distinguishes numericPairs b3727 || distinguishes (singletonReturnSignature [10,15]) b3727) = true := by
  rw [baseline3727, Bool.true_or]

def b3728 : Bucket := ([3077, 315, 1013], [[6, 4, 4, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs3728 : b3728.2.all (fun w => decide (numericShortKey w = b3728.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3728 : (mixedCheck b3728 || distinguishes numericPairs b3728) = true := by
  rw [show mixedCheck b3728 = true from (numericMixedCheck_eq b3728).symm.trans (by decide +kernel : numericMixedCheck b3728 = true), Bool.true_or]

private theorem pass3728 : (mixedCheck b3728 || distinguishes numericPairs b3728 || distinguishes (singletonReturnSignature [10,15]) b3728) = true := by
  rw [baseline3728, Bool.true_or]

def b3729 : Bucket := ([3077, 331, 1056], [[6, 5, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3729 : b3729.2.all (fun w => decide (numericShortKey w = b3729.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3729 : (mixedCheck b3729 || distinguishes numericPairs b3729) = true := by
  rw [show mixedCheck b3729 = true from (numericMixedCheck_eq b3729).symm.trans (by decide +kernel : numericMixedCheck b3729 = true), Bool.true_or]

private theorem pass3729 : (mixedCheck b3729 || distinguishes numericPairs b3729 || distinguishes (singletonReturnSignature [10,15]) b3729) = true := by
  rw [baseline3729, Bool.true_or]

def b3730 : Bucket := ([3078, 302, 931], [[7, 7, 6, 6, 4, 2, 2, 1]])

private theorem hs3730 : b3730.2.all (fun w => decide (numericShortKey w = b3730.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3730 : (mixedCheck b3730 || distinguishes numericPairs b3730) = true := by
  rw [show mixedCheck b3730 = true from (numericMixedCheck_eq b3730).symm.trans (by decide +kernel : numericMixedCheck b3730 = true), Bool.true_or]

private theorem pass3730 : (mixedCheck b3730 || distinguishes numericPairs b3730 || distinguishes (singletonReturnSignature [10,15]) b3730) = true := by
  rw [baseline3730, Bool.true_or]

def b3731 : Bucket := ([3078, 309, 981], [[8, 8, 7, 6, 2, 1, 1, 1, 1]])

private theorem hs3731 : b3731.2.all (fun w => decide (numericShortKey w = b3731.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3731 : (mixedCheck b3731 || distinguishes numericPairs b3731) = true := by
  rw [show mixedCheck b3731 = true from (numericMixedCheck_eq b3731).symm.trans (by decide +kernel : numericMixedCheck b3731 = true), Bool.true_or]

private theorem pass3731 : (mixedCheck b3731 || distinguishes numericPairs b3731 || distinguishes (singletonReturnSignature [10,15]) b3731) = true := by
  rw [baseline3731, Bool.true_or]

def b3732 : Bucket := ([3078, 339, 1154], [[9, 4, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3732 : b3732.2.all (fun w => decide (numericShortKey w = b3732.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3732 : (mixedCheck b3732 || distinguishes numericPairs b3732) = true := by
  rw [show mixedCheck b3732 = true from (numericMixedCheck_eq b3732).symm.trans (by decide +kernel : numericMixedCheck b3732 = true), Bool.true_or]

private theorem pass3732 : (mixedCheck b3732 || distinguishes numericPairs b3732 || distinguishes (singletonReturnSignature [10,15]) b3732) = true := by
  rw [baseline3732, Bool.true_or]

def b3733 : Bucket := ([3079, 308, 968], [[6, 6, 4, 4, 4, 3, 3, 2, 2, 1]])

private theorem hs3733 : b3733.2.all (fun w => decide (numericShortKey w = b3733.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3733 : (mixedCheck b3733 || distinguishes numericPairs b3733) = true := by
  rw [show mixedCheck b3733 = true from (numericMixedCheck_eq b3733).symm.trans (by decide +kernel : numericMixedCheck b3733 = true), Bool.true_or]

private theorem pass3733 : (mixedCheck b3733 || distinguishes numericPairs b3733 || distinguishes (singletonReturnSignature [10,15]) b3733) = true := by
  rw [baseline3733, Bool.true_or]

def b3734 : Bucket := ([3079, 326, 1045], [[6, 6, 6, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3734 : b3734.2.all (fun w => decide (numericShortKey w = b3734.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3734 : (mixedCheck b3734 || distinguishes numericPairs b3734) = true := by
  rw [show mixedCheck b3734 = true from (numericMixedCheck_eq b3734).symm.trans (by decide +kernel : numericMixedCheck b3734 = true), Bool.true_or]

private theorem pass3734 : (mixedCheck b3734 || distinguishes numericPairs b3734 || distinguishes (singletonReturnSignature [10,15]) b3734) = true := by
  rw [baseline3734, Bool.true_or]

def b3735 : Bucket := ([3079, 326, 1078], [[9, 9, 7, 4, 1, 1, 1, 1, 1, 1]])

private theorem hs3735 : b3735.2.all (fun w => decide (numericShortKey w = b3735.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3735 : (mixedCheck b3735 || distinguishes numericPairs b3735) = true := by
  rw [show mixedCheck b3735 = true from (numericMixedCheck_eq b3735).symm.trans (by decide +kernel : numericMixedCheck b3735 = true), Bool.true_or]

private theorem pass3735 : (mixedCheck b3735 || distinguishes numericPairs b3735 || distinguishes (singletonReturnSignature [10,15]) b3735) = true := by
  rw [baseline3735, Bool.true_or]

def b3736 : Bucket := ([3080, 300, 921], [[7, 6, 5, 5, 4, 4, 2, 2]])

private theorem hs3736 : b3736.2.all (fun w => decide (numericShortKey w = b3736.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3736 : (mixedCheck b3736 || distinguishes numericPairs b3736) = true := by
  rw [show mixedCheck b3736 = true from (numericMixedCheck_eq b3736).symm.trans (by decide +kernel : numericMixedCheck b3736 = true), Bool.true_or]

private theorem pass3736 : (mixedCheck b3736 || distinguishes numericPairs b3736 || distinguishes (singletonReturnSignature [10,15]) b3736) = true := by
  rw [baseline3736, Bool.true_or]

def b3737 : Bucket := ([3080, 327, 1085], [[9, 9, 6, 5, 1, 1, 1, 1, 1, 1]])

private theorem hs3737 : b3737.2.all (fun w => decide (numericShortKey w = b3737.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3737 : (mixedCheck b3737 || distinguishes numericPairs b3737) = true := by
  rw [show mixedCheck b3737 = true from (numericMixedCheck_eq b3737).symm.trans (by decide +kernel : numericMixedCheck b3737 = true), Bool.true_or]

private theorem pass3737 : (mixedCheck b3737 || distinguishes numericPairs b3737 || distinguishes (singletonReturnSignature [10,15]) b3737) = true := by
  rw [baseline3737, Bool.true_or]

def b3738 : Bucket := ([3080, 334, 1114], [[9, 9, 5, 5, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3738 : b3738.2.all (fun w => decide (numericShortKey w = b3738.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3738 : (mixedCheck b3738 || distinguishes numericPairs b3738) = true := by
  rw [show mixedCheck b3738 = true from (numericMixedCheck_eq b3738).symm.trans (by decide +kernel : numericMixedCheck b3738 = true), Bool.true_or]

private theorem pass3738 : (mixedCheck b3738 || distinguishes numericPairs b3738 || distinguishes (singletonReturnSignature [10,15]) b3738) = true := by
  rw [baseline3738, Bool.true_or]

def b3739 : Bucket := ([3080, 339, 1126], [[8, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3739 : b3739.2.all (fun w => decide (numericShortKey w = b3739.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3739 : (mixedCheck b3739 || distinguishes numericPairs b3739) = true := by
  rw [show mixedCheck b3739 = true from (numericMixedCheck_eq b3739).symm.trans (by decide +kernel : numericMixedCheck b3739 = true), Bool.true_or]

private theorem pass3739 : (mixedCheck b3739 || distinguishes numericPairs b3739 || distinguishes (singletonReturnSignature [10,15]) b3739) = true := by
  rw [baseline3739, Bool.true_or]

def b3740 : Bucket := ([3080, 342, 1122], [[9, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3740 : b3740.2.all (fun w => decide (numericShortKey w = b3740.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3740 : (mixedCheck b3740 || distinguishes numericPairs b3740) = true := by
  rw [show mixedCheck b3740 = true from (numericMixedCheck_eq b3740).symm.trans (by decide +kernel : numericMixedCheck b3740 = true), Bool.true_or]

private theorem pass3740 : (mixedCheck b3740 || distinguishes numericPairs b3740 || distinguishes (singletonReturnSignature [10,15]) b3740) = true := by
  rw [baseline3740, Bool.true_or]

def b3741 : Bucket := ([3080, 347, 1158], [[9, 6, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3741 : b3741.2.all (fun w => decide (numericShortKey w = b3741.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3741 : (mixedCheck b3741 || distinguishes numericPairs b3741) = true := by
  rw [show mixedCheck b3741 = true from (numericMixedCheck_eq b3741).symm.trans (by decide +kernel : numericMixedCheck b3741 = true), Bool.true_or]

private theorem pass3741 : (mixedCheck b3741 || distinguishes numericPairs b3741 || distinguishes (singletonReturnSignature [10,15]) b3741) = true := by
  rw [baseline3741, Bool.true_or]

def b3742 : Bucket := ([3081, 333, 1083], [[6, 6, 5, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3742 : b3742.2.all (fun w => decide (numericShortKey w = b3742.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3742 : (mixedCheck b3742 || distinguishes numericPairs b3742) = true := by
  rw [show mixedCheck b3742 = true from (numericMixedCheck_eq b3742).symm.trans (by decide +kernel : numericMixedCheck b3742 = true), Bool.true_or]

private theorem pass3742 : (mixedCheck b3742 || distinguishes numericPairs b3742 || distinguishes (singletonReturnSignature [10,15]) b3742) = true := by
  rw [baseline3742, Bool.true_or]

def b3743 : Bucket := ([3081, 348, 1174], [[10, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3743 : b3743.2.all (fun w => decide (numericShortKey w = b3743.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3743 : (mixedCheck b3743 || distinguishes numericPairs b3743) = true := by
  rw [show mixedCheck b3743 = true from (numericMixedCheck_eq b3743).symm.trans (by decide +kernel : numericMixedCheck b3743 = true), Bool.true_or]

private theorem pass3743 : (mixedCheck b3743 || distinguishes numericPairs b3743 || distinguishes (singletonReturnSignature [10,15]) b3743) = true := by
  rw [baseline3743, Bool.true_or]

def b3744 : Bucket := ([3082, 308, 956], [[6, 5, 4, 4, 3, 3, 2, 2, 2, 2, 2]])

private theorem hs3744 : b3744.2.all (fun w => decide (numericShortKey w = b3744.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3744 : (mixedCheck b3744 || distinguishes numericPairs b3744) = true := by
  rw [show mixedCheck b3744 = true from (numericMixedCheck_eq b3744).symm.trans (by decide +kernel : numericMixedCheck b3744 = true), Bool.true_or]

private theorem pass3744 : (mixedCheck b3744 || distinguishes numericPairs b3744 || distinguishes (singletonReturnSignature [10,15]) b3744) = true := by
  rw [baseline3744, Bool.true_or]

def b3745 : Bucket := ([3083, 312, 976], [[6, 6, 5, 5, 4, 2, 2, 2, 2, 1]])

private theorem hs3745 : b3745.2.all (fun w => decide (numericShortKey w = b3745.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3745 : (mixedCheck b3745 || distinguishes numericPairs b3745) = true := by
  rw [show mixedCheck b3745 = true from (numericMixedCheck_eq b3745).symm.trans (by decide +kernel : numericMixedCheck b3745 = true), Bool.true_or]

private theorem pass3745 : (mixedCheck b3745 || distinguishes numericPairs b3745 || distinguishes (singletonReturnSignature [10,15]) b3745) = true := by
  rw [baseline3745, Bool.true_or]

def b3746 : Bucket := ([3083, 343, 1116], [[8, 7, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3746 : b3746.2.all (fun w => decide (numericShortKey w = b3746.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3746 : (mixedCheck b3746 || distinguishes numericPairs b3746) = true := by
  rw [show mixedCheck b3746 = true from (numericMixedCheck_eq b3746).symm.trans (by decide +kernel : numericMixedCheck b3746 = true), Bool.true_or]

private theorem pass3746 : (mixedCheck b3746 || distinguishes numericPairs b3746 || distinguishes (singletonReturnSignature [10,15]) b3746) = true := by
  rw [baseline3746, Bool.true_or]

def b3747 : Bucket := ([3084, 319, 1025], [[6, 6, 5, 5, 4, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs3747 : b3747.2.all (fun w => decide (numericShortKey w = b3747.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3747 : (mixedCheck b3747 || distinguishes numericPairs b3747) = true := by
  rw [show mixedCheck b3747 = true from (numericMixedCheck_eq b3747).symm.trans (by decide +kernel : numericMixedCheck b3747 = true), Bool.true_or]

private theorem pass3747 : (mixedCheck b3747 || distinguishes numericPairs b3747 || distinguishes (singletonReturnSignature [10,15]) b3747) = true := by
  rw [baseline3747, Bool.true_or]

def b3748 : Bucket := ([3084, 321, 1060], [[7, 4, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs3748 : b3748.2.all (fun w => decide (numericShortKey w = b3748.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3748 : (mixedCheck b3748 || distinguishes numericPairs b3748) = true := by
  rw [show mixedCheck b3748 = true from (numericMixedCheck_eq b3748).symm.trans (by decide +kernel : numericMixedCheck b3748 = true), Bool.true_or]

private theorem pass3748 : (mixedCheck b3748 || distinguishes numericPairs b3748 || distinguishes (singletonReturnSignature [10,15]) b3748) = true := by
  rw [baseline3748, Bool.true_or]

def b3749 : Bucket := ([3084, 333, 1100], [[10, 9, 7, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3749 : b3749.2.all (fun w => decide (numericShortKey w = b3749.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3749 : (mixedCheck b3749 || distinguishes numericPairs b3749) = true := by
  rw [show mixedCheck b3749 = true from (numericMixedCheck_eq b3749).symm.trans (by decide +kernel : numericMixedCheck b3749 = true), Bool.true_or]

private theorem pass3749 : (mixedCheck b3749 || distinguishes numericPairs b3749 || distinguishes (singletonReturnSignature [10,15]) b3749) = true := by
  rw [baseline3749, Bool.true_or]

def b3750 : Bucket := ([3085, 305, 957], [[7, 5, 4, 3, 3, 3, 3, 3, 2, 2]])

private theorem hs3750 : b3750.2.all (fun w => decide (numericShortKey w = b3750.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3750 : (mixedCheck b3750 || distinguishes numericPairs b3750) = true := by
  rw [show mixedCheck b3750 = true from (numericMixedCheck_eq b3750).symm.trans (by decide +kernel : numericMixedCheck b3750 = true), Bool.true_or]

private theorem pass3750 : (mixedCheck b3750 || distinguishes numericPairs b3750 || distinguishes (singletonReturnSignature [10,15]) b3750) = true := by
  rw [baseline3750, Bool.true_or]

def b3751 : Bucket := ([3085, 311, 955], [[7, 7, 7, 4, 3, 3, 2, 2]])

private theorem hs3751 : b3751.2.all (fun w => decide (numericShortKey w = b3751.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3751 : (mixedCheck b3751 || distinguishes numericPairs b3751) = true := by
  rw [show mixedCheck b3751 = true from (numericMixedCheck_eq b3751).symm.trans (by decide +kernel : numericMixedCheck b3751 = true), Bool.true_or]

private theorem pass3751 : (mixedCheck b3751 || distinguishes numericPairs b3751 || distinguishes (singletonReturnSignature [10,15]) b3751) = true := by
  rw [baseline3751, Bool.true_or]

def b3752 : Bucket := ([3085, 326, 1041], [[6, 6, 6, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3752 : b3752.2.all (fun w => decide (numericShortKey w = b3752.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3752 : (mixedCheck b3752 || distinguishes numericPairs b3752) = true := by
  rw [show mixedCheck b3752 = true from (numericMixedCheck_eq b3752).symm.trans (by decide +kernel : numericMixedCheck b3752 = true), Bool.true_or]

private theorem pass3752 : (mixedCheck b3752 || distinguishes numericPairs b3752 || distinguishes (singletonReturnSignature [10,15]) b3752) = true := by
  rw [baseline3752, Bool.true_or]

def b3753 : Bucket := ([3085, 357, 1211], [[13, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3753 : b3753.2.all (fun w => decide (numericShortKey w = b3753.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3753 : (mixedCheck b3753 || distinguishes numericPairs b3753) = true := by
  rw [show mixedCheck b3753 = true from (numericMixedCheck_eq b3753).symm.trans (by decide +kernel : numericMixedCheck b3753 = true), Bool.true_or]

private theorem pass3753 : (mixedCheck b3753 || distinguishes numericPairs b3753 || distinguishes (singletonReturnSignature [10,15]) b3753) = true := by
  rw [baseline3753, Bool.true_or]

def b3754 : Bucket := ([3086, 340, 1118], [[10, 10, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3754 : b3754.2.all (fun w => decide (numericShortKey w = b3754.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3754 : (mixedCheck b3754 || distinguishes numericPairs b3754) = true := by
  rw [show mixedCheck b3754 = true from (numericMixedCheck_eq b3754).symm.trans (by decide +kernel : numericMixedCheck b3754 = true), Bool.true_or]

private theorem pass3754 : (mixedCheck b3754 || distinguishes numericPairs b3754 || distinguishes (singletonReturnSignature [10,15]) b3754) = true := by
  rw [baseline3754, Bool.true_or]

def b3755 : Bucket := ([3087, 298, 905], [[7, 6, 6, 6, 4, 3, 2, 1]])

private theorem hs3755 : b3755.2.all (fun w => decide (numericShortKey w = b3755.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3755 : (mixedCheck b3755 || distinguishes numericPairs b3755) = true := by
  rw [show mixedCheck b3755 = true from (numericMixedCheck_eq b3755).symm.trans (by decide +kernel : numericMixedCheck b3755 = true), Bool.true_or]

private theorem pass3755 : (mixedCheck b3755 || distinguishes numericPairs b3755 || distinguishes (singletonReturnSignature [10,15]) b3755) = true := by
  rw [baseline3755, Bool.true_or]

def b3756 : Bucket := ([3088, 304, 944], [[7, 5, 5, 4, 3, 3, 3, 3, 2]])

private theorem hs3756 : b3756.2.all (fun w => decide (numericShortKey w = b3756.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3756 : (mixedCheck b3756 || distinguishes numericPairs b3756) = true := by
  rw [show mixedCheck b3756 = true from (numericMixedCheck_eq b3756).symm.trans (by decide +kernel : numericMixedCheck b3756 = true), Bool.true_or]

private theorem pass3756 : (mixedCheck b3756 || distinguishes numericPairs b3756 || distinguishes (singletonReturnSignature [10,15]) b3756) = true := by
  rw [baseline3756, Bool.true_or]

def b3757 : Bucket := ([3088, 347, 1126], [[9, 8, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3757 : b3757.2.all (fun w => decide (numericShortKey w = b3757.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3757 : (mixedCheck b3757 || distinguishes numericPairs b3757) = true := by
  rw [show mixedCheck b3757 = true from (numericMixedCheck_eq b3757).symm.trans (by decide +kernel : numericMixedCheck b3757 = true), Bool.true_or]

private theorem pass3757 : (mixedCheck b3757 || distinguishes numericPairs b3757 || distinguishes (singletonReturnSignature [10,15]) b3757) = true := by
  rw [baseline3757, Bool.true_or]

def b3758 : Bucket := ([3089, 305, 941], [[7, 7, 7, 5, 4, 2, 2, 1]])

private theorem hs3758 : b3758.2.all (fun w => decide (numericShortKey w = b3758.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3758 : (mixedCheck b3758 || distinguishes numericPairs b3758) = true := by
  rw [show mixedCheck b3758 = true from (numericMixedCheck_eq b3758).symm.trans (by decide +kernel : numericMixedCheck b3758 = true), Bool.true_or]

private theorem pass3758 : (mixedCheck b3758 || distinguishes numericPairs b3758 || distinguishes (singletonReturnSignature [10,15]) b3758) = true := by
  rw [baseline3758, Bool.true_or]

def b3759 : Bucket := ([3089, 346, 1136], [[9, 9, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3759 : b3759.2.all (fun w => decide (numericShortKey w = b3759.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3759 : (mixedCheck b3759 || distinguishes numericPairs b3759) = true := by
  rw [show mixedCheck b3759 = true from (numericMixedCheck_eq b3759).symm.trans (by decide +kernel : numericMixedCheck b3759 = true), Bool.true_or]

private theorem pass3759 : (mixedCheck b3759 || distinguishes numericPairs b3759 || distinguishes (singletonReturnSignature [10,15]) b3759) = true := by
  rw [baseline3759, Bool.true_or]

def b3760 : Bucket := ([3090, 321, 1057], [[7, 4, 4, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs3760 : b3760.2.all (fun w => decide (numericShortKey w = b3760.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3760 : (mixedCheck b3760 || distinguishes numericPairs b3760) = true := by
  rw [show mixedCheck b3760 = true from (numericMixedCheck_eq b3760).symm.trans (by decide +kernel : numericMixedCheck b3760 = true), Bool.true_or]

private theorem pass3760 : (mixedCheck b3760 || distinguishes numericPairs b3760 || distinguishes (singletonReturnSignature [10,15]) b3760) = true := by
  rw [baseline3760, Bool.true_or]

def b3761 : Bucket := ([3090, 328, 1046], [[9, 7, 7, 2, 2, 2, 2, 2, 2], [9, 9, 3, 3, 3, 3, 3, 1, 1]])

private theorem hs3761 : b3761.2.all (fun w => decide (numericShortKey w = b3761.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3761 : (mixedCheck b3761 || distinguishes numericPairs b3761) = true := by
  rw [show mixedCheck b3761 = true from (numericMixedCheck_eq b3761).symm.trans (by decide +kernel : numericMixedCheck b3761 = true), Bool.true_or]

private theorem pass3761 : (mixedCheck b3761 || distinguishes numericPairs b3761 || distinguishes (singletonReturnSignature [10,15]) b3761) = true := by
  rw [baseline3761, Bool.true_or]

def b3762 : Bucket := ([3090, 344, 1178], [[9, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3762 : b3762.2.all (fun w => decide (numericShortKey w = b3762.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3762 : (mixedCheck b3762 || distinguishes numericPairs b3762) = true := by
  rw [show mixedCheck b3762 = true from (numericMixedCheck_eq b3762).symm.trans (by decide +kernel : numericMixedCheck b3762 = true), Bool.true_or]

private theorem pass3762 : (mixedCheck b3762 || distinguishes numericPairs b3762 || distinguishes (singletonReturnSignature [10,15]) b3762) = true := by
  rw [baseline3762, Bool.true_or]

def b3763 : Bucket := ([3090, 345, 1141], [[9, 5, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3763 : b3763.2.all (fun w => decide (numericShortKey w = b3763.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3763 : (mixedCheck b3763 || distinguishes numericPairs b3763) = true := by
  rw [show mixedCheck b3763 = true from (numericMixedCheck_eq b3763).symm.trans (by decide +kernel : numericMixedCheck b3763 = true), Bool.true_or]

private theorem pass3763 : (mixedCheck b3763 || distinguishes numericPairs b3763 || distinguishes (singletonReturnSignature [10,15]) b3763) = true := by
  rw [baseline3763, Bool.true_or]

def b3764 : Bucket := ([3090, 346, 1176], [[10, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3764 : b3764.2.all (fun w => decide (numericShortKey w = b3764.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3764 : (mixedCheck b3764 || distinguishes numericPairs b3764) = true := by
  rw [show mixedCheck b3764 = true from (numericMixedCheck_eq b3764).symm.trans (by decide +kernel : numericMixedCheck b3764 = true), Bool.true_or]

private theorem pass3764 : (mixedCheck b3764 || distinguishes numericPairs b3764 || distinguishes (singletonReturnSignature [10,15]) b3764) = true := by
  rw [baseline3764, Bool.true_or]

def b3765 : Bucket := ([3092, 312, 1007], [[7, 4, 4, 4, 3, 3, 3, 2, 2, 2, 1]])

private theorem hs3765 : b3765.2.all (fun w => decide (numericShortKey w = b3765.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3765 : (mixedCheck b3765 || distinguishes numericPairs b3765) = true := by
  rw [show mixedCheck b3765 = true from (numericMixedCheck_eq b3765).symm.trans (by decide +kernel : numericMixedCheck b3765 = true), Bool.true_or]

private theorem pass3765 : (mixedCheck b3765 || distinguishes numericPairs b3765 || distinguishes (singletonReturnSignature [10,15]) b3765) = true := by
  rw [baseline3765, Bool.true_or]

def b3766 : Bucket := ([3093, 303, 948], [[6, 5, 4, 4, 4, 4, 3, 2, 1, 1, 1]])

private theorem hs3766 : b3766.2.all (fun w => decide (numericShortKey w = b3766.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3766 : (mixedCheck b3766 || distinguishes numericPairs b3766) = true := by
  rw [show mixedCheck b3766 = true from (numericMixedCheck_eq b3766).symm.trans (by decide +kernel : numericMixedCheck b3766 = true), Bool.true_or]

private theorem pass3766 : (mixedCheck b3766 || distinguishes numericPairs b3766 || distinguishes (singletonReturnSignature [10,15]) b3766) = true := by
  rw [baseline3766, Bool.true_or]

def b3767 : Bucket := ([3093, 337, 1116], [[7, 6, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3767 : b3767.2.all (fun w => decide (numericShortKey w = b3767.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3767 : (mixedCheck b3767 || distinguishes numericPairs b3767) = true := by
  rw [show mixedCheck b3767 = true from (numericMixedCheck_eq b3767).symm.trans (by decide +kernel : numericMixedCheck b3767 = true), Bool.true_or]

private theorem pass3767 : (mixedCheck b3767 || distinguishes numericPairs b3767 || distinguishes (singletonReturnSignature [10,15]) b3767) = true := by
  rw [baseline3767, Bool.true_or]

def b3768 : Bucket := ([3093, 354, 1199], [[12, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3768 : b3768.2.all (fun w => decide (numericShortKey w = b3768.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3768 : (mixedCheck b3768 || distinguishes numericPairs b3768) = true := by
  rw [show mixedCheck b3768 = true from (numericMixedCheck_eq b3768).symm.trans (by decide +kernel : numericMixedCheck b3768 = true), Bool.true_or]

private theorem pass3768 : (mixedCheck b3768 || distinguishes numericPairs b3768 || distinguishes (singletonReturnSignature [10,15]) b3768) = true := by
  rw [baseline3768, Bool.true_or]

def b3769 : Bucket := ([3095, 325, 1083], [[8, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs3769 : b3769.2.all (fun w => decide (numericShortKey w = b3769.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3769 : (mixedCheck b3769 || distinguishes numericPairs b3769) = true := by
  rw [show mixedCheck b3769 = true from (numericMixedCheck_eq b3769).symm.trans (by decide +kernel : numericMixedCheck b3769 = true), Bool.true_or]

private theorem pass3769 : (mixedCheck b3769 || distinguishes numericPairs b3769 || distinguishes (singletonReturnSignature [10,15]) b3769) = true := by
  rw [baseline3769, Bool.true_or]

def b3770 : Bucket := ([3095, 326, 1072], [[6, 5, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3770 : b3770.2.all (fun w => decide (numericShortKey w = b3770.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3770 : (mixedCheck b3770 || distinguishes numericPairs b3770) = true := by
  rw [show mixedCheck b3770 = true from (numericMixedCheck_eq b3770).symm.trans (by decide +kernel : numericMixedCheck b3770 = true), Bool.true_or]

private theorem pass3770 : (mixedCheck b3770 || distinguishes numericPairs b3770 || distinguishes (singletonReturnSignature [10,15]) b3770) = true := by
  rw [baseline3770, Bool.true_or]

def b3771 : Bucket := ([3095, 337, 1115], [[8, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3771 : b3771.2.all (fun w => decide (numericShortKey w = b3771.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3771 : (mixedCheck b3771 || distinguishes numericPairs b3771) = true := by
  rw [show mixedCheck b3771 = true from (numericMixedCheck_eq b3771).symm.trans (by decide +kernel : numericMixedCheck b3771 = true), Bool.true_or]

private theorem pass3771 : (mixedCheck b3771 || distinguishes numericPairs b3771 || distinguishes (singletonReturnSignature [10,15]) b3771) = true := by
  rw [baseline3771, Bool.true_or]

def b3772 : Bucket := ([3095, 346, 1142], [[9, 6, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3772 : b3772.2.all (fun w => decide (numericShortKey w = b3772.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3772 : (mixedCheck b3772 || distinguishes numericPairs b3772) = true := by
  rw [show mixedCheck b3772 = true from (numericMixedCheck_eq b3772).symm.trans (by decide +kernel : numericMixedCheck b3772 = true), Bool.true_or]

private theorem pass3772 : (mixedCheck b3772 || distinguishes numericPairs b3772 || distinguishes (singletonReturnSignature [10,15]) b3772) = true := by
  rw [baseline3772, Bool.true_or]

def b3773 : Bucket := ([3095, 358, 1215], [[14, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], [14, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3773 : b3773.2.all (fun w => decide (numericShortKey w = b3773.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3773 : (mixedCheck b3773 || distinguishes numericPairs b3773) = true := by
  rw [show mixedCheck b3773 = true from (numericMixedCheck_eq b3773).symm.trans (by decide +kernel : numericMixedCheck b3773 = true), Bool.true_or]

private theorem pass3773 : (mixedCheck b3773 || distinguishes numericPairs b3773 || distinguishes (singletonReturnSignature [10,15]) b3773) = true := by
  rw [baseline3773, Bool.true_or]

def b3774 : Bucket := ([3096, 357, 1202], [[13, 6, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3774 : b3774.2.all (fun w => decide (numericShortKey w = b3774.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3774 : (mixedCheck b3774 || distinguishes numericPairs b3774) = true := by
  rw [show mixedCheck b3774 = true from (numericMixedCheck_eq b3774).symm.trans (by decide +kernel : numericMixedCheck b3774 = true), Bool.true_or]

private theorem pass3774 : (mixedCheck b3774 || distinguishes numericPairs b3774 || distinguishes (singletonReturnSignature [10,15]) b3774) = true := by
  rw [baseline3774, Bool.true_or]

def b3775 : Bucket := ([3097, 312, 994], [[6, 5, 5, 3, 3, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs3775 : b3775.2.all (fun w => decide (numericShortKey w = b3775.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3775 : (mixedCheck b3775 || distinguishes numericPairs b3775) = true := by
  rw [show mixedCheck b3775 = true from (numericMixedCheck_eq b3775).symm.trans (by decide +kernel : numericMixedCheck b3775 = true), Bool.true_or]

private theorem pass3775 : (mixedCheck b3775 || distinguishes numericPairs b3775 || distinguishes (singletonReturnSignature [10,15]) b3775) = true := by
  rw [baseline3775, Bool.true_or]

def b3776 : Bucket := ([3097, 317, 1029], [[6, 4, 4, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs3776 : b3776.2.all (fun w => decide (numericShortKey w = b3776.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3776 : (mixedCheck b3776 || distinguishes numericPairs b3776) = true := by
  rw [show mixedCheck b3776 = true from (numericMixedCheck_eq b3776).symm.trans (by decide +kernel : numericMixedCheck b3776 = true), Bool.true_or]

private theorem pass3776 : (mixedCheck b3776 || distinguishes numericPairs b3776 || distinguishes (singletonReturnSignature [10,15]) b3776) = true := by
  rw [baseline3776, Bool.true_or]

def b3777 : Bucket := ([3097, 330, 1057], [[6, 5, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3777 : b3777.2.all (fun w => decide (numericShortKey w = b3777.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3777 : (mixedCheck b3777 || distinguishes numericPairs b3777) = true := by
  rw [show mixedCheck b3777 = true from (numericMixedCheck_eq b3777).symm.trans (by decide +kernel : numericMixedCheck b3777 = true), Bool.true_or]

private theorem pass3777 : (mixedCheck b3777 || distinguishes numericPairs b3777 || distinguishes (singletonReturnSignature [10,15]) b3777) = true := by
  rw [baseline3777, Bool.true_or]

def b3778 : Bucket := ([3097, 340, 1097], [[7, 7, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3778 : b3778.2.all (fun w => decide (numericShortKey w = b3778.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3778 : (mixedCheck b3778 || distinguishes numericPairs b3778) = true := by
  rw [show mixedCheck b3778 = true from (numericMixedCheck_eq b3778).symm.trans (by decide +kernel : numericMixedCheck b3778 = true), Bool.true_or]

private theorem pass3778 : (mixedCheck b3778 || distinguishes numericPairs b3778 || distinguishes (singletonReturnSignature [10,15]) b3778) = true := by
  rw [baseline3778, Bool.true_or]

def b3779 : Bucket := ([3098, 309, 959], [[7, 7, 5, 5, 3, 3, 3, 2]])

private theorem hs3779 : b3779.2.all (fun w => decide (numericShortKey w = b3779.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3779 : (mixedCheck b3779 || distinguishes numericPairs b3779) = true := by
  rw [show mixedCheck b3779 = true from (numericMixedCheck_eq b3779).symm.trans (by decide +kernel : numericMixedCheck b3779 = true), Bool.true_or]

private theorem pass3779 : (mixedCheck b3779 || distinguishes numericPairs b3779 || distinguishes (singletonReturnSignature [10,15]) b3779) = true := by
  rw [baseline3779, Bool.true_or]

def b3780 : Bucket := ([3098, 342, 1130], [[10, 7, 7, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3780 : b3780.2.all (fun w => decide (numericShortKey w = b3780.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3780 : (mixedCheck b3780 || distinguishes numericPairs b3780) = true := by
  rw [show mixedCheck b3780 = true from (numericMixedCheck_eq b3780).symm.trans (by decide +kernel : numericMixedCheck b3780 = true), Bool.true_or]

private theorem pass3780 : (mixedCheck b3780 || distinguishes numericPairs b3780 || distinguishes (singletonReturnSignature [10,15]) b3780) = true := by
  rw [baseline3780, Bool.true_or]

def b3781 : Bucket := ([3101, 297, 907], [[7, 6, 6, 5, 5, 3, 2, 1]])

private theorem hs3781 : b3781.2.all (fun w => decide (numericShortKey w = b3781.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3781 : (mixedCheck b3781 || distinguishes numericPairs b3781) = true := by
  rw [show mixedCheck b3781 = true from (numericMixedCheck_eq b3781).symm.trans (by decide +kernel : numericMixedCheck b3781 = true), Bool.true_or]

private theorem pass3781 : (mixedCheck b3781 || distinguishes numericPairs b3781 || distinguishes (singletonReturnSignature [10,15]) b3781) = true := by
  rw [baseline3781, Bool.true_or]

def b3782 : Bucket := ([3101, 315, 1025], [[7, 4, 4, 4, 4, 4, 2, 2, 1, 1, 1, 1]])

private theorem hs3782 : b3782.2.all (fun w => decide (numericShortKey w = b3782.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3782 : (mixedCheck b3782 || distinguishes numericPairs b3782) = true := by
  rw [show mixedCheck b3782 = true from (numericMixedCheck_eq b3782).symm.trans (by decide +kernel : numericMixedCheck b3782 = true), Bool.true_or]

private theorem pass3782 : (mixedCheck b3782 || distinguishes numericPairs b3782 || distinguishes (singletonReturnSignature [10,15]) b3782) = true := by
  rw [baseline3782, Bool.true_or]

def b3783 : Bucket := ([3101, 320, 1059], [[8, 4, 3, 3, 3, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs3783 : b3783.2.all (fun w => decide (numericShortKey w = b3783.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3783 : (mixedCheck b3783 || distinguishes numericPairs b3783) = true := by
  rw [show mixedCheck b3783 = true from (numericMixedCheck_eq b3783).symm.trans (by decide +kernel : numericMixedCheck b3783 = true), Bool.true_or]

private theorem pass3783 : (mixedCheck b3783 || distinguishes numericPairs b3783 || distinguishes (singletonReturnSignature [10,15]) b3783) = true := by
  rw [baseline3783, Bool.true_or]

def b3784 : Bucket := ([3101, 324, 1058], [[6, 4, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3784 : b3784.2.all (fun w => decide (numericShortKey w = b3784.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3784 : (mixedCheck b3784 || distinguishes numericPairs b3784) = true := by
  rw [show mixedCheck b3784 = true from (numericMixedCheck_eq b3784).symm.trans (by decide +kernel : numericMixedCheck b3784 = true), Bool.true_or]

private theorem pass3784 : (mixedCheck b3784 || distinguishes numericPairs b3784 || distinguishes (singletonReturnSignature [10,15]) b3784) = true := by
  rw [baseline3784, Bool.true_or]

def b3785 : Bucket := ([3101, 344, 1118], [[10, 10, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3785 : b3785.2.all (fun w => decide (numericShortKey w = b3785.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3785 : (mixedCheck b3785 || distinguishes numericPairs b3785) = true := by
  rw [show mixedCheck b3785 = true from (numericMixedCheck_eq b3785).symm.trans (by decide +kernel : numericMixedCheck b3785 = true), Bool.true_or]

private theorem pass3785 : (mixedCheck b3785 || distinguishes numericPairs b3785 || distinguishes (singletonReturnSignature [10,15]) b3785) = true := by
  rw [baseline3785, Bool.true_or]

def b3786 : Bucket := ([3102, 307, 965], [[6, 6, 5, 5, 4, 3, 3, 1, 1, 1], [7, 7, 4, 4, 4, 4, 3, 1, 1]])

private theorem hs3786 : b3786.2.all (fun w => decide (numericShortKey w = b3786.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3786 : (mixedCheck b3786 || distinguishes numericPairs b3786) = true := by
  have pass : numericMixedCheck b3786 = true :=
    numericMixedCheck_of_doubleton (a := [6, 6, 5, 5, 4, 3, 3, 1, 1, 1]) (b := [7, 7, 4, 4, 4, 4, 3, 1, 1]) rfl
      (numericEmptyRows_ne_of_return [6, 6, 5, 5, 4, 3, 3, 1, 1, 1] [7, 7, 4, 4, 4, 4, 3, 1, 1] 19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  rw [← numericMixedCheck_eq b3786, pass, Bool.true_or]

private theorem pass3786 : (mixedCheck b3786 || distinguishes numericPairs b3786 || distinguishes (singletonReturnSignature [10,15]) b3786) = true := by
  rw [baseline3786, Bool.true_or]

def b3787 : Bucket := ([3102, 318, 1014], [[6, 6, 6, 3, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs3787 : b3787.2.all (fun w => decide (numericShortKey w = b3787.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3787 : (mixedCheck b3787 || distinguishes numericPairs b3787) = true := by
  rw [show mixedCheck b3787 = true from (numericMixedCheck_eq b3787).symm.trans (by decide +kernel : numericMixedCheck b3787 = true), Bool.true_or]

private theorem pass3787 : (mixedCheck b3787 || distinguishes numericPairs b3787 || distinguishes (singletonReturnSignature [10,15]) b3787) = true := by
  rw [baseline3787, Bool.true_or]

def b3788 : Bucket := ([3102, 325, 1057], [[7, 7, 3, 3, 3, 3, 2, 2, 2, 2, 1]])

private theorem hs3788 : b3788.2.all (fun w => decide (numericShortKey w = b3788.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3788 : (mixedCheck b3788 || distinguishes numericPairs b3788) = true := by
  rw [show mixedCheck b3788 = true from (numericMixedCheck_eq b3788).symm.trans (by decide +kernel : numericMixedCheck b3788 = true), Bool.true_or]

private theorem pass3788 : (mixedCheck b3788 || distinguishes numericPairs b3788 || distinguishes (singletonReturnSignature [10,15]) b3788) = true := by
  rw [baseline3788, Bool.true_or]

def b3789 : Bucket := ([3102, 327, 1048], [[6, 5, 5, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs3789 : b3789.2.all (fun w => decide (numericShortKey w = b3789.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3789 : (mixedCheck b3789 || distinguishes numericPairs b3789) = true := by
  rw [show mixedCheck b3789 = true from (numericMixedCheck_eq b3789).symm.trans (by decide +kernel : numericMixedCheck b3789 = true), Bool.true_or]

private theorem pass3789 : (mixedCheck b3789 || distinguishes numericPairs b3789 || distinguishes (singletonReturnSignature [10,15]) b3789) = true := by
  rw [baseline3789, Bool.true_or]

def b3790 : Bucket := ([3104, 328, 1048], [[8, 7, 4, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs3790 : b3790.2.all (fun w => decide (numericShortKey w = b3790.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3790 : (mixedCheck b3790 || distinguishes numericPairs b3790) = true := by
  rw [show mixedCheck b3790 = true from (numericMixedCheck_eq b3790).symm.trans (by decide +kernel : numericMixedCheck b3790 = true), Bool.true_or]

private theorem pass3790 : (mixedCheck b3790 || distinguishes numericPairs b3790 || distinguishes (singletonReturnSignature [10,15]) b3790) = true := by
  rw [baseline3790, Bool.true_or]

def b3791 : Bucket := ([3104, 333, 1096], [[7, 7, 4, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs3791 : b3791.2.all (fun w => decide (numericShortKey w = b3791.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3791 : (mixedCheck b3791 || distinguishes numericPairs b3791) = true := by
  rw [show mixedCheck b3791 = true from (numericMixedCheck_eq b3791).symm.trans (by decide +kernel : numericMixedCheck b3791 = true), Bool.true_or]

private theorem pass3791 : (mixedCheck b3791 || distinguishes numericPairs b3791 || distinguishes (singletonReturnSignature [10,15]) b3791) = true := by
  rw [baseline3791, Bool.true_or]

def b3792 : Bucket := ([3105, 306, 950], [[7, 7, 5, 4, 4, 4, 2, 2]])

private theorem hs3792 : b3792.2.all (fun w => decide (numericShortKey w = b3792.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3792 : (mixedCheck b3792 || distinguishes numericPairs b3792) = true := by
  rw [show mixedCheck b3792 = true from (numericMixedCheck_eq b3792).symm.trans (by decide +kernel : numericMixedCheck b3792 = true), Bool.true_or]

private theorem pass3792 : (mixedCheck b3792 || distinguishes numericPairs b3792 || distinguishes (singletonReturnSignature [10,15]) b3792) = true := by
  rw [baseline3792, Bool.true_or]

def b3793 : Bucket := ([3105, 306, 956], [[8, 6, 4, 4, 4, 3, 3, 3], [8, 8, 8, 5, 2, 2, 1, 1]])

private theorem hs3793 : b3793.2.all (fun w => decide (numericShortKey w = b3793.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3793 : (mixedCheck b3793 || distinguishes numericPairs b3793) = true := by
  rw [show mixedCheck b3793 = true from (numericMixedCheck_eq b3793).symm.trans (by decide +kernel : numericMixedCheck b3793 = true), Bool.true_or]

private theorem pass3793 : (mixedCheck b3793 || distinguishes numericPairs b3793 || distinguishes (singletonReturnSignature [10,15]) b3793) = true := by
  rw [baseline3793, Bool.true_or]

def b3794 : Bucket := ([3105, 317, 1027], [[7, 4, 4, 4, 3, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs3794 : b3794.2.all (fun w => decide (numericShortKey w = b3794.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3794 : (mixedCheck b3794 || distinguishes numericPairs b3794) = true := by
  rw [show mixedCheck b3794 = true from (numericMixedCheck_eq b3794).symm.trans (by decide +kernel : numericMixedCheck b3794 = true), Bool.true_or]

private theorem pass3794 : (mixedCheck b3794 || distinguishes numericPairs b3794 || distinguishes (singletonReturnSignature [10,15]) b3794) = true := by
  rw [baseline3794, Bool.true_or]

def b3795 : Bucket := ([3105, 318, 1041], [[9, 4, 4, 3, 3, 3, 3, 3, 2, 1]])

private theorem hs3795 : b3795.2.all (fun w => decide (numericShortKey w = b3795.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3795 : (mixedCheck b3795 || distinguishes numericPairs b3795) = true := by
  rw [show mixedCheck b3795 = true from (numericMixedCheck_eq b3795).symm.trans (by decide +kernel : numericMixedCheck b3795 = true), Bool.true_or]

private theorem pass3795 : (mixedCheck b3795 || distinguishes numericPairs b3795 || distinguishes (singletonReturnSignature [10,15]) b3795) = true := by
  rw [baseline3795, Bool.true_or]

def b3796 : Bucket := ([3105, 325, 1085], [[9, 4, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs3796 : b3796.2.all (fun w => decide (numericShortKey w = b3796.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3796 : (mixedCheck b3796 || distinguishes numericPairs b3796) = true := by
  rw [show mixedCheck b3796 = true from (numericMixedCheck_eq b3796).symm.trans (by decide +kernel : numericMixedCheck b3796 = true), Bool.true_or]

private theorem pass3796 : (mixedCheck b3796 || distinguishes numericPairs b3796 || distinguishes (singletonReturnSignature [10,15]) b3796) = true := by
  rw [baseline3796, Bool.true_or]

def b3797 : Bucket := ([3105, 340, 1155], [[10, 4, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs3797 : b3797.2.all (fun w => decide (numericShortKey w = b3797.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3797 : (mixedCheck b3797 || distinguishes numericPairs b3797) = true := by
  rw [show mixedCheck b3797 = true from (numericMixedCheck_eq b3797).symm.trans (by decide +kernel : numericMixedCheck b3797 = true), Bool.true_or]

private theorem pass3797 : (mixedCheck b3797 || distinguishes numericPairs b3797 || distinguishes (singletonReturnSignature [10,15]) b3797) = true := by
  rw [baseline3797, Bool.true_or]

def b3798 : Bucket := ([3107, 316, 1003], [[6, 6, 4, 4, 4, 2, 2, 2, 2, 2, 1]])

private theorem hs3798 : b3798.2.all (fun w => decide (numericShortKey w = b3798.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3798 : (mixedCheck b3798 || distinguishes numericPairs b3798) = true := by
  rw [show mixedCheck b3798 = true from (numericMixedCheck_eq b3798).symm.trans (by decide +kernel : numericMixedCheck b3798 = true), Bool.true_or]

private theorem pass3798 : (mixedCheck b3798 || distinguishes numericPairs b3798 || distinguishes (singletonReturnSignature [10,15]) b3798) = true := by
  rw [baseline3798, Bool.true_or]

def b3799 : Bucket := ([3107, 342, 1131], [[9, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3799 : b3799.2.all (fun w => decide (numericShortKey w = b3799.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3799 : (mixedCheck b3799 || distinguishes numericPairs b3799) = true := by
  rw [show mixedCheck b3799 = true from (numericMixedCheck_eq b3799).symm.trans (by decide +kernel : numericMixedCheck b3799 = true), Bool.true_or]

private theorem pass3799 : (mixedCheck b3799 || distinguishes numericPairs b3799 || distinguishes (singletonReturnSignature [10,15]) b3799) = true := by
  rw [baseline3799, Bool.true_or]

def b3800 : Bucket := ([3107, 343, 1124], [[8, 7, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3800 : b3800.2.all (fun w => decide (numericShortKey w = b3800.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3800 : (mixedCheck b3800 || distinguishes numericPairs b3800) = true := by
  rw [show mixedCheck b3800 = true from (numericMixedCheck_eq b3800).symm.trans (by decide +kernel : numericMixedCheck b3800 = true), Bool.true_or]

private theorem pass3800 : (mixedCheck b3800 || distinguishes numericPairs b3800 || distinguishes (singletonReturnSignature [10,15]) b3800) = true := by
  rw [baseline3800, Bool.true_or]

def b3801 : Bucket := ([3107, 345, 1150], [[8, 7, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3801 : b3801.2.all (fun w => decide (numericShortKey w = b3801.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3801 : (mixedCheck b3801 || distinguishes numericPairs b3801) = true := by
  rw [show mixedCheck b3801 = true from (numericMixedCheck_eq b3801).symm.trans (by decide +kernel : numericMixedCheck b3801 = true), Bool.true_or]

private theorem pass3801 : (mixedCheck b3801 || distinguishes numericPairs b3801 || distinguishes (singletonReturnSignature [10,15]) b3801) = true := by
  rw [baseline3801, Bool.true_or]

def b3802 : Bucket := ([3108, 308, 959], [[7, 6, 5, 3, 3, 3, 3, 3, 2]])

private theorem hs3802 : b3802.2.all (fun w => decide (numericShortKey w = b3802.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3802 : (mixedCheck b3802 || distinguishes numericPairs b3802) = true := by
  rw [show mixedCheck b3802 = true from (numericMixedCheck_eq b3802).symm.trans (by decide +kernel : numericMixedCheck b3802 = true), Bool.true_or]

private theorem pass3802 : (mixedCheck b3802 || distinguishes numericPairs b3802 || distinguishes (singletonReturnSignature [10,15]) b3802) = true := by
  rw [baseline3802, Bool.true_or]

def b3803 : Bucket := ([3108, 343, 1158], [[11, 4, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs3803 : b3803.2.all (fun w => decide (numericShortKey w = b3803.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3803 : (mixedCheck b3803 || distinguishes numericPairs b3803) = true := by
  rw [show mixedCheck b3803 = true from (numericMixedCheck_eq b3803).symm.trans (by decide +kernel : numericMixedCheck b3803 = true), Bool.true_or]

private theorem pass3803 : (mixedCheck b3803 || distinguishes numericPairs b3803 || distinguishes (singletonReturnSignature [10,15]) b3803) = true := by
  rw [baseline3803, Bool.true_or]

def b3804 : Bucket := ([3109, 337, 1123], [[8, 5, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3804 : b3804.2.all (fun w => decide (numericShortKey w = b3804.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3804 : (mixedCheck b3804 || distinguishes numericPairs b3804) = true := by
  rw [show mixedCheck b3804 = true from (numericMixedCheck_eq b3804).symm.trans (by decide +kernel : numericMixedCheck b3804 = true), Bool.true_or]

private theorem pass3804 : (mixedCheck b3804 || distinguishes numericPairs b3804 || distinguishes (singletonReturnSignature [10,15]) b3804) = true := by
  rw [baseline3804, Bool.true_or]

def b3805 : Bucket := ([3110, 337, 1077], [[7, 6, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3805 : b3805.2.all (fun w => decide (numericShortKey w = b3805.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3805 : (mixedCheck b3805 || distinguishes numericPairs b3805) = true := by
  rw [show mixedCheck b3805 = true from (numericMixedCheck_eq b3805).symm.trans (by decide +kernel : numericMixedCheck b3805 = true), Bool.true_or]

private theorem pass3805 : (mixedCheck b3805 || distinguishes numericPairs b3805 || distinguishes (singletonReturnSignature [10,15]) b3805) = true := by
  rw [baseline3805, Bool.true_or]

def b3806 : Bucket := ([3111, 315, 993], [[6, 5, 5, 3, 3, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs3806 : b3806.2.all (fun w => decide (numericShortKey w = b3806.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3806 : (mixedCheck b3806 || distinguishes numericPairs b3806) = true := by
  rw [show mixedCheck b3806 = true from (numericMixedCheck_eq b3806).symm.trans (by decide +kernel : numericMixedCheck b3806 = true), Bool.true_or]

private theorem pass3806 : (mixedCheck b3806 || distinguishes numericPairs b3806 || distinguishes (singletonReturnSignature [10,15]) b3806) = true := by
  rw [baseline3806, Bool.true_or]

def b3807 : Bucket := ([3112, 329, 1095], [[9, 7, 7, 5, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3807 : b3807.2.all (fun w => decide (numericShortKey w = b3807.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3807 : (mixedCheck b3807 || distinguishes numericPairs b3807) = true := by
  rw [show mixedCheck b3807 = true from (numericMixedCheck_eq b3807).symm.trans (by decide +kernel : numericMixedCheck b3807 = true), Bool.true_or]

private theorem pass3807 : (mixedCheck b3807 || distinguishes numericPairs b3807 || distinguishes (singletonReturnSignature [10,15]) b3807) = true := by
  rw [baseline3807, Bool.true_or]

def b3808 : Bucket := ([3113, 319, 1040], [[7, 4, 4, 4, 4, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs3808 : b3808.2.all (fun w => decide (numericShortKey w = b3808.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3808 : (mixedCheck b3808 || distinguishes numericPairs b3808) = true := by
  rw [show mixedCheck b3808 = true from (numericMixedCheck_eq b3808).symm.trans (by decide +kernel : numericMixedCheck b3808 = true), Bool.true_or]

private theorem pass3808 : (mixedCheck b3808 || distinguishes numericPairs b3808 || distinguishes (singletonReturnSignature [10,15]) b3808) = true := by
  rw [baseline3808, Bool.true_or]

def b3809 : Bucket := ([3113, 324, 1043], [[6, 6, 5, 5, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs3809 : b3809.2.all (fun w => decide (numericShortKey w = b3809.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3809 : (mixedCheck b3809 || distinguishes numericPairs b3809) = true := by
  rw [show mixedCheck b3809 = true from (numericMixedCheck_eq b3809).symm.trans (by decide +kernel : numericMixedCheck b3809 = true), Bool.true_or]

private theorem pass3809 : (mixedCheck b3809 || distinguishes numericPairs b3809 || distinguishes (singletonReturnSignature [10,15]) b3809) = true := by
  rw [baseline3809, Bool.true_or]

def b3810 : Bucket := ([3113, 324, 1074], [[9, 8, 7, 5, 1, 1, 1, 1, 1, 1]])

private theorem hs3810 : b3810.2.all (fun w => decide (numericShortKey w = b3810.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3810 : (mixedCheck b3810 || distinguishes numericPairs b3810) = true := by
  rw [show mixedCheck b3810 = true from (numericMixedCheck_eq b3810).symm.trans (by decide +kernel : numericMixedCheck b3810 = true), Bool.true_or]

private theorem pass3810 : (mixedCheck b3810 || distinguishes numericPairs b3810 || distinguishes (singletonReturnSignature [10,15]) b3810) = true := by
  rw [baseline3810, Bool.true_or]

def b3811 : Bucket := ([3113, 337, 1062], [[7, 6, 6, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3811 : b3811.2.all (fun w => decide (numericShortKey w = b3811.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3811 : (mixedCheck b3811 || distinguishes numericPairs b3811) = true := by
  rw [show mixedCheck b3811 = true from (numericMixedCheck_eq b3811).symm.trans (by decide +kernel : numericMixedCheck b3811 = true), Bool.true_or]

private theorem pass3811 : (mixedCheck b3811 || distinguishes numericPairs b3811 || distinguishes (singletonReturnSignature [10,15]) b3811) = true := by
  rw [baseline3811, Bool.true_or]

def b3812 : Bucket := ([3113, 341, 1128], [[7, 7, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3812 : b3812.2.all (fun w => decide (numericShortKey w = b3812.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3812 : (mixedCheck b3812 || distinguishes numericPairs b3812) = true := by
  rw [show mixedCheck b3812 = true from (numericMixedCheck_eq b3812).symm.trans (by decide +kernel : numericMixedCheck b3812 = true), Bool.true_or]

private theorem pass3812 : (mixedCheck b3812 || distinguishes numericPairs b3812 || distinguishes (singletonReturnSignature [10,15]) b3812) = true := by
  rw [baseline3812, Bool.true_or]

def b3813 : Bucket := ([3114, 329, 1083], [[8, 6, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs3813 : b3813.2.all (fun w => decide (numericShortKey w = b3813.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3813 : (mixedCheck b3813 || distinguishes numericPairs b3813) = true := by
  rw [show mixedCheck b3813 = true from (numericMixedCheck_eq b3813).symm.trans (by decide +kernel : numericMixedCheck b3813 = true), Bool.true_or]

private theorem pass3813 : (mixedCheck b3813 || distinguishes numericPairs b3813 || distinguishes (singletonReturnSignature [10,15]) b3813) = true := by
  rw [baseline3813, Bool.true_or]

def b3814 : Bucket := ([3114, 330, 1096], [[7, 4, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3814 : b3814.2.all (fun w => decide (numericShortKey w = b3814.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3814 : (mixedCheck b3814 || distinguishes numericPairs b3814) = true := by
  rw [show mixedCheck b3814 = true from (numericMixedCheck_eq b3814).symm.trans (by decide +kernel : numericMixedCheck b3814 = true), Bool.true_or]

private theorem pass3814 : (mixedCheck b3814 || distinguishes numericPairs b3814 || distinguishes (singletonReturnSignature [10,15]) b3814) = true := by
  rw [baseline3814, Bool.true_or]

def b3815 : Bucket := ([3115, 305, 939], [[7, 6, 6, 4, 4, 3, 3, 2]])

private theorem hs3815 : b3815.2.all (fun w => decide (numericShortKey w = b3815.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3815 : (mixedCheck b3815 || distinguishes numericPairs b3815) = true := by
  rw [show mixedCheck b3815 = true from (numericMixedCheck_eq b3815).symm.trans (by decide +kernel : numericMixedCheck b3815 = true), Bool.true_or]

private theorem pass3815 : (mixedCheck b3815 || distinguishes numericPairs b3815 || distinguishes (singletonReturnSignature [10,15]) b3815) = true := by
  rw [baseline3815, Bool.true_or]

def b3816 : Bucket := ([3115, 354, 1219], [[11, 5, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3816 : b3816.2.all (fun w => decide (numericShortKey w = b3816.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3816 : (mixedCheck b3816 || distinguishes numericPairs b3816) = true := by
  rw [show mixedCheck b3816 = true from (numericMixedCheck_eq b3816).symm.trans (by decide +kernel : numericMixedCheck b3816 = true), Bool.true_or]

private theorem pass3816 : (mixedCheck b3816 || distinguishes numericPairs b3816 || distinguishes (singletonReturnSignature [10,15]) b3816) = true := by
  rw [baseline3816, Bool.true_or]

def b3817 : Bucket := ([3116, 350, 1164], [[10, 6, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3817 : b3817.2.all (fun w => decide (numericShortKey w = b3817.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3817 : (mixedCheck b3817 || distinguishes numericPairs b3817) = true := by
  rw [show mixedCheck b3817 = true from (numericMixedCheck_eq b3817).symm.trans (by decide +kernel : numericMixedCheck b3817 = true), Bool.true_or]

private theorem pass3817 : (mixedCheck b3817 || distinguishes numericPairs b3817 || distinguishes (singletonReturnSignature [10,15]) b3817) = true := by
  rw [baseline3817, Bool.true_or]

def b3818 : Bucket := ([3117, 312, 1017], [[7, 4, 4, 3, 3, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs3818 : b3818.2.all (fun w => decide (numericShortKey w = b3818.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3818 : (mixedCheck b3818 || distinguishes numericPairs b3818) = true := by
  rw [show mixedCheck b3818 = true from (numericMixedCheck_eq b3818).symm.trans (by decide +kernel : numericMixedCheck b3818 = true), Bool.true_or]

private theorem pass3818 : (mixedCheck b3818 || distinguishes numericPairs b3818 || distinguishes (singletonReturnSignature [10,15]) b3818) = true := by
  rw [baseline3818, Bool.true_or]

def b3819 : Bucket := ([3117, 313, 996], [[6, 6, 4, 3, 3, 3, 3, 2, 2, 2, 1]])

private theorem hs3819 : b3819.2.all (fun w => decide (numericShortKey w = b3819.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3819 : (mixedCheck b3819 || distinguishes numericPairs b3819) = true := by
  rw [show mixedCheck b3819 = true from (numericMixedCheck_eq b3819).symm.trans (by decide +kernel : numericMixedCheck b3819 = true), Bool.true_or]

private theorem pass3819 : (mixedCheck b3819 || distinguishes numericPairs b3819 || distinguishes (singletonReturnSignature [10,15]) b3819) = true := by
  rw [baseline3819, Bool.true_or]

def b3820 : Bucket := ([3117, 342, 1117], [[8, 8, 6, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3820 : b3820.2.all (fun w => decide (numericShortKey w = b3820.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3820 : (mixedCheck b3820 || distinguishes numericPairs b3820) = true := by
  rw [show mixedCheck b3820 = true from (numericMixedCheck_eq b3820).symm.trans (by decide +kernel : numericMixedCheck b3820 = true), Bool.true_or]

private theorem pass3820 : (mixedCheck b3820 || distinguishes numericPairs b3820 || distinguishes (singletonReturnSignature [10,15]) b3820) = true := by
  rw [baseline3820, Bool.true_or]

def b3821 : Bucket := ([3118, 298, 911], [[7, 6, 6, 5, 4, 4, 2, 1]])

private theorem hs3821 : b3821.2.all (fun w => decide (numericShortKey w = b3821.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3821 : (mixedCheck b3821 || distinguishes numericPairs b3821) = true := by
  rw [show mixedCheck b3821 = true from (numericMixedCheck_eq b3821).symm.trans (by decide +kernel : numericMixedCheck b3821 = true), Bool.true_or]

private theorem pass3821 : (mixedCheck b3821 || distinguishes numericPairs b3821 || distinguishes (singletonReturnSignature [10,15]) b3821) = true := by
  rw [baseline3821, Bool.true_or]

def b3822 : Bucket := ([3118, 315, 1031], [[8, 4, 4, 4, 4, 3, 3, 2, 2, 1]])

private theorem hs3822 : b3822.2.all (fun w => decide (numericShortKey w = b3822.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3822 : (mixedCheck b3822 || distinguishes numericPairs b3822) = true := by
  rw [show mixedCheck b3822 = true from (numericMixedCheck_eq b3822).symm.trans (by decide +kernel : numericMixedCheck b3822 = true), Bool.true_or]

private theorem pass3822 : (mixedCheck b3822 || distinguishes numericPairs b3822 || distinguishes (singletonReturnSignature [10,15]) b3822) = true := by
  rw [baseline3822, Bool.true_or]

def b3823 : Bucket := ([3118, 318, 1034], [[7, 6, 3, 3, 3, 3, 3, 2, 2, 2, 1]])

private theorem hs3823 : b3823.2.all (fun w => decide (numericShortKey w = b3823.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3823 : (mixedCheck b3823 || distinguishes numericPairs b3823) = true := by
  rw [show mixedCheck b3823 = true from (numericMixedCheck_eq b3823).symm.trans (by decide +kernel : numericMixedCheck b3823 = true), Bool.true_or]

private theorem pass3823 : (mixedCheck b3823 || distinguishes numericPairs b3823 || distinguishes (singletonReturnSignature [10,15]) b3823) = true := by
  rw [baseline3823, Bool.true_or]

def b3824 : Bucket := ([3118, 346, 1132], [[9, 7, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3824 : b3824.2.all (fun w => decide (numericShortKey w = b3824.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3824 : (mixedCheck b3824 || distinguishes numericPairs b3824) = true := by
  rw [show mixedCheck b3824 = true from (numericMixedCheck_eq b3824).symm.trans (by decide +kernel : numericMixedCheck b3824 = true), Bool.true_or]

private theorem pass3824 : (mixedCheck b3824 || distinguishes numericPairs b3824 || distinguishes (singletonReturnSignature [10,15]) b3824) = true := by
  rw [baseline3824, Bool.true_or]

def b3825 : Bucket := ([3119, 324, 1039], [[6, 6, 5, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3825 : b3825.2.all (fun w => decide (numericShortKey w = b3825.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3825 : (mixedCheck b3825 || distinguishes numericPairs b3825) = true := by
  rw [show mixedCheck b3825 = true from (numericMixedCheck_eq b3825).symm.trans (by decide +kernel : numericMixedCheck b3825 = true), Bool.true_or]

private theorem pass3825 : (mixedCheck b3825 || distinguishes numericPairs b3825 || distinguishes (singletonReturnSignature [10,15]) b3825) = true := by
  rw [baseline3825, Bool.true_or]

def b3826 : Bucket := ([3119, 329, 1061], [[6, 6, 6, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs3826 : b3826.2.all (fun w => decide (numericShortKey w = b3826.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3826 : (mixedCheck b3826 || distinguishes numericPairs b3826) = true := by
  rw [show mixedCheck b3826 = true from (numericMixedCheck_eq b3826).symm.trans (by decide +kernel : numericMixedCheck b3826 = true), Bool.true_or]

private theorem pass3826 : (mixedCheck b3826 || distinguishes numericPairs b3826 || distinguishes (singletonReturnSignature [10,15]) b3826) = true := by
  rw [baseline3826, Bool.true_or]

def b3827 : Bucket := ([3120, 301, 931], [[7, 7, 5, 5, 5, 3, 2, 1]])

private theorem hs3827 : b3827.2.all (fun w => decide (numericShortKey w = b3827.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3827 : (mixedCheck b3827 || distinguishes numericPairs b3827) = true := by
  rw [show mixedCheck b3827 = true from (numericMixedCheck_eq b3827).symm.trans (by decide +kernel : numericMixedCheck b3827 = true), Bool.true_or]

private theorem pass3827 : (mixedCheck b3827 || distinguishes numericPairs b3827 || distinguishes (singletonReturnSignature [10,15]) b3827) = true := by
  rw [baseline3827, Bool.true_or]

def b3828 : Bucket := ([3120, 306, 957], [[7, 7, 7, 6, 3, 2, 1, 1, 1]])

private theorem hs3828 : b3828.2.all (fun w => decide (numericShortKey w = b3828.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3828 : (mixedCheck b3828 || distinguishes numericPairs b3828) = true := by
  rw [show mixedCheck b3828 = true from (numericMixedCheck_eq b3828).symm.trans (by decide +kernel : numericMixedCheck b3828 = true), Bool.true_or]

private theorem pass3828 : (mixedCheck b3828 || distinguishes numericPairs b3828 || distinguishes (singletonReturnSignature [10,15]) b3828) = true := by
  rw [baseline3828, Bool.true_or]

def b3829 : Bucket := ([3120, 312, 1012], [[7, 4, 4, 4, 4, 3, 3, 2, 2, 1, 1]])

private theorem hs3829 : b3829.2.all (fun w => decide (numericShortKey w = b3829.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3829 : (mixedCheck b3829 || distinguishes numericPairs b3829) = true := by
  rw [show mixedCheck b3829 = true from (numericMixedCheck_eq b3829).symm.trans (by decide +kernel : numericMixedCheck b3829 = true), Bool.true_or]

private theorem pass3829 : (mixedCheck b3829 || distinguishes numericPairs b3829 || distinguishes (singletonReturnSignature [10,15]) b3829) = true := by
  rw [baseline3829, Bool.true_or]

def b3830 : Bucket := ([3120, 324, 1060], [[7, 7, 3, 3, 3, 3, 3, 2, 2, 1, 1]])

private theorem hs3830 : b3830.2.all (fun w => decide (numericShortKey w = b3830.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3830 : (mixedCheck b3830 || distinguishes numericPairs b3830) = true := by
  rw [show mixedCheck b3830 = true from (numericMixedCheck_eq b3830).symm.trans (by decide +kernel : numericMixedCheck b3830 = true), Bool.true_or]

private theorem pass3830 : (mixedCheck b3830 || distinguishes numericPairs b3830 || distinguishes (singletonReturnSignature [10,15]) b3830) = true := by
  rw [baseline3830, Bool.true_or]

def b3831 : Bucket := ([3120, 338, 1163], [[9, 4, 4, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs3831 : b3831.2.all (fun w => decide (numericShortKey w = b3831.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3831 : (mixedCheck b3831 || distinguishes numericPairs b3831) = true := by
  rw [show mixedCheck b3831 = true from (numericMixedCheck_eq b3831).symm.trans (by decide +kernel : numericMixedCheck b3831 = true), Bool.true_or]

private theorem pass3831 : (mixedCheck b3831 || distinguishes numericPairs b3831 || distinguishes (singletonReturnSignature [10,15]) b3831) = true := by
  rw [baseline3831, Bool.true_or]

def b3832 : Bucket := ([3121, 324, 1067], [[6, 5, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs3832 : b3832.2.all (fun w => decide (numericShortKey w = b3832.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3832 : (mixedCheck b3832 || distinguishes numericPairs b3832) = true := by
  rw [show mixedCheck b3832 = true from (numericMixedCheck_eq b3832).symm.trans (by decide +kernel : numericMixedCheck b3832 = true), Bool.true_or]

private theorem pass3832 : (mixedCheck b3832 || distinguishes numericPairs b3832 || distinguishes (singletonReturnSignature [10,15]) b3832) = true := by
  rw [baseline3832, Bool.true_or]

def b3833 : Bucket := ([3121, 335, 1090], [[7, 6, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3833 : b3833.2.all (fun w => decide (numericShortKey w = b3833.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3833 : (mixedCheck b3833 || distinguishes numericPairs b3833) = true := by
  rw [show mixedCheck b3833 = true from (numericMixedCheck_eq b3833).symm.trans (by decide +kernel : numericMixedCheck b3833 = true), Bool.true_or]

private theorem pass3833 : (mixedCheck b3833 || distinguishes numericPairs b3833 || distinguishes (singletonReturnSignature [10,15]) b3833) = true := by
  rw [baseline3833, Bool.true_or]

def b3834 : Bucket := ([3122, 307, 970], [[8, 5, 5, 5, 4, 3, 3, 2], [8, 8, 7, 5, 4, 1, 1, 1]])

private theorem hs3834 : b3834.2.all (fun w => decide (numericShortKey w = b3834.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3834 : (mixedCheck b3834 || distinguishes numericPairs b3834) = true := by
  rw [show mixedCheck b3834 = true from (numericMixedCheck_eq b3834).symm.trans (by decide +kernel : numericMixedCheck b3834 = true), Bool.true_or]

private theorem pass3834 : (mixedCheck b3834 || distinguishes numericPairs b3834 || distinguishes (singletonReturnSignature [10,15]) b3834) = true := by
  rw [baseline3834, Bool.true_or]

def b3835 : Bucket := ([3122, 332, 1056], [[7, 6, 6, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3835 : b3835.2.all (fun w => decide (numericShortKey w = b3835.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3835 : (mixedCheck b3835 || distinguishes numericPairs b3835) = true := by
  rw [show mixedCheck b3835 = true from (numericMixedCheck_eq b3835).symm.trans (by decide +kernel : numericMixedCheck b3835 = true), Bool.true_or]

private theorem pass3835 : (mixedCheck b3835 || distinguishes numericPairs b3835 || distinguishes (singletonReturnSignature [10,15]) b3835) = true := by
  rw [baseline3835, Bool.true_or]

def b3836 : Bucket := ([3122, 340, 1126], [[7, 7, 6, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3836 : b3836.2.all (fun w => decide (numericShortKey w = b3836.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3836 : (mixedCheck b3836 || distinguishes numericPairs b3836) = true := by
  rw [show mixedCheck b3836 = true from (numericMixedCheck_eq b3836).symm.trans (by decide +kernel : numericMixedCheck b3836 = true), Bool.true_or]

private theorem pass3836 : (mixedCheck b3836 || distinguishes numericPairs b3836 || distinguishes (singletonReturnSignature [10,15]) b3836) = true := by
  rw [baseline3836, Bool.true_or]

def b3837 : Bucket := ([3123, 318, 1025], [[6, 5, 4, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs3837 : b3837.2.all (fun w => decide (numericShortKey w = b3837.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3837 : (mixedCheck b3837 || distinguishes numericPairs b3837) = true := by
  rw [show mixedCheck b3837 = true from (numericMixedCheck_eq b3837).symm.trans (by decide +kernel : numericMixedCheck b3837 = true), Bool.true_or]

private theorem pass3837 : (mixedCheck b3837 || distinguishes numericPairs b3837 || distinguishes (singletonReturnSignature [10,15]) b3837) = true := by
  rw [baseline3837, Bool.true_or]

def b3838 : Bucket := ([3123, 326, 1051], [[6, 6, 6, 4, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs3838 : b3838.2.all (fun w => decide (numericShortKey w = b3838.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3838 : (mixedCheck b3838 || distinguishes numericPairs b3838) = true := by
  rw [show mixedCheck b3838 = true from (numericMixedCheck_eq b3838).symm.trans (by decide +kernel : numericMixedCheck b3838 = true), Bool.true_or]

private theorem pass3838 : (mixedCheck b3838 || distinguishes numericPairs b3838 || distinguishes (singletonReturnSignature [10,15]) b3838) = true := by
  rw [baseline3838, Bool.true_or]

def b3839 : Bucket := ([3124, 304, 938], [[7, 7, 6, 6, 3, 3, 2, 1]])

private theorem hs3839 : b3839.2.all (fun w => decide (numericShortKey w = b3839.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3839 : (mixedCheck b3839 || distinguishes numericPairs b3839) = true := by
  rw [show mixedCheck b3839 = true from (numericMixedCheck_eq b3839).symm.trans (by decide +kernel : numericMixedCheck b3839 = true), Bool.true_or]

private theorem pass3839 : (mixedCheck b3839 || distinguishes numericPairs b3839 || distinguishes (singletonReturnSignature [10,15]) b3839) = true := by
  rw [baseline3839, Bool.true_or]

def chunk29 : List Bucket := [b3712, b3713, b3714, b3715, b3716, b3717, b3718, b3719, b3720, b3721, b3722, b3723, b3724, b3725, b3726, b3727, b3728, b3729, b3730, b3731, b3732, b3733, b3734, b3735, b3736, b3737, b3738, b3739, b3740, b3741, b3742, b3743, b3744, b3745, b3746, b3747, b3748, b3749, b3750, b3751, b3752, b3753, b3754, b3755, b3756, b3757, b3758, b3759, b3760, b3761, b3762, b3763, b3764, b3765, b3766, b3767, b3768, b3769, b3770, b3771, b3772, b3773, b3774, b3775, b3776, b3777, b3778, b3779, b3780, b3781, b3782, b3783, b3784, b3785, b3786, b3787, b3788, b3789, b3790, b3791, b3792, b3793, b3794, b3795, b3796, b3797, b3798, b3799, b3800, b3801, b3802, b3803, b3804, b3805, b3806, b3807, b3808, b3809, b3810, b3811, b3812, b3813, b3814, b3815, b3816, b3817, b3818, b3819, b3820, b3821, b3822, b3823, b3824, b3825, b3826, b3827, b3828, b3829, b3830, b3831, b3832, b3833, b3834, b3835, b3836, b3837, b3838, b3839]

theorem chunk29_checks : chunk29.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnSignature [10,15]) g) = true := by
  simp only [chunk29, List.all_cons, List.all_nil, Bool.true_and, pass3712, pass3713, pass3714, pass3715, pass3716, pass3717, pass3718, pass3719, pass3720, pass3721, pass3722, pass3723, pass3724, pass3725, pass3726, pass3727, pass3728, pass3729, pass3730, pass3731, pass3732, pass3733, pass3734, pass3735, pass3736, pass3737, pass3738, pass3739, pass3740, pass3741, pass3742, pass3743, pass3744, pass3745, pass3746, pass3747, pass3748, pass3749, pass3750, pass3751, pass3752, pass3753, pass3754, pass3755, pass3756, pass3757, pass3758, pass3759, pass3760, pass3761, pass3762, pass3763, pass3764, pass3765, pass3766, pass3767, pass3768, pass3769, pass3770, pass3771, pass3772, pass3773, pass3774, pass3775, pass3776, pass3777, pass3778, pass3779, pass3780, pass3781, pass3782, pass3783, pass3784, pass3785, pass3786, pass3787, pass3788, pass3789, pass3790, pass3791, pass3792, pass3793, pass3794, pass3795, pass3796, pass3797, pass3798, pass3799, pass3800, pass3801, pass3802, pass3803, pass3804, pass3805, pass3806, pass3807, pass3808, pass3809, pass3810, pass3811, pass3812, pass3813, pass3814, pass3815, pass3816, pass3817, pass3818, pass3819, pass3820, pass3821, pass3822, pass3823, pass3824, pass3825, pass3826, pass3827, pass3828, pass3829, pass3830, pass3831, pass3832, pass3833, pass3834, pass3835, pass3836, pass3837, pass3838, pass3839]

theorem chunk29_keys : chunk29.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk29, List.all_cons, List.all_nil, Bool.true_and, hs3712, hs3713, hs3714, hs3715, hs3716, hs3717, hs3718, hs3719, hs3720, hs3721, hs3722, hs3723, hs3724, hs3725, hs3726, hs3727, hs3728, hs3729, hs3730, hs3731, hs3732, hs3733, hs3734, hs3735, hs3736, hs3737, hs3738, hs3739, hs3740, hs3741, hs3742, hs3743, hs3744, hs3745, hs3746, hs3747, hs3748, hs3749, hs3750, hs3751, hs3752, hs3753, hs3754, hs3755, hs3756, hs3757, hs3758, hs3759, hs3760, hs3761, hs3762, hs3763, hs3764, hs3765, hs3766, hs3767, hs3768, hs3769, hs3770, hs3771, hs3772, hs3773, hs3774, hs3775, hs3776, hs3777, hs3778, hs3779, hs3780, hs3781, hs3782, hs3783, hs3784, hs3785, hs3786, hs3787, hs3788, hs3789, hs3790, hs3791, hs3792, hs3793, hs3794, hs3795, hs3796, hs3797, hs3798, hs3799, hs3800, hs3801, hs3802, hs3803, hs3804, hs3805, hs3806, hs3807, hs3808, hs3809, hs3810, hs3811, hs3812, hs3813, hs3814, hs3815, hs3816, hs3817, hs3818, hs3819, hs3820, hs3821, hs3822, hs3823, hs3824, hs3825, hs3826, hs3827, hs3828, hs3829, hs3830, hs3831, hs3832, hs3833, hs3834, hs3835, hs3836, hs3837, hs3838, hs3839]

end AllDiagrams.NumericCompact35
