import ReturnFeature

import MemoKey

namespace AllDiagrams.NumericCompact35

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b640 : Bucket := ([1236, 255, 539], [[5, 5, 5, 5, 5, 4, 3, 3]])

private theorem hs640 : b640.2.all (fun w => decide (numericShortKey w = b640.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline640 : (mixedCheck b640 || distinguishes numericPairs b640) = true := by
  rw [show mixedCheck b640 = true from (numericMixedCheck_eq b640).symm.trans (by decide +kernel : numericMixedCheck b640 = true), Bool.true_or]

private theorem pass640 : (mixedCheck b640 || distinguishes numericPairs b640 || distinguishes (singletonReturnSignature [10,15]) b640) = true := by
  rw [baseline640, Bool.true_or]

def b641 : Bucket := ([1237, 271, 633], [[6, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs641 : b641.2.all (fun w => decide (numericShortKey w = b641.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline641 : (mixedCheck b641 || distinguishes numericPairs b641) = true := by
  rw [show mixedCheck b641 = true from (numericMixedCheck_eq b641).symm.trans (by decide +kernel : numericMixedCheck b641 = true), Bool.true_or]

private theorem pass641 : (mixedCheck b641 || distinguishes numericPairs b641 || distinguishes (singletonReturnSignature [10,15]) b641) = true := by
  rw [baseline641, Bool.true_or]

def b642 : Bucket := ([1238, 260, 580], [[4, 4, 3, 3, 3, 3, 3, 3, 3, 2, 2, 1, 1]])

private theorem hs642 : b642.2.all (fun w => decide (numericShortKey w = b642.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline642 : (mixedCheck b642 || distinguishes numericPairs b642) = true := by
  rw [show mixedCheck b642 = true from (numericMixedCheck_eq b642).symm.trans (by decide +kernel : numericMixedCheck b642 = true), Bool.true_or]

private theorem pass642 : (mixedCheck b642 || distinguishes numericPairs b642 || distinguishes (singletonReturnSignature [10,15]) b642) = true := by
  rw [baseline642, Bool.true_or]

def b643 : Bucket := ([1238, 269, 564], [[6, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs643 : b643.2.all (fun w => decide (numericShortKey w = b643.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline643 : (mixedCheck b643 || distinguishes numericPairs b643) = true := by
  rw [show mixedCheck b643 = true from (numericMixedCheck_eq b643).symm.trans (by decide +kernel : numericMixedCheck b643 = true), Bool.true_or]

private theorem pass643 : (mixedCheck b643 || distinguishes numericPairs b643 || distinguishes (singletonReturnSignature [10,15]) b643) = true := by
  rw [baseline643, Bool.true_or]

def b644 : Bucket := ([1238, 278, 632], [[4, 4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs644 : b644.2.all (fun w => decide (numericShortKey w = b644.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline644 : (mixedCheck b644 || distinguishes numericPairs b644) = true := by
  rw [show mixedCheck b644 = true from (numericMixedCheck_eq b644).symm.trans (by decide +kernel : numericMixedCheck b644 = true), Bool.true_or]

private theorem pass644 : (mixedCheck b644 || distinguishes numericPairs b644 || distinguishes (singletonReturnSignature [10,15]) b644) = true := by
  rw [baseline644, Bool.true_or]

def b645 : Bucket := ([1239, 280, 633], [[4, 4, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs645 : b645.2.all (fun w => decide (numericShortKey w = b645.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline645 : (mixedCheck b645 || distinguishes numericPairs b645) = true := by
  rw [show mixedCheck b645 = true from (numericMixedCheck_eq b645).symm.trans (by decide +kernel : numericMixedCheck b645 = true), Bool.true_or]

private theorem pass645 : (mixedCheck b645 || distinguishes numericPairs b645 || distinguishes (singletonReturnSignature [10,15]) b645) = true := by
  rw [baseline645, Bool.true_or]

def b646 : Bucket := ([1240, 325, 719], [[13, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs646 : b646.2.all (fun w => decide (numericShortKey w = b646.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline646 : (mixedCheck b646 || distinguishes numericPairs b646) = true := by
  rw [show mixedCheck b646 = true from (numericMixedCheck_eq b646).symm.trans (by decide +kernel : numericMixedCheck b646 = true), Bool.true_or]

private theorem pass646 : (mixedCheck b646 || distinguishes numericPairs b646 || distinguishes (singletonReturnSignature [10,15]) b646) = true := by
  rw [baseline646, Bool.true_or]

def b647 : Bucket := ([1241, 288, 617], [[4, 4, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs647 : b647.2.all (fun w => decide (numericShortKey w = b647.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline647 : (mixedCheck b647 || distinguishes numericPairs b647) = true := by
  rw [show mixedCheck b647 = true from (numericMixedCheck_eq b647).symm.trans (by decide +kernel : numericMixedCheck b647 = true), Bool.true_or]

private theorem pass647 : (mixedCheck b647 || distinguishes numericPairs b647 || distinguishes (singletonReturnSignature [10,15]) b647) = true := by
  rw [baseline647, Bool.true_or]

def b648 : Bucket := ([1241, 299, 647], [[10, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs648 : b648.2.all (fun w => decide (numericShortKey w = b648.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline648 : (mixedCheck b648 || distinguishes numericPairs b648) = true := by
  rw [show mixedCheck b648 = true from (numericMixedCheck_eq b648).symm.trans (by decide +kernel : numericMixedCheck b648 = true), Bool.true_or]

private theorem pass648 : (mixedCheck b648 || distinguishes numericPairs b648 || distinguishes (singletonReturnSignature [10,15]) b648) = true := by
  rw [baseline648, Bool.true_or]

def b649 : Bucket := ([1245, 264, 588], [[4, 4, 4, 3, 3, 3, 3, 3, 2, 2, 2, 2]])

private theorem hs649 : b649.2.all (fun w => decide (numericShortKey w = b649.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline649 : (mixedCheck b649 || distinguishes numericPairs b649) = true := by
  rw [show mixedCheck b649 = true from (numericMixedCheck_eq b649).symm.trans (by decide +kernel : numericMixedCheck b649 = true), Bool.true_or]

private theorem pass649 : (mixedCheck b649 || distinguishes numericPairs b649 || distinguishes (singletonReturnSignature [10,15]) b649) = true := by
  rw [baseline649, Bool.true_or]

def b650 : Bucket := ([1245, 279, 633], [[5, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs650 : b650.2.all (fun w => decide (numericShortKey w = b650.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline650 : (mixedCheck b650 || distinguishes numericPairs b650) = true := by
  rw [show mixedCheck b650 = true from (numericMixedCheck_eq b650).symm.trans (by decide +kernel : numericMixedCheck b650 = true), Bool.true_or]

private theorem pass650 : (mixedCheck b650 || distinguishes numericPairs b650 || distinguishes (singletonReturnSignature [10,15]) b650) = true := by
  rw [baseline650, Bool.true_or]

def b651 : Bucket := ([1245, 283, 621], [[4, 3, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs651 : b651.2.all (fun w => decide (numericShortKey w = b651.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline651 : (mixedCheck b651 || distinguishes numericPairs b651) = true := by
  rw [show mixedCheck b651 = true from (numericMixedCheck_eq b651).symm.trans (by decide +kernel : numericMixedCheck b651 = true), Bool.true_or]

private theorem pass651 : (mixedCheck b651 || distinguishes numericPairs b651 || distinguishes (singletonReturnSignature [10,15]) b651) = true := by
  rw [baseline651, Bool.true_or]

def b652 : Bucket := ([1245, 288, 661], [[4, 4, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs652 : b652.2.all (fun w => decide (numericShortKey w = b652.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline652 : (mixedCheck b652 || distinguishes numericPairs b652) = true := by
  rw [show mixedCheck b652 = true from (numericMixedCheck_eq b652).symm.trans (by decide +kernel : numericMixedCheck b652 = true), Bool.true_or]

private theorem pass652 : (mixedCheck b652 || distinguishes numericPairs b652 || distinguishes (singletonReturnSignature [10,15]) b652) = true := by
  rw [baseline652, Bool.true_or]

def b653 : Bucket := ([1245, 295, 639], [[4, 4, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs653 : b653.2.all (fun w => decide (numericShortKey w = b653.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline653 : (mixedCheck b653 || distinguishes numericPairs b653) = true := by
  rw [show mixedCheck b653 = true from (numericMixedCheck_eq b653).symm.trans (by decide +kernel : numericMixedCheck b653 = true), Bool.true_or]

private theorem pass653 : (mixedCheck b653 || distinguishes numericPairs b653 || distinguishes (singletonReturnSignature [10,15]) b653) = true := by
  rw [baseline653, Bool.true_or]

def b654 : Bucket := ([1246, 285, 605], [[5, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs654 : b654.2.all (fun w => decide (numericShortKey w = b654.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline654 : (mixedCheck b654 || distinguishes numericPairs b654) = true := by
  rw [show mixedCheck b654 = true from (numericMixedCheck_eq b654).symm.trans (by decide +kernel : numericMixedCheck b654 = true), Bool.true_or]

private theorem pass654 : (mixedCheck b654 || distinguishes numericPairs b654 || distinguishes (singletonReturnSignature [10,15]) b654) = true := by
  rw [baseline654, Bool.true_or]

def b655 : Bucket := ([1249, 279, 620], [[4, 3, 3, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs655 : b655.2.all (fun w => decide (numericShortKey w = b655.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline655 : (mixedCheck b655 || distinguishes numericPairs b655) = true := by
  rw [show mixedCheck b655 = true from (numericMixedCheck_eq b655).symm.trans (by decide +kernel : numericMixedCheck b655 = true), Bool.true_or]

private theorem pass655 : (mixedCheck b655 || distinguishes numericPairs b655 || distinguishes (singletonReturnSignature [10,15]) b655) = true := by
  rw [baseline655, Bool.true_or]

def b656 : Bucket := ([1250, 263, 586], [[4, 4, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 1]])

private theorem hs656 : b656.2.all (fun w => decide (numericShortKey w = b656.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline656 : (mixedCheck b656 || distinguishes numericPairs b656) = true := by
  rw [show mixedCheck b656 = true from (numericMixedCheck_eq b656).symm.trans (by decide +kernel : numericMixedCheck b656 = true), Bool.true_or]

private theorem pass656 : (mixedCheck b656 || distinguishes numericPairs b656 || distinguishes (singletonReturnSignature [10,15]) b656) = true := by
  rw [baseline656, Bool.true_or]

def b657 : Bucket := ([1250, 269, 633], [[7, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs657 : b657.2.all (fun w => decide (numericShortKey w = b657.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline657 : (mixedCheck b657 || distinguishes numericPairs b657) = true := by
  rw [show mixedCheck b657 = true from (numericMixedCheck_eq b657).symm.trans (by decide +kernel : numericMixedCheck b657 = true), Bool.true_or]

private theorem pass657 : (mixedCheck b657 || distinguishes numericPairs b657 || distinguishes (singletonReturnSignature [10,15]) b657) = true := by
  rw [baseline657, Bool.true_or]

def b658 : Bucket := ([1250, 286, 638], [[8, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs658 : b658.2.all (fun w => decide (numericShortKey w = b658.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline658 : (mixedCheck b658 || distinguishes numericPairs b658) = true := by
  rw [show mixedCheck b658 = true from (numericMixedCheck_eq b658).symm.trans (by decide +kernel : numericMixedCheck b658 = true), Bool.true_or]

private theorem pass658 : (mixedCheck b658 || distinguishes numericPairs b658 || distinguishes (singletonReturnSignature [10,15]) b658) = true := by
  rw [baseline658, Bool.true_or]

def b659 : Bucket := ([1250, 293, 626], [[4, 4, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs659 : b659.2.all (fun w => decide (numericShortKey w = b659.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline659 : (mixedCheck b659 || distinguishes numericPairs b659) = true := by
  rw [show mixedCheck b659 = true from (numericMixedCheck_eq b659).symm.trans (by decide +kernel : numericMixedCheck b659 = true), Bool.true_or]

private theorem pass659 : (mixedCheck b659 || distinguishes numericPairs b659 || distinguishes (singletonReturnSignature [10,15]) b659) = true := by
  rw [baseline659, Bool.true_or]

def b660 : Bucket := ([1251, 261, 588], [[4, 4, 4, 3, 3, 3, 3, 3, 3, 2, 2, 1]])

private theorem hs660 : b660.2.all (fun w => decide (numericShortKey w = b660.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline660 : (mixedCheck b660 || distinguishes numericPairs b660) = true := by
  rw [show mixedCheck b660 = true from (numericMixedCheck_eq b660).symm.trans (by decide +kernel : numericMixedCheck b660 = true), Bool.true_or]

private theorem pass660 : (mixedCheck b660 || distinguishes numericPairs b660 || distinguishes (singletonReturnSignature [10,15]) b660) = true := by
  rw [baseline660, Bool.true_or]

def b661 : Bucket := ([1251, 285, 645], [[8, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs661 : b661.2.all (fun w => decide (numericShortKey w = b661.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline661 : (mixedCheck b661 || distinguishes numericPairs b661) = true := by
  rw [show mixedCheck b661 = true from (numericMixedCheck_eq b661).symm.trans (by decide +kernel : numericMixedCheck b661 = true), Bool.true_or]

private theorem pass661 : (mixedCheck b661 || distinguishes numericPairs b661 || distinguishes (singletonReturnSignature [10,15]) b661) = true := by
  rw [baseline661, Bool.true_or]

def b662 : Bucket := ([1252, 239, 500], [[6, 5, 5, 5, 5, 5, 4]])

private theorem hs662 : b662.2.all (fun w => decide (numericShortKey w = b662.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline662 : (mixedCheck b662 || distinguishes numericPairs b662) = true := by
  rw [show mixedCheck b662 = true from (numericMixedCheck_eq b662).symm.trans (by decide +kernel : numericMixedCheck b662 = true), Bool.true_or]

private theorem pass662 : (mixedCheck b662 || distinguishes numericPairs b662 || distinguishes (singletonReturnSignature [10,15]) b662) = true := by
  rw [baseline662, Bool.true_or]

def b663 : Bucket := ([1252, 278, 628], [[4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs663 : b663.2.all (fun w => decide (numericShortKey w = b663.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline663 : (mixedCheck b663 || distinguishes numericPairs b663) = true := by
  rw [show mixedCheck b663 = true from (numericMixedCheck_eq b663).symm.trans (by decide +kernel : numericMixedCheck b663 = true), Bool.true_or]

private theorem pass663 : (mixedCheck b663 || distinguishes numericPairs b663 || distinguishes (singletonReturnSignature [10,15]) b663) = true := by
  rw [baseline663, Bool.true_or]

def b664 : Bucket := ([1252, 303, 625], [[7, 7, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs664 : b664.2.all (fun w => decide (numericShortKey w = b664.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline664 : (mixedCheck b664 || distinguishes numericPairs b664) = true := by
  rw [show mixedCheck b664 = true from (numericMixedCheck_eq b664).symm.trans (by decide +kernel : numericMixedCheck b664 = true), Bool.true_or]

private theorem pass664 : (mixedCheck b664 || distinguishes numericPairs b664 || distinguishes (singletonReturnSignature [10,15]) b664) = true := by
  rw [baseline664, Bool.true_or]

def b665 : Bucket := ([1254, 255, 579], [[5, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1, 1, 1]])

private theorem hs665 : b665.2.all (fun w => decide (numericShortKey w = b665.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline665 : (mixedCheck b665 || distinguishes numericPairs b665) = true := by
  rw [show mixedCheck b665 = true from (numericMixedCheck_eq b665).symm.trans (by decide +kernel : numericMixedCheck b665 = true), Bool.true_or]

private theorem pass665 : (mixedCheck b665 || distinguishes numericPairs b665 || distinguishes (singletonReturnSignature [10,15]) b665) = true := by
  rw [baseline665, Bool.true_or]

def b666 : Bucket := ([1254, 266, 595], [[4, 4, 4, 4, 4, 4, 4, 2, 2, 1, 1, 1]])

private theorem hs666 : b666.2.all (fun w => decide (numericShortKey w = b666.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline666 : (mixedCheck b666 || distinguishes numericPairs b666) = true := by
  rw [show mixedCheck b666 = true from (numericMixedCheck_eq b666).symm.trans (by decide +kernel : numericMixedCheck b666 = true), Bool.true_or]

private theorem pass666 : (mixedCheck b666 || distinguishes numericPairs b666 || distinguishes (singletonReturnSignature [10,15]) b666) = true := by
  rw [baseline666, Bool.true_or]

def b667 : Bucket := ([1255, 281, 630], [[4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs667 : b667.2.all (fun w => decide (numericShortKey w = b667.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline667 : (mixedCheck b667 || distinguishes numericPairs b667) = true := by
  rw [show mixedCheck b667 = true from (numericMixedCheck_eq b667).symm.trans (by decide +kernel : numericMixedCheck b667 = true), Bool.true_or]

private theorem pass667 : (mixedCheck b667 || distinguishes numericPairs b667 || distinguishes (singletonReturnSignature [10,15]) b667) = true := by
  rw [baseline667, Bool.true_or]

def b668 : Bucket := ([1255, 285, 667], [[4, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs668 : b668.2.all (fun w => decide (numericShortKey w = b668.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline668 : (mixedCheck b668 || distinguishes numericPairs b668) = true := by
  rw [show mixedCheck b668 = true from (numericMixedCheck_eq b668).symm.trans (by decide +kernel : numericMixedCheck b668 = true), Bool.true_or]

private theorem pass668 : (mixedCheck b668 || distinguishes numericPairs b668 || distinguishes (singletonReturnSignature [10,15]) b668) = true := by
  rw [baseline668, Bool.true_or]

def b669 : Bucket := ([1255, 295, 620], [[7, 6, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs669 : b669.2.all (fun w => decide (numericShortKey w = b669.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline669 : (mixedCheck b669 || distinguishes numericPairs b669) = true := by
  rw [show mixedCheck b669 = true from (numericMixedCheck_eq b669).symm.trans (by decide +kernel : numericMixedCheck b669 = true), Bool.true_or]

private theorem pass669 : (mixedCheck b669 || distinguishes numericPairs b669 || distinguishes (singletonReturnSignature [10,15]) b669) = true := by
  rw [baseline669, Bool.true_or]

def b670 : Bucket := ([1262, 281, 649], [[7, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs670 : b670.2.all (fun w => decide (numericShortKey w = b670.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline670 : (mixedCheck b670 || distinguishes numericPairs b670) = true := by
  rw [show mixedCheck b670 = true from (numericMixedCheck_eq b670).symm.trans (by decide +kernel : numericMixedCheck b670 = true), Bool.true_or]

private theorem pass670 : (mixedCheck b670 || distinguishes numericPairs b670 || distinguishes (singletonReturnSignature [10,15]) b670) = true := by
  rw [baseline670, Bool.true_or]

def b671 : Bucket := ([1264, 278, 630], [[4, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs671 : b671.2.all (fun w => decide (numericShortKey w = b671.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline671 : (mixedCheck b671 || distinguishes numericPairs b671) = true := by
  rw [show mixedCheck b671 = true from (numericMixedCheck_eq b671).symm.trans (by decide +kernel : numericMixedCheck b671 = true), Bool.true_or]

private theorem pass671 : (mixedCheck b671 || distinguishes numericPairs b671 || distinguishes (singletonReturnSignature [10,15]) b671) = true := by
  rw [baseline671, Bool.true_or]

def b672 : Bucket := ([1265, 281, 608], [[5, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs672 : b672.2.all (fun w => decide (numericShortKey w = b672.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline672 : (mixedCheck b672 || distinguishes numericPairs b672) = true := by
  rw [show mixedCheck b672 = true from (numericMixedCheck_eq b672).symm.trans (by decide +kernel : numericMixedCheck b672 = true), Bool.true_or]

private theorem pass672 : (mixedCheck b672 || distinguishes numericPairs b672 || distinguishes (singletonReturnSignature [10,15]) b672) = true := by
  rw [baseline672, Bool.true_or]

def b673 : Bucket := ([1265, 288, 673], [[4, 4, 4, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs673 : b673.2.all (fun w => decide (numericShortKey w = b673.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline673 : (mixedCheck b673 || distinguishes numericPairs b673) = true := by
  rw [show mixedCheck b673 = true from (numericMixedCheck_eq b673).symm.trans (by decide +kernel : numericMixedCheck b673 = true), Bool.true_or]

private theorem pass673 : (mixedCheck b673 || distinguishes numericPairs b673 || distinguishes (singletonReturnSignature [10,15]) b673) = true := by
  rw [baseline673, Bool.true_or]

def b674 : Bucket := ([1265, 299, 645], [[9, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs674 : b674.2.all (fun w => decide (numericShortKey w = b674.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline674 : (mixedCheck b674 || distinguishes numericPairs b674) = true := by
  rw [show mixedCheck b674 = true from (numericMixedCheck_eq b674).symm.trans (by decide +kernel : numericMixedCheck b674 = true), Bool.true_or]

private theorem pass674 : (mixedCheck b674 || distinguishes numericPairs b674 || distinguishes (singletonReturnSignature [10,15]) b674) = true := by
  rw [baseline674, Bool.true_or]

def b675 : Bucket := ([1266, 271, 609], [[4, 4, 4, 4, 4, 4, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs675 : b675.2.all (fun w => decide (numericShortKey w = b675.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline675 : (mixedCheck b675 || distinguishes numericPairs b675) = true := by
  rw [show mixedCheck b675 = true from (numericMixedCheck_eq b675).symm.trans (by decide +kernel : numericMixedCheck b675 = true), Bool.true_or]

private theorem pass675 : (mixedCheck b675 || distinguishes numericPairs b675 || distinguishes (singletonReturnSignature [10,15]) b675) = true := by
  rw [baseline675, Bool.true_or]

def b676 : Bucket := ([1267, 281, 653], [[6, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs676 : b676.2.all (fun w => decide (numericShortKey w = b676.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline676 : (mixedCheck b676 || distinguishes numericPairs b676) = true := by
  rw [show mixedCheck b676 = true from (numericMixedCheck_eq b676).symm.trans (by decide +kernel : numericMixedCheck b676 = true), Bool.true_or]

private theorem pass676 : (mixedCheck b676 || distinguishes numericPairs b676 || distinguishes (singletonReturnSignature [10,15]) b676) = true := by
  rw [baseline676, Bool.true_or]

def b677 : Bucket := ([1268, 302, 642], [[7, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs677 : b677.2.all (fun w => decide (numericShortKey w = b677.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline677 : (mixedCheck b677 || distinguishes numericPairs b677) = true := by
  rw [show mixedCheck b677 = true from (numericMixedCheck_eq b677).symm.trans (by decide +kernel : numericMixedCheck b677 = true), Bool.true_or]

private theorem pass677 : (mixedCheck b677 || distinguishes numericPairs b677 || distinguishes (singletonReturnSignature [10,15]) b677) = true := by
  rw [baseline677, Bool.true_or]

def b678 : Bucket := ([1270, 330, 739], [[14, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs678 : b678.2.all (fun w => decide (numericShortKey w = b678.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline678 : (mixedCheck b678 || distinguishes numericPairs b678) = true := by
  rw [show mixedCheck b678 = true from (numericMixedCheck_eq b678).symm.trans (by decide +kernel : numericMixedCheck b678 = true), Bool.true_or]

private theorem pass678 : (mixedCheck b678 || distinguishes numericPairs b678 || distinguishes (singletonReturnSignature [10,15]) b678) = true := by
  rw [baseline678, Bool.true_or]

def b679 : Bucket := ([1273, 279, 622], [[6, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs679 : b679.2.all (fun w => decide (numericShortKey w = b679.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline679 : (mixedCheck b679 || distinguishes numericPairs b679) = true := by
  rw [show mixedCheck b679 = true from (numericMixedCheck_eq b679).symm.trans (by decide +kernel : numericMixedCheck b679 = true), Bool.true_or]

private theorem pass679 : (mixedCheck b679 || distinguishes numericPairs b679 || distinguishes (singletonReturnSignature [10,15]) b679) = true := by
  rw [baseline679, Bool.true_or]

def b680 : Bucket := ([1273, 295, 638], [[7, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs680 : b680.2.all (fun w => decide (numericShortKey w = b680.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline680 : (mixedCheck b680 || distinguishes numericPairs b680) = true := by
  rw [show mixedCheck b680 = true from (numericMixedCheck_eq b680).symm.trans (by decide +kernel : numericMixedCheck b680 = true), Bool.true_or]

private theorem pass680 : (mixedCheck b680 || distinguishes numericPairs b680 || distinguishes (singletonReturnSignature [10,15]) b680) = true := by
  rw [baseline680, Bool.true_or]

def b681 : Bucket := ([1274, 273, 605], [[4, 4, 4, 4, 4, 3, 2, 2, 2, 2, 2, 2], [4, 4, 4, 4, 4, 4, 2, 2, 2, 2, 2, 1]])

private theorem hs681 : b681.2.all (fun w => decide (numericShortKey w = b681.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass681 : (mixedCheck b681 || distinguishes numericPairs b681 || distinguishes (singletonReturnSignature [10,15]) b681) = true := by
  have hleft : (singletonReturnSignature [10,15]) [4, 4, 4, 4, 4, 3, 2, 2, 2, 2, 2, 2] = 1 := by decide +kernel
  have hright : (singletonReturnSignature [10,15]) [4, 4, 4, 4, 4, 4, 2, 2, 2, 2, 2, 1] = 0 := by decide +kernel
  have different : (singletonReturnSignature [10,15]) [4, 4, 4, 4, 4, 3, 2, 2, 2, 2, 2, 2] ≠ (singletonReturnSignature [10,15]) [4, 4, 4, 4, 4, 4, 2, 2, 2, 2, 2, 1] := by rw [hleft, hright]; decide
  have pass : distinguishes (singletonReturnSignature [10,15]) b681 = true :=
    distinguishes_of_doubleton (a := [4, 4, 4, 4, 4, 3, 2, 2, 2, 2, 2, 2]) (b := [4, 4, 4, 4, 4, 4, 2, 2, 2, 2, 2, 1]) rfl different
  rw [pass, Bool.or_true]

def b682 : Bucket := ([1274, 277, 583], [[5, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs682 : b682.2.all (fun w => decide (numericShortKey w = b682.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline682 : (mixedCheck b682 || distinguishes numericPairs b682) = true := by
  rw [show mixedCheck b682 = true from (numericMixedCheck_eq b682).symm.trans (by decide +kernel : numericMixedCheck b682 = true), Bool.true_or]

private theorem pass682 : (mixedCheck b682 || distinguishes numericPairs b682 || distinguishes (singletonReturnSignature [10,15]) b682) = true := by
  rw [baseline682, Bool.true_or]

def b683 : Bucket := ([1274, 282, 636], [[4, 3, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs683 : b683.2.all (fun w => decide (numericShortKey w = b683.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline683 : (mixedCheck b683 || distinguishes numericPairs b683) = true := by
  rw [show mixedCheck b683 = true from (numericMixedCheck_eq b683).symm.trans (by decide +kernel : numericMixedCheck b683 = true), Bool.true_or]

private theorem pass683 : (mixedCheck b683 || distinguishes numericPairs b683 || distinguishes (singletonReturnSignature [10,15]) b683) = true := by
  rw [baseline683, Bool.true_or]

def b684 : Bucket := ([1279, 277, 651], [[5, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs684 : b684.2.all (fun w => decide (numericShortKey w = b684.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline684 : (mixedCheck b684 || distinguishes numericPairs b684) = true := by
  rw [show mixedCheck b684 = true from (numericMixedCheck_eq b684).symm.trans (by decide +kernel : numericMixedCheck b684 = true), Bool.true_or]

private theorem pass684 : (mixedCheck b684 || distinguishes numericPairs b684 || distinguishes (singletonReturnSignature [10,15]) b684) = true := by
  rw [baseline684, Bool.true_or]

def b685 : Bucket := ([1280, 267, 612], [[4, 4, 4, 4, 4, 3, 3, 3, 3, 1, 1, 1]])

private theorem hs685 : b685.2.all (fun w => decide (numericShortKey w = b685.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline685 : (mixedCheck b685 || distinguishes numericPairs b685) = true := by
  rw [show mixedCheck b685 = true from (numericMixedCheck_eq b685).symm.trans (by decide +kernel : numericMixedCheck b685 = true), Bool.true_or]

private theorem pass685 : (mixedCheck b685 || distinguishes numericPairs b685 || distinguishes (singletonReturnSignature [10,15]) b685) = true := by
  rw [baseline685, Bool.true_or]

def b686 : Bucket := ([1280, 288, 626], [[4, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs686 : b686.2.all (fun w => decide (numericShortKey w = b686.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline686 : (mixedCheck b686 || distinguishes numericPairs b686) = true := by
  rw [show mixedCheck b686 = true from (numericMixedCheck_eq b686).symm.trans (by decide +kernel : numericMixedCheck b686 = true), Bool.true_or]

private theorem pass686 : (mixedCheck b686 || distinguishes numericPairs b686 || distinguishes (singletonReturnSignature [10,15]) b686) = true := by
  rw [baseline686, Bool.true_or]

def b687 : Bucket := ([1281, 286, 644], [[4, 4, 4, 4, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs687 : b687.2.all (fun w => decide (numericShortKey w = b687.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline687 : (mixedCheck b687 || distinguishes numericPairs b687) = true := by
  rw [show mixedCheck b687 = true from (numericMixedCheck_eq b687).symm.trans (by decide +kernel : numericMixedCheck b687 = true), Bool.true_or]

private theorem pass687 : (mixedCheck b687 || distinguishes numericPairs b687 || distinguishes (singletonReturnSignature [10,15]) b687) = true := by
  rw [baseline687, Bool.true_or]

def b688 : Bucket := ([1283, 287, 642], [[6, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs688 : b688.2.all (fun w => decide (numericShortKey w = b688.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline688 : (mixedCheck b688 || distinguishes numericPairs b688) = true := by
  rw [show mixedCheck b688 = true from (numericMixedCheck_eq b688).symm.trans (by decide +kernel : numericMixedCheck b688 = true), Bool.true_or]

private theorem pass688 : (mixedCheck b688 || distinguishes numericPairs b688 || distinguishes (singletonReturnSignature [10,15]) b688) = true := by
  rw [baseline688, Bool.true_or]

def b689 : Bucket := ([1285, 272, 612], [[4, 4, 4, 4, 3, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs689 : b689.2.all (fun w => decide (numericShortKey w = b689.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline689 : (mixedCheck b689 || distinguishes numericPairs b689) = true := by
  rw [show mixedCheck b689 = true from (numericMixedCheck_eq b689).symm.trans (by decide +kernel : numericMixedCheck b689 = true), Bool.true_or]

private theorem pass689 : (mixedCheck b689 || distinguishes numericPairs b689 || distinguishes (singletonReturnSignature [10,15]) b689) = true := by
  rw [baseline689, Bool.true_or]

def b690 : Bucket := ([1285, 310, 669], [[11, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs690 : b690.2.all (fun w => decide (numericShortKey w = b690.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline690 : (mixedCheck b690 || distinguishes numericPairs b690) = true := by
  rw [show mixedCheck b690 = true from (numericMixedCheck_eq b690).symm.trans (by decide +kernel : numericMixedCheck b690 = true), Bool.true_or]

private theorem pass690 : (mixedCheck b690 || distinguishes numericPairs b690 || distinguishes (singletonReturnSignature [10,15]) b690) = true := by
  rw [baseline690, Bool.true_or]

def b691 : Bucket := ([1287, 282, 627], [[6, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs691 : b691.2.all (fun w => decide (numericShortKey w = b691.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline691 : (mixedCheck b691 || distinguishes numericPairs b691) = true := by
  rw [show mixedCheck b691 = true from (numericMixedCheck_eq b691).symm.trans (by decide +kernel : numericMixedCheck b691 = true), Bool.true_or]

private theorem pass691 : (mixedCheck b691 || distinguishes numericPairs b691 || distinguishes (singletonReturnSignature [10,15]) b691) = true := by
  rw [baseline691, Bool.true_or]

def b692 : Bucket := ([1288, 333, 751], [[15, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs692 : b692.2.all (fun w => decide (numericShortKey w = b692.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline692 : (mixedCheck b692 || distinguishes numericPairs b692) = true := by
  rw [show mixedCheck b692 = true from (numericMixedCheck_eq b692).symm.trans (by decide +kernel : numericMixedCheck b692 = true), Bool.true_or]

private theorem pass692 : (mixedCheck b692 || distinguishes numericPairs b692 || distinguishes (singletonReturnSignature [10,15]) b692) = true := by
  rw [baseline692, Bool.true_or]

def b693 : Bucket := ([1294, 283, 660], [[5, 4, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs693 : b693.2.all (fun w => decide (numericShortKey w = b693.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline693 : (mixedCheck b693 || distinguishes numericPairs b693) = true := by
  rw [show mixedCheck b693 = true from (numericMixedCheck_eq b693).symm.trans (by decide +kernel : numericMixedCheck b693 = true), Bool.true_or]

private theorem pass693 : (mixedCheck b693 || distinguishes numericPairs b693 || distinguishes (singletonReturnSignature [10,15]) b693) = true := by
  rw [baseline693, Bool.true_or]

def b694 : Bucket := ([1294, 334, 755], [[16, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs694 : b694.2.all (fun w => decide (numericShortKey w = b694.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline694 : (mixedCheck b694 || distinguishes numericPairs b694) = true := by
  rw [show mixedCheck b694 = true from (numericMixedCheck_eq b694).symm.trans (by decide +kernel : numericMixedCheck b694 = true), Bool.true_or]

private theorem pass694 : (mixedCheck b694 || distinguishes numericPairs b694 || distinguishes (singletonReturnSignature [10,15]) b694) = true := by
  rw [baseline694, Bool.true_or]

def b695 : Bucket := ([1295, 275, 634], [[4, 4, 4, 4, 4, 4, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs695 : b695.2.all (fun w => decide (numericShortKey w = b695.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline695 : (mixedCheck b695 || distinguishes numericPairs b695) = true := by
  rw [show mixedCheck b695 = true from (numericMixedCheck_eq b695).symm.trans (by decide +kernel : numericMixedCheck b695 = true), Bool.true_or]

private theorem pass695 : (mixedCheck b695 || distinguishes numericPairs b695 || distinguishes (singletonReturnSignature [10,15]) b695) = true := by
  rw [baseline695, Bool.true_or]

def b696 : Bucket := ([1296, 276, 654], [[8, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs696 : b696.2.all (fun w => decide (numericShortKey w = b696.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline696 : (mixedCheck b696 || distinguishes numericPairs b696) = true := by
  rw [show mixedCheck b696 = true from (numericMixedCheck_eq b696).symm.trans (by decide +kernel : numericMixedCheck b696 = true), Bool.true_or]

private theorem pass696 : (mixedCheck b696 || distinguishes numericPairs b696 || distinguishes (singletonReturnSignature [10,15]) b696) = true := by
  rw [baseline696, Bool.true_or]

def b697 : Bucket := ([1296, 279, 603], [[5, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs697 : b697.2.all (fun w => decide (numericShortKey w = b697.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline697 : (mixedCheck b697 || distinguishes numericPairs b697) = true := by
  rw [show mixedCheck b697 = true from (numericMixedCheck_eq b697).symm.trans (by decide +kernel : numericMixedCheck b697 = true), Bool.true_or]

private theorem pass697 : (mixedCheck b697 || distinguishes numericPairs b697 || distinguishes (singletonReturnSignature [10,15]) b697) = true := by
  rw [baseline697, Bool.true_or]

def b698 : Bucket := ([1296, 285, 624], [[7, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs698 : b698.2.all (fun w => decide (numericShortKey w = b698.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline698 : (mixedCheck b698 || distinguishes numericPairs b698) = true := by
  rw [show mixedCheck b698 = true from (numericMixedCheck_eq b698).symm.trans (by decide +kernel : numericMixedCheck b698 = true), Bool.true_or]

private theorem pass698 : (mixedCheck b698 || distinguishes numericPairs b698 || distinguishes (singletonReturnSignature [10,15]) b698) = true := by
  rw [baseline698, Bool.true_or]

def b699 : Bucket := ([1296, 285, 690], [[5, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs699 : b699.2.all (fun w => decide (numericShortKey w = b699.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline699 : (mixedCheck b699 || distinguishes numericPairs b699) = true := by
  rw [show mixedCheck b699 = true from (numericMixedCheck_eq b699).symm.trans (by decide +kernel : numericMixedCheck b699 = true), Bool.true_or]

private theorem pass699 : (mixedCheck b699 || distinguishes numericPairs b699 || distinguishes (singletonReturnSignature [10,15]) b699) = true := by
  rw [baseline699, Bool.true_or]

def b700 : Bucket := ([1296, 291, 690], [[5, 5, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs700 : b700.2.all (fun w => decide (numericShortKey w = b700.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline700 : (mixedCheck b700 || distinguishes numericPairs b700) = true := by
  rw [show mixedCheck b700 = true from (numericMixedCheck_eq b700).symm.trans (by decide +kernel : numericMixedCheck b700 = true), Bool.true_or]

private theorem pass700 : (mixedCheck b700 || distinguishes numericPairs b700 || distinguishes (singletonReturnSignature [10,15]) b700) = true := by
  rw [baseline700, Bool.true_or]

def b701 : Bucket := ([1296, 315, 665], [[7, 7, 7, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs701 : b701.2.all (fun w => decide (numericShortKey w = b701.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline701 : (mixedCheck b701 || distinguishes numericPairs b701) = true := by
  rw [show mixedCheck b701 = true from (numericMixedCheck_eq b701).symm.trans (by decide +kernel : numericMixedCheck b701 = true), Bool.true_or]

private theorem pass701 : (mixedCheck b701 || distinguishes numericPairs b701 || distinguishes (singletonReturnSignature [10,15]) b701) = true := by
  rw [baseline701, Bool.true_or]

def b702 : Bucket := ([1297, 279, 667], [[6, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs702 : b702.2.all (fun w => decide (numericShortKey w = b702.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline702 : (mixedCheck b702 || distinguishes numericPairs b702) = true := by
  rw [show mixedCheck b702 = true from (numericMixedCheck_eq b702).symm.trans (by decide +kernel : numericMixedCheck b702 = true), Bool.true_or]

private theorem pass702 : (mixedCheck b702 || distinguishes numericPairs b702 || distinguishes (singletonReturnSignature [10,15]) b702) = true := by
  rw [baseline702, Bool.true_or]

def b703 : Bucket := ([1298, 268, 626], [[5, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs703 : b703.2.all (fun w => decide (numericShortKey w = b703.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline703 : (mixedCheck b703 || distinguishes numericPairs b703) = true := by
  rw [show mixedCheck b703 = true from (numericMixedCheck_eq b703).symm.trans (by decide +kernel : numericMixedCheck b703 = true), Bool.true_or]

private theorem pass703 : (mixedCheck b703 || distinguishes numericPairs b703 || distinguishes (singletonReturnSignature [10,15]) b703) = true := by
  rw [baseline703, Bool.true_or]

def b704 : Bucket := ([1301, 270, 631], [[4, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs704 : b704.2.all (fun w => decide (numericShortKey w = b704.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline704 : (mixedCheck b704 || distinguishes numericPairs b704) = true := by
  rw [show mixedCheck b704 = true from (numericMixedCheck_eq b704).symm.trans (by decide +kernel : numericMixedCheck b704 = true), Bool.true_or]

private theorem pass704 : (mixedCheck b704 || distinguishes numericPairs b704 || distinguishes (singletonReturnSignature [10,15]) b704) = true := by
  rw [baseline704, Bool.true_or]

def b705 : Bucket := ([1302, 264, 602], [[5, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2]])

private theorem hs705 : b705.2.all (fun w => decide (numericShortKey w = b705.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline705 : (mixedCheck b705 || distinguishes numericPairs b705) = true := by
  rw [show mixedCheck b705 = true from (numericMixedCheck_eq b705).symm.trans (by decide +kernel : numericMixedCheck b705 = true), Bool.true_or]

private theorem pass705 : (mixedCheck b705 || distinguishes numericPairs b705 || distinguishes (singletonReturnSignature [10,15]) b705) = true := by
  rw [baseline705, Bool.true_or]

def b706 : Bucket := ([1302, 270, 621], [[4, 4, 4, 4, 4, 4, 3, 3, 2, 1, 1, 1]])

private theorem hs706 : b706.2.all (fun w => decide (numericShortKey w = b706.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline706 : (mixedCheck b706 || distinguishes numericPairs b706) = true := by
  rw [show mixedCheck b706 = true from (numericMixedCheck_eq b706).symm.trans (by decide +kernel : numericMixedCheck b706 = true), Bool.true_or]

private theorem pass706 : (mixedCheck b706 || distinguishes numericPairs b706 || distinguishes (singletonReturnSignature [10,15]) b706) = true := by
  rw [baseline706, Bool.true_or]

def b707 : Bucket := ([1303, 293, 650], [[6, 6, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs707 : b707.2.all (fun w => decide (numericShortKey w = b707.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline707 : (mixedCheck b707 || distinguishes numericPairs b707) = true := by
  rw [show mixedCheck b707 = true from (numericMixedCheck_eq b707).symm.trans (by decide +kernel : numericMixedCheck b707 = true), Bool.true_or]

private theorem pass707 : (mixedCheck b707 || distinguishes numericPairs b707 || distinguishes (singletonReturnSignature [10,15]) b707) = true := by
  rw [baseline707, Bool.true_or]

def b708 : Bucket := ([1305, 261, 604], [[5, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs708 : b708.2.all (fun w => decide (numericShortKey w = b708.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline708 : (mixedCheck b708 || distinguishes numericPairs b708) = true := by
  rw [show mixedCheck b708 = true from (numericMixedCheck_eq b708).symm.trans (by decide +kernel : numericMixedCheck b708 = true), Bool.true_or]

private theorem pass708 : (mixedCheck b708 || distinguishes numericPairs b708 || distinguishes (singletonReturnSignature [10,15]) b708) = true := by
  rw [baseline708, Bool.true_or]

def b709 : Bucket := ([1305, 261, 610], [[5, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs709 : b709.2.all (fun w => decide (numericShortKey w = b709.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline709 : (mixedCheck b709 || distinguishes numericPairs b709) = true := by
  rw [show mixedCheck b709 = true from (numericMixedCheck_eq b709).symm.trans (by decide +kernel : numericMixedCheck b709 = true), Bool.true_or]

private theorem pass709 : (mixedCheck b709 || distinguishes numericPairs b709 || distinguishes (singletonReturnSignature [10,15]) b709) = true := by
  rw [baseline709, Bool.true_or]

def b710 : Bucket := ([1305, 281, 599], [[6, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs710 : b710.2.all (fun w => decide (numericShortKey w = b710.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline710 : (mixedCheck b710 || distinguishes numericPairs b710) = true := by
  rw [show mixedCheck b710 = true from (numericMixedCheck_eq b710).symm.trans (by decide +kernel : numericMixedCheck b710 = true), Bool.true_or]

private theorem pass710 : (mixedCheck b710 || distinguishes numericPairs b710 || distinguishes (singletonReturnSignature [10,15]) b710) = true := by
  rw [baseline710, Bool.true_or]

def b711 : Bucket := ([1305, 294, 658], [[4, 4, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs711 : b711.2.all (fun w => decide (numericShortKey w = b711.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline711 : (mixedCheck b711 || distinguishes numericPairs b711) = true := by
  rw [show mixedCheck b711 = true from (numericMixedCheck_eq b711).symm.trans (by decide +kernel : numericMixedCheck b711 = true), Bool.true_or]

private theorem pass711 : (mixedCheck b711 || distinguishes numericPairs b711 || distinguishes (singletonReturnSignature [10,15]) b711) = true := by
  rw [baseline711, Bool.true_or]

def b712 : Bucket := ([1305, 297, 697], [[8, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs712 : b712.2.all (fun w => decide (numericShortKey w = b712.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline712 : (mixedCheck b712 || distinguishes numericPairs b712) = true := by
  rw [show mixedCheck b712 = true from (numericMixedCheck_eq b712).symm.trans (by decide +kernel : numericMixedCheck b712 = true), Bool.true_or]

private theorem pass712 : (mixedCheck b712 || distinguishes numericPairs b712 || distinguishes (singletonReturnSignature [10,15]) b712) = true := by
  rw [baseline712, Bool.true_or]

def b713 : Bucket := ([1308, 278, 636], [[5, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs713 : b713.2.all (fun w => decide (numericShortKey w = b713.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline713 : (mixedCheck b713 || distinguishes numericPairs b713) = true := by
  rw [show mixedCheck b713 = true from (numericMixedCheck_eq b713).symm.trans (by decide +kernel : numericMixedCheck b713 = true), Bool.true_or]

private theorem pass713 : (mixedCheck b713 || distinguishes numericPairs b713 || distinguishes (singletonReturnSignature [10,15]) b713) = true := by
  rw [baseline713, Bool.true_or]

def b714 : Bucket := ([1309, 278, 630], [[4, 4, 4, 4, 4, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs714 : b714.2.all (fun w => decide (numericShortKey w = b714.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline714 : (mixedCheck b714 || distinguishes numericPairs b714) = true := by
  rw [show mixedCheck b714 = true from (numericMixedCheck_eq b714).symm.trans (by decide +kernel : numericMixedCheck b714 = true), Bool.true_or]

private theorem pass714 : (mixedCheck b714 || distinguishes numericPairs b714 || distinguishes (singletonReturnSignature [10,15]) b714) = true := by
  rw [baseline714, Bool.true_or]

def b715 : Bucket := ([1311, 282, 669], [[5, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs715 : b715.2.all (fun w => decide (numericShortKey w = b715.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline715 : (mixedCheck b715 || distinguishes numericPairs b715) = true := by
  rw [show mixedCheck b715 = true from (numericMixedCheck_eq b715).symm.trans (by decide +kernel : numericMixedCheck b715 = true), Bool.true_or]

private theorem pass715 : (mixedCheck b715 || distinguishes numericPairs b715 || distinguishes (singletonReturnSignature [10,15]) b715) = true := by
  rw [baseline715, Bool.true_or]

def b716 : Bucket := ([1312, 286, 638], [[4, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs716 : b716.2.all (fun w => decide (numericShortKey w = b716.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline716 : (mixedCheck b716 || distinguishes numericPairs b716) = true := by
  rw [show mixedCheck b716 = true from (numericMixedCheck_eq b716).symm.trans (by decide +kernel : numericMixedCheck b716 = true), Bool.true_or]

private theorem pass716 : (mixedCheck b716 || distinguishes numericPairs b716 || distinguishes (singletonReturnSignature [10,15]) b716) = true := by
  rw [baseline716, Bool.true_or]

def b717 : Bucket := ([1315, 272, 622], [[4, 4, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2]])

private theorem hs717 : b717.2.all (fun w => decide (numericShortKey w = b717.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline717 : (mixedCheck b717 || distinguishes numericPairs b717) = true := by
  rw [show mixedCheck b717 = true from (numericMixedCheck_eq b717).symm.trans (by decide +kernel : numericMixedCheck b717 = true), Bool.true_or]

private theorem pass717 : (mixedCheck b717 || distinguishes numericPairs b717 || distinguishes (singletonReturnSignature [10,15]) b717) = true := by
  rw [baseline717, Bool.true_or]

def b718 : Bucket := ([1315, 285, 679], [[6, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs718 : b718.2.all (fun w => decide (numericShortKey w = b718.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline718 : (mixedCheck b718 || distinguishes numericPairs b718) = true := by
  rw [show mixedCheck b718 = true from (numericMixedCheck_eq b718).symm.trans (by decide +kernel : numericMixedCheck b718 = true), Bool.true_or]

private theorem pass718 : (mixedCheck b718 || distinguishes numericPairs b718 || distinguishes (singletonReturnSignature [10,15]) b718) = true := by
  rw [baseline718, Bool.true_or]

def b719 : Bucket := ([1315, 310, 689], [[11, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs719 : b719.2.all (fun w => decide (numericShortKey w = b719.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline719 : (mixedCheck b719 || distinguishes numericPairs b719) = true := by
  rw [show mixedCheck b719 = true from (numericMixedCheck_eq b719).symm.trans (by decide +kernel : numericMixedCheck b719 = true), Bool.true_or]

private theorem pass719 : (mixedCheck b719 || distinguishes numericPairs b719 || distinguishes (singletonReturnSignature [10,15]) b719) = true := by
  rw [baseline719, Bool.true_or]

def b720 : Bucket := ([1316, 284, 672], [[5, 4, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs720 : b720.2.all (fun w => decide (numericShortKey w = b720.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline720 : (mixedCheck b720 || distinguishes numericPairs b720) = true := by
  rw [show mixedCheck b720 = true from (numericMixedCheck_eq b720).symm.trans (by decide +kernel : numericMixedCheck b720 = true), Bool.true_or]

private theorem pass720 : (mixedCheck b720 || distinguishes numericPairs b720 || distinguishes (singletonReturnSignature [10,15]) b720) = true := by
  rw [baseline720, Bool.true_or]

def b721 : Bucket := ([1317, 268, 619], [[4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs721 : b721.2.all (fun w => decide (numericShortKey w = b721.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline721 : (mixedCheck b721 || distinguishes numericPairs b721) = true := by
  rw [show mixedCheck b721 = true from (numericMixedCheck_eq b721).symm.trans (by decide +kernel : numericMixedCheck b721 = true), Bool.true_or]

private theorem pass721 : (mixedCheck b721 || distinguishes numericPairs b721 || distinguishes (singletonReturnSignature [10,15]) b721) = true := by
  rw [baseline721, Bool.true_or]

def b722 : Bucket := ([1319, 287, 645], [[8, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs722 : b722.2.all (fun w => decide (numericShortKey w = b722.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline722 : (mixedCheck b722 || distinguishes numericPairs b722) = true := by
  rw [show mixedCheck b722 = true from (numericMixedCheck_eq b722).symm.trans (by decide +kernel : numericMixedCheck b722 = true), Bool.true_or]

private theorem pass722 : (mixedCheck b722 || distinguishes numericPairs b722 || distinguishes (singletonReturnSignature [10,15]) b722) = true := by
  rw [baseline722, Bool.true_or]

def b723 : Bucket := ([1319, 289, 655], [[4, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs723 : b723.2.all (fun w => decide (numericShortKey w = b723.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline723 : (mixedCheck b723 || distinguishes numericPairs b723) = true := by
  rw [show mixedCheck b723 = true from (numericMixedCheck_eq b723).symm.trans (by decide +kernel : numericMixedCheck b723 = true), Bool.true_or]

private theorem pass723 : (mixedCheck b723 || distinguishes numericPairs b723 || distinguishes (singletonReturnSignature [10,15]) b723) = true := by
  rw [baseline723, Bool.true_or]

def b724 : Bucket := ([1320, 267, 622], [[4, 4, 4, 4, 3, 3, 3, 3, 3, 2, 1, 1]])

private theorem hs724 : b724.2.all (fun w => decide (numericShortKey w = b724.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline724 : (mixedCheck b724 || distinguishes numericPairs b724) = true := by
  rw [show mixedCheck b724 = true from (numericMixedCheck_eq b724).symm.trans (by decide +kernel : numericMixedCheck b724 = true), Bool.true_or]

private theorem pass724 : (mixedCheck b724 || distinguishes numericPairs b724 || distinguishes (singletonReturnSignature [10,15]) b724) = true := by
  rw [baseline724, Bool.true_or]

def b725 : Bucket := ([1320, 268, 620], [[4, 4, 3, 3, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs725 : b725.2.all (fun w => decide (numericShortKey w = b725.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline725 : (mixedCheck b725 || distinguishes numericPairs b725) = true := by
  rw [show mixedCheck b725 = true from (numericMixedCheck_eq b725).symm.trans (by decide +kernel : numericMixedCheck b725 = true), Bool.true_or]

private theorem pass725 : (mixedCheck b725 || distinguishes numericPairs b725 || distinguishes (singletonReturnSignature [10,15]) b725) = true := by
  rw [baseline725, Bool.true_or]

def b726 : Bucket := ([1320, 300, 680], [[9, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs726 : b726.2.all (fun w => decide (numericShortKey w = b726.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline726 : (mixedCheck b726 || distinguishes numericPairs b726) = true := by
  rw [show mixedCheck b726 = true from (numericMixedCheck_eq b726).symm.trans (by decide +kernel : numericMixedCheck b726 = true), Bool.true_or]

private theorem pass726 : (mixedCheck b726 || distinguishes numericPairs b726 || distinguishes (singletonReturnSignature [10,15]) b726) = true := by
  rw [baseline726, Bool.true_or]

def b727 : Bucket := ([1321, 273, 627], [[4, 4, 3, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs727 : b727.2.all (fun w => decide (numericShortKey w = b727.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline727 : (mixedCheck b727 || distinguishes numericPairs b727) = true := by
  rw [show mixedCheck b727 = true from (numericMixedCheck_eq b727).symm.trans (by decide +kernel : numericMixedCheck b727 = true), Bool.true_or]

private theorem pass727 : (mixedCheck b727 || distinguishes numericPairs b727 || distinguishes (singletonReturnSignature [10,15]) b727) = true := by
  rw [baseline727, Bool.true_or]

def b728 : Bucket := ([1322, 281, 616], [[6, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs728 : b728.2.all (fun w => decide (numericShortKey w = b728.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline728 : (mixedCheck b728 || distinguishes numericPairs b728) = true := by
  rw [show mixedCheck b728 = true from (numericMixedCheck_eq b728).symm.trans (by decide +kernel : numericMixedCheck b728 = true), Bool.true_or]

private theorem pass728 : (mixedCheck b728 || distinguishes numericPairs b728 || distinguishes (singletonReturnSignature [10,15]) b728) = true := by
  rw [baseline728, Bool.true_or]

def b729 : Bucket := ([1323, 289, 643], [[4, 4, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs729 : b729.2.all (fun w => decide (numericShortKey w = b729.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline729 : (mixedCheck b729 || distinguishes numericPairs b729) = true := by
  rw [show mixedCheck b729 = true from (numericMixedCheck_eq b729).symm.trans (by decide +kernel : numericMixedCheck b729 = true), Bool.true_or]

private theorem pass729 : (mixedCheck b729 || distinguishes numericPairs b729 || distinguishes (singletonReturnSignature [10,15]) b729) = true := by
  rw [baseline729, Bool.true_or]

def b730 : Bucket := ([1325, 274, 646], [[4, 4, 4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs730 : b730.2.all (fun w => decide (numericShortKey w = b730.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline730 : (mixedCheck b730 || distinguishes numericPairs b730) = true := by
  rw [show mixedCheck b730 = true from (numericMixedCheck_eq b730).symm.trans (by decide +kernel : numericMixedCheck b730 = true), Bool.true_or]

private theorem pass730 : (mixedCheck b730 || distinguishes numericPairs b730 || distinguishes (singletonReturnSignature [10,15]) b730) = true := by
  rw [baseline730, Bool.true_or]

def b731 : Bucket := ([1326, 263, 611], [[5, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 1, 1]])

private theorem hs731 : b731.2.all (fun w => decide (numericShortKey w = b731.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline731 : (mixedCheck b731 || distinguishes numericPairs b731) = true := by
  rw [show mixedCheck b731 = true from (numericMixedCheck_eq b731).symm.trans (by decide +kernel : numericMixedCheck b731 = true), Bool.true_or]

private theorem pass731 : (mixedCheck b731 || distinguishes numericPairs b731 || distinguishes (singletonReturnSignature [10,15]) b731) = true := by
  rw [baseline731, Bool.true_or]

def b732 : Bucket := ([1329, 270, 623], [[4, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs732 : b732.2.all (fun w => decide (numericShortKey w = b732.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline732 : (mixedCheck b732 || distinguishes numericPairs b732) = true := by
  rw [show mixedCheck b732 = true from (numericMixedCheck_eq b732).symm.trans (by decide +kernel : numericMixedCheck b732 = true), Bool.true_or]

private theorem pass732 : (mixedCheck b732 || distinguishes numericPairs b732 || distinguishes (singletonReturnSignature [10,15]) b732) = true := by
  rw [baseline732, Bool.true_or]

def b733 : Bucket := ([1330, 284, 686], [[6, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs733 : b733.2.all (fun w => decide (numericShortKey w = b733.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline733 : (mixedCheck b733 || distinguishes numericPairs b733) = true := by
  rw [show mixedCheck b733 = true from (numericMixedCheck_eq b733).symm.trans (by decide +kernel : numericMixedCheck b733 = true), Bool.true_or]

private theorem pass733 : (mixedCheck b733 || distinguishes numericPairs b733 || distinguishes (singletonReturnSignature [10,15]) b733) = true := by
  rw [baseline733, Bool.true_or]

def b734 : Bucket := ([1330, 291, 653], [[4, 4, 4, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs734 : b734.2.all (fun w => decide (numericShortKey w = b734.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline734 : (mixedCheck b734 || distinguishes numericPairs b734) = true := by
  rw [show mixedCheck b734 = true from (numericMixedCheck_eq b734).symm.trans (by decide +kernel : numericMixedCheck b734 = true), Bool.true_or]

private theorem pass734 : (mixedCheck b734 || distinguishes numericPairs b734 || distinguishes (singletonReturnSignature [10,15]) b734) = true := by
  rw [baseline734, Bool.true_or]

def b735 : Bucket := ([1336, 285, 656], [[4, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs735 : b735.2.all (fun w => decide (numericShortKey w = b735.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline735 : (mixedCheck b735 || distinguishes numericPairs b735) = true := by
  rw [show mixedCheck b735 = true from (numericMixedCheck_eq b735).symm.trans (by decide +kernel : numericMixedCheck b735 = true), Bool.true_or]

private theorem pass735 : (mixedCheck b735 || distinguishes numericPairs b735 || distinguishes (singletonReturnSignature [10,15]) b735) = true := by
  rw [baseline735, Bool.true_or]

def b736 : Bucket := ([1336, 286, 690], [[6, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs736 : b736.2.all (fun w => decide (numericShortKey w = b736.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline736 : (mixedCheck b736 || distinguishes numericPairs b736) = true := by
  rw [show mixedCheck b736 = true from (numericMixedCheck_eq b736).symm.trans (by decide +kernel : numericMixedCheck b736 = true), Bool.true_or]

private theorem pass736 : (mixedCheck b736 || distinguishes numericPairs b736 || distinguishes (singletonReturnSignature [10,15]) b736) = true := by
  rw [baseline736, Bool.true_or]

def b737 : Bucket := ([1339, 268, 645], [[6, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs737 : b737.2.all (fun w => decide (numericShortKey w = b737.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline737 : (mixedCheck b737 || distinguishes numericPairs b737) = true := by
  rw [show mixedCheck b737 = true from (numericMixedCheck_eq b737).symm.trans (by decide +kernel : numericMixedCheck b737 = true), Bool.true_or]

private theorem pass737 : (mixedCheck b737 || distinguishes numericPairs b737 || distinguishes (singletonReturnSignature [10,15]) b737) = true := by
  rw [baseline737, Bool.true_or]

def b738 : Bucket := ([1339, 280, 653], [[6, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs738 : b738.2.all (fun w => decide (numericShortKey w = b738.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline738 : (mixedCheck b738 || distinguishes numericPairs b738) = true := by
  rw [show mixedCheck b738 = true from (numericMixedCheck_eq b738).symm.trans (by decide +kernel : numericMixedCheck b738 = true), Bool.true_or]

private theorem pass738 : (mixedCheck b738 || distinguishes numericPairs b738 || distinguishes (singletonReturnSignature [10,15]) b738) = true := by
  rw [baseline738, Bool.true_or]

def b739 : Bucket := ([1340, 266, 618], [[5, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 1]])

private theorem hs739 : b739.2.all (fun w => decide (numericShortKey w = b739.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline739 : (mixedCheck b739 || distinguishes numericPairs b739) = true := by
  rw [show mixedCheck b739 = true from (numericMixedCheck_eq b739).symm.trans (by decide +kernel : numericMixedCheck b739 = true), Bool.true_or]

private theorem pass739 : (mixedCheck b739 || distinguishes numericPairs b739 || distinguishes (singletonReturnSignature [10,15]) b739) = true := by
  rw [baseline739, Bool.true_or]

def b740 : Bucket := ([1341, 291, 717], [[5, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs740 : b740.2.all (fun w => decide (numericShortKey w = b740.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline740 : (mixedCheck b740 || distinguishes numericPairs b740) = true := by
  rw [show mixedCheck b740 = true from (numericMixedCheck_eq b740).symm.trans (by decide +kernel : numericMixedCheck b740 = true), Bool.true_or]

private theorem pass740 : (mixedCheck b740 || distinguishes numericPairs b740 || distinguishes (singletonReturnSignature [10,15]) b740) = true := by
  rw [baseline740, Bool.true_or]

def b741 : Bucket := ([1341, 294, 717], [[5, 5, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs741 : b741.2.all (fun w => decide (numericShortKey w = b741.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline741 : (mixedCheck b741 || distinguishes numericPairs b741) = true := by
  rw [show mixedCheck b741 = true from (numericMixedCheck_eq b741).symm.trans (by decide +kernel : numericMixedCheck b741 = true), Bool.true_or]

private theorem pass741 : (mixedCheck b741 || distinguishes numericPairs b741 || distinguishes (singletonReturnSignature [10,15]) b741) = true := by
  rw [baseline741, Bool.true_or]

def b742 : Bucket := ([1344, 274, 635], [[4, 4, 4, 4, 4, 4, 3, 2, 2, 2, 1, 1]])

private theorem hs742 : b742.2.all (fun w => decide (numericShortKey w = b742.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline742 : (mixedCheck b742 || distinguishes numericPairs b742) = true := by
  rw [show mixedCheck b742 = true from (numericMixedCheck_eq b742).symm.trans (by decide +kernel : numericMixedCheck b742 = true), Bool.true_or]

private theorem pass742 : (mixedCheck b742 || distinguishes numericPairs b742 || distinguishes (singletonReturnSignature [10,15]) b742) = true := by
  rw [baseline742, Bool.true_or]

def b743 : Bucket := ([1344, 313, 675], [[7, 6, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs743 : b743.2.all (fun w => decide (numericShortKey w = b743.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline743 : (mixedCheck b743 || distinguishes numericPairs b743) = true := by
  rw [show mixedCheck b743 = true from (numericMixedCheck_eq b743).symm.trans (by decide +kernel : numericMixedCheck b743 = true), Bool.true_or]

private theorem pass743 : (mixedCheck b743 || distinguishes numericPairs b743 || distinguishes (singletonReturnSignature [10,15]) b743) = true := by
  rw [baseline743, Bool.true_or]

def b744 : Bucket := ([1345, 304, 655], [[7, 7, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs744 : b744.2.all (fun w => decide (numericShortKey w = b744.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline744 : (mixedCheck b744 || distinguishes numericPairs b744) = true := by
  rw [show mixedCheck b744 = true from (numericMixedCheck_eq b744).symm.trans (by decide +kernel : numericMixedCheck b744 = true), Bool.true_or]

private theorem pass744 : (mixedCheck b744 || distinguishes numericPairs b744 || distinguishes (singletonReturnSignature [10,15]) b744) = true := by
  rw [baseline744, Bool.true_or]

def b745 : Bucket := ([1349, 277, 603], [[5, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs745 : b745.2.all (fun w => decide (numericShortKey w = b745.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline745 : (mixedCheck b745 || distinguishes numericPairs b745) = true := by
  rw [show mixedCheck b745 = true from (numericMixedCheck_eq b745).symm.trans (by decide +kernel : numericMixedCheck b745 = true), Bool.true_or]

private theorem pass745 : (mixedCheck b745 || distinguishes numericPairs b745 || distinguishes (singletonReturnSignature [10,15]) b745) = true := by
  rw [baseline745, Bool.true_or]

def b746 : Bucket := ([1350, 285, 650], [[4, 4, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs746 : b746.2.all (fun w => decide (numericShortKey w = b746.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline746 : (mixedCheck b746 || distinguishes numericPairs b746) = true := by
  rw [show mixedCheck b746 = true from (numericMixedCheck_eq b746).symm.trans (by decide +kernel : numericMixedCheck b746 = true), Bool.true_or]

private theorem pass746 : (mixedCheck b746 || distinguishes numericPairs b746 || distinguishes (singletonReturnSignature [10,15]) b746) = true := by
  rw [baseline746, Bool.true_or]

def b747 : Bucket := ([1351, 271, 641], [[4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs747 : b747.2.all (fun w => decide (numericShortKey w = b747.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline747 : (mixedCheck b747 || distinguishes numericPairs b747) = true := by
  rw [show mixedCheck b747 = true from (numericMixedCheck_eq b747).symm.trans (by decide +kernel : numericMixedCheck b747 = true), Bool.true_or]

private theorem pass747 : (mixedCheck b747 || distinguishes numericPairs b747 || distinguishes (singletonReturnSignature [10,15]) b747) = true := by
  rw [baseline747, Bool.true_or]

def b748 : Bucket := ([1351, 279, 652], [[6, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs748 : b748.2.all (fun w => decide (numericShortKey w = b748.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline748 : (mixedCheck b748 || distinguishes numericPairs b748) = true := by
  rw [show mixedCheck b748 = true from (numericMixedCheck_eq b748).symm.trans (by decide +kernel : numericMixedCheck b748 = true), Bool.true_or]

private theorem pass748 : (mixedCheck b748 || distinguishes numericPairs b748 || distinguishes (singletonReturnSignature [10,15]) b748) = true := by
  rw [baseline748, Bool.true_or]

def b749 : Bucket := ([1351, 319, 707], [[12, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs749 : b749.2.all (fun w => decide (numericShortKey w = b749.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline749 : (mixedCheck b749 || distinguishes numericPairs b749) = true := by
  rw [show mixedCheck b749 = true from (numericMixedCheck_eq b749).symm.trans (by decide +kernel : numericMixedCheck b749 = true), Bool.true_or]

private theorem pass749 : (mixedCheck b749 || distinguishes numericPairs b749 || distinguishes (singletonReturnSignature [10,15]) b749) = true := by
  rw [baseline749, Bool.true_or]

def b750 : Bucket := ([1351, 321, 679], [[9, 9, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs750 : b750.2.all (fun w => decide (numericShortKey w = b750.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline750 : (mixedCheck b750 || distinguishes numericPairs b750) = true := by
  rw [show mixedCheck b750 = true from (numericMixedCheck_eq b750).symm.trans (by decide +kernel : numericMixedCheck b750 = true), Bool.true_or]

private theorem pass750 : (mixedCheck b750 || distinguishes numericPairs b750 || distinguishes (singletonReturnSignature [10,15]) b750) = true := by
  rw [baseline750, Bool.true_or]

def b751 : Bucket := ([1355, 272, 638], [[4, 4, 4, 4, 3, 3, 3, 3, 2, 2, 2, 1]])

private theorem hs751 : b751.2.all (fun w => decide (numericShortKey w = b751.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline751 : (mixedCheck b751 || distinguishes numericPairs b751) = true := by
  rw [show mixedCheck b751 = true from (numericMixedCheck_eq b751).symm.trans (by decide +kernel : numericMixedCheck b751 = true), Bool.true_or]

private theorem pass751 : (mixedCheck b751 || distinguishes numericPairs b751 || distinguishes (singletonReturnSignature [10,15]) b751) = true := by
  rw [baseline751, Bool.true_or]

def b752 : Bucket := ([1355, 284, 678], [[4, 4, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs752 : b752.2.all (fun w => decide (numericShortKey w = b752.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline752 : (mixedCheck b752 || distinguishes numericPairs b752) = true := by
  rw [show mixedCheck b752 = true from (numericMixedCheck_eq b752).symm.trans (by decide +kernel : numericMixedCheck b752 = true), Bool.true_or]

private theorem pass752 : (mixedCheck b752 || distinguishes numericPairs b752 || distinguishes (singletonReturnSignature [10,15]) b752) = true := by
  rw [baseline752, Bool.true_or]

def b753 : Bucket := ([1355, 296, 653], [[7, 6, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs753 : b753.2.all (fun w => decide (numericShortKey w = b753.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline753 : (mixedCheck b753 || distinguishes numericPairs b753) = true := by
  rw [show mixedCheck b753 = true from (numericMixedCheck_eq b753).symm.trans (by decide +kernel : numericMixedCheck b753 = true), Bool.true_or]

private theorem pass753 : (mixedCheck b753 || distinguishes numericPairs b753 || distinguishes (singletonReturnSignature [10,15]) b753) = true := by
  rw [baseline753, Bool.true_or]

def b754 : Bucket := ([1356, 294, 726], [[5, 5, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs754 : b754.2.all (fun w => decide (numericShortKey w = b754.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline754 : (mixedCheck b754 || distinguishes numericPairs b754) = true := by
  rw [show mixedCheck b754 = true from (numericMixedCheck_eq b754).symm.trans (by decide +kernel : numericMixedCheck b754 = true), Bool.true_or]

private theorem pass754 : (mixedCheck b754 || distinguishes numericPairs b754 || distinguishes (singletonReturnSignature [10,15]) b754) = true := by
  rw [baseline754, Bool.true_or]

def b755 : Bucket := ([1359, 273, 654], [[6, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs755 : b755.2.all (fun w => decide (numericShortKey w = b755.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline755 : (mixedCheck b755 || distinguishes numericPairs b755) = true := by
  rw [show mixedCheck b755 = true from (numericMixedCheck_eq b755).symm.trans (by decide +kernel : numericMixedCheck b755 = true), Bool.true_or]

private theorem pass755 : (mixedCheck b755 || distinguishes numericPairs b755 || distinguishes (singletonReturnSignature [10,15]) b755) = true := by
  rw [baseline755, Bool.true_or]

def b756 : Bucket := ([1360, 276, 658], [[5, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs756 : b756.2.all (fun w => decide (numericShortKey w = b756.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline756 : (mixedCheck b756 || distinguishes numericPairs b756) = true := by
  rw [show mixedCheck b756 = true from (numericMixedCheck_eq b756).symm.trans (by decide +kernel : numericMixedCheck b756 = true), Bool.true_or]

private theorem pass756 : (mixedCheck b756 || distinguishes numericPairs b756 || distinguishes (singletonReturnSignature [10,15]) b756) = true := by
  rw [baseline756, Bool.true_or]

def b757 : Bucket := ([1360, 309, 691], [[9, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs757 : b757.2.all (fun w => decide (numericShortKey w = b757.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline757 : (mixedCheck b757 || distinguishes numericPairs b757) = true := by
  rw [show mixedCheck b757 = true from (numericMixedCheck_eq b757).symm.trans (by decide +kernel : numericMixedCheck b757 = true), Bool.true_or]

private theorem pass757 : (mixedCheck b757 || distinguishes numericPairs b757 || distinguishes (singletonReturnSignature [10,15]) b757) = true := by
  rw [baseline757, Bool.true_or]

def b758 : Bucket := ([1364, 284, 668], [[7, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs758 : b758.2.all (fun w => decide (numericShortKey w = b758.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline758 : (mixedCheck b758 || distinguishes numericPairs b758) = true := by
  rw [show mixedCheck b758 = true from (numericMixedCheck_eq b758).symm.trans (by decide +kernel : numericMixedCheck b758 = true), Bool.true_or]

private theorem pass758 : (mixedCheck b758 || distinguishes numericPairs b758 || distinguishes (singletonReturnSignature [10,15]) b758) = true := by
  rw [baseline758, Bool.true_or]

def b759 : Bucket := ([1364, 318, 710], [[7, 7, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs759 : b759.2.all (fun w => decide (numericShortKey w = b759.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline759 : (mixedCheck b759 || distinguishes numericPairs b759) = true := by
  rw [show mixedCheck b759 = true from (numericMixedCheck_eq b759).symm.trans (by decide +kernel : numericMixedCheck b759 = true), Bool.true_or]

private theorem pass759 : (mixedCheck b759 || distinguishes numericPairs b759 || distinguishes (singletonReturnSignature [10,15]) b759) = true := by
  rw [baseline759, Bool.true_or]

def b760 : Bucket := ([1365, 305, 682], [[7, 6, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs760 : b760.2.all (fun w => decide (numericShortKey w = b760.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline760 : (mixedCheck b760 || distinguishes numericPairs b760) = true := by
  rw [show mixedCheck b760 = true from (numericMixedCheck_eq b760).symm.trans (by decide +kernel : numericMixedCheck b760 = true), Bool.true_or]

private theorem pass760 : (mixedCheck b760 || distinguishes numericPairs b760 || distinguishes (singletonReturnSignature [10,15]) b760) = true := by
  rw [baseline760, Bool.true_or]

def b761 : Bucket := ([1366, 282, 664], [[5, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs761 : b761.2.all (fun w => decide (numericShortKey w = b761.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline761 : (mixedCheck b761 || distinguishes numericPairs b761) = true := by
  rw [show mixedCheck b761 = true from (numericMixedCheck_eq b761).symm.trans (by decide +kernel : numericMixedCheck b761 = true), Bool.true_or]

private theorem pass761 : (mixedCheck b761 || distinguishes numericPairs b761 || distinguishes (singletonReturnSignature [10,15]) b761) = true := by
  rw [baseline761, Bool.true_or]

def b762 : Bucket := ([1367, 276, 645], [[4, 4, 4, 4, 4, 3, 3, 2, 2, 2, 2, 1]])

private theorem hs762 : b762.2.all (fun w => decide (numericShortKey w = b762.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline762 : (mixedCheck b762 || distinguishes numericPairs b762) = true := by
  rw [show mixedCheck b762 = true from (numericMixedCheck_eq b762).symm.trans (by decide +kernel : numericMixedCheck b762 = true), Bool.true_or]

private theorem pass762 : (mixedCheck b762 || distinguishes numericPairs b762 || distinguishes (singletonReturnSignature [10,15]) b762) = true := by
  rw [baseline762, Bool.true_or]

def b763 : Bucket := ([1367, 281, 698], [[7, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs763 : b763.2.all (fun w => decide (numericShortKey w = b763.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline763 : (mixedCheck b763 || distinguishes numericPairs b763) = true := by
  rw [show mixedCheck b763 = true from (numericMixedCheck_eq b763).symm.trans (by decide +kernel : numericMixedCheck b763 = true), Bool.true_or]

private theorem pass763 : (mixedCheck b763 || distinguishes numericPairs b763 || distinguishes (singletonReturnSignature [10,15]) b763) = true := by
  rw [baseline763, Bool.true_or]

def b764 : Bucket := ([1368, 282, 652], [[5, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs764 : b764.2.all (fun w => decide (numericShortKey w = b764.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline764 : (mixedCheck b764 || distinguishes numericPairs b764) = true := by
  rw [show mixedCheck b764 = true from (numericMixedCheck_eq b764).symm.trans (by decide +kernel : numericMixedCheck b764 = true), Bool.true_or]

private theorem pass764 : (mixedCheck b764 || distinguishes numericPairs b764 || distinguishes (singletonReturnSignature [10,15]) b764) = true := by
  rw [baseline764, Bool.true_or]

def b765 : Bucket := ([1368, 312, 697], [[7, 7, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs765 : b765.2.all (fun w => decide (numericShortKey w = b765.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline765 : (mixedCheck b765 || distinguishes numericPairs b765) = true := by
  rw [show mixedCheck b765 = true from (numericMixedCheck_eq b765).symm.trans (by decide +kernel : numericMixedCheck b765 = true), Bool.true_or]

private theorem pass765 : (mixedCheck b765 || distinguishes numericPairs b765 || distinguishes (singletonReturnSignature [10,15]) b765) = true := by
  rw [baseline765, Bool.true_or]

def b766 : Bucket := ([1369, 294, 689], [[4, 4, 4, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs766 : b766.2.all (fun w => decide (numericShortKey w = b766.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline766 : (mixedCheck b766 || distinguishes numericPairs b766) = true := by
  rw [show mixedCheck b766 = true from (numericMixedCheck_eq b766).symm.trans (by decide +kernel : numericMixedCheck b766 = true), Bool.true_or]

private theorem pass766 : (mixedCheck b766 || distinguishes numericPairs b766 || distinguishes (singletonReturnSignature [10,15]) b766) = true := by
  rw [baseline766, Bool.true_or]

def b767 : Bucket := ([1369, 299, 710], [[9, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs767 : b767.2.all (fun w => decide (numericShortKey w = b767.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline767 : (mixedCheck b767 || distinguishes numericPairs b767) = true := by
  rw [show mixedCheck b767 = true from (numericMixedCheck_eq b767).symm.trans (by decide +kernel : numericMixedCheck b767 = true), Bool.true_or]

private theorem pass767 : (mixedCheck b767 || distinguishes numericPairs b767 || distinguishes (singletonReturnSignature [10,15]) b767) = true := by
  rw [baseline767, Bool.true_or]

def chunk05 : List Bucket := [b640, b641, b642, b643, b644, b645, b646, b647, b648, b649, b650, b651, b652, b653, b654, b655, b656, b657, b658, b659, b660, b661, b662, b663, b664, b665, b666, b667, b668, b669, b670, b671, b672, b673, b674, b675, b676, b677, b678, b679, b680, b681, b682, b683, b684, b685, b686, b687, b688, b689, b690, b691, b692, b693, b694, b695, b696, b697, b698, b699, b700, b701, b702, b703, b704, b705, b706, b707, b708, b709, b710, b711, b712, b713, b714, b715, b716, b717, b718, b719, b720, b721, b722, b723, b724, b725, b726, b727, b728, b729, b730, b731, b732, b733, b734, b735, b736, b737, b738, b739, b740, b741, b742, b743, b744, b745, b746, b747, b748, b749, b750, b751, b752, b753, b754, b755, b756, b757, b758, b759, b760, b761, b762, b763, b764, b765, b766, b767]

theorem chunk05_checks : chunk05.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnSignature [10,15]) g) = true := by
  simp only [chunk05, List.all_cons, List.all_nil, Bool.true_and, pass640, pass641, pass642, pass643, pass644, pass645, pass646, pass647, pass648, pass649, pass650, pass651, pass652, pass653, pass654, pass655, pass656, pass657, pass658, pass659, pass660, pass661, pass662, pass663, pass664, pass665, pass666, pass667, pass668, pass669, pass670, pass671, pass672, pass673, pass674, pass675, pass676, pass677, pass678, pass679, pass680, pass681, pass682, pass683, pass684, pass685, pass686, pass687, pass688, pass689, pass690, pass691, pass692, pass693, pass694, pass695, pass696, pass697, pass698, pass699, pass700, pass701, pass702, pass703, pass704, pass705, pass706, pass707, pass708, pass709, pass710, pass711, pass712, pass713, pass714, pass715, pass716, pass717, pass718, pass719, pass720, pass721, pass722, pass723, pass724, pass725, pass726, pass727, pass728, pass729, pass730, pass731, pass732, pass733, pass734, pass735, pass736, pass737, pass738, pass739, pass740, pass741, pass742, pass743, pass744, pass745, pass746, pass747, pass748, pass749, pass750, pass751, pass752, pass753, pass754, pass755, pass756, pass757, pass758, pass759, pass760, pass761, pass762, pass763, pass764, pass765, pass766, pass767]

theorem chunk05_keys : chunk05.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk05, List.all_cons, List.all_nil, Bool.true_and, hs640, hs641, hs642, hs643, hs644, hs645, hs646, hs647, hs648, hs649, hs650, hs651, hs652, hs653, hs654, hs655, hs656, hs657, hs658, hs659, hs660, hs661, hs662, hs663, hs664, hs665, hs666, hs667, hs668, hs669, hs670, hs671, hs672, hs673, hs674, hs675, hs676, hs677, hs678, hs679, hs680, hs681, hs682, hs683, hs684, hs685, hs686, hs687, hs688, hs689, hs690, hs691, hs692, hs693, hs694, hs695, hs696, hs697, hs698, hs699, hs700, hs701, hs702, hs703, hs704, hs705, hs706, hs707, hs708, hs709, hs710, hs711, hs712, hs713, hs714, hs715, hs716, hs717, hs718, hs719, hs720, hs721, hs722, hs723, hs724, hs725, hs726, hs727, hs728, hs729, hs730, hs731, hs732, hs733, hs734, hs735, hs736, hs737, hs738, hs739, hs740, hs741, hs742, hs743, hs744, hs745, hs746, hs747, hs748, hs749, hs750, hs751, hs752, hs753, hs754, hs755, hs756, hs757, hs758, hs759, hs760, hs761, hs762, hs763, hs764, hs765, hs766, hs767]

end AllDiagrams.NumericCompact35
