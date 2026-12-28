import ReturnFeature

import MemoKey

namespace AllDiagrams.NumericCompact35

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b5632 : Bucket := ([3957, 360, 1336], [[11, 5, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5632 : b5632.2.all (fun w => decide (numericShortKey w = b5632.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5632 : (mixedCheck b5632 || distinguishes numericPairs b5632) = true := by
  rw [show mixedCheck b5632 = true from (numericMixedCheck_eq b5632).symm.trans (by decide +kernel : numericMixedCheck b5632 = true), Bool.true_or]

private theorem pass5632 : (mixedCheck b5632 || distinguishes numericPairs b5632 || distinguishes (singletonReturnSignature [10,15]) b5632) = true := by
  rw [baseline5632, Bool.true_or]

def b5633 : Bucket := ([3958, 337, 1197], [[8, 6, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs5633 : b5633.2.all (fun w => decide (numericShortKey w = b5633.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5633 : (mixedCheck b5633 || distinguishes numericPairs b5633) = true := by
  rw [show mixedCheck b5633 = true from (numericMixedCheck_eq b5633).symm.trans (by decide +kernel : numericMixedCheck b5633 = true), Bool.true_or]

private theorem pass5633 : (mixedCheck b5633 || distinguishes numericPairs b5633 || distinguishes (singletonReturnSignature [10,15]) b5633) = true := by
  rw [baseline5633, Bool.true_or]

def b5634 : Bucket := ([3958, 347, 1269], [[9, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5634 : b5634.2.all (fun w => decide (numericShortKey w = b5634.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5634 : (mixedCheck b5634 || distinguishes numericPairs b5634) = true := by
  rw [show mixedCheck b5634 = true from (numericMixedCheck_eq b5634).symm.trans (by decide +kernel : numericMixedCheck b5634 = true), Bool.true_or]

private theorem pass5634 : (mixedCheck b5634 || distinguishes numericPairs b5634 || distinguishes (singletonReturnSignature [10,15]) b5634) = true := by
  rw [baseline5634, Bool.true_or]

def b5635 : Bucket := ([3958, 353, 1276], [[10, 8, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs5635 : b5635.2.all (fun w => decide (numericShortKey w = b5635.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5635 : (mixedCheck b5635 || distinguishes numericPairs b5635) = true := by
  rw [show mixedCheck b5635 = true from (numericMixedCheck_eq b5635).symm.trans (by decide +kernel : numericMixedCheck b5635 = true), Bool.true_or]

private theorem pass5635 : (mixedCheck b5635 || distinguishes numericPairs b5635 || distinguishes (singletonReturnSignature [10,15]) b5635) = true := by
  rw [baseline5635, Bool.true_or]

def b5636 : Bucket := ([3959, 324, 1112], [[7, 6, 5, 5, 4, 3, 1, 1, 1, 1, 1]])

private theorem hs5636 : b5636.2.all (fun w => decide (numericShortKey w = b5636.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5636 : (mixedCheck b5636 || distinguishes numericPairs b5636) = true := by
  rw [show mixedCheck b5636 = true from (numericMixedCheck_eq b5636).symm.trans (by decide +kernel : numericMixedCheck b5636 = true), Bool.true_or]

private theorem pass5636 : (mixedCheck b5636 || distinguishes numericPairs b5636 || distinguishes (singletonReturnSignature [10,15]) b5636) = true := by
  rw [baseline5636, Bool.true_or]

def b5637 : Bucket := ([3960, 322, 1102], [[7, 5, 5, 5, 4, 3, 2, 1, 1, 1, 1]])

private theorem hs5637 : b5637.2.all (fun w => decide (numericShortKey w = b5637.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5637 : (mixedCheck b5637 || distinguishes numericPairs b5637) = true := by
  rw [show mixedCheck b5637 = true from (numericMixedCheck_eq b5637).symm.trans (by decide +kernel : numericMixedCheck b5637 = true), Bool.true_or]

private theorem pass5637 : (mixedCheck b5637 || distinguishes numericPairs b5637 || distinguishes (singletonReturnSignature [10,15]) b5637) = true := by
  rw [baseline5637, Bool.true_or]

def b5638 : Bucket := ([3960, 341, 1223], [[9, 7, 3, 3, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs5638 : b5638.2.all (fun w => decide (numericShortKey w = b5638.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5638 : (mixedCheck b5638 || distinguishes numericPairs b5638) = true := by
  rw [show mixedCheck b5638 = true from (numericMixedCheck_eq b5638).symm.trans (by decide +kernel : numericMixedCheck b5638 = true), Bool.true_or]

private theorem pass5638 : (mixedCheck b5638 || distinguishes numericPairs b5638 || distinguishes (singletonReturnSignature [10,15]) b5638) = true := by
  rw [baseline5638, Bool.true_or]

def b5639 : Bucket := ([3960, 346, 1234], [[9, 9, 5, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs5639 : b5639.2.all (fun w => decide (numericShortKey w = b5639.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5639 : (mixedCheck b5639 || distinguishes numericPairs b5639) = true := by
  rw [show mixedCheck b5639 = true from (numericMixedCheck_eq b5639).symm.trans (by decide +kernel : numericMixedCheck b5639 = true), Bool.true_or]

private theorem pass5639 : (mixedCheck b5639 || distinguishes numericPairs b5639 || distinguishes (singletonReturnSignature [10,15]) b5639) = true := by
  rw [baseline5639, Bool.true_or]

def b5640 : Bucket := ([3961, 345, 1234], [[8, 7, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs5640 : b5640.2.all (fun w => decide (numericShortKey w = b5640.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5640 : (mixedCheck b5640 || distinguishes numericPairs b5640) = true := by
  rw [show mixedCheck b5640 = true from (numericMixedCheck_eq b5640).symm.trans (by decide +kernel : numericMixedCheck b5640 = true), Bool.true_or]

private theorem pass5640 : (mixedCheck b5640 || distinguishes numericPairs b5640 || distinguishes (singletonReturnSignature [10,15]) b5640) = true := by
  rw [baseline5640, Bool.true_or]

def b5641 : Bucket := ([3961, 345, 1255], [[10, 5, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs5641 : b5641.2.all (fun w => decide (numericShortKey w = b5641.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5641 : (mixedCheck b5641 || distinguishes numericPairs b5641) = true := by
  rw [show mixedCheck b5641 = true from (numericMixedCheck_eq b5641).symm.trans (by decide +kernel : numericMixedCheck b5641 = true), Bool.true_or]

private theorem pass5641 : (mixedCheck b5641 || distinguishes numericPairs b5641 || distinguishes (singletonReturnSignature [10,15]) b5641) = true := by
  rw [baseline5641, Bool.true_or]

def b5642 : Bucket := ([3961, 348, 1231], [[8, 6, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5642 : b5642.2.all (fun w => decide (numericShortKey w = b5642.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5642 : (mixedCheck b5642 || distinguishes numericPairs b5642) = true := by
  rw [show mixedCheck b5642 = true from (numericMixedCheck_eq b5642).symm.trans (by decide +kernel : numericMixedCheck b5642 = true), Bool.true_or]

private theorem pass5642 : (mixedCheck b5642 || distinguishes numericPairs b5642 || distinguishes (singletonReturnSignature [10,15]) b5642) = true := by
  rw [baseline5642, Bool.true_or]

def b5643 : Bucket := ([3964, 350, 1258], [[8, 7, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5643 : b5643.2.all (fun w => decide (numericShortKey w = b5643.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5643 : (mixedCheck b5643 || distinguishes numericPairs b5643) = true := by
  rw [show mixedCheck b5643 = true from (numericMixedCheck_eq b5643).symm.trans (by decide +kernel : numericMixedCheck b5643 = true), Bool.true_or]

private theorem pass5643 : (mixedCheck b5643 || distinguishes numericPairs b5643 || distinguishes (singletonReturnSignature [10,15]) b5643) = true := by
  rw [baseline5643, Bool.true_or]

def b5644 : Bucket := ([3965, 344, 1250], [[10, 4, 4, 4, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs5644 : b5644.2.all (fun w => decide (numericShortKey w = b5644.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5644 : (mixedCheck b5644 || distinguishes numericPairs b5644) = true := by
  rw [show mixedCheck b5644 = true from (numericMixedCheck_eq b5644).symm.trans (by decide +kernel : numericMixedCheck b5644 = true), Bool.true_or]

private theorem pass5644 : (mixedCheck b5644 || distinguishes numericPairs b5644 || distinguishes (singletonReturnSignature [10,15]) b5644) = true := by
  rw [baseline5644, Bool.true_or]

def b5645 : Bucket := ([3965, 348, 1240], [[8, 7, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5645 : b5645.2.all (fun w => decide (numericShortKey w = b5645.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5645 : (mixedCheck b5645 || distinguishes numericPairs b5645) = true := by
  rw [show mixedCheck b5645 = true from (numericMixedCheck_eq b5645).symm.trans (by decide +kernel : numericMixedCheck b5645 = true), Bool.true_or]

private theorem pass5645 : (mixedCheck b5645 || distinguishes numericPairs b5645 || distinguishes (singletonReturnSignature [10,15]) b5645) = true := by
  rw [baseline5645, Bool.true_or]

def b5646 : Bucket := ([3965, 351, 1287], [[9, 5, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5646 : b5646.2.all (fun w => decide (numericShortKey w = b5646.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5646 : (mixedCheck b5646 || distinguishes numericPairs b5646) = true := by
  rw [show mixedCheck b5646 = true from (numericMixedCheck_eq b5646).symm.trans (by decide +kernel : numericMixedCheck b5646 = true), Bool.true_or]

private theorem pass5646 : (mixedCheck b5646 || distinguishes numericPairs b5646 || distinguishes (singletonReturnSignature [10,15]) b5646) = true := by
  rw [baseline5646, Bool.true_or]

def b5647 : Bucket := ([3966, 338, 1219], [[8, 4, 4, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs5647 : b5647.2.all (fun w => decide (numericShortKey w = b5647.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5647 : (mixedCheck b5647 || distinguishes numericPairs b5647) = true := by
  rw [show mixedCheck b5647 = true from (numericMixedCheck_eq b5647).symm.trans (by decide +kernel : numericMixedCheck b5647 = true), Bool.true_or]

private theorem pass5647 : (mixedCheck b5647 || distinguishes numericPairs b5647 || distinguishes (singletonReturnSignature [10,15]) b5647) = true := by
  rw [baseline5647, Bool.true_or]

def b5648 : Bucket := ([3966, 344, 1204], [[7, 7, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5648 : b5648.2.all (fun w => decide (numericShortKey w = b5648.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5648 : (mixedCheck b5648 || distinguishes numericPairs b5648) = true := by
  rw [show mixedCheck b5648 = true from (numericMixedCheck_eq b5648).symm.trans (by decide +kernel : numericMixedCheck b5648 = true), Bool.true_or]

private theorem pass5648 : (mixedCheck b5648 || distinguishes numericPairs b5648 || distinguishes (singletonReturnSignature [10,15]) b5648) = true := by
  rw [baseline5648, Bool.true_or]

def b5649 : Bucket := ([3966, 347, 1267], [[10, 5, 5, 5, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5649 : b5649.2.all (fun w => decide (numericShortKey w = b5649.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5649 : (mixedCheck b5649 || distinguishes numericPairs b5649) = true := by
  rw [show mixedCheck b5649 = true from (numericMixedCheck_eq b5649).symm.trans (by decide +kernel : numericMixedCheck b5649 = true), Bool.true_or]

private theorem pass5649 : (mixedCheck b5649 || distinguishes numericPairs b5649 || distinguishes (singletonReturnSignature [10,15]) b5649) = true := by
  rw [baseline5649, Bool.true_or]

def b5650 : Bucket := ([3967, 333, 1157], [[8, 7, 7, 4, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs5650 : b5650.2.all (fun w => decide (numericShortKey w = b5650.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5650 : (mixedCheck b5650 || distinguishes numericPairs b5650) = true := by
  rw [show mixedCheck b5650 = true from (numericMixedCheck_eq b5650).symm.trans (by decide +kernel : numericMixedCheck b5650 = true), Bool.true_or]

private theorem pass5650 : (mixedCheck b5650 || distinguishes numericPairs b5650 || distinguishes (singletonReturnSignature [10,15]) b5650) = true := by
  rw [baseline5650, Bool.true_or]

def b5651 : Bucket := ([3967, 347, 1225], [[8, 5, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5651 : b5651.2.all (fun w => decide (numericShortKey w = b5651.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5651 : (mixedCheck b5651 || distinguishes numericPairs b5651) = true := by
  rw [show mixedCheck b5651 = true from (numericMixedCheck_eq b5651).symm.trans (by decide +kernel : numericMixedCheck b5651 = true), Bool.true_or]

private theorem pass5651 : (mixedCheck b5651 || distinguishes numericPairs b5651 || distinguishes (singletonReturnSignature [10,15]) b5651) = true := by
  rw [baseline5651, Bool.true_or]

def b5652 : Bucket := ([3967, 352, 1286], [[10, 6, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs5652 : b5652.2.all (fun w => decide (numericShortKey w = b5652.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5652 : (mixedCheck b5652 || distinguishes numericPairs b5652) = true := by
  rw [show mixedCheck b5652 = true from (numericMixedCheck_eq b5652).symm.trans (by decide +kernel : numericMixedCheck b5652 = true), Bool.true_or]

private theorem pass5652 : (mixedCheck b5652 || distinguishes numericPairs b5652 || distinguishes (singletonReturnSignature [10,15]) b5652) = true := by
  rw [baseline5652, Bool.true_or]

def b5653 : Bucket := ([3968, 321, 1075], [[8, 7, 5, 4, 3, 3, 3, 2], [8, 8, 7, 4, 3, 2, 2, 1]])

private theorem hs5653 : b5653.2.all (fun w => decide (numericShortKey w = b5653.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5653 : (mixedCheck b5653 || distinguishes numericPairs b5653) = true := by
  rw [show mixedCheck b5653 = true from (numericMixedCheck_eq b5653).symm.trans (by decide +kernel : numericMixedCheck b5653 = true), Bool.true_or]

private theorem pass5653 : (mixedCheck b5653 || distinguishes numericPairs b5653 || distinguishes (singletonReturnSignature [10,15]) b5653) = true := by
  rw [baseline5653, Bool.true_or]

def b5654 : Bucket := ([3968, 326, 1112], [[7, 5, 5, 5, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs5654 : b5654.2.all (fun w => decide (numericShortKey w = b5654.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5654 : (mixedCheck b5654 || distinguishes numericPairs b5654) = true := by
  rw [show mixedCheck b5654 = true from (numericMixedCheck_eq b5654).symm.trans (by decide +kernel : numericMixedCheck b5654 = true), Bool.true_or]

private theorem pass5654 : (mixedCheck b5654 || distinguishes numericPairs b5654 || distinguishes (singletonReturnSignature [10,15]) b5654) = true := by
  rw [baseline5654, Bool.true_or]

def b5655 : Bucket := ([3968, 327, 1106], [[8, 7, 7, 4, 2, 2, 2, 2, 1]])

private theorem hs5655 : b5655.2.all (fun w => decide (numericShortKey w = b5655.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5655 : (mixedCheck b5655 || distinguishes numericPairs b5655) = true := by
  rw [show mixedCheck b5655 = true from (numericMixedCheck_eq b5655).symm.trans (by decide +kernel : numericMixedCheck b5655 = true), Bool.true_or]

private theorem pass5655 : (mixedCheck b5655 || distinguishes numericPairs b5655 || distinguishes (singletonReturnSignature [10,15]) b5655) = true := by
  rw [baseline5655, Bool.true_or]

def b5656 : Bucket := ([3968, 330, 1146], [[7, 7, 5, 5, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs5656 : b5656.2.all (fun w => decide (numericShortKey w = b5656.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5656 : (mixedCheck b5656 || distinguishes numericPairs b5656) = true := by
  rw [show mixedCheck b5656 = true from (numericMixedCheck_eq b5656).symm.trans (by decide +kernel : numericMixedCheck b5656 = true), Bool.true_or]

private theorem pass5656 : (mixedCheck b5656 || distinguishes numericPairs b5656 || distinguishes (singletonReturnSignature [10,15]) b5656) = true := by
  rw [baseline5656, Bool.true_or]

def b5657 : Bucket := ([3968, 331, 1149], [[7, 7, 5, 3, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs5657 : b5657.2.all (fun w => decide (numericShortKey w = b5657.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5657 : (mixedCheck b5657 || distinguishes numericPairs b5657) = true := by
  rw [show mixedCheck b5657 = true from (numericMixedCheck_eq b5657).symm.trans (by decide +kernel : numericMixedCheck b5657 = true), Bool.true_or]

private theorem pass5657 : (mixedCheck b5657 || distinguishes numericPairs b5657 || distinguishes (singletonReturnSignature [10,15]) b5657) = true := by
  rw [baseline5657, Bool.true_or]

def b5658 : Bucket := ([3968, 347, 1269], [[10, 5, 5, 4, 4, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5658 : b5658.2.all (fun w => decide (numericShortKey w = b5658.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5658 : (mixedCheck b5658 || distinguishes numericPairs b5658) = true := by
  rw [show mixedCheck b5658 = true from (numericMixedCheck_eq b5658).symm.trans (by decide +kernel : numericMixedCheck b5658 = true), Bool.true_or]

private theorem pass5658 : (mixedCheck b5658 || distinguishes numericPairs b5658 || distinguishes (singletonReturnSignature [10,15]) b5658) = true := by
  rw [baseline5658, Bool.true_or]

def b5659 : Bucket := ([3969, 327, 1142], [[8, 6, 4, 4, 4, 4, 1, 1, 1, 1, 1]])

private theorem hs5659 : b5659.2.all (fun w => decide (numericShortKey w = b5659.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5659 : (mixedCheck b5659 || distinguishes numericPairs b5659) = true := by
  rw [show mixedCheck b5659 = true from (numericMixedCheck_eq b5659).symm.trans (by decide +kernel : numericMixedCheck b5659 = true), Bool.true_or]

private theorem pass5659 : (mixedCheck b5659 || distinguishes numericPairs b5659 || distinguishes (singletonReturnSignature [10,15]) b5659) = true := by
  rw [baseline5659, Bool.true_or]

def b5660 : Bucket := ([3969, 330, 1132], [[8, 8, 4, 4, 4, 2, 2, 2, 1]])

private theorem hs5660 : b5660.2.all (fun w => decide (numericShortKey w = b5660.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5660 : (mixedCheck b5660 || distinguishes numericPairs b5660) = true := by
  rw [show mixedCheck b5660 = true from (numericMixedCheck_eq b5660).symm.trans (by decide +kernel : numericMixedCheck b5660 = true), Bool.true_or]

private theorem pass5660 : (mixedCheck b5660 || distinguishes numericPairs b5660 || distinguishes (singletonReturnSignature [10,15]) b5660) = true := by
  rw [baseline5660, Bool.true_or]

def b5661 : Bucket := ([3971, 329, 1126], [[7, 7, 5, 3, 3, 3, 2, 2, 2, 1]])

private theorem hs5661 : b5661.2.all (fun w => decide (numericShortKey w = b5661.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5661 : (mixedCheck b5661 || distinguishes numericPairs b5661) = true := by
  rw [show mixedCheck b5661 = true from (numericMixedCheck_eq b5661).symm.trans (by decide +kernel : numericMixedCheck b5661 = true), Bool.true_or]

private theorem pass5661 : (mixedCheck b5661 || distinguishes numericPairs b5661 || distinguishes (singletonReturnSignature [10,15]) b5661) = true := by
  rw [baseline5661, Bool.true_or]

def b5662 : Bucket := ([3971, 332, 1158], [[8, 8, 4, 4, 4, 3, 1, 1, 1, 1]])

private theorem hs5662 : b5662.2.all (fun w => decide (numericShortKey w = b5662.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5662 : (mixedCheck b5662 || distinguishes numericPairs b5662) = true := by
  rw [show mixedCheck b5662 = true from (numericMixedCheck_eq b5662).symm.trans (by decide +kernel : numericMixedCheck b5662 = true), Bool.true_or]

private theorem pass5662 : (mixedCheck b5662 || distinguishes numericPairs b5662 || distinguishes (singletonReturnSignature [10,15]) b5662) = true := by
  rw [baseline5662, Bool.true_or]

def b5663 : Bucket := ([3972, 348, 1258], [[8, 6, 5, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs5663 : b5663.2.all (fun w => decide (numericShortKey w = b5663.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5663 : (mixedCheck b5663 || distinguishes numericPairs b5663) = true := by
  rw [show mixedCheck b5663 = true from (numericMixedCheck_eq b5663).symm.trans (by decide +kernel : numericMixedCheck b5663 = true), Bool.true_or]

private theorem pass5663 : (mixedCheck b5663 || distinguishes numericPairs b5663 || distinguishes (singletonReturnSignature [10,15]) b5663) = true := by
  rw [baseline5663, Bool.true_or]

def b5664 : Bucket := ([3973, 357, 1285], [[10, 7, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5664 : b5664.2.all (fun w => decide (numericShortKey w = b5664.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5664 : (mixedCheck b5664 || distinguishes numericPairs b5664) = true := by
  rw [show mixedCheck b5664 = true from (numericMixedCheck_eq b5664).symm.trans (by decide +kernel : numericMixedCheck b5664 = true), Bool.true_or]

private theorem pass5664 : (mixedCheck b5664 || distinguishes numericPairs b5664 || distinguishes (singletonReturnSignature [10,15]) b5664) = true := by
  rw [baseline5664, Bool.true_or]

def b5665 : Bucket := ([3974, 327, 1118], [[8, 8, 7, 4, 2, 2, 2, 1, 1]])

private theorem hs5665 : b5665.2.all (fun w => decide (numericShortKey w = b5665.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5665 : (mixedCheck b5665 || distinguishes numericPairs b5665) = true := by
  rw [show mixedCheck b5665 = true from (numericMixedCheck_eq b5665).symm.trans (by decide +kernel : numericMixedCheck b5665 = true), Bool.true_or]

private theorem pass5665 : (mixedCheck b5665 || distinguishes numericPairs b5665 || distinguishes (singletonReturnSignature [10,15]) b5665) = true := by
  rw [baseline5665, Bool.true_or]

def b5666 : Bucket := ([3975, 326, 1105], [[7, 7, 7, 4, 3, 2, 2, 1, 1, 1]])

private theorem hs5666 : b5666.2.all (fun w => decide (numericShortKey w = b5666.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5666 : (mixedCheck b5666 || distinguishes numericPairs b5666) = true := by
  rw [show mixedCheck b5666 = true from (numericMixedCheck_eq b5666).symm.trans (by decide +kernel : numericMixedCheck b5666 = true), Bool.true_or]

private theorem pass5666 : (mixedCheck b5666 || distinguishes numericPairs b5666 || distinguishes (singletonReturnSignature [10,15]) b5666) = true := by
  rw [baseline5666, Bool.true_or]

def b5667 : Bucket := ([3975, 338, 1191], [[7, 5, 5, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs5667 : b5667.2.all (fun w => decide (numericShortKey w = b5667.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5667 : (mixedCheck b5667 || distinguishes numericPairs b5667) = true := by
  rw [show mixedCheck b5667 = true from (numericMixedCheck_eq b5667).symm.trans (by decide +kernel : numericMixedCheck b5667 = true), Bool.true_or]

private theorem pass5667 : (mixedCheck b5667 || distinguishes numericPairs b5667 || distinguishes (singletonReturnSignature [10,15]) b5667) = true := by
  rw [baseline5667, Bool.true_or]

def b5668 : Bucket := ([3975, 342, 1196], [[7, 7, 6, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs5668 : b5668.2.all (fun w => decide (numericShortKey w = b5668.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5668 : (mixedCheck b5668 || distinguishes numericPairs b5668) = true := by
  rw [show mixedCheck b5668 = true from (numericMixedCheck_eq b5668).symm.trans (by decide +kernel : numericMixedCheck b5668 = true), Bool.true_or]

private theorem pass5668 : (mixedCheck b5668 || distinguishes numericPairs b5668 || distinguishes (singletonReturnSignature [10,15]) b5668) = true := by
  rw [baseline5668, Bool.true_or]

def b5669 : Bucket := ([3976, 341, 1196], [[8, 8, 6, 4, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5669 : b5669.2.all (fun w => decide (numericShortKey w = b5669.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5669 : (mixedCheck b5669 || distinguishes numericPairs b5669) = true := by
  rw [show mixedCheck b5669 = true from (numericMixedCheck_eq b5669).symm.trans (by decide +kernel : numericMixedCheck b5669 = true), Bool.true_or]

private theorem pass5669 : (mixedCheck b5669 || distinguishes numericPairs b5669 || distinguishes (singletonReturnSignature [10,15]) b5669) = true := by
  rw [baseline5669, Bool.true_or]

def b5670 : Bucket := ([3977, 333, 1148], [[7, 6, 5, 3, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs5670 : b5670.2.all (fun w => decide (numericShortKey w = b5670.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5670 : (mixedCheck b5670 || distinguishes numericPairs b5670) = true := by
  rw [show mixedCheck b5670 = true from (numericMixedCheck_eq b5670).symm.trans (by decide +kernel : numericMixedCheck b5670 = true), Bool.true_or]

private theorem pass5670 : (mixedCheck b5670 || distinguishes numericPairs b5670 || distinguishes (singletonReturnSignature [10,15]) b5670) = true := by
  rw [baseline5670, Bool.true_or]

def b5671 : Bucket := ([3977, 351, 1286], [[9, 6, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5671 : b5671.2.all (fun w => decide (numericShortKey w = b5671.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5671 : (mixedCheck b5671 || distinguishes numericPairs b5671) = true := by
  rw [show mixedCheck b5671 = true from (numericMixedCheck_eq b5671).symm.trans (by decide +kernel : numericMixedCheck b5671 = true), Bool.true_or]

private theorem pass5671 : (mixedCheck b5671 || distinguishes numericPairs b5671 || distinguishes (singletonReturnSignature [10,15]) b5671) = true := by
  rw [baseline5671, Bool.true_or]

def b5672 : Bucket := ([3978, 315, 1050], [[7, 6, 5, 5, 4, 3, 2, 2, 1]])

private theorem hs5672 : b5672.2.all (fun w => decide (numericShortKey w = b5672.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5672 : (mixedCheck b5672 || distinguishes numericPairs b5672) = true := by
  rw [show mixedCheck b5672 = true from (numericMixedCheck_eq b5672).symm.trans (by decide +kernel : numericMixedCheck b5672 = true), Bool.true_or]

private theorem pass5672 : (mixedCheck b5672 || distinguishes numericPairs b5672 || distinguishes (singletonReturnSignature [10,15]) b5672) = true := by
  rw [baseline5672, Bool.true_or]

def b5673 : Bucket := ([3978, 341, 1203], [[7, 5, 5, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5673 : b5673.2.all (fun w => decide (numericShortKey w = b5673.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5673 : (mixedCheck b5673 || distinguishes numericPairs b5673) = true := by
  rw [show mixedCheck b5673 = true from (numericMixedCheck_eq b5673).symm.trans (by decide +kernel : numericMixedCheck b5673 = true), Bool.true_or]

private theorem pass5673 : (mixedCheck b5673 || distinguishes numericPairs b5673 || distinguishes (singletonReturnSignature [10,15]) b5673) = true := by
  rw [baseline5673, Bool.true_or]

def b5674 : Bucket := ([3979, 346, 1223], [[10, 8, 4, 2, 2, 2, 2, 2, 2, 1], [10, 9, 3, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs5674 : b5674.2.all (fun w => decide (numericShortKey w = b5674.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5674 : (mixedCheck b5674 || distinguishes numericPairs b5674) = true := by
  rw [show mixedCheck b5674 = true from (numericMixedCheck_eq b5674).symm.trans (by decide +kernel : numericMixedCheck b5674 = true), Bool.true_or]

private theorem pass5674 : (mixedCheck b5674 || distinguishes numericPairs b5674 || distinguishes (singletonReturnSignature [10,15]) b5674) = true := by
  rw [baseline5674, Bool.true_or]

def b5675 : Bucket := ([3980, 329, 1136], [[6, 6, 5, 4, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs5675 : b5675.2.all (fun w => decide (numericShortKey w = b5675.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5675 : (mixedCheck b5675 || distinguishes numericPairs b5675) = true := by
  rw [show mixedCheck b5675 = true from (numericMixedCheck_eq b5675).symm.trans (by decide +kernel : numericMixedCheck b5675 = true), Bool.true_or]

private theorem pass5675 : (mixedCheck b5675 || distinguishes numericPairs b5675 || distinguishes (singletonReturnSignature [10,15]) b5675) = true := by
  rw [baseline5675, Bool.true_or]

def b5676 : Bucket := ([3980, 343, 1191], [[7, 6, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5676 : b5676.2.all (fun w => decide (numericShortKey w = b5676.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5676 : (mixedCheck b5676 || distinguishes numericPairs b5676) = true := by
  rw [show mixedCheck b5676 = true from (numericMixedCheck_eq b5676).symm.trans (by decide +kernel : numericMixedCheck b5676 = true), Bool.true_or]

private theorem pass5676 : (mixedCheck b5676 || distinguishes numericPairs b5676 || distinguishes (singletonReturnSignature [10,15]) b5676) = true := by
  rw [baseline5676, Bool.true_or]

def b5677 : Bucket := ([3980, 346, 1219], [[7, 7, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5677 : b5677.2.all (fun w => decide (numericShortKey w = b5677.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5677 : (mixedCheck b5677 || distinguishes numericPairs b5677) = true := by
  rw [show mixedCheck b5677 = true from (numericMixedCheck_eq b5677).symm.trans (by decide +kernel : numericMixedCheck b5677 = true), Bool.true_or]

private theorem pass5677 : (mixedCheck b5677 || distinguishes numericPairs b5677 || distinguishes (singletonReturnSignature [10,15]) b5677) = true := by
  rw [baseline5677, Bool.true_or]

def b5678 : Bucket := ([3981, 324, 1104], [[9, 6, 4, 3, 3, 3, 3, 3, 1], [9, 8, 8, 3, 2, 2, 1, 1, 1]])

private theorem hs5678 : b5678.2.all (fun w => decide (numericShortKey w = b5678.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5678 : (mixedCheck b5678 || distinguishes numericPairs b5678) = true := by
  rw [show mixedCheck b5678 = true from (numericMixedCheck_eq b5678).symm.trans (by decide +kernel : numericMixedCheck b5678 = true), Bool.true_or]

private theorem pass5678 : (mixedCheck b5678 || distinguishes numericPairs b5678 || distinguishes (singletonReturnSignature [10,15]) b5678) = true := by
  rw [baseline5678, Bool.true_or]

def b5679 : Bucket := ([3981, 339, 1182], [[7, 7, 6, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs5679 : b5679.2.all (fun w => decide (numericShortKey w = b5679.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5679 : (mixedCheck b5679 || distinguishes numericPairs b5679) = true := by
  rw [show mixedCheck b5679 = true from (numericMixedCheck_eq b5679).symm.trans (by decide +kernel : numericMixedCheck b5679 = true), Bool.true_or]

private theorem pass5679 : (mixedCheck b5679 || distinguishes numericPairs b5679 || distinguishes (singletonReturnSignature [10,15]) b5679) = true := by
  rw [baseline5679, Bool.true_or]

def b5680 : Bucket := ([3981, 340, 1200], [[7, 5, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5680 : b5680.2.all (fun w => decide (numericShortKey w = b5680.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5680 : (mixedCheck b5680 || distinguishes numericPairs b5680) = true := by
  rw [show mixedCheck b5680 = true from (numericMixedCheck_eq b5680).symm.trans (by decide +kernel : numericMixedCheck b5680 = true), Bool.true_or]

private theorem pass5680 : (mixedCheck b5680 || distinguishes numericPairs b5680 || distinguishes (singletonReturnSignature [10,15]) b5680) = true := by
  rw [baseline5680, Bool.true_or]

def b5681 : Bucket := ([3982, 330, 1142], [[7, 7, 4, 3, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs5681 : b5681.2.all (fun w => decide (numericShortKey w = b5681.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5681 : (mixedCheck b5681 || distinguishes numericPairs b5681) = true := by
  rw [show mixedCheck b5681 = true from (numericMixedCheck_eq b5681).symm.trans (by decide +kernel : numericMixedCheck b5681 = true), Bool.true_or]

private theorem pass5681 : (mixedCheck b5681 || distinguishes numericPairs b5681 || distinguishes (singletonReturnSignature [10,15]) b5681) = true := by
  rw [baseline5681, Bool.true_or]

def b5682 : Bucket := ([3984, 324, 1112], [[8, 7, 6, 6, 2, 2, 1, 1, 1, 1]])

private theorem hs5682 : b5682.2.all (fun w => decide (numericShortKey w = b5682.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5682 : (mixedCheck b5682 || distinguishes numericPairs b5682) = true := by
  rw [show mixedCheck b5682 = true from (numericMixedCheck_eq b5682).symm.trans (by decide +kernel : numericMixedCheck b5682 = true), Bool.true_or]

private theorem pass5682 : (mixedCheck b5682 || distinguishes numericPairs b5682 || distinguishes (singletonReturnSignature [10,15]) b5682) = true := by
  rw [baseline5682, Bool.true_or]

def b5683 : Bucket := ([3985, 330, 1120], [[8, 7, 6, 4, 2, 2, 2, 2, 2]])

private theorem hs5683 : b5683.2.all (fun w => decide (numericShortKey w = b5683.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5683 : (mixedCheck b5683 || distinguishes numericPairs b5683) = true := by
  rw [show mixedCheck b5683 = true from (numericMixedCheck_eq b5683).symm.trans (by decide +kernel : numericMixedCheck b5683 = true), Bool.true_or]

private theorem pass5683 : (mixedCheck b5683 || distinguishes numericPairs b5683 || distinguishes (singletonReturnSignature [10,15]) b5683) = true := by
  rw [baseline5683, Bool.true_or]

def b5684 : Bucket := ([3985, 345, 1242], [[10, 5, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs5684 : b5684.2.all (fun w => decide (numericShortKey w = b5684.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5684 : (mixedCheck b5684 || distinguishes numericPairs b5684) = true := by
  rw [show mixedCheck b5684 = true from (numericMixedCheck_eq b5684).symm.trans (by decide +kernel : numericMixedCheck b5684 = true), Bool.true_or]

private theorem pass5684 : (mixedCheck b5684 || distinguishes numericPairs b5684 || distinguishes (singletonReturnSignature [10,15]) b5684) = true := by
  rw [baseline5684, Bool.true_or]

def b5685 : Bucket := ([3985, 350, 1288], [[10, 4, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs5685 : b5685.2.all (fun w => decide (numericShortKey w = b5685.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5685 : (mixedCheck b5685 || distinguishes numericPairs b5685) = true := by
  rw [show mixedCheck b5685 = true from (numericMixedCheck_eq b5685).symm.trans (by decide +kernel : numericMixedCheck b5685 = true), Bool.true_or]

private theorem pass5685 : (mixedCheck b5685 || distinguishes numericPairs b5685 || distinguishes (singletonReturnSignature [10,15]) b5685) = true := by
  rw [baseline5685, Bool.true_or]

def b5686 : Bucket := ([3986, 337, 1181], [[7, 7, 5, 5, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs5686 : b5686.2.all (fun w => decide (numericShortKey w = b5686.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5686 : (mixedCheck b5686 || distinguishes numericPairs b5686) = true := by
  rw [show mixedCheck b5686 = true from (numericMixedCheck_eq b5686).symm.trans (by decide +kernel : numericMixedCheck b5686 = true), Bool.true_or]

private theorem pass5686 : (mixedCheck b5686 || distinguishes numericPairs b5686 || distinguishes (singletonReturnSignature [10,15]) b5686) = true := by
  rw [baseline5686, Bool.true_or]

def b5687 : Bucket := ([3987, 319, 1086], [[7, 6, 4, 4, 4, 3, 3, 2, 1, 1]])

private theorem hs5687 : b5687.2.all (fun w => decide (numericShortKey w = b5687.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5687 : (mixedCheck b5687 || distinguishes numericPairs b5687) = true := by
  rw [show mixedCheck b5687 = true from (numericMixedCheck_eq b5687).symm.trans (by decide +kernel : numericMixedCheck b5687 = true), Bool.true_or]

private theorem pass5687 : (mixedCheck b5687 || distinguishes numericPairs b5687 || distinguishes (singletonReturnSignature [10,15]) b5687) = true := by
  rw [baseline5687, Bool.true_or]

def b5688 : Bucket := ([3987, 328, 1115], [[8, 8, 5, 3, 3, 3, 3, 1, 1]])

private theorem hs5688 : b5688.2.all (fun w => decide (numericShortKey w = b5688.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5688 : (mixedCheck b5688 || distinguishes numericPairs b5688) = true := by
  rw [show mixedCheck b5688 = true from (numericMixedCheck_eq b5688).symm.trans (by decide +kernel : numericMixedCheck b5688 = true), Bool.true_or]

private theorem pass5688 : (mixedCheck b5688 || distinguishes numericPairs b5688 || distinguishes (singletonReturnSignature [10,15]) b5688) = true := by
  rw [baseline5688, Bool.true_or]

def b5689 : Bucket := ([3987, 330, 1142], [[7, 7, 6, 4, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs5689 : b5689.2.all (fun w => decide (numericShortKey w = b5689.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5689 : (mixedCheck b5689 || distinguishes numericPairs b5689) = true := by
  rw [show mixedCheck b5689 = true from (numericMixedCheck_eq b5689).symm.trans (by decide +kernel : numericMixedCheck b5689 = true), Bool.true_or]

private theorem pass5689 : (mixedCheck b5689 || distinguishes numericPairs b5689 || distinguishes (singletonReturnSignature [10,15]) b5689) = true := by
  rw [baseline5689, Bool.true_or]

def b5690 : Bucket := ([3987, 353, 1276], [[9, 6, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5690 : b5690.2.all (fun w => decide (numericShortKey w = b5690.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5690 : (mixedCheck b5690 || distinguishes numericPairs b5690) = true := by
  rw [show mixedCheck b5690 = true from (numericMixedCheck_eq b5690).symm.trans (by decide +kernel : numericMixedCheck b5690 = true), Bool.true_or]

private theorem pass5690 : (mixedCheck b5690 || distinguishes numericPairs b5690 || distinguishes (singletonReturnSignature [10,15]) b5690) = true := by
  rw [baseline5690, Bool.true_or]

def b5691 : Bucket := ([3987, 356, 1279], [[10, 8, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5691 : b5691.2.all (fun w => decide (numericShortKey w = b5691.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5691 : (mixedCheck b5691 || distinguishes numericPairs b5691) = true := by
  rw [show mixedCheck b5691 = true from (numericMixedCheck_eq b5691).symm.trans (by decide +kernel : numericMixedCheck b5691 = true), Bool.true_or]

private theorem pass5691 : (mixedCheck b5691 || distinguishes numericPairs b5691 || distinguishes (singletonReturnSignature [10,15]) b5691) = true := by
  rw [baseline5691, Bool.true_or]

def b5692 : Bucket := ([3988, 336, 1182], [[7, 5, 5, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs5692 : b5692.2.all (fun w => decide (numericShortKey w = b5692.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5692 : (mixedCheck b5692 || distinguishes numericPairs b5692) = true := by
  rw [show mixedCheck b5692 = true from (numericMixedCheck_eq b5692).symm.trans (by decide +kernel : numericMixedCheck b5692 = true), Bool.true_or]

private theorem pass5692 : (mixedCheck b5692 || distinguishes numericPairs b5692 || distinguishes (singletonReturnSignature [10,15]) b5692) = true := by
  rw [baseline5692, Bool.true_or]

def b5693 : Bucket := ([3989, 326, 1130], [[8, 5, 5, 3, 3, 3, 3, 2, 2, 1]])

private theorem hs5693 : b5693.2.all (fun w => decide (numericShortKey w = b5693.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5693 : (mixedCheck b5693 || distinguishes numericPairs b5693) = true := by
  rw [show mixedCheck b5693 = true from (numericMixedCheck_eq b5693).symm.trans (by decide +kernel : numericMixedCheck b5693 = true), Bool.true_or]

private theorem pass5693 : (mixedCheck b5693 || distinguishes numericPairs b5693 || distinguishes (singletonReturnSignature [10,15]) b5693) = true := by
  rw [baseline5693, Bool.true_or]

def b5694 : Bucket := ([3989, 340, 1203], [[7, 5, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5694 : b5694.2.all (fun w => decide (numericShortKey w = b5694.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5694 : (mixedCheck b5694 || distinguishes numericPairs b5694) = true := by
  rw [show mixedCheck b5694 = true from (numericMixedCheck_eq b5694).symm.trans (by decide +kernel : numericMixedCheck b5694 = true), Bool.true_or]

private theorem pass5694 : (mixedCheck b5694 || distinguishes numericPairs b5694 || distinguishes (singletonReturnSignature [10,15]) b5694) = true := by
  rw [baseline5694, Bool.true_or]

def b5695 : Bucket := ([3990, 320, 1101], [[8, 5, 4, 4, 4, 4, 2, 2, 1, 1]])

private theorem hs5695 : b5695.2.all (fun w => decide (numericShortKey w = b5695.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5695 : (mixedCheck b5695 || distinguishes numericPairs b5695) = true := by
  rw [show mixedCheck b5695 = true from (numericMixedCheck_eq b5695).symm.trans (by decide +kernel : numericMixedCheck b5695 = true), Bool.true_or]

private theorem pass5695 : (mixedCheck b5695 || distinguishes numericPairs b5695 || distinguishes (singletonReturnSignature [10,15]) b5695) = true := by
  rw [baseline5695, Bool.true_or]

def b5696 : Bucket := ([3990, 325, 1127], [[9, 5, 5, 5, 3, 3, 3, 1, 1], [9, 7, 7, 4, 4, 1, 1, 1, 1]])

private theorem hs5696 : b5696.2.all (fun w => decide (numericShortKey w = b5696.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5696 : (mixedCheck b5696 || distinguishes numericPairs b5696) = true := by
  rw [show mixedCheck b5696 = true from (numericMixedCheck_eq b5696).symm.trans (by decide +kernel : numericMixedCheck b5696 = true), Bool.true_or]

private theorem pass5696 : (mixedCheck b5696 || distinguishes numericPairs b5696 || distinguishes (singletonReturnSignature [10,15]) b5696) = true := by
  rw [baseline5696, Bool.true_or]

def b5697 : Bucket := ([3990, 337, 1192], [[7, 5, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs5697 : b5697.2.all (fun w => decide (numericShortKey w = b5697.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5697 : (mixedCheck b5697 || distinguishes numericPairs b5697) = true := by
  rw [show mixedCheck b5697 = true from (numericMixedCheck_eq b5697).symm.trans (by decide +kernel : numericMixedCheck b5697 = true), Bool.true_or]

private theorem pass5697 : (mixedCheck b5697 || distinguishes numericPairs b5697 || distinguishes (singletonReturnSignature [10,15]) b5697) = true := by
  rw [baseline5697, Bool.true_or]

def b5698 : Bucket := ([3990, 347, 1232], [[9, 9, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5698 : b5698.2.all (fun w => decide (numericShortKey w = b5698.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5698 : (mixedCheck b5698 || distinguishes numericPairs b5698) = true := by
  rw [show mixedCheck b5698 = true from (numericMixedCheck_eq b5698).symm.trans (by decide +kernel : numericMixedCheck b5698 = true), Bool.true_or]

private theorem pass5698 : (mixedCheck b5698 || distinguishes numericPairs b5698 || distinguishes (singletonReturnSignature [10,15]) b5698) = true := by
  rw [baseline5698, Bool.true_or]

def b5699 : Bucket := ([3991, 340, 1199], [[10, 5, 4, 4, 2, 2, 2, 2, 2, 2], [10, 10, 4, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs5699 : b5699.2.all (fun w => decide (numericShortKey w = b5699.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5699 : (mixedCheck b5699 || distinguishes numericPairs b5699) = true := by
  rw [show mixedCheck b5699 = true from (numericMixedCheck_eq b5699).symm.trans (by decide +kernel : numericMixedCheck b5699 = true), Bool.true_or]

private theorem pass5699 : (mixedCheck b5699 || distinguishes numericPairs b5699 || distinguishes (singletonReturnSignature [10,15]) b5699) = true := by
  rw [baseline5699, Bool.true_or]

def b5700 : Bucket := ([3991, 347, 1215], [[8, 6, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5700 : b5700.2.all (fun w => decide (numericShortKey w = b5700.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5700 : (mixedCheck b5700 || distinguishes numericPairs b5700) = true := by
  rw [show mixedCheck b5700 = true from (numericMixedCheck_eq b5700).symm.trans (by decide +kernel : numericMixedCheck b5700 = true), Bool.true_or]

private theorem pass5700 : (mixedCheck b5700 || distinguishes numericPairs b5700 || distinguishes (singletonReturnSignature [10,15]) b5700) = true := by
  rw [baseline5700, Bool.true_or]

def b5701 : Bucket := ([3995, 339, 1225], [[9, 5, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs5701 : b5701.2.all (fun w => decide (numericShortKey w = b5701.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5701 : (mixedCheck b5701 || distinguishes numericPairs b5701) = true := by
  rw [show mixedCheck b5701 = true from (numericMixedCheck_eq b5701).symm.trans (by decide +kernel : numericMixedCheck b5701 = true), Bool.true_or]

private theorem pass5701 : (mixedCheck b5701 || distinguishes numericPairs b5701 || distinguishes (singletonReturnSignature [10,15]) b5701) = true := by
  rw [baseline5701, Bool.true_or]

def b5702 : Bucket := ([3995, 345, 1265], [[9, 4, 4, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs5702 : b5702.2.all (fun w => decide (numericShortKey w = b5702.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5702 : (mixedCheck b5702 || distinguishes numericPairs b5702) = true := by
  rw [show mixedCheck b5702 = true from (numericMixedCheck_eq b5702).symm.trans (by decide +kernel : numericMixedCheck b5702 = true), Bool.true_or]

private theorem pass5702 : (mixedCheck b5702 || distinguishes numericPairs b5702 || distinguishes (singletonReturnSignature [10,15]) b5702) = true := by
  rw [baseline5702, Bool.true_or]

def b5703 : Bucket := ([3995, 346, 1225], [[10, 8, 3, 3, 2, 2, 2, 2, 2, 1], [10, 9, 4, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs5703 : b5703.2.all (fun w => decide (numericShortKey w = b5703.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5703 : (mixedCheck b5703 || distinguishes numericPairs b5703) = true := by
  rw [show mixedCheck b5703 = true from (numericMixedCheck_eq b5703).symm.trans (by decide +kernel : numericMixedCheck b5703 = true), Bool.true_or]

private theorem pass5703 : (mixedCheck b5703 || distinguishes numericPairs b5703 || distinguishes (singletonReturnSignature [10,15]) b5703) = true := by
  rw [baseline5703, Bool.true_or]

def b5704 : Bucket := ([3995, 350, 1270], [[9, 5, 5, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5704 : b5704.2.all (fun w => decide (numericShortKey w = b5704.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5704 : (mixedCheck b5704 || distinguishes numericPairs b5704) = true := by
  rw [show mixedCheck b5704 = true from (numericMixedCheck_eq b5704).symm.trans (by decide +kernel : numericMixedCheck b5704 = true), Bool.true_or]

private theorem pass5704 : (mixedCheck b5704 || distinguishes numericPairs b5704 || distinguishes (singletonReturnSignature [10,15]) b5704) = true := by
  rw [baseline5704, Bool.true_or]

def b5705 : Bucket := ([3996, 321, 1092], [[7, 6, 4, 4, 3, 3, 3, 2, 2, 1]])

private theorem hs5705 : b5705.2.all (fun w => decide (numericShortKey w = b5705.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5705 : (mixedCheck b5705 || distinguishes numericPairs b5705) = true := by
  rw [show mixedCheck b5705 = true from (numericMixedCheck_eq b5705).symm.trans (by decide +kernel : numericMixedCheck b5705 = true), Bool.true_or]

private theorem pass5705 : (mixedCheck b5705 || distinguishes numericPairs b5705 || distinguishes (singletonReturnSignature [10,15]) b5705) = true := by
  rw [baseline5705, Bool.true_or]

def b5706 : Bucket := ([3996, 323, 1088], [[7, 7, 6, 4, 3, 3, 2, 2, 1]])

private theorem hs5706 : b5706.2.all (fun w => decide (numericShortKey w = b5706.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5706 : (mixedCheck b5706 || distinguishes numericPairs b5706) = true := by
  rw [show mixedCheck b5706 = true from (numericMixedCheck_eq b5706).symm.trans (by decide +kernel : numericMixedCheck b5706 = true), Bool.true_or]

private theorem pass5706 : (mixedCheck b5706 || distinguishes numericPairs b5706 || distinguishes (singletonReturnSignature [10,15]) b5706) = true := by
  rw [baseline5706, Bool.true_or]

def b5707 : Bucket := ([3996, 341, 1230], [[10, 5, 3, 3, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs5707 : b5707.2.all (fun w => decide (numericShortKey w = b5707.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5707 : (mixedCheck b5707 || distinguishes numericPairs b5707) = true := by
  rw [show mixedCheck b5707 = true from (numericMixedCheck_eq b5707).symm.trans (by decide +kernel : numericMixedCheck b5707 = true), Bool.true_or]

private theorem pass5707 : (mixedCheck b5707 || distinguishes numericPairs b5707 || distinguishes (singletonReturnSignature [10,15]) b5707) = true := by
  rw [baseline5707, Bool.true_or]

def b5708 : Bucket := ([3996, 354, 1274], [[9, 8, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5708 : b5708.2.all (fun w => decide (numericShortKey w = b5708.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5708 : (mixedCheck b5708 || distinguishes numericPairs b5708) = true := by
  rw [show mixedCheck b5708 = true from (numericMixedCheck_eq b5708).symm.trans (by decide +kernel : numericMixedCheck b5708 = true), Bool.true_or]

private theorem pass5708 : (mixedCheck b5708 || distinguishes numericPairs b5708 || distinguishes (singletonReturnSignature [10,15]) b5708) = true := by
  rw [baseline5708, Bool.true_or]

def b5709 : Bucket := ([3996, 357, 1313], [[10, 6, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5709 : b5709.2.all (fun w => decide (numericShortKey w = b5709.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5709 : (mixedCheck b5709 || distinguishes numericPairs b5709) = true := by
  rw [show mixedCheck b5709 = true from (numericMixedCheck_eq b5709).symm.trans (by decide +kernel : numericMixedCheck b5709 = true), Bool.true_or]

private theorem pass5709 : (mixedCheck b5709 || distinguishes numericPairs b5709 || distinguishes (singletonReturnSignature [10,15]) b5709) = true := by
  rw [baseline5709, Bool.true_or]

def b5710 : Bucket := ([3997, 323, 1103], [[8, 6, 4, 4, 3, 3, 3, 2, 2]])

private theorem hs5710 : b5710.2.all (fun w => decide (numericShortKey w = b5710.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5710 : (mixedCheck b5710 || distinguishes numericPairs b5710) = true := by
  rw [show mixedCheck b5710 = true from (numericMixedCheck_eq b5710).symm.trans (by decide +kernel : numericMixedCheck b5710 = true), Bool.true_or]

private theorem pass5710 : (mixedCheck b5710 || distinguishes numericPairs b5710 || distinguishes (singletonReturnSignature [10,15]) b5710) = true := by
  rw [baseline5710, Bool.true_or]

def b5711 : Bucket := ([3998, 316, 1072], [[8, 7, 5, 5, 5, 2, 1, 1, 1]])

private theorem hs5711 : b5711.2.all (fun w => decide (numericShortKey w = b5711.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5711 : (mixedCheck b5711 || distinguishes numericPairs b5711) = true := by
  rw [show mixedCheck b5711 = true from (numericMixedCheck_eq b5711).symm.trans (by decide +kernel : numericMixedCheck b5711 = true), Bool.true_or]

private theorem pass5711 : (mixedCheck b5711 || distinguishes numericPairs b5711 || distinguishes (singletonReturnSignature [10,15]) b5711) = true := by
  rw [baseline5711, Bool.true_or]

def b5712 : Bucket := ([3998, 330, 1148], [[7, 7, 4, 4, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs5712 : b5712.2.all (fun w => decide (numericShortKey w = b5712.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5712 : (mixedCheck b5712 || distinguishes numericPairs b5712) = true := by
  rw [show mixedCheck b5712 = true from (numericMixedCheck_eq b5712).symm.trans (by decide +kernel : numericMixedCheck b5712 = true), Bool.true_or]

private theorem pass5712 : (mixedCheck b5712 || distinguishes numericPairs b5712 || distinguishes (singletonReturnSignature [10,15]) b5712) = true := by
  rw [baseline5712, Bool.true_or]

def b5713 : Bucket := ([3998, 350, 1284], [[9, 4, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5713 : b5713.2.all (fun w => decide (numericShortKey w = b5713.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5713 : (mixedCheck b5713 || distinguishes numericPairs b5713) = true := by
  rw [show mixedCheck b5713 = true from (numericMixedCheck_eq b5713).symm.trans (by decide +kernel : numericMixedCheck b5713 = true), Bool.true_or]

private theorem pass5713 : (mixedCheck b5713 || distinguishes numericPairs b5713 || distinguishes (singletonReturnSignature [10,15]) b5713) = true := by
  rw [baseline5713, Bool.true_or]

def b5714 : Bucket := ([3999, 320, 1098], [[7, 5, 4, 4, 4, 3, 3, 2, 1, 1, 1]])

private theorem hs5714 : b5714.2.all (fun w => decide (numericShortKey w = b5714.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5714 : (mixedCheck b5714 || distinguishes numericPairs b5714) = true := by
  rw [show mixedCheck b5714 = true from (numericMixedCheck_eq b5714).symm.trans (by decide +kernel : numericMixedCheck b5714 = true), Bool.true_or]

private theorem pass5714 : (mixedCheck b5714 || distinguishes numericPairs b5714 || distinguishes (singletonReturnSignature [10,15]) b5714) = true := by
  rw [baseline5714, Bool.true_or]

def b5715 : Bucket := ([3999, 341, 1200], [[7, 6, 5, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5715 : b5715.2.all (fun w => decide (numericShortKey w = b5715.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5715 : (mixedCheck b5715 || distinguishes numericPairs b5715) = true := by
  rw [show mixedCheck b5715 = true from (numericMixedCheck_eq b5715).symm.trans (by decide +kernel : numericMixedCheck b5715 = true), Bool.true_or]

private theorem pass5715 : (mixedCheck b5715 || distinguishes numericPairs b5715 || distinguishes (singletonReturnSignature [10,15]) b5715) = true := by
  rw [baseline5715, Bool.true_or]

def b5716 : Bucket := ([3999, 342, 1190], [[7, 6, 6, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5716 : b5716.2.all (fun w => decide (numericShortKey w = b5716.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5716 : (mixedCheck b5716 || distinguishes numericPairs b5716) = true := by
  rw [show mixedCheck b5716 = true from (numericMixedCheck_eq b5716).symm.trans (by decide +kernel : numericMixedCheck b5716 = true), Bool.true_or]

private theorem pass5716 : (mixedCheck b5716 || distinguishes numericPairs b5716 || distinguishes (singletonReturnSignature [10,15]) b5716) = true := by
  rw [baseline5716, Bool.true_or]

def b5717 : Bucket := ([3999, 348, 1255], [[8, 7, 5, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs5717 : b5717.2.all (fun w => decide (numericShortKey w = b5717.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5717 : (mixedCheck b5717 || distinguishes numericPairs b5717) = true := by
  rw [show mixedCheck b5717 = true from (numericMixedCheck_eq b5717).symm.trans (by decide +kernel : numericMixedCheck b5717 = true), Bool.true_or]

private theorem pass5717 : (mixedCheck b5717 || distinguishes numericPairs b5717 || distinguishes (singletonReturnSignature [10,15]) b5717) = true := by
  rw [baseline5717, Bool.true_or]

def b5718 : Bucket := ([4000, 360, 1327], [[11, 5, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5718 : b5718.2.all (fun w => decide (numericShortKey w = b5718.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5718 : (mixedCheck b5718 || distinguishes numericPairs b5718) = true := by
  rw [show mixedCheck b5718 = true from (numericMixedCheck_eq b5718).symm.trans (by decide +kernel : numericMixedCheck b5718 = true), Bool.true_or]

private theorem pass5718 : (mixedCheck b5718 || distinguishes numericPairs b5718 || distinguishes (singletonReturnSignature [10,15]) b5718) = true := by
  rw [baseline5718, Bool.true_or]

def b5719 : Bucket := ([4002, 317, 1058], [[8, 7, 5, 4, 4, 3, 3, 1], [8, 7, 7, 5, 3, 2, 2, 1]])

private theorem hs5719 : b5719.2.all (fun w => decide (numericShortKey w = b5719.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5719 : (mixedCheck b5719 || distinguishes numericPairs b5719) = true := by
  rw [show mixedCheck b5719 = true from (numericMixedCheck_eq b5719).symm.trans (by decide +kernel : numericMixedCheck b5719 = true), Bool.true_or]

private theorem pass5719 : (mixedCheck b5719 || distinguishes numericPairs b5719 || distinguishes (singletonReturnSignature [10,15]) b5719) = true := by
  rw [baseline5719, Bool.true_or]

def b5720 : Bucket := ([4002, 326, 1113], [[7, 5, 5, 4, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs5720 : b5720.2.all (fun w => decide (numericShortKey w = b5720.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5720 : (mixedCheck b5720 || distinguishes numericPairs b5720) = true := by
  rw [show mixedCheck b5720 = true from (numericMixedCheck_eq b5720).symm.trans (by decide +kernel : numericMixedCheck b5720 = true), Bool.true_or]

private theorem pass5720 : (mixedCheck b5720 || distinguishes numericPairs b5720 || distinguishes (singletonReturnSignature [10,15]) b5720) = true := by
  rw [baseline5720, Bool.true_or]

def b5721 : Bucket := ([4002, 345, 1225], [[7, 7, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5721 : b5721.2.all (fun w => decide (numericShortKey w = b5721.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5721 : (mixedCheck b5721 || distinguishes numericPairs b5721) = true := by
  rw [show mixedCheck b5721 = true from (numericMixedCheck_eq b5721).symm.trans (by decide +kernel : numericMixedCheck b5721 = true), Bool.true_or]

private theorem pass5721 : (mixedCheck b5721 || distinguishes numericPairs b5721 || distinguishes (singletonReturnSignature [10,15]) b5721) = true := by
  rw [baseline5721, Bool.true_or]

def b5722 : Bucket := ([4002, 360, 1313], [[11, 6, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5722 : b5722.2.all (fun w => decide (numericShortKey w = b5722.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5722 : (mixedCheck b5722 || distinguishes numericPairs b5722) = true := by
  rw [show mixedCheck b5722 = true from (numericMixedCheck_eq b5722).symm.trans (by decide +kernel : numericMixedCheck b5722 = true), Bool.true_or]

private theorem pass5722 : (mixedCheck b5722 || distinguishes numericPairs b5722 || distinguishes (singletonReturnSignature [10,15]) b5722) = true := by
  rw [baseline5722, Bool.true_or]

def b5723 : Bucket := ([4003, 324, 1120], [[9, 5, 4, 4, 4, 3, 3, 2, 1], [9, 8, 7, 5, 2, 1, 1, 1, 1]])

private theorem hs5723 : b5723.2.all (fun w => decide (numericShortKey w = b5723.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5723 : (mixedCheck b5723 || distinguishes numericPairs b5723) = true := by
  rw [show mixedCheck b5723 = true from (numericMixedCheck_eq b5723).symm.trans (by decide +kernel : numericMixedCheck b5723 = true), Bool.true_or]

private theorem pass5723 : (mixedCheck b5723 || distinguishes numericPairs b5723 || distinguishes (singletonReturnSignature [10,15]) b5723) = true := by
  rw [baseline5723, Bool.true_or]

def b5724 : Bucket := ([4003, 326, 1122], [[7, 7, 4, 4, 4, 3, 2, 2, 1, 1]])

private theorem hs5724 : b5724.2.all (fun w => decide (numericShortKey w = b5724.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5724 : (mixedCheck b5724 || distinguishes numericPairs b5724) = true := by
  rw [show mixedCheck b5724 = true from (numericMixedCheck_eq b5724).symm.trans (by decide +kernel : numericMixedCheck b5724 = true), Bool.true_or]

private theorem pass5724 : (mixedCheck b5724 || distinguishes numericPairs b5724 || distinguishes (singletonReturnSignature [10,15]) b5724) = true := by
  rw [baseline5724, Bool.true_or]

def b5725 : Bucket := ([4003, 351, 1279], [[9, 5, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5725 : b5725.2.all (fun w => decide (numericShortKey w = b5725.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5725 : (mixedCheck b5725 || distinguishes numericPairs b5725) = true := by
  rw [show mixedCheck b5725 = true from (numericMixedCheck_eq b5725).symm.trans (by decide +kernel : numericMixedCheck b5725 = true), Bool.true_or]

private theorem pass5725 : (mixedCheck b5725 || distinguishes numericPairs b5725 || distinguishes (singletonReturnSignature [10,15]) b5725) = true := by
  rw [baseline5725, Bool.true_or]

def b5726 : Bucket := ([4003, 353, 1296], [[11, 7, 6, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5726 : b5726.2.all (fun w => decide (numericShortKey w = b5726.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5726 : (mixedCheck b5726 || distinguishes numericPairs b5726) = true := by
  rw [show mixedCheck b5726 = true from (numericMixedCheck_eq b5726).symm.trans (by decide +kernel : numericMixedCheck b5726 = true), Bool.true_or]

private theorem pass5726 : (mixedCheck b5726 || distinguishes numericPairs b5726 || distinguishes (singletonReturnSignature [10,15]) b5726) = true := by
  rw [baseline5726, Bool.true_or]

def b5727 : Bucket := ([4003, 354, 1294], [[11, 6, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs5727 : b5727.2.all (fun w => decide (numericShortKey w = b5727.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5727 : (mixedCheck b5727 || distinguishes numericPairs b5727) = true := by
  rw [show mixedCheck b5727 = true from (numericMixedCheck_eq b5727).symm.trans (by decide +kernel : numericMixedCheck b5727 = true), Bool.true_or]

private theorem pass5727 : (mixedCheck b5727 || distinguishes numericPairs b5727 || distinguishes (singletonReturnSignature [10,15]) b5727) = true := by
  rw [baseline5727, Bool.true_or]

def b5728 : Bucket := ([4004, 314, 1050], [[8, 6, 6, 5, 4, 3, 2, 1], [8, 7, 6, 5, 4, 3, 1, 1]])

private theorem hs5728 : b5728.2.all (fun w => decide (numericShortKey w = b5728.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5728 : (mixedCheck b5728 || distinguishes numericPairs b5728) = true := by
  rw [show mixedCheck b5728 = true from (numericMixedCheck_eq b5728).symm.trans (by decide +kernel : numericMixedCheck b5728 = true), Bool.true_or]

private theorem pass5728 : (mixedCheck b5728 || distinguishes numericPairs b5728 || distinguishes (singletonReturnSignature [10,15]) b5728) = true := by
  rw [baseline5728, Bool.true_or]

def b5729 : Bucket := ([4004, 341, 1208], [[8, 6, 5, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5729 : b5729.2.all (fun w => decide (numericShortKey w = b5729.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5729 : (mixedCheck b5729 || distinguishes numericPairs b5729) = true := by
  rw [show mixedCheck b5729 = true from (numericMixedCheck_eq b5729).symm.trans (by decide +kernel : numericMixedCheck b5729 = true), Bool.true_or]

private theorem pass5729 : (mixedCheck b5729 || distinguishes numericPairs b5729 || distinguishes (singletonReturnSignature [10,15]) b5729) = true := by
  rw [baseline5729, Bool.true_or]

def b5730 : Bucket := ([4004, 346, 1252], [[8, 7, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs5730 : b5730.2.all (fun w => decide (numericShortKey w = b5730.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5730 : (mixedCheck b5730 || distinguishes numericPairs b5730) = true := by
  rw [show mixedCheck b5730 = true from (numericMixedCheck_eq b5730).symm.trans (by decide +kernel : numericMixedCheck b5730 = true), Bool.true_or]

private theorem pass5730 : (mixedCheck b5730 || distinguishes numericPairs b5730 || distinguishes (singletonReturnSignature [10,15]) b5730) = true := by
  rw [baseline5730, Bool.true_or]

def b5731 : Bucket := ([4004, 356, 1320], [[11, 5, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5731 : b5731.2.all (fun w => decide (numericShortKey w = b5731.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5731 : (mixedCheck b5731 || distinguishes numericPairs b5731) = true := by
  rw [show mixedCheck b5731 = true from (numericMixedCheck_eq b5731).symm.trans (by decide +kernel : numericMixedCheck b5731 = true), Bool.true_or]

private theorem pass5731 : (mixedCheck b5731 || distinguishes numericPairs b5731 || distinguishes (singletonReturnSignature [10,15]) b5731) = true := by
  rw [baseline5731, Bool.true_or]

def b5732 : Bucket := ([4005, 328, 1125], [[7, 7, 4, 4, 3, 3, 2, 2, 2, 1]])

private theorem hs5732 : b5732.2.all (fun w => decide (numericShortKey w = b5732.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5732 : (mixedCheck b5732 || distinguishes numericPairs b5732) = true := by
  rw [show mixedCheck b5732 = true from (numericMixedCheck_eq b5732).symm.trans (by decide +kernel : numericMixedCheck b5732 = true), Bool.true_or]

private theorem pass5732 : (mixedCheck b5732 || distinguishes numericPairs b5732 || distinguishes (singletonReturnSignature [10,15]) b5732) = true := by
  rw [baseline5732, Bool.true_or]

def b5733 : Bucket := ([4007, 350, 1258], [[10, 9, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5733 : b5733.2.all (fun w => decide (numericShortKey w = b5733.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5733 : (mixedCheck b5733 || distinguishes numericPairs b5733) = true := by
  rw [show mixedCheck b5733 = true from (numericMixedCheck_eq b5733).symm.trans (by decide +kernel : numericMixedCheck b5733 = true), Bool.true_or]

private theorem pass5733 : (mixedCheck b5733 || distinguishes numericPairs b5733 || distinguishes (singletonReturnSignature [10,15]) b5733) = true := by
  rw [baseline5733, Bool.true_or]

def b5734 : Bucket := ([4008, 327, 1138], [[9, 7, 6, 6, 2, 1, 1, 1, 1, 1]])

private theorem hs5734 : b5734.2.all (fun w => decide (numericShortKey w = b5734.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5734 : (mixedCheck b5734 || distinguishes numericPairs b5734) = true := by
  rw [show mixedCheck b5734 = true from (numericMixedCheck_eq b5734).symm.trans (by decide +kernel : numericMixedCheck b5734 = true), Bool.true_or]

private theorem pass5734 : (mixedCheck b5734 || distinguishes numericPairs b5734 || distinguishes (singletonReturnSignature [10,15]) b5734) = true := by
  rw [baseline5734, Bool.true_or]

def b5735 : Bucket := ([4008, 349, 1221], [[8, 7, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5735 : b5735.2.all (fun w => decide (numericShortKey w = b5735.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5735 : (mixedCheck b5735 || distinguishes numericPairs b5735) = true := by
  rw [show mixedCheck b5735 = true from (numericMixedCheck_eq b5735).symm.trans (by decide +kernel : numericMixedCheck b5735 = true), Bool.true_or]

private theorem pass5735 : (mixedCheck b5735 || distinguishes numericPairs b5735 || distinguishes (singletonReturnSignature [10,15]) b5735) = true := by
  rw [baseline5735, Bool.true_or]

def b5736 : Bucket := ([4009, 322, 1086], [[8, 7, 6, 4, 4, 2, 2, 2], [8, 8, 5, 5, 3, 3, 2, 1]])

private theorem hs5736 : b5736.2.all (fun w => decide (numericShortKey w = b5736.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5736 : (mixedCheck b5736 || distinguishes numericPairs b5736) = true := by
  rw [show mixedCheck b5736 = true from (numericMixedCheck_eq b5736).symm.trans (by decide +kernel : numericMixedCheck b5736 = true), Bool.true_or]

private theorem pass5736 : (mixedCheck b5736 || distinguishes numericPairs b5736 || distinguishes (singletonReturnSignature [10,15]) b5736) = true := by
  rw [baseline5736, Bool.true_or]

def b5737 : Bucket := ([4009, 324, 1121], [[7, 6, 4, 4, 4, 3, 3, 1, 1, 1, 1]])

private theorem hs5737 : b5737.2.all (fun w => decide (numericShortKey w = b5737.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5737 : (mixedCheck b5737 || distinguishes numericPairs b5737) = true := by
  rw [show mixedCheck b5737 = true from (numericMixedCheck_eq b5737).symm.trans (by decide +kernel : numericMixedCheck b5737 = true), Bool.true_or]

private theorem pass5737 : (mixedCheck b5737 || distinguishes numericPairs b5737 || distinguishes (singletonReturnSignature [10,15]) b5737) = true := by
  rw [baseline5737, Bool.true_or]

def b5738 : Bucket := ([4010, 330, 1150], [[9, 5, 5, 4, 4, 2, 2, 2, 2], [9, 9, 5, 5, 3, 1, 1, 1, 1]])

private theorem hs5738 : b5738.2.all (fun w => decide (numericShortKey w = b5738.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5738 : (mixedCheck b5738 || distinguishes numericPairs b5738) = true := by
  rw [show mixedCheck b5738 = true from (numericMixedCheck_eq b5738).symm.trans (by decide +kernel : numericMixedCheck b5738 = true), Bool.true_or]

private theorem pass5738 : (mixedCheck b5738 || distinguishes numericPairs b5738 || distinguishes (singletonReturnSignature [10,15]) b5738) = true := by
  rw [baseline5738, Bool.true_or]

def b5739 : Bucket := ([4010, 335, 1176], [[9, 9, 5, 5, 2, 1, 1, 1, 1, 1]])

private theorem hs5739 : b5739.2.all (fun w => decide (numericShortKey w = b5739.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5739 : (mixedCheck b5739 || distinguishes numericPairs b5739) = true := by
  rw [show mixedCheck b5739 = true from (numericMixedCheck_eq b5739).symm.trans (by decide +kernel : numericMixedCheck b5739 = true), Bool.true_or]

private theorem pass5739 : (mixedCheck b5739 || distinguishes numericPairs b5739 || distinguishes (singletonReturnSignature [10,15]) b5739) = true := by
  rw [baseline5739, Bool.true_or]

def b5740 : Bucket := ([4010, 346, 1220], [[8, 8, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5740 : b5740.2.all (fun w => decide (numericShortKey w = b5740.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5740 : (mixedCheck b5740 || distinguishes numericPairs b5740) = true := by
  rw [show mixedCheck b5740 = true from (numericMixedCheck_eq b5740).symm.trans (by decide +kernel : numericMixedCheck b5740 = true), Bool.true_or]

private theorem pass5740 : (mixedCheck b5740 || distinguishes numericPairs b5740 || distinguishes (singletonReturnSignature [10,15]) b5740) = true := by
  rw [baseline5740, Bool.true_or]

def b5741 : Bucket := ([4010, 356, 1298], [[10, 8, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs5741 : b5741.2.all (fun w => decide (numericShortKey w = b5741.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5741 : (mixedCheck b5741 || distinguishes numericPairs b5741) = true := by
  rw [show mixedCheck b5741 = true from (numericMixedCheck_eq b5741).symm.trans (by decide +kernel : numericMixedCheck b5741 = true), Bool.true_or]

private theorem pass5741 : (mixedCheck b5741 || distinguishes numericPairs b5741 || distinguishes (singletonReturnSignature [10,15]) b5741) = true := by
  rw [baseline5741, Bool.true_or]

def b5742 : Bucket := ([4010, 361, 1339], [[12, 7, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5742 : b5742.2.all (fun w => decide (numericShortKey w = b5742.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5742 : (mixedCheck b5742 || distinguishes numericPairs b5742) = true := by
  rw [show mixedCheck b5742 = true from (numericMixedCheck_eq b5742).symm.trans (by decide +kernel : numericMixedCheck b5742 = true), Bool.true_or]

private theorem pass5742 : (mixedCheck b5742 || distinguishes numericPairs b5742 || distinguishes (singletonReturnSignature [10,15]) b5742) = true := by
  rw [baseline5742, Bool.true_or]

def b5743 : Bucket := ([4011, 341, 1203], [[10, 5, 5, 3, 2, 2, 2, 2, 2, 2], [10, 10, 4, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs5743 : b5743.2.all (fun w => decide (numericShortKey w = b5743.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5743 : (mixedCheck b5743 || distinguishes numericPairs b5743) = true := by
  rw [show mixedCheck b5743 = true from (numericMixedCheck_eq b5743).symm.trans (by decide +kernel : numericMixedCheck b5743 = true), Bool.true_or]

private theorem pass5743 : (mixedCheck b5743 || distinguishes numericPairs b5743 || distinguishes (singletonReturnSignature [10,15]) b5743) = true := by
  rw [baseline5743, Bool.true_or]

def b5744 : Bucket := ([4011, 356, 1293], [[10, 5, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5744 : b5744.2.all (fun w => decide (numericShortKey w = b5744.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5744 : (mixedCheck b5744 || distinguishes numericPairs b5744) = true := by
  rw [show mixedCheck b5744 = true from (numericMixedCheck_eq b5744).symm.trans (by decide +kernel : numericMixedCheck b5744 = true), Bool.true_or]

private theorem pass5744 : (mixedCheck b5744 || distinguishes numericPairs b5744 || distinguishes (singletonReturnSignature [10,15]) b5744) = true := by
  rw [baseline5744, Bool.true_or]

def b5745 : Bucket := ([4013, 330, 1145], [[7, 5, 5, 3, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs5745 : b5745.2.all (fun w => decide (numericShortKey w = b5745.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5745 : (mixedCheck b5745 || distinguishes numericPairs b5745) = true := by
  rw [show mixedCheck b5745 = true from (numericMixedCheck_eq b5745).symm.trans (by decide +kernel : numericMixedCheck b5745 = true), Bool.true_or]

private theorem pass5745 : (mixedCheck b5745 || distinguishes numericPairs b5745 || distinguishes (singletonReturnSignature [10,15]) b5745) = true := by
  rw [baseline5745, Bool.true_or]

def b5746 : Bucket := ([4014, 322, 1098], [[7, 6, 4, 4, 4, 3, 2, 2, 2, 1]])

private theorem hs5746 : b5746.2.all (fun w => decide (numericShortKey w = b5746.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5746 : (mixedCheck b5746 || distinguishes numericPairs b5746) = true := by
  rw [show mixedCheck b5746 = true from (numericMixedCheck_eq b5746).symm.trans (by decide +kernel : numericMixedCheck b5746 = true), Bool.true_or]

private theorem pass5746 : (mixedCheck b5746 || distinguishes numericPairs b5746 || distinguishes (singletonReturnSignature [10,15]) b5746) = true := by
  rw [baseline5746, Bool.true_or]

def b5747 : Bucket := ([4014, 336, 1168], [[8, 8, 7, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs5747 : b5747.2.all (fun w => decide (numericShortKey w = b5747.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5747 : (mixedCheck b5747 || distinguishes numericPairs b5747) = true := by
  rw [show mixedCheck b5747 = true from (numericMixedCheck_eq b5747).symm.trans (by decide +kernel : numericMixedCheck b5747 = true), Bool.true_or]

private theorem pass5747 : (mixedCheck b5747 || distinguishes numericPairs b5747 || distinguishes (singletonReturnSignature [10,15]) b5747) = true := by
  rw [baseline5747, Bool.true_or]

def b5748 : Bucket := ([4015, 357, 1322], [[12, 5, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1], [12, 6, 6, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5748 : b5748.2.all (fun w => decide (numericShortKey w = b5748.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5748 : (mixedCheck b5748 || distinguishes numericPairs b5748) = true := by
  rw [show mixedCheck b5748 = true from (numericMixedCheck_eq b5748).symm.trans (by decide +kernel : numericMixedCheck b5748 = true), Bool.true_or]

private theorem pass5748 : (mixedCheck b5748 || distinguishes numericPairs b5748 || distinguishes (singletonReturnSignature [10,15]) b5748) = true := by
  rw [baseline5748, Bool.true_or]

def b5749 : Bucket := ([4016, 326, 1101], [[8, 8, 5, 4, 3, 3, 2, 2], [8, 8, 6, 4, 3, 2, 2, 2]])

private theorem hs5749 : b5749.2.all (fun w => decide (numericShortKey w = b5749.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5749 : (mixedCheck b5749 || distinguishes numericPairs b5749) = true := by
  rw [show mixedCheck b5749 = true from (numericMixedCheck_eq b5749).symm.trans (by decide +kernel : numericMixedCheck b5749 = true), Bool.true_or]

private theorem pass5749 : (mixedCheck b5749 || distinguishes numericPairs b5749 || distinguishes (singletonReturnSignature [10,15]) b5749) = true := by
  rw [baseline5749, Bool.true_or]

def b5750 : Bucket := ([4016, 330, 1169], [[9, 6, 6, 5, 4, 1, 1, 1, 1, 1]])

private theorem hs5750 : b5750.2.all (fun w => decide (numericShortKey w = b5750.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5750 : (mixedCheck b5750 || distinguishes numericPairs b5750) = true := by
  rw [show mixedCheck b5750 = true from (numericMixedCheck_eq b5750).symm.trans (by decide +kernel : numericMixedCheck b5750 = true), Bool.true_or]

private theorem pass5750 : (mixedCheck b5750 || distinguishes numericPairs b5750 || distinguishes (singletonReturnSignature [10,15]) b5750) = true := by
  rw [baseline5750, Bool.true_or]

def b5751 : Bucket := ([4018, 323, 1106], [[7, 5, 4, 4, 3, 3, 2, 2, 2, 2, 1]])

private theorem hs5751 : b5751.2.all (fun w => decide (numericShortKey w = b5751.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5751 : (mixedCheck b5751 || distinguishes numericPairs b5751) = true := by
  rw [show mixedCheck b5751 = true from (numericMixedCheck_eq b5751).symm.trans (by decide +kernel : numericMixedCheck b5751 = true), Bool.true_or]

private theorem pass5751 : (mixedCheck b5751 || distinguishes numericPairs b5751 || distinguishes (singletonReturnSignature [10,15]) b5751) = true := by
  rw [baseline5751, Bool.true_or]

def b5752 : Bucket := ([4018, 351, 1287], [[9, 7, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5752 : b5752.2.all (fun w => decide (numericShortKey w = b5752.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5752 : (mixedCheck b5752 || distinguishes numericPairs b5752) = true := by
  rw [show mixedCheck b5752 = true from (numericMixedCheck_eq b5752).symm.trans (by decide +kernel : numericMixedCheck b5752 = true), Bool.true_or]

private theorem pass5752 : (mixedCheck b5752 || distinguishes numericPairs b5752 || distinguishes (singletonReturnSignature [10,15]) b5752) = true := by
  rw [baseline5752, Bool.true_or]

def b5753 : Bucket := ([4019, 344, 1214], [[7, 7, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5753 : b5753.2.all (fun w => decide (numericShortKey w = b5753.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5753 : (mixedCheck b5753 || distinguishes numericPairs b5753) = true := by
  rw [show mixedCheck b5753 = true from (numericMixedCheck_eq b5753).symm.trans (by decide +kernel : numericMixedCheck b5753 = true), Bool.true_or]

private theorem pass5753 : (mixedCheck b5753 || distinguishes numericPairs b5753 || distinguishes (singletonReturnSignature [10,15]) b5753) = true := by
  rw [baseline5753, Bool.true_or]

def b5754 : Bucket := ([4019, 362, 1356], [[12, 6, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5754 : b5754.2.all (fun w => decide (numericShortKey w = b5754.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5754 : (mixedCheck b5754 || distinguishes numericPairs b5754) = true := by
  rw [show mixedCheck b5754 = true from (numericMixedCheck_eq b5754).symm.trans (by decide +kernel : numericMixedCheck b5754 = true), Bool.true_or]

private theorem pass5754 : (mixedCheck b5754 || distinguishes numericPairs b5754 || distinguishes (singletonReturnSignature [10,15]) b5754) = true := by
  rw [baseline5754, Bool.true_or]

def b5755 : Bucket := ([4021, 340, 1199], [[7, 6, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5755 : b5755.2.all (fun w => decide (numericShortKey w = b5755.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5755 : (mixedCheck b5755 || distinguishes numericPairs b5755) = true := by
  rw [show mixedCheck b5755 = true from (numericMixedCheck_eq b5755).symm.trans (by decide +kernel : numericMixedCheck b5755 = true), Bool.true_or]

private theorem pass5755 : (mixedCheck b5755 || distinguishes numericPairs b5755 || distinguishes (singletonReturnSignature [10,15]) b5755) = true := by
  rw [baseline5755, Bool.true_or]

def b5756 : Bucket := ([4022, 328, 1122], [[8, 8, 7, 3, 3, 2, 2, 1, 1]])

private theorem hs5756 : b5756.2.all (fun w => decide (numericShortKey w = b5756.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5756 : (mixedCheck b5756 || distinguishes numericPairs b5756) = true := by
  rw [show mixedCheck b5756 = true from (numericMixedCheck_eq b5756).symm.trans (by decide +kernel : numericMixedCheck b5756 = true), Bool.true_or]

private theorem pass5756 : (mixedCheck b5756 || distinguishes numericPairs b5756 || distinguishes (singletonReturnSignature [10,15]) b5756) = true := by
  rw [baseline5756, Bool.true_or]

def b5757 : Bucket := ([4022, 342, 1229], [[10, 7, 3, 3, 3, 3, 3, 1, 1, 1], [10, 7, 7, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs5757 : b5757.2.all (fun w => decide (numericShortKey w = b5757.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5757 : (mixedCheck b5757 || distinguishes numericPairs b5757) = true := by
  rw [show mixedCheck b5757 = true from (numericMixedCheck_eq b5757).symm.trans (by decide +kernel : numericMixedCheck b5757 = true), Bool.true_or]

private theorem pass5757 : (mixedCheck b5757 || distinguishes numericPairs b5757 || distinguishes (singletonReturnSignature [10,15]) b5757) = true := by
  rw [baseline5757, Bool.true_or]

def b5758 : Bucket := ([4023, 324, 1127], [[8, 5, 4, 3, 3, 3, 3, 3, 1, 1, 1]])

private theorem hs5758 : b5758.2.all (fun w => decide (numericShortKey w = b5758.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5758 : (mixedCheck b5758 || distinguishes numericPairs b5758) = true := by
  rw [show mixedCheck b5758 = true from (numericMixedCheck_eq b5758).symm.trans (by decide +kernel : numericMixedCheck b5758 = true), Bool.true_or]

private theorem pass5758 : (mixedCheck b5758 || distinguishes numericPairs b5758 || distinguishes (singletonReturnSignature [10,15]) b5758) = true := by
  rw [baseline5758, Bool.true_or]

def b5759 : Bucket := ([4023, 335, 1165], [[7, 7, 5, 4, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs5759 : b5759.2.all (fun w => decide (numericShortKey w = b5759.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline5759 : (mixedCheck b5759 || distinguishes numericPairs b5759) = true := by
  rw [show mixedCheck b5759 = true from (numericMixedCheck_eq b5759).symm.trans (by decide +kernel : numericMixedCheck b5759 = true), Bool.true_or]

private theorem pass5759 : (mixedCheck b5759 || distinguishes numericPairs b5759 || distinguishes (singletonReturnSignature [10,15]) b5759) = true := by
  rw [baseline5759, Bool.true_or]

def chunk44 : List Bucket := [b5632, b5633, b5634, b5635, b5636, b5637, b5638, b5639, b5640, b5641, b5642, b5643, b5644, b5645, b5646, b5647, b5648, b5649, b5650, b5651, b5652, b5653, b5654, b5655, b5656, b5657, b5658, b5659, b5660, b5661, b5662, b5663, b5664, b5665, b5666, b5667, b5668, b5669, b5670, b5671, b5672, b5673, b5674, b5675, b5676, b5677, b5678, b5679, b5680, b5681, b5682, b5683, b5684, b5685, b5686, b5687, b5688, b5689, b5690, b5691, b5692, b5693, b5694, b5695, b5696, b5697, b5698, b5699, b5700, b5701, b5702, b5703, b5704, b5705, b5706, b5707, b5708, b5709, b5710, b5711, b5712, b5713, b5714, b5715, b5716, b5717, b5718, b5719, b5720, b5721, b5722, b5723, b5724, b5725, b5726, b5727, b5728, b5729, b5730, b5731, b5732, b5733, b5734, b5735, b5736, b5737, b5738, b5739, b5740, b5741, b5742, b5743, b5744, b5745, b5746, b5747, b5748, b5749, b5750, b5751, b5752, b5753, b5754, b5755, b5756, b5757, b5758, b5759]

theorem chunk44_checks : chunk44.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnSignature [10,15]) g) = true := by
  simp only [chunk44, List.all_cons, List.all_nil, Bool.true_and, pass5632, pass5633, pass5634, pass5635, pass5636, pass5637, pass5638, pass5639, pass5640, pass5641, pass5642, pass5643, pass5644, pass5645, pass5646, pass5647, pass5648, pass5649, pass5650, pass5651, pass5652, pass5653, pass5654, pass5655, pass5656, pass5657, pass5658, pass5659, pass5660, pass5661, pass5662, pass5663, pass5664, pass5665, pass5666, pass5667, pass5668, pass5669, pass5670, pass5671, pass5672, pass5673, pass5674, pass5675, pass5676, pass5677, pass5678, pass5679, pass5680, pass5681, pass5682, pass5683, pass5684, pass5685, pass5686, pass5687, pass5688, pass5689, pass5690, pass5691, pass5692, pass5693, pass5694, pass5695, pass5696, pass5697, pass5698, pass5699, pass5700, pass5701, pass5702, pass5703, pass5704, pass5705, pass5706, pass5707, pass5708, pass5709, pass5710, pass5711, pass5712, pass5713, pass5714, pass5715, pass5716, pass5717, pass5718, pass5719, pass5720, pass5721, pass5722, pass5723, pass5724, pass5725, pass5726, pass5727, pass5728, pass5729, pass5730, pass5731, pass5732, pass5733, pass5734, pass5735, pass5736, pass5737, pass5738, pass5739, pass5740, pass5741, pass5742, pass5743, pass5744, pass5745, pass5746, pass5747, pass5748, pass5749, pass5750, pass5751, pass5752, pass5753, pass5754, pass5755, pass5756, pass5757, pass5758, pass5759]

theorem chunk44_keys : chunk44.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk44, List.all_cons, List.all_nil, Bool.true_and, hs5632, hs5633, hs5634, hs5635, hs5636, hs5637, hs5638, hs5639, hs5640, hs5641, hs5642, hs5643, hs5644, hs5645, hs5646, hs5647, hs5648, hs5649, hs5650, hs5651, hs5652, hs5653, hs5654, hs5655, hs5656, hs5657, hs5658, hs5659, hs5660, hs5661, hs5662, hs5663, hs5664, hs5665, hs5666, hs5667, hs5668, hs5669, hs5670, hs5671, hs5672, hs5673, hs5674, hs5675, hs5676, hs5677, hs5678, hs5679, hs5680, hs5681, hs5682, hs5683, hs5684, hs5685, hs5686, hs5687, hs5688, hs5689, hs5690, hs5691, hs5692, hs5693, hs5694, hs5695, hs5696, hs5697, hs5698, hs5699, hs5700, hs5701, hs5702, hs5703, hs5704, hs5705, hs5706, hs5707, hs5708, hs5709, hs5710, hs5711, hs5712, hs5713, hs5714, hs5715, hs5716, hs5717, hs5718, hs5719, hs5720, hs5721, hs5722, hs5723, hs5724, hs5725, hs5726, hs5727, hs5728, hs5729, hs5730, hs5731, hs5732, hs5733, hs5734, hs5735, hs5736, hs5737, hs5738, hs5739, hs5740, hs5741, hs5742, hs5743, hs5744, hs5745, hs5746, hs5747, hs5748, hs5749, hs5750, hs5751, hs5752, hs5753, hs5754, hs5755, hs5756, hs5757, hs5758, hs5759]

end AllDiagrams.NumericCompact35
