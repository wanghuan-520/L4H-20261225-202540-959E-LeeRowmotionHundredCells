import ListCornerPeriodComparison

import MemoKey

namespace AllDiagrams.NumericCompact36

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b5632 : Bucket := ([4055, 361, 1245], [[8, 7, 7, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5632 : b5632.2.all (fun w => decide (numericShortKey w = b5632.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5632 : (mixedCheck b5632 || distinguishes numericPairs b5632) = true := by
  rw [show mixedCheck b5632 = true from (numericMixedCheck_eq b5632).symm.trans (by decide +kernel : numericMixedCheck b5632 = true), Bool.true_or]

def b5633 : Bucket := ([4055, 374, 1348], [[10, 9, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5633 : b5633.2.all (fun w => decide (numericShortKey w = b5633.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5633 : (mixedCheck b5633 || distinguishes numericPairs b5633) = true := by
  rw [show mixedCheck b5633 = true from (numericMixedCheck_eq b5633).symm.trans (by decide +kernel : numericMixedCheck b5633 = true), Bool.true_or]

def b5634 : Bucket := ([4057, 357, 1270], [[9, 6, 4, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs5634 : b5634.2.all (fun w => decide (numericShortKey w = b5634.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5634 : (mixedCheck b5634 || distinguishes numericPairs b5634) = true := by
  rw [show mixedCheck b5634 = true from (numericMixedCheck_eq b5634).symm.trans (by decide +kernel : numericMixedCheck b5634 = true), Bool.true_or]

def b5635 : Bucket := ([4058, 361, 1269], [[9, 8, 4, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs5635 : b5635.2.all (fun w => decide (numericShortKey w = b5635.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5635 : (mixedCheck b5635 || distinguishes numericPairs b5635) = true := by
  rw [show mixedCheck b5635 = true from (numericMixedCheck_eq b5635).symm.trans (by decide +kernel : numericMixedCheck b5635 = true), Bool.true_or]

def b5636 : Bucket := ([4058, 366, 1342], [[10, 8, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5636 : b5636.2.all (fun w => decide (numericShortKey w = b5636.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5636 : (mixedCheck b5636 || distinguishes numericPairs b5636) = true := by
  rw [show mixedCheck b5636 = true from (numericMixedCheck_eq b5636).symm.trans (by decide +kernel : numericMixedCheck b5636 = true), Bool.true_or]

def b5637 : Bucket := ([4059, 370, 1333], [[11, 10, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs5637 : b5637.2.all (fun w => decide (numericShortKey w = b5637.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5637 : (mixedCheck b5637 || distinguishes numericPairs b5637) = true := by
  rw [show mixedCheck b5637 = true from (numericMixedCheck_eq b5637).symm.trans (by decide +kernel : numericMixedCheck b5637 = true), Bool.true_or]

def b5638 : Bucket := ([4060, 383, 1412], [[13, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5638 : b5638.2.all (fun w => decide (numericShortKey w = b5638.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5638 : (mixedCheck b5638 || distinguishes numericPairs b5638) = true := by
  rw [show mixedCheck b5638 = true from (numericMixedCheck_eq b5638).symm.trans (by decide +kernel : numericMixedCheck b5638 = true), Bool.true_or]

def b5639 : Bucket := ([4061, 354, 1224], [[7, 7, 7, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs5639 : b5639.2.all (fun w => decide (numericShortKey w = b5639.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5639 : (mixedCheck b5639 || distinguishes numericPairs b5639) = true := by
  rw [show mixedCheck b5639 = true from (numericMixedCheck_eq b5639).symm.trans (by decide +kernel : numericMixedCheck b5639 = true), Bool.true_or]

def b5640 : Bucket := ([4061, 374, 1356], [[10, 6, 6, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5640 : b5640.2.all (fun w => decide (numericShortKey w = b5640.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5640 : (mixedCheck b5640 || distinguishes numericPairs b5640) = true := by
  rw [show mixedCheck b5640 = true from (numericMixedCheck_eq b5640).symm.trans (by decide +kernel : numericMixedCheck b5640 = true), Bool.true_or]

def b5641 : Bucket := ([4062, 331, 1114], [[7, 7, 6, 4, 4, 4, 2, 1, 1]])

private theorem hs5641 : b5641.2.all (fun w => decide (numericShortKey w = b5641.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5641 : (mixedCheck b5641 || distinguishes numericPairs b5641) = true := by
  rw [show mixedCheck b5641 = true from (numericMixedCheck_eq b5641).symm.trans (by decide +kernel : numericMixedCheck b5641 = true), Bool.true_or]

def b5642 : Bucket := ([4062, 335, 1119], [[7, 6, 6, 5, 3, 3, 2, 2, 2]])

private theorem hs5642 : b5642.2.all (fun w => decide (numericShortKey w = b5642.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5642 : (mixedCheck b5642 || distinguishes numericPairs b5642) = true := by
  rw [show mixedCheck b5642 = true from (numericMixedCheck_eq b5642).symm.trans (by decide +kernel : numericMixedCheck b5642 = true), Bool.true_or]

def b5643 : Bucket := ([4064, 329, 1099], [[7, 6, 6, 4, 4, 4, 2, 2, 1]])

private theorem hs5643 : b5643.2.all (fun w => decide (numericShortKey w = b5643.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5643 : (mixedCheck b5643 || distinguishes numericPairs b5643) = true := by
  rw [show mixedCheck b5643 = true from (numericMixedCheck_eq b5643).symm.trans (by decide +kernel : numericMixedCheck b5643 = true), Bool.true_or]

def b5644 : Bucket := ([4064, 337, 1151], [[6, 6, 5, 5, 4, 3, 2, 2, 1, 1, 1]])

private theorem hs5644 : b5644.2.all (fun w => decide (numericShortKey w = b5644.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5644 : (mixedCheck b5644 || distinguishes numericPairs b5644) = true := by
  rw [show mixedCheck b5644 = true from (numericMixedCheck_eq b5644).symm.trans (by decide +kernel : numericMixedCheck b5644 = true), Bool.true_or]

def b5645 : Bucket := ([4064, 369, 1332], [[8, 7, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5645 : b5645.2.all (fun w => decide (numericShortKey w = b5645.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5645 : (mixedCheck b5645 || distinguishes numericPairs b5645) = true := by
  rw [show mixedCheck b5645 = true from (numericMixedCheck_eq b5645).symm.trans (by decide +kernel : numericMixedCheck b5645 = true), Bool.true_or]

def b5646 : Bucket := ([4064, 383, 1409], [[13, 6, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5646 : b5646.2.all (fun w => decide (numericShortKey w = b5646.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5646 : (mixedCheck b5646 || distinguishes numericPairs b5646) = true := by
  rw [show mixedCheck b5646 = true from (numericMixedCheck_eq b5646).symm.trans (by decide +kernel : numericMixedCheck b5646 = true), Bool.true_or]

def b5647 : Bucket := ([4065, 329, 1108], [[7, 7, 5, 5, 4, 4, 2, 1, 1]])

private theorem hs5647 : b5647.2.all (fun w => decide (numericShortKey w = b5647.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5647 : (mixedCheck b5647 || distinguishes numericPairs b5647) = true := by
  rw [show mixedCheck b5647 = true from (numericMixedCheck_eq b5647).symm.trans (by decide +kernel : numericMixedCheck b5647 = true), Bool.true_or]

def b5648 : Bucket := ([4065, 331, 1121], [[7, 5, 5, 4, 4, 4, 2, 2, 2, 1]])

private theorem hs5648 : b5648.2.all (fun w => decide (numericShortKey w = b5648.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5648 : (mixedCheck b5648 || distinguishes numericPairs b5648) = true := by
  rw [show mixedCheck b5648 = true from (numericMixedCheck_eq b5648).symm.trans (by decide +kernel : numericMixedCheck b5648 = true), Bool.true_or]

def b5649 : Bucket := ([4065, 348, 1195], [[8, 8, 8, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs5649 : b5649.2.all (fun w => decide (numericShortKey w = b5649.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5649 : (mixedCheck b5649 || distinguishes numericPairs b5649) = true := by
  rw [show mixedCheck b5649 = true from (numericMixedCheck_eq b5649).symm.trans (by decide +kernel : numericMixedCheck b5649 = true), Bool.true_or]

def b5650 : Bucket := ([4065, 353, 1216], [[8, 8, 4, 4, 2, 2, 2, 2, 2, 2]])

private theorem hs5650 : b5650.2.all (fun w => decide (numericShortKey w = b5650.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5650 : (mixedCheck b5650 || distinguishes numericPairs b5650) = true := by
  rw [show mixedCheck b5650 = true from (numericMixedCheck_eq b5650).symm.trans (by decide +kernel : numericMixedCheck b5650 = true), Bool.true_or]

def b5651 : Bucket := ([4066, 383, 1414], [[13, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5651 : b5651.2.all (fun w => decide (numericShortKey w = b5651.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5651 : (mixedCheck b5651 || distinguishes numericPairs b5651) = true := by
  rw [show mixedCheck b5651 = true from (numericMixedCheck_eq b5651).symm.trans (by decide +kernel : numericMixedCheck b5651 = true), Bool.true_or]

def b5652 : Bucket := ([4067, 328, 1102], [[8, 6, 5, 5, 4, 4, 2, 2], [8, 8, 6, 6, 4, 2, 1, 1]])

private theorem hs5652 : b5652.2.all (fun w => decide (numericShortKey w = b5652.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5652 : (mixedCheck b5652 || distinguishes numericPairs b5652) = true := by
  rw [show mixedCheck b5652 = true from (numericMixedCheck_eq b5652).symm.trans (by decide +kernel : numericMixedCheck b5652 = true), Bool.true_or]

def b5653 : Bucket := ([4067, 353, 1251], [[8, 7, 3, 3, 3, 3, 2, 2, 2, 2, 1]])

private theorem hs5653 : b5653.2.all (fun w => decide (numericShortKey w = b5653.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5653 : (mixedCheck b5653 || distinguishes numericPairs b5653) = true := by
  rw [show mixedCheck b5653 = true from (numericMixedCheck_eq b5653).symm.trans (by decide +kernel : numericMixedCheck b5653 = true), Bool.true_or]

def b5654 : Bucket := ([4067, 359, 1268], [[9, 9, 3, 3, 3, 3, 2, 2, 1, 1]])

private theorem hs5654 : b5654.2.all (fun w => decide (numericShortKey w = b5654.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5654 : (mixedCheck b5654 || distinguishes numericPairs b5654) = true := by
  rw [show mixedCheck b5654 = true from (numericMixedCheck_eq b5654).symm.trans (by decide +kernel : numericMixedCheck b5654 = true), Bool.true_or]

def b5655 : Bucket := ([4067, 364, 1343], [[9, 4, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5655 : b5655.2.all (fun w => decide (numericShortKey w = b5655.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5655 : (mixedCheck b5655 || distinguishes numericPairs b5655) = true := by
  rw [show mixedCheck b5655 = true from (numericMixedCheck_eq b5655).symm.trans (by decide +kernel : numericMixedCheck b5655 = true), Bool.true_or]

def b5656 : Bucket := ([4067, 366, 1351], [[9, 4, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5656 : b5656.2.all (fun w => decide (numericShortKey w = b5656.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5656 : (mixedCheck b5656 || distinguishes numericPairs b5656) = true := by
  rw [show mixedCheck b5656 = true from (numericMixedCheck_eq b5656).symm.trans (by decide +kernel : numericMixedCheck b5656 = true), Bool.true_or]

def b5657 : Bucket := ([4067, 371, 1390], [[10, 4, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5657 : b5657.2.all (fun w => decide (numericShortKey w = b5657.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5657 : (mixedCheck b5657 || distinguishes numericPairs b5657) = true := by
  rw [show mixedCheck b5657 = true from (numericMixedCheck_eq b5657).symm.trans (by decide +kernel : numericMixedCheck b5657 = true), Bool.true_or]

def b5658 : Bucket := ([4068, 335, 1140], [[8, 7, 7, 6, 2, 2, 2, 1, 1]])

private theorem hs5658 : b5658.2.all (fun w => decide (numericShortKey w = b5658.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5658 : (mixedCheck b5658 || distinguishes numericPairs b5658) = true := by
  rw [show mixedCheck b5658 = true from (numericMixedCheck_eq b5658).symm.trans (by decide +kernel : numericMixedCheck b5658 = true), Bool.true_or]

def b5659 : Bucket := ([4069, 361, 1289], [[8, 7, 6, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs5659 : b5659.2.all (fun w => decide (numericShortKey w = b5659.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5659 : (mixedCheck b5659 || distinguishes numericPairs b5659) = true := by
  rw [show mixedCheck b5659 = true from (numericMixedCheck_eq b5659).symm.trans (by decide +kernel : numericMixedCheck b5659 = true), Bool.true_or]

def b5660 : Bucket := ([4070, 348, 1195], [[8, 8, 5, 5, 2, 2, 2, 2, 2]])

private theorem hs5660 : b5660.2.all (fun w => decide (numericShortKey w = b5660.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5660 : (mixedCheck b5660 || distinguishes numericPairs b5660) = true := by
  rw [show mixedCheck b5660 = true from (numericMixedCheck_eq b5660).symm.trans (by decide +kernel : numericMixedCheck b5660 = true), Bool.true_or]

def b5661 : Bucket := ([4070, 358, 1245], [[7, 5, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5661 : b5661.2.all (fun w => decide (numericShortKey w = b5661.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5661 : (mixedCheck b5661 || distinguishes numericPairs b5661) = true := by
  rw [show mixedCheck b5661 = true from (numericMixedCheck_eq b5661).symm.trans (by decide +kernel : numericMixedCheck b5661 = true), Bool.true_or]

def b5662 : Bucket := ([4071, 342, 1187], [[6, 6, 4, 4, 4, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs5662 : b5662.2.all (fun w => decide (numericShortKey w = b5662.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5662 : (mixedCheck b5662 || distinguishes numericPairs b5662) = true := by
  rw [show mixedCheck b5662 = true from (numericMixedCheck_eq b5662).symm.trans (by decide +kernel : numericMixedCheck b5662 = true), Bool.true_or]

def b5663 : Bucket := ([4071, 344, 1185], [[6, 5, 5, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs5663 : b5663.2.all (fun w => decide (numericShortKey w = b5663.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5663 : (mixedCheck b5663 || distinguishes numericPairs b5663) = true := by
  rw [show mixedCheck b5663 = true from (numericMixedCheck_eq b5663).symm.trans (by decide +kernel : numericMixedCheck b5663 = true), Bool.true_or]

def b5664 : Bucket := ([4072, 363, 1278], [[9, 9, 3, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs5664 : b5664.2.all (fun w => decide (numericShortKey w = b5664.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5664 : (mixedCheck b5664 || distinguishes numericPairs b5664) = true := by
  rw [show mixedCheck b5664 = true from (numericMixedCheck_eq b5664).symm.trans (by decide +kernel : numericMixedCheck b5664 = true), Bool.true_or]

def b5665 : Bucket := ([4072, 369, 1369], [[10, 4, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs5665 : b5665.2.all (fun w => decide (numericShortKey w = b5665.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5665 : (mixedCheck b5665 || distinguishes numericPairs b5665) = true := by
  rw [show mixedCheck b5665 = true from (numericMixedCheck_eq b5665).symm.trans (by decide +kernel : numericMixedCheck b5665 = true), Bool.true_or]

def b5666 : Bucket := ([4072, 372, 1327], [[9, 7, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5666 : b5666.2.all (fun w => decide (numericShortKey w = b5666.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5666 : (mixedCheck b5666 || distinguishes numericPairs b5666) = true := by
  rw [show mixedCheck b5666 = true from (numericMixedCheck_eq b5666).symm.trans (by decide +kernel : numericMixedCheck b5666 = true), Bool.true_or]

def b5667 : Bucket := ([4073, 336, 1156], [[7, 6, 5, 5, 4, 4, 1, 1, 1, 1, 1]])

private theorem hs5667 : b5667.2.all (fun w => decide (numericShortKey w = b5667.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5667 : (mixedCheck b5667 || distinguishes numericPairs b5667) = true := by
  rw [show mixedCheck b5667 = true from (numericMixedCheck_eq b5667).symm.trans (by decide +kernel : numericMixedCheck b5667 = true), Bool.true_or]

def b5668 : Bucket := ([4075, 343, 1195], [[6, 5, 4, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs5668 : b5668.2.all (fun w => decide (numericShortKey w = b5668.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5668 : (mixedCheck b5668 || distinguishes numericPairs b5668) = true := by
  rw [show mixedCheck b5668 = true from (numericMixedCheck_eq b5668).symm.trans (by decide +kernel : numericMixedCheck b5668 = true), Bool.true_or]

def b5669 : Bucket := ([4076, 355, 1260], [[9, 7, 3, 3, 3, 3, 2, 2, 2, 2]])

private theorem hs5669 : b5669.2.all (fun w => decide (numericShortKey w = b5669.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5669 : (mixedCheck b5669 || distinguishes numericPairs b5669) = true := by
  rw [show mixedCheck b5669 = true from (numericMixedCheck_eq b5669).symm.trans (by decide +kernel : numericMixedCheck b5669 = true), Bool.true_or]

def b5670 : Bucket := ([4077, 340, 1150], [[8, 8, 8, 3, 3, 2, 2, 1, 1]])

private theorem hs5670 : b5670.2.all (fun w => decide (numericShortKey w = b5670.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5670 : (mixedCheck b5670 || distinguishes numericPairs b5670) = true := by
  rw [show mixedCheck b5670 = true from (numericMixedCheck_eq b5670).symm.trans (by decide +kernel : numericMixedCheck b5670 = true), Bool.true_or]

def b5671 : Bucket := ([4078, 331, 1132], [[8, 5, 5, 5, 4, 4, 2, 2, 1]])

private theorem hs5671 : b5671.2.all (fun w => decide (numericShortKey w = b5671.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5671 : (mixedCheck b5671 || distinguishes numericPairs b5671) = true := by
  rw [show mixedCheck b5671 = true from (numericMixedCheck_eq b5671).symm.trans (by decide +kernel : numericMixedCheck b5671 = true), Bool.true_or]

def b5672 : Bucket := ([4078, 333, 1146], [[7, 5, 5, 4, 4, 4, 3, 1, 1, 1, 1]])

private theorem hs5672 : b5672.2.all (fun w => decide (numericShortKey w = b5672.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5672 : (mixedCheck b5672 || distinguishes numericPairs b5672) = true := by
  rw [show mixedCheck b5672 = true from (numericMixedCheck_eq b5672).symm.trans (by decide +kernel : numericMixedCheck b5672 = true), Bool.true_or]

def b5673 : Bucket := ([4079, 362, 1272], [[10, 8, 4, 2, 2, 2, 2, 2, 2, 2], [10, 10, 3, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs5673 : b5673.2.all (fun w => decide (numericShortKey w = b5673.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5673 : (mixedCheck b5673 || distinguishes numericPairs b5673) = true := by
  rw [show mixedCheck b5673 = true from (numericMixedCheck_eq b5673).symm.trans (by decide +kernel : numericMixedCheck b5673 = true), Bool.true_or]

def b5674 : Bucket := ([4079, 363, 1333], [[10, 4, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs5674 : b5674.2.all (fun w => decide (numericShortKey w = b5674.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5674 : (mixedCheck b5674 || distinguishes numericPairs b5674) = true := by
  rw [show mixedCheck b5674 = true from (numericMixedCheck_eq b5674).symm.trans (by decide +kernel : numericMixedCheck b5674 = true), Bool.true_or]

def b5675 : Bucket := ([4080, 353, 1268], [[10, 5, 3, 3, 3, 3, 3, 3, 1, 1, 1]])

private theorem hs5675 : b5675.2.all (fun w => decide (numericShortKey w = b5675.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5675 : (mixedCheck b5675 || distinguishes numericPairs b5675) = true := by
  rw [show mixedCheck b5675 = true from (numericMixedCheck_eq b5675).symm.trans (by decide +kernel : numericMixedCheck b5675 = true), Bool.true_or]

def b5676 : Bucket := ([4080, 354, 1284], [[8, 4, 4, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs5676 : b5676.2.all (fun w => decide (numericShortKey w = b5676.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5676 : (mixedCheck b5676 || distinguishes numericPairs b5676) = true := by
  rw [show mixedCheck b5676 = true from (numericMixedCheck_eq b5676).symm.trans (by decide +kernel : numericMixedCheck b5676 = true), Bool.true_or]

def b5677 : Bucket := ([4081, 335, 1134], [[7, 5, 5, 4, 4, 3, 2, 2, 2, 2]])

private theorem hs5677 : b5677.2.all (fun w => decide (numericShortKey w = b5677.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5677 : (mixedCheck b5677 || distinguishes numericPairs b5677) = true := by
  rw [show mixedCheck b5677 = true from (numericMixedCheck_eq b5677).symm.trans (by decide +kernel : numericMixedCheck b5677 = true), Bool.true_or]

def b5678 : Bucket := ([4081, 359, 1269], [[9, 8, 6, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs5678 : b5678.2.all (fun w => decide (numericShortKey w = b5678.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5678 : (mixedCheck b5678 || distinguishes numericPairs b5678) = true := by
  rw [show mixedCheck b5678 = true from (numericMixedCheck_eq b5678).symm.trans (by decide +kernel : numericMixedCheck b5678 = true), Bool.true_or]

def b5679 : Bucket := ([4082, 342, 1181], [[7, 7, 4, 3, 3, 3, 3, 3, 1, 1, 1]])

private theorem hs5679 : b5679.2.all (fun w => decide (numericShortKey w = b5679.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5679 : (mixedCheck b5679 || distinguishes numericPairs b5679) = true := by
  rw [show mixedCheck b5679 = true from (numericMixedCheck_eq b5679).symm.trans (by decide +kernel : numericMixedCheck b5679 = true), Bool.true_or]

def b5680 : Bucket := ([4082, 352, 1226], [[6, 5, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5680 : b5680.2.all (fun w => decide (numericShortKey w = b5680.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5680 : (mixedCheck b5680 || distinguishes numericPairs b5680) = true := by
  rw [show mixedCheck b5680 = true from (numericMixedCheck_eq b5680).symm.trans (by decide +kernel : numericMixedCheck b5680 = true), Bool.true_or]

def b5681 : Bucket := ([4082, 372, 1328], [[9, 8, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5681 : b5681.2.all (fun w => decide (numericShortKey w = b5681.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5681 : (mixedCheck b5681 || distinguishes numericPairs b5681) = true := by
  rw [show mixedCheck b5681 = true from (numericMixedCheck_eq b5681).symm.trans (by decide +kernel : numericMixedCheck b5681 = true), Bool.true_or]

def b5682 : Bucket := ([4082, 378, 1406], [[11, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5682 : b5682.2.all (fun w => decide (numericShortKey w = b5682.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5682 : (mixedCheck b5682 || distinguishes numericPairs b5682) = true := by
  rw [show mixedCheck b5682 = true from (numericMixedCheck_eq b5682).symm.trans (by decide +kernel : numericMixedCheck b5682 = true), Bool.true_or]

def b5683 : Bucket := ([4082, 382, 1418], [[12, 6, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5683 : b5683.2.all (fun w => decide (numericShortKey w = b5683.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5683 : (mixedCheck b5683 || distinguishes numericPairs b5683) = true := by
  rw [show mixedCheck b5683 = true from (numericMixedCheck_eq b5683).symm.trans (by decide +kernel : numericMixedCheck b5683 = true), Bool.true_or]

def b5684 : Bucket := ([4083, 334, 1133], [[7, 5, 5, 5, 3, 3, 3, 2, 2, 1]])

private theorem hs5684 : b5684.2.all (fun w => decide (numericShortKey w = b5684.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5684 : (mixedCheck b5684 || distinguishes numericPairs b5684) = true := by
  rw [show mixedCheck b5684 = true from (numericMixedCheck_eq b5684).symm.trans (by decide +kernel : numericMixedCheck b5684 = true), Bool.true_or]

def b5685 : Bucket := ([4084, 349, 1219], [[8, 5, 5, 5, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs5685 : b5685.2.all (fun w => decide (numericShortKey w = b5685.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5685 : (mixedCheck b5685 || distinguishes numericPairs b5685) = true := by
  rw [show mixedCheck b5685 = true from (numericMixedCheck_eq b5685).symm.trans (by decide +kernel : numericMixedCheck b5685 = true), Bool.true_or]

def b5686 : Bucket := ([4085, 336, 1151], [[6, 6, 5, 4, 4, 3, 3, 2, 1, 1, 1]])

private theorem hs5686 : b5686.2.all (fun w => decide (numericShortKey w = b5686.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5686 : (mixedCheck b5686 || distinguishes numericPairs b5686) = true := by
  rw [show mixedCheck b5686 = true from (numericMixedCheck_eq b5686).symm.trans (by decide +kernel : numericMixedCheck b5686 = true), Bool.true_or]

def b5687 : Bucket := ([4085, 345, 1178], [[8, 8, 8, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs5687 : b5687.2.all (fun w => decide (numericShortKey w = b5687.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5687 : (mixedCheck b5687 || distinguishes numericPairs b5687) = true := by
  rw [show mixedCheck b5687 = true from (numericMixedCheck_eq b5687).symm.trans (by decide +kernel : numericMixedCheck b5687 = true), Bool.true_or]

def b5688 : Bucket := ([4085, 351, 1266], [[9, 5, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs5688 : b5688.2.all (fun w => decide (numericShortKey w = b5688.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5688 : (mixedCheck b5688 || distinguishes numericPairs b5688) = true := by
  rw [show mixedCheck b5688 = true from (numericMixedCheck_eq b5688).symm.trans (by decide +kernel : numericMixedCheck b5688 = true), Bool.true_or]

def b5689 : Bucket := ([4085, 354, 1272], [[7, 6, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs5689 : b5689.2.all (fun w => decide (numericShortKey w = b5689.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5689 : (mixedCheck b5689 || distinguishes numericPairs b5689) = true := by
  rw [show mixedCheck b5689 = true from (numericMixedCheck_eq b5689).symm.trans (by decide +kernel : numericMixedCheck b5689 = true), Bool.true_or]

def b5690 : Bucket := ([4087, 334, 1126], [[7, 7, 6, 5, 3, 3, 3, 1, 1]])

private theorem hs5690 : b5690.2.all (fun w => decide (numericShortKey w = b5690.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5690 : (mixedCheck b5690 || distinguishes numericPairs b5690) = true := by
  rw [show mixedCheck b5690 = true from (numericMixedCheck_eq b5690).symm.trans (by decide +kernel : numericMixedCheck b5690 = true), Bool.true_or]

def b5691 : Bucket := ([4087, 339, 1158], [[6, 5, 5, 4, 3, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs5691 : b5691.2.all (fun w => decide (numericShortKey w = b5691.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5691 : (mixedCheck b5691 || distinguishes numericPairs b5691) = true := by
  rw [show mixedCheck b5691 = true from (numericMixedCheck_eq b5691).symm.trans (by decide +kernel : numericMixedCheck b5691 = true), Bool.true_or]

def b5692 : Bucket := ([4088, 347, 1186], [[7, 6, 6, 4, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs5692 : b5692.2.all (fun w => decide (numericShortKey w = b5692.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5692 : (mixedCheck b5692 || distinguishes numericPairs b5692) = true := by
  rw [show mixedCheck b5692 = true from (numericMixedCheck_eq b5692).symm.trans (by decide +kernel : numericMixedCheck b5692 = true), Bool.true_or]

def b5693 : Bucket := ([4088, 356, 1235], [[7, 5, 5, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5693 : b5693.2.all (fun w => decide (numericShortKey w = b5693.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5693 : (mixedCheck b5693 || distinguishes numericPairs b5693) = true := by
  rw [show mixedCheck b5693 = true from (numericMixedCheck_eq b5693).symm.trans (by decide +kernel : numericMixedCheck b5693 = true), Bool.true_or]

def b5694 : Bucket := ([4089, 341, 1185], [[6, 6, 4, 4, 3, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs5694 : b5694.2.all (fun w => decide (numericShortKey w = b5694.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5694 : (mixedCheck b5694 || distinguishes numericPairs b5694) = true := by
  rw [show mixedCheck b5694 = true from (numericMixedCheck_eq b5694).symm.trans (by decide +kernel : numericMixedCheck b5694 = true), Bool.true_or]

def b5695 : Bucket := ([4089, 361, 1295], [[8, 7, 4, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs5695 : b5695.2.all (fun w => decide (numericShortKey w = b5695.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5695 : (mixedCheck b5695 || distinguishes numericPairs b5695) = true := by
  rw [show mixedCheck b5695 = true from (numericMixedCheck_eq b5695).symm.trans (by decide +kernel : numericMixedCheck b5695 = true), Bool.true_or]

def b5696 : Bucket := ([4090, 345, 1200], [[6, 5, 4, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs5696 : b5696.2.all (fun w => decide (numericShortKey w = b5696.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5696 : (mixedCheck b5696 || distinguishes numericPairs b5696) = true := by
  rw [show mixedCheck b5696 = true from (numericMixedCheck_eq b5696).symm.trans (by decide +kernel : numericMixedCheck b5696 = true), Bool.true_or]

def b5697 : Bucket := ([4090, 353, 1271], [[7, 5, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs5697 : b5697.2.all (fun w => decide (numericShortKey w = b5697.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5697 : (mixedCheck b5697 || distinguishes numericPairs b5697) = true := by
  rw [show mixedCheck b5697 = true from (numericMixedCheck_eq b5697).symm.trans (by decide +kernel : numericMixedCheck b5697 = true), Bool.true_or]

def b5698 : Bucket := ([4090, 370, 1333], [[8, 8, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5698 : b5698.2.all (fun w => decide (numericShortKey w = b5698.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5698 : (mixedCheck b5698 || distinguishes numericPairs b5698) = true := by
  rw [show mixedCheck b5698 = true from (numericMixedCheck_eq b5698).symm.trans (by decide +kernel : numericMixedCheck b5698 = true), Bool.true_or]

def b5699 : Bucket := ([4090, 372, 1380], [[11, 9, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5699 : b5699.2.all (fun w => decide (numericShortKey w = b5699.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5699 : (mixedCheck b5699 || distinguishes numericPairs b5699) = true := by
  rw [show mixedCheck b5699 = true from (numericMixedCheck_eq b5699).symm.trans (by decide +kernel : numericMixedCheck b5699 = true), Bool.true_or]

def b5700 : Bucket := ([4091, 366, 1345], [[10, 5, 5, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs5700 : b5700.2.all (fun w => decide (numericShortKey w = b5700.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5700 : (mixedCheck b5700 || distinguishes numericPairs b5700) = true := by
  rw [show mixedCheck b5700 = true from (numericMixedCheck_eq b5700).symm.trans (by decide +kernel : numericMixedCheck b5700 = true), Bool.true_or]

def b5701 : Bucket := ([4092, 368, 1325], [[11, 7, 3, 2, 2, 2, 2, 2, 2, 2, 1], [11, 10, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs5701 : b5701.2.all (fun w => decide (numericShortKey w = b5701.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5701 : (mixedCheck b5701 || distinguishes numericPairs b5701) = true := by
  rw [show mixedCheck b5701 = true from (numericMixedCheck_eq b5701).symm.trans (by decide +kernel : numericMixedCheck b5701 = true), Bool.true_or]

def b5702 : Bucket := ([4093, 326, 1086], [[7, 6, 5, 5, 5, 3, 2, 2, 1]])

private theorem hs5702 : b5702.2.all (fun w => decide (numericShortKey w = b5702.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5702 : (mixedCheck b5702 || distinguishes numericPairs b5702) = true := by
  rw [show mixedCheck b5702 = true from (numericMixedCheck_eq b5702).symm.trans (by decide +kernel : numericMixedCheck b5702 = true), Bool.true_or]

def b5703 : Bucket := ([4093, 348, 1219], [[6, 5, 5, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs5703 : b5703.2.all (fun w => decide (numericShortKey w = b5703.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5703 : (mixedCheck b5703 || distinguishes numericPairs b5703) = true := by
  rw [show mixedCheck b5703 = true from (numericMixedCheck_eq b5703).symm.trans (by decide +kernel : numericMixedCheck b5703 = true), Bool.true_or]

def b5704 : Bucket := ([4093, 352, 1254], [[8, 7, 3, 3, 3, 3, 3, 2, 2, 1, 1]])

private theorem hs5704 : b5704.2.all (fun w => decide (numericShortKey w = b5704.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5704 : (mixedCheck b5704 || distinguishes numericPairs b5704) = true := by
  rw [show mixedCheck b5704 = true from (numericMixedCheck_eq b5704).symm.trans (by decide +kernel : numericMixedCheck b5704 = true), Bool.true_or]

def b5705 : Bucket := ([4094, 341, 1205], [[9, 6, 6, 5, 5, 1, 1, 1, 1, 1]])

private theorem hs5705 : b5705.2.all (fun w => decide (numericShortKey w = b5705.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5705 : (mixedCheck b5705 || distinguishes numericPairs b5705) = true := by
  rw [show mixedCheck b5705 = true from (numericMixedCheck_eq b5705).symm.trans (by decide +kernel : numericMixedCheck b5705 = true), Bool.true_or]

def b5706 : Bucket := ([4094, 354, 1253], [[6, 6, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5706 : b5706.2.all (fun w => decide (numericShortKey w = b5706.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5706 : (mixedCheck b5706 || distinguishes numericPairs b5706) = true := by
  rw [show mixedCheck b5706 = true from (numericMixedCheck_eq b5706).symm.trans (by decide +kernel : numericMixedCheck b5706 = true), Bool.true_or]

def b5707 : Bucket := ([4094, 379, 1401], [[11, 6, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5707 : b5707.2.all (fun w => decide (numericShortKey w = b5707.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5707 : (mixedCheck b5707 || distinguishes numericPairs b5707) = true := by
  rw [show mixedCheck b5707 = true from (numericMixedCheck_eq b5707).symm.trans (by decide +kernel : numericMixedCheck b5707 = true), Bool.true_or]

def b5708 : Bucket := ([4094, 380, 1417], [[12, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5708 : b5708.2.all (fun w => decide (numericShortKey w = b5708.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5708 : (mixedCheck b5708 || distinguishes numericPairs b5708) = true := by
  rw [show mixedCheck b5708 = true from (numericMixedCheck_eq b5708).symm.trans (by decide +kernel : numericMixedCheck b5708 = true), Bool.true_or]

def b5709 : Bucket := ([4095, 360, 1261], [[8, 6, 6, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5709 : b5709.2.all (fun w => decide (numericShortKey w = b5709.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5709 : (mixedCheck b5709 || distinguishes numericPairs b5709) = true := by
  rw [show mixedCheck b5709 = true from (numericMixedCheck_eq b5709).symm.trans (by decide +kernel : numericMixedCheck b5709 = true), Bool.true_or]

def b5710 : Bucket := ([4095, 384, 1422], [[14, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], [14, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5710 : b5710.2.all (fun w => decide (numericShortKey w = b5710.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5710 : (mixedCheck b5710 || distinguishes numericPairs b5710) = true := by
  rw [show mixedCheck b5710 = true from (numericMixedCheck_eq b5710).symm.trans (by decide +kernel : numericMixedCheck b5710 = true), Bool.true_or]

def b5711 : Bucket := ([4096, 383, 1417], [[13, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5711 : b5711.2.all (fun w => decide (numericShortKey w = b5711.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5711 : (mixedCheck b5711 || distinguishes numericPairs b5711) = true := by
  rw [show mixedCheck b5711 = true from (numericMixedCheck_eq b5711).symm.trans (by decide +kernel : numericMixedCheck b5711 = true), Bool.true_or]

def b5712 : Bucket := ([4097, 328, 1113], [[7, 5, 5, 4, 4, 4, 3, 2, 1, 1]])

private theorem hs5712 : b5712.2.all (fun w => decide (numericShortKey w = b5712.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5712 : (mixedCheck b5712 || distinguishes numericPairs b5712) = true := by
  rw [show mixedCheck b5712 = true from (numericMixedCheck_eq b5712).symm.trans (by decide +kernel : numericMixedCheck b5712 = true), Bool.true_or]

def b5713 : Bucket := ([4098, 345, 1193], [[7, 7, 7, 4, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs5713 : b5713.2.all (fun w => decide (numericShortKey w = b5713.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5713 : (mixedCheck b5713 || distinguishes numericPairs b5713) = true := by
  rw [show mixedCheck b5713 = true from (numericMixedCheck_eq b5713).symm.trans (by decide +kernel : numericMixedCheck b5713 = true), Bool.true_or]

def b5714 : Bucket := ([4098, 363, 1321], [[8, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5714 : b5714.2.all (fun w => decide (numericShortKey w = b5714.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5714 : (mixedCheck b5714 || distinguishes numericPairs b5714) = true := by
  rw [show mixedCheck b5714 = true from (numericMixedCheck_eq b5714).symm.trans (by decide +kernel : numericMixedCheck b5714 = true), Bool.true_or]

def b5715 : Bucket := ([4098, 369, 1347], [[9, 5, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5715 : b5715.2.all (fun w => decide (numericShortKey w = b5715.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5715 : (mixedCheck b5715 || distinguishes numericPairs b5715) = true := by
  rw [show mixedCheck b5715 = true from (numericMixedCheck_eq b5715).symm.trans (by decide +kernel : numericMixedCheck b5715 = true), Bool.true_or]

def b5716 : Bucket := ([4098, 380, 1406], [[12, 7, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5716 : b5716.2.all (fun w => decide (numericShortKey w = b5716.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5716 : (mixedCheck b5716 || distinguishes numericPairs b5716) = true := by
  rw [show mixedCheck b5716 = true from (numericMixedCheck_eq b5716).symm.trans (by decide +kernel : numericMixedCheck b5716 = true), Bool.true_or]

def b5717 : Bucket := ([4100, 328, 1095], [[7, 6, 6, 5, 4, 3, 3, 1, 1]])

private theorem hs5717 : b5717.2.all (fun w => decide (numericShortKey w = b5717.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5717 : (mixedCheck b5717 || distinguishes numericPairs b5717) = true := by
  rw [show mixedCheck b5717 = true from (numericMixedCheck_eq b5717).symm.trans (by decide +kernel : numericMixedCheck b5717 = true), Bool.true_or]

def b5718 : Bucket := ([4100, 374, 1398], [[11, 4, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5718 : b5718.2.all (fun w => decide (numericShortKey w = b5718.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5718 : (mixedCheck b5718 || distinguishes numericPairs b5718) = true := by
  rw [show mixedCheck b5718 = true from (numericMixedCheck_eq b5718).symm.trans (by decide +kernel : numericMixedCheck b5718 = true), Bool.true_or]

def b5719 : Bucket := ([4101, 340, 1158], [[7, 6, 6, 3, 3, 3, 3, 2, 2, 1]])

private theorem hs5719 : b5719.2.all (fun w => decide (numericShortKey w = b5719.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5719 : (mixedCheck b5719 || distinguishes numericPairs b5719) = true := by
  rw [show mixedCheck b5719 = true from (numericMixedCheck_eq b5719).symm.trans (by decide +kernel : numericMixedCheck b5719 = true), Bool.true_or]

def b5720 : Bucket := ([4103, 334, 1148], [[7, 5, 5, 5, 4, 4, 2, 1, 1, 1, 1]])

private theorem hs5720 : b5720.2.all (fun w => decide (numericShortKey w = b5720.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5720 : (mixedCheck b5720 || distinguishes numericPairs b5720) = true := by
  rw [show mixedCheck b5720 = true from (numericMixedCheck_eq b5720).symm.trans (by decide +kernel : numericMixedCheck b5720 = true), Bool.true_or]

def b5721 : Bucket := ([4103, 354, 1256], [[6, 6, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs5721 : b5721.2.all (fun w => decide (numericShortKey w = b5721.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5721 : (mixedCheck b5721 || distinguishes numericPairs b5721) = true := by
  rw [show mixedCheck b5721 = true from (numericMixedCheck_eq b5721).symm.trans (by decide +kernel : numericMixedCheck b5721 = true), Bool.true_or]

def b5722 : Bucket := ([4103, 362, 1276], [[10, 8, 3, 3, 2, 2, 2, 2, 2, 2], [10, 10, 4, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs5722 : b5722.2.all (fun w => decide (numericShortKey w = b5722.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5722 : (mixedCheck b5722 || distinguishes numericPairs b5722) = true := by
  rw [show mixedCheck b5722 = true from (numericMixedCheck_eq b5722).symm.trans (by decide +kernel : numericMixedCheck b5722 = true), Bool.true_or]

def b5723 : Bucket := ([4105, 336, 1158], [[9, 5, 4, 4, 4, 3, 3, 3, 1], [9, 8, 8, 5, 2, 1, 1, 1, 1]])

private theorem hs5723 : b5723.2.all (fun w => decide (numericShortKey w = b5723.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5723 : (mixedCheck b5723 || distinguishes numericPairs b5723) = true := by
  rw [show mixedCheck b5723 = true from (numericMixedCheck_eq b5723).symm.trans (by decide +kernel : numericMixedCheck b5723 = true), Bool.true_or]

def b5724 : Bucket := ([4105, 344, 1195], [[6, 5, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs5724 : b5724.2.all (fun w => decide (numericShortKey w = b5724.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5724 : (mixedCheck b5724 || distinguishes numericPairs b5724) = true := by
  rw [show mixedCheck b5724 = true from (numericMixedCheck_eq b5724).symm.trans (by decide +kernel : numericMixedCheck b5724 = true), Bool.true_or]

def b5725 : Bucket := ([4105, 352, 1228], [[8, 7, 7, 5, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5725 : b5725.2.all (fun w => decide (numericShortKey w = b5725.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5725 : (mixedCheck b5725 || distinguishes numericPairs b5725) = true := by
  rw [show mixedCheck b5725 = true from (numericMixedCheck_eq b5725).symm.trans (by decide +kernel : numericMixedCheck b5725 = true), Bool.true_or]

def b5726 : Bucket := ([4105, 364, 1309], [[8, 7, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5726 : b5726.2.all (fun w => decide (numericShortKey w = b5726.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5726 : (mixedCheck b5726 || distinguishes numericPairs b5726) = true := by
  rw [show mixedCheck b5726 = true from (numericMixedCheck_eq b5726).symm.trans (by decide +kernel : numericMixedCheck b5726 = true), Bool.true_or]

def b5727 : Bucket := ([4105, 381, 1440], [[12, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5727 : b5727.2.all (fun w => decide (numericShortKey w = b5727.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5727 : (mixedCheck b5727 || distinguishes numericPairs b5727) = true := by
  rw [show mixedCheck b5727 = true from (numericMixedCheck_eq b5727).symm.trans (by decide +kernel : numericMixedCheck b5727 = true), Bool.true_or]

def b5728 : Bucket := ([4105, 382, 1444], [[13, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1], [13, 6, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5728 : b5728.2.all (fun w => decide (numericShortKey w = b5728.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5728 : (mixedCheck b5728 || distinguishes numericPairs b5728) = true := by
  rw [show mixedCheck b5728 = true from (numericMixedCheck_eq b5728).symm.trans (by decide +kernel : numericMixedCheck b5728 = true), Bool.true_or]

def b5729 : Bucket := ([4106, 340, 1156], [[7, 5, 5, 4, 3, 2, 2, 2, 2, 2, 2]])

private theorem hs5729 : b5729.2.all (fun w => decide (numericShortKey w = b5729.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5729 : (mixedCheck b5729 || distinguishes numericPairs b5729) = true := by
  rw [show mixedCheck b5729 = true from (numericMixedCheck_eq b5729).symm.trans (by decide +kernel : numericMixedCheck b5729 = true), Bool.true_or]

def b5730 : Bucket := ([4106, 345, 1191], [[6, 6, 5, 4, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs5730 : b5730.2.all (fun w => decide (numericShortKey w = b5730.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5730 : (mixedCheck b5730 || distinguishes numericPairs b5730) = true := by
  rw [show mixedCheck b5730 = true from (numericMixedCheck_eq b5730).symm.trans (by decide +kernel : numericMixedCheck b5730 = true), Bool.true_or]

def b5731 : Bucket := ([4106, 345, 1199], [[6, 6, 5, 4, 4, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs5731 : b5731.2.all (fun w => decide (numericShortKey w = b5731.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5731 : (mixedCheck b5731 || distinguishes numericPairs b5731) = true := by
  rw [show mixedCheck b5731 = true from (numericMixedCheck_eq b5731).symm.trans (by decide +kernel : numericMixedCheck b5731 = true), Bool.true_or]

def b5732 : Bucket := ([4107, 374, 1372], [[10, 5, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5732 : b5732.2.all (fun w => decide (numericShortKey w = b5732.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5732 : (mixedCheck b5732 || distinguishes numericPairs b5732) = true := by
  rw [show mixedCheck b5732 = true from (numericMixedCheck_eq b5732).symm.trans (by decide +kernel : numericMixedCheck b5732 = true), Bool.true_or]

def b5733 : Bucket := ([4108, 356, 1250], [[7, 7, 6, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5733 : b5733.2.all (fun w => decide (numericShortKey w = b5733.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5733 : (mixedCheck b5733 || distinguishes numericPairs b5733) = true := by
  rw [show mixedCheck b5733 = true from (numericMixedCheck_eq b5733).symm.trans (by decide +kernel : numericMixedCheck b5733 = true), Bool.true_or]

def b5734 : Bucket := ([4108, 360, 1268], [[7, 5, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5734 : b5734.2.all (fun w => decide (numericShortKey w = b5734.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5734 : (mixedCheck b5734 || distinguishes numericPairs b5734) = true := by
  rw [show mixedCheck b5734 = true from (numericMixedCheck_eq b5734).symm.trans (by decide +kernel : numericMixedCheck b5734 = true), Bool.true_or]

def b5735 : Bucket := ([4109, 338, 1135], [[7, 7, 7, 4, 3, 3, 2, 2, 1]])

private theorem hs5735 : b5735.2.all (fun w => decide (numericShortKey w = b5735.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5735 : (mixedCheck b5735 || distinguishes numericPairs b5735) = true := by
  rw [show mixedCheck b5735 = true from (numericMixedCheck_eq b5735).symm.trans (by decide +kernel : numericMixedCheck b5735 = true), Bool.true_or]

def b5736 : Bucket := ([4109, 338, 1159], [[6, 6, 5, 4, 3, 3, 3, 2, 2, 1, 1]])

private theorem hs5736 : b5736.2.all (fun w => decide (numericShortKey w = b5736.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5736 : (mixedCheck b5736 || distinguishes numericPairs b5736) = true := by
  rw [show mixedCheck b5736 = true from (numericMixedCheck_eq b5736).symm.trans (by decide +kernel : numericMixedCheck b5736 = true), Bool.true_or]

def b5737 : Bucket := ([4109, 345, 1210], [[8, 5, 5, 5, 5, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs5737 : b5737.2.all (fun w => decide (numericShortKey w = b5737.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5737 : (mixedCheck b5737 || distinguishes numericPairs b5737) = true := by
  rw [show mixedCheck b5737 = true from (numericMixedCheck_eq b5737).symm.trans (by decide +kernel : numericMixedCheck b5737 = true), Bool.true_or]

def b5738 : Bucket := ([4109, 376, 1404], [[12, 4, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs5738 : b5738.2.all (fun w => decide (numericShortKey w = b5738.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5738 : (mixedCheck b5738 || distinguishes numericPairs b5738) = true := by
  rw [show mixedCheck b5738 = true from (numericMixedCheck_eq b5738).symm.trans (by decide +kernel : numericMixedCheck b5738 = true), Bool.true_or]

def b5739 : Bucket := ([4110, 331, 1127], [[7, 6, 4, 4, 4, 3, 3, 3, 1, 1]])

private theorem hs5739 : b5739.2.all (fun w => decide (numericShortKey w = b5739.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5739 : (mixedCheck b5739 || distinguishes numericPairs b5739) = true := by
  rw [show mixedCheck b5739 = true from (numericMixedCheck_eq b5739).symm.trans (by decide +kernel : numericMixedCheck b5739 = true), Bool.true_or]

def b5740 : Bucket := ([4110, 345, 1195], [[6, 5, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs5740 : b5740.2.all (fun w => decide (numericShortKey w = b5740.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5740 : (mixedCheck b5740 || distinguishes numericPairs b5740) = true := by
  rw [show mixedCheck b5740 = true from (numericMixedCheck_eq b5740).symm.trans (by decide +kernel : numericMixedCheck b5740 = true), Bool.true_or]

def b5741 : Bucket := ([4110, 350, 1255], [[8, 5, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs5741 : b5741.2.all (fun w => decide (numericShortKey w = b5741.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5741 : (mixedCheck b5741 || distinguishes numericPairs b5741) = true := by
  rw [show mixedCheck b5741 = true from (numericMixedCheck_eq b5741).symm.trans (by decide +kernel : numericMixedCheck b5741 = true), Bool.true_or]

def b5742 : Bucket := ([4110, 362, 1335], [[9, 4, 4, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5742 : b5742.2.all (fun w => decide (numericShortKey w = b5742.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5742 : (mixedCheck b5742 || distinguishes numericPairs b5742) = true := by
  rw [show mixedCheck b5742 = true from (numericMixedCheck_eq b5742).symm.trans (by decide +kernel : numericMixedCheck b5742 = true), Bool.true_or]

def b5743 : Bucket := ([4110, 382, 1424], [[13, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5743 : b5743.2.all (fun w => decide (numericShortKey w = b5743.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5743 : (mixedCheck b5743 || distinguishes numericPairs b5743) = true := by
  rw [show mixedCheck b5743 = true from (numericMixedCheck_eq b5743).symm.trans (by decide +kernel : numericMixedCheck b5743 = true), Bool.true_or]

def b5744 : Bucket := ([4111, 376, 1393], [[10, 5, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5744 : b5744.2.all (fun w => decide (numericShortKey w = b5744.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5744 : (mixedCheck b5744 || distinguishes numericPairs b5744) = true := by
  rw [show mixedCheck b5744 = true from (numericMixedCheck_eq b5744).symm.trans (by decide +kernel : numericMixedCheck b5744 = true), Bool.true_or]

def b5745 : Bucket := ([4112, 367, 1328], [[8, 6, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5745 : b5745.2.all (fun w => decide (numericShortKey w = b5745.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5745 : (mixedCheck b5745 || distinguishes numericPairs b5745) = true := by
  rw [show mixedCheck b5745 = true from (numericMixedCheck_eq b5745).symm.trans (by decide +kernel : numericMixedCheck b5745 = true), Bool.true_or]

def b5746 : Bucket := ([4113, 330, 1128], [[8, 5, 5, 4, 4, 4, 3, 2, 1]])

private theorem hs5746 : b5746.2.all (fun w => decide (numericShortKey w = b5746.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5746 : (mixedCheck b5746 || distinguishes numericPairs b5746) = true := by
  rw [show mixedCheck b5746 = true from (numericMixedCheck_eq b5746).symm.trans (by decide +kernel : numericMixedCheck b5746 = true), Bool.true_or]

def b5747 : Bucket := ([4113, 359, 1267], [[7, 5, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5747 : b5747.2.all (fun w => decide (numericShortKey w = b5747.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5747 : (mixedCheck b5747 || distinguishes numericPairs b5747) = true := by
  rw [show mixedCheck b5747 = true from (numericMixedCheck_eq b5747).symm.trans (by decide +kernel : numericMixedCheck b5747 = true), Bool.true_or]

def b5748 : Bucket := ([4113, 368, 1303], [[8, 7, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5748 : b5748.2.all (fun w => decide (numericShortKey w = b5748.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5748 : (mixedCheck b5748 || distinguishes numericPairs b5748) = true := by
  rw [show mixedCheck b5748 = true from (numericMixedCheck_eq b5748).symm.trans (by decide +kernel : numericMixedCheck b5748 = true), Bool.true_or]

def b5749 : Bucket := ([4113, 384, 1422], [[14, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], [14, 6, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5749 : b5749.2.all (fun w => decide (numericShortKey w = b5749.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5749 : (mixedCheck b5749 || distinguishes numericPairs b5749) = true := by
  rw [show mixedCheck b5749 = true from (numericMixedCheck_eq b5749).symm.trans (by decide +kernel : numericMixedCheck b5749 = true), Bool.true_or]

def b5750 : Bucket := ([4114, 358, 1306], [[8, 4, 4, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs5750 : b5750.2.all (fun w => decide (numericShortKey w = b5750.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5750 : (mixedCheck b5750 || distinguishes numericPairs b5750) = true := by
  rw [show mixedCheck b5750 = true from (numericMixedCheck_eq b5750).symm.trans (by decide +kernel : numericMixedCheck b5750 = true), Bool.true_or]

def b5751 : Bucket := ([4115, 350, 1255], [[7, 4, 4, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs5751 : b5751.2.all (fun w => decide (numericShortKey w = b5751.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5751 : (mixedCheck b5751 || distinguishes numericPairs b5751) = true := by
  rw [show mixedCheck b5751 = true from (numericMixedCheck_eq b5751).symm.trans (by decide +kernel : numericMixedCheck b5751 = true), Bool.true_or]

def b5752 : Bucket := ([4115, 357, 1265], [[6, 6, 5, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5752 : b5752.2.all (fun w => decide (numericShortKey w = b5752.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5752 : (mixedCheck b5752 || distinguishes numericPairs b5752) = true := by
  rw [show mixedCheck b5752 = true from (numericMixedCheck_eq b5752).symm.trans (by decide +kernel : numericMixedCheck b5752 = true), Bool.true_or]

def b5753 : Bucket := ([4115, 361, 1333], [[9, 4, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs5753 : b5753.2.all (fun w => decide (numericShortKey w = b5753.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5753 : (mixedCheck b5753 || distinguishes numericPairs b5753) = true := by
  rw [show mixedCheck b5753 = true from (numericMixedCheck_eq b5753).symm.trans (by decide +kernel : numericMixedCheck b5753 = true), Bool.true_or]

def b5754 : Bucket := ([4116, 342, 1211], [[9, 6, 6, 6, 4, 1, 1, 1, 1, 1]])

private theorem hs5754 : b5754.2.all (fun w => decide (numericShortKey w = b5754.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5754 : (mixedCheck b5754 || distinguishes numericPairs b5754) = true := by
  rw [show mixedCheck b5754 = true from (numericMixedCheck_eq b5754).symm.trans (by decide +kernel : numericMixedCheck b5754 = true), Bool.true_or]

def b5755 : Bucket := ([4116, 345, 1184], [[7, 7, 5, 3, 3, 3, 2, 2, 2, 2]])

private theorem hs5755 : b5755.2.all (fun w => decide (numericShortKey w = b5755.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5755 : (mixedCheck b5755 || distinguishes numericPairs b5755) = true := by
  rw [show mixedCheck b5755 = true from (numericMixedCheck_eq b5755).symm.trans (by decide +kernel : numericMixedCheck b5755 = true), Bool.true_or]

def b5756 : Bucket := ([4116, 351, 1248], [[8, 6, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs5756 : b5756.2.all (fun w => decide (numericShortKey w = b5756.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5756 : (mixedCheck b5756 || distinguishes numericPairs b5756) = true := by
  rw [show mixedCheck b5756 = true from (numericMixedCheck_eq b5756).symm.trans (by decide +kernel : numericMixedCheck b5756 = true), Bool.true_or]

def b5757 : Bucket := ([4116, 359, 1307], [[10, 8, 7, 4, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5757 : b5757.2.all (fun w => decide (numericShortKey w = b5757.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5757 : (mixedCheck b5757 || distinguishes numericPairs b5757) = true := by
  rw [show mixedCheck b5757 = true from (numericMixedCheck_eq b5757).symm.trans (by decide +kernel : numericMixedCheck b5757 = true), Bool.true_or]

def b5758 : Bucket := ([4116, 363, 1295], [[7, 7, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5758 : b5758.2.all (fun w => decide (numericShortKey w = b5758.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5758 : (mixedCheck b5758 || distinguishes numericPairs b5758) = true := by
  rw [show mixedCheck b5758 = true from (numericMixedCheck_eq b5758).symm.trans (by decide +kernel : numericMixedCheck b5758 = true), Bool.true_or]

def b5759 : Bucket := ([4116, 372, 1356], [[9, 8, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs5759 : b5759.2.all (fun w => decide (numericShortKey w = b5759.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5759 : (mixedCheck b5759 || distinguishes numericPairs b5759) = true := by
  rw [show mixedCheck b5759 = true from (numericMixedCheck_eq b5759).symm.trans (by decide +kernel : numericMixedCheck b5759 = true), Bool.true_or]

def chunk44 : List Bucket := [b5632, b5633, b5634, b5635, b5636, b5637, b5638, b5639, b5640, b5641, b5642, b5643, b5644, b5645, b5646, b5647, b5648, b5649, b5650, b5651, b5652, b5653, b5654, b5655, b5656, b5657, b5658, b5659, b5660, b5661, b5662, b5663, b5664, b5665, b5666, b5667, b5668, b5669, b5670, b5671, b5672, b5673, b5674, b5675, b5676, b5677, b5678, b5679, b5680, b5681, b5682, b5683, b5684, b5685, b5686, b5687, b5688, b5689, b5690, b5691, b5692, b5693, b5694, b5695, b5696, b5697, b5698, b5699, b5700, b5701, b5702, b5703, b5704, b5705, b5706, b5707, b5708, b5709, b5710, b5711, b5712, b5713, b5714, b5715, b5716, b5717, b5718, b5719, b5720, b5721, b5722, b5723, b5724, b5725, b5726, b5727, b5728, b5729, b5730, b5731, b5732, b5733, b5734, b5735, b5736, b5737, b5738, b5739, b5740, b5741, b5742, b5743, b5744, b5745, b5746, b5747, b5748, b5749, b5750, b5751, b5752, b5753, b5754, b5755, b5756, b5757, b5758, b5759]

theorem chunk44_checks : chunk44.all (fun g => mixedCheck g || distinguishes numericPairs g) = true := by
  simp only [chunk44, List.all_cons, List.all_nil, Bool.true_and, pass5632, pass5633, pass5634, pass5635, pass5636, pass5637, pass5638, pass5639, pass5640, pass5641, pass5642, pass5643, pass5644, pass5645, pass5646, pass5647, pass5648, pass5649, pass5650, pass5651, pass5652, pass5653, pass5654, pass5655, pass5656, pass5657, pass5658, pass5659, pass5660, pass5661, pass5662, pass5663, pass5664, pass5665, pass5666, pass5667, pass5668, pass5669, pass5670, pass5671, pass5672, pass5673, pass5674, pass5675, pass5676, pass5677, pass5678, pass5679, pass5680, pass5681, pass5682, pass5683, pass5684, pass5685, pass5686, pass5687, pass5688, pass5689, pass5690, pass5691, pass5692, pass5693, pass5694, pass5695, pass5696, pass5697, pass5698, pass5699, pass5700, pass5701, pass5702, pass5703, pass5704, pass5705, pass5706, pass5707, pass5708, pass5709, pass5710, pass5711, pass5712, pass5713, pass5714, pass5715, pass5716, pass5717, pass5718, pass5719, pass5720, pass5721, pass5722, pass5723, pass5724, pass5725, pass5726, pass5727, pass5728, pass5729, pass5730, pass5731, pass5732, pass5733, pass5734, pass5735, pass5736, pass5737, pass5738, pass5739, pass5740, pass5741, pass5742, pass5743, pass5744, pass5745, pass5746, pass5747, pass5748, pass5749, pass5750, pass5751, pass5752, pass5753, pass5754, pass5755, pass5756, pass5757, pass5758, pass5759]

theorem chunk44_keys : chunk44.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk44, List.all_cons, List.all_nil, Bool.true_and, hs5632, hs5633, hs5634, hs5635, hs5636, hs5637, hs5638, hs5639, hs5640, hs5641, hs5642, hs5643, hs5644, hs5645, hs5646, hs5647, hs5648, hs5649, hs5650, hs5651, hs5652, hs5653, hs5654, hs5655, hs5656, hs5657, hs5658, hs5659, hs5660, hs5661, hs5662, hs5663, hs5664, hs5665, hs5666, hs5667, hs5668, hs5669, hs5670, hs5671, hs5672, hs5673, hs5674, hs5675, hs5676, hs5677, hs5678, hs5679, hs5680, hs5681, hs5682, hs5683, hs5684, hs5685, hs5686, hs5687, hs5688, hs5689, hs5690, hs5691, hs5692, hs5693, hs5694, hs5695, hs5696, hs5697, hs5698, hs5699, hs5700, hs5701, hs5702, hs5703, hs5704, hs5705, hs5706, hs5707, hs5708, hs5709, hs5710, hs5711, hs5712, hs5713, hs5714, hs5715, hs5716, hs5717, hs5718, hs5719, hs5720, hs5721, hs5722, hs5723, hs5724, hs5725, hs5726, hs5727, hs5728, hs5729, hs5730, hs5731, hs5732, hs5733, hs5734, hs5735, hs5736, hs5737, hs5738, hs5739, hs5740, hs5741, hs5742, hs5743, hs5744, hs5745, hs5746, hs5747, hs5748, hs5749, hs5750, hs5751, hs5752, hs5753, hs5754, hs5755, hs5756, hs5757, hs5758, hs5759]

end AllDiagrams.NumericCompact36
