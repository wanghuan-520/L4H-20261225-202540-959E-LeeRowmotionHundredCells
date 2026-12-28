import Area38Feature

import ListCornerPeriodComparison

import MemoKey

namespace AllDiagrams.NumericCompact38

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b4608 : Bucket := ([3927, 355, 1190], [[6, 6, 5, 5, 4, 4, 4, 1, 1, 1, 1]])

private theorem hs4608 : b4608.2.all (fun w => decide (numericShortKey w = b4608.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4608 : (mixedCheck b4608 || distinguishes numericPairs b4608) = true := by
  rw [show mixedCheck b4608 = true from (numericMixedCheck_eq b4608).symm.trans (by decide +kernel : numericMixedCheck b4608 = true), Bool.true_or]

private theorem pass4608 : (mixedCheck b4608 || distinguishes numericPairs b4608 || distinguishes area38Feature b4608) = true := by
  rw [baseline4608, Bool.true_or]

def b4609 : Bucket := ([3927, 370, 1217], [[6, 6, 6, 6, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs4609 : b4609.2.all (fun w => decide (numericShortKey w = b4609.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4609 : (mixedCheck b4609 || distinguishes numericPairs b4609) = true := by
  rw [show mixedCheck b4609 = true from (numericMixedCheck_eq b4609).symm.trans (by decide +kernel : numericMixedCheck b4609 = true), Bool.true_or]

private theorem pass4609 : (mixedCheck b4609 || distinguishes numericPairs b4609 || distinguishes area38Feature b4609) = true := by
  rw [baseline4609, Bool.true_or]

def b4610 : Bucket := ([3927, 378, 1285], [[6, 5, 5, 5, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs4610 : b4610.2.all (fun w => decide (numericShortKey w = b4610.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4610 : (mixedCheck b4610 || distinguishes numericPairs b4610) = true := by
  rw [show mixedCheck b4610 = true from (numericMixedCheck_eq b4610).symm.trans (by decide +kernel : numericMixedCheck b4610 = true), Bool.true_or]

private theorem pass4610 : (mixedCheck b4610 || distinguishes numericPairs b4610 || distinguishes area38Feature b4610) = true := by
  rw [baseline4610, Bool.true_or]

def b4611 : Bucket := ([3927, 414, 1546], [[11, 4, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4611 : b4611.2.all (fun w => decide (numericShortKey w = b4611.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4611 : (mixedCheck b4611 || distinguishes numericPairs b4611) = true := by
  rw [show mixedCheck b4611 = true from (numericMixedCheck_eq b4611).symm.trans (by decide +kernel : numericMixedCheck b4611 = true), Bool.true_or]

private theorem pass4611 : (mixedCheck b4611 || distinguishes numericPairs b4611 || distinguishes area38Feature b4611) = true := by
  rw [baseline4611, Bool.true_or]

def b4612 : Bucket := ([3928, 349, 1134], [[7, 7, 7, 6, 5, 3, 2, 1]])

private theorem hs4612 : b4612.2.all (fun w => decide (numericShortKey w = b4612.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4612 : (mixedCheck b4612 || distinguishes numericPairs b4612) = true := by
  rw [show mixedCheck b4612 = true from (numericMixedCheck_eq b4612).symm.trans (by decide +kernel : numericMixedCheck b4612 = true), Bool.true_or]

private theorem pass4612 : (mixedCheck b4612 || distinguishes numericPairs b4612 || distinguishes area38Feature b4612) = true := by
  rw [baseline4612, Bool.true_or]

def b4613 : Bucket := ([3928, 399, 1400], [[7, 7, 7, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4613 : b4613.2.all (fun w => decide (numericShortKey w = b4613.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4613 : (mixedCheck b4613 || distinguishes numericPairs b4613) = true := by
  rw [show mixedCheck b4613 = true from (numericMixedCheck_eq b4613).symm.trans (by decide +kernel : numericMixedCheck b4613 = true), Bool.true_or]

private theorem pass4613 : (mixedCheck b4613 || distinguishes numericPairs b4613 || distinguishes area38Feature b4613) = true := by
  rw [baseline4613, Bool.true_or]

def b4614 : Bucket := ([3928, 417, 1504], [[13, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4614 : b4614.2.all (fun w => decide (numericShortKey w = b4614.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4614 : (mixedCheck b4614 || distinguishes numericPairs b4614) = true := by
  rw [show mixedCheck b4614 = true from (numericMixedCheck_eq b4614).symm.trans (by decide +kernel : numericMixedCheck b4614 = true), Bool.true_or]

private theorem pass4614 : (mixedCheck b4614 || distinguishes numericPairs b4614 || distinguishes area38Feature b4614) = true := by
  rw [baseline4614, Bool.true_or]

def b4615 : Bucket := ([3929, 369, 1206], [[8, 8, 7, 3, 3, 3, 3, 3], [8, 8, 8, 3, 3, 3, 3, 2]])

private theorem hs4615 : b4615.2.all (fun w => decide (numericShortKey w = b4615.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4615 : (mixedCheck b4615 || distinguishes numericPairs b4615) = true := by
  rw [show mixedCheck b4615 = true from (numericMixedCheck_eq b4615).symm.trans (by decide +kernel : numericMixedCheck b4615 = true), Bool.true_or]

private theorem pass4615 : (mixedCheck b4615 || distinguishes numericPairs b4615 || distinguishes area38Feature b4615) = true := by
  rw [baseline4615, Bool.true_or]

def b4616 : Bucket := ([3929, 388, 1295], [[6, 5, 5, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4616 : b4616.2.all (fun w => decide (numericShortKey w = b4616.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4616 : (mixedCheck b4616 || distinguishes numericPairs b4616) = true := by
  rw [show mixedCheck b4616 = true from (numericMixedCheck_eq b4616).symm.trans (by decide +kernel : numericMixedCheck b4616 = true), Bool.true_or]

private theorem pass4616 : (mixedCheck b4616 || distinguishes numericPairs b4616 || distinguishes area38Feature b4616) = true := by
  rw [baseline4616, Bool.true_or]

def b4617 : Bucket := ([3931, 378, 1304], [[7, 7, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2]])

private theorem hs4617 : b4617.2.all (fun w => decide (numericShortKey w = b4617.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4617 : (mixedCheck b4617 || distinguishes numericPairs b4617) = true := by
  rw [show mixedCheck b4617 = true from (numericMixedCheck_eq b4617).symm.trans (by decide +kernel : numericMixedCheck b4617 = true), Bool.true_or]

private theorem pass4617 : (mixedCheck b4617 || distinguishes numericPairs b4617 || distinguishes area38Feature b4617) = true := by
  rw [baseline4617, Bool.true_or]

def b4618 : Bucket := ([3932, 366, 1250], [[6, 4, 4, 4, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs4618 : b4618.2.all (fun w => decide (numericShortKey w = b4618.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4618 : (mixedCheck b4618 || distinguishes numericPairs b4618) = true := by
  rw [show mixedCheck b4618 = true from (numericMixedCheck_eq b4618).symm.trans (by decide +kernel : numericMixedCheck b4618 = true), Bool.true_or]

private theorem pass4618 : (mixedCheck b4618 || distinguishes numericPairs b4618 || distinguishes area38Feature b4618) = true := by
  rw [baseline4618, Bool.true_or]

def b4619 : Bucket := ([3932, 421, 1508], [[14, 6, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4619 : b4619.2.all (fun w => decide (numericShortKey w = b4619.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4619 : (mixedCheck b4619 || distinguishes numericPairs b4619) = true := by
  rw [show mixedCheck b4619 = true from (numericMixedCheck_eq b4619).symm.trans (by decide +kernel : numericMixedCheck b4619 = true), Bool.true_or]

private theorem pass4619 : (mixedCheck b4619 || distinguishes numericPairs b4619 || distinguishes area38Feature b4619) = true := by
  rw [baseline4619, Bool.true_or]

def b4620 : Bucket := ([3933, 353, 1159], [[6, 6, 5, 5, 5, 3, 3, 3, 1, 1]])

private theorem hs4620 : b4620.2.all (fun w => decide (numericShortKey w = b4620.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4620 : (mixedCheck b4620 || distinguishes numericPairs b4620) = true := by
  rw [show mixedCheck b4620 = true from (numericMixedCheck_eq b4620).symm.trans (by decide +kernel : numericMixedCheck b4620 = true), Bool.true_or]

private theorem pass4620 : (mixedCheck b4620 || distinguishes numericPairs b4620 || distinguishes area38Feature b4620) = true := by
  rw [baseline4620, Bool.true_or]

def b4621 : Bucket := ([3933, 390, 1325], [[8, 5, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4621 : b4621.2.all (fun w => decide (numericShortKey w = b4621.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4621 : (mixedCheck b4621 || distinguishes numericPairs b4621) = true := by
  rw [show mixedCheck b4621 = true from (numericMixedCheck_eq b4621).symm.trans (by decide +kernel : numericMixedCheck b4621 = true), Bool.true_or]

private theorem pass4621 : (mixedCheck b4621 || distinguishes numericPairs b4621 || distinguishes area38Feature b4621) = true := by
  rw [baseline4621, Bool.true_or]

def b4622 : Bucket := ([3933, 411, 1449], [[11, 6, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4622 : b4622.2.all (fun w => decide (numericShortKey w = b4622.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4622 : (mixedCheck b4622 || distinguishes numericPairs b4622) = true := by
  rw [show mixedCheck b4622 = true from (numericMixedCheck_eq b4622).symm.trans (by decide +kernel : numericMixedCheck b4622 = true), Bool.true_or]

private theorem pass4622 : (mixedCheck b4622 || distinguishes numericPairs b4622 || distinguishes area38Feature b4622) = true := by
  rw [baseline4622, Bool.true_or]

def b4623 : Bucket := ([3934, 370, 1280], [[8, 4, 4, 4, 4, 4, 2, 2, 2, 2, 2]])

private theorem hs4623 : b4623.2.all (fun w => decide (numericShortKey w = b4623.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4623 : (mixedCheck b4623 || distinguishes numericPairs b4623) = true := by
  rw [show mixedCheck b4623 = true from (numericMixedCheck_eq b4623).symm.trans (by decide +kernel : numericMixedCheck b4623 = true), Bool.true_or]

private theorem pass4623 : (mixedCheck b4623 || distinguishes numericPairs b4623 || distinguishes area38Feature b4623) = true := by
  rw [baseline4623, Bool.true_or]

def b4624 : Bucket := ([3934, 371, 1278], [[7, 4, 4, 4, 4, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs4624 : b4624.2.all (fun w => decide (numericShortKey w = b4624.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4624 : (mixedCheck b4624 || distinguishes numericPairs b4624) = true := by
  rw [show mixedCheck b4624 = true from (numericMixedCheck_eq b4624).symm.trans (by decide +kernel : numericMixedCheck b4624 = true), Bool.true_or]

private theorem pass4624 : (mixedCheck b4624 || distinguishes numericPairs b4624 || distinguishes area38Feature b4624) = true := by
  rw [baseline4624, Bool.true_or]

def b4625 : Bucket := ([3934, 423, 1529], [[15, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4625 : b4625.2.all (fun w => decide (numericShortKey w = b4625.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4625 : (mixedCheck b4625 || distinguishes numericPairs b4625) = true := by
  rw [show mixedCheck b4625 = true from (numericMixedCheck_eq b4625).symm.trans (by decide +kernel : numericMixedCheck b4625 = true), Bool.true_or]

private theorem pass4625 : (mixedCheck b4625 || distinguishes numericPairs b4625 || distinguishes area38Feature b4625) = true := by
  rw [baseline4625, Bool.true_or]

def b4626 : Bucket := ([3935, 383, 1339], [[6, 5, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4626 : b4626.2.all (fun w => decide (numericShortKey w = b4626.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4626 : (mixedCheck b4626 || distinguishes numericPairs b4626) = true := by
  rw [show mixedCheck b4626 = true from (numericMixedCheck_eq b4626).symm.trans (by decide +kernel : numericMixedCheck b4626 = true), Bool.true_or]

private theorem pass4626 : (mixedCheck b4626 || distinguishes numericPairs b4626 || distinguishes area38Feature b4626) = true := by
  rw [baseline4626, Bool.true_or]

def b4627 : Bucket := ([3935, 391, 1329], [[6, 6, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4627 : b4627.2.all (fun w => decide (numericShortKey w = b4627.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4627 : (mixedCheck b4627 || distinguishes numericPairs b4627) = true := by
  rw [show mixedCheck b4627 = true from (numericMixedCheck_eq b4627).symm.trans (by decide +kernel : numericMixedCheck b4627 = true), Bool.true_or]

private theorem pass4627 : (mixedCheck b4627 || distinguishes numericPairs b4627 || distinguishes area38Feature b4627) = true := by
  rw [baseline4627, Bool.true_or]

def b4628 : Bucket := ([3937, 419, 1589], [[12, 9, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs4628 : b4628.2.all (fun w => decide (numericShortKey w = b4628.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4628 : (mixedCheck b4628 || distinguishes numericPairs b4628) = true := by
  rw [show mixedCheck b4628 = true from (numericMixedCheck_eq b4628).symm.trans (by decide +kernel : numericMixedCheck b4628 = true), Bool.true_or]

private theorem pass4628 : (mixedCheck b4628 || distinguishes numericPairs b4628 || distinguishes area38Feature b4628) = true := by
  rw [baseline4628, Bool.true_or]

def b4629 : Bucket := ([3938, 353, 1143], [[7, 7, 7, 6, 4, 3, 3, 1]])

private theorem hs4629 : b4629.2.all (fun w => decide (numericShortKey w = b4629.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4629 : (mixedCheck b4629 || distinguishes numericPairs b4629) = true := by
  rw [show mixedCheck b4629 = true from (numericMixedCheck_eq b4629).symm.trans (by decide +kernel : numericMixedCheck b4629 = true), Bool.true_or]

private theorem pass4629 : (mixedCheck b4629 || distinguishes numericPairs b4629 || distinguishes area38Feature b4629) = true := by
  rw [baseline4629, Bool.true_or]

def b4630 : Bucket := ([3938, 394, 1394], [[7, 5, 5, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4630 : b4630.2.all (fun w => decide (numericShortKey w = b4630.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4630 : (mixedCheck b4630 || distinguishes numericPairs b4630) = true := by
  rw [show mixedCheck b4630 = true from (numericMixedCheck_eq b4630).symm.trans (by decide +kernel : numericMixedCheck b4630 = true), Bool.true_or]

private theorem pass4630 : (mixedCheck b4630 || distinguishes numericPairs b4630 || distinguishes area38Feature b4630) = true := by
  rw [baseline4630, Bool.true_or]

def b4631 : Bucket := ([3938, 405, 1439], [[9, 6, 6, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4631 : b4631.2.all (fun w => decide (numericShortKey w = b4631.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4631 : (mixedCheck b4631 || distinguishes numericPairs b4631) = true := by
  rw [show mixedCheck b4631 = true from (numericMixedCheck_eq b4631).symm.trans (by decide +kernel : numericMixedCheck b4631 = true), Bool.true_or]

private theorem pass4631 : (mixedCheck b4631 || distinguishes numericPairs b4631 || distinguishes area38Feature b4631) = true := by
  rw [baseline4631, Bool.true_or]

def b4632 : Bucket := ([3938, 413, 1458], [[12, 10, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4632 : b4632.2.all (fun w => decide (numericShortKey w = b4632.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4632 : (mixedCheck b4632 || distinguishes numericPairs b4632) = true := by
  rw [show mixedCheck b4632 = true from (numericMixedCheck_eq b4632).symm.trans (by decide +kernel : numericMixedCheck b4632 = true), Bool.true_or]

private theorem pass4632 : (mixedCheck b4632 || distinguishes numericPairs b4632 || distinguishes area38Feature b4632) = true := by
  rw [baseline4632, Bool.true_or]

def b4633 : Bucket := ([3939, 367, 1265], [[6, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs4633 : b4633.2.all (fun w => decide (numericShortKey w = b4633.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4633 : (mixedCheck b4633 || distinguishes numericPairs b4633) = true := by
  rw [show mixedCheck b4633 = true from (numericMixedCheck_eq b4633).symm.trans (by decide +kernel : numericMixedCheck b4633 = true), Bool.true_or]

private theorem pass4633 : (mixedCheck b4633 || distinguishes numericPairs b4633 || distinguishes area38Feature b4633) = true := by
  rw [baseline4633, Bool.true_or]

def b4634 : Bucket := ([3939, 420, 1599], [[11, 8, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4634 : b4634.2.all (fun w => decide (numericShortKey w = b4634.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4634 : (mixedCheck b4634 || distinguishes numericPairs b4634) = true := by
  rw [show mixedCheck b4634 = true from (numericMixedCheck_eq b4634).symm.trans (by decide +kernel : numericMixedCheck b4634 = true), Bool.true_or]

private theorem pass4634 : (mixedCheck b4634 || distinguishes numericPairs b4634 || distinguishes area38Feature b4634) = true := by
  rw [baseline4634, Bool.true_or]

def b4635 : Bucket := ([3941, 346, 1123], [[7, 7, 6, 6, 5, 4, 2, 1]])

private theorem hs4635 : b4635.2.all (fun w => decide (numericShortKey w = b4635.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4635 : (mixedCheck b4635 || distinguishes numericPairs b4635) = true := by
  rw [show mixedCheck b4635 = true from (numericMixedCheck_eq b4635).symm.trans (by decide +kernel : numericMixedCheck b4635 = true), Bool.true_or]

private theorem pass4635 : (mixedCheck b4635 || distinguishes numericPairs b4635 || distinguishes area38Feature b4635) = true := by
  rw [baseline4635, Bool.true_or]

def b4636 : Bucket := ([3941, 369, 1238], [[6, 6, 4, 4, 4, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs4636 : b4636.2.all (fun w => decide (numericShortKey w = b4636.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4636 : (mixedCheck b4636 || distinguishes numericPairs b4636) = true := by
  rw [show mixedCheck b4636 = true from (numericMixedCheck_eq b4636).symm.trans (by decide +kernel : numericMixedCheck b4636 = true), Bool.true_or]

private theorem pass4636 : (mixedCheck b4636 || distinguishes numericPairs b4636 || distinguishes area38Feature b4636) = true := by
  rw [baseline4636, Bool.true_or]

def b4637 : Bucket := ([3941, 376, 1314], [[8, 5, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs4637 : b4637.2.all (fun w => decide (numericShortKey w = b4637.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4637 : (mixedCheck b4637 || distinguishes numericPairs b4637) = true := by
  rw [show mixedCheck b4637 = true from (numericMixedCheck_eq b4637).symm.trans (by decide +kernel : numericMixedCheck b4637 = true), Bool.true_or]

private theorem pass4637 : (mixedCheck b4637 || distinguishes numericPairs b4637 || distinguishes area38Feature b4637) = true := by
  rw [baseline4637, Bool.true_or]

def b4638 : Bucket := ([3941, 377, 1327], [[7, 4, 3, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4638 : b4638.2.all (fun w => decide (numericShortKey w = b4638.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4638 : (mixedCheck b4638 || distinguishes numericPairs b4638) = true := by
  rw [show mixedCheck b4638 = true from (numericMixedCheck_eq b4638).symm.trans (by decide +kernel : numericMixedCheck b4638 = true), Bool.true_or]

private theorem pass4638 : (mixedCheck b4638 || distinguishes numericPairs b4638 || distinguishes area38Feature b4638) = true := by
  rw [baseline4638, Bool.true_or]

def b4639 : Bucket := ([3941, 418, 1522], [[12, 6, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4639 : b4639.2.all (fun w => decide (numericShortKey w = b4639.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4639 : (mixedCheck b4639 || distinguishes numericPairs b4639) = true := by
  rw [show mixedCheck b4639 = true from (numericMixedCheck_eq b4639).symm.trans (by decide +kernel : numericMixedCheck b4639 = true), Bool.true_or]

private theorem pass4639 : (mixedCheck b4639 || distinguishes numericPairs b4639 || distinguishes area38Feature b4639) = true := by
  rw [baseline4639, Bool.true_or]

def b4640 : Bucket := ([3942, 349, 1132], [[7, 7, 6, 6, 5, 3, 3, 1]])

private theorem hs4640 : b4640.2.all (fun w => decide (numericShortKey w = b4640.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4640 : (mixedCheck b4640 || distinguishes numericPairs b4640) = true := by
  rw [show mixedCheck b4640 = true from (numericMixedCheck_eq b4640).symm.trans (by decide +kernel : numericMixedCheck b4640 = true), Bool.true_or]

private theorem pass4640 : (mixedCheck b4640 || distinguishes numericPairs b4640 || distinguishes area38Feature b4640) = true := by
  rw [baseline4640, Bool.true_or]

def b4641 : Bucket := ([3942, 351, 1155], [[7, 5, 5, 5, 4, 4, 3, 3, 2]])

private theorem hs4641 : b4641.2.all (fun w => decide (numericShortKey w = b4641.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4641 : (mixedCheck b4641 || distinguishes numericPairs b4641) = true := by
  rw [show mixedCheck b4641 = true from (numericMixedCheck_eq b4641).symm.trans (by decide +kernel : numericMixedCheck b4641 = true), Bool.true_or]

private theorem pass4641 : (mixedCheck b4641 || distinguishes numericPairs b4641 || distinguishes area38Feature b4641) = true := by
  rw [baseline4641, Bool.true_or]

def b4642 : Bucket := ([3942, 391, 1382], [[9, 7, 7, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4642 : b4642.2.all (fun w => decide (numericShortKey w = b4642.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4642 : (mixedCheck b4642 || distinguishes numericPairs b4642) = true := by
  rw [show mixedCheck b4642 = true from (numericMixedCheck_eq b4642).symm.trans (by decide +kernel : numericMixedCheck b4642 = true), Bool.true_or]

private theorem pass4642 : (mixedCheck b4642 || distinguishes numericPairs b4642 || distinguishes area38Feature b4642) = true := by
  rw [baseline4642, Bool.true_or]

def b4643 : Bucket := ([3944, 360, 1181], [[6, 6, 5, 5, 5, 3, 2, 2, 2, 2]])

private theorem hs4643 : b4643.2.all (fun w => decide (numericShortKey w = b4643.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4643 : (mixedCheck b4643 || distinguishes numericPairs b4643) = true := by
  rw [show mixedCheck b4643 = true from (numericMixedCheck_eq b4643).symm.trans (by decide +kernel : numericMixedCheck b4643 = true), Bool.true_or]

private theorem pass4643 : (mixedCheck b4643 || distinguishes numericPairs b4643 || distinguishes area38Feature b4643) = true := by
  rw [baseline4643, Bool.true_or]

def b4644 : Bucket := ([3944, 406, 1435], [[9, 6, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4644 : b4644.2.all (fun w => decide (numericShortKey w = b4644.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4644 : (mixedCheck b4644 || distinguishes numericPairs b4644) = true := by
  rw [show mixedCheck b4644 = true from (numericMixedCheck_eq b4644).symm.trans (by decide +kernel : numericMixedCheck b4644 = true), Bool.true_or]

private theorem pass4644 : (mixedCheck b4644 || distinguishes numericPairs b4644 || distinguishes area38Feature b4644) = true := by
  rw [baseline4644, Bool.true_or]

def b4645 : Bucket := ([3945, 373, 1321], [[8, 4, 3, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs4645 : b4645.2.all (fun w => decide (numericShortKey w = b4645.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4645 : (mixedCheck b4645 || distinguishes numericPairs b4645) = true := by
  rw [show mixedCheck b4645 = true from (numericMixedCheck_eq b4645).symm.trans (by decide +kernel : numericMixedCheck b4645 = true), Bool.true_or]

private theorem pass4645 : (mixedCheck b4645 || distinguishes numericPairs b4645 || distinguishes area38Feature b4645) = true := by
  rw [baseline4645, Bool.true_or]

def b4646 : Bucket := ([3945, 399, 1344], [[7, 7, 6, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4646 : b4646.2.all (fun w => decide (numericShortKey w = b4646.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4646 : (mixedCheck b4646 || distinguishes numericPairs b4646) = true := by
  rw [show mixedCheck b4646 = true from (numericMixedCheck_eq b4646).symm.trans (by decide +kernel : numericMixedCheck b4646 = true), Bool.true_or]

private theorem pass4646 : (mixedCheck b4646 || distinguishes numericPairs b4646 || distinguishes area38Feature b4646) = true := by
  rw [baseline4646, Bool.true_or]

def b4647 : Bucket := ([3945, 405, 1396], [[8, 8, 6, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4647 : b4647.2.all (fun w => decide (numericShortKey w = b4647.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4647 : (mixedCheck b4647 || distinguishes numericPairs b4647) = true := by
  rw [show mixedCheck b4647 = true from (numericMixedCheck_eq b4647).symm.trans (by decide +kernel : numericMixedCheck b4647 = true), Bool.true_or]

private theorem pass4647 : (mixedCheck b4647 || distinguishes numericPairs b4647 || distinguishes area38Feature b4647) = true := by
  rw [baseline4647, Bool.true_or]

def b4648 : Bucket := ([3946, 418, 1599], [[11, 7, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs4648 : b4648.2.all (fun w => decide (numericShortKey w = b4648.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4648 : (mixedCheck b4648 || distinguishes numericPairs b4648) = true := by
  rw [show mixedCheck b4648 = true from (numericMixedCheck_eq b4648).symm.trans (by decide +kernel : numericMixedCheck b4648 = true), Bool.true_or]

private theorem pass4648 : (mixedCheck b4648 || distinguishes numericPairs b4648 || distinguishes area38Feature b4648) = true := by
  rw [baseline4648, Bool.true_or]

def b4649 : Bucket := ([3947, 361, 1209], [[6, 6, 6, 6, 5, 3, 2, 1, 1, 1, 1]])

private theorem hs4649 : b4649.2.all (fun w => decide (numericShortKey w = b4649.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4649 : (mixedCheck b4649 || distinguishes numericPairs b4649) = true := by
  rw [show mixedCheck b4649 = true from (numericMixedCheck_eq b4649).symm.trans (by decide +kernel : numericMixedCheck b4649 = true), Bool.true_or]

private theorem pass4649 : (mixedCheck b4649 || distinguishes numericPairs b4649 || distinguishes area38Feature b4649) = true := by
  rw [baseline4649, Bool.true_or]

def b4650 : Bucket := ([3947, 379, 1316], [[6, 4, 4, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs4650 : b4650.2.all (fun w => decide (numericShortKey w = b4650.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4650 : (mixedCheck b4650 || distinguishes numericPairs b4650) = true := by
  rw [show mixedCheck b4650 = true from (numericMixedCheck_eq b4650).symm.trans (by decide +kernel : numericMixedCheck b4650 = true), Bool.true_or]

private theorem pass4650 : (mixedCheck b4650 || distinguishes numericPairs b4650 || distinguishes area38Feature b4650) = true := by
  rw [baseline4650, Bool.true_or]

def b4651 : Bucket := ([3947, 381, 1322], [[6, 4, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4651 : b4651.2.all (fun w => decide (numericShortKey w = b4651.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4651 : (mixedCheck b4651 || distinguishes numericPairs b4651) = true := by
  rw [show mixedCheck b4651 = true from (numericMixedCheck_eq b4651).symm.trans (by decide +kernel : numericMixedCheck b4651 = true), Bool.true_or]

private theorem pass4651 : (mixedCheck b4651 || distinguishes numericPairs b4651 || distinguishes area38Feature b4651) = true := by
  rw [baseline4651, Bool.true_or]

def b4652 : Bucket := ([3947, 384, 1310], [[8, 6, 6, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs4652 : b4652.2.all (fun w => decide (numericShortKey w = b4652.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4652 : (mixedCheck b4652 || distinguishes numericPairs b4652) = true := by
  rw [show mixedCheck b4652 = true from (numericMixedCheck_eq b4652).symm.trans (by decide +kernel : numericMixedCheck b4652 = true), Bool.true_or]

private theorem pass4652 : (mixedCheck b4652 || distinguishes numericPairs b4652 || distinguishes area38Feature b4652) = true := by
  rw [baseline4652, Bool.true_or]

def b4653 : Bucket := ([3947, 415, 1510], [[11, 5, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4653 : b4653.2.all (fun w => decide (numericShortKey w = b4653.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4653 : (mixedCheck b4653 || distinguishes numericPairs b4653) = true := by
  rw [show mixedCheck b4653 = true from (numericMixedCheck_eq b4653).symm.trans (by decide +kernel : numericMixedCheck b4653 = true), Bool.true_or]

private theorem pass4653 : (mixedCheck b4653 || distinguishes numericPairs b4653 || distinguishes area38Feature b4653) = true := by
  rw [baseline4653, Bool.true_or]

def b4654 : Bucket := ([3947, 423, 1533], [[15, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4654 : b4654.2.all (fun w => decide (numericShortKey w = b4654.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4654 : (mixedCheck b4654 || distinguishes numericPairs b4654) = true := by
  rw [show mixedCheck b4654 = true from (numericMixedCheck_eq b4654).symm.trans (by decide +kernel : numericMixedCheck b4654 = true), Bool.true_or]

private theorem pass4654 : (mixedCheck b4654 || distinguishes numericPairs b4654 || distinguishes area38Feature b4654) = true := by
  rw [baseline4654, Bool.true_or]

def b4655 : Bucket := ([3948, 347, 1124], [[7, 6, 6, 6, 6, 2, 2, 2, 1]])

private theorem hs4655 : b4655.2.all (fun w => decide (numericShortKey w = b4655.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4655 : (mixedCheck b4655 || distinguishes numericPairs b4655) = true := by
  rw [show mixedCheck b4655 = true from (numericMixedCheck_eq b4655).symm.trans (by decide +kernel : numericMixedCheck b4655 = true), Bool.true_or]

private theorem pass4655 : (mixedCheck b4655 || distinguishes numericPairs b4655 || distinguishes area38Feature b4655) = true := by
  rw [baseline4655, Bool.true_or]

def b4656 : Bucket := ([3949, 411, 1423], [[10, 9, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4656 : b4656.2.all (fun w => decide (numericShortKey w = b4656.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4656 : (mixedCheck b4656 || distinguishes numericPairs b4656) = true := by
  rw [show mixedCheck b4656 = true from (numericMixedCheck_eq b4656).symm.trans (by decide +kernel : numericMixedCheck b4656 = true), Bool.true_or]

private theorem pass4656 : (mixedCheck b4656 || distinguishes numericPairs b4656 || distinguishes area38Feature b4656) = true := by
  rw [baseline4656, Bool.true_or]

def b4657 : Bucket := ([3949, 421, 1599], [[12, 9, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4657 : b4657.2.all (fun w => decide (numericShortKey w = b4657.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4657 : (mixedCheck b4657 || distinguishes numericPairs b4657) = true := by
  rw [show mixedCheck b4657 = true from (numericMixedCheck_eq b4657).symm.trans (by decide +kernel : numericMixedCheck b4657 = true), Bool.true_or]

private theorem pass4657 : (mixedCheck b4657 || distinguishes numericPairs b4657 || distinguishes area38Feature b4657) = true := by
  rw [baseline4657, Bool.true_or]

def b4658 : Bucket := ([3950, 374, 1297], [[10, 5, 3, 3, 3, 3, 3, 3, 3, 2], [10, 10, 9, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs4658 : b4658.2.all (fun w => decide (numericShortKey w = b4658.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4658 : (mixedCheck b4658 || distinguishes numericPairs b4658) = true := by
  rw [show mixedCheck b4658 = true from (numericMixedCheck_eq b4658).symm.trans (by decide +kernel : numericMixedCheck b4658 = true), Bool.true_or]

private theorem pass4658 : (mixedCheck b4658 || distinguishes numericPairs b4658 || distinguishes area38Feature b4658) = true := by
  rw [baseline4658, Bool.true_or]

def b4659 : Bucket := ([3950, 379, 1304], [[6, 6, 5, 5, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4659 : b4659.2.all (fun w => decide (numericShortKey w = b4659.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4659 : (mixedCheck b4659 || distinguishes numericPairs b4659) = true := by
  rw [show mixedCheck b4659 = true from (numericMixedCheck_eq b4659).symm.trans (by decide +kernel : numericMixedCheck b4659 = true), Bool.true_or]

private theorem pass4659 : (mixedCheck b4659 || distinguishes numericPairs b4659 || distinguishes area38Feature b4659) = true := by
  rw [baseline4659, Bool.true_or]

def b4660 : Bucket := ([3951, 351, 1167], [[8, 5, 4, 3, 3, 3, 3, 3, 3, 3]])

private theorem hs4660 : b4660.2.all (fun w => decide (numericShortKey w = b4660.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4660 : (mixedCheck b4660 || distinguishes numericPairs b4660) = true := by
  rw [show mixedCheck b4660 = true from (numericMixedCheck_eq b4660).symm.trans (by decide +kernel : numericMixedCheck b4660 = true), Bool.true_or]

private theorem pass4660 : (mixedCheck b4660 || distinguishes numericPairs b4660 || distinguishes area38Feature b4660) = true := by
  rw [baseline4660, Bool.true_or]

def b4661 : Bucket := ([3951, 389, 1321], [[6, 5, 5, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4661 : b4661.2.all (fun w => decide (numericShortKey w = b4661.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4661 : (mixedCheck b4661 || distinguishes numericPairs b4661) = true := by
  rw [show mixedCheck b4661 = true from (numericMixedCheck_eq b4661).symm.trans (by decide +kernel : numericMixedCheck b4661 = true), Bool.true_or]

private theorem pass4661 : (mixedCheck b4661 || distinguishes numericPairs b4661 || distinguishes area38Feature b4661) = true := by
  rw [baseline4661, Bool.true_or]

def b4662 : Bucket := ([3951, 402, 1440], [[10, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4662 : b4662.2.all (fun w => decide (numericShortKey w = b4662.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4662 : (mixedCheck b4662 || distinguishes numericPairs b4662) = true := by
  rw [show mixedCheck b4662 = true from (numericMixedCheck_eq b4662).symm.trans (by decide +kernel : numericMixedCheck b4662 = true), Bool.true_or]

private theorem pass4662 : (mixedCheck b4662 || distinguishes numericPairs b4662 || distinguishes area38Feature b4662) = true := by
  rw [baseline4662, Bool.true_or]

def b4663 : Bucket := ([3951, 405, 1393], [[8, 8, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4663 : b4663.2.all (fun w => decide (numericShortKey w = b4663.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4663 : (mixedCheck b4663 || distinguishes numericPairs b4663) = true := by
  rw [show mixedCheck b4663 = true from (numericMixedCheck_eq b4663).symm.trans (by decide +kernel : numericMixedCheck b4663 = true), Bool.true_or]

private theorem pass4663 : (mixedCheck b4663 || distinguishes numericPairs b4663 || distinguishes area38Feature b4663) = true := by
  rw [baseline4663, Bool.true_or]

def b4664 : Bucket := ([3952, 383, 1311], [[7, 6, 6, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4664 : b4664.2.all (fun w => decide (numericShortKey w = b4664.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4664 : (mixedCheck b4664 || distinguishes numericPairs b4664) = true := by
  rw [show mixedCheck b4664 = true from (numericMixedCheck_eq b4664).symm.trans (by decide +kernel : numericMixedCheck b4664 = true), Bool.true_or]

private theorem pass4664 : (mixedCheck b4664 || distinguishes numericPairs b4664 || distinguishes area38Feature b4664) = true := by
  rw [baseline4664, Bool.true_or]

def b4665 : Bucket := ([3954, 367, 1261], [[6, 4, 4, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs4665 : b4665.2.all (fun w => decide (numericShortKey w = b4665.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4665 : (mixedCheck b4665 || distinguishes numericPairs b4665) = true := by
  rw [show mixedCheck b4665 = true from (numericMixedCheck_eq b4665).symm.trans (by decide +kernel : numericMixedCheck b4665 = true), Bool.true_or]

private theorem pass4665 : (mixedCheck b4665 || distinguishes numericPairs b4665 || distinguishes area38Feature b4665) = true := by
  rw [baseline4665, Bool.true_or]

def b4666 : Bucket := ([3954, 387, 1314], [[6, 5, 5, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4666 : b4666.2.all (fun w => decide (numericShortKey w = b4666.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4666 : (mixedCheck b4666 || distinguishes numericPairs b4666) = true := by
  rw [show mixedCheck b4666 = true from (numericMixedCheck_eq b4666).symm.trans (by decide +kernel : numericMixedCheck b4666 = true), Bool.true_or]

private theorem pass4666 : (mixedCheck b4666 || distinguishes numericPairs b4666 || distinguishes area38Feature b4666) = true := by
  rw [baseline4666, Bool.true_or]

def b4667 : Bucket := ([3955, 414, 1519], [[11, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4667 : b4667.2.all (fun w => decide (numericShortKey w = b4667.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4667 : (mixedCheck b4667 || distinguishes numericPairs b4667) = true := by
  rw [show mixedCheck b4667 = true from (numericMixedCheck_eq b4667).symm.trans (by decide +kernel : numericMixedCheck b4667 = true), Bool.true_or]

private theorem pass4667 : (mixedCheck b4667 || distinguishes numericPairs b4667 || distinguishes area38Feature b4667) = true := by
  rw [baseline4667, Bool.true_or]

def b4668 : Bucket := ([3956, 383, 1318], [[7, 7, 7, 6, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4668 : b4668.2.all (fun w => decide (numericShortKey w = b4668.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4668 : (mixedCheck b4668 || distinguishes numericPairs b4668) = true := by
  rw [show mixedCheck b4668 = true from (numericMixedCheck_eq b4668).symm.trans (by decide +kernel : numericMixedCheck b4668 = true), Bool.true_or]

private theorem pass4668 : (mixedCheck b4668 || distinguishes numericPairs b4668 || distinguishes area38Feature b4668) = true := by
  rw [baseline4668, Bool.true_or]

def b4669 : Bucket := ([3956, 405, 1415], [[9, 6, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4669 : b4669.2.all (fun w => decide (numericShortKey w = b4669.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4669 : (mixedCheck b4669 || distinguishes numericPairs b4669) = true := by
  rw [show mixedCheck b4669 = true from (numericMixedCheck_eq b4669).symm.trans (by decide +kernel : numericMixedCheck b4669 = true), Bool.true_or]

private theorem pass4669 : (mixedCheck b4669 || distinguishes numericPairs b4669 || distinguishes area38Feature b4669) = true := by
  rw [baseline4669, Bool.true_or]

def b4670 : Bucket := ([3957, 363, 1215], [[6, 5, 5, 3, 3, 3, 3, 2, 2, 2, 2, 2]])

private theorem hs4670 : b4670.2.all (fun w => decide (numericShortKey w = b4670.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4670 : (mixedCheck b4670 || distinguishes numericPairs b4670) = true := by
  rw [show mixedCheck b4670 = true from (numericMixedCheck_eq b4670).symm.trans (by decide +kernel : numericMixedCheck b4670 = true), Bool.true_or]

private theorem pass4670 : (mixedCheck b4670 || distinguishes numericPairs b4670 || distinguishes area38Feature b4670) = true := by
  rw [baseline4670, Bool.true_or]

def b4671 : Bucket := ([3957, 420, 1608], [[11, 7, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4671 : b4671.2.all (fun w => decide (numericShortKey w = b4671.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4671 : (mixedCheck b4671 || distinguishes numericPairs b4671) = true := by
  rw [show mixedCheck b4671 = true from (numericMixedCheck_eq b4671).symm.trans (by decide +kernel : numericMixedCheck b4671 = true), Bool.true_or]

private theorem pass4671 : (mixedCheck b4671 || distinguishes numericPairs b4671 || distinguishes area38Feature b4671) = true := by
  rw [baseline4671, Bool.true_or]

def b4672 : Bucket := ([3959, 374, 1323], [[7, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs4672 : b4672.2.all (fun w => decide (numericShortKey w = b4672.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4672 : (mixedCheck b4672 || distinguishes numericPairs b4672) = true := by
  rw [show mixedCheck b4672 = true from (numericMixedCheck_eq b4672).symm.trans (by decide +kernel : numericMixedCheck b4672 = true), Bool.true_or]

private theorem pass4672 : (mixedCheck b4672 || distinguishes numericPairs b4672 || distinguishes area38Feature b4672) = true := by
  rw [baseline4672, Bool.true_or]

def b4673 : Bucket := ([3959, 383, 1337], [[7, 6, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs4673 : b4673.2.all (fun w => decide (numericShortKey w = b4673.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4673 : (mixedCheck b4673 || distinguishes numericPairs b4673) = true := by
  rw [show mixedCheck b4673 = true from (numericMixedCheck_eq b4673).symm.trans (by decide +kernel : numericMixedCheck b4673 = true), Bool.true_or]

private theorem pass4673 : (mixedCheck b4673 || distinguishes numericPairs b4673 || distinguishes area38Feature b4673) = true := by
  rw [baseline4673, Bool.true_or]

def b4674 : Bucket := ([3959, 386, 1359], [[7, 4, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4674 : b4674.2.all (fun w => decide (numericShortKey w = b4674.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4674 : (mixedCheck b4674 || distinguishes numericPairs b4674) = true := by
  rw [show mixedCheck b4674 = true from (numericMixedCheck_eq b4674).symm.trans (by decide +kernel : numericMixedCheck b4674 = true), Bool.true_or]

private theorem pass4674 : (mixedCheck b4674 || distinguishes numericPairs b4674 || distinguishes area38Feature b4674) = true := by
  rw [baseline4674, Bool.true_or]

def b4675 : Bucket := ([3959, 389, 1359], [[7, 6, 6, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs4675 : b4675.2.all (fun w => decide (numericShortKey w = b4675.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4675 : (mixedCheck b4675 || distinguishes numericPairs b4675) = true := by
  rw [show mixedCheck b4675 = true from (numericMixedCheck_eq b4675).symm.trans (by decide +kernel : numericMixedCheck b4675 = true), Bool.true_or]

private theorem pass4675 : (mixedCheck b4675 || distinguishes numericPairs b4675 || distinguishes area38Feature b4675) = true := by
  rw [baseline4675, Bool.true_or]

def b4676 : Bucket := ([3959, 408, 1427], [[10, 7, 7, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4676 : b4676.2.all (fun w => decide (numericShortKey w = b4676.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4676 : (mixedCheck b4676 || distinguishes numericPairs b4676) = true := by
  rw [show mixedCheck b4676 = true from (numericMixedCheck_eq b4676).symm.trans (by decide +kernel : numericMixedCheck b4676 = true), Bool.true_or]

private theorem pass4676 : (mixedCheck b4676 || distinguishes numericPairs b4676 || distinguishes area38Feature b4676) = true := by
  rw [baseline4676, Bool.true_or]

def b4677 : Bucket := ([3959, 425, 1625], [[13, 6, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4677 : b4677.2.all (fun w => decide (numericShortKey w = b4677.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4677 : (mixedCheck b4677 || distinguishes numericPairs b4677) = true := by
  rw [show mixedCheck b4677 = true from (numericMixedCheck_eq b4677).symm.trans (by decide +kernel : numericMixedCheck b4677 = true), Bool.true_or]

private theorem pass4677 : (mixedCheck b4677 || distinguishes numericPairs b4677 || distinguishes area38Feature b4677) = true := by
  rw [baseline4677, Bool.true_or]

def b4678 : Bucket := ([3960, 360, 1214], [[8, 8, 8, 5, 5, 1, 1, 1, 1]])

private theorem hs4678 : b4678.2.all (fun w => decide (numericShortKey w = b4678.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4678 : (mixedCheck b4678 || distinguishes numericPairs b4678) = true := by
  rw [show mixedCheck b4678 = true from (numericMixedCheck_eq b4678).symm.trans (by decide +kernel : numericMixedCheck b4678 = true), Bool.true_or]

private theorem pass4678 : (mixedCheck b4678 || distinguishes numericPairs b4678 || distinguishes area38Feature b4678) = true := by
  rw [baseline4678, Bool.true_or]

def b4679 : Bucket := ([3961, 393, 1372], [[7, 6, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4679 : b4679.2.all (fun w => decide (numericShortKey w = b4679.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4679 : (mixedCheck b4679 || distinguishes numericPairs b4679) = true := by
  rw [show mixedCheck b4679 = true from (numericMixedCheck_eq b4679).symm.trans (by decide +kernel : numericMixedCheck b4679 = true), Bool.true_or]

private theorem pass4679 : (mixedCheck b4679 || distinguishes numericPairs b4679 || distinguishes area38Feature b4679) = true := by
  rw [baseline4679, Bool.true_or]

def b4680 : Bucket := ([3961, 396, 1354], [[9, 9, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs4680 : b4680.2.all (fun w => decide (numericShortKey w = b4680.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4680 : (mixedCheck b4680 || distinguishes numericPairs b4680) = true := by
  rw [show mixedCheck b4680 = true from (numericMixedCheck_eq b4680).symm.trans (by decide +kernel : numericMixedCheck b4680 = true), Bool.true_or]

private theorem pass4680 : (mixedCheck b4680 || distinguishes numericPairs b4680 || distinguishes area38Feature b4680) = true := by
  rw [baseline4680, Bool.true_or]

def b4681 : Bucket := ([3961, 420, 1612], [[12, 6, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs4681 : b4681.2.all (fun w => decide (numericShortKey w = b4681.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4681 : (mixedCheck b4681 || distinguishes numericPairs b4681) = true := by
  rw [show mixedCheck b4681 = true from (numericMixedCheck_eq b4681).symm.trans (by decide +kernel : numericMixedCheck b4681 = true), Bool.true_or]

private theorem pass4681 : (mixedCheck b4681 || distinguishes numericPairs b4681 || distinguishes area38Feature b4681) = true := by
  rw [baseline4681, Bool.true_or]

def b4682 : Bucket := ([3962, 362, 1220], [[6, 5, 5, 4, 4, 4, 4, 1, 1, 1, 1, 1, 1]])

private theorem hs4682 : b4682.2.all (fun w => decide (numericShortKey w = b4682.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4682 : (mixedCheck b4682 || distinguishes numericPairs b4682) = true := by
  rw [show mixedCheck b4682 = true from (numericMixedCheck_eq b4682).symm.trans (by decide +kernel : numericMixedCheck b4682 = true), Bool.true_or]

private theorem pass4682 : (mixedCheck b4682 || distinguishes numericPairs b4682 || distinguishes area38Feature b4682) = true := by
  rw [baseline4682, Bool.true_or]

def b4683 : Bucket := ([3962, 383, 1362], [[6, 6, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs4683 : b4683.2.all (fun w => decide (numericShortKey w = b4683.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4683 : (mixedCheck b4683 || distinguishes numericPairs b4683) = true := by
  rw [show mixedCheck b4683 = true from (numericMixedCheck_eq b4683).symm.trans (by decide +kernel : numericMixedCheck b4683 = true), Bool.true_or]

private theorem pass4683 : (mixedCheck b4683 || distinguishes numericPairs b4683 || distinguishes area38Feature b4683) = true := by
  rw [baseline4683, Bool.true_or]

def b4684 : Bucket := ([3962, 399, 1402], [[7, 7, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4684 : b4684.2.all (fun w => decide (numericShortKey w = b4684.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4684 : (mixedCheck b4684 || distinguishes numericPairs b4684) = true := by
  rw [show mixedCheck b4684 = true from (numericMixedCheck_eq b4684).symm.trans (by decide +kernel : numericMixedCheck b4684 = true), Bool.true_or]

private theorem pass4684 : (mixedCheck b4684 || distinguishes numericPairs b4684 || distinguishes area38Feature b4684) = true := by
  rw [baseline4684, Bool.true_or]

def b4685 : Bucket := ([3962, 406, 1417], [[9, 7, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4685 : b4685.2.all (fun w => decide (numericShortKey w = b4685.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4685 : (mixedCheck b4685 || distinguishes numericPairs b4685) = true := by
  rw [show mixedCheck b4685 = true from (numericMixedCheck_eq b4685).symm.trans (by decide +kernel : numericMixedCheck b4685 = true), Bool.true_or]

private theorem pass4685 : (mixedCheck b4685 || distinguishes numericPairs b4685 || distinguishes area38Feature b4685) = true := by
  rw [baseline4685, Bool.true_or]

def b4686 : Bucket := ([3964, 353, 1145], [[7, 7, 7, 5, 4, 4, 3, 1]])

private theorem hs4686 : b4686.2.all (fun w => decide (numericShortKey w = b4686.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4686 : (mixedCheck b4686 || distinguishes numericPairs b4686) = true := by
  rw [show mixedCheck b4686 = true from (numericMixedCheck_eq b4686).symm.trans (by decide +kernel : numericMixedCheck b4686 = true), Bool.true_or]

private theorem pass4686 : (mixedCheck b4686 || distinguishes numericPairs b4686 || distinguishes area38Feature b4686) = true := by
  rw [baseline4686, Bool.true_or]

def b4687 : Bucket := ([3964, 354, 1176], [[7, 7, 7, 5, 5, 4, 1, 1, 1]])

private theorem hs4687 : b4687.2.all (fun w => decide (numericShortKey w = b4687.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4687 : (mixedCheck b4687 || distinguishes numericPairs b4687) = true := by
  rw [show mixedCheck b4687 = true from (numericMixedCheck_eq b4687).symm.trans (by decide +kernel : numericMixedCheck b4687 = true), Bool.true_or]

private theorem pass4687 : (mixedCheck b4687 || distinguishes numericPairs b4687 || distinguishes area38Feature b4687) = true := by
  rw [baseline4687, Bool.true_or]

def b4688 : Bucket := ([3964, 384, 1313], [[7, 6, 6, 6, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4688 : b4688.2.all (fun w => decide (numericShortKey w = b4688.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4688 : (mixedCheck b4688 || distinguishes numericPairs b4688) = true := by
  rw [show mixedCheck b4688 = true from (numericMixedCheck_eq b4688).symm.trans (by decide +kernel : numericMixedCheck b4688 = true), Bool.true_or]

private theorem pass4688 : (mixedCheck b4688 || distinguishes numericPairs b4688 || distinguishes area38Feature b4688) = true := by
  rw [baseline4688, Bool.true_or]

def b4689 : Bucket := ([3964, 390, 1357], [[8, 5, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4689 : b4689.2.all (fun w => decide (numericShortKey w = b4689.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4689 : (mixedCheck b4689 || distinguishes numericPairs b4689) = true := by
  rw [show mixedCheck b4689 = true from (numericMixedCheck_eq b4689).symm.trans (by decide +kernel : numericMixedCheck b4689 = true), Bool.true_or]

private theorem pass4689 : (mixedCheck b4689 || distinguishes numericPairs b4689 || distinguishes area38Feature b4689) = true := by
  rw [baseline4689, Bool.true_or]

def b4690 : Bucket := ([3965, 360, 1242], [[7, 4, 4, 4, 4, 3, 3, 3, 3, 1, 1, 1]])

private theorem hs4690 : b4690.2.all (fun w => decide (numericShortKey w = b4690.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4690 : (mixedCheck b4690 || distinguishes numericPairs b4690) = true := by
  rw [show mixedCheck b4690 = true from (numericMixedCheck_eq b4690).symm.trans (by decide +kernel : numericMixedCheck b4690 = true), Bool.true_or]

private theorem pass4690 : (mixedCheck b4690 || distinguishes numericPairs b4690 || distinguishes area38Feature b4690) = true := by
  rw [baseline4690, Bool.true_or]

def b4691 : Bucket := ([3965, 419, 1596], [[12, 8, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs4691 : b4691.2.all (fun w => decide (numericShortKey w = b4691.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4691 : (mixedCheck b4691 || distinguishes numericPairs b4691) = true := by
  rw [show mixedCheck b4691 = true from (numericMixedCheck_eq b4691).symm.trans (by decide +kernel : numericMixedCheck b4691 = true), Bool.true_or]

private theorem pass4691 : (mixedCheck b4691 || distinguishes numericPairs b4691 || distinguishes area38Feature b4691) = true := by
  rw [baseline4691, Bool.true_or]

def b4692 : Bucket := ([3966, 372, 1310], [[8, 4, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs4692 : b4692.2.all (fun w => decide (numericShortKey w = b4692.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4692 : (mixedCheck b4692 || distinguishes numericPairs b4692) = true := by
  rw [show mixedCheck b4692 = true from (numericMixedCheck_eq b4692).symm.trans (by decide +kernel : numericMixedCheck b4692 = true), Bool.true_or]

private theorem pass4692 : (mixedCheck b4692 || distinguishes numericPairs b4692 || distinguishes area38Feature b4692) = true := by
  rw [baseline4692, Bool.true_or]

def b4693 : Bucket := ([3966, 374, 1276], [[6, 5, 5, 4, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs4693 : b4693.2.all (fun w => decide (numericShortKey w = b4693.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4693 : (mixedCheck b4693 || distinguishes numericPairs b4693) = true := by
  rw [show mixedCheck b4693 = true from (numericMixedCheck_eq b4693).symm.trans (by decide +kernel : numericMixedCheck b4693 = true), Bool.true_or]

private theorem pass4693 : (mixedCheck b4693 || distinguishes numericPairs b4693 || distinguishes area38Feature b4693) = true := by
  rw [baseline4693, Bool.true_or]

def b4694 : Bucket := ([3966, 378, 1303], [[6, 4, 4, 4, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4694 : b4694.2.all (fun w => decide (numericShortKey w = b4694.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4694 : (mixedCheck b4694 || distinguishes numericPairs b4694) = true := by
  rw [show mixedCheck b4694 = true from (numericMixedCheck_eq b4694).symm.trans (by decide +kernel : numericMixedCheck b4694 = true), Bool.true_or]

private theorem pass4694 : (mixedCheck b4694 || distinguishes numericPairs b4694 || distinguishes area38Feature b4694) = true := by
  rw [baseline4694, Bool.true_or]

def b4695 : Bucket := ([3966, 392, 1354], [[6, 6, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4695 : b4695.2.all (fun w => decide (numericShortKey w = b4695.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4695 : (mixedCheck b4695 || distinguishes numericPairs b4695) = true := by
  rw [show mixedCheck b4695 = true from (numericMixedCheck_eq b4695).symm.trans (by decide +kernel : numericMixedCheck b4695 = true), Bool.true_or]

private theorem pass4695 : (mixedCheck b4695 || distinguishes numericPairs b4695 || distinguishes area38Feature b4695) = true := by
  rw [baseline4695, Bool.true_or]

def b4696 : Bucket := ([3967, 350, 1136], [[7, 7, 6, 6, 4, 4, 3, 1]])

private theorem hs4696 : b4696.2.all (fun w => decide (numericShortKey w = b4696.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4696 : (mixedCheck b4696 || distinguishes numericPairs b4696) = true := by
  rw [show mixedCheck b4696 = true from (numericMixedCheck_eq b4696).symm.trans (by decide +kernel : numericMixedCheck b4696 = true), Bool.true_or]

private theorem pass4696 : (mixedCheck b4696 || distinguishes numericPairs b4696 || distinguishes area38Feature b4696) = true := by
  rw [baseline4696, Bool.true_or]

def b4697 : Bucket := ([3967, 362, 1216], [[6, 6, 6, 6, 4, 4, 2, 1, 1, 1, 1]])

private theorem hs4697 : b4697.2.all (fun w => decide (numericShortKey w = b4697.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4697 : (mixedCheck b4697 || distinguishes numericPairs b4697) = true := by
  rw [show mixedCheck b4697 = true from (numericMixedCheck_eq b4697).symm.trans (by decide +kernel : numericMixedCheck b4697 = true), Bool.true_or]

private theorem pass4697 : (mixedCheck b4697 || distinguishes numericPairs b4697 || distinguishes area38Feature b4697) = true := by
  rw [baseline4697, Bool.true_or]

def b4698 : Bucket := ([3967, 399, 1389], [[7, 6, 6, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4698 : b4698.2.all (fun w => decide (numericShortKey w = b4698.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4698 : (mixedCheck b4698 || distinguishes numericPairs b4698) = true := by
  rw [show mixedCheck b4698 = true from (numericMixedCheck_eq b4698).symm.trans (by decide +kernel : numericMixedCheck b4698 = true), Bool.true_or]

private theorem pass4698 : (mixedCheck b4698 || distinguishes numericPairs b4698 || distinguishes area38Feature b4698) = true := by
  rw [baseline4698, Bool.true_or]

def b4699 : Bucket := ([3967, 411, 1489], [[11, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4699 : b4699.2.all (fun w => decide (numericShortKey w = b4699.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4699 : (mixedCheck b4699 || distinguishes numericPairs b4699) = true := by
  rw [show mixedCheck b4699 = true from (numericMixedCheck_eq b4699).symm.trans (by decide +kernel : numericMixedCheck b4699 = true), Bool.true_or]

private theorem pass4699 : (mixedCheck b4699 || distinguishes numericPairs b4699 || distinguishes area38Feature b4699) = true := by
  rw [baseline4699, Bool.true_or]

def b4700 : Bucket := ([3968, 372, 1232], [[6, 6, 6, 5, 3, 2, 2, 2, 2, 2, 2]])

private theorem hs4700 : b4700.2.all (fun w => decide (numericShortKey w = b4700.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4700 : (mixedCheck b4700 || distinguishes numericPairs b4700) = true := by
  rw [show mixedCheck b4700 = true from (numericMixedCheck_eq b4700).symm.trans (by decide +kernel : numericMixedCheck b4700 = true), Bool.true_or]

private theorem pass4700 : (mixedCheck b4700 || distinguishes numericPairs b4700 || distinguishes area38Feature b4700) = true := by
  rw [baseline4700, Bool.true_or]

def b4701 : Bucket := ([3968, 407, 1454], [[13, 4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1], [13, 11, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4701 : b4701.2.all (fun w => decide (numericShortKey w = b4701.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4701 : (mixedCheck b4701 || distinguishes numericPairs b4701) = true := by
  rw [show mixedCheck b4701 = true from (numericMixedCheck_eq b4701).symm.trans (by decide +kernel : numericMixedCheck b4701 = true), Bool.true_or]

private theorem pass4701 : (mixedCheck b4701 || distinguishes numericPairs b4701 || distinguishes area38Feature b4701) = true := by
  rw [baseline4701, Bool.true_or]

def b4702 : Bucket := ([3969, 390, 1336], [[8, 8, 6, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs4702 : b4702.2.all (fun w => decide (numericShortKey w = b4702.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4702 : (mixedCheck b4702 || distinguishes numericPairs b4702) = true := by
  rw [show mixedCheck b4702 = true from (numericMixedCheck_eq b4702).symm.trans (by decide +kernel : numericMixedCheck b4702 = true), Bool.true_or]

private theorem pass4702 : (mixedCheck b4702 || distinguishes numericPairs b4702 || distinguishes area38Feature b4702) = true := by
  rw [baseline4702, Bool.true_or]

def b4703 : Bucket := ([3969, 398, 1346], [[7, 7, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4703 : b4703.2.all (fun w => decide (numericShortKey w = b4703.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4703 : (mixedCheck b4703 || distinguishes numericPairs b4703) = true := by
  rw [show mixedCheck b4703 = true from (numericMixedCheck_eq b4703).symm.trans (by decide +kernel : numericMixedCheck b4703 = true), Bool.true_or]

private theorem pass4703 : (mixedCheck b4703 || distinguishes numericPairs b4703 || distinguishes area38Feature b4703) = true := by
  rw [baseline4703, Bool.true_or]

def b4704 : Bucket := ([3969, 416, 1508], [[11, 7, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4704 : b4704.2.all (fun w => decide (numericShortKey w = b4704.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4704 : (mixedCheck b4704 || distinguishes numericPairs b4704) = true := by
  rw [show mixedCheck b4704 = true from (numericMixedCheck_eq b4704).symm.trans (by decide +kernel : numericMixedCheck b4704 = true), Bool.true_or]

private theorem pass4704 : (mixedCheck b4704 || distinguishes numericPairs b4704 || distinguishes area38Feature b4704) = true := by
  rw [baseline4704, Bool.true_or]

def b4705 : Bucket := ([3971, 362, 1201], [[6, 6, 6, 5, 3, 3, 3, 3, 2, 1]])

private theorem hs4705 : b4705.2.all (fun w => decide (numericShortKey w = b4705.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4705 : (mixedCheck b4705 || distinguishes numericPairs b4705) = true := by
  rw [show mixedCheck b4705 = true from (numericMixedCheck_eq b4705).symm.trans (by decide +kernel : numericMixedCheck b4705 = true), Bool.true_or]

private theorem pass4705 : (mixedCheck b4705 || distinguishes numericPairs b4705 || distinguishes area38Feature b4705) = true := by
  rw [baseline4705, Bool.true_or]

def b4706 : Bucket := ([3971, 395, 1326], [[7, 6, 6, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4706 : b4706.2.all (fun w => decide (numericShortKey w = b4706.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4706 : (mixedCheck b4706 || distinguishes numericPairs b4706) = true := by
  rw [show mixedCheck b4706 = true from (numericMixedCheck_eq b4706).symm.trans (by decide +kernel : numericMixedCheck b4706 = true), Bool.true_or]

private theorem pass4706 : (mixedCheck b4706 || distinguishes numericPairs b4706 || distinguishes area38Feature b4706) = true := by
  rw [baseline4706, Bool.true_or]

def b4707 : Bucket := ([3972, 366, 1218], [[6, 6, 6, 5, 3, 3, 3, 2, 2, 2]])

private theorem hs4707 : b4707.2.all (fun w => decide (numericShortKey w = b4707.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4707 : (mixedCheck b4707 || distinguishes numericPairs b4707) = true := by
  rw [show mixedCheck b4707 = true from (numericMixedCheck_eq b4707).symm.trans (by decide +kernel : numericMixedCheck b4707 = true), Bool.true_or]

private theorem pass4707 : (mixedCheck b4707 || distinguishes numericPairs b4707 || distinguishes area38Feature b4707) = true := by
  rw [baseline4707, Bool.true_or]

def b4708 : Bucket := ([3973, 389, 1322], [[6, 5, 5, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4708 : b4708.2.all (fun w => decide (numericShortKey w = b4708.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4708 : (mixedCheck b4708 || distinguishes numericPairs b4708) = true := by
  rw [show mixedCheck b4708 = true from (numericMixedCheck_eq b4708).symm.trans (by decide +kernel : numericMixedCheck b4708 = true), Bool.true_or]

private theorem pass4708 : (mixedCheck b4708 || distinguishes numericPairs b4708 || distinguishes area38Feature b4708) = true := by
  rw [baseline4708, Bool.true_or]

def b4709 : Bucket := ([3973, 422, 1622], [[12, 6, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4709 : b4709.2.all (fun w => decide (numericShortKey w = b4709.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4709 : (mixedCheck b4709 || distinguishes numericPairs b4709) = true := by
  rw [show mixedCheck b4709 = true from (numericMixedCheck_eq b4709).symm.trans (by decide +kernel : numericMixedCheck b4709 = true), Bool.true_or]

private theorem pass4709 : (mixedCheck b4709 || distinguishes numericPairs b4709 || distinguishes area38Feature b4709) = true := by
  rw [baseline4709, Bool.true_or]

def b4710 : Bucket := ([3974, 355, 1179], [[7, 7, 7, 6, 4, 4, 1, 1, 1]])

private theorem hs4710 : b4710.2.all (fun w => decide (numericShortKey w = b4710.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4710 : (mixedCheck b4710 || distinguishes numericPairs b4710) = true := by
  rw [show mixedCheck b4710 = true from (numericMixedCheck_eq b4710).symm.trans (by decide +kernel : numericMixedCheck b4710 = true), Bool.true_or]

private theorem pass4710 : (mixedCheck b4710 || distinguishes numericPairs b4710 || distinguishes area38Feature b4710) = true := by
  rw [baseline4710, Bool.true_or]

def b4711 : Bucket := ([3974, 383, 1370], [[8, 5, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs4711 : b4711.2.all (fun w => decide (numericShortKey w = b4711.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4711 : (mixedCheck b4711 || distinguishes numericPairs b4711) = true := by
  rw [show mixedCheck b4711 = true from (numericMixedCheck_eq b4711).symm.trans (by decide +kernel : numericMixedCheck b4711 = true), Bool.true_or]

private theorem pass4711 : (mixedCheck b4711 || distinguishes numericPairs b4711 || distinguishes area38Feature b4711) = true := by
  rw [baseline4711, Bool.true_or]

def b4712 : Bucket := ([3975, 360, 1206], [[7, 7, 4, 4, 4, 4, 3, 3, 2]])

private theorem hs4712 : b4712.2.all (fun w => decide (numericShortKey w = b4712.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4712 : (mixedCheck b4712 || distinguishes numericPairs b4712) = true := by
  rw [show mixedCheck b4712 = true from (numericMixedCheck_eq b4712).symm.trans (by decide +kernel : numericMixedCheck b4712 = true), Bool.true_or]

private theorem pass4712 : (mixedCheck b4712 || distinguishes numericPairs b4712 || distinguishes area38Feature b4712) = true := by
  rw [baseline4712, Bool.true_or]

def b4713 : Bucket := ([3976, 371, 1275], [[7, 6, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs4713 : b4713.2.all (fun w => decide (numericShortKey w = b4713.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4713 : (mixedCheck b4713 || distinguishes numericPairs b4713) = true := by
  rw [show mixedCheck b4713 = true from (numericMixedCheck_eq b4713).symm.trans (by decide +kernel : numericMixedCheck b4713 = true), Bool.true_or]

private theorem pass4713 : (mixedCheck b4713 || distinguishes numericPairs b4713 || distinguishes area38Feature b4713) = true := by
  rw [baseline4713, Bool.true_or]

def b4714 : Bucket := ([3976, 386, 1315], [[7, 6, 5, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4714 : b4714.2.all (fun w => decide (numericShortKey w = b4714.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4714 : (mixedCheck b4714 || distinguishes numericPairs b4714) = true := by
  rw [show mixedCheck b4714 = true from (numericMixedCheck_eq b4714).symm.trans (by decide +kernel : numericMixedCheck b4714 = true), Bool.true_or]

private theorem pass4714 : (mixedCheck b4714 || distinguishes numericPairs b4714 || distinguishes area38Feature b4714) = true := by
  rw [baseline4714, Bool.true_or]

def b4715 : Bucket := ([3976, 408, 1477], [[12, 11, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4715 : b4715.2.all (fun w => decide (numericShortKey w = b4715.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4715 : (mixedCheck b4715 || distinguishes numericPairs b4715) = true := by
  rw [show mixedCheck b4715 = true from (numericMixedCheck_eq b4715).symm.trans (by decide +kernel : numericMixedCheck b4715 = true), Bool.true_or]

private theorem pass4715 : (mixedCheck b4715 || distinguishes numericPairs b4715 || distinguishes area38Feature b4715) = true := by
  rw [baseline4715, Bool.true_or]

def b4716 : Bucket := ([3976, 425, 1622], [[13, 8, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4716 : b4716.2.all (fun w => decide (numericShortKey w = b4716.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4716 : (mixedCheck b4716 || distinguishes numericPairs b4716) = true := by
  rw [show mixedCheck b4716 = true from (numericMixedCheck_eq b4716).symm.trans (by decide +kernel : numericMixedCheck b4716 = true), Bool.true_or]

private theorem pass4716 : (mixedCheck b4716 || distinguishes numericPairs b4716 || distinguishes area38Feature b4716) = true := by
  rw [baseline4716, Bool.true_or]

def b4717 : Bucket := ([3977, 356, 1186], [[6, 6, 6, 5, 5, 4, 2, 2, 1, 1]])

private theorem hs4717 : b4717.2.all (fun w => decide (numericShortKey w = b4717.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4717 : (mixedCheck b4717 || distinguishes numericPairs b4717) = true := by
  rw [show mixedCheck b4717 = true from (numericMixedCheck_eq b4717).symm.trans (by decide +kernel : numericMixedCheck b4717 = true), Bool.true_or]

private theorem pass4717 : (mixedCheck b4717 || distinguishes numericPairs b4717 || distinguishes area38Feature b4717) = true := by
  rw [baseline4717, Bool.true_or]

def b4718 : Bucket := ([3977, 404, 1418], [[10, 6, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4718 : b4718.2.all (fun w => decide (numericShortKey w = b4718.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4718 : (mixedCheck b4718 || distinguishes numericPairs b4718) = true := by
  rw [show mixedCheck b4718 = true from (numericMixedCheck_eq b4718).symm.trans (by decide +kernel : numericMixedCheck b4718 = true), Bool.true_or]

private theorem pass4718 : (mixedCheck b4718 || distinguishes numericPairs b4718 || distinguishes area38Feature b4718) = true := by
  rw [baseline4718, Bool.true_or]

def b4719 : Bucket := ([3979, 358, 1206], [[6, 5, 5, 3, 3, 3, 3, 3, 3, 2, 1, 1]])

private theorem hs4719 : b4719.2.all (fun w => decide (numericShortKey w = b4719.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4719 : (mixedCheck b4719 || distinguishes numericPairs b4719) = true := by
  rw [show mixedCheck b4719 = true from (numericMixedCheck_eq b4719).symm.trans (by decide +kernel : numericMixedCheck b4719 = true), Bool.true_or]

private theorem pass4719 : (mixedCheck b4719 || distinguishes numericPairs b4719 || distinguishes area38Feature b4719) = true := by
  rw [baseline4719, Bool.true_or]

def b4720 : Bucket := ([3979, 403, 1379], [[8, 7, 6, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4720 : b4720.2.all (fun w => decide (numericShortKey w = b4720.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4720 : (mixedCheck b4720 || distinguishes numericPairs b4720) = true := by
  rw [show mixedCheck b4720 = true from (numericMixedCheck_eq b4720).symm.trans (by decide +kernel : numericMixedCheck b4720 = true), Bool.true_or]

private theorem pass4720 : (mixedCheck b4720 || distinguishes numericPairs b4720 || distinguishes area38Feature b4720) = true := by
  rw [baseline4720, Bool.true_or]

def b4721 : Bucket := ([3981, 368, 1273], [[6, 4, 4, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs4721 : b4721.2.all (fun w => decide (numericShortKey w = b4721.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4721 : (mixedCheck b4721 || distinguishes numericPairs b4721) = true := by
  rw [show mixedCheck b4721 = true from (numericMixedCheck_eq b4721).symm.trans (by decide +kernel : numericMixedCheck b4721 = true), Bool.true_or]

private theorem pass4721 : (mixedCheck b4721 || distinguishes numericPairs b4721 || distinguishes area38Feature b4721) = true := by
  rw [baseline4721, Bool.true_or]

def b4722 : Bucket := ([3981, 376, 1282], [[6, 6, 5, 4, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs4722 : b4722.2.all (fun w => decide (numericShortKey w = b4722.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4722 : (mixedCheck b4722 || distinguishes numericPairs b4722) = true := by
  rw [show mixedCheck b4722 = true from (numericMixedCheck_eq b4722).symm.trans (by decide +kernel : numericMixedCheck b4722 = true), Bool.true_or]

private theorem pass4722 : (mixedCheck b4722 || distinguishes numericPairs b4722 || distinguishes area38Feature b4722) = true := by
  rw [baseline4722, Bool.true_or]

def b4723 : Bucket := ([3983, 388, 1388], [[7, 5, 5, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs4723 : b4723.2.all (fun w => decide (numericShortKey w = b4723.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4723 : (mixedCheck b4723 || distinguishes numericPairs b4723) = true := by
  rw [show mixedCheck b4723 = true from (numericMixedCheck_eq b4723).symm.trans (by decide +kernel : numericMixedCheck b4723 = true), Bool.true_or]

private theorem pass4723 : (mixedCheck b4723 || distinguishes numericPairs b4723 || distinguishes area38Feature b4723) = true := by
  rw [baseline4723, Bool.true_or]

def b4724 : Bucket := ([3983, 418, 1570], [[12, 5, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4724 : b4724.2.all (fun w => decide (numericShortKey w = b4724.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4724 : (mixedCheck b4724 || distinguishes numericPairs b4724) = true := by
  rw [show mixedCheck b4724 = true from (numericMixedCheck_eq b4724).symm.trans (by decide +kernel : numericMixedCheck b4724 = true), Bool.true_or]

private theorem pass4724 : (mixedCheck b4724 || distinguishes numericPairs b4724 || distinguishes area38Feature b4724) = true := by
  rw [baseline4724, Bool.true_or]

def b4725 : Bucket := ([3983, 422, 1618], [[13, 6, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs4725 : b4725.2.all (fun w => decide (numericShortKey w = b4725.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4725 : (mixedCheck b4725 || distinguishes numericPairs b4725) = true := by
  rw [show mixedCheck b4725 = true from (numericMixedCheck_eq b4725).symm.trans (by decide +kernel : numericMixedCheck b4725 = true), Bool.true_or]

private theorem pass4725 : (mixedCheck b4725 || distinguishes numericPairs b4725 || distinguishes area38Feature b4725) = true := by
  rw [baseline4725, Bool.true_or]

def b4726 : Bucket := ([3985, 372, 1313], [[7, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs4726 : b4726.2.all (fun w => decide (numericShortKey w = b4726.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4726 : (mixedCheck b4726 || distinguishes numericPairs b4726) = true := by
  rw [show mixedCheck b4726 = true from (numericMixedCheck_eq b4726).symm.trans (by decide +kernel : numericMixedCheck b4726 = true), Bool.true_or]

private theorem pass4726 : (mixedCheck b4726 || distinguishes numericPairs b4726 || distinguishes area38Feature b4726) = true := by
  rw [baseline4726, Bool.true_or]

def b4727 : Bucket := ([3985, 373, 1317], [[7, 4, 3, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs4727 : b4727.2.all (fun w => decide (numericShortKey w = b4727.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4727 : (mixedCheck b4727 || distinguishes numericPairs b4727) = true := by
  rw [show mixedCheck b4727 = true from (numericMixedCheck_eq b4727).symm.trans (by decide +kernel : numericMixedCheck b4727 = true), Bool.true_or]

private theorem pass4727 : (mixedCheck b4727 || distinguishes numericPairs b4727 || distinguishes area38Feature b4727) = true := by
  rw [baseline4727, Bool.true_or]

def b4728 : Bucket := ([3986, 372, 1303], [[6, 5, 3, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs4728 : b4728.2.all (fun w => decide (numericShortKey w = b4728.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4728 : (mixedCheck b4728 || distinguishes numericPairs b4728) = true := by
  rw [show mixedCheck b4728 = true from (numericMixedCheck_eq b4728).symm.trans (by decide +kernel : numericMixedCheck b4728 = true), Bool.true_or]

private theorem pass4728 : (mixedCheck b4728 || distinguishes numericPairs b4728 || distinguishes area38Feature b4728) = true := by
  rw [baseline4728, Bool.true_or]

def b4729 : Bucket := ([3986, 392, 1356], [[6, 6, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4729 : b4729.2.all (fun w => decide (numericShortKey w = b4729.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4729 : (mixedCheck b4729 || distinguishes numericPairs b4729) = true := by
  rw [show mixedCheck b4729 = true from (numericMixedCheck_eq b4729).symm.trans (by decide +kernel : numericMixedCheck b4729 = true), Bool.true_or]

private theorem pass4729 : (mixedCheck b4729 || distinguishes numericPairs b4729 || distinguishes area38Feature b4729) = true := by
  rw [baseline4729, Bool.true_or]

def b4730 : Bucket := ([3986, 393, 1358], [[6, 6, 6, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4730 : b4730.2.all (fun w => decide (numericShortKey w = b4730.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4730 : (mixedCheck b4730 || distinguishes numericPairs b4730) = true := by
  rw [show mixedCheck b4730 = true from (numericMixedCheck_eq b4730).symm.trans (by decide +kernel : numericMixedCheck b4730 = true), Bool.true_or]

private theorem pass4730 : (mixedCheck b4730 || distinguishes numericPairs b4730 || distinguishes area38Feature b4730) = true := by
  rw [baseline4730, Bool.true_or]

def b4731 : Bucket := ([3987, 397, 1347], [[7, 7, 7, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4731 : b4731.2.all (fun w => decide (numericShortKey w = b4731.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4731 : (mixedCheck b4731 || distinguishes numericPairs b4731) = true := by
  rw [show mixedCheck b4731 = true from (numericMixedCheck_eq b4731).symm.trans (by decide +kernel : numericMixedCheck b4731 = true), Bool.true_or]

private theorem pass4731 : (mixedCheck b4731 || distinguishes numericPairs b4731 || distinguishes area38Feature b4731) = true := by
  rw [baseline4731, Bool.true_or]

def b4732 : Bucket := ([3988, 351, 1163], [[6, 5, 5, 5, 4, 4, 4, 2, 1, 1, 1]])

private theorem hs4732 : b4732.2.all (fun w => decide (numericShortKey w = b4732.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4732 : (mixedCheck b4732 || distinguishes numericPairs b4732) = true := by
  rw [show mixedCheck b4732 = true from (numericMixedCheck_eq b4732).symm.trans (by decide +kernel : numericMixedCheck b4732 = true), Bool.true_or]

private theorem pass4732 : (mixedCheck b4732 || distinguishes numericPairs b4732 || distinguishes area38Feature b4732) = true := by
  rw [baseline4732, Bool.true_or]

def b4733 : Bucket := ([3989, 375, 1289], [[6, 5, 5, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs4733 : b4733.2.all (fun w => decide (numericShortKey w = b4733.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4733 : (mixedCheck b4733 || distinguishes numericPairs b4733) = true := by
  rw [show mixedCheck b4733 = true from (numericMixedCheck_eq b4733).symm.trans (by decide +kernel : numericMixedCheck b4733 = true), Bool.true_or]

private theorem pass4733 : (mixedCheck b4733 || distinguishes numericPairs b4733 || distinguishes area38Feature b4733) = true := by
  rw [baseline4733, Bool.true_or]

def b4734 : Bucket := ([3989, 382, 1316], [[6, 4, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4734 : b4734.2.all (fun w => decide (numericShortKey w = b4734.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4734 : (mixedCheck b4734 || distinguishes numericPairs b4734) = true := by
  rw [show mixedCheck b4734 = true from (numericMixedCheck_eq b4734).symm.trans (by decide +kernel : numericMixedCheck b4734 = true), Bool.true_or]

private theorem pass4734 : (mixedCheck b4734 || distinguishes numericPairs b4734 || distinguishes area38Feature b4734) = true := by
  rw [baseline4734, Bool.true_or]

def b4735 : Bucket := ([3989, 388, 1361], [[8, 7, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs4735 : b4735.2.all (fun w => decide (numericShortKey w = b4735.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4735 : (mixedCheck b4735 || distinguishes numericPairs b4735) = true := by
  rw [show mixedCheck b4735 = true from (numericMixedCheck_eq b4735).symm.trans (by decide +kernel : numericMixedCheck b4735 = true), Bool.true_or]

private theorem pass4735 : (mixedCheck b4735 || distinguishes numericPairs b4735 || distinguishes area38Feature b4735) = true := by
  rw [baseline4735, Bool.true_or]

def chunk36 : List Bucket := [b4608, b4609, b4610, b4611, b4612, b4613, b4614, b4615, b4616, b4617, b4618, b4619, b4620, b4621, b4622, b4623, b4624, b4625, b4626, b4627, b4628, b4629, b4630, b4631, b4632, b4633, b4634, b4635, b4636, b4637, b4638, b4639, b4640, b4641, b4642, b4643, b4644, b4645, b4646, b4647, b4648, b4649, b4650, b4651, b4652, b4653, b4654, b4655, b4656, b4657, b4658, b4659, b4660, b4661, b4662, b4663, b4664, b4665, b4666, b4667, b4668, b4669, b4670, b4671, b4672, b4673, b4674, b4675, b4676, b4677, b4678, b4679, b4680, b4681, b4682, b4683, b4684, b4685, b4686, b4687, b4688, b4689, b4690, b4691, b4692, b4693, b4694, b4695, b4696, b4697, b4698, b4699, b4700, b4701, b4702, b4703, b4704, b4705, b4706, b4707, b4708, b4709, b4710, b4711, b4712, b4713, b4714, b4715, b4716, b4717, b4718, b4719, b4720, b4721, b4722, b4723, b4724, b4725, b4726, b4727, b4728, b4729, b4730, b4731, b4732, b4733, b4734, b4735]

theorem chunk36_checks : chunk36.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes area38Feature g) = true := by
  simp only [chunk36, List.all_cons, List.all_nil, Bool.true_and, pass4608, pass4609, pass4610, pass4611, pass4612, pass4613, pass4614, pass4615, pass4616, pass4617, pass4618, pass4619, pass4620, pass4621, pass4622, pass4623, pass4624, pass4625, pass4626, pass4627, pass4628, pass4629, pass4630, pass4631, pass4632, pass4633, pass4634, pass4635, pass4636, pass4637, pass4638, pass4639, pass4640, pass4641, pass4642, pass4643, pass4644, pass4645, pass4646, pass4647, pass4648, pass4649, pass4650, pass4651, pass4652, pass4653, pass4654, pass4655, pass4656, pass4657, pass4658, pass4659, pass4660, pass4661, pass4662, pass4663, pass4664, pass4665, pass4666, pass4667, pass4668, pass4669, pass4670, pass4671, pass4672, pass4673, pass4674, pass4675, pass4676, pass4677, pass4678, pass4679, pass4680, pass4681, pass4682, pass4683, pass4684, pass4685, pass4686, pass4687, pass4688, pass4689, pass4690, pass4691, pass4692, pass4693, pass4694, pass4695, pass4696, pass4697, pass4698, pass4699, pass4700, pass4701, pass4702, pass4703, pass4704, pass4705, pass4706, pass4707, pass4708, pass4709, pass4710, pass4711, pass4712, pass4713, pass4714, pass4715, pass4716, pass4717, pass4718, pass4719, pass4720, pass4721, pass4722, pass4723, pass4724, pass4725, pass4726, pass4727, pass4728, pass4729, pass4730, pass4731, pass4732, pass4733, pass4734, pass4735]

theorem chunk36_keys : chunk36.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk36, List.all_cons, List.all_nil, Bool.true_and, hs4608, hs4609, hs4610, hs4611, hs4612, hs4613, hs4614, hs4615, hs4616, hs4617, hs4618, hs4619, hs4620, hs4621, hs4622, hs4623, hs4624, hs4625, hs4626, hs4627, hs4628, hs4629, hs4630, hs4631, hs4632, hs4633, hs4634, hs4635, hs4636, hs4637, hs4638, hs4639, hs4640, hs4641, hs4642, hs4643, hs4644, hs4645, hs4646, hs4647, hs4648, hs4649, hs4650, hs4651, hs4652, hs4653, hs4654, hs4655, hs4656, hs4657, hs4658, hs4659, hs4660, hs4661, hs4662, hs4663, hs4664, hs4665, hs4666, hs4667, hs4668, hs4669, hs4670, hs4671, hs4672, hs4673, hs4674, hs4675, hs4676, hs4677, hs4678, hs4679, hs4680, hs4681, hs4682, hs4683, hs4684, hs4685, hs4686, hs4687, hs4688, hs4689, hs4690, hs4691, hs4692, hs4693, hs4694, hs4695, hs4696, hs4697, hs4698, hs4699, hs4700, hs4701, hs4702, hs4703, hs4704, hs4705, hs4706, hs4707, hs4708, hs4709, hs4710, hs4711, hs4712, hs4713, hs4714, hs4715, hs4716, hs4717, hs4718, hs4719, hs4720, hs4721, hs4722, hs4723, hs4724, hs4725, hs4726, hs4727, hs4728, hs4729, hs4730, hs4731, hs4732, hs4733, hs4734, hs4735]

end AllDiagrams.NumericCompact38
