import ReturnFeature

import ListCornerPeriodComparison

import MemoKey

namespace AllDiagrams.NumericCompact37

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b4480 : Bucket := ([3704, 380, 1315], [[7, 7, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4480 : b4480.2.all (fun w => decide (numericShortKey w = b4480.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4480 : (mixedCheck b4480 || distinguishes numericPairs b4480) = true := by
  rw [show mixedCheck b4480 = true from (numericMixedCheck_eq b4480).symm.trans (by decide +kernel : numericMixedCheck b4480 = true), Bool.true_or]

private theorem pass4480 : (mixedCheck b4480 || distinguishes numericPairs b4480 || distinguishes (singletonReturnSignature [32]) b4480) = true := by
  rw [baseline4480, Bool.true_or]

def b4481 : Bucket := ([3707, 361, 1226], [[6, 6, 6, 5, 4, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4481 : b4481.2.all (fun w => decide (numericShortKey w = b4481.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4481 : (mixedCheck b4481 || distinguishes numericPairs b4481) = true := by
  rw [show mixedCheck b4481 = true from (numericMixedCheck_eq b4481).symm.trans (by decide +kernel : numericMixedCheck b4481 = true), Bool.true_or]

private theorem pass4481 : (mixedCheck b4481 || distinguishes numericPairs b4481 || distinguishes (singletonReturnSignature [32]) b4481) = true := by
  rw [baseline4481, Bool.true_or]

def b4482 : Bucket := ([3707, 362, 1219], [[6, 5, 5, 5, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs4482 : b4482.2.all (fun w => decide (numericShortKey w = b4482.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4482 : (mixedCheck b4482 || distinguishes numericPairs b4482) = true := by
  rw [show mixedCheck b4482 = true from (numericMixedCheck_eq b4482).symm.trans (by decide +kernel : numericMixedCheck b4482 = true), Bool.true_or]

private theorem pass4482 : (mixedCheck b4482 || distinguishes numericPairs b4482 || distinguishes (singletonReturnSignature [32]) b4482) = true := by
  rw [baseline4482, Bool.true_or]

def b4483 : Bucket := ([3708, 339, 1108], [[7, 6, 4, 3, 3, 3, 3, 3, 3, 2]])

private theorem hs4483 : b4483.2.all (fun w => decide (numericShortKey w = b4483.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4483 : (mixedCheck b4483 || distinguishes numericPairs b4483) = true := by
  rw [show mixedCheck b4483 = true from (numericMixedCheck_eq b4483).symm.trans (by decide +kernel : numericMixedCheck b4483 = true), Bool.true_or]

private theorem pass4483 : (mixedCheck b4483 || distinguishes numericPairs b4483 || distinguishes (singletonReturnSignature [32]) b4483) = true := by
  rw [baseline4483, Bool.true_or]

def b4484 : Bucket := ([3708, 345, 1144], [[6, 5, 5, 5, 4, 4, 3, 1, 1, 1, 1, 1]])

private theorem hs4484 : b4484.2.all (fun w => decide (numericShortKey w = b4484.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4484 : (mixedCheck b4484 || distinguishes numericPairs b4484) = true := by
  rw [show mixedCheck b4484 = true from (numericMixedCheck_eq b4484).symm.trans (by decide +kernel : numericMixedCheck b4484 = true), Bool.true_or]

private theorem pass4484 : (mixedCheck b4484 || distinguishes numericPairs b4484 || distinguishes (singletonReturnSignature [32]) b4484) = true := by
  rw [baseline4484, Bool.true_or]

def b4485 : Bucket := ([3708, 347, 1154], [[6, 6, 5, 3, 3, 3, 3, 3, 2, 2, 1]])

private theorem hs4485 : b4485.2.all (fun w => decide (numericShortKey w = b4485.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4485 : (mixedCheck b4485 || distinguishes numericPairs b4485) = true := by
  rw [show mixedCheck b4485 = true from (numericMixedCheck_eq b4485).symm.trans (by decide +kernel : numericMixedCheck b4485 = true), Bool.true_or]

private theorem pass4485 : (mixedCheck b4485 || distinguishes numericPairs b4485 || distinguishes (singletonReturnSignature [32]) b4485) = true := by
  rw [baseline4485, Bool.true_or]

def b4486 : Bucket := ([3708, 358, 1185], [[6, 6, 6, 3, 3, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs4486 : b4486.2.all (fun w => decide (numericShortKey w = b4486.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4486 : (mixedCheck b4486 || distinguishes numericPairs b4486) = true := by
  rw [show mixedCheck b4486 = true from (numericMixedCheck_eq b4486).symm.trans (by decide +kernel : numericMixedCheck b4486 = true), Bool.true_or]

private theorem pass4486 : (mixedCheck b4486 || distinguishes numericPairs b4486 || distinguishes (singletonReturnSignature [32]) b4486) = true := by
  rw [baseline4486, Bool.true_or]

def b4487 : Bucket := ([3710, 395, 1462], [[12, 4, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4487 : b4487.2.all (fun w => decide (numericShortKey w = b4487.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4487 : (mixedCheck b4487 || distinguishes numericPairs b4487) = true := by
  rw [show mixedCheck b4487 = true from (numericMixedCheck_eq b4487).symm.trans (by decide +kernel : numericMixedCheck b4487 = true), Bool.true_or]

private theorem pass4487 : (mixedCheck b4487 || distinguishes numericPairs b4487 || distinguishes (singletonReturnSignature [32]) b4487) = true := by
  rw [baseline4487, Bool.true_or]

def b4488 : Bucket := ([3711, 339, 1125], [[8, 8, 7, 7, 3, 1, 1, 1, 1]])

private theorem hs4488 : b4488.2.all (fun w => decide (numericShortKey w = b4488.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4488 : (mixedCheck b4488 || distinguishes numericPairs b4488) = true := by
  rw [show mixedCheck b4488 = true from (numericMixedCheck_eq b4488).symm.trans (by decide +kernel : numericMixedCheck b4488 = true), Bool.true_or]

private theorem pass4488 : (mixedCheck b4488 || distinguishes numericPairs b4488 || distinguishes (singletonReturnSignature [32]) b4488) = true := by
  rw [baseline4488, Bool.true_or]

def b4489 : Bucket := ([3711, 342, 1115], [[6, 6, 5, 5, 3, 3, 3, 3, 2, 1]])

private theorem hs4489 : b4489.2.all (fun w => decide (numericShortKey w = b4489.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4489 : (mixedCheck b4489 || distinguishes numericPairs b4489) = true := by
  rw [show mixedCheck b4489 = true from (numericMixedCheck_eq b4489).symm.trans (by decide +kernel : numericMixedCheck b4489 = true), Bool.true_or]

private theorem pass4489 : (mixedCheck b4489 || distinguishes numericPairs b4489 || distinguishes (singletonReturnSignature [32]) b4489) = true := by
  rw [baseline4489, Bool.true_or]

def b4490 : Bucket := ([3712, 341, 1126], [[6, 6, 5, 5, 5, 4, 2, 1, 1, 1, 1]])

private theorem hs4490 : b4490.2.all (fun w => decide (numericShortKey w = b4490.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4490 : (mixedCheck b4490 || distinguishes numericPairs b4490) = true := by
  rw [show mixedCheck b4490 = true from (numericMixedCheck_eq b4490).symm.trans (by decide +kernel : numericMixedCheck b4490 = true), Bool.true_or]

private theorem pass4490 : (mixedCheck b4490 || distinguishes numericPairs b4490 || distinguishes (singletonReturnSignature [32]) b4490) = true := by
  rw [baseline4490, Bool.true_or]

def b4491 : Bucket := ([3712, 354, 1154], [[6, 6, 6, 4, 3, 2, 2, 2, 2, 2, 2]])

private theorem hs4491 : b4491.2.all (fun w => decide (numericShortKey w = b4491.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4491 : (mixedCheck b4491 || distinguishes numericPairs b4491) = true := by
  rw [show mixedCheck b4491 = true from (numericMixedCheck_eq b4491).symm.trans (by decide +kernel : numericMixedCheck b4491 = true), Bool.true_or]

private theorem pass4491 : (mixedCheck b4491 || distinguishes numericPairs b4491 || distinguishes (singletonReturnSignature [32]) b4491) = true := by
  rw [baseline4491, Bool.true_or]

def b4492 : Bucket := ([3713, 333, 1067], [[7, 7, 6, 6, 4, 4, 2, 1]])

private theorem hs4492 : b4492.2.all (fun w => decide (numericShortKey w = b4492.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4492 : (mixedCheck b4492 || distinguishes numericPairs b4492) = true := by
  rw [show mixedCheck b4492 = true from (numericMixedCheck_eq b4492).symm.trans (by decide +kernel : numericMixedCheck b4492 = true), Bool.true_or]

private theorem pass4492 : (mixedCheck b4492 || distinguishes numericPairs b4492 || distinguishes (singletonReturnSignature [32]) b4492) = true := by
  rw [baseline4492, Bool.true_or]

def b4493 : Bucket := ([3713, 355, 1195], [[6, 6, 6, 3, 3, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs4493 : b4493.2.all (fun w => decide (numericShortKey w = b4493.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4493 : (mixedCheck b4493 || distinguishes numericPairs b4493) = true := by
  rw [show mixedCheck b4493 = true from (numericMixedCheck_eq b4493).symm.trans (by decide +kernel : numericMixedCheck b4493 = true), Bool.true_or]

private theorem pass4493 : (mixedCheck b4493 || distinguishes numericPairs b4493 || distinguishes (singletonReturnSignature [32]) b4493) = true := by
  rw [baseline4493, Bool.true_or]

def b4494 : Bucket := ([3713, 365, 1278], [[7, 5, 4, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs4494 : b4494.2.all (fun w => decide (numericShortKey w = b4494.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4494 : (mixedCheck b4494 || distinguishes numericPairs b4494) = true := by
  rw [show mixedCheck b4494 = true from (numericMixedCheck_eq b4494).symm.trans (by decide +kernel : numericMixedCheck b4494 = true), Bool.true_or]

private theorem pass4494 : (mixedCheck b4494 || distinguishes numericPairs b4494 || distinguishes (singletonReturnSignature [32]) b4494) = true := by
  rw [baseline4494, Bool.true_or]

def b4495 : Bucket := ([3714, 336, 1076], [[7, 7, 7, 5, 4, 4, 2, 1]])

private theorem hs4495 : b4495.2.all (fun w => decide (numericShortKey w = b4495.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4495 : (mixedCheck b4495 || distinguishes numericPairs b4495) = true := by
  rw [show mixedCheck b4495 = true from (numericMixedCheck_eq b4495).symm.trans (by decide +kernel : numericMixedCheck b4495 = true), Bool.true_or]

private theorem pass4495 : (mixedCheck b4495 || distinguishes numericPairs b4495 || distinguishes (singletonReturnSignature [32]) b4495) = true := by
  rw [baseline4495, Bool.true_or]

def b4496 : Bucket := ([3714, 338, 1097], [[7, 7, 5, 5, 4, 4, 3, 2]])

private theorem hs4496 : b4496.2.all (fun w => decide (numericShortKey w = b4496.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4496 : (mixedCheck b4496 || distinguishes numericPairs b4496) = true := by
  rw [show mixedCheck b4496 = true from (numericMixedCheck_eq b4496).symm.trans (by decide +kernel : numericMixedCheck b4496 = true), Bool.true_or]

private theorem pass4496 : (mixedCheck b4496 || distinguishes numericPairs b4496 || distinguishes (singletonReturnSignature [32]) b4496) = true := by
  rw [baseline4496, Bool.true_or]

def b4497 : Bucket := ([3714, 346, 1131], [[6, 6, 5, 5, 3, 3, 3, 2, 2, 2]])

private theorem hs4497 : b4497.2.all (fun w => decide (numericShortKey w = b4497.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4497 : (mixedCheck b4497 || distinguishes numericPairs b4497) = true := by
  rw [show mixedCheck b4497 = true from (numericMixedCheck_eq b4497).symm.trans (by decide +kernel : numericMixedCheck b4497 = true), Bool.true_or]

private theorem pass4497 : (mixedCheck b4497 || distinguishes numericPairs b4497 || distinguishes (singletonReturnSignature [32]) b4497) = true := by
  rw [baseline4497, Bool.true_or]

def b4498 : Bucket := ([3714, 366, 1220], [[7, 6, 6, 6, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4498 : b4498.2.all (fun w => decide (numericShortKey w = b4498.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4498 : (mixedCheck b4498 || distinguishes numericPairs b4498) = true := by
  rw [show mixedCheck b4498 = true from (numericMixedCheck_eq b4498).symm.trans (by decide +kernel : numericMixedCheck b4498 = true), Bool.true_or]

private theorem pass4498 : (mixedCheck b4498 || distinguishes numericPairs b4498 || distinguishes (singletonReturnSignature [32]) b4498) = true := by
  rw [baseline4498, Bool.true_or]

def b4499 : Bucket := ([3715, 400, 1425], [[14, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4499 : b4499.2.all (fun w => decide (numericShortKey w = b4499.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4499 : (mixedCheck b4499 || distinguishes numericPairs b4499) = true := by
  rw [show mixedCheck b4499 = true from (numericMixedCheck_eq b4499).symm.trans (by decide +kernel : numericMixedCheck b4499 = true), Bool.true_or]

private theorem pass4499 : (mixedCheck b4499 || distinguishes numericPairs b4499 || distinguishes (singletonReturnSignature [32]) b4499) = true := by
  rw [baseline4499, Bool.true_or]

def b4500 : Bucket := ([3716, 382, 1328], [[10, 10, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4500 : b4500.2.all (fun w => decide (numericShortKey w = b4500.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4500 : (mixedCheck b4500 || distinguishes numericPairs b4500) = true := by
  rw [show mixedCheck b4500 = true from (numericMixedCheck_eq b4500).symm.trans (by decide +kernel : numericMixedCheck b4500 = true), Bool.true_or]

private theorem pass4500 : (mixedCheck b4500 || distinguishes numericPairs b4500 || distinguishes (singletonReturnSignature [32]) b4500) = true := by
  rw [baseline4500, Bool.true_or]

def b4501 : Bucket := ([3716, 384, 1358], [[10, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4501 : b4501.2.all (fun w => decide (numericShortKey w = b4501.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4501 : (mixedCheck b4501 || distinguishes numericPairs b4501) = true := by
  rw [show mixedCheck b4501 = true from (numericMixedCheck_eq b4501).symm.trans (by decide +kernel : numericMixedCheck b4501 = true), Bool.true_or]

private theorem pass4501 : (mixedCheck b4501 || distinguishes numericPairs b4501 || distinguishes (singletonReturnSignature [32]) b4501) = true := by
  rw [baseline4501, Bool.true_or]

def b4502 : Bucket := ([3716, 386, 1332], [[10, 10, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4502 : b4502.2.all (fun w => decide (numericShortKey w = b4502.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4502 : (mixedCheck b4502 || distinguishes numericPairs b4502) = true := by
  rw [show mixedCheck b4502 = true from (numericMixedCheck_eq b4502).symm.trans (by decide +kernel : numericMixedCheck b4502 = true), Bool.true_or]

private theorem pass4502 : (mixedCheck b4502 || distinguishes numericPairs b4502 || distinguishes (singletonReturnSignature [32]) b4502) = true := by
  rw [baseline4502, Bool.true_or]

def b4503 : Bucket := ([3716, 401, 1426], [[15, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], [15, 6, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4503 : b4503.2.all (fun w => decide (numericShortKey w = b4503.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4503 : (mixedCheck b4503 || distinguishes numericPairs b4503) = true := by
  rw [show mixedCheck b4503 = true from (numericMixedCheck_eq b4503).symm.trans (by decide +kernel : numericMixedCheck b4503 = true), Bool.true_or]

private theorem pass4503 : (mixedCheck b4503 || distinguishes numericPairs b4503 || distinguishes (singletonReturnSignature [32]) b4503) = true := by
  rw [baseline4503, Bool.true_or]

def b4504 : Bucket := ([3717, 348, 1168], [[7, 5, 5, 5, 5, 4, 1, 1, 1, 1, 1, 1]])

private theorem hs4504 : b4504.2.all (fun w => decide (numericShortKey w = b4504.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4504 : (mixedCheck b4504 || distinguishes numericPairs b4504) = true := by
  rw [show mixedCheck b4504 = true from (numericMixedCheck_eq b4504).symm.trans (by decide +kernel : numericMixedCheck b4504 = true), Bool.true_or]

private theorem pass4504 : (mixedCheck b4504 || distinguishes numericPairs b4504 || distinguishes (singletonReturnSignature [32]) b4504) = true := by
  rw [baseline4504, Bool.true_or]

def b4505 : Bucket := ([3717, 352, 1152], [[6, 6, 6, 6, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs4505 : b4505.2.all (fun w => decide (numericShortKey w = b4505.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4505 : (mixedCheck b4505 || distinguishes numericPairs b4505) = true := by
  rw [show mixedCheck b4505 = true from (numericMixedCheck_eq b4505).symm.trans (by decide +kernel : numericMixedCheck b4505 = true), Bool.true_or]

private theorem pass4505 : (mixedCheck b4505 || distinguishes numericPairs b4505 || distinguishes (singletonReturnSignature [32]) b4505) = true := by
  rw [baseline4505, Bool.true_or]

def b4506 : Bucket := ([3717, 373, 1255], [[8, 5, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4506 : b4506.2.all (fun w => decide (numericShortKey w = b4506.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4506 : (mixedCheck b4506 || distinguishes numericPairs b4506) = true := by
  rw [show mixedCheck b4506 = true from (numericMixedCheck_eq b4506).symm.trans (by decide +kernel : numericMixedCheck b4506 = true), Bool.true_or]

private theorem pass4506 : (mixedCheck b4506 || distinguishes numericPairs b4506 || distinguishes (singletonReturnSignature [32]) b4506) = true := by
  rw [baseline4506, Bool.true_or]

def b4507 : Bucket := ([3718, 370, 1266], [[9, 9, 8, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4507 : b4507.2.all (fun w => decide (numericShortKey w = b4507.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4507 : (mixedCheck b4507 || distinguishes numericPairs b4507) = true := by
  rw [show mixedCheck b4507 = true from (numericMixedCheck_eq b4507).symm.trans (by decide +kernel : numericMixedCheck b4507 = true), Bool.true_or]

private theorem pass4507 : (mixedCheck b4507 || distinguishes numericPairs b4507 || distinguishes (singletonReturnSignature [32]) b4507) = true := by
  rw [baseline4507, Bool.true_or]

def b4508 : Bucket := ([3718, 396, 1416], [[11, 7, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4508 : b4508.2.all (fun w => decide (numericShortKey w = b4508.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4508 : (mixedCheck b4508 || distinguishes numericPairs b4508) = true := by
  rw [show mixedCheck b4508 = true from (numericMixedCheck_eq b4508).symm.trans (by decide +kernel : numericMixedCheck b4508 = true), Bool.true_or]

private theorem pass4508 : (mixedCheck b4508 || distinguishes numericPairs b4508 || distinguishes (singletonReturnSignature [32]) b4508) = true := by
  rw [baseline4508, Bool.true_or]

def b4509 : Bucket := ([3719, 360, 1237], [[6, 4, 4, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4509 : b4509.2.all (fun w => decide (numericShortKey w = b4509.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4509 : (mixedCheck b4509 || distinguishes numericPairs b4509) = true := by
  rw [show mixedCheck b4509 = true from (numericMixedCheck_eq b4509).symm.trans (by decide +kernel : numericMixedCheck b4509 = true), Bool.true_or]

private theorem pass4509 : (mixedCheck b4509 || distinguishes numericPairs b4509 || distinguishes (singletonReturnSignature [32]) b4509) = true := by
  rw [baseline4509, Bool.true_or]

def b4510 : Bucket := ([3719, 375, 1292], [[7, 6, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4510 : b4510.2.all (fun w => decide (numericShortKey w = b4510.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4510 : (mixedCheck b4510 || distinguishes numericPairs b4510) = true := by
  rw [show mixedCheck b4510 = true from (numericMixedCheck_eq b4510).symm.trans (by decide +kernel : numericMixedCheck b4510 = true), Bool.true_or]

private theorem pass4510 : (mixedCheck b4510 || distinguishes numericPairs b4510 || distinguishes (singletonReturnSignature [32]) b4510) = true := by
  rw [baseline4510, Bool.true_or]

def b4511 : Bucket := ([3719, 383, 1293], [[8, 7, 6, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4511 : b4511.2.all (fun w => decide (numericShortKey w = b4511.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4511 : (mixedCheck b4511 || distinguishes numericPairs b4511) = true := by
  rw [show mixedCheck b4511 = true from (numericMixedCheck_eq b4511).symm.trans (by decide +kernel : numericMixedCheck b4511 = true), Bool.true_or]

private theorem pass4511 : (mixedCheck b4511 || distinguishes numericPairs b4511 || distinguishes (singletonReturnSignature [32]) b4511) = true := by
  rw [baseline4511, Bool.true_or]

def b4512 : Bucket := ([3719, 386, 1333], [[9, 6, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4512 : b4512.2.all (fun w => decide (numericShortKey w = b4512.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4512 : (mixedCheck b4512 || distinguishes numericPairs b4512) = true := by
  rw [show mixedCheck b4512 = true from (numericMixedCheck_eq b4512).symm.trans (by decide +kernel : numericMixedCheck b4512 = true), Bool.true_or]

private theorem pass4512 : (mixedCheck b4512 || distinguishes numericPairs b4512 || distinguishes (singletonReturnSignature [32]) b4512) = true := by
  rw [baseline4512, Bool.true_or]

def b4513 : Bucket := ([3720, 355, 1227], [[9, 4, 4, 4, 3, 3, 3, 3, 2, 2]])

private theorem hs4513 : b4513.2.all (fun w => decide (numericShortKey w = b4513.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4513 : (mixedCheck b4513 || distinguishes numericPairs b4513) = true := by
  rw [show mixedCheck b4513 = true from (numericMixedCheck_eq b4513).symm.trans (by decide +kernel : numericMixedCheck b4513 = true), Bool.true_or]

private theorem pass4513 : (mixedCheck b4513 || distinguishes numericPairs b4513 || distinguishes (singletonReturnSignature [32]) b4513) = true := by
  rw [baseline4513, Bool.true_or]

def b4514 : Bucket := ([3721, 336, 1094], [[6, 5, 5, 4, 3, 3, 3, 3, 3, 1, 1]])

private theorem hs4514 : b4514.2.all (fun w => decide (numericShortKey w = b4514.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4514 : (mixedCheck b4514 || distinguishes numericPairs b4514) = true := by
  rw [show mixedCheck b4514 = true from (numericMixedCheck_eq b4514).symm.trans (by decide +kernel : numericMixedCheck b4514 = true), Bool.true_or]

private theorem pass4514 : (mixedCheck b4514 || distinguishes numericPairs b4514 || distinguishes (singletonReturnSignature [32]) b4514) = true := by
  rw [baseline4514, Bool.true_or]

def b4515 : Bucket := ([3722, 367, 1249], [[6, 6, 6, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4515 : b4515.2.all (fun w => decide (numericShortKey w = b4515.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4515 : (mixedCheck b4515 || distinguishes numericPairs b4515) = true := by
  rw [show mixedCheck b4515 = true from (numericMixedCheck_eq b4515).symm.trans (by decide +kernel : numericMixedCheck b4515 = true), Bool.true_or]

private theorem pass4515 : (mixedCheck b4515 || distinguishes numericPairs b4515 || distinguishes (singletonReturnSignature [32]) b4515) = true := by
  rw [baseline4515, Bool.true_or]

def b4516 : Bucket := ([3722, 373, 1271], [[6, 6, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4516 : b4516.2.all (fun w => decide (numericShortKey w = b4516.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4516 : (mixedCheck b4516 || distinguishes numericPairs b4516) = true := by
  rw [show mixedCheck b4516 = true from (numericMixedCheck_eq b4516).symm.trans (by decide +kernel : numericMixedCheck b4516 = true), Bool.true_or]

private theorem pass4516 : (mixedCheck b4516 || distinguishes numericPairs b4516 || distinguishes (singletonReturnSignature [32]) b4516) = true := by
  rw [baseline4516, Bool.true_or]

def b4517 : Bucket := ([3723, 335, 1095], [[7, 5, 4, 4, 3, 3, 3, 3, 3, 2]])

private theorem hs4517 : b4517.2.all (fun w => decide (numericShortKey w = b4517.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4517 : (mixedCheck b4517 || distinguishes numericPairs b4517) = true := by
  rw [show mixedCheck b4517 = true from (numericMixedCheck_eq b4517).symm.trans (by decide +kernel : numericMixedCheck b4517 = true), Bool.true_or]

private theorem pass4517 : (mixedCheck b4517 || distinguishes numericPairs b4517 || distinguishes (singletonReturnSignature [32]) b4517) = true := by
  rw [baseline4517, Bool.true_or]

def b4518 : Bucket := ([3723, 379, 1266], [[7, 7, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4518 : b4518.2.all (fun w => decide (numericShortKey w = b4518.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4518 : (mixedCheck b4518 || distinguishes numericPairs b4518) = true := by
  rw [show mixedCheck b4518 = true from (numericMixedCheck_eq b4518).symm.trans (by decide +kernel : numericMixedCheck b4518 = true), Bool.true_or]

private theorem pass4518 : (mixedCheck b4518 || distinguishes numericPairs b4518 || distinguishes (singletonReturnSignature [32]) b4518) = true := by
  rw [baseline4518, Bool.true_or]

def b4519 : Bucket := ([3723, 392, 1401], [[11, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4519 : b4519.2.all (fun w => decide (numericShortKey w = b4519.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4519 : (mixedCheck b4519 || distinguishes numericPairs b4519) = true := by
  rw [show mixedCheck b4519 = true from (numericMixedCheck_eq b4519).symm.trans (by decide +kernel : numericMixedCheck b4519 = true), Bool.true_or]

private theorem pass4519 : (mixedCheck b4519 || distinguishes numericPairs b4519 || distinguishes (singletonReturnSignature [32]) b4519) = true := by
  rw [baseline4519, Bool.true_or]

def b4520 : Bucket := ([3724, 326, 1050], [[8, 6, 6, 6, 6, 2, 2, 1], [8, 7, 5, 5, 5, 5, 1, 1]])

private theorem hs4520 : b4520.2.all (fun w => decide (numericShortKey w = b4520.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4520 : (mixedCheck b4520 || distinguishes numericPairs b4520) = true := by
  rw [show mixedCheck b4520 = true from (numericMixedCheck_eq b4520).symm.trans (by decide +kernel : numericMixedCheck b4520 = true), Bool.true_or]

private theorem pass4520 : (mixedCheck b4520 || distinguishes numericPairs b4520 || distinguishes (singletonReturnSignature [32]) b4520) = true := by
  rw [baseline4520, Bool.true_or]

def b4521 : Bucket := ([3724, 345, 1120], [[7, 5, 5, 5, 5, 2, 2, 2, 2, 2]])

private theorem hs4521 : b4521.2.all (fun w => decide (numericShortKey w = b4521.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4521 : (mixedCheck b4521 || distinguishes numericPairs b4521) = true := by
  rw [show mixedCheck b4521 = true from (numericMixedCheck_eq b4521).symm.trans (by decide +kernel : numericMixedCheck b4521 = true), Bool.true_or]

private theorem pass4521 : (mixedCheck b4521 || distinguishes numericPairs b4521 || distinguishes (singletonReturnSignature [32]) b4521) = true := by
  rw [baseline4521, Bool.true_or]

def b4522 : Bucket := ([3724, 396, 1468], [[13, 4, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1], [13, 5, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4522 : b4522.2.all (fun w => decide (numericShortKey w = b4522.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4522 : (mixedCheck b4522 || distinguishes numericPairs b4522) = true := by
  rw [show mixedCheck b4522 = true from (numericMixedCheck_eq b4522).symm.trans (by decide +kernel : numericMixedCheck b4522 = true), Bool.true_or]

private theorem pass4522 : (mixedCheck b4522 || distinguishes numericPairs b4522 || distinguishes (singletonReturnSignature [32]) b4522) = true := by
  rw [baseline4522, Bool.true_or]

def b4523 : Bucket := ([3725, 351, 1160], [[6, 6, 4, 4, 3, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs4523 : b4523.2.all (fun w => decide (numericShortKey w = b4523.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4523 : (mixedCheck b4523 || distinguishes numericPairs b4523) = true := by
  rw [show mixedCheck b4523 = true from (numericMixedCheck_eq b4523).symm.trans (by decide +kernel : numericMixedCheck b4523 = true), Bool.true_or]

private theorem pass4523 : (mixedCheck b4523 || distinguishes numericPairs b4523 || distinguishes (singletonReturnSignature [32]) b4523) = true := by
  rw [baseline4523, Bool.true_or]

def b4524 : Bucket := ([3725, 375, 1240], [[7, 6, 5, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4524 : b4524.2.all (fun w => decide (numericShortKey w = b4524.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4524 : (mixedCheck b4524 || distinguishes numericPairs b4524) = true := by
  rw [show mixedCheck b4524 = true from (numericMixedCheck_eq b4524).symm.trans (by decide +kernel : numericMixedCheck b4524 = true), Bool.true_or]

private theorem pass4524 : (mixedCheck b4524 || distinguishes numericPairs b4524 || distinguishes (singletonReturnSignature [32]) b4524) = true := by
  rw [baseline4524, Bool.true_or]

def b4525 : Bucket := ([3725, 387, 1335], [[9, 7, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4525 : b4525.2.all (fun w => decide (numericShortKey w = b4525.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4525 : (mixedCheck b4525 || distinguishes numericPairs b4525) = true := by
  rw [show mixedCheck b4525 = true from (numericMixedCheck_eq b4525).symm.trans (by decide +kernel : numericMixedCheck b4525 = true), Bool.true_or]

private theorem pass4525 : (mixedCheck b4525 || distinguishes numericPairs b4525 || distinguishes (singletonReturnSignature [32]) b4525) = true := by
  rw [baseline4525, Bool.true_or]

def b4526 : Bucket := ([3726, 332, 1067], [[7, 7, 6, 6, 5, 3, 2, 1]])

private theorem hs4526 : b4526.2.all (fun w => decide (numericShortKey w = b4526.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4526 : (mixedCheck b4526 || distinguishes numericPairs b4526) = true := by
  rw [show mixedCheck b4526 = true from (numericMixedCheck_eq b4526).symm.trans (by decide +kernel : numericMixedCheck b4526 = true), Bool.true_or]

private theorem pass4526 : (mixedCheck b4526 || distinguishes numericPairs b4526 || distinguishes (singletonReturnSignature [32]) b4526) = true := by
  rw [baseline4526, Bool.true_or]

def b4527 : Bucket := ([3726, 343, 1119], [[6, 6, 6, 6, 4, 3, 2, 2, 1, 1]])

private theorem hs4527 : b4527.2.all (fun w => decide (numericShortKey w = b4527.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4527 : (mixedCheck b4527 || distinguishes numericPairs b4527) = true := by
  rw [show mixedCheck b4527 = true from (numericMixedCheck_eq b4527).symm.trans (by decide +kernel : numericMixedCheck b4527 = true), Bool.true_or]

private theorem pass4527 : (mixedCheck b4527 || distinguishes numericPairs b4527 || distinguishes (singletonReturnSignature [32]) b4527) = true := by
  rw [baseline4527, Bool.true_or]

def b4528 : Bucket := ([3728, 382, 1328], [[7, 7, 6, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4528 : b4528.2.all (fun w => decide (numericShortKey w = b4528.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4528 : (mixedCheck b4528 || distinguishes numericPairs b4528) = true := by
  rw [show mixedCheck b4528 = true from (numericMixedCheck_eq b4528).symm.trans (by decide +kernel : numericMixedCheck b4528 = true), Bool.true_or]

private theorem pass4528 : (mixedCheck b4528 || distinguishes numericPairs b4528 || distinguishes (singletonReturnSignature [32]) b4528) = true := by
  rw [baseline4528, Bool.true_or]

def b4529 : Bucket := ([3730, 336, 1109], [[8, 5, 4, 4, 4, 4, 4, 2, 2]])

private theorem hs4529 : b4529.2.all (fun w => decide (numericShortKey w = b4529.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4529 : (mixedCheck b4529 || distinguishes numericPairs b4529) = true := by
  rw [show mixedCheck b4529 = true from (numericMixedCheck_eq b4529).symm.trans (by decide +kernel : numericMixedCheck b4529 = true), Bool.true_or]

private theorem pass4529 : (mixedCheck b4529 || distinguishes numericPairs b4529 || distinguishes (singletonReturnSignature [32]) b4529) = true := by
  rw [baseline4529, Bool.true_or]

def b4530 : Bucket := ([3730, 377, 1316], [[8, 4, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4530 : b4530.2.all (fun w => decide (numericShortKey w = b4530.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4530 : (mixedCheck b4530 || distinguishes numericPairs b4530) = true := by
  rw [show mixedCheck b4530 = true from (numericMixedCheck_eq b4530).symm.trans (by decide +kernel : numericMixedCheck b4530 = true), Bool.true_or]

private theorem pass4530 : (mixedCheck b4530 || distinguishes numericPairs b4530 || distinguishes (singletonReturnSignature [32]) b4530) = true := by
  rw [baseline4530, Bool.true_or]

def b4531 : Bucket := ([3731, 345, 1134], [[6, 6, 6, 4, 4, 4, 2, 2, 2, 1]])

private theorem hs4531 : b4531.2.all (fun w => decide (numericShortKey w = b4531.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4531 : (mixedCheck b4531 || distinguishes numericPairs b4531) = true := by
  rw [show mixedCheck b4531 = true from (numericMixedCheck_eq b4531).symm.trans (by decide +kernel : numericMixedCheck b4531 = true), Bool.true_or]

private theorem pass4531 : (mixedCheck b4531 || distinguishes numericPairs b4531 || distinguishes (singletonReturnSignature [32]) b4531) = true := by
  rw [baseline4531, Bool.true_or]

def b4532 : Bucket := ([3731, 352, 1148], [[6, 6, 5, 5, 3, 2, 2, 2, 2, 2, 2]])

private theorem hs4532 : b4532.2.all (fun w => decide (numericShortKey w = b4532.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4532 : (mixedCheck b4532 || distinguishes numericPairs b4532) = true := by
  rw [show mixedCheck b4532 = true from (numericMixedCheck_eq b4532).symm.trans (by decide +kernel : numericMixedCheck b4532 = true), Bool.true_or]

private theorem pass4532 : (mixedCheck b4532 || distinguishes numericPairs b4532 || distinguishes (singletonReturnSignature [32]) b4532) = true := by
  rw [baseline4532, Bool.true_or]

def b4533 : Bucket := ([3731, 353, 1206], [[6, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs4533 : b4533.2.all (fun w => decide (numericShortKey w = b4533.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4533 : (mixedCheck b4533 || distinguishes numericPairs b4533) = true := by
  rw [show mixedCheck b4533 = true from (numericMixedCheck_eq b4533).symm.trans (by decide +kernel : numericMixedCheck b4533 = true), Bool.true_or]

private theorem pass4533 : (mixedCheck b4533 || distinguishes numericPairs b4533 || distinguishes (singletonReturnSignature [32]) b4533) = true := by
  rw [baseline4533, Bool.true_or]

def b4534 : Bucket := ([3731, 396, 1444], [[11, 5, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4534 : b4534.2.all (fun w => decide (numericShortKey w = b4534.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4534 : (mixedCheck b4534 || distinguishes numericPairs b4534) = true := by
  rw [show mixedCheck b4534 = true from (numericMixedCheck_eq b4534).symm.trans (by decide +kernel : numericMixedCheck b4534 = true), Bool.true_or]

private theorem pass4534 : (mixedCheck b4534 || distinguishes numericPairs b4534 || distinguishes (singletonReturnSignature [32]) b4534) = true := by
  rw [baseline4534, Bool.true_or]

def b4535 : Bucket := ([3732, 336, 1080], [[7, 7, 7, 6, 4, 3, 2, 1]])

private theorem hs4535 : b4535.2.all (fun w => decide (numericShortKey w = b4535.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4535 : (mixedCheck b4535 || distinguishes numericPairs b4535) = true := by
  rw [show mixedCheck b4535 = true from (numericMixedCheck_eq b4535).symm.trans (by decide +kernel : numericMixedCheck b4535 = true), Bool.true_or]

private theorem pass4535 : (mixedCheck b4535 || distinguishes numericPairs b4535 || distinguishes (singletonReturnSignature [32]) b4535) = true := by
  rw [baseline4535, Bool.true_or]

def b4536 : Bucket := ([3732, 337, 1087], [[7, 7, 7, 7, 3, 2, 2, 1, 1]])

private theorem hs4536 : b4536.2.all (fun w => decide (numericShortKey w = b4536.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4536 : (mixedCheck b4536 || distinguishes numericPairs b4536) = true := by
  rw [show mixedCheck b4536 = true from (numericMixedCheck_eq b4536).symm.trans (by decide +kernel : numericMixedCheck b4536 = true), Bool.true_or]

private theorem pass4536 : (mixedCheck b4536 || distinguishes numericPairs b4536 || distinguishes (singletonReturnSignature [32]) b4536) = true := by
  rw [baseline4536, Bool.true_or]

def b4537 : Bucket := ([3732, 350, 1160], [[6, 6, 6, 6, 4, 2, 2, 2, 1, 1, 1]])

private theorem hs4537 : b4537.2.all (fun w => decide (numericShortKey w = b4537.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4537 : (mixedCheck b4537 || distinguishes numericPairs b4537) = true := by
  rw [show mixedCheck b4537 = true from (numericMixedCheck_eq b4537).symm.trans (by decide +kernel : numericMixedCheck b4537 = true), Bool.true_or]

private theorem pass4537 : (mixedCheck b4537 || distinguishes numericPairs b4537 || distinguishes (singletonReturnSignature [32]) b4537) = true := by
  rw [baseline4537, Bool.true_or]

def b4538 : Bucket := ([3733, 361, 1251], [[10, 4, 4, 3, 3, 3, 3, 3, 2, 2], [10, 10, 8, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs4538 : b4538.2.all (fun w => decide (numericShortKey w = b4538.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4538 : (mixedCheck b4538 || distinguishes numericPairs b4538) = true := by
  rw [show mixedCheck b4538 = true from (numericMixedCheck_eq b4538).symm.trans (by decide +kernel : numericMixedCheck b4538 = true), Bool.true_or]

private theorem pass4538 : (mixedCheck b4538 || distinguishes numericPairs b4538 || distinguishes (singletonReturnSignature [32]) b4538) = true := by
  rw [baseline4538, Bool.true_or]

def b4539 : Bucket := ([3734, 368, 1236], [[8, 7, 6, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs4539 : b4539.2.all (fun w => decide (numericShortKey w = b4539.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4539 : (mixedCheck b4539 || distinguishes numericPairs b4539) = true := by
  rw [show mixedCheck b4539 = true from (numericMixedCheck_eq b4539).symm.trans (by decide +kernel : numericMixedCheck b4539 = true), Bool.true_or]

private theorem pass4539 : (mixedCheck b4539 || distinguishes numericPairs b4539 || distinguishes (singletonReturnSignature [32]) b4539) = true := by
  rw [baseline4539, Bool.true_or]

def b4540 : Bucket := ([3735, 377, 1325], [[8, 4, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4540 : b4540.2.all (fun w => decide (numericShortKey w = b4540.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4540 : (mixedCheck b4540 || distinguishes numericPairs b4540) = true := by
  rw [show mixedCheck b4540 = true from (numericMixedCheck_eq b4540).symm.trans (by decide +kernel : numericMixedCheck b4540 = true), Bool.true_or]

private theorem pass4540 : (mixedCheck b4540 || distinguishes numericPairs b4540 || distinguishes (singletonReturnSignature [32]) b4540) = true := by
  rw [baseline4540, Bool.true_or]

def b4541 : Bucket := ([3736, 349, 1143], [[6, 6, 6, 4, 4, 3, 2, 2, 2, 2]])

private theorem hs4541 : b4541.2.all (fun w => decide (numericShortKey w = b4541.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4541 : (mixedCheck b4541 || distinguishes numericPairs b4541) = true := by
  rw [show mixedCheck b4541 = true from (numericMixedCheck_eq b4541).symm.trans (by decide +kernel : numericMixedCheck b4541 = true), Bool.true_or]

private theorem pass4541 : (mixedCheck b4541 || distinguishes numericPairs b4541 || distinguishes (singletonReturnSignature [32]) b4541) = true := by
  rw [baseline4541, Bool.true_or]

def b4542 : Bucket := ([3736, 368, 1294], [[9, 9, 7, 5, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4542 : b4542.2.all (fun w => decide (numericShortKey w = b4542.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4542 : (mixedCheck b4542 || distinguishes numericPairs b4542) = true := by
  rw [show mixedCheck b4542 = true from (numericMixedCheck_eq b4542).symm.trans (by decide +kernel : numericMixedCheck b4542 = true), Bool.true_or]

private theorem pass4542 : (mixedCheck b4542 || distinguishes numericPairs b4542 || distinguishes (singletonReturnSignature [32]) b4542) = true := by
  rw [baseline4542, Bool.true_or]

def b4543 : Bucket := ([3738, 329, 1082], [[8, 5, 5, 5, 5, 5, 2, 1, 1]])

private theorem hs4543 : b4543.2.all (fun w => decide (numericShortKey w = b4543.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4543 : (mixedCheck b4543 || distinguishes numericPairs b4543) = true := by
  rw [show mixedCheck b4543 = true from (numericMixedCheck_eq b4543).symm.trans (by decide +kernel : numericMixedCheck b4543 = true), Bool.true_or]

private theorem pass4543 : (mixedCheck b4543 || distinguishes numericPairs b4543 || distinguishes (singletonReturnSignature [32]) b4543) = true := by
  rw [baseline4543, Bool.true_or]

def b4544 : Bucket := ([3738, 338, 1102], [[6, 5, 4, 4, 4, 4, 3, 2, 2, 2, 1]])

private theorem hs4544 : b4544.2.all (fun w => decide (numericShortKey w = b4544.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4544 : (mixedCheck b4544 || distinguishes numericPairs b4544) = true := by
  rw [show mixedCheck b4544 = true from (numericMixedCheck_eq b4544).symm.trans (by decide +kernel : numericMixedCheck b4544 = true), Bool.true_or]

private theorem pass4544 : (mixedCheck b4544 || distinguishes numericPairs b4544 || distinguishes (singletonReturnSignature [32]) b4544) = true := by
  rw [baseline4544, Bool.true_or]

def b4545 : Bucket := ([3738, 350, 1190], [[7, 4, 4, 4, 4, 4, 2, 2, 2, 2, 1, 1]])

private theorem hs4545 : b4545.2.all (fun w => decide (numericShortKey w = b4545.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4545 : (mixedCheck b4545 || distinguishes numericPairs b4545) = true := by
  rw [show mixedCheck b4545 = true from (numericMixedCheck_eq b4545).symm.trans (by decide +kernel : numericMixedCheck b4545 = true), Bool.true_or]

private theorem pass4545 : (mixedCheck b4545 || distinguishes numericPairs b4545 || distinguishes (singletonReturnSignature [32]) b4545) = true := by
  rw [baseline4545, Bool.true_or]

def b4546 : Bucket := ([3738, 354, 1182], [[6, 6, 6, 6, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs4546 : b4546.2.all (fun w => decide (numericShortKey w = b4546.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4546 : (mixedCheck b4546 || distinguishes numericPairs b4546) = true := by
  rw [show mixedCheck b4546 = true from (numericMixedCheck_eq b4546).symm.trans (by decide +kernel : numericMixedCheck b4546 = true), Bool.true_or]

private theorem pass4546 : (mixedCheck b4546 || distinguishes numericPairs b4546 || distinguishes (singletonReturnSignature [32]) b4546) = true := by
  rw [baseline4546, Bool.true_or]

def b4547 : Bucket := ([3738, 390, 1402], [[11, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4547 : b4547.2.all (fun w => decide (numericShortKey w = b4547.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4547 : (mixedCheck b4547 || distinguishes numericPairs b4547) = true := by
  rw [show mixedCheck b4547 = true from (numericMixedCheck_eq b4547).symm.trans (by decide +kernel : numericMixedCheck b4547 = true), Bool.true_or]

private theorem pass4547 : (mixedCheck b4547 || distinguishes numericPairs b4547 || distinguishes (singletonReturnSignature [32]) b4547) = true := by
  rw [baseline4547, Bool.true_or]

def b4548 : Bucket := ([3739, 376, 1330], [[8, 4, 4, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4548 : b4548.2.all (fun w => decide (numericShortKey w = b4548.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4548 : (mixedCheck b4548 || distinguishes numericPairs b4548) = true := by
  rw [show mixedCheck b4548 = true from (numericMixedCheck_eq b4548).symm.trans (by decide +kernel : numericMixedCheck b4548 = true), Bool.true_or]

private theorem pass4548 : (mixedCheck b4548 || distinguishes numericPairs b4548 || distinguishes (singletonReturnSignature [32]) b4548) = true := by
  rw [baseline4548, Bool.true_or]

def b4549 : Bucket := ([3739, 401, 1515], [[12, 7, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs4549 : b4549.2.all (fun w => decide (numericShortKey w = b4549.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4549 : (mixedCheck b4549 || distinguishes numericPairs b4549) = true := by
  rw [show mixedCheck b4549 = true from (numericMixedCheck_eq b4549).symm.trans (by decide +kernel : numericMixedCheck b4549 = true), Bool.true_or]

private theorem pass4549 : (mixedCheck b4549 || distinguishes numericPairs b4549 || distinguishes (singletonReturnSignature [32]) b4549) = true := by
  rw [baseline4549, Bool.true_or]

def b4550 : Bucket := ([3740, 348, 1134], [[6, 5, 5, 4, 3, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs4550 : b4550.2.all (fun w => decide (numericShortKey w = b4550.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4550 : (mixedCheck b4550 || distinguishes numericPairs b4550) = true := by
  rw [show mixedCheck b4550 = true from (numericMixedCheck_eq b4550).symm.trans (by decide +kernel : numericMixedCheck b4550 = true), Bool.true_or]

private theorem pass4550 : (mixedCheck b4550 || distinguishes numericPairs b4550 || distinguishes (singletonReturnSignature [32]) b4550) = true := by
  rw [baseline4550, Bool.true_or]

def b4551 : Bucket := ([3740, 363, 1272], [[7, 4, 4, 4, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs4551 : b4551.2.all (fun w => decide (numericShortKey w = b4551.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4551 : (mixedCheck b4551 || distinguishes numericPairs b4551) = true := by
  rw [show mixedCheck b4551 = true from (numericMixedCheck_eq b4551).symm.trans (by decide +kernel : numericMixedCheck b4551 = true), Bool.true_or]

private theorem pass4551 : (mixedCheck b4551 || distinguishes numericPairs b4551 || distinguishes (singletonReturnSignature [32]) b4551) = true := by
  rw [baseline4551, Bool.true_or]

def b4552 : Bucket := ([3740, 365, 1286], [[8, 4, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4552 : b4552.2.all (fun w => decide (numericShortKey w = b4552.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4552 : (mixedCheck b4552 || distinguishes numericPairs b4552) = true := by
  rw [show mixedCheck b4552 = true from (numericMixedCheck_eq b4552).symm.trans (by decide +kernel : numericMixedCheck b4552 = true), Bool.true_or]

private theorem pass4552 : (mixedCheck b4552 || distinguishes numericPairs b4552 || distinguishes (singletonReturnSignature [32]) b4552) = true := by
  rw [baseline4552, Bool.true_or]

def b4553 : Bucket := ([3740, 368, 1274], [[7, 4, 4, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4553 : b4553.2.all (fun w => decide (numericShortKey w = b4553.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4553 : (mixedCheck b4553 || distinguishes numericPairs b4553) = true := by
  rw [show mixedCheck b4553 = true from (numericMixedCheck_eq b4553).symm.trans (by decide +kernel : numericMixedCheck b4553 = true), Bool.true_or]

private theorem pass4553 : (mixedCheck b4553 || distinguishes numericPairs b4553 || distinguishes (singletonReturnSignature [32]) b4553) = true := by
  rw [baseline4553, Bool.true_or]

def b4554 : Bucket := ([3740, 378, 1274], [[7, 6, 6, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4554 : b4554.2.all (fun w => decide (numericShortKey w = b4554.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4554 : (mixedCheck b4554 || distinguishes numericPairs b4554) = true := by
  rw [show mixedCheck b4554 = true from (numericMixedCheck_eq b4554).symm.trans (by decide +kernel : numericMixedCheck b4554 = true), Bool.true_or]

private theorem pass4554 : (mixedCheck b4554 || distinguishes numericPairs b4554 || distinguishes (singletonReturnSignature [32]) b4554) = true := by
  rw [baseline4554, Bool.true_or]

def b4555 : Bucket := ([3740, 389, 1366], [[9, 7, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4555 : b4555.2.all (fun w => decide (numericShortKey w = b4555.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4555 : (mixedCheck b4555 || distinguishes numericPairs b4555) = true := by
  rw [show mixedCheck b4555 = true from (numericMixedCheck_eq b4555).symm.trans (by decide +kernel : numericMixedCheck b4555 = true), Bool.true_or]

private theorem pass4555 : (mixedCheck b4555 || distinguishes numericPairs b4555 || distinguishes (singletonReturnSignature [32]) b4555) = true := by
  rw [baseline4555, Bool.true_or]

def b4556 : Bucket := ([3741, 365, 1280], [[6, 6, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs4556 : b4556.2.all (fun w => decide (numericShortKey w = b4556.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4556 : (mixedCheck b4556 || distinguishes numericPairs b4556) = true := by
  rw [show mixedCheck b4556 = true from (numericMixedCheck_eq b4556).symm.trans (by decide +kernel : numericMixedCheck b4556 = true), Bool.true_or]

private theorem pass4556 : (mixedCheck b4556 || distinguishes numericPairs b4556 || distinguishes (singletonReturnSignature [32]) b4556) = true := by
  rw [baseline4556, Bool.true_or]

def b4557 : Bucket := ([3741, 370, 1251], [[6, 6, 6, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4557 : b4557.2.all (fun w => decide (numericShortKey w = b4557.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4557 : (mixedCheck b4557 || distinguishes numericPairs b4557) = true := by
  rw [show mixedCheck b4557 = true from (numericMixedCheck_eq b4557).symm.trans (by decide +kernel : numericMixedCheck b4557 = true), Bool.true_or]

private theorem pass4557 : (mixedCheck b4557 || distinguishes numericPairs b4557 || distinguishes (singletonReturnSignature [32]) b4557) = true := by
  rw [baseline4557, Bool.true_or]

def b4558 : Bucket := ([3741, 373, 1284], [[8, 5, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4558 : b4558.2.all (fun w => decide (numericShortKey w = b4558.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4558 : (mixedCheck b4558 || distinguishes numericPairs b4558) = true := by
  rw [show mixedCheck b4558 = true from (numericMixedCheck_eq b4558).symm.trans (by decide +kernel : numericMixedCheck b4558 = true), Bool.true_or]

private theorem pass4558 : (mixedCheck b4558 || distinguishes numericPairs b4558 || distinguishes (singletonReturnSignature [32]) b4558) = true := by
  rw [baseline4558, Bool.true_or]

def b4559 : Bucket := ([3742, 347, 1161], [[6, 6, 6, 4, 4, 4, 3, 1, 1, 1, 1]])

private theorem hs4559 : b4559.2.all (fun w => decide (numericShortKey w = b4559.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4559 : (mixedCheck b4559 || distinguishes numericPairs b4559) = true := by
  rw [show mixedCheck b4559 = true from (numericMixedCheck_eq b4559).symm.trans (by decide +kernel : numericMixedCheck b4559 = true), Bool.true_or]

private theorem pass4559 : (mixedCheck b4559 || distinguishes numericPairs b4559 || distinguishes (singletonReturnSignature [32]) b4559) = true := by
  rw [baseline4559, Bool.true_or]

def b4560 : Bucket := ([3743, 332, 1069], [[7, 7, 6, 5, 5, 4, 2, 1]])

private theorem hs4560 : b4560.2.all (fun w => decide (numericShortKey w = b4560.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4560 : (mixedCheck b4560 || distinguishes numericPairs b4560) = true := by
  rw [show mixedCheck b4560 = true from (numericMixedCheck_eq b4560).symm.trans (by decide +kernel : numericMixedCheck b4560 = true), Bool.true_or]

private theorem pass4560 : (mixedCheck b4560 || distinguishes numericPairs b4560 || distinguishes (singletonReturnSignature [32]) b4560) = true := by
  rw [baseline4560, Bool.true_or]

def b4561 : Bucket := ([3743, 372, 1312], [[7, 5, 5, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs4561 : b4561.2.all (fun w => decide (numericShortKey w = b4561.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4561 : (mixedCheck b4561 || distinguishes numericPairs b4561) = true := by
  rw [show mixedCheck b4561 = true from (numericMixedCheck_eq b4561).symm.trans (by decide +kernel : numericMixedCheck b4561 = true), Bool.true_or]

private theorem pass4561 : (mixedCheck b4561 || distinguishes numericPairs b4561 || distinguishes (singletonReturnSignature [32]) b4561) = true := by
  rw [baseline4561, Bool.true_or]

def b4562 : Bucket := ([3743, 391, 1347], [[10, 8, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4562 : b4562.2.all (fun w => decide (numericShortKey w = b4562.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4562 : (mixedCheck b4562 || distinguishes numericPairs b4562) = true := by
  rw [show mixedCheck b4562 = true from (numericMixedCheck_eq b4562).symm.trans (by decide +kernel : numericMixedCheck b4562 = true), Bool.true_or]

private theorem pass4562 : (mixedCheck b4562 || distinguishes numericPairs b4562 || distinguishes (singletonReturnSignature [32]) b4562) = true := by
  rw [baseline4562, Bool.true_or]

def b4563 : Bucket := ([3744, 369, 1265], [[7, 7, 7, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4563 : b4563.2.all (fun w => decide (numericShortKey w = b4563.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4563 : (mixedCheck b4563 || distinguishes numericPairs b4563) = true := by
  rw [show mixedCheck b4563 = true from (numericMixedCheck_eq b4563).symm.trans (by decide +kernel : numericMixedCheck b4563 = true), Bool.true_or]

private theorem pass4563 : (mixedCheck b4563 || distinguishes numericPairs b4563 || distinguishes (singletonReturnSignature [32]) b4563) = true := by
  rw [baseline4563, Bool.true_or]

def b4564 : Bucket := ([3744, 382, 1376], [[11, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs4564 : b4564.2.all (fun w => decide (numericShortKey w = b4564.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4564 : (mixedCheck b4564 || distinguishes numericPairs b4564) = true := by
  rw [show mixedCheck b4564 = true from (numericMixedCheck_eq b4564).symm.trans (by decide +kernel : numericMixedCheck b4564 = true), Bool.true_or]

private theorem pass4564 : (mixedCheck b4564 || distinguishes numericPairs b4564 || distinguishes (singletonReturnSignature [32]) b4564) = true := by
  rw [baseline4564, Bool.true_or]

def b4565 : Bucket := ([3745, 343, 1143], [[8, 8, 8, 6, 3, 1, 1, 1, 1]])

private theorem hs4565 : b4565.2.all (fun w => decide (numericShortKey w = b4565.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4565 : (mixedCheck b4565 || distinguishes numericPairs b4565) = true := by
  rw [show mixedCheck b4565 = true from (numericMixedCheck_eq b4565).symm.trans (by decide +kernel : numericMixedCheck b4565 = true), Bool.true_or]

private theorem pass4565 : (mixedCheck b4565 || distinguishes numericPairs b4565 || distinguishes (singletonReturnSignature [32]) b4565) = true := by
  rw [baseline4565, Bool.true_or]

def b4566 : Bucket := ([3745, 354, 1202], [[6, 4, 4, 4, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs4566 : b4566.2.all (fun w => decide (numericShortKey w = b4566.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4566 : (mixedCheck b4566 || distinguishes numericPairs b4566) = true := by
  rw [show mixedCheck b4566 = true from (numericMixedCheck_eq b4566).symm.trans (by decide +kernel : numericMixedCheck b4566 = true), Bool.true_or]

private theorem pass4566 : (mixedCheck b4566 || distinguishes numericPairs b4566 || distinguishes (singletonReturnSignature [32]) b4566) = true := by
  rw [baseline4566, Bool.true_or]

def b4567 : Bucket := ([3745, 367, 1277], [[10, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs4567 : b4567.2.all (fun w => decide (numericShortKey w = b4567.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4567 : (mixedCheck b4567 || distinguishes numericPairs b4567) = true := by
  rw [show mixedCheck b4567 = true from (numericMixedCheck_eq b4567).symm.trans (by decide +kernel : numericMixedCheck b4567 = true), Bool.true_or]

private theorem pass4567 : (mixedCheck b4567 || distinguishes numericPairs b4567 || distinguishes (singletonReturnSignature [32]) b4567) = true := by
  rw [baseline4567, Bool.true_or]

def b4568 : Bucket := ([3746, 341, 1116], [[7, 7, 7, 7, 3, 2, 1, 1, 1, 1]])

private theorem hs4568 : b4568.2.all (fun w => decide (numericShortKey w = b4568.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4568 : (mixedCheck b4568 || distinguishes numericPairs b4568) = true := by
  rw [show mixedCheck b4568 = true from (numericMixedCheck_eq b4568).symm.trans (by decide +kernel : numericMixedCheck b4568 = true), Bool.true_or]

private theorem pass4568 : (mixedCheck b4568 || distinguishes numericPairs b4568 || distinguishes (singletonReturnSignature [32]) b4568) = true := by
  rw [baseline4568, Bool.true_or]

def b4569 : Bucket := ([3746, 349, 1163], [[6, 6, 6, 5, 5, 2, 2, 2, 1, 1, 1]])

private theorem hs4569 : b4569.2.all (fun w => decide (numericShortKey w = b4569.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4569 : (mixedCheck b4569 || distinguishes numericPairs b4569) = true := by
  rw [show mixedCheck b4569 = true from (numericMixedCheck_eq b4569).symm.trans (by decide +kernel : numericMixedCheck b4569 = true), Bool.true_or]

private theorem pass4569 : (mixedCheck b4569 || distinguishes numericPairs b4569 || distinguishes (singletonReturnSignature [32]) b4569) = true := by
  rw [baseline4569, Bool.true_or]

def b4570 : Bucket := ([3746, 353, 1199], [[6, 4, 4, 4, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs4570 : b4570.2.all (fun w => decide (numericShortKey w = b4570.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4570 : (mixedCheck b4570 || distinguishes numericPairs b4570) = true := by
  rw [show mixedCheck b4570 = true from (numericMixedCheck_eq b4570).symm.trans (by decide +kernel : numericMixedCheck b4570 = true), Bool.true_or]

private theorem pass4570 : (mixedCheck b4570 || distinguishes numericPairs b4570 || distinguishes (singletonReturnSignature [32]) b4570) = true := by
  rw [baseline4570, Bool.true_or]

def b4571 : Bucket := ([3746, 395, 1390], [[12, 9, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4571 : b4571.2.all (fun w => decide (numericShortKey w = b4571.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4571 : (mixedCheck b4571 || distinguishes numericPairs b4571) = true := by
  rw [show mixedCheck b4571 = true from (numericMixedCheck_eq b4571).symm.trans (by decide +kernel : numericMixedCheck b4571 = true), Bool.true_or]

private theorem pass4571 : (mixedCheck b4571 || distinguishes numericPairs b4571 || distinguishes (singletonReturnSignature [32]) b4571) = true := by
  rw [baseline4571, Bool.true_or]

def b4572 : Bucket := ([3747, 369, 1240], [[8, 7, 7, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs4572 : b4572.2.all (fun w => decide (numericShortKey w = b4572.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4572 : (mixedCheck b4572 || distinguishes numericPairs b4572) = true := by
  rw [show mixedCheck b4572 = true from (numericMixedCheck_eq b4572).symm.trans (by decide +kernel : numericMixedCheck b4572 = true), Bool.true_or]

private theorem pass4572 : (mixedCheck b4572 || distinguishes numericPairs b4572 || distinguishes (singletonReturnSignature [32]) b4572) = true := by
  rw [baseline4572, Bool.true_or]

def b4573 : Bucket := ([3747, 370, 1245], [[6, 6, 6, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4573 : b4573.2.all (fun w => decide (numericShortKey w = b4573.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4573 : (mixedCheck b4573 || distinguishes numericPairs b4573) = true := by
  rw [show mixedCheck b4573 = true from (numericMixedCheck_eq b4573).symm.trans (by decide +kernel : numericMixedCheck b4573 = true), Bool.true_or]

private theorem pass4573 : (mixedCheck b4573 || distinguishes numericPairs b4573 || distinguishes (singletonReturnSignature [32]) b4573) = true := by
  rw [baseline4573, Bool.true_or]

def b4574 : Bucket := ([3747, 394, 1397], [[11, 6, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4574 : b4574.2.all (fun w => decide (numericShortKey w = b4574.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4574 : (mixedCheck b4574 || distinguishes numericPairs b4574) = true := by
  rw [show mixedCheck b4574 = true from (numericMixedCheck_eq b4574).symm.trans (by decide +kernel : numericMixedCheck b4574 = true), Bool.true_or]

private theorem pass4574 : (mixedCheck b4574 || distinguishes numericPairs b4574 || distinguishes (singletonReturnSignature [32]) b4574) = true := by
  rw [baseline4574, Bool.true_or]

def b4575 : Bucket := ([3748, 385, 1390], [[10, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4575 : b4575.2.all (fun w => decide (numericShortKey w = b4575.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4575 : (mixedCheck b4575 || distinguishes numericPairs b4575) = true := by
  rw [show mixedCheck b4575 = true from (numericMixedCheck_eq b4575).symm.trans (by decide +kernel : numericMixedCheck b4575 = true), Bool.true_or]

private theorem pass4575 : (mixedCheck b4575 || distinguishes numericPairs b4575 || distinguishes (singletonReturnSignature [32]) b4575) = true := by
  rw [baseline4575, Bool.true_or]

def b4576 : Bucket := ([3748, 395, 1411], [[11, 9, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4576 : b4576.2.all (fun w => decide (numericShortKey w = b4576.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4576 : (mixedCheck b4576 || distinguishes numericPairs b4576) = true := by
  rw [show mixedCheck b4576 = true from (numericMixedCheck_eq b4576).symm.trans (by decide +kernel : numericMixedCheck b4576 = true), Bool.true_or]

private theorem pass4576 : (mixedCheck b4576 || distinguishes numericPairs b4576 || distinguishes (singletonReturnSignature [32]) b4576) = true := by
  rw [baseline4576, Bool.true_or]

def b4577 : Bucket := ([3749, 352, 1196], [[6, 4, 4, 4, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs4577 : b4577.2.all (fun w => decide (numericShortKey w = b4577.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4577 : (mixedCheck b4577 || distinguishes numericPairs b4577) = true := by
  rw [show mixedCheck b4577 = true from (numericMixedCheck_eq b4577).symm.trans (by decide +kernel : numericMixedCheck b4577 = true), Bool.true_or]

private theorem pass4577 : (mixedCheck b4577 || distinguishes numericPairs b4577 || distinguishes (singletonReturnSignature [32]) b4577) = true := by
  rw [baseline4577, Bool.true_or]

def b4578 : Bucket := ([3749, 360, 1261], [[7, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs4578 : b4578.2.all (fun w => decide (numericShortKey w = b4578.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4578 : (mixedCheck b4578 || distinguishes numericPairs b4578) = true := by
  rw [show mixedCheck b4578 = true from (numericMixedCheck_eq b4578).symm.trans (by decide +kernel : numericMixedCheck b4578 = true), Bool.true_or]

private theorem pass4578 : (mixedCheck b4578 || distinguishes numericPairs b4578 || distinguishes (singletonReturnSignature [32]) b4578) = true := by
  rw [baseline4578, Bool.true_or]

def b4579 : Bucket := ([3749, 365, 1231], [[8, 7, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs4579 : b4579.2.all (fun w => decide (numericShortKey w = b4579.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4579 : (mixedCheck b4579 || distinguishes numericPairs b4579) = true := by
  rw [show mixedCheck b4579 = true from (numericMixedCheck_eq b4579).symm.trans (by decide +kernel : numericMixedCheck b4579 = true), Bool.true_or]

private theorem pass4579 : (mixedCheck b4579 || distinguishes numericPairs b4579 || distinguishes (singletonReturnSignature [32]) b4579) = true := by
  rw [baseline4579, Bool.true_or]

def b4580 : Bucket := ([3749, 366, 1250], [[6, 6, 6, 5, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs4580 : b4580.2.all (fun w => decide (numericShortKey w = b4580.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4580 : (mixedCheck b4580 || distinguishes numericPairs b4580) = true := by
  rw [show mixedCheck b4580 = true from (numericMixedCheck_eq b4580).symm.trans (by decide +kernel : numericMixedCheck b4580 = true), Bool.true_or]

private theorem pass4580 : (mixedCheck b4580 || distinguishes numericPairs b4580 || distinguishes (singletonReturnSignature [32]) b4580) = true := by
  rw [baseline4580, Bool.true_or]

def b4581 : Bucket := ([3749, 386, 1340], [[10, 6, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4581 : b4581.2.all (fun w => decide (numericShortKey w = b4581.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4581 : (mixedCheck b4581 || distinguishes numericPairs b4581) = true := by
  rw [show mixedCheck b4581 = true from (numericMixedCheck_eq b4581).symm.trans (by decide +kernel : numericMixedCheck b4581 = true), Bool.true_or]

private theorem pass4581 : (mixedCheck b4581 || distinguishes numericPairs b4581 || distinguishes (singletonReturnSignature [32]) b4581) = true := by
  rw [baseline4581, Bool.true_or]

def b4582 : Bucket := ([3750, 336, 1078], [[7, 7, 6, 6, 4, 3, 3, 1]])

private theorem hs4582 : b4582.2.all (fun w => decide (numericShortKey w = b4582.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4582 : (mixedCheck b4582 || distinguishes numericPairs b4582) = true := by
  rw [show mixedCheck b4582 = true from (numericMixedCheck_eq b4582).symm.trans (by decide +kernel : numericMixedCheck b4582 = true), Bool.true_or]

private theorem pass4582 : (mixedCheck b4582 || distinguishes numericPairs b4582 || distinguishes (singletonReturnSignature [32]) b4582) = true := by
  rw [baseline4582, Bool.true_or]

def b4583 : Bucket := ([3750, 353, 1184], [[6, 6, 6, 5, 5, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs4583 : b4583.2.all (fun w => decide (numericShortKey w = b4583.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4583 : (mixedCheck b4583 || distinguishes numericPairs b4583) = true := by
  rw [show mixedCheck b4583 = true from (numericMixedCheck_eq b4583).symm.trans (by decide +kernel : numericMixedCheck b4583 = true), Bool.true_or]

private theorem pass4583 : (mixedCheck b4583 || distinguishes numericPairs b4583 || distinguishes (singletonReturnSignature [32]) b4583) = true := by
  rw [baseline4583, Bool.true_or]

def b4584 : Bucket := ([3750, 369, 1284], [[7, 4, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4584 : b4584.2.all (fun w => decide (numericShortKey w = b4584.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4584 : (mixedCheck b4584 || distinguishes numericPairs b4584) = true := by
  rw [show mixedCheck b4584 = true from (numericMixedCheck_eq b4584).symm.trans (by decide +kernel : numericMixedCheck b4584 = true), Bool.true_or]

private theorem pass4584 : (mixedCheck b4584 || distinguishes numericPairs b4584 || distinguishes (singletonReturnSignature [32]) b4584) = true := by
  rw [baseline4584, Bool.true_or]

def b4585 : Bucket := ([3750, 389, 1344], [[9, 8, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4585 : b4585.2.all (fun w => decide (numericShortKey w = b4585.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4585 : (mixedCheck b4585 || distinguishes numericPairs b4585) = true := by
  rw [show mixedCheck b4585 = true from (numericMixedCheck_eq b4585).symm.trans (by decide +kernel : numericMixedCheck b4585 = true), Bool.true_or]

private theorem pass4585 : (mixedCheck b4585 || distinguishes numericPairs b4585 || distinguishes (singletonReturnSignature [32]) b4585) = true := by
  rw [baseline4585, Bool.true_or]

def b4586 : Bucket := ([3751, 358, 1225], [[6, 4, 4, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4586 : b4586.2.all (fun w => decide (numericShortKey w = b4586.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4586 : (mixedCheck b4586 || distinguishes numericPairs b4586) = true := by
  rw [show mixedCheck b4586 = true from (numericMixedCheck_eq b4586).symm.trans (by decide +kernel : numericMixedCheck b4586 = true), Bool.true_or]

private theorem pass4586 : (mixedCheck b4586 || distinguishes numericPairs b4586 || distinguishes (singletonReturnSignature [32]) b4586) = true := by
  rw [baseline4586, Bool.true_or]

def b4587 : Bucket := ([3752, 349, 1148], [[6, 5, 5, 5, 5, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs4587 : b4587.2.all (fun w => decide (numericShortKey w = b4587.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4587 : (mixedCheck b4587 || distinguishes numericPairs b4587) = true := by
  rw [show mixedCheck b4587 = true from (numericMixedCheck_eq b4587).symm.trans (by decide +kernel : numericMixedCheck b4587 = true), Bool.true_or]

private theorem pass4587 : (mixedCheck b4587 || distinguishes numericPairs b4587 || distinguishes (singletonReturnSignature [32]) b4587) = true := by
  rw [baseline4587, Bool.true_or]

def b4588 : Bucket := ([3752, 364, 1241], [[6, 4, 4, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4588 : b4588.2.all (fun w => decide (numericShortKey w = b4588.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4588 : (mixedCheck b4588 || distinguishes numericPairs b4588) = true := by
  rw [show mixedCheck b4588 = true from (numericMixedCheck_eq b4588).symm.trans (by decide +kernel : numericMixedCheck b4588 = true), Bool.true_or]

private theorem pass4588 : (mixedCheck b4588 || distinguishes numericPairs b4588 || distinguishes (singletonReturnSignature [32]) b4588) = true := by
  rw [baseline4588, Bool.true_or]

def b4589 : Bucket := ([3752, 369, 1248], [[6, 5, 5, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4589 : b4589.2.all (fun w => decide (numericShortKey w = b4589.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4589 : (mixedCheck b4589 || distinguishes numericPairs b4589) = true := by
  rw [show mixedCheck b4589 = true from (numericMixedCheck_eq b4589).symm.trans (by decide +kernel : numericMixedCheck b4589 = true), Bool.true_or]

private theorem pass4589 : (mixedCheck b4589 || distinguishes numericPairs b4589 || distinguishes (singletonReturnSignature [32]) b4589) = true := by
  rw [baseline4589, Bool.true_or]

def b4590 : Bucket := ([3752, 374, 1314], [[8, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4590 : b4590.2.all (fun w => decide (numericShortKey w = b4590.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4590 : (mixedCheck b4590 || distinguishes numericPairs b4590) = true := by
  rw [show mixedCheck b4590 = true from (numericMixedCheck_eq b4590).symm.trans (by decide +kernel : numericMixedCheck b4590 = true), Bool.true_or]

private theorem pass4590 : (mixedCheck b4590 || distinguishes numericPairs b4590 || distinguishes (singletonReturnSignature [32]) b4590) = true := by
  rw [baseline4590, Bool.true_or]

def b4591 : Bucket := ([3752, 374, 1340], [[9, 4, 4, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4591 : b4591.2.all (fun w => decide (numericShortKey w = b4591.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4591 : (mixedCheck b4591 || distinguishes numericPairs b4591) = true := by
  rw [show mixedCheck b4591 = true from (numericMixedCheck_eq b4591).symm.trans (by decide +kernel : numericMixedCheck b4591 = true), Bool.true_or]

private theorem pass4591 : (mixedCheck b4591 || distinguishes numericPairs b4591 || distinguishes (singletonReturnSignature [32]) b4591) = true := by
  rw [baseline4591, Bool.true_or]

def b4592 : Bucket := ([3753, 364, 1261], [[6, 5, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4592 : b4592.2.all (fun w => decide (numericShortKey w = b4592.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4592 : (mixedCheck b4592 || distinguishes numericPairs b4592) = true := by
  rw [show mixedCheck b4592 = true from (numericMixedCheck_eq b4592).symm.trans (by decide +kernel : numericMixedCheck b4592 = true), Bool.true_or]

private theorem pass4592 : (mixedCheck b4592 || distinguishes numericPairs b4592 || distinguishes (singletonReturnSignature [32]) b4592) = true := by
  rw [baseline4592, Bool.true_or]

def b4593 : Bucket := ([3754, 339, 1088], [[7, 7, 7, 5, 4, 3, 3, 1]])

private theorem hs4593 : b4593.2.all (fun w => decide (numericShortKey w = b4593.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4593 : (mixedCheck b4593 || distinguishes numericPairs b4593) = true := by
  rw [show mixedCheck b4593 = true from (numericMixedCheck_eq b4593).symm.trans (by decide +kernel : numericMixedCheck b4593 = true), Bool.true_or]

private theorem pass4593 : (mixedCheck b4593 || distinguishes numericPairs b4593 || distinguishes (singletonReturnSignature [32]) b4593) = true := by
  rw [baseline4593, Bool.true_or]

def b4594 : Bucket := ([3754, 383, 1300], [[8, 7, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4594 : b4594.2.all (fun w => decide (numericShortKey w = b4594.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4594 : (mixedCheck b4594 || distinguishes numericPairs b4594) = true := by
  rw [show mixedCheck b4594 = true from (numericMixedCheck_eq b4594).symm.trans (by decide +kernel : numericMixedCheck b4594 = true), Bool.true_or]

private theorem pass4594 : (mixedCheck b4594 || distinguishes numericPairs b4594 || distinguishes (singletonReturnSignature [32]) b4594) = true := by
  rw [baseline4594, Bool.true_or]

def b4595 : Bucket := ([3755, 346, 1186], [[8, 4, 4, 4, 3, 3, 3, 3, 3, 1, 1]])

private theorem hs4595 : b4595.2.all (fun w => decide (numericShortKey w = b4595.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4595 : (mixedCheck b4595 || distinguishes numericPairs b4595) = true := by
  rw [show mixedCheck b4595 = true from (numericMixedCheck_eq b4595).symm.trans (by decide +kernel : numericMixedCheck b4595 = true), Bool.true_or]

private theorem pass4595 : (mixedCheck b4595 || distinguishes numericPairs b4595 || distinguishes (singletonReturnSignature [32]) b4595) = true := by
  rw [baseline4595, Bool.true_or]

def b4596 : Bucket := ([3755, 364, 1250], [[6, 4, 4, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4596 : b4596.2.all (fun w => decide (numericShortKey w = b4596.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4596 : (mixedCheck b4596 || distinguishes numericPairs b4596) = true := by
  rw [show mixedCheck b4596 = true from (numericMixedCheck_eq b4596).symm.trans (by decide +kernel : numericMixedCheck b4596 = true), Bool.true_or]

private theorem pass4596 : (mixedCheck b4596 || distinguishes numericPairs b4596 || distinguishes (singletonReturnSignature [32]) b4596) = true := by
  rw [baseline4596, Bool.true_or]

def b4597 : Bucket := ([3755, 372, 1302], [[7, 4, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4597 : b4597.2.all (fun w => decide (numericShortKey w = b4597.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4597 : (mixedCheck b4597 || distinguishes numericPairs b4597) = true := by
  rw [show mixedCheck b4597 = true from (numericMixedCheck_eq b4597).symm.trans (by decide +kernel : numericMixedCheck b4597 = true), Bool.true_or]

private theorem pass4597 : (mixedCheck b4597 || distinguishes numericPairs b4597 || distinguishes (singletonReturnSignature [32]) b4597) = true := by
  rw [baseline4597, Bool.true_or]

def b4598 : Bucket := ([3755, 390, 1374], [[9, 8, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4598 : b4598.2.all (fun w => decide (numericShortKey w = b4598.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4598 : (mixedCheck b4598 || distinguishes numericPairs b4598) = true := by
  rw [show mixedCheck b4598 = true from (numericMixedCheck_eq b4598).symm.trans (by decide +kernel : numericMixedCheck b4598 = true), Bool.true_or]

private theorem pass4598 : (mixedCheck b4598 || distinguishes numericPairs b4598 || distinguishes (singletonReturnSignature [32]) b4598) = true := by
  rw [baseline4598, Bool.true_or]

def b4599 : Bucket := ([3756, 335, 1079], [[7, 7, 6, 5, 5, 3, 3, 1]])

private theorem hs4599 : b4599.2.all (fun w => decide (numericShortKey w = b4599.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4599 : (mixedCheck b4599 || distinguishes numericPairs b4599) = true := by
  rw [show mixedCheck b4599 = true from (numericMixedCheck_eq b4599).symm.trans (by decide +kernel : numericMixedCheck b4599 = true), Bool.true_or]

private theorem pass4599 : (mixedCheck b4599 || distinguishes numericPairs b4599 || distinguishes (singletonReturnSignature [32]) b4599) = true := by
  rw [baseline4599, Bool.true_or]

def b4600 : Bucket := ([3757, 369, 1298], [[6, 6, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4600 : b4600.2.all (fun w => decide (numericShortKey w = b4600.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4600 : (mixedCheck b4600 || distinguishes numericPairs b4600) = true := by
  rw [show mixedCheck b4600 = true from (numericMixedCheck_eq b4600).symm.trans (by decide +kernel : numericMixedCheck b4600 = true), Bool.true_or]

private theorem pass4600 : (mixedCheck b4600 || distinguishes numericPairs b4600 || distinguishes (singletonReturnSignature [32]) b4600) = true := by
  rw [baseline4600, Bool.true_or]

def b4601 : Bucket := ([3758, 353, 1205], [[7, 4, 4, 4, 3, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs4601 : b4601.2.all (fun w => decide (numericShortKey w = b4601.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4601 : (mixedCheck b4601 || distinguishes numericPairs b4601) = true := by
  rw [show mixedCheck b4601 = true from (numericMixedCheck_eq b4601).symm.trans (by decide +kernel : numericMixedCheck b4601 = true), Bool.true_or]

private theorem pass4601 : (mixedCheck b4601 || distinguishes numericPairs b4601 || distinguishes (singletonReturnSignature [32]) b4601) = true := by
  rw [baseline4601, Bool.true_or]

def b4602 : Bucket := ([3759, 337, 1101], [[7, 5, 5, 5, 4, 4, 3, 2, 2]])

private theorem hs4602 : b4602.2.all (fun w => decide (numericShortKey w = b4602.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4602 : (mixedCheck b4602 || distinguishes numericPairs b4602) = true := by
  rw [show mixedCheck b4602 = true from (numericMixedCheck_eq b4602).symm.trans (by decide +kernel : numericMixedCheck b4602 = true), Bool.true_or]

private theorem pass4602 : (mixedCheck b4602 || distinguishes numericPairs b4602 || distinguishes (singletonReturnSignature [32]) b4602) = true := by
  rw [baseline4602, Bool.true_or]

def b4603 : Bucket := ([3759, 349, 1154], [[8, 8, 4, 4, 4, 4, 3, 2], [8, 8, 7, 6, 2, 2, 2, 2]])

private theorem hs4603 : b4603.2.all (fun w => decide (numericShortKey w = b4603.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4603 : (mixedCheck b4603 || distinguishes numericPairs b4603) = true := by
  rw [show mixedCheck b4603 = true from (numericMixedCheck_eq b4603).symm.trans (by decide +kernel : numericMixedCheck b4603 = true), Bool.true_or]

private theorem pass4603 : (mixedCheck b4603 || distinguishes numericPairs b4603 || distinguishes (singletonReturnSignature [32]) b4603) = true := by
  rw [baseline4603, Bool.true_or]

def b4604 : Bucket := ([3759, 373, 1294], [[7, 6, 6, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs4604 : b4604.2.all (fun w => decide (numericShortKey w = b4604.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4604 : (mixedCheck b4604 || distinguishes numericPairs b4604) = true := by
  rw [show mixedCheck b4604 = true from (numericMixedCheck_eq b4604).symm.trans (by decide +kernel : numericMixedCheck b4604 = true), Bool.true_or]

private theorem pass4604 : (mixedCheck b4604 || distinguishes numericPairs b4604 || distinguishes (singletonReturnSignature [32]) b4604) = true := by
  rw [baseline4604, Bool.true_or]

def b4605 : Bucket := ([3759, 374, 1307], [[9, 7, 6, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4605 : b4605.2.all (fun w => decide (numericShortKey w = b4605.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4605 : (mixedCheck b4605 || distinguishes numericPairs b4605) = true := by
  rw [show mixedCheck b4605 = true from (numericMixedCheck_eq b4605).symm.trans (by decide +kernel : numericMixedCheck b4605 = true), Bool.true_or]

private theorem pass4605 : (mixedCheck b4605 || distinguishes numericPairs b4605 || distinguishes (singletonReturnSignature [32]) b4605) = true := by
  rw [baseline4605, Bool.true_or]

def b4606 : Bucket := ([3760, 383, 1394], [[9, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4606 : b4606.2.all (fun w => decide (numericShortKey w = b4606.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4606 : (mixedCheck b4606 || distinguishes numericPairs b4606) = true := by
  rw [show mixedCheck b4606 = true from (numericMixedCheck_eq b4606).symm.trans (by decide +kernel : numericMixedCheck b4606 = true), Bool.true_or]

private theorem pass4606 : (mixedCheck b4606 || distinguishes numericPairs b4606 || distinguishes (singletonReturnSignature [32]) b4606) = true := by
  rw [baseline4606, Bool.true_or]

def b4607 : Bucket := ([3760, 397, 1402], [[12, 8, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4607 : b4607.2.all (fun w => decide (numericShortKey w = b4607.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4607 : (mixedCheck b4607 || distinguishes numericPairs b4607) = true := by
  rw [show mixedCheck b4607 = true from (numericMixedCheck_eq b4607).symm.trans (by decide +kernel : numericMixedCheck b4607 = true), Bool.true_or]

private theorem pass4607 : (mixedCheck b4607 || distinguishes numericPairs b4607 || distinguishes (singletonReturnSignature [32]) b4607) = true := by
  rw [baseline4607, Bool.true_or]

def chunk35 : List Bucket := [b4480, b4481, b4482, b4483, b4484, b4485, b4486, b4487, b4488, b4489, b4490, b4491, b4492, b4493, b4494, b4495, b4496, b4497, b4498, b4499, b4500, b4501, b4502, b4503, b4504, b4505, b4506, b4507, b4508, b4509, b4510, b4511, b4512, b4513, b4514, b4515, b4516, b4517, b4518, b4519, b4520, b4521, b4522, b4523, b4524, b4525, b4526, b4527, b4528, b4529, b4530, b4531, b4532, b4533, b4534, b4535, b4536, b4537, b4538, b4539, b4540, b4541, b4542, b4543, b4544, b4545, b4546, b4547, b4548, b4549, b4550, b4551, b4552, b4553, b4554, b4555, b4556, b4557, b4558, b4559, b4560, b4561, b4562, b4563, b4564, b4565, b4566, b4567, b4568, b4569, b4570, b4571, b4572, b4573, b4574, b4575, b4576, b4577, b4578, b4579, b4580, b4581, b4582, b4583, b4584, b4585, b4586, b4587, b4588, b4589, b4590, b4591, b4592, b4593, b4594, b4595, b4596, b4597, b4598, b4599, b4600, b4601, b4602, b4603, b4604, b4605, b4606, b4607]

theorem chunk35_checks : chunk35.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnSignature [32]) g) = true := by
  simp only [chunk35, List.all_cons, List.all_nil, Bool.true_and, pass4480, pass4481, pass4482, pass4483, pass4484, pass4485, pass4486, pass4487, pass4488, pass4489, pass4490, pass4491, pass4492, pass4493, pass4494, pass4495, pass4496, pass4497, pass4498, pass4499, pass4500, pass4501, pass4502, pass4503, pass4504, pass4505, pass4506, pass4507, pass4508, pass4509, pass4510, pass4511, pass4512, pass4513, pass4514, pass4515, pass4516, pass4517, pass4518, pass4519, pass4520, pass4521, pass4522, pass4523, pass4524, pass4525, pass4526, pass4527, pass4528, pass4529, pass4530, pass4531, pass4532, pass4533, pass4534, pass4535, pass4536, pass4537, pass4538, pass4539, pass4540, pass4541, pass4542, pass4543, pass4544, pass4545, pass4546, pass4547, pass4548, pass4549, pass4550, pass4551, pass4552, pass4553, pass4554, pass4555, pass4556, pass4557, pass4558, pass4559, pass4560, pass4561, pass4562, pass4563, pass4564, pass4565, pass4566, pass4567, pass4568, pass4569, pass4570, pass4571, pass4572, pass4573, pass4574, pass4575, pass4576, pass4577, pass4578, pass4579, pass4580, pass4581, pass4582, pass4583, pass4584, pass4585, pass4586, pass4587, pass4588, pass4589, pass4590, pass4591, pass4592, pass4593, pass4594, pass4595, pass4596, pass4597, pass4598, pass4599, pass4600, pass4601, pass4602, pass4603, pass4604, pass4605, pass4606, pass4607]

theorem chunk35_keys : chunk35.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk35, List.all_cons, List.all_nil, Bool.true_and, hs4480, hs4481, hs4482, hs4483, hs4484, hs4485, hs4486, hs4487, hs4488, hs4489, hs4490, hs4491, hs4492, hs4493, hs4494, hs4495, hs4496, hs4497, hs4498, hs4499, hs4500, hs4501, hs4502, hs4503, hs4504, hs4505, hs4506, hs4507, hs4508, hs4509, hs4510, hs4511, hs4512, hs4513, hs4514, hs4515, hs4516, hs4517, hs4518, hs4519, hs4520, hs4521, hs4522, hs4523, hs4524, hs4525, hs4526, hs4527, hs4528, hs4529, hs4530, hs4531, hs4532, hs4533, hs4534, hs4535, hs4536, hs4537, hs4538, hs4539, hs4540, hs4541, hs4542, hs4543, hs4544, hs4545, hs4546, hs4547, hs4548, hs4549, hs4550, hs4551, hs4552, hs4553, hs4554, hs4555, hs4556, hs4557, hs4558, hs4559, hs4560, hs4561, hs4562, hs4563, hs4564, hs4565, hs4566, hs4567, hs4568, hs4569, hs4570, hs4571, hs4572, hs4573, hs4574, hs4575, hs4576, hs4577, hs4578, hs4579, hs4580, hs4581, hs4582, hs4583, hs4584, hs4585, hs4586, hs4587, hs4588, hs4589, hs4590, hs4591, hs4592, hs4593, hs4594, hs4595, hs4596, hs4597, hs4598, hs4599, hs4600, hs4601, hs4602, hs4603, hs4604, hs4605, hs4606, hs4607]

end AllDiagrams.NumericCompact37
