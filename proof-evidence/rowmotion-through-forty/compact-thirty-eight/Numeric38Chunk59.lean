import Area38Feature

import ListCornerPeriodComparison

import MemoKey

namespace AllDiagrams.NumericCompact38

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b7552 : Bucket := ([5189, 409, 1581], [[8, 7, 6, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs7552 : b7552.2.all (fun w => decide (numericShortKey w = b7552.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7552 : (mixedCheck b7552 || distinguishes numericPairs b7552) = true := by
  rw [show mixedCheck b7552 = true from (numericMixedCheck_eq b7552).symm.trans (by decide +kernel : numericMixedCheck b7552 = true), Bool.true_or]

private theorem pass7552 : (mixedCheck b7552 || distinguishes numericPairs b7552 || distinguishes area38Feature b7552) = true := by
  rw [baseline7552, Bool.true_or]

def b7553 : Bucket := ([5190, 370, 1351], [[7, 5, 4, 4, 3, 3, 3, 3, 3, 1, 1, 1]])

private theorem hs7553 : b7553.2.all (fun w => decide (numericShortKey w = b7553.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7553 : (mixedCheck b7553 || distinguishes numericPairs b7553) = true := by
  rw [show mixedCheck b7553 = true from (numericMixedCheck_eq b7553).symm.trans (by decide +kernel : numericMixedCheck b7553 = true), Bool.true_or]

private theorem pass7553 : (mixedCheck b7553 || distinguishes numericPairs b7553 || distinguishes area38Feature b7553) = true := by
  rw [baseline7553, Bool.true_or]

def b7554 : Bucket := ([5190, 378, 1368], [[7, 7, 7, 5, 3, 3, 3, 1, 1, 1]])

private theorem hs7554 : b7554.2.all (fun w => decide (numericShortKey w = b7554.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7554 : (mixedCheck b7554 || distinguishes numericPairs b7554) = true := by
  rw [show mixedCheck b7554 = true from (numericMixedCheck_eq b7554).symm.trans (by decide +kernel : numericMixedCheck b7554 = true), Bool.true_or]

private theorem pass7554 : (mixedCheck b7554 || distinguishes numericPairs b7554 || distinguishes area38Feature b7554) = true := by
  rw [baseline7554, Bool.true_or]

def b7555 : Bucket := ([5190, 381, 1398], [[6, 6, 5, 5, 3, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs7555 : b7555.2.all (fun w => decide (numericShortKey w = b7555.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7555 : (mixedCheck b7555 || distinguishes numericPairs b7555) = true := by
  rw [show mixedCheck b7555 = true from (numericMixedCheck_eq b7555).symm.trans (by decide +kernel : numericMixedCheck b7555 = true), Bool.true_or]

private theorem pass7555 : (mixedCheck b7555 || distinguishes numericPairs b7555 || distinguishes area38Feature b7555) = true := by
  rw [baseline7555, Bool.true_or]

def b7556 : Bucket := ([5190, 390, 1452], [[7, 7, 7, 4, 4, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs7556 : b7556.2.all (fun w => decide (numericShortKey w = b7556.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7556 : (mixedCheck b7556 || distinguishes numericPairs b7556) = true := by
  rw [show mixedCheck b7556 = true from (numericMixedCheck_eq b7556).symm.trans (by decide +kernel : numericMixedCheck b7556 = true), Bool.true_or]

private theorem pass7556 : (mixedCheck b7556 || distinguishes numericPairs b7556 || distinguishes area38Feature b7556) = true := by
  rw [baseline7556, Bool.true_or]

def b7557 : Bucket := ([5190, 393, 1478], [[8, 8, 6, 6, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7557 : b7557.2.all (fun w => decide (numericShortKey w = b7557.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7557 : (mixedCheck b7557 || distinguishes numericPairs b7557) = true := by
  rw [show mixedCheck b7557 = true from (numericMixedCheck_eq b7557).symm.trans (by decide +kernel : numericMixedCheck b7557 = true), Bool.true_or]

private theorem pass7557 : (mixedCheck b7557 || distinguishes numericPairs b7557 || distinguishes area38Feature b7557) = true := by
  rw [baseline7557, Bool.true_or]

def b7558 : Bucket := ([5190, 405, 1505], [[7, 6, 6, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7558 : b7558.2.all (fun w => decide (numericShortKey w = b7558.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7558 : (mixedCheck b7558 || distinguishes numericPairs b7558) = true := by
  rw [show mixedCheck b7558 = true from (numericMixedCheck_eq b7558).symm.trans (by decide +kernel : numericMixedCheck b7558 = true), Bool.true_or]

private theorem pass7558 : (mixedCheck b7558 || distinguishes numericPairs b7558 || distinguishes area38Feature b7558) = true := by
  rw [baseline7558, Bool.true_or]

def b7559 : Bucket := ([5190, 411, 1624], [[9, 5, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7559 : b7559.2.all (fun w => decide (numericShortKey w = b7559.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7559 : (mixedCheck b7559 || distinguishes numericPairs b7559) = true := by
  rw [show mixedCheck b7559 = true from (numericMixedCheck_eq b7559).symm.trans (by decide +kernel : numericMixedCheck b7559 = true), Bool.true_or]

private theorem pass7559 : (mixedCheck b7559 || distinguishes numericPairs b7559 || distinguishes area38Feature b7559) = true := by
  rw [baseline7559, Bool.true_or]

def b7560 : Bucket := ([5191, 382, 1384], [[7, 7, 5, 5, 4, 2, 2, 2, 2, 2]])

private theorem hs7560 : b7560.2.all (fun w => decide (numericShortKey w = b7560.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7560 : (mixedCheck b7560 || distinguishes numericPairs b7560) = true := by
  rw [show mixedCheck b7560 = true from (numericMixedCheck_eq b7560).symm.trans (by decide +kernel : numericMixedCheck b7560 = true), Bool.true_or]

private theorem pass7560 : (mixedCheck b7560 || distinguishes numericPairs b7560 || distinguishes area38Feature b7560) = true := by
  rw [baseline7560, Bool.true_or]

def b7561 : Bucket := ([5191, 419, 1644], [[10, 5, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7561 : b7561.2.all (fun w => decide (numericShortKey w = b7561.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7561 : (mixedCheck b7561 || distinguishes numericPairs b7561) = true := by
  rw [show mixedCheck b7561 = true from (numericMixedCheck_eq b7561).symm.trans (by decide +kernel : numericMixedCheck b7561 = true), Bool.true_or]

private theorem pass7561 : (mixedCheck b7561 || distinguishes numericPairs b7561 || distinguishes area38Feature b7561) = true := by
  rw [baseline7561, Bool.true_or]

def b7562 : Bucket := ([5191, 426, 1681], [[12, 6, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7562 : b7562.2.all (fun w => decide (numericShortKey w = b7562.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7562 : (mixedCheck b7562 || distinguishes numericPairs b7562) = true := by
  rw [show mixedCheck b7562 = true from (numericMixedCheck_eq b7562).symm.trans (by decide +kernel : numericMixedCheck b7562 = true), Bool.true_or]

private theorem pass7562 : (mixedCheck b7562 || distinguishes numericPairs b7562 || distinguishes area38Feature b7562) = true := by
  rw [baseline7562, Bool.true_or]

def b7563 : Bucket := ([5192, 392, 1448], [[7, 7, 5, 4, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs7563 : b7563.2.all (fun w => decide (numericShortKey w = b7563.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7563 : (mixedCheck b7563 || distinguishes numericPairs b7563) = true := by
  rw [show mixedCheck b7563 = true from (numericMixedCheck_eq b7563).symm.trans (by decide +kernel : numericMixedCheck b7563 = true), Bool.true_or]

private theorem pass7563 : (mixedCheck b7563 || distinguishes numericPairs b7563 || distinguishes area38Feature b7563) = true := by
  rw [baseline7563, Bool.true_or]

def b7564 : Bucket := ([5193, 375, 1356], [[8, 8, 7, 4, 4, 4, 1, 1, 1]])

private theorem hs7564 : b7564.2.all (fun w => decide (numericShortKey w = b7564.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7564 : (mixedCheck b7564 || distinguishes numericPairs b7564) = true := by
  rw [show mixedCheck b7564 = true from (numericMixedCheck_eq b7564).symm.trans (by decide +kernel : numericMixedCheck b7564 = true), Bool.true_or]

private theorem pass7564 : (mixedCheck b7564 || distinguishes numericPairs b7564 || distinguishes area38Feature b7564) = true := by
  rw [baseline7564, Bool.true_or]

def b7565 : Bucket := ([5193, 420, 1625], [[11, 5, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7565 : b7565.2.all (fun w => decide (numericShortKey w = b7565.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7565 : (mixedCheck b7565 || distinguishes numericPairs b7565) = true := by
  rw [show mixedCheck b7565 = true from (numericMixedCheck_eq b7565).symm.trans (by decide +kernel : numericMixedCheck b7565 = true), Bool.true_or]

private theorem pass7565 : (mixedCheck b7565 || distinguishes numericPairs b7565 || distinguishes area38Feature b7565) = true := by
  rw [baseline7565, Bool.true_or]

def b7566 : Bucket := ([5194, 403, 1514], [[7, 6, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7566 : b7566.2.all (fun w => decide (numericShortKey w = b7566.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7566 : (mixedCheck b7566 || distinguishes numericPairs b7566) = true := by
  rw [show mixedCheck b7566 = true from (numericMixedCheck_eq b7566).symm.trans (by decide +kernel : numericMixedCheck b7566 = true), Bool.true_or]

private theorem pass7566 : (mixedCheck b7566 || distinguishes numericPairs b7566 || distinguishes area38Feature b7566) = true := by
  rw [baseline7566, Bool.true_or]

def b7567 : Bucket := ([5195, 397, 1500], [[6, 6, 4, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7567 : b7567.2.all (fun w => decide (numericShortKey w = b7567.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7567 : (mixedCheck b7567 || distinguishes numericPairs b7567) = true := by
  rw [show mixedCheck b7567 = true from (numericMixedCheck_eq b7567).symm.trans (by decide +kernel : numericMixedCheck b7567 = true), Bool.true_or]

private theorem pass7567 : (mixedCheck b7567 || distinguishes numericPairs b7567 || distinguishes area38Feature b7567) = true := by
  rw [baseline7567, Bool.true_or]

def b7568 : Bucket := ([5195, 426, 1709], [[12, 4, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7568 : b7568.2.all (fun w => decide (numericShortKey w = b7568.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7568 : (mixedCheck b7568 || distinguishes numericPairs b7568) = true := by
  rw [show mixedCheck b7568 = true from (numericMixedCheck_eq b7568).symm.trans (by decide +kernel : numericMixedCheck b7568 = true), Bool.true_or]

private theorem pass7568 : (mixedCheck b7568 || distinguishes numericPairs b7568 || distinguishes area38Feature b7568) = true := by
  rw [baseline7568, Bool.true_or]

def b7569 : Bucket := ([5196, 375, 1346], [[8, 8, 6, 4, 4, 4, 2, 2], [8, 8, 6, 6, 3, 3, 2, 2]])

private theorem hs7569 : b7569.2.all (fun w => decide (numericShortKey w = b7569.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7569 : (mixedCheck b7569 || distinguishes numericPairs b7569) = true := by
  rw [show mixedCheck b7569 = true from (numericMixedCheck_eq b7569).symm.trans (by decide +kernel : numericMixedCheck b7569 = true), Bool.true_or]

private theorem pass7569 : (mixedCheck b7569 || distinguishes numericPairs b7569 || distinguishes area38Feature b7569) = true := by
  rw [baseline7569, Bool.true_or]

def b7570 : Bucket := ([5196, 385, 1442], [[7, 7, 4, 4, 4, 4, 3, 1, 1, 1, 1, 1]])

private theorem hs7570 : b7570.2.all (fun w => decide (numericShortKey w = b7570.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7570 : (mixedCheck b7570 || distinguishes numericPairs b7570) = true := by
  rw [show mixedCheck b7570 = true from (numericMixedCheck_eq b7570).symm.trans (by decide +kernel : numericMixedCheck b7570 = true), Bool.true_or]

private theorem pass7570 : (mixedCheck b7570 || distinguishes numericPairs b7570 || distinguishes area38Feature b7570) = true := by
  rw [baseline7570, Bool.true_or]

def b7571 : Bucket := ([5196, 405, 1525], [[8, 8, 6, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7571 : b7571.2.all (fun w => decide (numericShortKey w = b7571.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7571 : (mixedCheck b7571 || distinguishes numericPairs b7571) = true := by
  rw [show mixedCheck b7571 = true from (numericMixedCheck_eq b7571).symm.trans (by decide +kernel : numericMixedCheck b7571 = true), Bool.true_or]

private theorem pass7571 : (mixedCheck b7571 || distinguishes numericPairs b7571 || distinguishes area38Feature b7571) = true := by
  rw [baseline7571, Bool.true_or]

def b7572 : Bucket := ([5196, 408, 1549], [[7, 7, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7572 : b7572.2.all (fun w => decide (numericShortKey w = b7572.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7572 : (mixedCheck b7572 || distinguishes numericPairs b7572) = true := by
  rw [show mixedCheck b7572 = true from (numericMixedCheck_eq b7572).symm.trans (by decide +kernel : numericMixedCheck b7572 = true), Bool.true_or]

private theorem pass7572 : (mixedCheck b7572 || distinguishes numericPairs b7572 || distinguishes area38Feature b7572) = true := by
  rw [baseline7572, Bool.true_or]

def b7573 : Bucket := ([5196, 413, 1568], [[9, 6, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7573 : b7573.2.all (fun w => decide (numericShortKey w = b7573.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7573 : (mixedCheck b7573 || distinguishes numericPairs b7573) = true := by
  rw [show mixedCheck b7573 = true from (numericMixedCheck_eq b7573).symm.trans (by decide +kernel : numericMixedCheck b7573 = true), Bool.true_or]

private theorem pass7573 : (mixedCheck b7573 || distinguishes numericPairs b7573 || distinguishes area38Feature b7573) = true := by
  rw [baseline7573, Bool.true_or]

def b7574 : Bucket := ([5196, 423, 1651], [[11, 6, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7574 : b7574.2.all (fun w => decide (numericShortKey w = b7574.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7574 : (mixedCheck b7574 || distinguishes numericPairs b7574) = true := by
  rw [show mixedCheck b7574 = true from (numericMixedCheck_eq b7574).symm.trans (by decide +kernel : numericMixedCheck b7574 = true), Bool.true_or]

private theorem pass7574 : (mixedCheck b7574 || distinguishes numericPairs b7574 || distinguishes area38Feature b7574) = true := by
  rw [baseline7574, Bool.true_or]

def b7575 : Bucket := ([5197, 370, 1319], [[8, 7, 6, 4, 4, 4, 3, 2], [8, 8, 7, 6, 3, 3, 2, 1]])

private theorem hs7575 : b7575.2.all (fun w => decide (numericShortKey w = b7575.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7575 : (mixedCheck b7575 || distinguishes numericPairs b7575) = true := by
  rw [show mixedCheck b7575 = true from (numericMixedCheck_eq b7575).symm.trans (by decide +kernel : numericMixedCheck b7575 = true), Bool.true_or]

private theorem pass7575 : (mixedCheck b7575 || distinguishes numericPairs b7575 || distinguishes area38Feature b7575) = true := by
  rw [baseline7575, Bool.true_or]

def b7576 : Bucket := ([5197, 383, 1424], [[6, 6, 4, 4, 4, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs7576 : b7576.2.all (fun w => decide (numericShortKey w = b7576.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7576 : (mixedCheck b7576 || distinguishes numericPairs b7576) = true := by
  rw [show mixedCheck b7576 = true from (numericMixedCheck_eq b7576).symm.trans (by decide +kernel : numericMixedCheck b7576 = true), Bool.true_or]

private theorem pass7576 : (mixedCheck b7576 || distinguishes numericPairs b7576 || distinguishes area38Feature b7576) = true := by
  rw [baseline7576, Bool.true_or]

def b7577 : Bucket := ([5198, 395, 1509], [[8, 7, 3, 3, 3, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs7577 : b7577.2.all (fun w => decide (numericShortKey w = b7577.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7577 : (mixedCheck b7577 || distinguishes numericPairs b7577) = true := by
  rw [show mixedCheck b7577 = true from (numericMixedCheck_eq b7577).symm.trans (by decide +kernel : numericMixedCheck b7577 = true), Bool.true_or]

private theorem pass7577 : (mixedCheck b7577 || distinguishes numericPairs b7577 || distinguishes area38Feature b7577) = true := by
  rw [baseline7577, Bool.true_or]

def b7578 : Bucket := ([5198, 407, 1546], [[7, 7, 5, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7578 : b7578.2.all (fun w => decide (numericShortKey w = b7578.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7578 : (mixedCheck b7578 || distinguishes numericPairs b7578) = true := by
  rw [show mixedCheck b7578 = true from (numericMixedCheck_eq b7578).symm.trans (by decide +kernel : numericMixedCheck b7578 = true), Bool.true_or]

private theorem pass7578 : (mixedCheck b7578 || distinguishes numericPairs b7578 || distinguishes area38Feature b7578) = true := by
  rw [baseline7578, Bool.true_or]

def b7579 : Bucket := ([5199, 383, 1423], [[6, 6, 4, 4, 3, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs7579 : b7579.2.all (fun w => decide (numericShortKey w = b7579.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7579 : (mixedCheck b7579 || distinguishes numericPairs b7579) = true := by
  rw [show mixedCheck b7579 = true from (numericMixedCheck_eq b7579).symm.trans (by decide +kernel : numericMixedCheck b7579 = true), Bool.true_or]

private theorem pass7579 : (mixedCheck b7579 || distinguishes numericPairs b7579 || distinguishes area38Feature b7579) = true := by
  rw [baseline7579, Bool.true_or]

def b7580 : Bucket := ([5199, 403, 1565], [[8, 4, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7580 : b7580.2.all (fun w => decide (numericShortKey w = b7580.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7580 : (mixedCheck b7580 || distinguishes numericPairs b7580) = true := by
  rw [show mixedCheck b7580 = true from (numericMixedCheck_eq b7580).symm.trans (by decide +kernel : numericMixedCheck b7580 = true), Bool.true_or]

private theorem pass7580 : (mixedCheck b7580 || distinguishes numericPairs b7580 || distinguishes area38Feature b7580) = true := by
  rw [baseline7580, Bool.true_or]

def b7581 : Bucket := ([5199, 407, 1603], [[9, 4, 4, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7581 : b7581.2.all (fun w => decide (numericShortKey w = b7581.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7581 : (mixedCheck b7581 || distinguishes numericPairs b7581) = true := by
  rw [show mixedCheck b7581 = true from (numericMixedCheck_eq b7581).symm.trans (by decide +kernel : numericMixedCheck b7581 = true), Bool.true_or]

private theorem pass7581 : (mixedCheck b7581 || distinguishes numericPairs b7581 || distinguishes area38Feature b7581) = true := by
  rw [baseline7581, Bool.true_or]

def b7582 : Bucket := ([5200, 385, 1419], [[7, 6, 5, 5, 5, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7582 : b7582.2.all (fun w => decide (numericShortKey w = b7582.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7582 : (mixedCheck b7582 || distinguishes numericPairs b7582) = true := by
  rw [show mixedCheck b7582 = true from (numericMixedCheck_eq b7582).symm.trans (by decide +kernel : numericMixedCheck b7582 = true), Bool.true_or]

private theorem pass7582 : (mixedCheck b7582 || distinguishes numericPairs b7582 || distinguishes area38Feature b7582) = true := by
  rw [baseline7582, Bool.true_or]

def b7583 : Bucket := ([5200, 430, 1711], [[14, 5, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7583 : b7583.2.all (fun w => decide (numericShortKey w = b7583.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7583 : (mixedCheck b7583 || distinguishes numericPairs b7583) = true := by
  rw [show mixedCheck b7583 = true from (numericMixedCheck_eq b7583).symm.trans (by decide +kernel : numericMixedCheck b7583 = true), Bool.true_or]

private theorem pass7583 : (mixedCheck b7583 || distinguishes numericPairs b7583 || distinguishes area38Feature b7583) = true := by
  rw [baseline7583, Bool.true_or]

def b7584 : Bucket := ([5201, 369, 1317], [[7, 6, 6, 6, 4, 3, 3, 1, 1, 1]])

private theorem hs7584 : b7584.2.all (fun w => decide (numericShortKey w = b7584.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7584 : (mixedCheck b7584 || distinguishes numericPairs b7584) = true := by
  rw [show mixedCheck b7584 = true from (numericMixedCheck_eq b7584).symm.trans (by decide +kernel : numericMixedCheck b7584 = true), Bool.true_or]

private theorem pass7584 : (mixedCheck b7584 || distinguishes numericPairs b7584 || distinguishes area38Feature b7584) = true := by
  rw [baseline7584, Bool.true_or]

def b7585 : Bucket := ([5201, 399, 1544], [[10, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs7585 : b7585.2.all (fun w => decide (numericShortKey w = b7585.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7585 : (mixedCheck b7585 || distinguishes numericPairs b7585) = true := by
  rw [show mixedCheck b7585 = true from (numericMixedCheck_eq b7585).symm.trans (by decide +kernel : numericMixedCheck b7585 = true), Bool.true_or]

private theorem pass7585 : (mixedCheck b7585 || distinguishes numericPairs b7585 || distinguishes area38Feature b7585) = true := by
  rw [baseline7585, Bool.true_or]

def b7586 : Bucket := ([5201, 405, 1576], [[8, 4, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7586 : b7586.2.all (fun w => decide (numericShortKey w = b7586.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7586 : (mixedCheck b7586 || distinguishes numericPairs b7586) = true := by
  rw [show mixedCheck b7586 = true from (numericMixedCheck_eq b7586).symm.trans (by decide +kernel : numericMixedCheck b7586 = true), Bool.true_or]

private theorem pass7586 : (mixedCheck b7586 || distinguishes numericPairs b7586 || distinguishes area38Feature b7586) = true := by
  rw [baseline7586, Bool.true_or]

def b7587 : Bucket := ([5201, 420, 1672], [[10, 5, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7587 : b7587.2.all (fun w => decide (numericShortKey w = b7587.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7587 : (mixedCheck b7587 || distinguishes numericPairs b7587) = true := by
  rw [show mixedCheck b7587 = true from (numericMixedCheck_eq b7587).symm.trans (by decide +kernel : numericMixedCheck b7587 = true), Bool.true_or]

private theorem pass7587 : (mixedCheck b7587 || distinguishes numericPairs b7587 || distinguishes area38Feature b7587) = true := by
  rw [baseline7587, Bool.true_or]

def b7588 : Bucket := ([5202, 384, 1414], [[6, 5, 5, 4, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs7588 : b7588.2.all (fun w => decide (numericShortKey w = b7588.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7588 : (mixedCheck b7588 || distinguishes numericPairs b7588) = true := by
  rw [show mixedCheck b7588 = true from (numericMixedCheck_eq b7588).symm.trans (by decide +kernel : numericMixedCheck b7588 = true), Bool.true_or]

private theorem pass7588 : (mixedCheck b7588 || distinguishes numericPairs b7588 || distinguishes area38Feature b7588) = true := by
  rw [baseline7588, Bool.true_or]

def b7589 : Bucket := ([5202, 401, 1556], [[8, 5, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7589 : b7589.2.all (fun w => decide (numericShortKey w = b7589.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7589 : (mixedCheck b7589 || distinguishes numericPairs b7589) = true := by
  rw [show mixedCheck b7589 = true from (numericMixedCheck_eq b7589).symm.trans (by decide +kernel : numericMixedCheck b7589 = true), Bool.true_or]

private theorem pass7589 : (mixedCheck b7589 || distinguishes numericPairs b7589 || distinguishes area38Feature b7589) = true := by
  rw [baseline7589, Bool.true_or]

def b7590 : Bucket := ([5202, 408, 1567], [[11, 6, 5, 2, 2, 2, 2, 2, 2, 2, 2], [11, 11, 3, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs7590 : b7590.2.all (fun w => decide (numericShortKey w = b7590.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7590 : (mixedCheck b7590 || distinguishes numericPairs b7590) = true := by
  rw [show mixedCheck b7590 = true from (numericMixedCheck_eq b7590).symm.trans (by decide +kernel : numericMixedCheck b7590 = true), Bool.true_or]

private theorem pass7590 : (mixedCheck b7590 || distinguishes numericPairs b7590 || distinguishes area38Feature b7590) = true := by
  rw [baseline7590, Bool.true_or]

def b7591 : Bucket := ([5202, 411, 1574], [[9, 8, 7, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7591 : b7591.2.all (fun w => decide (numericShortKey w = b7591.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7591 : (mixedCheck b7591 || distinguishes numericPairs b7591) = true := by
  rw [show mixedCheck b7591 = true from (numericMixedCheck_eq b7591).symm.trans (by decide +kernel : numericMixedCheck b7591 = true), Bool.true_or]

private theorem pass7591 : (mixedCheck b7591 || distinguishes numericPairs b7591 || distinguishes area38Feature b7591) = true := by
  rw [baseline7591, Bool.true_or]

def b7592 : Bucket := ([5202, 418, 1623], [[11, 10, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs7592 : b7592.2.all (fun w => decide (numericShortKey w = b7592.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7592 : (mixedCheck b7592 || distinguishes numericPairs b7592) = true := by
  rw [show mixedCheck b7592 = true from (numericMixedCheck_eq b7592).symm.trans (by decide +kernel : numericMixedCheck b7592 = true), Bool.true_or]

private theorem pass7592 : (mixedCheck b7592 || distinguishes numericPairs b7592 || distinguishes area38Feature b7592) = true := by
  rw [baseline7592, Bool.true_or]

def b7593 : Bucket := ([5203, 384, 1413], [[6, 6, 6, 4, 4, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs7593 : b7593.2.all (fun w => decide (numericShortKey w = b7593.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7593 : (mixedCheck b7593 || distinguishes numericPairs b7593) = true := by
  rw [show mixedCheck b7593 = true from (numericMixedCheck_eq b7593).symm.trans (by decide +kernel : numericMixedCheck b7593 = true), Bool.true_or]

private theorem pass7593 : (mixedCheck b7593 || distinguishes numericPairs b7593 || distinguishes area38Feature b7593) = true := by
  rw [baseline7593, Bool.true_or]

def b7594 : Bucket := ([5203, 398, 1504], [[7, 5, 5, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7594 : b7594.2.all (fun w => decide (numericShortKey w = b7594.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7594 : (mixedCheck b7594 || distinguishes numericPairs b7594) = true := by
  rw [show mixedCheck b7594 = true from (numericMixedCheck_eq b7594).symm.trans (by decide +kernel : numericMixedCheck b7594 = true), Bool.true_or]

private theorem pass7594 : (mixedCheck b7594 || distinguishes numericPairs b7594 || distinguishes area38Feature b7594) = true := by
  rw [baseline7594, Bool.true_or]

def b7595 : Bucket := ([5204, 400, 1565], [[9, 4, 4, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs7595 : b7595.2.all (fun w => decide (numericShortKey w = b7595.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7595 : (mixedCheck b7595 || distinguishes numericPairs b7595) = true := by
  rw [show mixedCheck b7595 = true from (numericMixedCheck_eq b7595).symm.trans (by decide +kernel : numericMixedCheck b7595 = true), Bool.true_or]

private theorem pass7595 : (mixedCheck b7595 || distinguishes numericPairs b7595 || distinguishes area38Feature b7595) = true := by
  rw [baseline7595, Bool.true_or]

def b7596 : Bucket := ([5205, 383, 1387], [[7, 7, 7, 4, 4, 2, 2, 2, 2, 1]])

private theorem hs7596 : b7596.2.all (fun w => decide (numericShortKey w = b7596.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7596 : (mixedCheck b7596 || distinguishes numericPairs b7596) = true := by
  rw [show mixedCheck b7596 = true from (numericMixedCheck_eq b7596).symm.trans (by decide +kernel : numericMixedCheck b7596 = true), Bool.true_or]

private theorem pass7596 : (mixedCheck b7596 || distinguishes numericPairs b7596 || distinguishes area38Feature b7596) = true := by
  rw [baseline7596, Bool.true_or]

def b7597 : Bucket := ([5205, 384, 1434], [[9, 5, 5, 3, 3, 3, 3, 3, 2, 2]])

private theorem hs7597 : b7597.2.all (fun w => decide (numericShortKey w = b7597.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7597 : (mixedCheck b7597 || distinguishes numericPairs b7597) = true := by
  rw [show mixedCheck b7597 = true from (numericMixedCheck_eq b7597).symm.trans (by decide +kernel : numericMixedCheck b7597 = true), Bool.true_or]

private theorem pass7597 : (mixedCheck b7597 || distinguishes numericPairs b7597 || distinguishes area38Feature b7597) = true := by
  rw [baseline7597, Bool.true_or]

def b7598 : Bucket := ([5205, 388, 1436], [[7, 7, 7, 5, 4, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs7598 : b7598.2.all (fun w => decide (numericShortKey w = b7598.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7598 : (mixedCheck b7598 || distinguishes numericPairs b7598) = true := by
  rw [show mixedCheck b7598 = true from (numericMixedCheck_eq b7598).symm.trans (by decide +kernel : numericMixedCheck b7598 = true), Bool.true_or]

private theorem pass7598 : (mixedCheck b7598 || distinguishes numericPairs b7598 || distinguishes area38Feature b7598) = true := by
  rw [baseline7598, Bool.true_or]

def b7599 : Bucket := ([5205, 395, 1465], [[7, 7, 7, 4, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs7599 : b7599.2.all (fun w => decide (numericShortKey w = b7599.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7599 : (mixedCheck b7599 || distinguishes numericPairs b7599) = true := by
  rw [show mixedCheck b7599 = true from (numericMixedCheck_eq b7599).symm.trans (by decide +kernel : numericMixedCheck b7599 = true), Bool.true_or]

private theorem pass7599 : (mixedCheck b7599 || distinguishes numericPairs b7599 || distinguishes area38Feature b7599) = true := by
  rw [baseline7599, Bool.true_or]

def b7600 : Bucket := ([5205, 404, 1519], [[7, 6, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7600 : b7600.2.all (fun w => decide (numericShortKey w = b7600.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7600 : (mixedCheck b7600 || distinguishes numericPairs b7600) = true := by
  rw [show mixedCheck b7600 = true from (numericMixedCheck_eq b7600).symm.trans (by decide +kernel : numericMixedCheck b7600 = true), Bool.true_or]

private theorem pass7600 : (mixedCheck b7600 || distinguishes numericPairs b7600 || distinguishes area38Feature b7600) = true := by
  rw [baseline7600, Bool.true_or]

def b7601 : Bucket := ([5205, 411, 1642], [[10, 4, 4, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs7601 : b7601.2.all (fun w => decide (numericShortKey w = b7601.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7601 : (mixedCheck b7601 || distinguishes numericPairs b7601) = true := by
  rw [show mixedCheck b7601 = true from (numericMixedCheck_eq b7601).symm.trans (by decide +kernel : numericMixedCheck b7601 = true), Bool.true_or]

private theorem pass7601 : (mixedCheck b7601 || distinguishes numericPairs b7601 || distinguishes area38Feature b7601) = true := by
  rw [baseline7601, Bool.true_or]

def b7602 : Bucket := ([5205, 414, 1654], [[11, 4, 4, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs7602 : b7602.2.all (fun w => decide (numericShortKey w = b7602.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7602 : (mixedCheck b7602 || distinguishes numericPairs b7602) = true := by
  rw [show mixedCheck b7602 = true from (numericMixedCheck_eq b7602).symm.trans (by decide +kernel : numericMixedCheck b7602 = true), Bool.true_or]

private theorem pass7602 : (mixedCheck b7602 || distinguishes numericPairs b7602 || distinguishes area38Feature b7602) = true := by
  rw [baseline7602, Bool.true_or]

def b7603 : Bucket := ([5206, 384, 1406], [[8, 8, 4, 4, 4, 3, 3, 2, 2]])

private theorem hs7603 : b7603.2.all (fun w => decide (numericShortKey w = b7603.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7603 : (mixedCheck b7603 || distinguishes numericPairs b7603) = true := by
  rw [show mixedCheck b7603 = true from (numericMixedCheck_eq b7603).symm.trans (by decide +kernel : numericMixedCheck b7603 = true), Bool.true_or]

private theorem pass7603 : (mixedCheck b7603 || distinguishes numericPairs b7603 || distinguishes area38Feature b7603) = true := by
  rw [baseline7603, Bool.true_or]

def b7604 : Bucket := ([5206, 417, 1640], [[9, 8, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7604 : b7604.2.all (fun w => decide (numericShortKey w = b7604.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7604 : (mixedCheck b7604 || distinguishes numericPairs b7604) = true := by
  rw [show mixedCheck b7604 = true from (numericMixedCheck_eq b7604).symm.trans (by decide +kernel : numericMixedCheck b7604 = true), Bool.true_or]

private theorem pass7604 : (mixedCheck b7604 || distinguishes numericPairs b7604 || distinguishes area38Feature b7604) = true := by
  rw [baseline7604, Bool.true_or]

def b7605 : Bucket := ([5207, 414, 1610], [[9, 6, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7605 : b7605.2.all (fun w => decide (numericShortKey w = b7605.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7605 : (mixedCheck b7605 || distinguishes numericPairs b7605) = true := by
  rw [show mixedCheck b7605 = true from (numericMixedCheck_eq b7605).symm.trans (by decide +kernel : numericMixedCheck b7605 = true), Bool.true_or]

private theorem pass7605 : (mixedCheck b7605 || distinguishes numericPairs b7605 || distinguishes area38Feature b7605) = true := by
  rw [baseline7605, Bool.true_or]

def b7606 : Bucket := ([5207, 428, 1719], [[12, 6, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7606 : b7606.2.all (fun w => decide (numericShortKey w = b7606.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7606 : (mixedCheck b7606 || distinguishes numericPairs b7606) = true := by
  rw [show mixedCheck b7606 = true from (numericMixedCheck_eq b7606).symm.trans (by decide +kernel : numericMixedCheck b7606 = true), Bool.true_or]

private theorem pass7606 : (mixedCheck b7606 || distinguishes numericPairs b7606 || distinguishes area38Feature b7606) = true := by
  rw [baseline7606, Bool.true_or]

def b7607 : Bucket := ([5208, 383, 1393], [[7, 5, 5, 5, 3, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs7607 : b7607.2.all (fun w => decide (numericShortKey w = b7607.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7607 : (mixedCheck b7607 || distinguishes numericPairs b7607) = true := by
  rw [show mixedCheck b7607 = true from (numericMixedCheck_eq b7607).symm.trans (by decide +kernel : numericMixedCheck b7607 = true), Bool.true_or]

private theorem pass7607 : (mixedCheck b7607 || distinguishes numericPairs b7607 || distinguishes area38Feature b7607) = true := by
  rw [baseline7607, Bool.true_or]

def b7608 : Bucket := ([5208, 405, 1562], [[11, 8, 8, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7608 : b7608.2.all (fun w => decide (numericShortKey w = b7608.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7608 : (mixedCheck b7608 || distinguishes numericPairs b7608) = true := by
  rw [show mixedCheck b7608 = true from (numericMixedCheck_eq b7608).symm.trans (by decide +kernel : numericMixedCheck b7608 = true), Bool.true_or]

private theorem pass7608 : (mixedCheck b7608 || distinguishes numericPairs b7608 || distinguishes area38Feature b7608) = true := by
  rw [baseline7608, Bool.true_or]

def b7609 : Bucket := ([5208, 413, 1586], [[10, 8, 7, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7609 : b7609.2.all (fun w => decide (numericShortKey w = b7609.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7609 : (mixedCheck b7609 || distinguishes numericPairs b7609) = true := by
  rw [show mixedCheck b7609 = true from (numericMixedCheck_eq b7609).symm.trans (by decide +kernel : numericMixedCheck b7609 = true), Bool.true_or]

private theorem pass7609 : (mixedCheck b7609 || distinguishes numericPairs b7609 || distinguishes area38Feature b7609) = true := by
  rw [baseline7609, Bool.true_or]

def b7610 : Bucket := ([5208, 417, 1602], [[10, 10, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7610 : b7610.2.all (fun w => decide (numericShortKey w = b7610.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7610 : (mixedCheck b7610 || distinguishes numericPairs b7610) = true := by
  rw [show mixedCheck b7610 = true from (numericMixedCheck_eq b7610).symm.trans (by decide +kernel : numericMixedCheck b7610 = true), Bool.true_or]

private theorem pass7610 : (mixedCheck b7610 || distinguishes numericPairs b7610 || distinguishes area38Feature b7610) = true := by
  rw [baseline7610, Bool.true_or]

def b7611 : Bucket := ([5210, 390, 1452], [[7, 7, 7, 5, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs7611 : b7611.2.all (fun w => decide (numericShortKey w = b7611.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7611 : (mixedCheck b7611 || distinguishes numericPairs b7611) = true := by
  rw [show mixedCheck b7611 = true from (numericMixedCheck_eq b7611).symm.trans (by decide +kernel : numericMixedCheck b7611 = true), Bool.true_or]

private theorem pass7611 : (mixedCheck b7611 || distinguishes numericPairs b7611 || distinguishes area38Feature b7611) = true := by
  rw [baseline7611, Bool.true_or]

def b7612 : Bucket := ([5210, 398, 1556], [[10, 4, 4, 4, 3, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs7612 : b7612.2.all (fun w => decide (numericShortKey w = b7612.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7612 : (mixedCheck b7612 || distinguishes numericPairs b7612) = true := by
  rw [show mixedCheck b7612 = true from (numericMixedCheck_eq b7612).symm.trans (by decide +kernel : numericMixedCheck b7612 = true), Bool.true_or]

private theorem pass7612 : (mixedCheck b7612 || distinguishes numericPairs b7612 || distinguishes area38Feature b7612) = true := by
  rw [baseline7612, Bool.true_or]

def b7613 : Bucket := ([5210, 412, 1550], [[8, 8, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7613 : b7613.2.all (fun w => decide (numericShortKey w = b7613.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7613 : (mixedCheck b7613 || distinguishes numericPairs b7613) = true := by
  rw [show mixedCheck b7613 = true from (numericMixedCheck_eq b7613).symm.trans (by decide +kernel : numericMixedCheck b7613 = true), Bool.true_or]

private theorem pass7613 : (mixedCheck b7613 || distinguishes numericPairs b7613 || distinguishes area38Feature b7613) = true := by
  rw [baseline7613, Bool.true_or]

def b7614 : Bucket := ([5211, 402, 1547], [[10, 10, 7, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs7614 : b7614.2.all (fun w => decide (numericShortKey w = b7614.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7614 : (mixedCheck b7614 || distinguishes numericPairs b7614) = true := by
  rw [show mixedCheck b7614 = true from (numericMixedCheck_eq b7614).symm.trans (by decide +kernel : numericMixedCheck b7614 = true), Bool.true_or]

private theorem pass7614 : (mixedCheck b7614 || distinguishes numericPairs b7614 || distinguishes area38Feature b7614) = true := by
  rw [baseline7614, Bool.true_or]

def b7615 : Bucket := ([5212, 415, 1615], [[11, 10, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7615 : b7615.2.all (fun w => decide (numericShortKey w = b7615.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7615 : (mixedCheck b7615 || distinguishes numericPairs b7615) = true := by
  rw [show mixedCheck b7615 = true from (numericMixedCheck_eq b7615).symm.trans (by decide +kernel : numericMixedCheck b7615 = true), Bool.true_or]

private theorem pass7615 : (mixedCheck b7615 || distinguishes numericPairs b7615 || distinguishes area38Feature b7615) = true := by
  rw [baseline7615, Bool.true_or]

def b7616 : Bucket := ([5213, 383, 1390], [[7, 6, 5, 3, 3, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs7616 : b7616.2.all (fun w => decide (numericShortKey w = b7616.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7616 : (mixedCheck b7616 || distinguishes numericPairs b7616) = true := by
  rw [show mixedCheck b7616 = true from (numericMixedCheck_eq b7616).symm.trans (by decide +kernel : numericMixedCheck b7616 = true), Bool.true_or]

private theorem pass7616 : (mixedCheck b7616 || distinguishes numericPairs b7616 || distinguishes area38Feature b7616) = true := by
  rw [baseline7616, Bool.true_or]

def b7617 : Bucket := ([5213, 389, 1442], [[6, 5, 5, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7617 : b7617.2.all (fun w => decide (numericShortKey w = b7617.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7617 : (mixedCheck b7617 || distinguishes numericPairs b7617) = true := by
  rw [show mixedCheck b7617 = true from (numericMixedCheck_eq b7617).symm.trans (by decide +kernel : numericMixedCheck b7617 = true), Bool.true_or]

private theorem pass7617 : (mixedCheck b7617 || distinguishes numericPairs b7617 || distinguishes area38Feature b7617) = true := by
  rw [baseline7617, Bool.true_or]

def b7618 : Bucket := ([5213, 406, 1578], [[11, 4, 4, 3, 3, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs7618 : b7618.2.all (fun w => decide (numericShortKey w = b7618.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7618 : (mixedCheck b7618 || distinguishes numericPairs b7618) = true := by
  rw [show mixedCheck b7618 = true from (numericMixedCheck_eq b7618).symm.trans (by decide +kernel : numericMixedCheck b7618 = true), Bool.true_or]

private theorem pass7618 : (mixedCheck b7618 || distinguishes numericPairs b7618 || distinguishes area38Feature b7618) = true := by
  rw [baseline7618, Bool.true_or]

def b7619 : Bucket := ([5213, 424, 1662], [[11, 7, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7619 : b7619.2.all (fun w => decide (numericShortKey w = b7619.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7619 : (mixedCheck b7619 || distinguishes numericPairs b7619) = true := by
  rw [show mixedCheck b7619 = true from (numericMixedCheck_eq b7619).symm.trans (by decide +kernel : numericMixedCheck b7619 = true), Bool.true_or]

private theorem pass7619 : (mixedCheck b7619 || distinguishes numericPairs b7619 || distinguishes area38Feature b7619) = true := by
  rw [baseline7619, Bool.true_or]

def b7620 : Bucket := ([5214, 371, 1344], [[7, 5, 5, 5, 5, 3, 3, 2, 1, 1, 1]])

private theorem hs7620 : b7620.2.all (fun w => decide (numericShortKey w = b7620.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7620 : (mixedCheck b7620 || distinguishes numericPairs b7620) = true := by
  rw [show mixedCheck b7620 = true from (numericMixedCheck_eq b7620).symm.trans (by decide +kernel : numericMixedCheck b7620 = true), Bool.true_or]

private theorem pass7620 : (mixedCheck b7620 || distinguishes numericPairs b7620 || distinguishes area38Feature b7620) = true := by
  rw [baseline7620, Bool.true_or]

def b7621 : Bucket := ([5215, 380, 1402], [[7, 5, 5, 3, 3, 3, 3, 2, 2, 2, 2, 1]])

private theorem hs7621 : b7621.2.all (fun w => decide (numericShortKey w = b7621.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7621 : (mixedCheck b7621 || distinguishes numericPairs b7621) = true := by
  rw [show mixedCheck b7621 = true from (numericMixedCheck_eq b7621).symm.trans (by decide +kernel : numericMixedCheck b7621 = true), Bool.true_or]

private theorem pass7621 : (mixedCheck b7621 || distinguishes numericPairs b7621 || distinguishes area38Feature b7621) = true := by
  rw [baseline7621, Bool.true_or]

def b7622 : Bucket := ([5215, 395, 1476], [[6, 6, 6, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs7622 : b7622.2.all (fun w => decide (numericShortKey w = b7622.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7622 : (mixedCheck b7622 || distinguishes numericPairs b7622) = true := by
  rw [show mixedCheck b7622 = true from (numericMixedCheck_eq b7622).symm.trans (by decide +kernel : numericMixedCheck b7622 = true), Bool.true_or]

private theorem pass7622 : (mixedCheck b7622 || distinguishes numericPairs b7622 || distinguishes area38Feature b7622) = true := by
  rw [baseline7622, Bool.true_or]

def b7623 : Bucket := ([5215, 408, 1540], [[10, 9, 4, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs7623 : b7623.2.all (fun w => decide (numericShortKey w = b7623.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7623 : (mixedCheck b7623 || distinguishes numericPairs b7623) = true := by
  rw [show mixedCheck b7623 = true from (numericMixedCheck_eq b7623).symm.trans (by decide +kernel : numericMixedCheck b7623 = true), Bool.true_or]

private theorem pass7623 : (mixedCheck b7623 || distinguishes numericPairs b7623 || distinguishes area38Feature b7623) = true := by
  rw [baseline7623, Bool.true_or]

def b7624 : Bucket := ([5215, 413, 1639], [[11, 4, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs7624 : b7624.2.all (fun w => decide (numericShortKey w = b7624.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7624 : (mixedCheck b7624 || distinguishes numericPairs b7624) = true := by
  rw [show mixedCheck b7624 = true from (numericMixedCheck_eq b7624).symm.trans (by decide +kernel : numericMixedCheck b7624 = true), Bool.true_or]

private theorem pass7624 : (mixedCheck b7624 || distinguishes numericPairs b7624 || distinguishes area38Feature b7624) = true := by
  rw [baseline7624, Bool.true_or]

def b7625 : Bucket := ([5215, 414, 1598], [[9, 9, 6, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7625 : b7625.2.all (fun w => decide (numericShortKey w = b7625.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7625 : (mixedCheck b7625 || distinguishes numericPairs b7625) = true := by
  rw [show mixedCheck b7625 = true from (numericMixedCheck_eq b7625).symm.trans (by decide +kernel : numericMixedCheck b7625 = true), Bool.true_or]

private theorem pass7625 : (mixedCheck b7625 || distinguishes numericPairs b7625 || distinguishes area38Feature b7625) = true := by
  rw [baseline7625, Bool.true_or]

def b7626 : Bucket := ([5216, 394, 1469], [[6, 5, 5, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7626 : b7626.2.all (fun w => decide (numericShortKey w = b7626.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7626 : (mixedCheck b7626 || distinguishes numericPairs b7626) = true := by
  rw [show mixedCheck b7626 = true from (numericMixedCheck_eq b7626).symm.trans (by decide +kernel : numericMixedCheck b7626 = true), Bool.true_or]

private theorem pass7626 : (mixedCheck b7626 || distinguishes numericPairs b7626 || distinguishes area38Feature b7626) = true := by
  rw [baseline7626, Bool.true_or]

def b7627 : Bucket := ([5216, 419, 1634], [[10, 9, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs7627 : b7627.2.all (fun w => decide (numericShortKey w = b7627.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7627 : (mixedCheck b7627 || distinguishes numericPairs b7627) = true := by
  rw [show mixedCheck b7627 = true from (numericMixedCheck_eq b7627).symm.trans (by decide +kernel : numericMixedCheck b7627 = true), Bool.true_or]

private theorem pass7627 : (mixedCheck b7627 || distinguishes numericPairs b7627 || distinguishes area38Feature b7627) = true := by
  rw [baseline7627, Bool.true_or]

def b7628 : Bucket := ([5217, 371, 1355], [[7, 6, 4, 4, 4, 4, 3, 3, 1, 1, 1]])

private theorem hs7628 : b7628.2.all (fun w => decide (numericShortKey w = b7628.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7628 : (mixedCheck b7628 || distinguishes numericPairs b7628) = true := by
  rw [show mixedCheck b7628 = true from (numericMixedCheck_eq b7628).symm.trans (by decide +kernel : numericMixedCheck b7628 = true), Bool.true_or]

private theorem pass7628 : (mixedCheck b7628 || distinguishes numericPairs b7628 || distinguishes area38Feature b7628) = true := by
  rw [baseline7628, Bool.true_or]

def b7629 : Bucket := ([5217, 386, 1432], [[6, 6, 5, 5, 3, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs7629 : b7629.2.all (fun w => decide (numericShortKey w = b7629.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7629 : (mixedCheck b7629 || distinguishes numericPairs b7629) = true := by
  rw [show mixedCheck b7629 = true from (numericMixedCheck_eq b7629).symm.trans (by decide +kernel : numericMixedCheck b7629 = true), Bool.true_or]

private theorem pass7629 : (mixedCheck b7629 || distinguishes numericPairs b7629 || distinguishes area38Feature b7629) = true := by
  rw [baseline7629, Bool.true_or]

def b7630 : Bucket := ([5217, 412, 1640], [[10, 4, 4, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7630 : b7630.2.all (fun w => decide (numericShortKey w = b7630.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7630 : (mixedCheck b7630 || distinguishes numericPairs b7630) = true := by
  rw [show mixedCheck b7630 = true from (numericMixedCheck_eq b7630).symm.trans (by decide +kernel : numericMixedCheck b7630 = true), Bool.true_or]

private theorem pass7630 : (mixedCheck b7630 || distinguishes numericPairs b7630 || distinguishes area38Feature b7630) = true := by
  rw [baseline7630, Bool.true_or]

def b7631 : Bucket := ([5218, 379, 1390], [[6, 6, 5, 5, 4, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs7631 : b7631.2.all (fun w => decide (numericShortKey w = b7631.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7631 : (mixedCheck b7631 || distinguishes numericPairs b7631) = true := by
  rw [show mixedCheck b7631 = true from (numericMixedCheck_eq b7631).symm.trans (by decide +kernel : numericMixedCheck b7631 = true), Bool.true_or]

private theorem pass7631 : (mixedCheck b7631 || distinguishes numericPairs b7631 || distinguishes area38Feature b7631) = true := by
  rw [baseline7631, Bool.true_or]

def b7632 : Bucket := ([5218, 411, 1576], [[11, 11, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs7632 : b7632.2.all (fun w => decide (numericShortKey w = b7632.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7632 : (mixedCheck b7632 || distinguishes numericPairs b7632) = true := by
  rw [show mixedCheck b7632 = true from (numericMixedCheck_eq b7632).symm.trans (by decide +kernel : numericMixedCheck b7632 = true), Bool.true_or]

private theorem pass7632 : (mixedCheck b7632 || distinguishes numericPairs b7632 || distinguishes area38Feature b7632) = true := by
  rw [baseline7632, Bool.true_or]

def b7633 : Bucket := ([5218, 423, 1651], [[11, 9, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7633 : b7633.2.all (fun w => decide (numericShortKey w = b7633.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7633 : (mixedCheck b7633 || distinguishes numericPairs b7633) = true := by
  rw [show mixedCheck b7633 = true from (numericMixedCheck_eq b7633).symm.trans (by decide +kernel : numericMixedCheck b7633 = true), Bool.true_or]

private theorem pass7633 : (mixedCheck b7633 || distinguishes numericPairs b7633 || distinguishes area38Feature b7633) = true := by
  rw [baseline7633, Bool.true_or]

def b7634 : Bucket := ([5219, 413, 1647], [[10, 4, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7634 : b7634.2.all (fun w => decide (numericShortKey w = b7634.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7634 : (mixedCheck b7634 || distinguishes numericPairs b7634) = true := by
  rw [show mixedCheck b7634 = true from (numericMixedCheck_eq b7634).symm.trans (by decide +kernel : numericMixedCheck b7634 = true), Bool.true_or]

private theorem pass7634 : (mixedCheck b7634 || distinguishes numericPairs b7634 || distinguishes area38Feature b7634) = true := by
  rw [baseline7634, Bool.true_or]

def b7635 : Bucket := ([5219, 418, 1637], [[10, 5, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7635 : b7635.2.all (fun w => decide (numericShortKey w = b7635.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7635 : (mixedCheck b7635 || distinguishes numericPairs b7635) = true := by
  rw [show mixedCheck b7635 = true from (numericMixedCheck_eq b7635).symm.trans (by decide +kernel : numericMixedCheck b7635 = true), Bool.true_or]

private theorem pass7635 : (mixedCheck b7635 || distinguishes numericPairs b7635 || distinguishes area38Feature b7635) = true := by
  rw [baseline7635, Bool.true_or]

def b7636 : Bucket := ([5220, 370, 1341], [[7, 6, 4, 4, 3, 3, 3, 3, 3, 1, 1]])

private theorem hs7636 : b7636.2.all (fun w => decide (numericShortKey w = b7636.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7636 : (mixedCheck b7636 || distinguishes numericPairs b7636) = true := by
  rw [show mixedCheck b7636 = true from (numericMixedCheck_eq b7636).symm.trans (by decide +kernel : numericMixedCheck b7636 = true), Bool.true_or]

private theorem pass7636 : (mixedCheck b7636 || distinguishes numericPairs b7636 || distinguishes area38Feature b7636) = true := by
  rw [baseline7636, Bool.true_or]

def b7637 : Bucket := ([5220, 387, 1433], [[8, 8, 8, 5, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs7637 : b7637.2.all (fun w => decide (numericShortKey w = b7637.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7637 : (mixedCheck b7637 || distinguishes numericPairs b7637) = true := by
  rw [show mixedCheck b7637 = true from (numericMixedCheck_eq b7637).symm.trans (by decide +kernel : numericMixedCheck b7637 = true), Bool.true_or]

private theorem pass7637 : (mixedCheck b7637 || distinguishes numericPairs b7637 || distinguishes area38Feature b7637) = true := by
  rw [baseline7637, Bool.true_or]

def b7638 : Bucket := ([5220, 392, 1472], [[9, 5, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs7638 : b7638.2.all (fun w => decide (numericShortKey w = b7638.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7638 : (mixedCheck b7638 || distinguishes numericPairs b7638) = true := by
  rw [show mixedCheck b7638 = true from (numericMixedCheck_eq b7638).symm.trans (by decide +kernel : numericMixedCheck b7638 = true), Bool.true_or]

private theorem pass7638 : (mixedCheck b7638 || distinguishes numericPairs b7638 || distinguishes area38Feature b7638) = true := by
  rw [baseline7638, Bool.true_or]

def b7639 : Bucket := ([5220, 396, 1540], [[10, 4, 4, 4, 4, 3, 3, 2, 2, 1, 1]])

private theorem hs7639 : b7639.2.all (fun w => decide (numericShortKey w = b7639.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7639 : (mixedCheck b7639 || distinguishes numericPairs b7639) = true := by
  rw [show mixedCheck b7639 = true from (numericMixedCheck_eq b7639).symm.trans (by decide +kernel : numericMixedCheck b7639 = true), Bool.true_or]

private theorem pass7639 : (mixedCheck b7639 || distinguishes numericPairs b7639 || distinguishes area38Feature b7639) = true := by
  rw [baseline7639, Bool.true_or]

def b7640 : Bucket := ([5220, 423, 1708], [[11, 4, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7640 : b7640.2.all (fun w => decide (numericShortKey w = b7640.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7640 : (mixedCheck b7640 || distinguishes numericPairs b7640) = true := by
  rw [show mixedCheck b7640 = true from (numericMixedCheck_eq b7640).symm.trans (by decide +kernel : numericMixedCheck b7640 = true), Bool.true_or]

private theorem pass7640 : (mixedCheck b7640 || distinguishes numericPairs b7640 || distinguishes area38Feature b7640) = true := by
  rw [baseline7640, Bool.true_or]

def b7641 : Bucket := ([5222, 407, 1541], [[8, 6, 5, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7641 : b7641.2.all (fun w => decide (numericShortKey w = b7641.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7641 : (mixedCheck b7641 || distinguishes numericPairs b7641) = true := by
  rw [show mixedCheck b7641 = true from (numericMixedCheck_eq b7641).symm.trans (by decide +kernel : numericMixedCheck b7641 = true), Bool.true_or]

private theorem pass7641 : (mixedCheck b7641 || distinguishes numericPairs b7641 || distinguishes area38Feature b7641) = true := by
  rw [baseline7641, Bool.true_or]

def b7642 : Bucket := ([5223, 378, 1398], [[7, 5, 5, 3, 3, 3, 3, 3, 2, 2, 1, 1]])

private theorem hs7642 : b7642.2.all (fun w => decide (numericShortKey w = b7642.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7642 : (mixedCheck b7642 || distinguishes numericPairs b7642) = true := by
  rw [show mixedCheck b7642 = true from (numericMixedCheck_eq b7642).symm.trans (by decide +kernel : numericMixedCheck b7642 = true), Bool.true_or]

private theorem pass7642 : (mixedCheck b7642 || distinguishes numericPairs b7642 || distinguishes area38Feature b7642) = true := by
  rw [baseline7642, Bool.true_or]

def b7643 : Bucket := ([5223, 399, 1556], [[9, 5, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs7643 : b7643.2.all (fun w => decide (numericShortKey w = b7643.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7643 : (mixedCheck b7643 || distinguishes numericPairs b7643) = true := by
  rw [show mixedCheck b7643 = true from (numericMixedCheck_eq b7643).symm.trans (by decide +kernel : numericMixedCheck b7643 = true), Bool.true_or]

private theorem pass7643 : (mixedCheck b7643 || distinguishes numericPairs b7643 || distinguishes area38Feature b7643) = true := by
  rw [baseline7643, Bool.true_or]

def b7644 : Bucket := ([5223, 408, 1582], [[8, 6, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7644 : b7644.2.all (fun w => decide (numericShortKey w = b7644.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7644 : (mixedCheck b7644 || distinguishes numericPairs b7644) = true := by
  rw [show mixedCheck b7644 = true from (numericMixedCheck_eq b7644).symm.trans (by decide +kernel : numericMixedCheck b7644 = true), Bool.true_or]

private theorem pass7644 : (mixedCheck b7644 || distinguishes numericPairs b7644 || distinguishes area38Feature b7644) = true := by
  rw [baseline7644, Bool.true_or]

def b7645 : Bucket := ([5224, 390, 1502], [[8, 4, 4, 4, 4, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs7645 : b7645.2.all (fun w => decide (numericShortKey w = b7645.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7645 : (mixedCheck b7645 || distinguishes numericPairs b7645) = true := by
  rw [show mixedCheck b7645 = true from (numericMixedCheck_eq b7645).symm.trans (by decide +kernel : numericMixedCheck b7645 = true), Bool.true_or]

private theorem pass7645 : (mixedCheck b7645 || distinguishes numericPairs b7645 || distinguishes area38Feature b7645) = true := by
  rw [baseline7645, Bool.true_or]

def b7646 : Bucket := ([5224, 403, 1534], [[9, 7, 5, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs7646 : b7646.2.all (fun w => decide (numericShortKey w = b7646.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7646 : (mixedCheck b7646 || distinguishes numericPairs b7646) = true := by
  rw [show mixedCheck b7646 = true from (numericMixedCheck_eq b7646).symm.trans (by decide +kernel : numericMixedCheck b7646 = true), Bool.true_or]

private theorem pass7646 : (mixedCheck b7646 || distinguishes numericPairs b7646 || distinguishes area38Feature b7646) = true := by
  rw [baseline7646, Bool.true_or]

def b7647 : Bucket := ([5224, 407, 1576], [[8, 7, 5, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs7647 : b7647.2.all (fun w => decide (numericShortKey w = b7647.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7647 : (mixedCheck b7647 || distinguishes numericPairs b7647) = true := by
  rw [show mixedCheck b7647 = true from (numericMixedCheck_eq b7647).symm.trans (by decide +kernel : numericMixedCheck b7647 = true), Bool.true_or]

private theorem pass7647 : (mixedCheck b7647 || distinguishes numericPairs b7647 || distinguishes area38Feature b7647) = true := by
  rw [baseline7647, Bool.true_or]

def b7648 : Bucket := ([5224, 412, 1598], [[8, 7, 6, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7648 : b7648.2.all (fun w => decide (numericShortKey w = b7648.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7648 : (mixedCheck b7648 || distinguishes numericPairs b7648) = true := by
  rw [show mixedCheck b7648 = true from (numericMixedCheck_eq b7648).symm.trans (by decide +kernel : numericMixedCheck b7648 = true), Bool.true_or]

private theorem pass7648 : (mixedCheck b7648 || distinguishes numericPairs b7648 || distinguishes area38Feature b7648) = true := by
  rw [baseline7648, Bool.true_or]

def b7649 : Bucket := ([5225, 370, 1319], [[7, 7, 6, 6, 4, 3, 2, 2, 1]])

private theorem hs7649 : b7649.2.all (fun w => decide (numericShortKey w = b7649.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7649 : (mixedCheck b7649 || distinguishes numericPairs b7649) = true := by
  rw [show mixedCheck b7649 = true from (numericMixedCheck_eq b7649).symm.trans (by decide +kernel : numericMixedCheck b7649 = true), Bool.true_or]

private theorem pass7649 : (mixedCheck b7649 || distinguishes numericPairs b7649 || distinguishes area38Feature b7649) = true := by
  rw [baseline7649, Bool.true_or]

def b7650 : Bucket := ([5225, 393, 1472], [[9, 5, 5, 3, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs7650 : b7650.2.all (fun w => decide (numericShortKey w = b7650.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7650 : (mixedCheck b7650 || distinguishes numericPairs b7650) = true := by
  rw [show mixedCheck b7650 = true from (numericMixedCheck_eq b7650).symm.trans (by decide +kernel : numericMixedCheck b7650 = true), Bool.true_or]

private theorem pass7650 : (mixedCheck b7650 || distinguishes numericPairs b7650 || distinguishes area38Feature b7650) = true := by
  rw [baseline7650, Bool.true_or]

def b7651 : Bucket := ([5225, 398, 1511], [[7, 5, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7651 : b7651.2.all (fun w => decide (numericShortKey w = b7651.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7651 : (mixedCheck b7651 || distinguishes numericPairs b7651) = true := by
  rw [show mixedCheck b7651 = true from (numericMixedCheck_eq b7651).symm.trans (by decide +kernel : numericMixedCheck b7651 = true), Bool.true_or]

private theorem pass7651 : (mixedCheck b7651 || distinguishes numericPairs b7651 || distinguishes area38Feature b7651) = true := by
  rw [baseline7651, Bool.true_or]

def b7652 : Bucket := ([5225, 416, 1565], [[9, 9, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7652 : b7652.2.all (fun w => decide (numericShortKey w = b7652.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7652 : (mixedCheck b7652 || distinguishes numericPairs b7652) = true := by
  rw [show mixedCheck b7652 = true from (numericMixedCheck_eq b7652).symm.trans (by decide +kernel : numericMixedCheck b7652 = true), Bool.true_or]

private theorem pass7652 : (mixedCheck b7652 || distinguishes numericPairs b7652 || distinguishes area38Feature b7652) = true := by
  rw [baseline7652, Bool.true_or]

def b7653 : Bucket := ([5226, 379, 1413], [[10, 5, 4, 4, 4, 4, 4, 1, 1, 1], [10, 7, 7, 7, 2, 1, 1, 1, 1, 1]])

private theorem hs7653 : b7653.2.all (fun w => decide (numericShortKey w = b7653.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7653 : (mixedCheck b7653 || distinguishes numericPairs b7653) = true := by
  rw [show mixedCheck b7653 = true from (numericMixedCheck_eq b7653).symm.trans (by decide +kernel : numericMixedCheck b7653 = true), Bool.true_or]

private theorem pass7653 : (mixedCheck b7653 || distinguishes numericPairs b7653 || distinguishes area38Feature b7653) = true := by
  rw [baseline7653, Bool.true_or]

def b7654 : Bucket := ([5226, 387, 1433], [[6, 5, 4, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs7654 : b7654.2.all (fun w => decide (numericShortKey w = b7654.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7654 : (mixedCheck b7654 || distinguishes numericPairs b7654) = true := by
  rw [show mixedCheck b7654 = true from (numericMixedCheck_eq b7654).symm.trans (by decide +kernel : numericMixedCheck b7654 = true), Bool.true_or]

private theorem pass7654 : (mixedCheck b7654 || distinguishes numericPairs b7654 || distinguishes area38Feature b7654) = true := by
  rw [baseline7654, Bool.true_or]

def b7655 : Bucket := ([5227, 386, 1432], [[7, 6, 5, 5, 4, 4, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7655 : b7655.2.all (fun w => decide (numericShortKey w = b7655.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7655 : (mixedCheck b7655 || distinguishes numericPairs b7655) = true := by
  rw [show mixedCheck b7655 = true from (numericMixedCheck_eq b7655).symm.trans (by decide +kernel : numericMixedCheck b7655 = true), Bool.true_or]

private theorem pass7655 : (mixedCheck b7655 || distinguishes numericPairs b7655 || distinguishes area38Feature b7655) = true := by
  rw [baseline7655, Bool.true_or]

def b7656 : Bucket := ([5227, 424, 1666], [[11, 7, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7656 : b7656.2.all (fun w => decide (numericShortKey w = b7656.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7656 : (mixedCheck b7656 || distinguishes numericPairs b7656) = true := by
  rw [show mixedCheck b7656 = true from (numericMixedCheck_eq b7656).symm.trans (by decide +kernel : numericMixedCheck b7656 = true), Bool.true_or]

private theorem pass7656 : (mixedCheck b7656 || distinguishes numericPairs b7656 || distinguishes area38Feature b7656) = true := by
  rw [baseline7656, Bool.true_or]

def b7657 : Bucket := ([5228, 380, 1387], [[7, 6, 6, 3, 3, 3, 3, 3, 2, 1, 1]])

private theorem hs7657 : b7657.2.all (fun w => decide (numericShortKey w = b7657.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7657 : (mixedCheck b7657 || distinguishes numericPairs b7657) = true := by
  rw [show mixedCheck b7657 = true from (numericMixedCheck_eq b7657).symm.trans (by decide +kernel : numericMixedCheck b7657 = true), Bool.true_or]

private theorem pass7657 : (mixedCheck b7657 || distinguishes numericPairs b7657 || distinguishes area38Feature b7657) = true := by
  rw [baseline7657, Bool.true_or]

def b7658 : Bucket := ([5228, 424, 1667], [[11, 7, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7658 : b7658.2.all (fun w => decide (numericShortKey w = b7658.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7658 : (mixedCheck b7658 || distinguishes numericPairs b7658) = true := by
  rw [show mixedCheck b7658 = true from (numericMixedCheck_eq b7658).symm.trans (by decide +kernel : numericMixedCheck b7658 = true), Bool.true_or]

private theorem pass7658 : (mixedCheck b7658 || distinguishes numericPairs b7658 || distinguishes area38Feature b7658) = true := by
  rw [baseline7658, Bool.true_or]

def b7659 : Bucket := ([5229, 373, 1332], [[7, 7, 7, 5, 4, 3, 2, 2, 1]])

private theorem hs7659 : b7659.2.all (fun w => decide (numericShortKey w = b7659.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7659 : (mixedCheck b7659 || distinguishes numericPairs b7659) = true := by
  rw [show mixedCheck b7659 = true from (numericMixedCheck_eq b7659).symm.trans (by decide +kernel : numericMixedCheck b7659 = true), Bool.true_or]

private theorem pass7659 : (mixedCheck b7659 || distinguishes numericPairs b7659 || distinguishes area38Feature b7659) = true := by
  rw [baseline7659, Bool.true_or]

def b7660 : Bucket := ([5229, 382, 1411], [[10, 5, 4, 3, 3, 3, 3, 3, 3, 1], [10, 9, 9, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs7660 : b7660.2.all (fun w => decide (numericShortKey w = b7660.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7660 : (mixedCheck b7660 || distinguishes numericPairs b7660) = true := by
  rw [show mixedCheck b7660 = true from (numericMixedCheck_eq b7660).symm.trans (by decide +kernel : numericMixedCheck b7660 = true), Bool.true_or]

private theorem pass7660 : (mixedCheck b7660 || distinguishes numericPairs b7660 || distinguishes area38Feature b7660) = true := by
  rw [baseline7660, Bool.true_or]

def b7661 : Bucket := ([5229, 405, 1555], [[8, 8, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs7661 : b7661.2.all (fun w => decide (numericShortKey w = b7661.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7661 : (mixedCheck b7661 || distinguishes numericPairs b7661) = true := by
  rw [show mixedCheck b7661 = true from (numericMixedCheck_eq b7661).symm.trans (by decide +kernel : numericMixedCheck b7661 = true), Bool.true_or]

private theorem pass7661 : (mixedCheck b7661 || distinguishes numericPairs b7661 || distinguishes area38Feature b7661) = true := by
  rw [baseline7661, Bool.true_or]

def b7662 : Bucket := ([5229, 412, 1561], [[8, 7, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7662 : b7662.2.all (fun w => decide (numericShortKey w = b7662.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7662 : (mixedCheck b7662 || distinguishes numericPairs b7662) = true := by
  rw [show mixedCheck b7662 = true from (numericMixedCheck_eq b7662).symm.trans (by decide +kernel : numericMixedCheck b7662 = true), Bool.true_or]

private theorem pass7662 : (mixedCheck b7662 || distinguishes numericPairs b7662 || distinguishes area38Feature b7662) = true := by
  rw [baseline7662, Bool.true_or]

def b7663 : Bucket := ([5231, 411, 1603], [[8, 7, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7663 : b7663.2.all (fun w => decide (numericShortKey w = b7663.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7663 : (mixedCheck b7663 || distinguishes numericPairs b7663) = true := by
  rw [show mixedCheck b7663 = true from (numericMixedCheck_eq b7663).symm.trans (by decide +kernel : numericMixedCheck b7663 = true), Bool.true_or]

private theorem pass7663 : (mixedCheck b7663 || distinguishes numericPairs b7663 || distinguishes area38Feature b7663) = true := by
  rw [baseline7663, Bool.true_or]

def b7664 : Bucket := ([5231, 419, 1617], [[10, 7, 6, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7664 : b7664.2.all (fun w => decide (numericShortKey w = b7664.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7664 : (mixedCheck b7664 || distinguishes numericPairs b7664) = true := by
  rw [show mixedCheck b7664 = true from (numericMixedCheck_eq b7664).symm.trans (by decide +kernel : numericMixedCheck b7664 = true), Bool.true_or]

private theorem pass7664 : (mixedCheck b7664 || distinguishes numericPairs b7664 || distinguishes area38Feature b7664) = true := by
  rw [baseline7664, Bool.true_or]

def b7665 : Bucket := ([5231, 422, 1683], [[13, 4, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1], [13, 8, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7665 : b7665.2.all (fun w => decide (numericShortKey w = b7665.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7665 : (mixedCheck b7665 || distinguishes numericPairs b7665) = true := by
  rw [show mixedCheck b7665 = true from (numericMixedCheck_eq b7665).symm.trans (by decide +kernel : numericMixedCheck b7665 = true), Bool.true_or]

private theorem pass7665 : (mixedCheck b7665 || distinguishes numericPairs b7665 || distinguishes area38Feature b7665) = true := by
  rw [baseline7665, Bool.true_or]

def b7666 : Bucket := ([5232, 395, 1471], [[7, 7, 7, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7666 : b7666.2.all (fun w => decide (numericShortKey w = b7666.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7666 : (mixedCheck b7666 || distinguishes numericPairs b7666) = true := by
  rw [show mixedCheck b7666 = true from (numericMixedCheck_eq b7666).symm.trans (by decide +kernel : numericMixedCheck b7666 = true), Bool.true_or]

private theorem pass7666 : (mixedCheck b7666 || distinguishes numericPairs b7666 || distinguishes area38Feature b7666) = true := by
  rw [baseline7666, Bool.true_or]

def b7667 : Bucket := ([5232, 395, 1472], [[7, 7, 5, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs7667 : b7667.2.all (fun w => decide (numericShortKey w = b7667.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7667 : (mixedCheck b7667 || distinguishes numericPairs b7667) = true := by
  rw [show mixedCheck b7667 = true from (numericMixedCheck_eq b7667).symm.trans (by decide +kernel : numericMixedCheck b7667 = true), Bool.true_or]

private theorem pass7667 : (mixedCheck b7667 || distinguishes numericPairs b7667 || distinguishes area38Feature b7667) = true := by
  rw [baseline7667, Bool.true_or]

def b7668 : Bucket := ([5234, 369, 1319], [[7, 7, 6, 5, 5, 3, 2, 2, 1]])

private theorem hs7668 : b7668.2.all (fun w => decide (numericShortKey w = b7668.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7668 : (mixedCheck b7668 || distinguishes numericPairs b7668) = true := by
  rw [show mixedCheck b7668 = true from (numericMixedCheck_eq b7668).symm.trans (by decide +kernel : numericMixedCheck b7668 = true), Bool.true_or]

private theorem pass7668 : (mixedCheck b7668 || distinguishes numericPairs b7668 || distinguishes area38Feature b7668) = true := by
  rw [baseline7668, Bool.true_or]

def b7669 : Bucket := ([5234, 372, 1376], [[8, 5, 5, 4, 4, 4, 4, 1, 1, 1, 1]])

private theorem hs7669 : b7669.2.all (fun w => decide (numericShortKey w = b7669.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7669 : (mixedCheck b7669 || distinguishes numericPairs b7669) = true := by
  rw [show mixedCheck b7669 = true from (numericMixedCheck_eq b7669).symm.trans (by decide +kernel : numericMixedCheck b7669 = true), Bool.true_or]

private theorem pass7669 : (mixedCheck b7669 || distinguishes numericPairs b7669 || distinguishes area38Feature b7669) = true := by
  rw [baseline7669, Bool.true_or]

def b7670 : Bucket := ([5234, 376, 1354], [[8, 8, 5, 5, 4, 3, 3, 2], [8, 8, 7, 5, 4, 2, 2, 2]])

private theorem hs7670 : b7670.2.all (fun w => decide (numericShortKey w = b7670.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7670 : (mixedCheck b7670 || distinguishes numericPairs b7670) = true := by
  rw [show mixedCheck b7670 = true from (numericMixedCheck_eq b7670).symm.trans (by decide +kernel : numericMixedCheck b7670 = true), Bool.true_or]

private theorem pass7670 : (mixedCheck b7670 || distinguishes numericPairs b7670 || distinguishes area38Feature b7670) = true := by
  rw [baseline7670, Bool.true_or]

def b7671 : Bucket := ([5234, 426, 1696], [[13, 8, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7671 : b7671.2.all (fun w => decide (numericShortKey w = b7671.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7671 : (mixedCheck b7671 || distinguishes numericPairs b7671) = true := by
  rw [show mixedCheck b7671 = true from (numericMixedCheck_eq b7671).symm.trans (by decide +kernel : numericMixedCheck b7671 = true), Bool.true_or]

private theorem pass7671 : (mixedCheck b7671 || distinguishes numericPairs b7671 || distinguishes area38Feature b7671) = true := by
  rw [baseline7671, Bool.true_or]

def b7672 : Bucket := ([5235, 379, 1406], [[9, 5, 5, 5, 4, 4, 2, 2, 2], [9, 9, 6, 6, 4, 1, 1, 1, 1]])

private theorem hs7672 : b7672.2.all (fun w => decide (numericShortKey w = b7672.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7672 : (mixedCheck b7672 || distinguishes numericPairs b7672) = true := by
  rw [show mixedCheck b7672 = true from (numericMixedCheck_eq b7672).symm.trans (by decide +kernel : numericMixedCheck b7672 = true), Bool.true_or]

private theorem pass7672 : (mixedCheck b7672 || distinguishes numericPairs b7672 || distinguishes area38Feature b7672) = true := by
  rw [baseline7672, Bool.true_or]

def b7673 : Bucket := ([5235, 390, 1447], [[7, 5, 4, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7673 : b7673.2.all (fun w => decide (numericShortKey w = b7673.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7673 : (mixedCheck b7673 || distinguishes numericPairs b7673) = true := by
  rw [show mixedCheck b7673 = true from (numericMixedCheck_eq b7673).symm.trans (by decide +kernel : numericMixedCheck b7673 = true), Bool.true_or]

private theorem pass7673 : (mixedCheck b7673 || distinguishes numericPairs b7673 || distinguishes area38Feature b7673) = true := by
  rw [baseline7673, Bool.true_or]

def b7674 : Bucket := ([5235, 411, 1556], [[8, 7, 6, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7674 : b7674.2.all (fun w => decide (numericShortKey w = b7674.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7674 : (mixedCheck b7674 || distinguishes numericPairs b7674) = true := by
  rw [show mixedCheck b7674 = true from (numericMixedCheck_eq b7674).symm.trans (by decide +kernel : numericMixedCheck b7674 = true), Bool.true_or]

private theorem pass7674 : (mixedCheck b7674 || distinguishes numericPairs b7674 || distinguishes area38Feature b7674) = true := by
  rw [baseline7674, Bool.true_or]

def b7675 : Bucket := ([5235, 423, 1684], [[11, 9, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7675 : b7675.2.all (fun w => decide (numericShortKey w = b7675.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7675 : (mixedCheck b7675 || distinguishes numericPairs b7675) = true := by
  rw [show mixedCheck b7675 = true from (numericMixedCheck_eq b7675).symm.trans (by decide +kernel : numericMixedCheck b7675 = true), Bool.true_or]

private theorem pass7675 : (mixedCheck b7675 || distinguishes numericPairs b7675 || distinguishes area38Feature b7675) = true := by
  rw [baseline7675, Bool.true_or]

def b7676 : Bucket := ([5236, 384, 1394], [[7, 7, 6, 4, 4, 2, 2, 2, 2, 2]])

private theorem hs7676 : b7676.2.all (fun w => decide (numericShortKey w = b7676.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7676 : (mixedCheck b7676 || distinguishes numericPairs b7676) = true := by
  rw [show mixedCheck b7676 = true from (numericMixedCheck_eq b7676).symm.trans (by decide +kernel : numericMixedCheck b7676 = true), Bool.true_or]

private theorem pass7676 : (mixedCheck b7676 || distinguishes numericPairs b7676 || distinguishes area38Feature b7676) = true := by
  rw [baseline7676, Bool.true_or]

def b7677 : Bucket := ([5238, 380, 1387], [[7, 6, 5, 3, 3, 3, 3, 2, 2, 2, 2]])

private theorem hs7677 : b7677.2.all (fun w => decide (numericShortKey w = b7677.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7677 : (mixedCheck b7677 || distinguishes numericPairs b7677) = true := by
  rw [show mixedCheck b7677 = true from (numericMixedCheck_eq b7677).symm.trans (by decide +kernel : numericMixedCheck b7677 = true), Bool.true_or]

private theorem pass7677 : (mixedCheck b7677 || distinguishes numericPairs b7677 || distinguishes area38Feature b7677) = true := by
  rw [baseline7677, Bool.true_or]

def b7678 : Bucket := ([5240, 379, 1398], [[7, 5, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs7678 : b7678.2.all (fun w => decide (numericShortKey w = b7678.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7678 : (mixedCheck b7678 || distinguishes numericPairs b7678) = true := by
  rw [show mixedCheck b7678 = true from (numericMixedCheck_eq b7678).symm.trans (by decide +kernel : numericMixedCheck b7678 = true), Bool.true_or]

private theorem pass7678 : (mixedCheck b7678 || distinguishes numericPairs b7678 || distinguishes area38Feature b7678) = true := by
  rw [baseline7678, Bool.true_or]

def b7679 : Bucket := ([5240, 380, 1369], [[7, 7, 6, 6, 3, 2, 2, 2, 2, 1]])

private theorem hs7679 : b7679.2.all (fun w => decide (numericShortKey w = b7679.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline7679 : (mixedCheck b7679 || distinguishes numericPairs b7679) = true := by
  rw [show mixedCheck b7679 = true from (numericMixedCheck_eq b7679).symm.trans (by decide +kernel : numericMixedCheck b7679 = true), Bool.true_or]

private theorem pass7679 : (mixedCheck b7679 || distinguishes numericPairs b7679 || distinguishes area38Feature b7679) = true := by
  rw [baseline7679, Bool.true_or]

def chunk59 : List Bucket := [b7552, b7553, b7554, b7555, b7556, b7557, b7558, b7559, b7560, b7561, b7562, b7563, b7564, b7565, b7566, b7567, b7568, b7569, b7570, b7571, b7572, b7573, b7574, b7575, b7576, b7577, b7578, b7579, b7580, b7581, b7582, b7583, b7584, b7585, b7586, b7587, b7588, b7589, b7590, b7591, b7592, b7593, b7594, b7595, b7596, b7597, b7598, b7599, b7600, b7601, b7602, b7603, b7604, b7605, b7606, b7607, b7608, b7609, b7610, b7611, b7612, b7613, b7614, b7615, b7616, b7617, b7618, b7619, b7620, b7621, b7622, b7623, b7624, b7625, b7626, b7627, b7628, b7629, b7630, b7631, b7632, b7633, b7634, b7635, b7636, b7637, b7638, b7639, b7640, b7641, b7642, b7643, b7644, b7645, b7646, b7647, b7648, b7649, b7650, b7651, b7652, b7653, b7654, b7655, b7656, b7657, b7658, b7659, b7660, b7661, b7662, b7663, b7664, b7665, b7666, b7667, b7668, b7669, b7670, b7671, b7672, b7673, b7674, b7675, b7676, b7677, b7678, b7679]

theorem chunk59_checks : chunk59.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes area38Feature g) = true := by
  simp only [chunk59, List.all_cons, List.all_nil, Bool.true_and, pass7552, pass7553, pass7554, pass7555, pass7556, pass7557, pass7558, pass7559, pass7560, pass7561, pass7562, pass7563, pass7564, pass7565, pass7566, pass7567, pass7568, pass7569, pass7570, pass7571, pass7572, pass7573, pass7574, pass7575, pass7576, pass7577, pass7578, pass7579, pass7580, pass7581, pass7582, pass7583, pass7584, pass7585, pass7586, pass7587, pass7588, pass7589, pass7590, pass7591, pass7592, pass7593, pass7594, pass7595, pass7596, pass7597, pass7598, pass7599, pass7600, pass7601, pass7602, pass7603, pass7604, pass7605, pass7606, pass7607, pass7608, pass7609, pass7610, pass7611, pass7612, pass7613, pass7614, pass7615, pass7616, pass7617, pass7618, pass7619, pass7620, pass7621, pass7622, pass7623, pass7624, pass7625, pass7626, pass7627, pass7628, pass7629, pass7630, pass7631, pass7632, pass7633, pass7634, pass7635, pass7636, pass7637, pass7638, pass7639, pass7640, pass7641, pass7642, pass7643, pass7644, pass7645, pass7646, pass7647, pass7648, pass7649, pass7650, pass7651, pass7652, pass7653, pass7654, pass7655, pass7656, pass7657, pass7658, pass7659, pass7660, pass7661, pass7662, pass7663, pass7664, pass7665, pass7666, pass7667, pass7668, pass7669, pass7670, pass7671, pass7672, pass7673, pass7674, pass7675, pass7676, pass7677, pass7678, pass7679]

theorem chunk59_keys : chunk59.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk59, List.all_cons, List.all_nil, Bool.true_and, hs7552, hs7553, hs7554, hs7555, hs7556, hs7557, hs7558, hs7559, hs7560, hs7561, hs7562, hs7563, hs7564, hs7565, hs7566, hs7567, hs7568, hs7569, hs7570, hs7571, hs7572, hs7573, hs7574, hs7575, hs7576, hs7577, hs7578, hs7579, hs7580, hs7581, hs7582, hs7583, hs7584, hs7585, hs7586, hs7587, hs7588, hs7589, hs7590, hs7591, hs7592, hs7593, hs7594, hs7595, hs7596, hs7597, hs7598, hs7599, hs7600, hs7601, hs7602, hs7603, hs7604, hs7605, hs7606, hs7607, hs7608, hs7609, hs7610, hs7611, hs7612, hs7613, hs7614, hs7615, hs7616, hs7617, hs7618, hs7619, hs7620, hs7621, hs7622, hs7623, hs7624, hs7625, hs7626, hs7627, hs7628, hs7629, hs7630, hs7631, hs7632, hs7633, hs7634, hs7635, hs7636, hs7637, hs7638, hs7639, hs7640, hs7641, hs7642, hs7643, hs7644, hs7645, hs7646, hs7647, hs7648, hs7649, hs7650, hs7651, hs7652, hs7653, hs7654, hs7655, hs7656, hs7657, hs7658, hs7659, hs7660, hs7661, hs7662, hs7663, hs7664, hs7665, hs7666, hs7667, hs7668, hs7669, hs7670, hs7671, hs7672, hs7673, hs7674, hs7675, hs7676, hs7677, hs7678, hs7679]

end AllDiagrams.NumericCompact38
