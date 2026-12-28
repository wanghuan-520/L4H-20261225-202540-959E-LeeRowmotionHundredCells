import Area38Feature

import ListCornerPeriodComparison

import MemoKey

namespace AllDiagrams.NumericCompact38

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b12544 : Bucket := ([8137, 413, 1736], [[9, 8, 4, 4, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs12544 : b12544.2.all (fun w => decide (numericShortKey w = b12544.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12544 : (mixedCheck b12544 || distinguishes numericPairs b12544) = true := by
  rw [show mixedCheck b12544 = true from (numericMixedCheck_eq b12544).symm.trans (by decide +kernel : numericMixedCheck b12544 = true), Bool.true_or]

private theorem pass12544 : (mixedCheck b12544 || distinguishes numericPairs b12544 || distinguishes area38Feature b12544) = true := by
  rw [baseline12544, Bool.true_or]

def b12545 : Bucket := ([8138, 419, 1803], [[11, 5, 5, 4, 3, 3, 2, 2, 1, 1, 1], [11, 8, 6, 4, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs12545 : b12545.2.all (fun w => decide (numericShortKey w = b12545.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12545 : (mixedCheck b12545 || distinguishes numericPairs b12545) = true := by
  rw [show mixedCheck b12545 = true from (numericMixedCheck_eq b12545).symm.trans (by decide +kernel : numericMixedCheck b12545 = true), Bool.true_or]

private theorem pass12545 : (mixedCheck b12545 || distinguishes numericPairs b12545 || distinguishes area38Feature b12545) = true := by
  rw [baseline12545, Bool.true_or]

def b12546 : Bucket := ([8139, 405, 1680], [[8, 6, 5, 5, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs12546 : b12546.2.all (fun w => decide (numericShortKey w = b12546.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12546 : (mixedCheck b12546 || distinguishes numericPairs b12546) = true := by
  rw [show mixedCheck b12546 = true from (numericMixedCheck_eq b12546).symm.trans (by decide +kernel : numericMixedCheck b12546 = true), Bool.true_or]

private theorem pass12546 : (mixedCheck b12546 || distinguishes numericPairs b12546 || distinguishes area38Feature b12546) = true := by
  rw [baseline12546, Bool.true_or]

def b12547 : Bucket := ([8139, 419, 1780], [[9, 8, 5, 4, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs12547 : b12547.2.all (fun w => decide (numericShortKey w = b12547.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12547 : (mixedCheck b12547 || distinguishes numericPairs b12547) = true := by
  rw [show mixedCheck b12547 = true from (numericMixedCheck_eq b12547).symm.trans (by decide +kernel : numericMixedCheck b12547 = true), Bool.true_or]

private theorem pass12547 : (mixedCheck b12547 || distinguishes numericPairs b12547 || distinguishes area38Feature b12547) = true := by
  rw [baseline12547, Bool.true_or]

def b12548 : Bucket := ([8145, 430, 1888], [[11, 6, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12548 : b12548.2.all (fun w => decide (numericShortKey w = b12548.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12548 : (mixedCheck b12548 || distinguishes numericPairs b12548) = true := by
  rw [show mixedCheck b12548 = true from (numericMixedCheck_eq b12548).symm.trans (by decide +kernel : numericMixedCheck b12548 = true), Bool.true_or]

private theorem pass12548 : (mixedCheck b12548 || distinguishes numericPairs b12548 || distinguishes area38Feature b12548) = true := by
  rw [baseline12548, Bool.true_or]

def b12549 : Bucket := ([8145, 431, 1892], [[12, 6, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1], [12, 8, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12549 : b12549.2.all (fun w => decide (numericShortKey w = b12549.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12549 : (mixedCheck b12549 || distinguishes numericPairs b12549) = true := by
  rw [show mixedCheck b12549 = true from (numericMixedCheck_eq b12549).symm.trans (by decide +kernel : numericMixedCheck b12549 = true), Bool.true_or]

private theorem pass12549 : (mixedCheck b12549 || distinguishes numericPairs b12549 || distinguishes area38Feature b12549) = true := by
  rw [baseline12549, Bool.true_or]

def b12550 : Bucket := ([8146, 420, 1810], [[10, 6, 6, 3, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs12550 : b12550.2.all (fun w => decide (numericShortKey w = b12550.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12550 : (mixedCheck b12550 || distinguishes numericPairs b12550) = true := by
  rw [show mixedCheck b12550 = true from (numericMixedCheck_eq b12550).symm.trans (by decide +kernel : numericMixedCheck b12550 = true), Bool.true_or]

private theorem pass12550 : (mixedCheck b12550 || distinguishes numericPairs b12550 || distinguishes area38Feature b12550) = true := by
  rw [baseline12550, Bool.true_or]

def b12551 : Bucket := ([8147, 409, 1721], [[9, 7, 4, 4, 4, 3, 2, 2, 1, 1, 1]])

private theorem hs12551 : b12551.2.all (fun w => decide (numericShortKey w = b12551.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12551 : (mixedCheck b12551 || distinguishes numericPairs b12551) = true := by
  rw [show mixedCheck b12551 = true from (numericMixedCheck_eq b12551).symm.trans (by decide +kernel : numericMixedCheck b12551 = true), Bool.true_or]

private theorem pass12551 : (mixedCheck b12551 || distinguishes numericPairs b12551 || distinguishes area38Feature b12551) = true := by
  rw [baseline12551, Bool.true_or]

def b12552 : Bucket := ([8147, 420, 1805], [[9, 6, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12552 : b12552.2.all (fun w => decide (numericShortKey w = b12552.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12552 : (mixedCheck b12552 || distinguishes numericPairs b12552) = true := by
  rw [show mixedCheck b12552 = true from (numericMixedCheck_eq b12552).symm.trans (by decide +kernel : numericMixedCheck b12552 = true), Bool.true_or]

private theorem pass12552 : (mixedCheck b12552 || distinguishes numericPairs b12552 || distinguishes area38Feature b12552) = true := by
  rw [baseline12552, Bool.true_or]

def b12553 : Bucket := ([8151, 393, 1589], [[9, 7, 6, 5, 4, 3, 2, 1, 1]])

private theorem hs12553 : b12553.2.all (fun w => decide (numericShortKey w = b12553.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12553 : (mixedCheck b12553 || distinguishes numericPairs b12553) = true := by
  rw [show mixedCheck b12553 = true from (numericMixedCheck_eq b12553).symm.trans (by decide +kernel : numericMixedCheck b12553 = true), Bool.true_or]

private theorem pass12553 : (mixedCheck b12553 || distinguishes numericPairs b12553 || distinguishes area38Feature b12553) = true := by
  rw [baseline12553, Bool.true_or]

def b12554 : Bucket := ([8151, 412, 1731], [[10, 7, 4, 4, 3, 3, 2, 2, 2, 1], [10, 9, 6, 4, 2, 2, 2, 1, 1, 1]])

private theorem hs12554 : b12554.2.all (fun w => decide (numericShortKey w = b12554.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12554 : (mixedCheck b12554 || distinguishes numericPairs b12554) = true := by
  rw [show mixedCheck b12554 = true from (numericMixedCheck_eq b12554).symm.trans (by decide +kernel : numericMixedCheck b12554 = true), Bool.true_or]

private theorem pass12554 : (mixedCheck b12554 || distinguishes numericPairs b12554 || distinguishes area38Feature b12554) = true := by
  rw [baseline12554, Bool.true_or]

def b12555 : Bucket := ([8151, 413, 1753], [[10, 6, 5, 3, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs12555 : b12555.2.all (fun w => decide (numericShortKey w = b12555.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12555 : (mixedCheck b12555 || distinguishes numericPairs b12555) = true := by
  rw [show mixedCheck b12555 = true from (numericMixedCheck_eq b12555).symm.trans (by decide +kernel : numericMixedCheck b12555 = true), Bool.true_or]

private theorem pass12555 : (mixedCheck b12555 || distinguishes numericPairs b12555 || distinguishes area38Feature b12555) = true := by
  rw [baseline12555, Bool.true_or]

def b12556 : Bucket := ([8151, 421, 1805], [[10, 6, 5, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12556 : b12556.2.all (fun w => decide (numericShortKey w = b12556.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12556 : (mixedCheck b12556 || distinguishes numericPairs b12556) = true := by
  rw [show mixedCheck b12556 = true from (numericMixedCheck_eq b12556).symm.trans (by decide +kernel : numericMixedCheck b12556 = true), Bool.true_or]

private theorem pass12556 : (mixedCheck b12556 || distinguishes numericPairs b12556 || distinguishes area38Feature b12556) = true := by
  rw [baseline12556, Bool.true_or]

def b12557 : Bucket := ([8152, 416, 1777], [[9, 6, 4, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs12557 : b12557.2.all (fun w => decide (numericShortKey w = b12557.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12557 : (mixedCheck b12557 || distinguishes numericPairs b12557) = true := by
  rw [show mixedCheck b12557 = true from (numericMixedCheck_eq b12557).symm.trans (by decide +kernel : numericMixedCheck b12557 = true), Bool.true_or]

private theorem pass12557 : (mixedCheck b12557 || distinguishes numericPairs b12557 || distinguishes area38Feature b12557) = true := by
  rw [baseline12557, Bool.true_or]

def b12558 : Bucket := ([8154, 426, 1850], [[10, 6, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12558 : b12558.2.all (fun w => decide (numericShortKey w = b12558.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12558 : (mixedCheck b12558 || distinguishes numericPairs b12558) = true := by
  rw [show mixedCheck b12558 = true from (numericMixedCheck_eq b12558).symm.trans (by decide +kernel : numericMixedCheck b12558 = true), Bool.true_or]

private theorem pass12558 : (mixedCheck b12558 || distinguishes numericPairs b12558 || distinguishes area38Feature b12558) = true := by
  rw [baseline12558, Bool.true_or]

def b12559 : Bucket := ([8154, 429, 1864], [[10, 6, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12559 : b12559.2.all (fun w => decide (numericShortKey w = b12559.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12559 : (mixedCheck b12559 || distinguishes numericPairs b12559) = true := by
  rw [show mixedCheck b12559 = true from (numericMixedCheck_eq b12559).symm.trans (by decide +kernel : numericMixedCheck b12559 = true), Bool.true_or]

private theorem pass12559 : (mixedCheck b12559 || distinguishes numericPairs b12559 || distinguishes area38Feature b12559) = true := by
  rw [baseline12559, Bool.true_or]

def b12560 : Bucket := ([8155, 407, 1681], [[9, 9, 6, 4, 3, 2, 2, 1, 1, 1]])

private theorem hs12560 : b12560.2.all (fun w => decide (numericShortKey w = b12560.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12560 : (mixedCheck b12560 || distinguishes numericPairs b12560) = true := by
  rw [show mixedCheck b12560 = true from (numericMixedCheck_eq b12560).symm.trans (by decide +kernel : numericMixedCheck b12560 = true), Bool.true_or]

private theorem pass12560 : (mixedCheck b12560 || distinguishes numericPairs b12560 || distinguishes area38Feature b12560) = true := by
  rw [baseline12560, Bool.true_or]

def b12561 : Bucket := ([8155, 420, 1788], [[9, 7, 6, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12561 : b12561.2.all (fun w => decide (numericShortKey w = b12561.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12561 : (mixedCheck b12561 || distinguishes numericPairs b12561) = true := by
  rw [show mixedCheck b12561 = true from (numericMixedCheck_eq b12561).symm.trans (by decide +kernel : numericMixedCheck b12561 = true), Bool.true_or]

private theorem pass12561 : (mixedCheck b12561 || distinguishes numericPairs b12561 || distinguishes area38Feature b12561) = true := by
  rw [baseline12561, Bool.true_or]

def b12562 : Bucket := ([8155, 437, 1924], [[13, 6, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1], [13, 7, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12562 : b12562.2.all (fun w => decide (numericShortKey w = b12562.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12562 : (mixedCheck b12562 || distinguishes numericPairs b12562) = true := by
  rw [show mixedCheck b12562 = true from (numericMixedCheck_eq b12562).symm.trans (by decide +kernel : numericMixedCheck b12562 = true), Bool.true_or]

private theorem pass12562 : (mixedCheck b12562 || distinguishes numericPairs b12562 || distinguishes area38Feature b12562) = true := by
  rw [baseline12562, Bool.true_or]

def b12563 : Bucket := ([8157, 432, 1893], [[11, 6, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12563 : b12563.2.all (fun w => decide (numericShortKey w = b12563.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12563 : (mixedCheck b12563 || distinguishes numericPairs b12563) = true := by
  rw [show mixedCheck b12563 = true from (numericMixedCheck_eq b12563).symm.trans (by decide +kernel : numericMixedCheck b12563 = true), Bool.true_or]

private theorem pass12563 : (mixedCheck b12563 || distinguishes numericPairs b12563 || distinguishes area38Feature b12563) = true := by
  rw [baseline12563, Bool.true_or]

def b12564 : Bucket := ([8157, 434, 1899], [[12, 8, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12564 : b12564.2.all (fun w => decide (numericShortKey w = b12564.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12564 : (mixedCheck b12564 || distinguishes numericPairs b12564) = true := by
  rw [show mixedCheck b12564 = true from (numericMixedCheck_eq b12564).symm.trans (by decide +kernel : numericMixedCheck b12564 = true), Bool.true_or]

private theorem pass12564 : (mixedCheck b12564 || distinguishes numericPairs b12564 || distinguishes area38Feature b12564) = true := by
  rw [baseline12564, Bool.true_or]

def b12565 : Bucket := ([8158, 402, 1650], [[9, 7, 7, 4, 3, 3, 2, 1, 1, 1]])

private theorem hs12565 : b12565.2.all (fun w => decide (numericShortKey w = b12565.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12565 : (mixedCheck b12565 || distinguishes numericPairs b12565) = true := by
  rw [show mixedCheck b12565 = true from (numericMixedCheck_eq b12565).symm.trans (by decide +kernel : numericMixedCheck b12565 = true), Bool.true_or]

private theorem pass12565 : (mixedCheck b12565 || distinguishes numericPairs b12565 || distinguishes area38Feature b12565) = true := by
  rw [baseline12565, Bool.true_or]

def b12566 : Bucket := ([8159, 411, 1720], [[10, 6, 6, 4, 3, 2, 2, 2, 2, 1], [10, 9, 5, 4, 3, 3, 1, 1, 1, 1]])

private theorem hs12566 : b12566.2.all (fun w => decide (numericShortKey w = b12566.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12566 : (mixedCheck b12566 || distinguishes numericPairs b12566) = true := by
  rw [show mixedCheck b12566 = true from (numericMixedCheck_eq b12566).symm.trans (by decide +kernel : numericMixedCheck b12566 = true), Bool.true_or]

private theorem pass12566 : (mixedCheck b12566 || distinguishes numericPairs b12566 || distinguishes area38Feature b12566) = true := by
  rw [baseline12566, Bool.true_or]

def b12567 : Bucket := ([8160, 421, 1808], [[10, 6, 5, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12567 : b12567.2.all (fun w => decide (numericShortKey w = b12567.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12567 : (mixedCheck b12567 || distinguishes numericPairs b12567) = true := by
  rw [show mixedCheck b12567 = true from (numericMixedCheck_eq b12567).symm.trans (by decide +kernel : numericMixedCheck b12567 = true), Bool.true_or]

private theorem pass12567 : (mixedCheck b12567 || distinguishes numericPairs b12567 || distinguishes area38Feature b12567) = true := by
  rw [baseline12567, Bool.true_or]

def b12568 : Bucket := ([8165, 426, 1844], [[11, 6, 5, 3, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs12568 : b12568.2.all (fun w => decide (numericShortKey w = b12568.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12568 : (mixedCheck b12568 || distinguishes numericPairs b12568) = true := by
  rw [show mixedCheck b12568 = true from (numericMixedCheck_eq b12568).symm.trans (by decide +kernel : numericMixedCheck b12568 = true), Bool.true_or]

private theorem pass12568 : (mixedCheck b12568 || distinguishes numericPairs b12568 || distinguishes area38Feature b12568) = true := by
  rw [baseline12568, Bool.true_or]

def b12569 : Bucket := ([8168, 409, 1708], [[8, 7, 5, 4, 4, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs12569 : b12569.2.all (fun w => decide (numericShortKey w = b12569.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12569 : (mixedCheck b12569 || distinguishes numericPairs b12569) = true := by
  rw [show mixedCheck b12569 = true from (numericMixedCheck_eq b12569).symm.trans (by decide +kernel : numericMixedCheck b12569 = true), Bool.true_or]

private theorem pass12569 : (mixedCheck b12569 || distinguishes numericPairs b12569 || distinguishes area38Feature b12569) = true := by
  rw [baseline12569, Bool.true_or]

def b12570 : Bucket := ([8174, 408, 1701], [[9, 6, 5, 5, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs12570 : b12570.2.all (fun w => decide (numericShortKey w = b12570.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12570 : (mixedCheck b12570 || distinguishes numericPairs b12570) = true := by
  rw [show mixedCheck b12570 = true from (numericMixedCheck_eq b12570).symm.trans (by decide +kernel : numericMixedCheck b12570 = true), Bool.true_or]

private theorem pass12570 : (mixedCheck b12570 || distinguishes numericPairs b12570 || distinguishes area38Feature b12570) = true := by
  rw [baseline12570, Bool.true_or]

def b12571 : Bucket := ([8175, 429, 1864], [[10, 7, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12571 : b12571.2.all (fun w => decide (numericShortKey w = b12571.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12571 : (mixedCheck b12571 || distinguishes numericPairs b12571) = true := by
  rw [show mixedCheck b12571 = true from (numericMixedCheck_eq b12571).symm.trans (by decide +kernel : numericMixedCheck b12571 = true), Bool.true_or]

private theorem pass12571 : (mixedCheck b12571 || distinguishes numericPairs b12571 || distinguishes area38Feature b12571) = true := by
  rw [baseline12571, Bool.true_or]

def b12572 : Bucket := ([8177, 419, 1781], [[10, 9, 4, 4, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs12572 : b12572.2.all (fun w => decide (numericShortKey w = b12572.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12572 : (mixedCheck b12572 || distinguishes numericPairs b12572) = true := by
  rw [show mixedCheck b12572 = true from (numericMixedCheck_eq b12572).symm.trans (by decide +kernel : numericMixedCheck b12572 = true), Bool.true_or]

private theorem pass12572 : (mixedCheck b12572 || distinguishes numericPairs b12572 || distinguishes area38Feature b12572) = true := by
  rw [baseline12572, Bool.true_or]

def b12573 : Bucket := ([8179, 432, 1890], [[11, 6, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12573 : b12573.2.all (fun w => decide (numericShortKey w = b12573.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12573 : (mixedCheck b12573 || distinguishes numericPairs b12573) = true := by
  rw [show mixedCheck b12573 = true from (numericMixedCheck_eq b12573).symm.trans (by decide +kernel : numericMixedCheck b12573 = true), Bool.true_or]

private theorem pass12573 : (mixedCheck b12573 || distinguishes numericPairs b12573 || distinguishes area38Feature b12573) = true := by
  rw [baseline12573, Bool.true_or]

def b12574 : Bucket := ([8181, 415, 1738], [[10, 8, 5, 3, 3, 2, 2, 2, 2, 1], [10, 9, 5, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs12574 : b12574.2.all (fun w => decide (numericShortKey w = b12574.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12574 : (mixedCheck b12574 || distinguishes numericPairs b12574) = true := by
  rw [show mixedCheck b12574 = true from (numericMixedCheck_eq b12574).symm.trans (by decide +kernel : numericMixedCheck b12574 = true), Bool.true_or]

private theorem pass12574 : (mixedCheck b12574 || distinguishes numericPairs b12574 || distinguishes area38Feature b12574) = true := by
  rw [baseline12574, Bool.true_or]

def b12575 : Bucket := ([8181, 433, 1894], [[11, 7, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12575 : b12575.2.all (fun w => decide (numericShortKey w = b12575.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12575 : (mixedCheck b12575 || distinguishes numericPairs b12575) = true := by
  rw [show mixedCheck b12575 = true from (numericMixedCheck_eq b12575).symm.trans (by decide +kernel : numericMixedCheck b12575 = true), Bool.true_or]

private theorem pass12575 : (mixedCheck b12575 || distinguishes numericPairs b12575 || distinguishes area38Feature b12575) = true := by
  rw [baseline12575, Bool.true_or]

def b12576 : Bucket := ([8184, 425, 1841], [[11, 8, 4, 4, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs12576 : b12576.2.all (fun w => decide (numericShortKey w = b12576.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12576 : (mixedCheck b12576 || distinguishes numericPairs b12576) = true := by
  rw [show mixedCheck b12576 = true from (numericMixedCheck_eq b12576).symm.trans (by decide +kernel : numericMixedCheck b12576 = true), Bool.true_or]

private theorem pass12576 : (mixedCheck b12576 || distinguishes numericPairs b12576 || distinguishes area38Feature b12576) = true := by
  rw [baseline12576, Bool.true_or]

def b12577 : Bucket := ([8185, 410, 1728], [[10, 7, 4, 4, 4, 3, 2, 2, 1, 1], [10, 8, 6, 5, 2, 2, 2, 1, 1, 1]])

private theorem hs12577 : b12577.2.all (fun w => decide (numericShortKey w = b12577.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12577 : (mixedCheck b12577 || distinguishes numericPairs b12577) = true := by
  rw [show mixedCheck b12577 = true from (numericMixedCheck_eq b12577).symm.trans (by decide +kernel : numericMixedCheck b12577 = true), Bool.true_or]

private theorem pass12577 : (mixedCheck b12577 || distinguishes numericPairs b12577 || distinguishes area38Feature b12577) = true := by
  rw [baseline12577, Bool.true_or]

def b12578 : Bucket := ([8185, 414, 1739], [[9, 8, 6, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs12578 : b12578.2.all (fun w => decide (numericShortKey w = b12578.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12578 : (mixedCheck b12578 || distinguishes numericPairs b12578) = true := by
  rw [show mixedCheck b12578 = true from (numericMixedCheck_eq b12578).symm.trans (by decide +kernel : numericMixedCheck b12578 = true), Bool.true_or]

private theorem pass12578 : (mixedCheck b12578 || distinguishes numericPairs b12578 || distinguishes area38Feature b12578) = true := by
  rw [baseline12578, Bool.true_or]

def b12579 : Bucket := ([8186, 415, 1760], [[10, 7, 7, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs12579 : b12579.2.all (fun w => decide (numericShortKey w = b12579.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12579 : (mixedCheck b12579 || distinguishes numericPairs b12579) = true := by
  rw [show mixedCheck b12579 = true from (numericMixedCheck_eq b12579).symm.trans (by decide +kernel : numericMixedCheck b12579 = true), Bool.true_or]

private theorem pass12579 : (mixedCheck b12579 || distinguishes numericPairs b12579 || distinguishes area38Feature b12579) = true := by
  rw [baseline12579, Bool.true_or]

def b12580 : Bucket := ([8186, 416, 1777], [[10, 6, 6, 3, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs12580 : b12580.2.all (fun w => decide (numericShortKey w = b12580.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12580 : (mixedCheck b12580 || distinguishes numericPairs b12580) = true := by
  rw [show mixedCheck b12580 = true from (numericMixedCheck_eq b12580).symm.trans (by decide +kernel : numericMixedCheck b12580 = true), Bool.true_or]

private theorem pass12580 : (mixedCheck b12580 || distinguishes numericPairs b12580 || distinguishes area38Feature b12580) = true := by
  rw [baseline12580, Bool.true_or]

def b12581 : Bucket := ([8186, 424, 1818], [[9, 7, 5, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12581 : b12581.2.all (fun w => decide (numericShortKey w = b12581.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12581 : (mixedCheck b12581 || distinguishes numericPairs b12581) = true := by
  rw [show mixedCheck b12581 = true from (numericMixedCheck_eq b12581).symm.trans (by decide +kernel : numericMixedCheck b12581 = true), Bool.true_or]

private theorem pass12581 : (mixedCheck b12581 || distinguishes numericPairs b12581 || distinguishes area38Feature b12581) = true := by
  rw [baseline12581, Bool.true_or]

def b12582 : Bucket := ([8188, 402, 1654], [[9, 7, 6, 4, 3, 3, 3, 1, 1, 1]])

private theorem hs12582 : b12582.2.all (fun w => decide (numericShortKey w = b12582.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12582 : (mixedCheck b12582 || distinguishes numericPairs b12582) = true := by
  rw [show mixedCheck b12582 = true from (numericMixedCheck_eq b12582).symm.trans (by decide +kernel : numericMixedCheck b12582 = true), Bool.true_or]

private theorem pass12582 : (mixedCheck b12582 || distinguishes numericPairs b12582 || distinguishes area38Feature b12582) = true := by
  rw [baseline12582, Bool.true_or]

def b12583 : Bucket := ([8191, 407, 1707], [[10, 6, 5, 5, 4, 2, 2, 2, 1, 1], [10, 8, 5, 5, 4, 2, 1, 1, 1, 1]])

private theorem hs12583 : b12583.2.all (fun w => decide (numericShortKey w = b12583.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12583 : (mixedCheck b12583 || distinguishes numericPairs b12583) = true := by
  rw [show mixedCheck b12583 = true from (numericMixedCheck_eq b12583).symm.trans (by decide +kernel : numericMixedCheck b12583 = true), Bool.true_or]

private theorem pass12583 : (mixedCheck b12583 || distinguishes numericPairs b12583 || distinguishes area38Feature b12583) = true := by
  rw [baseline12583, Bool.true_or]

def b12584 : Bucket := ([8191, 423, 1838], [[10, 5, 5, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12584 : b12584.2.all (fun w => decide (numericShortKey w = b12584.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12584 : (mixedCheck b12584 || distinguishes numericPairs b12584) = true := by
  rw [show mixedCheck b12584 = true from (numericMixedCheck_eq b12584).symm.trans (by decide +kernel : numericMixedCheck b12584 = true), Bool.true_or]

private theorem pass12584 : (mixedCheck b12584 || distinguishes numericPairs b12584 || distinguishes area38Feature b12584) = true := by
  rw [baseline12584, Bool.true_or]

def b12585 : Bucket := ([8192, 408, 1712], [[9, 6, 6, 4, 4, 2, 2, 2, 1, 1, 1]])

private theorem hs12585 : b12585.2.all (fun w => decide (numericShortKey w = b12585.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12585 : (mixedCheck b12585 || distinguishes numericPairs b12585) = true := by
  rw [show mixedCheck b12585 = true from (numericMixedCheck_eq b12585).symm.trans (by decide +kernel : numericMixedCheck b12585 = true), Bool.true_or]

private theorem pass12585 : (mixedCheck b12585 || distinguishes numericPairs b12585 || distinguishes area38Feature b12585) = true := by
  rw [baseline12585, Bool.true_or]

def b12586 : Bucket := ([8192, 421, 1812], [[10, 6, 5, 4, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs12586 : b12586.2.all (fun w => decide (numericShortKey w = b12586.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12586 : (mixedCheck b12586 || distinguishes numericPairs b12586) = true := by
  rw [show mixedCheck b12586 = true from (numericMixedCheck_eq b12586).symm.trans (by decide +kernel : numericMixedCheck b12586 = true), Bool.true_or]

private theorem pass12586 : (mixedCheck b12586 || distinguishes numericPairs b12586 || distinguishes area38Feature b12586) = true := by
  rw [baseline12586, Bool.true_or]

def b12587 : Bucket := ([8195, 407, 1692], [[8, 6, 6, 4, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs12587 : b12587.2.all (fun w => decide (numericShortKey w = b12587.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12587 : (mixedCheck b12587 || distinguishes numericPairs b12587) = true := by
  rw [show mixedCheck b12587 = true from (numericMixedCheck_eq b12587).symm.trans (by decide +kernel : numericMixedCheck b12587 = true), Bool.true_or]

private theorem pass12587 : (mixedCheck b12587 || distinguishes numericPairs b12587 || distinguishes area38Feature b12587) = true := by
  rw [baseline12587, Bool.true_or]

def b12588 : Bucket := ([8198, 406, 1699], [[9, 6, 5, 5, 4, 2, 2, 2, 1, 1, 1]])

private theorem hs12588 : b12588.2.all (fun w => decide (numericShortKey w = b12588.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12588 : (mixedCheck b12588 || distinguishes numericPairs b12588) = true := by
  rw [show mixedCheck b12588 = true from (numericMixedCheck_eq b12588).symm.trans (by decide +kernel : numericMixedCheck b12588 = true), Bool.true_or]

private theorem pass12588 : (mixedCheck b12588 || distinguishes numericPairs b12588 || distinguishes area38Feature b12588) = true := by
  rw [baseline12588, Bool.true_or]

def b12589 : Bucket := ([8200, 407, 1695], [[8, 7, 5, 4, 4, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs12589 : b12589.2.all (fun w => decide (numericShortKey w = b12589.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12589 : (mixedCheck b12589 || distinguishes numericPairs b12589) = true := by
  rw [show mixedCheck b12589 = true from (numericMixedCheck_eq b12589).symm.trans (by decide +kernel : numericMixedCheck b12589 = true), Bool.true_or]

private theorem pass12589 : (mixedCheck b12589 || distinguishes numericPairs b12589 || distinguishes area38Feature b12589) = true := by
  rw [baseline12589, Bool.true_or]

def b12590 : Bucket := ([8200, 427, 1862], [[10, 7, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12590 : b12590.2.all (fun w => decide (numericShortKey w = b12590.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12590 : (mixedCheck b12590 || distinguishes numericPairs b12590) = true := by
  rw [show mixedCheck b12590 = true from (numericMixedCheck_eq b12590).symm.trans (by decide +kernel : numericMixedCheck b12590 = true), Bool.true_or]

private theorem pass12590 : (mixedCheck b12590 || distinguishes numericPairs b12590 || distinguishes area38Feature b12590) = true := by
  rw [baseline12590, Bool.true_or]

def b12591 : Bucket := ([8201, 410, 1729], [[9, 6, 5, 5, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12591 : b12591.2.all (fun w => decide (numericShortKey w = b12591.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12591 : (mixedCheck b12591 || distinguishes numericPairs b12591) = true := by
  rw [show mixedCheck b12591 = true from (numericMixedCheck_eq b12591).symm.trans (by decide +kernel : numericMixedCheck b12591 = true), Bool.true_or]

private theorem pass12591 : (mixedCheck b12591 || distinguishes numericPairs b12591 || distinguishes area38Feature b12591) = true := by
  rw [baseline12591, Bool.true_or]

def b12592 : Bucket := ([8201, 427, 1847], [[11, 7, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs12592 : b12592.2.all (fun w => decide (numericShortKey w = b12592.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12592 : (mixedCheck b12592 || distinguishes numericPairs b12592) = true := by
  rw [show mixedCheck b12592 = true from (numericMixedCheck_eq b12592).symm.trans (by decide +kernel : numericMixedCheck b12592 = true), Bool.true_or]

private theorem pass12592 : (mixedCheck b12592 || distinguishes numericPairs b12592 || distinguishes area38Feature b12592) = true := by
  rw [baseline12592, Bool.true_or]

def b12593 : Bucket := ([8201, 428, 1863], [[10, 6, 5, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12593 : b12593.2.all (fun w => decide (numericShortKey w = b12593.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12593 : (mixedCheck b12593 || distinguishes numericPairs b12593) = true := by
  rw [show mixedCheck b12593 = true from (numericMixedCheck_eq b12593).symm.trans (by decide +kernel : numericMixedCheck b12593 = true), Bool.true_or]

private theorem pass12593 : (mixedCheck b12593 || distinguishes numericPairs b12593 || distinguishes area38Feature b12593) = true := by
  rw [baseline12593, Bool.true_or]

def b12594 : Bucket := ([8202, 404, 1678], [[8, 6, 5, 4, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs12594 : b12594.2.all (fun w => decide (numericShortKey w = b12594.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12594 : (mixedCheck b12594 || distinguishes numericPairs b12594) = true := by
  rw [show mixedCheck b12594 = true from (numericMixedCheck_eq b12594).symm.trans (by decide +kernel : numericMixedCheck b12594 = true), Bool.true_or]

private theorem pass12594 : (mixedCheck b12594 || distinguishes numericPairs b12594 || distinguishes area38Feature b12594) = true := by
  rw [baseline12594, Bool.true_or]

def b12595 : Bucket := ([8204, 399, 1643], [[9, 6, 5, 5, 4, 3, 2, 2, 1, 1]])

private theorem hs12595 : b12595.2.all (fun w => decide (numericShortKey w = b12595.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12595 : (mixedCheck b12595 || distinguishes numericPairs b12595) = true := by
  rw [show mixedCheck b12595 = true from (numericMixedCheck_eq b12595).symm.trans (by decide +kernel : numericMixedCheck b12595 = true), Bool.true_or]

private theorem pass12595 : (mixedCheck b12595 || distinguishes numericPairs b12595 || distinguishes area38Feature b12595) = true := by
  rw [baseline12595, Bool.true_or]

def b12596 : Bucket := ([8205, 406, 1699], [[9, 6, 6, 5, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs12596 : b12596.2.all (fun w => decide (numericShortKey w = b12596.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12596 : (mixedCheck b12596 || distinguishes numericPairs b12596) = true := by
  rw [show mixedCheck b12596 = true from (numericMixedCheck_eq b12596).symm.trans (by decide +kernel : numericMixedCheck b12596 = true), Bool.true_or]

private theorem pass12596 : (mixedCheck b12596 || distinguishes numericPairs b12596 || distinguishes area38Feature b12596) = true := by
  rw [baseline12596, Bool.true_or]

def b12597 : Bucket := ([8205, 409, 1722], [[10, 6, 6, 4, 4, 2, 2, 2, 1, 1], [10, 8, 5, 5, 3, 3, 1, 1, 1, 1]])

private theorem hs12597 : b12597.2.all (fun w => decide (numericShortKey w = b12597.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12597 : (mixedCheck b12597 || distinguishes numericPairs b12597) = true := by
  rw [show mixedCheck b12597 = true from (numericMixedCheck_eq b12597).symm.trans (by decide +kernel : numericMixedCheck b12597 = true), Bool.true_or]

private theorem pass12597 : (mixedCheck b12597 || distinguishes numericPairs b12597 || distinguishes area38Feature b12597) = true := by
  rw [baseline12597, Bool.true_or]

def b12598 : Bucket := ([8205, 412, 1743], [[9, 6, 6, 4, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12598 : b12598.2.all (fun w => decide (numericShortKey w = b12598.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12598 : (mixedCheck b12598 || distinguishes numericPairs b12598) = true := by
  rw [show mixedCheck b12598 = true from (numericMixedCheck_eq b12598).symm.trans (by decide +kernel : numericMixedCheck b12598 = true), Bool.true_or]

private theorem pass12598 : (mixedCheck b12598 || distinguishes numericPairs b12598 || distinguishes area38Feature b12598) = true := by
  rw [baseline12598, Bool.true_or]

def b12599 : Bucket := ([8205, 417, 1783], [[10, 7, 5, 5, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs12599 : b12599.2.all (fun w => decide (numericShortKey w = b12599.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12599 : (mixedCheck b12599 || distinguishes numericPairs b12599) = true := by
  rw [show mixedCheck b12599 = true from (numericMixedCheck_eq b12599).symm.trans (by decide +kernel : numericMixedCheck b12599 = true), Bool.true_or]

private theorem pass12599 : (mixedCheck b12599 || distinguishes numericPairs b12599 || distinguishes area38Feature b12599) = true := by
  rw [baseline12599, Bool.true_or]

def b12600 : Bucket := ([8205, 433, 1903], [[12, 6, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12600 : b12600.2.all (fun w => decide (numericShortKey w = b12600.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12600 : (mixedCheck b12600 || distinguishes numericPairs b12600) = true := by
  rw [show mixedCheck b12600 = true from (numericMixedCheck_eq b12600).symm.trans (by decide +kernel : numericMixedCheck b12600 = true), Bool.true_or]

private theorem pass12600 : (mixedCheck b12600 || distinguishes numericPairs b12600 || distinguishes area38Feature b12600) = true := by
  rw [baseline12600, Bool.true_or]

def b12601 : Bucket := ([8208, 417, 1792], [[11, 6, 5, 4, 4, 3, 1, 1, 1, 1, 1], [11, 6, 6, 5, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs12601 : b12601.2.all (fun w => decide (numericShortKey w = b12601.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12601 : (mixedCheck b12601 || distinguishes numericPairs b12601) = true := by
  rw [show mixedCheck b12601 = true from (numericMixedCheck_eq b12601).symm.trans (by decide +kernel : numericMixedCheck b12601 = true), Bool.true_or]

private theorem pass12601 : (mixedCheck b12601 || distinguishes numericPairs b12601 || distinguishes area38Feature b12601) = true := by
  rw [baseline12601, Bool.true_or]

def b12602 : Bucket := ([8210, 420, 1796], [[9, 7, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs12602 : b12602.2.all (fun w => decide (numericShortKey w = b12602.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12602 : (mixedCheck b12602 || distinguishes numericPairs b12602) = true := by
  rw [show mixedCheck b12602 = true from (numericMixedCheck_eq b12602).symm.trans (by decide +kernel : numericMixedCheck b12602 = true), Bool.true_or]

private theorem pass12602 : (mixedCheck b12602 || distinguishes numericPairs b12602 || distinguishes area38Feature b12602) = true := by
  rw [baseline12602, Bool.true_or]

def b12603 : Bucket := ([8212, 414, 1732], [[8, 7, 6, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12603 : b12603.2.all (fun w => decide (numericShortKey w = b12603.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12603 : (mixedCheck b12603 || distinguishes numericPairs b12603) = true := by
  rw [show mixedCheck b12603 = true from (numericMixedCheck_eq b12603).symm.trans (by decide +kernel : numericMixedCheck b12603 = true), Bool.true_or]

private theorem pass12603 : (mixedCheck b12603 || distinguishes numericPairs b12603 || distinguishes area38Feature b12603) = true := by
  rw [baseline12603, Bool.true_or]

def b12604 : Bucket := ([8212, 417, 1771], [[9, 7, 6, 4, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs12604 : b12604.2.all (fun w => decide (numericShortKey w = b12604.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12604 : (mixedCheck b12604 || distinguishes numericPairs b12604) = true := by
  rw [show mixedCheck b12604 = true from (numericMixedCheck_eq b12604).symm.trans (by decide +kernel : numericMixedCheck b12604 = true), Bool.true_or]

private theorem pass12604 : (mixedCheck b12604 || distinguishes numericPairs b12604 || distinguishes area38Feature b12604) = true := by
  rw [baseline12604, Bool.true_or]

def b12605 : Bucket := ([8219, 403, 1670], [[9, 7, 5, 5, 4, 2, 2, 2, 1, 1]])

private theorem hs12605 : b12605.2.all (fun w => decide (numericShortKey w = b12605.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12605 : (mixedCheck b12605 || distinguishes numericPairs b12605) = true := by
  rw [show mixedCheck b12605 = true from (numericMixedCheck_eq b12605).symm.trans (by decide +kernel : numericMixedCheck b12605 = true), Bool.true_or]

private theorem pass12605 : (mixedCheck b12605 || distinguishes numericPairs b12605 || distinguishes area38Feature b12605) = true := by
  rw [baseline12605, Bool.true_or]

def b12606 : Bucket := ([8219, 433, 1905], [[12, 6, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12606 : b12606.2.all (fun w => decide (numericShortKey w = b12606.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12606 : (mixedCheck b12606 || distinguishes numericPairs b12606) = true := by
  rw [show mixedCheck b12606 = true from (numericMixedCheck_eq b12606).symm.trans (by decide +kernel : numericMixedCheck b12606 = true), Bool.true_or]

private theorem pass12606 : (mixedCheck b12606 || distinguishes numericPairs b12606 || distinguishes area38Feature b12606) = true := by
  rw [baseline12606, Bool.true_or]

def b12607 : Bucket := ([8220, 420, 1799], [[11, 6, 4, 3, 3, 3, 2, 2, 2, 1, 1], [11, 9, 6, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12607 : b12607.2.all (fun w => decide (numericShortKey w = b12607.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12607 : (mixedCheck b12607 || distinguishes numericPairs b12607) = true := by
  rw [show mixedCheck b12607 = true from (numericMixedCheck_eq b12607).symm.trans (by decide +kernel : numericMixedCheck b12607 = true), Bool.true_or]

private theorem pass12607 : (mixedCheck b12607 || distinguishes numericPairs b12607 || distinguishes area38Feature b12607) = true := by
  rw [baseline12607, Bool.true_or]

def b12608 : Bucket := ([8220, 428, 1849], [[10, 7, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12608 : b12608.2.all (fun w => decide (numericShortKey w = b12608.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12608 : (mixedCheck b12608 || distinguishes numericPairs b12608) = true := by
  rw [show mixedCheck b12608 = true from (numericMixedCheck_eq b12608).symm.trans (by decide +kernel : numericMixedCheck b12608 = true), Bool.true_or]

private theorem pass12608 : (mixedCheck b12608 || distinguishes numericPairs b12608 || distinguishes area38Feature b12608) = true := by
  rw [baseline12608, Bool.true_or]

def b12609 : Bucket := ([8222, 411, 1745], [[9, 6, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs12609 : b12609.2.all (fun w => decide (numericShortKey w = b12609.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12609 : (mixedCheck b12609 || distinguishes numericPairs b12609) = true := by
  rw [show mixedCheck b12609 = true from (numericMixedCheck_eq b12609).symm.trans (by decide +kernel : numericMixedCheck b12609 = true), Bool.true_or]

private theorem pass12609 : (mixedCheck b12609 || distinguishes numericPairs b12609 || distinguishes area38Feature b12609) = true := by
  rw [baseline12609, Bool.true_or]

def b12610 : Bucket := ([8222, 419, 1809], [[11, 6, 6, 4, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs12610 : b12610.2.all (fun w => decide (numericShortKey w = b12610.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12610 : (mixedCheck b12610 || distinguishes numericPairs b12610) = true := by
  rw [show mixedCheck b12610 = true from (numericMixedCheck_eq b12610).symm.trans (by decide +kernel : numericMixedCheck b12610 = true), Bool.true_or]

private theorem pass12610 : (mixedCheck b12610 || distinguishes numericPairs b12610 || distinguishes area38Feature b12610) = true := by
  rw [baseline12610, Bool.true_or]

def b12611 : Bucket := ([8222, 421, 1822], [[11, 6, 6, 3, 3, 3, 2, 1, 1, 1, 1], [11, 7, 6, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs12611 : b12611.2.all (fun w => decide (numericShortKey w = b12611.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12611 : (mixedCheck b12611 || distinguishes numericPairs b12611) = true := by
  rw [show mixedCheck b12611 = true from (numericMixedCheck_eq b12611).symm.trans (by decide +kernel : numericMixedCheck b12611 = true), Bool.true_or]

private theorem pass12611 : (mixedCheck b12611 || distinguishes numericPairs b12611 || distinguishes area38Feature b12611) = true := by
  rw [baseline12611, Bool.true_or]

def b12612 : Bucket := ([8223, 417, 1783], [[10, 8, 5, 5, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs12612 : b12612.2.all (fun w => decide (numericShortKey w = b12612.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12612 : (mixedCheck b12612 || distinguishes numericPairs b12612) = true := by
  rw [show mixedCheck b12612 = true from (numericMixedCheck_eq b12612).symm.trans (by decide +kernel : numericMixedCheck b12612 = true), Bool.true_or]

private theorem pass12612 : (mixedCheck b12612 || distinguishes numericPairs b12612 || distinguishes area38Feature b12612) = true := by
  rw [baseline12612, Bool.true_or]

def b12613 : Bucket := ([8224, 408, 1703], [[9, 8, 6, 5, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs12613 : b12613.2.all (fun w => decide (numericShortKey w = b12613.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12613 : (mixedCheck b12613 || distinguishes numericPairs b12613) = true := by
  rw [show mixedCheck b12613 = true from (numericMixedCheck_eq b12613).symm.trans (by decide +kernel : numericMixedCheck b12613 = true), Bool.true_or]

private theorem pass12613 : (mixedCheck b12613 || distinguishes numericPairs b12613 || distinguishes area38Feature b12613) = true := by
  rw [baseline12613, Bool.true_or]

def b12614 : Bucket := ([8228, 424, 1840], [[11, 7, 5, 5, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12614 : b12614.2.all (fun w => decide (numericShortKey w = b12614.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12614 : (mixedCheck b12614 || distinguishes numericPairs b12614) = true := by
  rw [show mixedCheck b12614 = true from (numericMixedCheck_eq b12614).symm.trans (by decide +kernel : numericMixedCheck b12614 = true), Bool.true_or]

private theorem pass12614 : (mixedCheck b12614 || distinguishes numericPairs b12614 || distinguishes area38Feature b12614) = true := by
  rw [baseline12614, Bool.true_or]

def b12615 : Bucket := ([8231, 409, 1688], [[9, 8, 5, 4, 3, 2, 2, 2, 2, 1]])

private theorem hs12615 : b12615.2.all (fun w => decide (numericShortKey w = b12615.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12615 : (mixedCheck b12615 || distinguishes numericPairs b12615) = true := by
  rw [show mixedCheck b12615 = true from (numericMixedCheck_eq b12615).symm.trans (by decide +kernel : numericMixedCheck b12615 = true), Bool.true_or]

private theorem pass12615 : (mixedCheck b12615 || distinguishes numericPairs b12615 || distinguishes area38Feature b12615) = true := by
  rw [baseline12615, Bool.true_or]

def b12616 : Bucket := ([8231, 415, 1767], [[10, 7, 5, 3, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs12616 : b12616.2.all (fun w => decide (numericShortKey w = b12616.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12616 : (mixedCheck b12616 || distinguishes numericPairs b12616) = true := by
  rw [show mixedCheck b12616 = true from (numericMixedCheck_eq b12616).symm.trans (by decide +kernel : numericMixedCheck b12616 = true), Bool.true_or]

private theorem pass12616 : (mixedCheck b12616 || distinguishes numericPairs b12616 || distinguishes area38Feature b12616) = true := by
  rw [baseline12616, Bool.true_or]

def b12617 : Bucket := ([8234, 426, 1862], [[11, 7, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs12617 : b12617.2.all (fun w => decide (numericShortKey w = b12617.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12617 : (mixedCheck b12617 || distinguishes numericPairs b12617) = true := by
  rw [show mixedCheck b12617 = true from (numericMixedCheck_eq b12617).symm.trans (by decide +kernel : numericMixedCheck b12617 = true), Bool.true_or]

private theorem pass12617 : (mixedCheck b12617 || distinguishes numericPairs b12617 || distinguishes area38Feature b12617) = true := by
  rw [baseline12617, Bool.true_or]

def b12618 : Bucket := ([8238, 418, 1778], [[9, 8, 5, 3, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs12618 : b12618.2.all (fun w => decide (numericShortKey w = b12618.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12618 : (mixedCheck b12618 || distinguishes numericPairs b12618) = true := by
  rw [show mixedCheck b12618 = true from (numericMixedCheck_eq b12618).symm.trans (by decide +kernel : numericMixedCheck b12618 = true), Bool.true_or]

private theorem pass12618 : (mixedCheck b12618 || distinguishes numericPairs b12618 || distinguishes area38Feature b12618) = true := by
  rw [baseline12618, Bool.true_or]

def b12619 : Bucket := ([8240, 416, 1769], [[9, 7, 6, 3, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs12619 : b12619.2.all (fun w => decide (numericShortKey w = b12619.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12619 : (mixedCheck b12619 || distinguishes numericPairs b12619) = true := by
  rw [show mixedCheck b12619 = true from (numericMixedCheck_eq b12619).symm.trans (by decide +kernel : numericMixedCheck b12619 = true), Bool.true_or]

private theorem pass12619 : (mixedCheck b12619 || distinguishes numericPairs b12619 || distinguishes area38Feature b12619) = true := by
  rw [baseline12619, Bool.true_or]

def b12620 : Bucket := ([8241, 419, 1782], [[10, 8, 6, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs12620 : b12620.2.all (fun w => decide (numericShortKey w = b12620.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12620 : (mixedCheck b12620 || distinguishes numericPairs b12620) = true := by
  rw [show mixedCheck b12620 = true from (numericMixedCheck_eq b12620).symm.trans (by decide +kernel : numericMixedCheck b12620 = true), Bool.true_or]

private theorem pass12620 : (mixedCheck b12620 || distinguishes numericPairs b12620 || distinguishes area38Feature b12620) = true := by
  rw [baseline12620, Bool.true_or]

def b12621 : Bucket := ([8244, 429, 1865], [[11, 7, 6, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12621 : b12621.2.all (fun w => decide (numericShortKey w = b12621.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12621 : (mixedCheck b12621 || distinguishes numericPairs b12621) = true := by
  rw [show mixedCheck b12621 = true from (numericMixedCheck_eq b12621).symm.trans (by decide +kernel : numericMixedCheck b12621 = true), Bool.true_or]

private theorem pass12621 : (mixedCheck b12621 || distinguishes numericPairs b12621 || distinguishes area38Feature b12621) = true := by
  rw [baseline12621, Bool.true_or]

def b12622 : Bucket := ([8246, 417, 1794], [[10, 6, 4, 4, 4, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs12622 : b12622.2.all (fun w => decide (numericShortKey w = b12622.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12622 : (mixedCheck b12622 || distinguishes numericPairs b12622) = true := by
  rw [show mixedCheck b12622 = true from (numericMixedCheck_eq b12622).symm.trans (by decide +kernel : numericMixedCheck b12622 = true), Bool.true_or]

private theorem pass12622 : (mixedCheck b12622 || distinguishes numericPairs b12622 || distinguishes area38Feature b12622) = true := by
  rw [baseline12622, Bool.true_or]

def b12623 : Bucket := ([8249, 413, 1738], [[10, 7, 5, 3, 3, 3, 2, 2, 2, 1], [10, 9, 6, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs12623 : b12623.2.all (fun w => decide (numericShortKey w = b12623.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12623 : (mixedCheck b12623 || distinguishes numericPairs b12623) = true := by
  rw [show mixedCheck b12623 = true from (numericMixedCheck_eq b12623).symm.trans (by decide +kernel : numericMixedCheck b12623 = true), Bool.true_or]

private theorem pass12623 : (mixedCheck b12623 || distinguishes numericPairs b12623 || distinguishes area38Feature b12623) = true := by
  rw [baseline12623, Bool.true_or]

def b12624 : Bucket := ([8252, 408, 1709], [[9, 6, 5, 4, 4, 2, 2, 2, 2, 1, 1], [9, 6, 6, 5, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs12624 : b12624.2.all (fun w => decide (numericShortKey w = b12624.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12624 : (mixedCheck b12624 || distinguishes numericPairs b12624) = true := by
  have pass : numericMixedCheck b12624 = true :=
    numericMixedCheck_of_doubleton (a := [9, 6, 5, 4, 4, 2, 2, 2, 2, 1, 1]) (b := [9, 6, 6, 5, 3, 2, 2, 2, 1, 1, 1]) rfl
      ((numericEmptyRows_ne_of_list_corner_return [9, 6, 6, 5, 3, 2, 2, 2, 1, 1, 1] [9, 6, 5, 4, 4, 2, 2, 2, 2, 1, 1] 72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm)
  rw [← numericMixedCheck_eq b12624, pass, Bool.true_or]

private theorem pass12624 : (mixedCheck b12624 || distinguishes numericPairs b12624 || distinguishes area38Feature b12624) = true := by
  rw [baseline12624, Bool.true_or]

def b12625 : Bucket := ([8252, 431, 1881], [[11, 8, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12625 : b12625.2.all (fun w => decide (numericShortKey w = b12625.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12625 : (mixedCheck b12625 || distinguishes numericPairs b12625) = true := by
  rw [show mixedCheck b12625 = true from (numericMixedCheck_eq b12625).symm.trans (by decide +kernel : numericMixedCheck b12625 = true), Bool.true_or]

private theorem pass12625 : (mixedCheck b12625 || distinguishes numericPairs b12625 || distinguishes area38Feature b12625) = true := by
  rw [baseline12625, Bool.true_or]

def b12626 : Bucket := ([8254, 412, 1750], [[10, 6, 4, 4, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs12626 : b12626.2.all (fun w => decide (numericShortKey w = b12626.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12626 : (mixedCheck b12626 || distinguishes numericPairs b12626) = true := by
  rw [show mixedCheck b12626 = true from (numericMixedCheck_eq b12626).symm.trans (by decide +kernel : numericMixedCheck b12626 = true), Bool.true_or]

private theorem pass12626 : (mixedCheck b12626 || distinguishes numericPairs b12626 || distinguishes area38Feature b12626) = true := by
  rw [baseline12626, Bool.true_or]

def b12627 : Bucket := ([8254, 418, 1763], [[8, 7, 5, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12627 : b12627.2.all (fun w => decide (numericShortKey w = b12627.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12627 : (mixedCheck b12627 || distinguishes numericPairs b12627) = true := by
  rw [show mixedCheck b12627 = true from (numericMixedCheck_eq b12627).symm.trans (by decide +kernel : numericMixedCheck b12627 = true), Bool.true_or]

private theorem pass12627 : (mixedCheck b12627 || distinguishes numericPairs b12627 || distinguishes area38Feature b12627) = true := by
  rw [baseline12627, Bool.true_or]

def b12628 : Bucket := ([8255, 425, 1855], [[11, 5, 5, 4, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs12628 : b12628.2.all (fun w => decide (numericShortKey w = b12628.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12628 : (mixedCheck b12628 || distinguishes numericPairs b12628) = true := by
  rw [show mixedCheck b12628 = true from (numericMixedCheck_eq b12628).symm.trans (by decide +kernel : numericMixedCheck b12628 = true), Bool.true_or]

private theorem pass12628 : (mixedCheck b12628 || distinguishes numericPairs b12628 || distinguishes area38Feature b12628) = true := by
  rw [baseline12628, Bool.true_or]

def b12629 : Bucket := ([8256, 414, 1753], [[9, 7, 6, 4, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs12629 : b12629.2.all (fun w => decide (numericShortKey w = b12629.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12629 : (mixedCheck b12629 || distinguishes numericPairs b12629) = true := by
  rw [show mixedCheck b12629 = true from (numericMixedCheck_eq b12629).symm.trans (by decide +kernel : numericMixedCheck b12629 = true), Bool.true_or]

private theorem pass12629 : (mixedCheck b12629 || distinguishes numericPairs b12629 || distinguishes area38Feature b12629) = true := by
  rw [baseline12629, Bool.true_or]

def b12630 : Bucket := ([8257, 404, 1665], [[9, 8, 7, 4, 3, 2, 2, 1, 1, 1]])

private theorem hs12630 : b12630.2.all (fun w => decide (numericShortKey w = b12630.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12630 : (mixedCheck b12630 || distinguishes numericPairs b12630) = true := by
  rw [show mixedCheck b12630 = true from (numericMixedCheck_eq b12630).symm.trans (by decide +kernel : numericMixedCheck b12630 = true), Bool.true_or]

private theorem pass12630 : (mixedCheck b12630 || distinguishes numericPairs b12630 || distinguishes area38Feature b12630) = true := by
  rw [baseline12630, Bool.true_or]

def b12631 : Bucket := ([8258, 409, 1704], [[8, 7, 6, 4, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs12631 : b12631.2.all (fun w => decide (numericShortKey w = b12631.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12631 : (mixedCheck b12631 || distinguishes numericPairs b12631) = true := by
  rw [show mixedCheck b12631 = true from (numericMixedCheck_eq b12631).symm.trans (by decide +kernel : numericMixedCheck b12631 = true), Bool.true_or]

private theorem pass12631 : (mixedCheck b12631 || distinguishes numericPairs b12631 || distinguishes area38Feature b12631) = true := by
  rw [baseline12631, Bool.true_or]

def b12632 : Bucket := ([8258, 411, 1730], [[9, 7, 4, 4, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs12632 : b12632.2.all (fun w => decide (numericShortKey w = b12632.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12632 : (mixedCheck b12632 || distinguishes numericPairs b12632) = true := by
  rw [show mixedCheck b12632 = true from (numericMixedCheck_eq b12632).symm.trans (by decide +kernel : numericMixedCheck b12632 = true), Bool.true_or]

private theorem pass12632 : (mixedCheck b12632 || distinguishes numericPairs b12632 || distinguishes area38Feature b12632) = true := by
  rw [baseline12632, Bool.true_or]

def b12633 : Bucket := ([8261, 407, 1689], [[9, 8, 5, 5, 3, 2, 2, 2, 1, 1]])

private theorem hs12633 : b12633.2.all (fun w => decide (numericShortKey w = b12633.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12633 : (mixedCheck b12633 || distinguishes numericPairs b12633) = true := by
  rw [show mixedCheck b12633 = true from (numericMixedCheck_eq b12633).symm.trans (by decide +kernel : numericMixedCheck b12633 = true), Bool.true_or]

private theorem pass12633 : (mixedCheck b12633 || distinguishes numericPairs b12633 || distinguishes area38Feature b12633) = true := by
  rw [baseline12633, Bool.true_or]

def b12634 : Bucket := ([8262, 418, 1804], [[10, 5, 5, 4, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs12634 : b12634.2.all (fun w => decide (numericShortKey w = b12634.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12634 : (mixedCheck b12634 || distinguishes numericPairs b12634) = true := by
  rw [show mixedCheck b12634 = true from (numericMixedCheck_eq b12634).symm.trans (by decide +kernel : numericMixedCheck b12634 = true), Bool.true_or]

private theorem pass12634 : (mixedCheck b12634 || distinguishes numericPairs b12634 || distinguishes area38Feature b12634) = true := by
  rw [baseline12634, Bool.true_or]

def b12635 : Bucket := ([8263, 424, 1825], [[10, 7, 6, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12635 : b12635.2.all (fun w => decide (numericShortKey w = b12635.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12635 : (mixedCheck b12635 || distinguishes numericPairs b12635) = true := by
  rw [show mixedCheck b12635 = true from (numericMixedCheck_eq b12635).symm.trans (by decide +kernel : numericMixedCheck b12635 = true), Bool.true_or]

private theorem pass12635 : (mixedCheck b12635 || distinguishes numericPairs b12635 || distinguishes area38Feature b12635) = true := by
  rw [baseline12635, Bool.true_or]

def b12636 : Bucket := ([8264, 418, 1775], [[9, 8, 6, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12636 : b12636.2.all (fun w => decide (numericShortKey w = b12636.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12636 : (mixedCheck b12636 || distinguishes numericPairs b12636) = true := by
  rw [show mixedCheck b12636 = true from (numericMixedCheck_eq b12636).symm.trans (by decide +kernel : numericMixedCheck b12636 = true), Bool.true_or]

private theorem pass12636 : (mixedCheck b12636 || distinguishes numericPairs b12636 || distinguishes area38Feature b12636) = true := by
  rw [baseline12636, Bool.true_or]

def b12637 : Bucket := ([8270, 434, 1910], [[12, 6, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12637 : b12637.2.all (fun w => decide (numericShortKey w = b12637.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12637 : (mixedCheck b12637 || distinguishes numericPairs b12637) = true := by
  rw [show mixedCheck b12637 = true from (numericMixedCheck_eq b12637).symm.trans (by decide +kernel : numericMixedCheck b12637 = true), Bool.true_or]

private theorem pass12637 : (mixedCheck b12637 || distinguishes numericPairs b12637 || distinguishes area38Feature b12637) = true := by
  rw [baseline12637, Bool.true_or]

def b12638 : Bucket := ([8271, 407, 1690], [[9, 8, 5, 4, 4, 2, 2, 2, 1, 1]])

private theorem hs12638 : b12638.2.all (fun w => decide (numericShortKey w = b12638.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12638 : (mixedCheck b12638 || distinguishes numericPairs b12638) = true := by
  rw [show mixedCheck b12638 = true from (numericMixedCheck_eq b12638).symm.trans (by decide +kernel : numericMixedCheck b12638 = true), Bool.true_or]

private theorem pass12638 : (mixedCheck b12638 || distinguishes numericPairs b12638 || distinguishes area38Feature b12638) = true := by
  rw [baseline12638, Bool.true_or]

def b12639 : Bucket := ([8271, 419, 1786], [[9, 8, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs12639 : b12639.2.all (fun w => decide (numericShortKey w = b12639.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12639 : (mixedCheck b12639 || distinguishes numericPairs b12639) = true := by
  rw [show mixedCheck b12639 = true from (numericMixedCheck_eq b12639).symm.trans (by decide +kernel : numericMixedCheck b12639 = true), Bool.true_or]

private theorem pass12639 : (mixedCheck b12639 || distinguishes numericPairs b12639 || distinguishes area38Feature b12639) = true := by
  rw [baseline12639, Bool.true_or]

def b12640 : Bucket := ([8273, 426, 1838], [[11, 9, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12640 : b12640.2.all (fun w => decide (numericShortKey w = b12640.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12640 : (mixedCheck b12640 || distinguishes numericPairs b12640) = true := by
  rw [show mixedCheck b12640 = true from (numericMixedCheck_eq b12640).symm.trans (by decide +kernel : numericMixedCheck b12640 = true), Bool.true_or]

private theorem pass12640 : (mixedCheck b12640 || distinguishes numericPairs b12640 || distinguishes area38Feature b12640) = true := by
  rw [baseline12640, Bool.true_or]

def b12641 : Bucket := ([8273, 426, 1862], [[11, 6, 6, 4, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12641 : b12641.2.all (fun w => decide (numericShortKey w = b12641.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12641 : (mixedCheck b12641 || distinguishes numericPairs b12641) = true := by
  rw [show mixedCheck b12641 = true from (numericMixedCheck_eq b12641).symm.trans (by decide +kernel : numericMixedCheck b12641 = true), Bool.true_or]

private theorem pass12641 : (mixedCheck b12641 || distinguishes numericPairs b12641 || distinguishes area38Feature b12641) = true := by
  rw [baseline12641, Bool.true_or]

def b12642 : Bucket := ([8275, 417, 1775], [[10, 7, 4, 3, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs12642 : b12642.2.all (fun w => decide (numericShortKey w = b12642.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12642 : (mixedCheck b12642 || distinguishes numericPairs b12642) = true := by
  rw [show mixedCheck b12642 = true from (numericMixedCheck_eq b12642).symm.trans (by decide +kernel : numericMixedCheck b12642 = true), Bool.true_or]

private theorem pass12642 : (mixedCheck b12642 || distinguishes numericPairs b12642 || distinguishes area38Feature b12642) = true := by
  rw [baseline12642, Bool.true_or]

def b12643 : Bucket := ([8276, 418, 1800], [[11, 6, 4, 4, 4, 3, 2, 1, 1, 1, 1], [11, 7, 6, 5, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12643 : b12643.2.all (fun w => decide (numericShortKey w = b12643.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12643 : (mixedCheck b12643 || distinguishes numericPairs b12643) = true := by
  rw [show mixedCheck b12643 = true from (numericMixedCheck_eq b12643).symm.trans (by decide +kernel : numericMixedCheck b12643 = true), Bool.true_or]

private theorem pass12643 : (mixedCheck b12643 || distinguishes numericPairs b12643 || distinguishes area38Feature b12643) = true := by
  rw [baseline12643, Bool.true_or]

def b12644 : Bucket := ([8277, 420, 1813], [[11, 6, 4, 4, 4, 2, 2, 2, 1, 1, 1], [11, 8, 5, 5, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12644 : b12644.2.all (fun w => decide (numericShortKey w = b12644.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12644 : (mixedCheck b12644 || distinguishes numericPairs b12644) = true := by
  rw [show mixedCheck b12644 = true from (numericMixedCheck_eq b12644).symm.trans (by decide +kernel : numericMixedCheck b12644 = true), Bool.true_or]

private theorem pass12644 : (mixedCheck b12644 || distinguishes numericPairs b12644 || distinguishes area38Feature b12644) = true := by
  rw [baseline12644, Bool.true_or]

def b12645 : Bucket := ([8278, 419, 1790], [[9, 7, 5, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12645 : b12645.2.all (fun w => decide (numericShortKey w = b12645.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12645 : (mixedCheck b12645 || distinguishes numericPairs b12645) = true := by
  rw [show mixedCheck b12645 = true from (numericMixedCheck_eq b12645).symm.trans (by decide +kernel : numericMixedCheck b12645 = true), Bool.true_or]

private theorem pass12645 : (mixedCheck b12645 || distinguishes numericPairs b12645 || distinguishes area38Feature b12645) = true := by
  rw [baseline12645, Bool.true_or]

def b12646 : Bucket := ([8280, 412, 1741], [[9, 6, 6, 5, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12646 : b12646.2.all (fun w => decide (numericShortKey w = b12646.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12646 : (mixedCheck b12646 || distinguishes numericPairs b12646) = true := by
  rw [show mixedCheck b12646 = true from (numericMixedCheck_eq b12646).symm.trans (by decide +kernel : numericMixedCheck b12646 = true), Bool.true_or]

private theorem pass12646 : (mixedCheck b12646 || distinguishes numericPairs b12646 || distinguishes area38Feature b12646) = true := by
  rw [baseline12646, Bool.true_or]

def b12647 : Bucket := ([8281, 409, 1721], [[10, 6, 6, 5, 3, 2, 2, 2, 1, 1], [10, 8, 5, 4, 4, 3, 1, 1, 1, 1]])

private theorem hs12647 : b12647.2.all (fun w => decide (numericShortKey w = b12647.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12647 : (mixedCheck b12647 || distinguishes numericPairs b12647) = true := by
  rw [show mixedCheck b12647 = true from (numericMixedCheck_eq b12647).symm.trans (by decide +kernel : numericMixedCheck b12647 = true), Bool.true_or]

private theorem pass12647 : (mixedCheck b12647 || distinguishes numericPairs b12647 || distinguishes area38Feature b12647) = true := by
  rw [baseline12647, Bool.true_or]

def b12648 : Bucket := ([8281, 414, 1745], [[9, 8, 5, 3, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs12648 : b12648.2.all (fun w => decide (numericShortKey w = b12648.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12648 : (mixedCheck b12648 || distinguishes numericPairs b12648) = true := by
  rw [show mixedCheck b12648 = true from (numericMixedCheck_eq b12648).symm.trans (by decide +kernel : numericMixedCheck b12648 = true), Bool.true_or]

private theorem pass12648 : (mixedCheck b12648 || distinguishes numericPairs b12648 || distinguishes area38Feature b12648) = true := by
  rw [baseline12648, Bool.true_or]

def b12649 : Bucket := ([8284, 410, 1716], [[9, 6, 6, 4, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs12649 : b12649.2.all (fun w => decide (numericShortKey w = b12649.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12649 : (mixedCheck b12649 || distinguishes numericPairs b12649) = true := by
  rw [show mixedCheck b12649 = true from (numericMixedCheck_eq b12649).symm.trans (by decide +kernel : numericMixedCheck b12649 = true), Bool.true_or]

private theorem pass12649 : (mixedCheck b12649 || distinguishes numericPairs b12649 || distinguishes area38Feature b12649) = true := by
  rw [baseline12649, Bool.true_or]

def b12650 : Bucket := ([8285, 424, 1828], [[9, 7, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12650 : b12650.2.all (fun w => decide (numericShortKey w = b12650.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12650 : (mixedCheck b12650 || distinguishes numericPairs b12650) = true := by
  rw [show mixedCheck b12650 = true from (numericMixedCheck_eq b12650).symm.trans (by decide +kernel : numericMixedCheck b12650 = true), Bool.true_or]

private theorem pass12650 : (mixedCheck b12650 || distinguishes numericPairs b12650 || distinguishes area38Feature b12650) = true := by
  rw [baseline12650, Bool.true_or]

def b12651 : Bucket := ([8288, 428, 1865], [[10, 6, 5, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12651 : b12651.2.all (fun w => decide (numericShortKey w = b12651.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12651 : (mixedCheck b12651 || distinguishes numericPairs b12651) = true := by
  rw [show mixedCheck b12651 = true from (numericMixedCheck_eq b12651).symm.trans (by decide +kernel : numericMixedCheck b12651 = true), Bool.true_or]

private theorem pass12651 : (mixedCheck b12651 || distinguishes numericPairs b12651 || distinguishes area38Feature b12651) = true := by
  rw [baseline12651, Bool.true_or]

def b12652 : Bucket := ([8289, 412, 1737], [[9, 7, 6, 3, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs12652 : b12652.2.all (fun w => decide (numericShortKey w = b12652.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12652 : (mixedCheck b12652 || distinguishes numericPairs b12652) = true := by
  rw [show mixedCheck b12652 = true from (numericMixedCheck_eq b12652).symm.trans (by decide +kernel : numericMixedCheck b12652 = true), Bool.true_or]

private theorem pass12652 : (mixedCheck b12652 || distinguishes numericPairs b12652 || distinguishes area38Feature b12652) = true := by
  rw [baseline12652, Bool.true_or]

def b12653 : Bucket := ([8295, 423, 1822], [[10, 8, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs12653 : b12653.2.all (fun w => decide (numericShortKey w = b12653.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12653 : (mixedCheck b12653 || distinguishes numericPairs b12653) = true := by
  rw [show mixedCheck b12653 = true from (numericMixedCheck_eq b12653).symm.trans (by decide +kernel : numericMixedCheck b12653 = true), Bool.true_or]

private theorem pass12653 : (mixedCheck b12653 || distinguishes numericPairs b12653 || distinguishes area38Feature b12653) = true := by
  rw [baseline12653, Bool.true_or]

def b12654 : Bucket := ([8297, 423, 1825], [[10, 6, 6, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12654 : b12654.2.all (fun w => decide (numericShortKey w = b12654.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12654 : (mixedCheck b12654 || distinguishes numericPairs b12654) = true := by
  rw [show mixedCheck b12654 = true from (numericMixedCheck_eq b12654).symm.trans (by decide +kernel : numericMixedCheck b12654 = true), Bool.true_or]

private theorem pass12654 : (mixedCheck b12654 || distinguishes numericPairs b12654 || distinguishes area38Feature b12654) = true := by
  rw [baseline12654, Bool.true_or]

def b12655 : Bucket := ([8300, 405, 1682], [[9, 8, 5, 5, 3, 3, 2, 1, 1, 1]])

private theorem hs12655 : b12655.2.all (fun w => decide (numericShortKey w = b12655.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12655 : (mixedCheck b12655 || distinguishes numericPairs b12655) = true := by
  rw [show mixedCheck b12655 = true from (numericMixedCheck_eq b12655).symm.trans (by decide +kernel : numericMixedCheck b12655 = true), Bool.true_or]

private theorem pass12655 : (mixedCheck b12655 || distinguishes numericPairs b12655 || distinguishes area38Feature b12655) = true := by
  rw [baseline12655, Bool.true_or]

def b12656 : Bucket := ([8302, 406, 1703], [[9, 6, 6, 4, 4, 3, 2, 1, 1, 1, 1]])

private theorem hs12656 : b12656.2.all (fun w => decide (numericShortKey w = b12656.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12656 : (mixedCheck b12656 || distinguishes numericPairs b12656) = true := by
  rw [show mixedCheck b12656 = true from (numericMixedCheck_eq b12656).symm.trans (by decide +kernel : numericMixedCheck b12656 = true), Bool.true_or]

private theorem pass12656 : (mixedCheck b12656 || distinguishes numericPairs b12656 || distinguishes area38Feature b12656) = true := by
  rw [baseline12656, Bool.true_or]

def b12657 : Bucket := ([8303, 420, 1804], [[9, 7, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12657 : b12657.2.all (fun w => decide (numericShortKey w = b12657.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12657 : (mixedCheck b12657 || distinguishes numericPairs b12657) = true := by
  rw [show mixedCheck b12657 = true from (numericMixedCheck_eq b12657).symm.trans (by decide +kernel : numericMixedCheck b12657 = true), Bool.true_or]

private theorem pass12657 : (mixedCheck b12657 || distinguishes numericPairs b12657 || distinguishes area38Feature b12657) = true := by
  rw [baseline12657, Bool.true_or]

def b12658 : Bucket := ([8304, 412, 1734], [[9, 7, 6, 5, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12658 : b12658.2.all (fun w => decide (numericShortKey w = b12658.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12658 : (mixedCheck b12658 || distinguishes numericPairs b12658) = true := by
  rw [show mixedCheck b12658 = true from (numericMixedCheck_eq b12658).symm.trans (by decide +kernel : numericMixedCheck b12658 = true), Bool.true_or]

private theorem pass12658 : (mixedCheck b12658 || distinguishes numericPairs b12658 || distinguishes area38Feature b12658) = true := by
  rw [baseline12658, Bool.true_or]

def b12659 : Bucket := ([8306, 412, 1735], [[9, 7, 5, 3, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs12659 : b12659.2.all (fun w => decide (numericShortKey w = b12659.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12659 : (mixedCheck b12659 || distinguishes numericPairs b12659) = true := by
  rw [show mixedCheck b12659 = true from (numericMixedCheck_eq b12659).symm.trans (by decide +kernel : numericMixedCheck b12659 = true), Bool.true_or]

private theorem pass12659 : (mixedCheck b12659 || distinguishes numericPairs b12659 || distinguishes area38Feature b12659) = true := by
  rw [baseline12659, Bool.true_or]

def b12660 : Bucket := ([8306, 425, 1846], [[10, 6, 6, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12660 : b12660.2.all (fun w => decide (numericShortKey w = b12660.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12660 : (mixedCheck b12660 || distinguishes numericPairs b12660) = true := by
  rw [show mixedCheck b12660 = true from (numericMixedCheck_eq b12660).symm.trans (by decide +kernel : numericMixedCheck b12660 = true), Bool.true_or]

private theorem pass12660 : (mixedCheck b12660 || distinguishes numericPairs b12660 || distinguishes area38Feature b12660) = true := by
  rw [baseline12660, Bool.true_or]

def b12661 : Bucket := ([8307, 433, 1903], [[11, 6, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12661 : b12661.2.all (fun w => decide (numericShortKey w = b12661.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12661 : (mixedCheck b12661 || distinguishes numericPairs b12661) = true := by
  rw [show mixedCheck b12661 = true from (numericMixedCheck_eq b12661).symm.trans (by decide +kernel : numericMixedCheck b12661 = true), Bool.true_or]

private theorem pass12661 : (mixedCheck b12661 || distinguishes numericPairs b12661 || distinguishes area38Feature b12661) = true := by
  rw [baseline12661, Bool.true_or]

def b12662 : Bucket := ([8311, 419, 1810], [[10, 6, 4, 4, 4, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs12662 : b12662.2.all (fun w => decide (numericShortKey w = b12662.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12662 : (mixedCheck b12662 || distinguishes numericPairs b12662) = true := by
  rw [show mixedCheck b12662 = true from (numericMixedCheck_eq b12662).symm.trans (by decide +kernel : numericMixedCheck b12662 = true), Bool.true_or]

private theorem pass12662 : (mixedCheck b12662 || distinguishes numericPairs b12662 || distinguishes area38Feature b12662) = true := by
  rw [baseline12662, Bool.true_or]

def b12663 : Bucket := ([8313, 425, 1837], [[10, 7, 6, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12663 : b12663.2.all (fun w => decide (numericShortKey w = b12663.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12663 : (mixedCheck b12663 || distinguishes numericPairs b12663) = true := by
  rw [show mixedCheck b12663 = true from (numericMixedCheck_eq b12663).symm.trans (by decide +kernel : numericMixedCheck b12663 = true), Bool.true_or]

private theorem pass12663 : (mixedCheck b12663 || distinguishes numericPairs b12663 || distinguishes area38Feature b12663) = true := by
  rw [baseline12663, Bool.true_or]

def b12664 : Bucket := ([8315, 405, 1673], [[8, 7, 5, 4, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs12664 : b12664.2.all (fun w => decide (numericShortKey w = b12664.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12664 : (mixedCheck b12664 || distinguishes numericPairs b12664) = true := by
  rw [show mixedCheck b12664 = true from (numericMixedCheck_eq b12664).symm.trans (by decide +kernel : numericMixedCheck b12664 = true), Bool.true_or]

private theorem pass12664 : (mixedCheck b12664 || distinguishes numericPairs b12664 || distinguishes area38Feature b12664) = true := by
  rw [baseline12664, Bool.true_or]

def b12665 : Bucket := ([8315, 419, 1787], [[10, 9, 5, 4, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs12665 : b12665.2.all (fun w => decide (numericShortKey w = b12665.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12665 : (mixedCheck b12665 || distinguishes numericPairs b12665) = true := by
  rw [show mixedCheck b12665 = true from (numericMixedCheck_eq b12665).symm.trans (by decide +kernel : numericMixedCheck b12665 = true), Bool.true_or]

private theorem pass12665 : (mixedCheck b12665 || distinguishes numericPairs b12665 || distinguishes area38Feature b12665) = true := by
  rw [baseline12665, Bool.true_or]

def b12666 : Bucket := ([8317, 419, 1787], [[10, 8, 4, 3, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs12666 : b12666.2.all (fun w => decide (numericShortKey w = b12666.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12666 : (mixedCheck b12666 || distinguishes numericPairs b12666) = true := by
  rw [show mixedCheck b12666 = true from (numericMixedCheck_eq b12666).symm.trans (by decide +kernel : numericMixedCheck b12666 = true), Bool.true_or]

private theorem pass12666 : (mixedCheck b12666 || distinguishes numericPairs b12666 || distinguishes area38Feature b12666) = true := by
  rw [baseline12666, Bool.true_or]

def b12667 : Bucket := ([8318, 433, 1892], [[11, 7, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12667 : b12667.2.all (fun w => decide (numericShortKey w = b12667.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12667 : (mixedCheck b12667 || distinguishes numericPairs b12667) = true := by
  rw [show mixedCheck b12667 = true from (numericMixedCheck_eq b12667).symm.trans (by decide +kernel : numericMixedCheck b12667 = true), Bool.true_or]

private theorem pass12667 : (mixedCheck b12667 || distinguishes numericPairs b12667 || distinguishes area38Feature b12667) = true := by
  rw [baseline12667, Bool.true_or]

def b12668 : Bucket := ([8321, 424, 1828], [[9, 7, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12668 : b12668.2.all (fun w => decide (numericShortKey w = b12668.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12668 : (mixedCheck b12668 || distinguishes numericPairs b12668) = true := by
  rw [show mixedCheck b12668 = true from (numericMixedCheck_eq b12668).symm.trans (by decide +kernel : numericMixedCheck b12668 = true), Bool.true_or]

private theorem pass12668 : (mixedCheck b12668 || distinguishes numericPairs b12668 || distinguishes area38Feature b12668) = true := by
  rw [baseline12668, Bool.true_or]

def b12669 : Bucket := ([8322, 415, 1774], [[10, 7, 6, 5, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs12669 : b12669.2.all (fun w => decide (numericShortKey w = b12669.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12669 : (mixedCheck b12669 || distinguishes numericPairs b12669) = true := by
  rw [show mixedCheck b12669 = true from (numericMixedCheck_eq b12669).symm.trans (by decide +kernel : numericMixedCheck b12669 = true), Bool.true_or]

private theorem pass12669 : (mixedCheck b12669 || distinguishes numericPairs b12669 || distinguishes area38Feature b12669) = true := by
  rw [baseline12669, Bool.true_or]

def b12670 : Bucket := ([8326, 407, 1714], [[10, 6, 6, 5, 3, 3, 2, 1, 1, 1], [10, 7, 6, 4, 4, 3, 1, 1, 1, 1]])

private theorem hs12670 : b12670.2.all (fun w => decide (numericShortKey w = b12670.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12670 : (mixedCheck b12670 || distinguishes numericPairs b12670) = true := by
  rw [show mixedCheck b12670 = true from (numericMixedCheck_eq b12670).symm.trans (by decide +kernel : numericMixedCheck b12670 = true), Bool.true_or]

private theorem pass12670 : (mixedCheck b12670 || distinguishes numericPairs b12670 || distinguishes area38Feature b12670) = true := by
  rw [baseline12670, Bool.true_or]

def b12671 : Bucket := ([8326, 424, 1848], [[11, 6, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12671 : b12671.2.all (fun w => decide (numericShortKey w = b12671.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12671 : (mixedCheck b12671 || distinguishes numericPairs b12671) = true := by
  rw [show mixedCheck b12671 = true from (numericMixedCheck_eq b12671).symm.trans (by decide +kernel : numericMixedCheck b12671 = true), Bool.true_or]

private theorem pass12671 : (mixedCheck b12671 || distinguishes numericPairs b12671 || distinguishes area38Feature b12671) = true := by
  rw [baseline12671, Bool.true_or]

def chunk98 : List Bucket := [b12544, b12545, b12546, b12547, b12548, b12549, b12550, b12551, b12552, b12553, b12554, b12555, b12556, b12557, b12558, b12559, b12560, b12561, b12562, b12563, b12564, b12565, b12566, b12567, b12568, b12569, b12570, b12571, b12572, b12573, b12574, b12575, b12576, b12577, b12578, b12579, b12580, b12581, b12582, b12583, b12584, b12585, b12586, b12587, b12588, b12589, b12590, b12591, b12592, b12593, b12594, b12595, b12596, b12597, b12598, b12599, b12600, b12601, b12602, b12603, b12604, b12605, b12606, b12607, b12608, b12609, b12610, b12611, b12612, b12613, b12614, b12615, b12616, b12617, b12618, b12619, b12620, b12621, b12622, b12623, b12624, b12625, b12626, b12627, b12628, b12629, b12630, b12631, b12632, b12633, b12634, b12635, b12636, b12637, b12638, b12639, b12640, b12641, b12642, b12643, b12644, b12645, b12646, b12647, b12648, b12649, b12650, b12651, b12652, b12653, b12654, b12655, b12656, b12657, b12658, b12659, b12660, b12661, b12662, b12663, b12664, b12665, b12666, b12667, b12668, b12669, b12670, b12671]

theorem chunk98_checks : chunk98.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes area38Feature g) = true := by
  simp only [chunk98, List.all_cons, List.all_nil, Bool.true_and, pass12544, pass12545, pass12546, pass12547, pass12548, pass12549, pass12550, pass12551, pass12552, pass12553, pass12554, pass12555, pass12556, pass12557, pass12558, pass12559, pass12560, pass12561, pass12562, pass12563, pass12564, pass12565, pass12566, pass12567, pass12568, pass12569, pass12570, pass12571, pass12572, pass12573, pass12574, pass12575, pass12576, pass12577, pass12578, pass12579, pass12580, pass12581, pass12582, pass12583, pass12584, pass12585, pass12586, pass12587, pass12588, pass12589, pass12590, pass12591, pass12592, pass12593, pass12594, pass12595, pass12596, pass12597, pass12598, pass12599, pass12600, pass12601, pass12602, pass12603, pass12604, pass12605, pass12606, pass12607, pass12608, pass12609, pass12610, pass12611, pass12612, pass12613, pass12614, pass12615, pass12616, pass12617, pass12618, pass12619, pass12620, pass12621, pass12622, pass12623, pass12624, pass12625, pass12626, pass12627, pass12628, pass12629, pass12630, pass12631, pass12632, pass12633, pass12634, pass12635, pass12636, pass12637, pass12638, pass12639, pass12640, pass12641, pass12642, pass12643, pass12644, pass12645, pass12646, pass12647, pass12648, pass12649, pass12650, pass12651, pass12652, pass12653, pass12654, pass12655, pass12656, pass12657, pass12658, pass12659, pass12660, pass12661, pass12662, pass12663, pass12664, pass12665, pass12666, pass12667, pass12668, pass12669, pass12670, pass12671]

theorem chunk98_keys : chunk98.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk98, List.all_cons, List.all_nil, Bool.true_and, hs12544, hs12545, hs12546, hs12547, hs12548, hs12549, hs12550, hs12551, hs12552, hs12553, hs12554, hs12555, hs12556, hs12557, hs12558, hs12559, hs12560, hs12561, hs12562, hs12563, hs12564, hs12565, hs12566, hs12567, hs12568, hs12569, hs12570, hs12571, hs12572, hs12573, hs12574, hs12575, hs12576, hs12577, hs12578, hs12579, hs12580, hs12581, hs12582, hs12583, hs12584, hs12585, hs12586, hs12587, hs12588, hs12589, hs12590, hs12591, hs12592, hs12593, hs12594, hs12595, hs12596, hs12597, hs12598, hs12599, hs12600, hs12601, hs12602, hs12603, hs12604, hs12605, hs12606, hs12607, hs12608, hs12609, hs12610, hs12611, hs12612, hs12613, hs12614, hs12615, hs12616, hs12617, hs12618, hs12619, hs12620, hs12621, hs12622, hs12623, hs12624, hs12625, hs12626, hs12627, hs12628, hs12629, hs12630, hs12631, hs12632, hs12633, hs12634, hs12635, hs12636, hs12637, hs12638, hs12639, hs12640, hs12641, hs12642, hs12643, hs12644, hs12645, hs12646, hs12647, hs12648, hs12649, hs12650, hs12651, hs12652, hs12653, hs12654, hs12655, hs12656, hs12657, hs12658, hs12659, hs12660, hs12661, hs12662, hs12663, hs12664, hs12665, hs12666, hs12667, hs12668, hs12669, hs12670, hs12671]

end AllDiagrams.NumericCompact38
