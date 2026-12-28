import ReturnFeature

import ListCornerPeriodComparison

import MemoKey

namespace AllDiagrams.NumericCompact37

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b1536 : Bucket := ([2142, 351, 1027], [[9, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1536 : b1536.2.all (fun w => decide (numericShortKey w = b1536.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1536 : (mixedCheck b1536 || distinguishes numericPairs b1536) = true := by
  rw [show mixedCheck b1536 = true from (numericMixedCheck_eq b1536).symm.trans (by decide +kernel : numericMixedCheck b1536 = true), Bool.true_or]

private theorem pass1536 : (mixedCheck b1536 || distinguishes numericPairs b1536 || distinguishes (singletonReturnSignature [32]) b1536) = true := by
  rw [baseline1536, Bool.true_or]

def b1537 : Bucket := ([2142, 386, 1120], [[16, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [16, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1537 : b1537.2.all (fun w => decide (numericShortKey w = b1537.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1537 : (mixedCheck b1537 || distinguishes numericPairs b1537) = true := by
  rw [show mixedCheck b1537 = true from (numericMixedCheck_eq b1537).symm.trans (by decide +kernel : numericMixedCheck b1537 = true), Bool.true_or]

private theorem pass1537 : (mixedCheck b1537 || distinguishes numericPairs b1537 || distinguishes (singletonReturnSignature [32]) b1537) = true := by
  rw [baseline1537, Bool.true_or]

def b1538 : Bucket := ([2143, 381, 1057], [[15, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1538 : b1538.2.all (fun w => decide (numericShortKey w = b1538.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1538 : (mixedCheck b1538 || distinguishes numericPairs b1538) = true := by
  rw [show mixedCheck b1538 = true from (numericMixedCheck_eq b1538).symm.trans (by decide +kernel : numericMixedCheck b1538 = true), Bool.true_or]

private theorem pass1538 : (mixedCheck b1538 || distinguishes numericPairs b1538 || distinguishes (singletonReturnSignature [32]) b1538) = true := by
  rw [baseline1538, Bool.true_or]

def b1539 : Bucket := ([2145, 308, 854], [[8, 8, 8, 8, 1, 1, 1, 1, 1]])

private theorem hs1539 : b1539.2.all (fun w => decide (numericShortKey w = b1539.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1539 : (mixedCheck b1539 || distinguishes numericPairs b1539) = true := by
  rw [show mixedCheck b1539 = true from (numericMixedCheck_eq b1539).symm.trans (by decide +kernel : numericMixedCheck b1539 = true), Bool.true_or]

private theorem pass1539 : (mixedCheck b1539 || distinguishes numericPairs b1539 || distinguishes (singletonReturnSignature [32]) b1539) = true := by
  rw [baseline1539, Bool.true_or]

def b1540 : Bucket := ([2146, 340, 998], [[7, 6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs1540 : b1540.2.all (fun w => decide (numericShortKey w = b1540.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1540 : (mixedCheck b1540 || distinguishes numericPairs b1540) = true := by
  rw [show mixedCheck b1540 = true from (numericMixedCheck_eq b1540).symm.trans (by decide +kernel : numericMixedCheck b1540 = true), Bool.true_or]

private theorem pass1540 : (mixedCheck b1540 || distinguishes numericPairs b1540 || distinguishes (singletonReturnSignature [32]) b1540) = true := by
  rw [baseline1540, Bool.true_or]

def b1541 : Bucket := ([2146, 385, 1123], [[15, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1541 : b1541.2.all (fun w => decide (numericShortKey w = b1541.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1541 : (mixedCheck b1541 || distinguishes numericPairs b1541) = true := by
  rw [show mixedCheck b1541 = true from (numericMixedCheck_eq b1541).symm.trans (by decide +kernel : numericMixedCheck b1541 = true), Bool.true_or]

private theorem pass1541 : (mixedCheck b1541 || distinguishes numericPairs b1541 || distinguishes (singletonReturnSignature [32]) b1541) = true := by
  rw [baseline1541, Bool.true_or]

def b1542 : Bucket := ([2147, 325, 950], [[6, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs1542 : b1542.2.all (fun w => decide (numericShortKey w = b1542.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1542 : (mixedCheck b1542 || distinguishes numericPairs b1542) = true := by
  rw [show mixedCheck b1542 = true from (numericMixedCheck_eq b1542).symm.trans (by decide +kernel : numericMixedCheck b1542 = true), Bool.true_or]

private theorem pass1542 : (mixedCheck b1542 || distinguishes numericPairs b1542 || distinguishes (singletonReturnSignature [32]) b1542) = true := by
  rw [baseline1542, Bool.true_or]

def b1543 : Bucket := ([2147, 338, 968], [[5, 5, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1543 : b1543.2.all (fun w => decide (numericShortKey w = b1543.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1543 : (mixedCheck b1543 || distinguishes numericPairs b1543) = true := by
  rw [show mixedCheck b1543 = true from (numericMixedCheck_eq b1543).symm.trans (by decide +kernel : numericMixedCheck b1543 = true), Bool.true_or]

private theorem pass1543 : (mixedCheck b1543 || distinguishes numericPairs b1543 || distinguishes (singletonReturnSignature [32]) b1543) = true := by
  rw [baseline1543, Bool.true_or]

def b1544 : Bucket := ([2148, 309, 833], [[5, 5, 5, 5, 5, 4, 3, 3, 1, 1]])

private theorem hs1544 : b1544.2.all (fun w => decide (numericShortKey w = b1544.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1544 : (mixedCheck b1544 || distinguishes numericPairs b1544) = true := by
  rw [show mixedCheck b1544 = true from (numericMixedCheck_eq b1544).symm.trans (by decide +kernel : numericMixedCheck b1544 = true), Bool.true_or]

private theorem pass1544 : (mixedCheck b1544 || distinguishes numericPairs b1544 || distinguishes (singletonReturnSignature [32]) b1544) = true := by
  rw [baseline1544, Bool.true_or]

def b1545 : Bucket := ([2148, 336, 966], [[5, 5, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1545 : b1545.2.all (fun w => decide (numericShortKey w = b1545.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1545 : (mixedCheck b1545 || distinguishes numericPairs b1545) = true := by
  rw [show mixedCheck b1545 = true from (numericMixedCheck_eq b1545).symm.trans (by decide +kernel : numericMixedCheck b1545 = true), Bool.true_or]

private theorem pass1545 : (mixedCheck b1545 || distinguishes numericPairs b1545 || distinguishes (singletonReturnSignature [32]) b1545) = true := by
  rw [baseline1545, Bool.true_or]

def b1546 : Bucket := ([2148, 370, 1068], [[9, 9, 7, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1546 : b1546.2.all (fun w => decide (numericShortKey w = b1546.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1546 : (mixedCheck b1546 || distinguishes numericPairs b1546) = true := by
  rw [show mixedCheck b1546 = true from (numericMixedCheck_eq b1546).symm.trans (by decide +kernel : numericMixedCheck b1546 = true), Bool.true_or]

private theorem pass1546 : (mixedCheck b1546 || distinguishes numericPairs b1546 || distinguishes (singletonReturnSignature [32]) b1546) = true := by
  rw [baseline1546, Bool.true_or]

def b1547 : Bucket := ([2151, 349, 991], [[5, 5, 5, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1547 : b1547.2.all (fun w => decide (numericShortKey w = b1547.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1547 : (mixedCheck b1547 || distinguishes numericPairs b1547) = true := by
  rw [show mixedCheck b1547 = true from (numericMixedCheck_eq b1547).symm.trans (by decide +kernel : numericMixedCheck b1547 = true), Bool.true_or]

private theorem pass1547 : (mixedCheck b1547 || distinguishes numericPairs b1547 || distinguishes (singletonReturnSignature [32]) b1547) = true := by
  rw [baseline1547, Bool.true_or]

def b1548 : Bucket := ([2152, 371, 1043], [[9, 7, 7, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1548 : b1548.2.all (fun w => decide (numericShortKey w = b1548.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1548 : (mixedCheck b1548 || distinguishes numericPairs b1548) = true := by
  rw [show mixedCheck b1548 = true from (numericMixedCheck_eq b1548).symm.trans (by decide +kernel : numericMixedCheck b1548 = true), Bool.true_or]

private theorem pass1548 : (mixedCheck b1548 || distinguishes numericPairs b1548 || distinguishes (singletonReturnSignature [32]) b1548) = true := by
  rw [baseline1548, Bool.true_or]

def b1549 : Bucket := ([2153, 331, 971], [[6, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1549 : b1549.2.all (fun w => decide (numericShortKey w = b1549.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1549 : (mixedCheck b1549 || distinguishes numericPairs b1549) = true := by
  rw [show mixedCheck b1549 = true from (numericMixedCheck_eq b1549).symm.trans (by decide +kernel : numericMixedCheck b1549 = true), Bool.true_or]

private theorem pass1549 : (mixedCheck b1549 || distinguishes numericPairs b1549 || distinguishes (singletonReturnSignature [32]) b1549) = true := by
  rw [baseline1549, Bool.true_or]

def b1550 : Bucket := ([2153, 345, 1005], [[7, 5, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1550 : b1550.2.all (fun w => decide (numericShortKey w = b1550.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1550 : (mixedCheck b1550 || distinguishes numericPairs b1550) = true := by
  rw [show mixedCheck b1550 = true from (numericMixedCheck_eq b1550).symm.trans (by decide +kernel : numericMixedCheck b1550 = true), Bool.true_or]

private theorem pass1550 : (mixedCheck b1550 || distinguishes numericPairs b1550 || distinguishes (singletonReturnSignature [32]) b1550) = true := by
  rw [baseline1550, Bool.true_or]

def b1551 : Bucket := ([2154, 310, 870], [[5, 5, 3, 3, 3, 3, 3, 3, 3, 3, 1, 1, 1]])

private theorem hs1551 : b1551.2.all (fun w => decide (numericShortKey w = b1551.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1551 : (mixedCheck b1551 || distinguishes numericPairs b1551) = true := by
  rw [show mixedCheck b1551 = true from (numericMixedCheck_eq b1551).symm.trans (by decide +kernel : numericMixedCheck b1551 = true), Bool.true_or]

private theorem pass1551 : (mixedCheck b1551 || distinguishes numericPairs b1551 || distinguishes (singletonReturnSignature [32]) b1551) = true := by
  rw [baseline1551, Bool.true_or]

def b1552 : Bucket := ([2154, 336, 1000], [[7, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1552 : b1552.2.all (fun w => decide (numericShortKey w = b1552.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1552 : (mixedCheck b1552 || distinguishes numericPairs b1552) = true := by
  rw [show mixedCheck b1552 = true from (numericMixedCheck_eq b1552).symm.trans (by decide +kernel : numericMixedCheck b1552 = true), Bool.true_or]

private theorem pass1552 : (mixedCheck b1552 || distinguishes numericPairs b1552 || distinguishes (singletonReturnSignature [32]) b1552) = true := by
  rw [baseline1552, Bool.true_or]

def b1553 : Bucket := ([2155, 331, 981], [[8, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2]])

private theorem hs1553 : b1553.2.all (fun w => decide (numericShortKey w = b1553.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1553 : (mixedCheck b1553 || distinguishes numericPairs b1553) = true := by
  rw [show mixedCheck b1553 = true from (numericMixedCheck_eq b1553).symm.trans (by decide +kernel : numericMixedCheck b1553 = true), Bool.true_or]

private theorem pass1553 : (mixedCheck b1553 || distinguishes numericPairs b1553 || distinguishes (singletonReturnSignature [32]) b1553) = true := by
  rw [baseline1553, Bool.true_or]

def b1554 : Bucket := ([2156, 308, 840], [[5, 5, 5, 3, 3, 3, 3, 3, 3, 3, 1]])

private theorem hs1554 : b1554.2.all (fun w => decide (numericShortKey w = b1554.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1554 : (mixedCheck b1554 || distinguishes numericPairs b1554) = true := by
  rw [show mixedCheck b1554 = true from (numericMixedCheck_eq b1554).symm.trans (by decide +kernel : numericMixedCheck b1554 = true), Bool.true_or]

private theorem pass1554 : (mixedCheck b1554 || distinguishes numericPairs b1554 || distinguishes (singletonReturnSignature [32]) b1554) = true := by
  rw [baseline1554, Bool.true_or]

def b1555 : Bucket := ([2156, 347, 922], [[6, 4, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1555 : b1555.2.all (fun w => decide (numericShortKey w = b1555.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1555 : (mixedCheck b1555 || distinguishes numericPairs b1555) = true := by
  rw [show mixedCheck b1555 = true from (numericMixedCheck_eq b1555).symm.trans (by decide +kernel : numericMixedCheck b1555 = true), Bool.true_or]

private theorem pass1555 : (mixedCheck b1555 || distinguishes numericPairs b1555 || distinguishes (singletonReturnSignature [32]) b1555) = true := by
  rw [baseline1555, Bool.true_or]

def b1556 : Bucket := ([2159, 342, 1023], [[7, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1556 : b1556.2.all (fun w => decide (numericShortKey w = b1556.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1556 : (mixedCheck b1556 || distinguishes numericPairs b1556) = true := by
  rw [show mixedCheck b1556 = true from (numericMixedCheck_eq b1556).symm.trans (by decide +kernel : numericMixedCheck b1556 = true), Bool.true_or]

private theorem pass1556 : (mixedCheck b1556 || distinguishes numericPairs b1556 || distinguishes (singletonReturnSignature [32]) b1556) = true := by
  rw [baseline1556, Bool.true_or]

def b1557 : Bucket := ([2160, 328, 964], [[8, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs1557 : b1557.2.all (fun w => decide (numericShortKey w = b1557.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1557 : (mixedCheck b1557 || distinguishes numericPairs b1557) = true := by
  rw [show mixedCheck b1557 = true from (numericMixedCheck_eq b1557).symm.trans (by decide +kernel : numericMixedCheck b1557 = true), Bool.true_or]

private theorem pass1557 : (mixedCheck b1557 || distinguishes numericPairs b1557 || distinguishes (singletonReturnSignature [32]) b1557) = true := by
  rw [baseline1557, Bool.true_or]

def b1558 : Bucket := ([2160, 328, 974], [[8, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 1]])

private theorem hs1558 : b1558.2.all (fun w => decide (numericShortKey w = b1558.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1558 : (mixedCheck b1558 || distinguishes numericPairs b1558) = true := by
  rw [show mixedCheck b1558 = true from (numericMixedCheck_eq b1558).symm.trans (by decide +kernel : numericMixedCheck b1558 = true), Bool.true_or]

private theorem pass1558 : (mixedCheck b1558 || distinguishes numericPairs b1558 || distinguishes (singletonReturnSignature [32]) b1558) = true := by
  rw [baseline1558, Bool.true_or]

def b1559 : Bucket := ([2160, 342, 982], [[6, 3, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1559 : b1559.2.all (fun w => decide (numericShortKey w = b1559.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1559 : (mixedCheck b1559 || distinguishes numericPairs b1559) = true := by
  rw [show mixedCheck b1559 = true from (numericMixedCheck_eq b1559).symm.trans (by decide +kernel : numericMixedCheck b1559 = true), Bool.true_or]

private theorem pass1559 : (mixedCheck b1559 || distinguishes numericPairs b1559 || distinguishes (singletonReturnSignature [32]) b1559) = true := by
  rw [baseline1559, Bool.true_or]

def b1560 : Bucket := ([2160, 342, 1012], [[7, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1560 : b1560.2.all (fun w => decide (numericShortKey w = b1560.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1560 : (mixedCheck b1560 || distinguishes numericPairs b1560) = true := by
  rw [show mixedCheck b1560 = true from (numericMixedCheck_eq b1560).symm.trans (by decide +kernel : numericMixedCheck b1560 = true), Bool.true_or]

private theorem pass1560 : (mixedCheck b1560 || distinguishes numericPairs b1560 || distinguishes (singletonReturnSignature [32]) b1560) = true := by
  rw [baseline1560, Bool.true_or]

def b1561 : Bucket := ([2160, 346, 1021], [[8, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1561 : b1561.2.all (fun w => decide (numericShortKey w = b1561.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1561 : (mixedCheck b1561 || distinguishes numericPairs b1561) = true := by
  rw [show mixedCheck b1561 = true from (numericMixedCheck_eq b1561).symm.trans (by decide +kernel : numericMixedCheck b1561 = true), Bool.true_or]

private theorem pass1561 : (mixedCheck b1561 || distinguishes numericPairs b1561 || distinguishes (singletonReturnSignature [32]) b1561) = true := by
  rw [baseline1561, Bool.true_or]

def b1562 : Bucket := ([2162, 340, 899], [[5, 4, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1562 : b1562.2.all (fun w => decide (numericShortKey w = b1562.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1562 : (mixedCheck b1562 || distinguishes numericPairs b1562) = true := by
  rw [show mixedCheck b1562 = true from (numericMixedCheck_eq b1562).symm.trans (by decide +kernel : numericMixedCheck b1562 = true), Bool.true_or]

private theorem pass1562 : (mixedCheck b1562 || distinguishes numericPairs b1562 || distinguishes (singletonReturnSignature [32]) b1562) = true := by
  rw [baseline1562, Bool.true_or]

def b1563 : Bucket := ([2162, 340, 980], [[6, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1563 : b1563.2.all (fun w => decide (numericShortKey w = b1563.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1563 : (mixedCheck b1563 || distinguishes numericPairs b1563) = true := by
  rw [show mixedCheck b1563 = true from (numericMixedCheck_eq b1563).symm.trans (by decide +kernel : numericMixedCheck b1563 = true), Bool.true_or]

private theorem pass1563 : (mixedCheck b1563 || distinguishes numericPairs b1563 || distinguishes (singletonReturnSignature [32]) b1563) = true := by
  rw [baseline1563, Bool.true_or]

def b1564 : Bucket := ([2163, 295, 780], [[6, 6, 5, 4, 4, 4, 4, 4]])

private theorem hs1564 : b1564.2.all (fun w => decide (numericShortKey w = b1564.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1564 : (mixedCheck b1564 || distinguishes numericPairs b1564) = true := by
  rw [show mixedCheck b1564 = true from (numericMixedCheck_eq b1564).symm.trans (by decide +kernel : numericMixedCheck b1564 = true), Bool.true_or]

private theorem pass1564 : (mixedCheck b1564 || distinguishes numericPairs b1564 || distinguishes (singletonReturnSignature [32]) b1564) = true := by
  rw [baseline1564, Bool.true_or]

def b1565 : Bucket := ([2163, 298, 819], [[7, 4, 4, 4, 4, 4, 4, 4, 2]])

private theorem hs1565 : b1565.2.all (fun w => decide (numericShortKey w = b1565.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1565 : (mixedCheck b1565 || distinguishes numericPairs b1565) = true := by
  rw [show mixedCheck b1565 = true from (numericMixedCheck_eq b1565).symm.trans (by decide +kernel : numericMixedCheck b1565 = true), Bool.true_or]

private theorem pass1565 : (mixedCheck b1565 || distinguishes numericPairs b1565 || distinguishes (singletonReturnSignature [32]) b1565) = true := by
  rw [baseline1565, Bool.true_or]

def b1566 : Bucket := ([2163, 365, 1123], [[10, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1566 : b1566.2.all (fun w => decide (numericShortKey w = b1566.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1566 : (mixedCheck b1566 || distinguishes numericPairs b1566) = true := by
  rw [show mixedCheck b1566 = true from (numericMixedCheck_eq b1566).symm.trans (by decide +kernel : numericMixedCheck b1566 = true), Bool.true_or]

private theorem pass1566 : (mixedCheck b1566 || distinguishes numericPairs b1566 || distinguishes (singletonReturnSignature [32]) b1566) = true := by
  rw [baseline1566, Bool.true_or]

def b1567 : Bucket := ([2163, 383, 1067], [[16, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1567 : b1567.2.all (fun w => decide (numericShortKey w = b1567.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1567 : (mixedCheck b1567 || distinguishes numericPairs b1567) = true := by
  rw [show mixedCheck b1567 = true from (numericMixedCheck_eq b1567).symm.trans (by decide +kernel : numericMixedCheck b1567 = true), Bool.true_or]

private theorem pass1567 : (mixedCheck b1567 || distinguishes numericPairs b1567 || distinguishes (singletonReturnSignature [32]) b1567) = true := by
  rw [baseline1567, Bool.true_or]

def b1568 : Bucket := ([2164, 326, 960], [[7, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 1]])

private theorem hs1568 : b1568.2.all (fun w => decide (numericShortKey w = b1568.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1568 : (mixedCheck b1568 || distinguishes numericPairs b1568) = true := by
  rw [show mixedCheck b1568 = true from (numericMixedCheck_eq b1568).symm.trans (by decide +kernel : numericMixedCheck b1568 = true), Bool.true_or]

private theorem pass1568 : (mixedCheck b1568 || distinguishes numericPairs b1568 || distinguishes (singletonReturnSignature [32]) b1568) = true := by
  rw [baseline1568, Bool.true_or]

def b1569 : Bucket := ([2165, 332, 897], [[5, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1569 : b1569.2.all (fun w => decide (numericShortKey w = b1569.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1569 : (mixedCheck b1569 || distinguishes numericPairs b1569) = true := by
  rw [show mixedCheck b1569 = true from (numericMixedCheck_eq b1569).symm.trans (by decide +kernel : numericMixedCheck b1569 = true), Bool.true_or]

private theorem pass1569 : (mixedCheck b1569 || distinguishes numericPairs b1569 || distinguishes (singletonReturnSignature [32]) b1569) = true := by
  rw [baseline1569, Bool.true_or]

def b1570 : Bucket := ([2165, 336, 999], [[7, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs1570 : b1570.2.all (fun w => decide (numericShortKey w = b1570.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1570 : (mixedCheck b1570 || distinguishes numericPairs b1570) = true := by
  rw [show mixedCheck b1570 = true from (numericMixedCheck_eq b1570).symm.trans (by decide +kernel : numericMixedCheck b1570 = true), Bool.true_or]

private theorem pass1570 : (mixedCheck b1570 || distinguishes numericPairs b1570 || distinguishes (singletonReturnSignature [32]) b1570) = true := by
  rw [baseline1570, Bool.true_or]

def b1571 : Bucket := ([2165, 351, 1020], [[10, 9, 9, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1571 : b1571.2.all (fun w => decide (numericShortKey w = b1571.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1571 : (mixedCheck b1571 || distinguishes numericPairs b1571) = true := by
  rw [show mixedCheck b1571 = true from (numericMixedCheck_eq b1571).symm.trans (by decide +kernel : numericMixedCheck b1571 = true), Bool.true_or]

private theorem pass1571 : (mixedCheck b1571 || distinguishes numericPairs b1571 || distinguishes (singletonReturnSignature [32]) b1571) = true := by
  rw [baseline1571, Bool.true_or]

def b1572 : Bucket := ([2165, 356, 1006], [[8, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1572 : b1572.2.all (fun w => decide (numericShortKey w = b1572.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1572 : (mixedCheck b1572 || distinguishes numericPairs b1572) = true := by
  rw [show mixedCheck b1572 = true from (numericMixedCheck_eq b1572).symm.trans (by decide +kernel : numericMixedCheck b1572 = true), Bool.true_or]

private theorem pass1572 : (mixedCheck b1572 || distinguishes numericPairs b1572 || distinguishes (singletonReturnSignature [32]) b1572) = true := by
  rw [baseline1572, Bool.true_or]

def b1573 : Bucket := ([2166, 292, 768], [[6, 6, 5, 5, 5, 5, 4, 1]])

private theorem hs1573 : b1573.2.all (fun w => decide (numericShortKey w = b1573.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1573 : (mixedCheck b1573 || distinguishes numericPairs b1573) = true := by
  rw [show mixedCheck b1573 = true from (numericMixedCheck_eq b1573).symm.trans (by decide +kernel : numericMixedCheck b1573 = true), Bool.true_or]

private theorem pass1573 : (mixedCheck b1573 || distinguishes numericPairs b1573 || distinguishes (singletonReturnSignature [32]) b1573) = true := by
  rw [baseline1573, Bool.true_or]

def b1574 : Bucket := ([2166, 344, 1028], [[7, 4, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1574 : b1574.2.all (fun w => decide (numericShortKey w = b1574.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1574 : (mixedCheck b1574 || distinguishes numericPairs b1574) = true := by
  rw [show mixedCheck b1574 = true from (numericMixedCheck_eq b1574).symm.trans (by decide +kernel : numericMixedCheck b1574 = true), Bool.true_or]

private theorem pass1574 : (mixedCheck b1574 || distinguishes numericPairs b1574 || distinguishes (singletonReturnSignature [32]) b1574) = true := by
  rw [baseline1574, Bool.true_or]

def b1575 : Bucket := ([2167, 348, 949], [[7, 6, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1575 : b1575.2.all (fun w => decide (numericShortKey w = b1575.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1575 : (mixedCheck b1575 || distinguishes numericPairs b1575) = true := by
  rw [show mixedCheck b1575 = true from (numericMixedCheck_eq b1575).symm.trans (by decide +kernel : numericMixedCheck b1575 = true), Bool.true_or]

private theorem pass1575 : (mixedCheck b1575 || distinguishes numericPairs b1575 || distinguishes (singletonReturnSignature [32]) b1575) = true := by
  rw [baseline1575, Bool.true_or]

def b1576 : Bucket := ([2167, 359, 1005], [[8, 7, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1576 : b1576.2.all (fun w => decide (numericShortKey w = b1576.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1576 : (mixedCheck b1576 || distinguishes numericPairs b1576) = true := by
  rw [show mixedCheck b1576 = true from (numericMixedCheck_eq b1576).symm.trans (by decide +kernel : numericMixedCheck b1576 = true), Bool.true_or]

private theorem pass1576 : (mixedCheck b1576 || distinguishes numericPairs b1576 || distinguishes (singletonReturnSignature [32]) b1576) = true := by
  rw [baseline1576, Bool.true_or]

def b1577 : Bucket := ([2170, 356, 972], [[7, 7, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1577 : b1577.2.all (fun w => decide (numericShortKey w = b1577.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1577 : (mixedCheck b1577 || distinguishes numericPairs b1577) = true := by
  rw [show mixedCheck b1577 = true from (numericMixedCheck_eq b1577).symm.trans (by decide +kernel : numericMixedCheck b1577 = true), Bool.true_or]

private theorem pass1577 : (mixedCheck b1577 || distinguishes numericPairs b1577 || distinguishes (singletonReturnSignature [32]) b1577) = true := by
  rw [baseline1577, Bool.true_or]

def b1578 : Bucket := ([2170, 364, 1124], [[10, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1578 : b1578.2.all (fun w => decide (numericShortKey w = b1578.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1578 : (mixedCheck b1578 || distinguishes numericPairs b1578) = true := by
  rw [show mixedCheck b1578 = true from (numericMixedCheck_eq b1578).symm.trans (by decide +kernel : numericMixedCheck b1578 = true), Bool.true_or]

private theorem pass1578 : (mixedCheck b1578 || distinguishes numericPairs b1578 || distinguishes (singletonReturnSignature [32]) b1578) = true := by
  rw [baseline1578, Bool.true_or]

def b1579 : Bucket := ([2170, 365, 1032], [[11, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1579 : b1579.2.all (fun w => decide (numericShortKey w = b1579.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1579 : (mixedCheck b1579 || distinguishes numericPairs b1579) = true := by
  rw [show mixedCheck b1579 = true from (numericMixedCheck_eq b1579).symm.trans (by decide +kernel : numericMixedCheck b1579 = true), Bool.true_or]

private theorem pass1579 : (mixedCheck b1579 || distinguishes numericPairs b1579 || distinguishes (singletonReturnSignature [32]) b1579) = true := by
  rw [baseline1579, Bool.true_or]

def b1580 : Bucket := ([2172, 311, 862], [[5, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs1580 : b1580.2.all (fun w => decide (numericShortKey w = b1580.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1580 : (mixedCheck b1580 || distinguishes numericPairs b1580) = true := by
  rw [show mixedCheck b1580 = true from (numericMixedCheck_eq b1580).symm.trans (by decide +kernel : numericMixedCheck b1580 = true), Bool.true_or]

private theorem pass1580 : (mixedCheck b1580 || distinguishes numericPairs b1580 || distinguishes (singletonReturnSignature [32]) b1580) = true := by
  rw [baseline1580, Bool.true_or]

def b1581 : Bucket := ([2172, 326, 878], [[5, 4, 4, 4, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1581 : b1581.2.all (fun w => decide (numericShortKey w = b1581.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1581 : (mixedCheck b1581 || distinguishes numericPairs b1581) = true := by
  rw [show mixedCheck b1581 = true from (numericMixedCheck_eq b1581).symm.trans (by decide +kernel : numericMixedCheck b1581 = true), Bool.true_or]

private theorem pass1581 : (mixedCheck b1581 || distinguishes numericPairs b1581 || distinguishes (singletonReturnSignature [32]) b1581) = true := by
  rw [baseline1581, Bool.true_or]

def b1582 : Bucket := ([2172, 337, 925], [[7, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1582 : b1582.2.all (fun w => decide (numericShortKey w = b1582.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1582 : (mixedCheck b1582 || distinguishes numericPairs b1582) = true := by
  rw [show mixedCheck b1582 = true from (numericMixedCheck_eq b1582).symm.trans (by decide +kernel : numericMixedCheck b1582 = true), Bool.true_or]

private theorem pass1582 : (mixedCheck b1582 || distinguishes numericPairs b1582 || distinguishes (singletonReturnSignature [32]) b1582) = true := by
  rw [baseline1582, Bool.true_or]

def b1583 : Bucket := ([2172, 366, 1120], [[11, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs1583 : b1583.2.all (fun w => decide (numericShortKey w = b1583.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1583 : (mixedCheck b1583 || distinguishes numericPairs b1583) = true := by
  rw [show mixedCheck b1583 = true from (numericMixedCheck_eq b1583).symm.trans (by decide +kernel : numericMixedCheck b1583 = true), Bool.true_or]

private theorem pass1583 : (mixedCheck b1583 || distinguishes numericPairs b1583 || distinguishes (singletonReturnSignature [32]) b1583) = true := by
  rw [baseline1583, Bool.true_or]

def b1584 : Bucket := ([2174, 297, 800], [[7, 7, 7, 7, 6, 1, 1, 1]])

private theorem hs1584 : b1584.2.all (fun w => decide (numericShortKey w = b1584.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1584 : (mixedCheck b1584 || distinguishes numericPairs b1584) = true := by
  rw [show mixedCheck b1584 = true from (numericMixedCheck_eq b1584).symm.trans (by decide +kernel : numericMixedCheck b1584 = true), Bool.true_or]

private theorem pass1584 : (mixedCheck b1584 || distinguishes numericPairs b1584 || distinguishes (singletonReturnSignature [32]) b1584) = true := by
  rw [baseline1584, Bool.true_or]

def b1585 : Bucket := ([2174, 343, 921], [[5, 4, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1585 : b1585.2.all (fun w => decide (numericShortKey w = b1585.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1585 : (mixedCheck b1585 || distinguishes numericPairs b1585) = true := by
  rw [show mixedCheck b1585 = true from (numericMixedCheck_eq b1585).symm.trans (by decide +kernel : numericMixedCheck b1585 = true), Bool.true_or]

private theorem pass1585 : (mixedCheck b1585 || distinguishes numericPairs b1585 || distinguishes (singletonReturnSignature [32]) b1585) = true := by
  rw [baseline1585, Bool.true_or]

def b1586 : Bucket := ([2175, 316, 883], [[5, 5, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs1586 : b1586.2.all (fun w => decide (numericShortKey w = b1586.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1586 : (mixedCheck b1586 || distinguishes numericPairs b1586) = true := by
  rw [show mixedCheck b1586 = true from (numericMixedCheck_eq b1586).symm.trans (by decide +kernel : numericMixedCheck b1586 = true), Bool.true_or]

private theorem pass1586 : (mixedCheck b1586 || distinguishes numericPairs b1586 || distinguishes (singletonReturnSignature [32]) b1586) = true := by
  rw [baseline1586, Bool.true_or]

def b1587 : Bucket := ([2175, 347, 1025], [[8, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1587 : b1587.2.all (fun w => decide (numericShortKey w = b1587.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1587 : (mixedCheck b1587 || distinguishes numericPairs b1587) = true := by
  rw [show mixedCheck b1587 = true from (numericMixedCheck_eq b1587).symm.trans (by decide +kernel : numericMixedCheck b1587 = true), Bool.true_or]

private theorem pass1587 : (mixedCheck b1587 || distinguishes numericPairs b1587 || distinguishes (singletonReturnSignature [32]) b1587) = true := by
  rw [baseline1587, Bool.true_or]

def b1588 : Bucket := ([2175, 384, 1123], [[13, 8, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1588 : b1588.2.all (fun w => decide (numericShortKey w = b1588.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1588 : (mixedCheck b1588 || distinguishes numericPairs b1588) = true := by
  rw [show mixedCheck b1588 = true from (numericMixedCheck_eq b1588).symm.trans (by decide +kernel : numericMixedCheck b1588 = true), Bool.true_or]

private theorem pass1588 : (mixedCheck b1588 || distinguishes numericPairs b1588 || distinguishes (singletonReturnSignature [32]) b1588) = true := by
  rw [baseline1588, Bool.true_or]

def b1589 : Bucket := ([2176, 342, 1000], [[7, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1589 : b1589.2.all (fun w => decide (numericShortKey w = b1589.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1589 : (mixedCheck b1589 || distinguishes numericPairs b1589) = true := by
  rw [show mixedCheck b1589 = true from (numericMixedCheck_eq b1589).symm.trans (by decide +kernel : numericMixedCheck b1589 = true), Bool.true_or]

private theorem pass1589 : (mixedCheck b1589 || distinguishes numericPairs b1589 || distinguishes (singletonReturnSignature [32]) b1589) = true := by
  rw [baseline1589, Bool.true_or]

def b1590 : Bucket := ([2176, 368, 1039], [[9, 7, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1590 : b1590.2.all (fun w => decide (numericShortKey w = b1590.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1590 : (mixedCheck b1590 || distinguishes numericPairs b1590) = true := by
  rw [show mixedCheck b1590 = true from (numericMixedCheck_eq b1590).symm.trans (by decide +kernel : numericMixedCheck b1590 = true), Bool.true_or]

private theorem pass1590 : (mixedCheck b1590 || distinguishes numericPairs b1590 || distinguishes (singletonReturnSignature [32]) b1590) = true := by
  rw [baseline1590, Bool.true_or]

def b1591 : Bucket := ([2176, 370, 1120], [[12, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs1591 : b1591.2.all (fun w => decide (numericShortKey w = b1591.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1591 : (mixedCheck b1591 || distinguishes numericPairs b1591) = true := by
  rw [show mixedCheck b1591 = true from (numericMixedCheck_eq b1591).symm.trans (by decide +kernel : numericMixedCheck b1591 = true), Bool.true_or]

private theorem pass1591 : (mixedCheck b1591 || distinguishes numericPairs b1591 || distinguishes (singletonReturnSignature [32]) b1591) = true := by
  rw [baseline1591, Bool.true_or]

def b1592 : Bucket := ([2178, 334, 898], [[6, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1592 : b1592.2.all (fun w => decide (numericShortKey w = b1592.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1592 : (mixedCheck b1592 || distinguishes numericPairs b1592) = true := by
  rw [show mixedCheck b1592 = true from (numericMixedCheck_eq b1592).symm.trans (by decide +kernel : numericMixedCheck b1592 = true), Bool.true_or]

private theorem pass1592 : (mixedCheck b1592 || distinguishes numericPairs b1592 || distinguishes (singletonReturnSignature [32]) b1592) = true := by
  rw [baseline1592, Bool.true_or]

def b1593 : Bucket := ([2180, 303, 831], [[7, 4, 4, 4, 4, 4, 4, 3, 3]])

private theorem hs1593 : b1593.2.all (fun w => decide (numericShortKey w = b1593.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1593 : (mixedCheck b1593 || distinguishes numericPairs b1593) = true := by
  rw [show mixedCheck b1593 = true from (numericMixedCheck_eq b1593).symm.trans (by decide +kernel : numericMixedCheck b1593 = true), Bool.true_or]

private theorem pass1593 : (mixedCheck b1593 || distinguishes numericPairs b1593 || distinguishes (singletonReturnSignature [32]) b1593) = true := by
  rw [baseline1593, Bool.true_or]

def b1594 : Bucket := ([2180, 348, 1024], [[8, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1594 : b1594.2.all (fun w => decide (numericShortKey w = b1594.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1594 : (mixedCheck b1594 || distinguishes numericPairs b1594) = true := by
  rw [show mixedCheck b1594 = true from (numericMixedCheck_eq b1594).symm.trans (by decide +kernel : numericMixedCheck b1594 = true), Bool.true_or]

private theorem pass1594 : (mixedCheck b1594 || distinguishes numericPairs b1594 || distinguishes (singletonReturnSignature [32]) b1594) = true := by
  rw [baseline1594, Bool.true_or]

def b1595 : Bucket := ([2181, 314, 870], [[5, 4, 4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs1595 : b1595.2.all (fun w => decide (numericShortKey w = b1595.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1595 : (mixedCheck b1595 || distinguishes numericPairs b1595) = true := by
  rw [show mixedCheck b1595 = true from (numericMixedCheck_eq b1595).symm.trans (by decide +kernel : numericMixedCheck b1595 = true), Bool.true_or]

private theorem pass1595 : (mixedCheck b1595 || distinguishes numericPairs b1595 || distinguishes (singletonReturnSignature [32]) b1595) = true := by
  rw [baseline1595, Bool.true_or]

def b1596 : Bucket := ([2181, 337, 937], [[5, 5, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1596 : b1596.2.all (fun w => decide (numericShortKey w = b1596.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1596 : (mixedCheck b1596 || distinguishes numericPairs b1596) = true := by
  rw [show mixedCheck b1596 = true from (numericMixedCheck_eq b1596).symm.trans (by decide +kernel : numericMixedCheck b1596 = true), Bool.true_or]

private theorem pass1596 : (mixedCheck b1596 || distinguishes numericPairs b1596 || distinguishes (singletonReturnSignature [32]) b1596) = true := by
  rw [baseline1596, Bool.true_or]

def b1597 : Bucket := ([2181, 338, 1013], [[8, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs1597 : b1597.2.all (fun w => decide (numericShortKey w = b1597.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1597 : (mixedCheck b1597 || distinguishes numericPairs b1597) = true := by
  rw [show mixedCheck b1597 = true from (numericMixedCheck_eq b1597).symm.trans (by decide +kernel : numericMixedCheck b1597 = true), Bool.true_or]

private theorem pass1597 : (mixedCheck b1597 || distinguishes numericPairs b1597 || distinguishes (singletonReturnSignature [32]) b1597) = true := by
  rw [baseline1597, Bool.true_or]

def b1598 : Bucket := ([2181, 363, 1080], [[10, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1598 : b1598.2.all (fun w => decide (numericShortKey w = b1598.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1598 : (mixedCheck b1598 || distinguishes numericPairs b1598) = true := by
  rw [show mixedCheck b1598 = true from (numericMixedCheck_eq b1598).symm.trans (by decide +kernel : numericMixedCheck b1598 = true), Bool.true_or]

private theorem pass1598 : (mixedCheck b1598 || distinguishes numericPairs b1598 || distinguishes (singletonReturnSignature [32]) b1598) = true := by
  rw [baseline1598, Bool.true_or]

def b1599 : Bucket := ([2181, 373, 1090], [[11, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1599 : b1599.2.all (fun w => decide (numericShortKey w = b1599.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1599 : (mixedCheck b1599 || distinguishes numericPairs b1599) = true := by
  rw [show mixedCheck b1599 = true from (numericMixedCheck_eq b1599).symm.trans (by decide +kernel : numericMixedCheck b1599 = true), Bool.true_or]

private theorem pass1599 : (mixedCheck b1599 || distinguishes numericPairs b1599 || distinguishes (singletonReturnSignature [32]) b1599) = true := by
  rw [baseline1599, Bool.true_or]

def b1600 : Bucket := ([2181, 383, 1123], [[13, 9, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1600 : b1600.2.all (fun w => decide (numericShortKey w = b1600.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1600 : (mixedCheck b1600 || distinguishes numericPairs b1600) = true := by
  rw [show mixedCheck b1600 = true from (numericMixedCheck_eq b1600).symm.trans (by decide +kernel : numericMixedCheck b1600 = true), Bool.true_or]

private theorem pass1600 : (mixedCheck b1600 || distinguishes numericPairs b1600 || distinguishes (singletonReturnSignature [32]) b1600) = true := by
  rw [baseline1600, Bool.true_or]

def b1601 : Bucket := ([2182, 376, 1138], [[12, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1601 : b1601.2.all (fun w => decide (numericShortKey w = b1601.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1601 : (mixedCheck b1601 || distinguishes numericPairs b1601) = true := by
  rw [show mixedCheck b1601 = true from (numericMixedCheck_eq b1601).symm.trans (by decide +kernel : numericMixedCheck b1601 = true), Bool.true_or]

private theorem pass1601 : (mixedCheck b1601 || distinguishes numericPairs b1601 || distinguishes (singletonReturnSignature [32]) b1601) = true := by
  rw [baseline1601, Bool.true_or]

def b1602 : Bucket := ([2182, 378, 1126], [[11, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1602 : b1602.2.all (fun w => decide (numericShortKey w = b1602.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1602 : (mixedCheck b1602 || distinguishes numericPairs b1602) = true := by
  rw [show mixedCheck b1602 = true from (numericMixedCheck_eq b1602).symm.trans (by decide +kernel : numericMixedCheck b1602 = true), Bool.true_or]

private theorem pass1602 : (mixedCheck b1602 || distinguishes numericPairs b1602 || distinguishes (singletonReturnSignature [32]) b1602) = true := by
  rw [baseline1602, Bool.true_or]

def b1603 : Bucket := ([2184, 325, 865], [[5, 5, 5, 5, 5, 2, 2, 2, 2, 2, 2]])

private theorem hs1603 : b1603.2.all (fun w => decide (numericShortKey w = b1603.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1603 : (mixedCheck b1603 || distinguishes numericPairs b1603) = true := by
  rw [show mixedCheck b1603 = true from (numericMixedCheck_eq b1603).symm.trans (by decide +kernel : numericMixedCheck b1603 = true), Bool.true_or]

private theorem pass1603 : (mixedCheck b1603 || distinguishes numericPairs b1603 || distinguishes (singletonReturnSignature [32]) b1603) = true := by
  rw [baseline1603, Bool.true_or]

def b1604 : Bucket := ([2184, 370, 1045], [[10, 7, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1604 : b1604.2.all (fun w => decide (numericShortKey w = b1604.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1604 : (mixedCheck b1604 || distinguishes numericPairs b1604) = true := by
  rw [show mixedCheck b1604 = true from (numericMixedCheck_eq b1604).symm.trans (by decide +kernel : numericMixedCheck b1604 = true), Bool.true_or]

private theorem pass1604 : (mixedCheck b1604 || distinguishes numericPairs b1604 || distinguishes (singletonReturnSignature [32]) b1604) = true := by
  rw [baseline1604, Bool.true_or]

def b1605 : Bucket := ([2185, 350, 988], [[8, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1605 : b1605.2.all (fun w => decide (numericShortKey w = b1605.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1605 : (mixedCheck b1605 || distinguishes numericPairs b1605) = true := by
  rw [show mixedCheck b1605 = true from (numericMixedCheck_eq b1605).symm.trans (by decide +kernel : numericMixedCheck b1605 = true), Bool.true_or]

private theorem pass1605 : (mixedCheck b1605 || distinguishes numericPairs b1605 || distinguishes (singletonReturnSignature [32]) b1605) = true := by
  rw [baseline1605, Bool.true_or]

def b1606 : Bucket := ([2185, 352, 1045], [[7, 7, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs1606 : b1606.2.all (fun w => decide (numericShortKey w = b1606.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1606 : (mixedCheck b1606 || distinguishes numericPairs b1606) = true := by
  rw [show mixedCheck b1606 = true from (numericMixedCheck_eq b1606).symm.trans (by decide +kernel : numericMixedCheck b1606 = true), Bool.true_or]

private theorem pass1606 : (mixedCheck b1606 || distinguishes numericPairs b1606 || distinguishes (singletonReturnSignature [32]) b1606) = true := by
  rw [baseline1606, Bool.true_or]

def b1607 : Bucket := ([2186, 341, 926], [[8, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1607 : b1607.2.all (fun w => decide (numericShortKey w = b1607.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1607 : (mixedCheck b1607 || distinguishes numericPairs b1607) = true := by
  rw [show mixedCheck b1607 = true from (numericMixedCheck_eq b1607).symm.trans (by decide +kernel : numericMixedCheck b1607 = true), Bool.true_or]

private theorem pass1607 : (mixedCheck b1607 || distinguishes numericPairs b1607 || distinguishes (singletonReturnSignature [32]) b1607) = true := by
  rw [baseline1607, Bool.true_or]

def b1608 : Bucket := ([2187, 343, 979], [[5, 5, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1608 : b1608.2.all (fun w => decide (numericShortKey w = b1608.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1608 : (mixedCheck b1608 || distinguishes numericPairs b1608) = true := by
  rw [show mixedCheck b1608 = true from (numericMixedCheck_eq b1608).symm.trans (by decide +kernel : numericMixedCheck b1608 = true), Bool.true_or]

private theorem pass1608 : (mixedCheck b1608 || distinguishes numericPairs b1608 || distinguishes (singletonReturnSignature [32]) b1608) = true := by
  rw [baseline1608, Bool.true_or]

def b1609 : Bucket := ([2189, 340, 922], [[6, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1609 : b1609.2.all (fun w => decide (numericShortKey w = b1609.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1609 : (mixedCheck b1609 || distinguishes numericPairs b1609) = true := by
  rw [show mixedCheck b1609 = true from (numericMixedCheck_eq b1609).symm.trans (by decide +kernel : numericMixedCheck b1609 = true), Bool.true_or]

private theorem pass1609 : (mixedCheck b1609 || distinguishes numericPairs b1609 || distinguishes (singletonReturnSignature [32]) b1609) = true := by
  rw [baseline1609, Bool.true_or]

def b1610 : Bucket := ([2190, 328, 963], [[6, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs1610 : b1610.2.all (fun w => decide (numericShortKey w = b1610.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1610 : (mixedCheck b1610 || distinguishes numericPairs b1610) = true := by
  rw [show mixedCheck b1610 = true from (numericMixedCheck_eq b1610).symm.trans (by decide +kernel : numericMixedCheck b1610 = true), Bool.true_or]

private theorem pass1610 : (mixedCheck b1610 || distinguishes numericPairs b1610 || distinguishes (singletonReturnSignature [32]) b1610) = true := by
  rw [baseline1610, Bool.true_or]

def b1611 : Bucket := ([2191, 351, 940], [[5, 5, 5, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1611 : b1611.2.all (fun w => decide (numericShortKey w = b1611.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1611 : (mixedCheck b1611 || distinguishes numericPairs b1611) = true := by
  rw [show mixedCheck b1611 = true from (numericMixedCheck_eq b1611).symm.trans (by decide +kernel : numericMixedCheck b1611 = true), Bool.true_or]

private theorem pass1611 : (mixedCheck b1611 || distinguishes numericPairs b1611 || distinguishes (singletonReturnSignature [32]) b1611) = true := by
  rw [baseline1611, Bool.true_or]

def b1612 : Bucket := ([2191, 355, 938], [[6, 6, 6, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1612 : b1612.2.all (fun w => decide (numericShortKey w = b1612.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1612 : (mixedCheck b1612 || distinguishes numericPairs b1612) = true := by
  rw [show mixedCheck b1612 = true from (numericMixedCheck_eq b1612).symm.trans (by decide +kernel : numericMixedCheck b1612 = true), Bool.true_or]

private theorem pass1612 : (mixedCheck b1612 || distinguishes numericPairs b1612 || distinguishes (singletonReturnSignature [32]) b1612) = true := by
  rw [baseline1612, Bool.true_or]

def b1613 : Bucket := ([2191, 369, 1126], [[10, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1613 : b1613.2.all (fun w => decide (numericShortKey w = b1613.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1613 : (mixedCheck b1613 || distinguishes numericPairs b1613) = true := by
  rw [show mixedCheck b1613 = true from (numericMixedCheck_eq b1613).symm.trans (by decide +kernel : numericMixedCheck b1613 = true), Bool.true_or]

private theorem pass1613 : (mixedCheck b1613 || distinguishes numericPairs b1613 || distinguishes (singletonReturnSignature [32]) b1613) = true := by
  rw [baseline1613, Bool.true_or]

def b1614 : Bucket := ([2192, 338, 994], [[6, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1614 : b1614.2.all (fun w => decide (numericShortKey w = b1614.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1614 : (mixedCheck b1614 || distinguishes numericPairs b1614) = true := by
  rw [show mixedCheck b1614 = true from (numericMixedCheck_eq b1614).symm.trans (by decide +kernel : numericMixedCheck b1614 = true), Bool.true_or]

private theorem pass1614 : (mixedCheck b1614 || distinguishes numericPairs b1614 || distinguishes (singletonReturnSignature [32]) b1614) = true := by
  rw [baseline1614, Bool.true_or]

def b1615 : Bucket := ([2192, 386, 1138], [[14, 7, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1615 : b1615.2.all (fun w => decide (numericShortKey w = b1615.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1615 : (mixedCheck b1615 || distinguishes numericPairs b1615) = true := by
  rw [show mixedCheck b1615 = true from (numericMixedCheck_eq b1615).symm.trans (by decide +kernel : numericMixedCheck b1615 = true), Bool.true_or]

private theorem pass1615 : (mixedCheck b1615 || distinguishes numericPairs b1615 || distinguishes (singletonReturnSignature [32]) b1615) = true := by
  rw [baseline1615, Bool.true_or]

def b1616 : Bucket := ([2193, 375, 1045], [[10, 9, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1616 : b1616.2.all (fun w => decide (numericShortKey w = b1616.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1616 : (mixedCheck b1616 || distinguishes numericPairs b1616) = true := by
  rw [show mixedCheck b1616 = true from (numericMixedCheck_eq b1616).symm.trans (by decide +kernel : numericMixedCheck b1616 = true), Bool.true_or]

private theorem pass1616 : (mixedCheck b1616 || distinguishes numericPairs b1616 || distinguishes (singletonReturnSignature [32]) b1616) = true := by
  rw [baseline1616, Bool.true_or]

def b1617 : Bucket := ([2194, 352, 1034], [[9, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1617 : b1617.2.all (fun w => decide (numericShortKey w = b1617.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1617 : (mixedCheck b1617 || distinguishes numericPairs b1617) = true := by
  rw [show mixedCheck b1617 = true from (numericMixedCheck_eq b1617).symm.trans (by decide +kernel : numericMixedCheck b1617 = true), Bool.true_or]

private theorem pass1617 : (mixedCheck b1617 || distinguishes numericPairs b1617 || distinguishes (singletonReturnSignature [32]) b1617) = true := by
  rw [baseline1617, Bool.true_or]

def b1618 : Bucket := ([2195, 331, 915], [[5, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1618 : b1618.2.all (fun w => decide (numericShortKey w = b1618.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1618 : (mixedCheck b1618 || distinguishes numericPairs b1618) = true := by
  rw [show mixedCheck b1618 = true from (numericMixedCheck_eq b1618).symm.trans (by decide +kernel : numericMixedCheck b1618 = true), Bool.true_or]

private theorem pass1618 : (mixedCheck b1618 || distinguishes numericPairs b1618 || distinguishes (singletonReturnSignature [32]) b1618) = true := by
  rw [baseline1618, Bool.true_or]

def b1619 : Bucket := ([2196, 372, 1050], [[9, 8, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1619 : b1619.2.all (fun w => decide (numericShortKey w = b1619.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1619 : (mixedCheck b1619 || distinguishes numericPairs b1619) = true := by
  rw [show mixedCheck b1619 = true from (numericMixedCheck_eq b1619).symm.trans (by decide +kernel : numericMixedCheck b1619 = true), Bool.true_or]

private theorem pass1619 : (mixedCheck b1619 || distinguishes numericPairs b1619 || distinguishes (singletonReturnSignature [32]) b1619) = true := by
  rw [baseline1619, Bool.true_or]

def b1620 : Bucket := ([2196, 374, 1028], [[10, 10, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1620 : b1620.2.all (fun w => decide (numericShortKey w = b1620.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1620 : (mixedCheck b1620 || distinguishes numericPairs b1620) = true := by
  rw [show mixedCheck b1620 = true from (numericMixedCheck_eq b1620).symm.trans (by decide +kernel : numericMixedCheck b1620 = true), Bool.true_or]

private theorem pass1620 : (mixedCheck b1620 || distinguishes numericPairs b1620 || distinguishes (singletonReturnSignature [32]) b1620) = true := by
  rw [baseline1620, Bool.true_or]

def b1621 : Bucket := ([2198, 336, 993], [[6, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1621 : b1621.2.all (fun w => decide (numericShortKey w = b1621.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1621 : (mixedCheck b1621 || distinguishes numericPairs b1621) = true := by
  rw [show mixedCheck b1621 = true from (numericMixedCheck_eq b1621).symm.trans (by decide +kernel : numericMixedCheck b1621 = true), Bool.true_or]

private theorem pass1621 : (mixedCheck b1621 || distinguishes numericPairs b1621 || distinguishes (singletonReturnSignature [32]) b1621) = true := by
  rw [baseline1621, Bool.true_or]

def b1622 : Bucket := ([2199, 295, 802], [[6, 4, 4, 4, 4, 4, 4, 4, 2, 1]])

private theorem hs1622 : b1622.2.all (fun w => decide (numericShortKey w = b1622.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1622 : (mixedCheck b1622 || distinguishes numericPairs b1622) = true := by
  rw [show mixedCheck b1622 = true from (numericMixedCheck_eq b1622).symm.trans (by decide +kernel : numericMixedCheck b1622 = true), Bool.true_or]

private theorem pass1622 : (mixedCheck b1622 || distinguishes numericPairs b1622 || distinguishes (singletonReturnSignature [32]) b1622) = true := by
  rw [baseline1622, Bool.true_or]

def b1623 : Bucket := ([2199, 337, 984], [[6, 3, 3, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1623 : b1623.2.all (fun w => decide (numericShortKey w = b1623.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1623 : (mixedCheck b1623 || distinguishes numericPairs b1623) = true := by
  rw [show mixedCheck b1623 = true from (numericMixedCheck_eq b1623).symm.trans (by decide +kernel : numericMixedCheck b1623 = true), Bool.true_or]

private theorem pass1623 : (mixedCheck b1623 || distinguishes numericPairs b1623 || distinguishes (singletonReturnSignature [32]) b1623) = true := by
  rw [baseline1623, Bool.true_or]

def b1624 : Bucket := ([2200, 353, 996], [[9, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1624 : b1624.2.all (fun w => decide (numericShortKey w = b1624.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1624 : (mixedCheck b1624 || distinguishes numericPairs b1624) = true := by
  rw [show mixedCheck b1624 = true from (numericMixedCheck_eq b1624).symm.trans (by decide +kernel : numericMixedCheck b1624 = true), Bool.true_or]

private theorem pass1624 : (mixedCheck b1624 || distinguishes numericPairs b1624 || distinguishes (singletonReturnSignature [32]) b1624) = true := by
  rw [baseline1624, Bool.true_or]

def b1625 : Bucket := ([2201, 336, 911], [[5, 4, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1625 : b1625.2.all (fun w => decide (numericShortKey w = b1625.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1625 : (mixedCheck b1625 || distinguishes numericPairs b1625) = true := by
  rw [show mixedCheck b1625 = true from (numericMixedCheck_eq b1625).symm.trans (by decide +kernel : numericMixedCheck b1625 = true), Bool.true_or]

private theorem pass1625 : (mixedCheck b1625 || distinguishes numericPairs b1625 || distinguishes (singletonReturnSignature [32]) b1625) = true := by
  rw [baseline1625, Bool.true_or]

def b1626 : Bucket := ([2201, 343, 995], [[6, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1626 : b1626.2.all (fun w => decide (numericShortKey w = b1626.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1626 : (mixedCheck b1626 || distinguishes numericPairs b1626) = true := by
  rw [show mixedCheck b1626 = true from (numericMixedCheck_eq b1626).symm.trans (by decide +kernel : numericMixedCheck b1626 = true), Bool.true_or]

private theorem pass1626 : (mixedCheck b1626 || distinguishes numericPairs b1626 || distinguishes (singletonReturnSignature [32]) b1626) = true := by
  rw [baseline1626, Bool.true_or]

def b1627 : Bucket := ([2202, 328, 966], [[6, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs1627 : b1627.2.all (fun w => decide (numericShortKey w = b1627.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1627 : (mixedCheck b1627 || distinguishes numericPairs b1627) = true := by
  rw [show mixedCheck b1627 = true from (numericMixedCheck_eq b1627).symm.trans (by decide +kernel : numericMixedCheck b1627 = true), Bool.true_or]

private theorem pass1627 : (mixedCheck b1627 || distinguishes numericPairs b1627 || distinguishes (singletonReturnSignature [32]) b1627) = true := by
  rw [baseline1627, Bool.true_or]

def b1628 : Bucket := ([2204, 341, 1025], [[7, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1628 : b1628.2.all (fun w => decide (numericShortKey w = b1628.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1628 : (mixedCheck b1628 || distinguishes numericPairs b1628) = true := by
  rw [show mixedCheck b1628 = true from (numericMixedCheck_eq b1628).symm.trans (by decide +kernel : numericMixedCheck b1628 = true), Bool.true_or]

private theorem pass1628 : (mixedCheck b1628 || distinguishes numericPairs b1628 || distinguishes (singletonReturnSignature [32]) b1628) = true := by
  rw [baseline1628, Bool.true_or]

def b1629 : Bucket := ([2205, 317, 845], [[5, 4, 4, 4, 4, 4, 2, 2, 2, 2, 2, 2]])

private theorem hs1629 : b1629.2.all (fun w => decide (numericShortKey w = b1629.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1629 : (mixedCheck b1629 || distinguishes numericPairs b1629) = true := by
  rw [show mixedCheck b1629 = true from (numericMixedCheck_eq b1629).symm.trans (by decide +kernel : numericMixedCheck b1629 = true), Bool.true_or]

private theorem pass1629 : (mixedCheck b1629 || distinguishes numericPairs b1629 || distinguishes (singletonReturnSignature [32]) b1629) = true := by
  rw [baseline1629, Bool.true_or]

def b1630 : Bucket := ([2205, 337, 1015], [[8, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs1630 : b1630.2.all (fun w => decide (numericShortKey w = b1630.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1630 : (mixedCheck b1630 || distinguishes numericPairs b1630) = true := by
  rw [show mixedCheck b1630 = true from (numericMixedCheck_eq b1630).symm.trans (by decide +kernel : numericMixedCheck b1630 = true), Bool.true_or]

private theorem pass1630 : (mixedCheck b1630 || distinguishes numericPairs b1630 || distinguishes (singletonReturnSignature [32]) b1630) = true := by
  rw [baseline1630, Bool.true_or]

def b1631 : Bucket := ([2205, 372, 1147], [[11, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1631 : b1631.2.all (fun w => decide (numericShortKey w = b1631.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1631 : (mixedCheck b1631 || distinguishes numericPairs b1631) = true := by
  rw [show mixedCheck b1631 = true from (numericMixedCheck_eq b1631).symm.trans (by decide +kernel : numericMixedCheck b1631 = true), Bool.true_or]

private theorem pass1631 : (mixedCheck b1631 || distinguishes numericPairs b1631 || distinguishes (singletonReturnSignature [32]) b1631) = true := by
  rw [baseline1631, Bool.true_or]

def b1632 : Bucket := ([2206, 343, 1029], [[7, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1632 : b1632.2.all (fun w => decide (numericShortKey w = b1632.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1632 : (mixedCheck b1632 || distinguishes numericPairs b1632) = true := by
  rw [show mixedCheck b1632 = true from (numericMixedCheck_eq b1632).symm.trans (by decide +kernel : numericMixedCheck b1632 = true), Bool.true_or]

private theorem pass1632 : (mixedCheck b1632 || distinguishes numericPairs b1632 || distinguishes (singletonReturnSignature [32]) b1632) = true := by
  rw [baseline1632, Bool.true_or]

def b1633 : Bucket := ([2206, 364, 1034], [[10, 6, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1633 : b1633.2.all (fun w => decide (numericShortKey w = b1633.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1633 : (mixedCheck b1633 || distinguishes numericPairs b1633) = true := by
  rw [show mixedCheck b1633 = true from (numericMixedCheck_eq b1633).symm.trans (by decide +kernel : numericMixedCheck b1633 = true), Bool.true_or]

private theorem pass1633 : (mixedCheck b1633 || distinguishes numericPairs b1633 || distinguishes (singletonReturnSignature [32]) b1633) = true := by
  rw [baseline1633, Bool.true_or]

def b1634 : Bucket := ([2208, 330, 922], [[6, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1634 : b1634.2.all (fun w => decide (numericShortKey w = b1634.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1634 : (mixedCheck b1634 || distinguishes numericPairs b1634) = true := by
  rw [show mixedCheck b1634 = true from (numericMixedCheck_eq b1634).symm.trans (by decide +kernel : numericMixedCheck b1634 = true), Bool.true_or]

private theorem pass1634 : (mixedCheck b1634 || distinguishes numericPairs b1634 || distinguishes (singletonReturnSignature [32]) b1634) = true := by
  rw [baseline1634, Bool.true_or]

def b1635 : Bucket := ([2210, 372, 1072], [[9, 8, 7, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1635 : b1635.2.all (fun w => decide (numericShortKey w = b1635.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1635 : (mixedCheck b1635 || distinguishes numericPairs b1635) = true := by
  rw [show mixedCheck b1635 = true from (numericMixedCheck_eq b1635).symm.trans (by decide +kernel : numericMixedCheck b1635 = true), Bool.true_or]

private theorem pass1635 : (mixedCheck b1635 || distinguishes numericPairs b1635 || distinguishes (singletonReturnSignature [32]) b1635) = true := by
  rw [baseline1635, Bool.true_or]

def b1636 : Bucket := ([2211, 347, 1001], [[8, 7, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs1636 : b1636.2.all (fun w => decide (numericShortKey w = b1636.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1636 : (mixedCheck b1636 || distinguishes numericPairs b1636) = true := by
  rw [show mixedCheck b1636 = true from (numericMixedCheck_eq b1636).symm.trans (by decide +kernel : numericMixedCheck b1636 = true), Bool.true_or]

private theorem pass1636 : (mixedCheck b1636 || distinguishes numericPairs b1636 || distinguishes (singletonReturnSignature [32]) b1636) = true := by
  rw [baseline1636, Bool.true_or]

def b1637 : Bucket := ([2213, 339, 923], [[5, 5, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1637 : b1637.2.all (fun w => decide (numericShortKey w = b1637.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1637 : (mixedCheck b1637 || distinguishes numericPairs b1637) = true := by
  rw [show mixedCheck b1637 = true from (numericMixedCheck_eq b1637).symm.trans (by decide +kernel : numericMixedCheck b1637 = true), Bool.true_or]

private theorem pass1637 : (mixedCheck b1637 || distinguishes numericPairs b1637 || distinguishes (singletonReturnSignature [32]) b1637) = true := by
  rw [baseline1637, Bool.true_or]

def b1638 : Bucket := ([2213, 353, 1009], [[9, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1638 : b1638.2.all (fun w => decide (numericShortKey w = b1638.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1638 : (mixedCheck b1638 || distinguishes numericPairs b1638) = true := by
  rw [show mixedCheck b1638 = true from (numericMixedCheck_eq b1638).symm.trans (by decide +kernel : numericMixedCheck b1638 = true), Bool.true_or]

private theorem pass1638 : (mixedCheck b1638 || distinguishes numericPairs b1638 || distinguishes (singletonReturnSignature [32]) b1638) = true := by
  rw [baseline1638, Bool.true_or]

def b1639 : Bucket := ([2215, 293, 774], [[7, 6, 5, 5, 5, 5, 4], [7, 7, 7, 7, 6, 2, 1]])

private theorem hs1639 : b1639.2.all (fun w => decide (numericShortKey w = b1639.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1639 : (mixedCheck b1639 || distinguishes numericPairs b1639) = true := by
  rw [show mixedCheck b1639 = true from (numericMixedCheck_eq b1639).symm.trans (by decide +kernel : numericMixedCheck b1639 = true), Bool.true_or]

private theorem pass1639 : (mixedCheck b1639 || distinguishes numericPairs b1639 || distinguishes (singletonReturnSignature [32]) b1639) = true := by
  rw [baseline1639, Bool.true_or]

def b1640 : Bucket := ([2215, 316, 901], [[6, 4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs1640 : b1640.2.all (fun w => decide (numericShortKey w = b1640.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1640 : (mixedCheck b1640 || distinguishes numericPairs b1640) = true := by
  rw [show mixedCheck b1640 = true from (numericMixedCheck_eq b1640).symm.trans (by decide +kernel : numericMixedCheck b1640 = true), Bool.true_or]

private theorem pass1640 : (mixedCheck b1640 || distinguishes numericPairs b1640 || distinguishes (singletonReturnSignature [32]) b1640) = true := by
  rw [baseline1640, Bool.true_or]

def b1641 : Bucket := ([2215, 345, 934], [[6, 6, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1641 : b1641.2.all (fun w => decide (numericShortKey w = b1641.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1641 : (mixedCheck b1641 || distinguishes numericPairs b1641) = true := by
  rw [show mixedCheck b1641 = true from (numericMixedCheck_eq b1641).symm.trans (by decide +kernel : numericMixedCheck b1641 = true), Bool.true_or]

private theorem pass1641 : (mixedCheck b1641 || distinguishes numericPairs b1641 || distinguishes (singletonReturnSignature [32]) b1641) = true := by
  rw [baseline1641, Bool.true_or]

def b1642 : Bucket := ([2216, 316, 876], [[5, 5, 5, 3, 3, 3, 3, 3, 3, 2, 2]])

private theorem hs1642 : b1642.2.all (fun w => decide (numericShortKey w = b1642.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1642 : (mixedCheck b1642 || distinguishes numericPairs b1642) = true := by
  rw [show mixedCheck b1642 = true from (numericMixedCheck_eq b1642).symm.trans (by decide +kernel : numericMixedCheck b1642 = true), Bool.true_or]

private theorem pass1642 : (mixedCheck b1642 || distinguishes numericPairs b1642 || distinguishes (singletonReturnSignature [32]) b1642) = true := by
  rw [baseline1642, Bool.true_or]

def b1643 : Bucket := ([2216, 346, 941], [[5, 5, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1643 : b1643.2.all (fun w => decide (numericShortKey w = b1643.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1643 : (mixedCheck b1643 || distinguishes numericPairs b1643) = true := by
  rw [show mixedCheck b1643 = true from (numericMixedCheck_eq b1643).symm.trans (by decide +kernel : numericMixedCheck b1643 = true), Bool.true_or]

private theorem pass1643 : (mixedCheck b1643 || distinguishes numericPairs b1643 || distinguishes (singletonReturnSignature [32]) b1643) = true := by
  rw [baseline1643, Bool.true_or]

def b1644 : Bucket := ([2220, 320, 864], [[5, 4, 4, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs1644 : b1644.2.all (fun w => decide (numericShortKey w = b1644.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1644 : (mixedCheck b1644 || distinguishes numericPairs b1644) = true := by
  rw [show mixedCheck b1644 = true from (numericMixedCheck_eq b1644).symm.trans (by decide +kernel : numericMixedCheck b1644 = true), Bool.true_or]

private theorem pass1644 : (mixedCheck b1644 || distinguishes numericPairs b1644 || distinguishes (singletonReturnSignature [32]) b1644) = true := by
  rw [baseline1644, Bool.true_or]

def b1645 : Bucket := ([2220, 342, 950], [[7, 7, 7, 7, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1645 : b1645.2.all (fun w => decide (numericShortKey w = b1645.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1645 : (mixedCheck b1645 || distinguishes numericPairs b1645) = true := by
  rw [show mixedCheck b1645 = true from (numericMixedCheck_eq b1645).symm.trans (by decide +kernel : numericMixedCheck b1645 = true), Bool.true_or]

private theorem pass1645 : (mixedCheck b1645 || distinguishes numericPairs b1645 || distinguishes (singletonReturnSignature [32]) b1645) = true := by
  rw [baseline1645, Bool.true_or]

def b1646 : Bucket := ([2220, 352, 1030], [[11, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs1646 : b1646.2.all (fun w => decide (numericShortKey w = b1646.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1646 : (mixedCheck b1646 || distinguishes numericPairs b1646) = true := by
  rw [show mixedCheck b1646 = true from (numericMixedCheck_eq b1646).symm.trans (by decide +kernel : numericMixedCheck b1646 = true), Bool.true_or]

private theorem pass1646 : (mixedCheck b1646 || distinguishes numericPairs b1646 || distinguishes (singletonReturnSignature [32]) b1646) = true := by
  rw [baseline1646, Bool.true_or]

def b1647 : Bucket := ([2220, 362, 950], [[7, 7, 7, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1647 : b1647.2.all (fun w => decide (numericShortKey w = b1647.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1647 : (mixedCheck b1647 || distinguishes numericPairs b1647) = true := by
  rw [show mixedCheck b1647 = true from (numericMixedCheck_eq b1647).symm.trans (by decide +kernel : numericMixedCheck b1647 = true), Bool.true_or]

private theorem pass1647 : (mixedCheck b1647 || distinguishes numericPairs b1647 || distinguishes (singletonReturnSignature [32]) b1647) = true := by
  rw [baseline1647, Bool.true_or]

def b1648 : Bucket := ([2220, 362, 1070], [[7, 7, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1648 : b1648.2.all (fun w => decide (numericShortKey w = b1648.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1648 : (mixedCheck b1648 || distinguishes numericPairs b1648) = true := by
  rw [show mixedCheck b1648 = true from (numericMixedCheck_eq b1648).symm.trans (by decide +kernel : numericMixedCheck b1648 = true), Bool.true_or]

private theorem pass1648 : (mixedCheck b1648 || distinguishes numericPairs b1648 || distinguishes (singletonReturnSignature [32]) b1648) = true := by
  rw [baseline1648, Bool.true_or]

def b1649 : Bucket := ([2221, 302, 822], [[6, 4, 4, 4, 4, 3, 3, 3, 3, 3]])

private theorem hs1649 : b1649.2.all (fun w => decide (numericShortKey w = b1649.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1649 : (mixedCheck b1649 || distinguishes numericPairs b1649) = true := by
  rw [show mixedCheck b1649 = true from (numericMixedCheck_eq b1649).symm.trans (by decide +kernel : numericMixedCheck b1649 = true), Bool.true_or]

private theorem pass1649 : (mixedCheck b1649 || distinguishes numericPairs b1649 || distinguishes (singletonReturnSignature [32]) b1649) = true := by
  rw [baseline1649, Bool.true_or]

def b1650 : Bucket := ([2221, 312, 854], [[5, 5, 5, 4, 4, 4, 4, 2, 2, 2]])

private theorem hs1650 : b1650.2.all (fun w => decide (numericShortKey w = b1650.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1650 : (mixedCheck b1650 || distinguishes numericPairs b1650) = true := by
  rw [show mixedCheck b1650 = true from (numericMixedCheck_eq b1650).symm.trans (by decide +kernel : numericMixedCheck b1650 = true), Bool.true_or]

private theorem pass1650 : (mixedCheck b1650 || distinguishes numericPairs b1650 || distinguishes (singletonReturnSignature [32]) b1650) = true := by
  rw [baseline1650, Bool.true_or]

def b1651 : Bucket := ([2221, 373, 1099], [[12, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1651 : b1651.2.all (fun w => decide (numericShortKey w = b1651.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1651 : (mixedCheck b1651 || distinguishes numericPairs b1651) = true := by
  rw [show mixedCheck b1651 = true from (numericMixedCheck_eq b1651).symm.trans (by decide +kernel : numericMixedCheck b1651 = true), Bool.true_or]

private theorem pass1651 : (mixedCheck b1651 || distinguishes numericPairs b1651 || distinguishes (singletonReturnSignature [32]) b1651) = true := by
  rw [baseline1651, Bool.true_or]

def b1652 : Bucket := ([2222, 374, 1058], [[10, 8, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1652 : b1652.2.all (fun w => decide (numericShortKey w = b1652.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1652 : (mixedCheck b1652 || distinguishes numericPairs b1652) = true := by
  rw [show mixedCheck b1652 = true from (numericMixedCheck_eq b1652).symm.trans (by decide +kernel : numericMixedCheck b1652 = true), Bool.true_or]

private theorem pass1652 : (mixedCheck b1652 || distinguishes numericPairs b1652 || distinguishes (singletonReturnSignature [32]) b1652) = true := by
  rw [baseline1652, Bool.true_or]

def b1653 : Bucket := ([2222, 380, 1144], [[14, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1], [14, 10, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1653 : b1653.2.all (fun w => decide (numericShortKey w = b1653.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1653 : (mixedCheck b1653 || distinguishes numericPairs b1653) = true := by
  rw [show mixedCheck b1653 = true from (numericMixedCheck_eq b1653).symm.trans (by decide +kernel : numericMixedCheck b1653 = true), Bool.true_or]

private theorem pass1653 : (mixedCheck b1653 || distinguishes numericPairs b1653 || distinguishes (singletonReturnSignature [32]) b1653) = true := by
  rw [baseline1653, Bool.true_or]

def b1654 : Bucket := ([2225, 375, 1097], [[9, 9, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1654 : b1654.2.all (fun w => decide (numericShortKey w = b1654.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1654 : (mixedCheck b1654 || distinguishes numericPairs b1654) = true := by
  rw [show mixedCheck b1654 = true from (numericMixedCheck_eq b1654).symm.trans (by decide +kernel : numericMixedCheck b1654 = true), Bool.true_or]

private theorem pass1654 : (mixedCheck b1654 || distinguishes numericPairs b1654 || distinguishes (singletonReturnSignature [32]) b1654) = true := by
  rw [baseline1654, Bool.true_or]

def b1655 : Bucket := ([2226, 317, 875], [[5, 5, 5, 5, 5, 5, 2, 1, 1, 1, 1, 1]])

private theorem hs1655 : b1655.2.all (fun w => decide (numericShortKey w = b1655.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1655 : (mixedCheck b1655 || distinguishes numericPairs b1655) = true := by
  rw [show mixedCheck b1655 = true from (numericMixedCheck_eq b1655).symm.trans (by decide +kernel : numericMixedCheck b1655 = true), Bool.true_or]

private theorem pass1655 : (mixedCheck b1655 || distinguishes numericPairs b1655 || distinguishes (singletonReturnSignature [32]) b1655) = true := by
  rw [baseline1655, Bool.true_or]

def b1656 : Bucket := ([2226, 319, 899], [[5, 5, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2]])

private theorem hs1656 : b1656.2.all (fun w => decide (numericShortKey w = b1656.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1656 : (mixedCheck b1656 || distinguishes numericPairs b1656) = true := by
  rw [show mixedCheck b1656 = true from (numericMixedCheck_eq b1656).symm.trans (by decide +kernel : numericMixedCheck b1656 = true), Bool.true_or]

private theorem pass1656 : (mixedCheck b1656 || distinguishes numericPairs b1656 || distinguishes (singletonReturnSignature [32]) b1656) = true := by
  rw [baseline1656, Bool.true_or]

def b1657 : Bucket := ([2226, 325, 900], [[6, 6, 6, 6, 6, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1657 : b1657.2.all (fun w => decide (numericShortKey w = b1657.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1657 : (mixedCheck b1657 || distinguishes numericPairs b1657) = true := by
  rw [show mixedCheck b1657 = true from (numericMixedCheck_eq b1657).symm.trans (by decide +kernel : numericMixedCheck b1657 = true), Bool.true_or]

private theorem pass1657 : (mixedCheck b1657 || distinguishes numericPairs b1657 || distinguishes (singletonReturnSignature [32]) b1657) = true := by
  rw [baseline1657, Bool.true_or]

def b1658 : Bucket := ([2226, 346, 1018], [[5, 5, 5, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1658 : b1658.2.all (fun w => decide (numericShortKey w = b1658.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1658 : (mixedCheck b1658 || distinguishes numericPairs b1658) = true := by
  rw [show mixedCheck b1658 = true from (numericMixedCheck_eq b1658).symm.trans (by decide +kernel : numericMixedCheck b1658 = true), Bool.true_or]

private theorem pass1658 : (mixedCheck b1658 || distinguishes numericPairs b1658 || distinguishes (singletonReturnSignature [32]) b1658) = true := by
  rw [baseline1658, Bool.true_or]

def b1659 : Bucket := ([2226, 358, 1074], [[10, 10, 8, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1659 : b1659.2.all (fun w => decide (numericShortKey w = b1659.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1659 : (mixedCheck b1659 || distinguishes numericPairs b1659) = true := by
  rw [show mixedCheck b1659 = true from (numericMixedCheck_eq b1659).symm.trans (by decide +kernel : numericMixedCheck b1659 = true), Bool.true_or]

private theorem pass1659 : (mixedCheck b1659 || distinguishes numericPairs b1659 || distinguishes (singletonReturnSignature [32]) b1659) = true := by
  rw [baseline1659, Bool.true_or]

def b1660 : Bucket := ([2226, 358, 1080], [[8, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1660 : b1660.2.all (fun w => decide (numericShortKey w = b1660.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1660 : (mixedCheck b1660 || distinguishes numericPairs b1660) = true := by
  rw [show mixedCheck b1660 = true from (numericMixedCheck_eq b1660).symm.trans (by decide +kernel : numericMixedCheck b1660 = true), Bool.true_or]

private theorem pass1660 : (mixedCheck b1660 || distinguishes numericPairs b1660 || distinguishes (singletonReturnSignature [32]) b1660) = true := by
  rw [baseline1660, Bool.true_or]

def b1661 : Bucket := ([2227, 354, 1025], [[9, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1661 : b1661.2.all (fun w => decide (numericShortKey w = b1661.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1661 : (mixedCheck b1661 || distinguishes numericPairs b1661) = true := by
  rw [show mixedCheck b1661 = true from (numericMixedCheck_eq b1661).symm.trans (by decide +kernel : numericMixedCheck b1661 = true), Bool.true_or]

private theorem pass1661 : (mixedCheck b1661 || distinguishes numericPairs b1661 || distinguishes (singletonReturnSignature [32]) b1661) = true := by
  rw [baseline1661, Bool.true_or]

def b1662 : Bucket := ([2228, 300, 816], [[6, 4, 4, 4, 4, 4, 4, 3, 3, 1]])

private theorem hs1662 : b1662.2.all (fun w => decide (numericShortKey w = b1662.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1662 : (mixedCheck b1662 || distinguishes numericPairs b1662) = true := by
  rw [show mixedCheck b1662 = true from (numericMixedCheck_eq b1662).symm.trans (by decide +kernel : numericMixedCheck b1662 = true), Bool.true_or]

private theorem pass1662 : (mixedCheck b1662 || distinguishes numericPairs b1662 || distinguishes (singletonReturnSignature [32]) b1662) = true := by
  rw [baseline1662, Bool.true_or]

def b1663 : Bucket := ([2228, 380, 1106], [[13, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1663 : b1663.2.all (fun w => decide (numericShortKey w = b1663.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1663 : (mixedCheck b1663 || distinguishes numericPairs b1663) = true := by
  rw [show mixedCheck b1663 = true from (numericMixedCheck_eq b1663).symm.trans (by decide +kernel : numericMixedCheck b1663 = true), Bool.true_or]

private theorem pass1663 : (mixedCheck b1663 || distinguishes numericPairs b1663 || distinguishes (singletonReturnSignature [32]) b1663) = true := by
  rw [baseline1663, Bool.true_or]

def chunk12 : List Bucket := [b1536, b1537, b1538, b1539, b1540, b1541, b1542, b1543, b1544, b1545, b1546, b1547, b1548, b1549, b1550, b1551, b1552, b1553, b1554, b1555, b1556, b1557, b1558, b1559, b1560, b1561, b1562, b1563, b1564, b1565, b1566, b1567, b1568, b1569, b1570, b1571, b1572, b1573, b1574, b1575, b1576, b1577, b1578, b1579, b1580, b1581, b1582, b1583, b1584, b1585, b1586, b1587, b1588, b1589, b1590, b1591, b1592, b1593, b1594, b1595, b1596, b1597, b1598, b1599, b1600, b1601, b1602, b1603, b1604, b1605, b1606, b1607, b1608, b1609, b1610, b1611, b1612, b1613, b1614, b1615, b1616, b1617, b1618, b1619, b1620, b1621, b1622, b1623, b1624, b1625, b1626, b1627, b1628, b1629, b1630, b1631, b1632, b1633, b1634, b1635, b1636, b1637, b1638, b1639, b1640, b1641, b1642, b1643, b1644, b1645, b1646, b1647, b1648, b1649, b1650, b1651, b1652, b1653, b1654, b1655, b1656, b1657, b1658, b1659, b1660, b1661, b1662, b1663]

theorem chunk12_checks : chunk12.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnSignature [32]) g) = true := by
  simp only [chunk12, List.all_cons, List.all_nil, Bool.true_and, pass1536, pass1537, pass1538, pass1539, pass1540, pass1541, pass1542, pass1543, pass1544, pass1545, pass1546, pass1547, pass1548, pass1549, pass1550, pass1551, pass1552, pass1553, pass1554, pass1555, pass1556, pass1557, pass1558, pass1559, pass1560, pass1561, pass1562, pass1563, pass1564, pass1565, pass1566, pass1567, pass1568, pass1569, pass1570, pass1571, pass1572, pass1573, pass1574, pass1575, pass1576, pass1577, pass1578, pass1579, pass1580, pass1581, pass1582, pass1583, pass1584, pass1585, pass1586, pass1587, pass1588, pass1589, pass1590, pass1591, pass1592, pass1593, pass1594, pass1595, pass1596, pass1597, pass1598, pass1599, pass1600, pass1601, pass1602, pass1603, pass1604, pass1605, pass1606, pass1607, pass1608, pass1609, pass1610, pass1611, pass1612, pass1613, pass1614, pass1615, pass1616, pass1617, pass1618, pass1619, pass1620, pass1621, pass1622, pass1623, pass1624, pass1625, pass1626, pass1627, pass1628, pass1629, pass1630, pass1631, pass1632, pass1633, pass1634, pass1635, pass1636, pass1637, pass1638, pass1639, pass1640, pass1641, pass1642, pass1643, pass1644, pass1645, pass1646, pass1647, pass1648, pass1649, pass1650, pass1651, pass1652, pass1653, pass1654, pass1655, pass1656, pass1657, pass1658, pass1659, pass1660, pass1661, pass1662, pass1663]

theorem chunk12_keys : chunk12.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk12, List.all_cons, List.all_nil, Bool.true_and, hs1536, hs1537, hs1538, hs1539, hs1540, hs1541, hs1542, hs1543, hs1544, hs1545, hs1546, hs1547, hs1548, hs1549, hs1550, hs1551, hs1552, hs1553, hs1554, hs1555, hs1556, hs1557, hs1558, hs1559, hs1560, hs1561, hs1562, hs1563, hs1564, hs1565, hs1566, hs1567, hs1568, hs1569, hs1570, hs1571, hs1572, hs1573, hs1574, hs1575, hs1576, hs1577, hs1578, hs1579, hs1580, hs1581, hs1582, hs1583, hs1584, hs1585, hs1586, hs1587, hs1588, hs1589, hs1590, hs1591, hs1592, hs1593, hs1594, hs1595, hs1596, hs1597, hs1598, hs1599, hs1600, hs1601, hs1602, hs1603, hs1604, hs1605, hs1606, hs1607, hs1608, hs1609, hs1610, hs1611, hs1612, hs1613, hs1614, hs1615, hs1616, hs1617, hs1618, hs1619, hs1620, hs1621, hs1622, hs1623, hs1624, hs1625, hs1626, hs1627, hs1628, hs1629, hs1630, hs1631, hs1632, hs1633, hs1634, hs1635, hs1636, hs1637, hs1638, hs1639, hs1640, hs1641, hs1642, hs1643, hs1644, hs1645, hs1646, hs1647, hs1648, hs1649, hs1650, hs1651, hs1652, hs1653, hs1654, hs1655, hs1656, hs1657, hs1658, hs1659, hs1660, hs1661, hs1662, hs1663]

end AllDiagrams.NumericCompact37
