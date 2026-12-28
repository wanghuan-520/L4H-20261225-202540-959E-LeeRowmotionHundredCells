import ReturnFeature

import MemoKey

namespace AllDiagrams.NumericCompact35

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b1664 : Bucket := ([2035, 303, 841], [[5, 4, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1664 : b1664.2.all (fun w => decide (numericShortKey w = b1664.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1664 : (mixedCheck b1664 || distinguishes numericPairs b1664) = true := by
  rw [show mixedCheck b1664 = true from (numericMixedCheck_eq b1664).symm.trans (by decide +kernel : numericMixedCheck b1664 = true), Bool.true_or]

private theorem pass1664 : (mixedCheck b1664 || distinguishes numericPairs b1664 || distinguishes (singletonReturnSignature [10,15]) b1664) = true := by
  rw [baseline1664, Bool.true_or]

def b1665 : Bucket := ([2036, 298, 834], [[5, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1665 : b1665.2.all (fun w => decide (numericShortKey w = b1665.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1665 : (mixedCheck b1665 || distinguishes numericPairs b1665) = true := by
  rw [show mixedCheck b1665 = true from (numericMixedCheck_eq b1665).symm.trans (by decide +kernel : numericMixedCheck b1665 = true), Bool.true_or]

private theorem pass1665 : (mixedCheck b1665 || distinguishes numericPairs b1665 || distinguishes (singletonReturnSignature [10,15]) b1665) = true := by
  rw [baseline1665, Bool.true_or]

def b1666 : Bucket := ([2037, 302, 809], [[5, 4, 4, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1666 : b1666.2.all (fun w => decide (numericShortKey w = b1666.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1666 : (mixedCheck b1666 || distinguishes numericPairs b1666) = true := by
  rw [show mixedCheck b1666 = true from (numericMixedCheck_eq b1666).symm.trans (by decide +kernel : numericMixedCheck b1666 = true), Bool.true_or]

private theorem pass1666 : (mixedCheck b1666 || distinguishes numericPairs b1666 || distinguishes (singletonReturnSignature [10,15]) b1666) = true := by
  rw [baseline1666, Bool.true_or]

def b1667 : Bucket := ([2038, 292, 811], [[6, 5, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs1667 : b1667.2.all (fun w => decide (numericShortKey w = b1667.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1667 : (mixedCheck b1667 || distinguishes numericPairs b1667) = true := by
  rw [show mixedCheck b1667 = true from (numericMixedCheck_eq b1667).symm.trans (by decide +kernel : numericMixedCheck b1667 = true), Bool.true_or]

private theorem pass1667 : (mixedCheck b1667 || distinguishes numericPairs b1667 || distinguishes (singletonReturnSignature [10,15]) b1667) = true := by
  rw [baseline1667, Bool.true_or]

def b1668 : Bucket := ([2040, 279, 756], [[6, 4, 4, 4, 3, 3, 3, 3, 3, 2]])

private theorem hs1668 : b1668.2.all (fun w => decide (numericShortKey w = b1668.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1668 : (mixedCheck b1668 || distinguishes numericPairs b1668) = true := by
  rw [show mixedCheck b1668 = true from (numericMixedCheck_eq b1668).symm.trans (by decide +kernel : numericMixedCheck b1668 = true), Bool.true_or]

private theorem pass1668 : (mixedCheck b1668 || distinguishes numericPairs b1668 || distinguishes (singletonReturnSignature [10,15]) b1668) = true := by
  rw [baseline1668, Bool.true_or]

def b1669 : Bucket := ([2040, 290, 800], [[5, 4, 3, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs1669 : b1669.2.all (fun w => decide (numericShortKey w = b1669.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1669 : (mixedCheck b1669 || distinguishes numericPairs b1669) = true := by
  rw [show mixedCheck b1669 = true from (numericMixedCheck_eq b1669).symm.trans (by decide +kernel : numericMixedCheck b1669 = true), Bool.true_or]

private theorem pass1669 : (mixedCheck b1669 || distinguishes numericPairs b1669 || distinguishes (singletonReturnSignature [10,15]) b1669) = true := by
  rw [baseline1669, Bool.true_or]

def b1670 : Bucket := ([2040, 320, 954], [[8, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1670 : b1670.2.all (fun w => decide (numericShortKey w = b1670.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1670 : (mixedCheck b1670 || distinguishes numericPairs b1670) = true := by
  rw [show mixedCheck b1670 = true from (numericMixedCheck_eq b1670).symm.trans (by decide +kernel : numericMixedCheck b1670 = true), Bool.true_or]

private theorem pass1670 : (mixedCheck b1670 || distinguishes numericPairs b1670 || distinguishes (singletonReturnSignature [10,15]) b1670) = true := by
  rw [baseline1670, Bool.true_or]

def b1671 : Bucket := ([2040, 338, 976], [[10, 6, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1671 : b1671.2.all (fun w => decide (numericShortKey w = b1671.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1671 : (mixedCheck b1671 || distinguishes numericPairs b1671) = true := by
  rw [show mixedCheck b1671 = true from (numericMixedCheck_eq b1671).symm.trans (by decide +kernel : numericMixedCheck b1671 = true), Bool.true_or]

private theorem pass1671 : (mixedCheck b1671 || distinguishes numericPairs b1671 || distinguishes (singletonReturnSignature [10,15]) b1671) = true := by
  rw [baseline1671, Bool.true_or]

def b1672 : Bucket := ([2041, 340, 969], [[12, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1672 : b1672.2.all (fun w => decide (numericShortKey w = b1672.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1672 : (mixedCheck b1672 || distinguishes numericPairs b1672) = true := by
  rw [show mixedCheck b1672 = true from (numericMixedCheck_eq b1672).symm.trans (by decide +kernel : numericMixedCheck b1672 = true), Bool.true_or]

private theorem pass1672 : (mixedCheck b1672 || distinguishes numericPairs b1672 || distinguishes (singletonReturnSignature [10,15]) b1672) = true := by
  rw [baseline1672, Bool.true_or]

def b1673 : Bucket := ([2043, 317, 927], [[10, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs1673 : b1673.2.all (fun w => decide (numericShortKey w = b1673.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1673 : (mixedCheck b1673 || distinguishes numericPairs b1673) = true := by
  rw [show mixedCheck b1673 = true from (numericMixedCheck_eq b1673).symm.trans (by decide +kernel : numericMixedCheck b1673 = true), Bool.true_or]

private theorem pass1673 : (mixedCheck b1673 || distinguishes numericPairs b1673 || distinguishes (singletonReturnSignature [10,15]) b1673) = true := by
  rw [baseline1673, Bool.true_or]

def b1674 : Bucket := ([2043, 321, 957], [[8, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1674 : b1674.2.all (fun w => decide (numericShortKey w = b1674.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1674 : (mixedCheck b1674 || distinguishes numericPairs b1674) = true := by
  rw [show mixedCheck b1674 = true from (numericMixedCheck_eq b1674).symm.trans (by decide +kernel : numericMixedCheck b1674 = true), Bool.true_or]

private theorem pass1674 : (mixedCheck b1674 || distinguishes numericPairs b1674 || distinguishes (singletonReturnSignature [10,15]) b1674) = true := by
  rw [baseline1674, Bool.true_or]

def b1675 : Bucket := ([2043, 339, 1012], [[11, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1675 : b1675.2.all (fun w => decide (numericShortKey w = b1675.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1675 : (mixedCheck b1675 || distinguishes numericPairs b1675) = true := by
  rw [show mixedCheck b1675 = true from (numericMixedCheck_eq b1675).symm.trans (by decide +kernel : numericMixedCheck b1675 = true), Bool.true_or]

private theorem pass1675 : (mixedCheck b1675 || distinguishes numericPairs b1675 || distinguishes (singletonReturnSignature [10,15]) b1675) = true := by
  rw [baseline1675, Bool.true_or]

def b1676 : Bucket := ([2043, 345, 1018], [[12, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1676 : b1676.2.all (fun w => decide (numericShortKey w = b1676.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1676 : (mixedCheck b1676 || distinguishes numericPairs b1676) = true := by
  rw [show mixedCheck b1676 = true from (numericMixedCheck_eq b1676).symm.trans (by decide +kernel : numericMixedCheck b1676 = true), Bool.true_or]

private theorem pass1676 : (mixedCheck b1676 || distinguishes numericPairs b1676 || distinguishes (singletonReturnSignature [10,15]) b1676) = true := by
  rw [baseline1676, Bool.true_or]

def b1677 : Bucket := ([2043, 347, 1011], [[14, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1677 : b1677.2.all (fun w => decide (numericShortKey w = b1677.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1677 : (mixedCheck b1677 || distinguishes numericPairs b1677) = true := by
  rw [show mixedCheck b1677 = true from (numericMixedCheck_eq b1677).symm.trans (by decide +kernel : numericMixedCheck b1677 = true), Bool.true_or]

private theorem pass1677 : (mixedCheck b1677 || distinguishes numericPairs b1677 || distinguishes (singletonReturnSignature [10,15]) b1677) = true := by
  rw [baseline1677, Bool.true_or]

def b1678 : Bucket := ([2044, 328, 924], [[9, 9, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs1678 : b1678.2.all (fun w => decide (numericShortKey w = b1678.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1678 : (mixedCheck b1678 || distinguishes numericPairs b1678) = true := by
  rw [show mixedCheck b1678 = true from (numericMixedCheck_eq b1678).symm.trans (by decide +kernel : numericMixedCheck b1678 = true), Bool.true_or]

private theorem pass1678 : (mixedCheck b1678 || distinguishes numericPairs b1678 || distinguishes (singletonReturnSignature [10,15]) b1678) = true := by
  rw [baseline1678, Bool.true_or]

def b1679 : Bucket := ([2044, 348, 1012], [[15, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [15, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1679 : b1679.2.all (fun w => decide (numericShortKey w = b1679.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1679 : (mixedCheck b1679 || distinguishes numericPairs b1679) = true := by
  rw [show mixedCheck b1679 = true from (numericMixedCheck_eq b1679).symm.trans (by decide +kernel : numericMixedCheck b1679 = true), Bool.true_or]

private theorem pass1679 : (mixedCheck b1679 || distinguishes numericPairs b1679 || distinguishes (singletonReturnSignature [10,15]) b1679) = true := by
  rw [baseline1679, Bool.true_or]

def b1680 : Bucket := ([2045, 320, 888], [[6, 6, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1680 : b1680.2.all (fun w => decide (numericShortKey w = b1680.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1680 : (mixedCheck b1680 || distinguishes numericPairs b1680) = true := by
  rw [show mixedCheck b1680 = true from (numericMixedCheck_eq b1680).symm.trans (by decide +kernel : numericMixedCheck b1680 = true), Bool.true_or]

private theorem pass1680 : (mixedCheck b1680 || distinguishes numericPairs b1680 || distinguishes (singletonReturnSignature [10,15]) b1680) = true := by
  rw [baseline1680, Bool.true_or]

def b1681 : Bucket := ([2045, 329, 980], [[7, 7, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1681 : b1681.2.all (fun w => decide (numericShortKey w = b1681.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1681 : (mixedCheck b1681 || distinguishes numericPairs b1681) = true := by
  rw [show mixedCheck b1681 = true from (numericMixedCheck_eq b1681).symm.trans (by decide +kernel : numericMixedCheck b1681 = true), Bool.true_or]

private theorem pass1681 : (mixedCheck b1681 || distinguishes numericPairs b1681 || distinguishes (singletonReturnSignature [10,15]) b1681) = true := by
  rw [baseline1681, Bool.true_or]

def b1682 : Bucket := ([2046, 281, 765], [[5, 5, 4, 4, 4, 4, 4, 2, 1, 1, 1]])

private theorem hs1682 : b1682.2.all (fun w => decide (numericShortKey w = b1682.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1682 : (mixedCheck b1682 || distinguishes numericPairs b1682) = true := by
  rw [show mixedCheck b1682 = true from (numericMixedCheck_eq b1682).symm.trans (by decide +kernel : numericMixedCheck b1682 = true), Bool.true_or]

private theorem pass1682 : (mixedCheck b1682 || distinguishes numericPairs b1682 || distinguishes (singletonReturnSignature [10,15]) b1682) = true := by
  rw [baseline1682, Bool.true_or]

def b1683 : Bucket := ([2047, 331, 980], [[10, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1683 : b1683.2.all (fun w => decide (numericShortKey w = b1683.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1683 : (mixedCheck b1683 || distinguishes numericPairs b1683) = true := by
  rw [show mixedCheck b1683 = true from (numericMixedCheck_eq b1683).symm.trans (by decide +kernel : numericMixedCheck b1683 = true), Bool.true_or]

private theorem pass1683 : (mixedCheck b1683 || distinguishes numericPairs b1683 || distinguishes (singletonReturnSignature [10,15]) b1683) = true := by
  rw [baseline1683, Bool.true_or]

def b1684 : Bucket := ([2049, 312, 921], [[8, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs1684 : b1684.2.all (fun w => decide (numericShortKey w = b1684.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1684 : (mixedCheck b1684 || distinguishes numericPairs b1684) = true := by
  rw [show mixedCheck b1684 = true from (numericMixedCheck_eq b1684).symm.trans (by decide +kernel : numericMixedCheck b1684 = true), Bool.true_or]

private theorem pass1684 : (mixedCheck b1684 || distinguishes numericPairs b1684 || distinguishes (singletonReturnSignature [10,15]) b1684) = true := by
  rw [baseline1684, Bool.true_or]

def b1685 : Bucket := ([2050, 285, 783], [[5, 4, 4, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs1685 : b1685.2.all (fun w => decide (numericShortKey w = b1685.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1685 : (mixedCheck b1685 || distinguishes numericPairs b1685) = true := by
  rw [show mixedCheck b1685 = true from (numericMixedCheck_eq b1685).symm.trans (by decide +kernel : numericMixedCheck b1685 = true), Bool.true_or]

private theorem pass1685 : (mixedCheck b1685 || distinguishes numericPairs b1685 || distinguishes (singletonReturnSignature [10,15]) b1685) = true := by
  rw [baseline1685, Bool.true_or]

def b1686 : Bucket := ([2050, 330, 955], [[12, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1], [12, 11, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1686 : b1686.2.all (fun w => decide (numericShortKey w = b1686.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1686 : (mixedCheck b1686 || distinguishes numericPairs b1686) = true := by
  rw [show mixedCheck b1686 = true from (numericMixedCheck_eq b1686).symm.trans (by decide +kernel : numericMixedCheck b1686 = true), Bool.true_or]

private theorem pass1686 : (mixedCheck b1686 || distinguishes numericPairs b1686 || distinguishes (singletonReturnSignature [10,15]) b1686) = true := by
  rw [baseline1686, Bool.true_or]

def b1687 : Bucket := ([2051, 310, 864], [[5, 5, 5, 5, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1687 : b1687.2.all (fun w => decide (numericShortKey w = b1687.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1687 : (mixedCheck b1687 || distinguishes numericPairs b1687) = true := by
  rw [show mixedCheck b1687 = true from (numericMixedCheck_eq b1687).symm.trans (by decide +kernel : numericMixedCheck b1687 = true), Bool.true_or]

private theorem pass1687 : (mixedCheck b1687 || distinguishes numericPairs b1687 || distinguishes (singletonReturnSignature [10,15]) b1687) = true := by
  rw [baseline1687, Bool.true_or]

def b1688 : Bucket := ([2051, 312, 923], [[9, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs1688 : b1688.2.all (fun w => decide (numericShortKey w = b1688.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1688 : (mixedCheck b1688 || distinguishes numericPairs b1688) = true := by
  rw [show mixedCheck b1688 = true from (numericMixedCheck_eq b1688).symm.trans (by decide +kernel : numericMixedCheck b1688 = true), Bool.true_or]

private theorem pass1688 : (mixedCheck b1688 || distinguishes numericPairs b1688 || distinguishes (singletonReturnSignature [10,15]) b1688) = true := by
  rw [baseline1688, Bool.true_or]

def b1689 : Bucket := ([2051, 313, 856], [[5, 5, 5, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1689 : b1689.2.all (fun w => decide (numericShortKey w = b1689.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1689 : (mixedCheck b1689 || distinguishes numericPairs b1689) = true := by
  rw [show mixedCheck b1689 = true from (numericMixedCheck_eq b1689).symm.trans (by decide +kernel : numericMixedCheck b1689 = true), Bool.true_or]

private theorem pass1689 : (mixedCheck b1689 || distinguishes numericPairs b1689 || distinguishes (singletonReturnSignature [10,15]) b1689) = true := by
  rw [baseline1689, Bool.true_or]

def b1690 : Bucket := ([2051, 328, 877], [[7, 7, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1690 : b1690.2.all (fun w => decide (numericShortKey w = b1690.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1690 : (mixedCheck b1690 || distinguishes numericPairs b1690) = true := by
  rw [show mixedCheck b1690 = true from (numericMixedCheck_eq b1690).symm.trans (by decide +kernel : numericMixedCheck b1690 = true), Bool.true_or]

private theorem pass1690 : (mixedCheck b1690 || distinguishes numericPairs b1690 || distinguishes (singletonReturnSignature [10,15]) b1690) = true := by
  rw [baseline1690, Bool.true_or]

def b1691 : Bucket := ([2052, 292, 814], [[5, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs1691 : b1691.2.all (fun w => decide (numericShortKey w = b1691.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1691 : (mixedCheck b1691 || distinguishes numericPairs b1691) = true := by
  rw [show mixedCheck b1691 = true from (numericMixedCheck_eq b1691).symm.trans (by decide +kernel : numericMixedCheck b1691 = true), Bool.true_or]

private theorem pass1691 : (mixedCheck b1691 || distinguishes numericPairs b1691 || distinguishes (singletonReturnSignature [10,15]) b1691) = true := by
  rw [baseline1691, Bool.true_or]

def b1692 : Bucket := ([2053, 337, 955], [[10, 7, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1692 : b1692.2.all (fun w => decide (numericShortKey w = b1692.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1692 : (mixedCheck b1692 || distinguishes numericPairs b1692) = true := by
  rw [show mixedCheck b1692 = true from (numericMixedCheck_eq b1692).symm.trans (by decide +kernel : numericMixedCheck b1692 = true), Bool.true_or]

private theorem pass1692 : (mixedCheck b1692 || distinguishes numericPairs b1692 || distinguishes (singletonReturnSignature [10,15]) b1692) = true := by
  rw [baseline1692, Bool.true_or]

def b1693 : Bucket := ([2054, 304, 830], [[6, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1693 : b1693.2.all (fun w => decide (numericShortKey w = b1693.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1693 : (mixedCheck b1693 || distinguishes numericPairs b1693) = true := by
  rw [show mixedCheck b1693 = true from (numericMixedCheck_eq b1693).symm.trans (by decide +kernel : numericMixedCheck b1693 = true), Bool.true_or]

private theorem pass1693 : (mixedCheck b1693 || distinguishes numericPairs b1693 || distinguishes (singletonReturnSignature [10,15]) b1693) = true := by
  rw [baseline1693, Bool.true_or]

def b1694 : Bucket := ([2056, 271, 706], [[7, 6, 6, 6, 5, 4, 1]])

private theorem hs1694 : b1694.2.all (fun w => decide (numericShortKey w = b1694.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1694 : (mixedCheck b1694 || distinguishes numericPairs b1694) = true := by
  rw [show mixedCheck b1694 = true from (numericMixedCheck_eq b1694).symm.trans (by decide +kernel : numericMixedCheck b1694 = true), Bool.true_or]

private theorem pass1694 : (mixedCheck b1694 || distinguishes numericPairs b1694 || distinguishes (singletonReturnSignature [10,15]) b1694) = true := by
  rw [baseline1694, Bool.true_or]

def b1695 : Bucket := ([2056, 294, 806], [[5, 5, 5, 3, 3, 3, 3, 2, 2, 2, 2]])

private theorem hs1695 : b1695.2.all (fun w => decide (numericShortKey w = b1695.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1695 : (mixedCheck b1695 || distinguishes numericPairs b1695) = true := by
  rw [show mixedCheck b1695 = true from (numericMixedCheck_eq b1695).symm.trans (by decide +kernel : numericMixedCheck b1695 = true), Bool.true_or]

private theorem pass1695 : (mixedCheck b1695 || distinguishes numericPairs b1695 || distinguishes (singletonReturnSignature [10,15]) b1695) = true := by
  rw [baseline1695, Bool.true_or]

def b1696 : Bucket := ([2056, 315, 868], [[6, 6, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1696 : b1696.2.all (fun w => decide (numericShortKey w = b1696.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1696 : (mixedCheck b1696 || distinguishes numericPairs b1696) = true := by
  rw [show mixedCheck b1696 = true from (numericMixedCheck_eq b1696).symm.trans (by decide +kernel : numericMixedCheck b1696 = true), Bool.true_or]

private theorem pass1696 : (mixedCheck b1696 || distinguishes numericPairs b1696 || distinguishes (singletonReturnSignature [10,15]) b1696) = true := by
  rw [baseline1696, Bool.true_or]

def b1697 : Bucket := ([2057, 295, 815], [[5, 4, 3, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1697 : b1697.2.all (fun w => decide (numericShortKey w = b1697.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1697 : (mixedCheck b1697 || distinguishes numericPairs b1697) = true := by
  rw [show mixedCheck b1697 = true from (numericMixedCheck_eq b1697).symm.trans (by decide +kernel : numericMixedCheck b1697 = true), Bool.true_or]

private theorem pass1697 : (mixedCheck b1697 || distinguishes numericPairs b1697 || distinguishes (singletonReturnSignature [10,15]) b1697) = true := by
  rw [baseline1697, Bool.true_or]

def b1698 : Bucket := ([2058, 273, 738], [[6, 6, 5, 5, 5, 5, 1, 1, 1]])

private theorem hs1698 : b1698.2.all (fun w => decide (numericShortKey w = b1698.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1698 : (mixedCheck b1698 || distinguishes numericPairs b1698) = true := by
  rw [show mixedCheck b1698 = true from (numericMixedCheck_eq b1698).symm.trans (by decide +kernel : numericMixedCheck b1698 = true), Bool.true_or]

private theorem pass1698 : (mixedCheck b1698 || distinguishes numericPairs b1698 || distinguishes (singletonReturnSignature [10,15]) b1698) = true := by
  rw [baseline1698, Bool.true_or]

def b1699 : Bucket := ([2058, 273, 740], [[7, 7, 6, 6, 6, 1, 1, 1]])

private theorem hs1699 : b1699.2.all (fun w => decide (numericShortKey w = b1699.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1699 : (mixedCheck b1699 || distinguishes numericPairs b1699) = true := by
  rw [show mixedCheck b1699 = true from (numericMixedCheck_eq b1699).symm.trans (by decide +kernel : numericMixedCheck b1699 = true), Bool.true_or]

private theorem pass1699 : (mixedCheck b1699 || distinguishes numericPairs b1699 || distinguishes (singletonReturnSignature [10,15]) b1699) = true := by
  rw [baseline1699, Bool.true_or]

def b1700 : Bucket := ([2058, 275, 740], [[6, 5, 5, 5, 5, 5, 1, 1, 1, 1]])

private theorem hs1700 : b1700.2.all (fun w => decide (numericShortKey w = b1700.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1700 : (mixedCheck b1700 || distinguishes numericPairs b1700) = true := by
  rw [show mixedCheck b1700 = true from (numericMixedCheck_eq b1700).symm.trans (by decide +kernel : numericMixedCheck b1700 = true), Bool.true_or]

private theorem pass1700 : (mixedCheck b1700 || distinguishes numericPairs b1700 || distinguishes (singletonReturnSignature [10,15]) b1700) = true := by
  rw [baseline1700, Bool.true_or]

def b1701 : Bucket := ([2058, 290, 782], [[5, 4, 4, 4, 4, 4, 2, 2, 2, 2, 1, 1]])

private theorem hs1701 : b1701.2.all (fun w => decide (numericShortKey w = b1701.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1701 : (mixedCheck b1701 || distinguishes numericPairs b1701) = true := by
  rw [show mixedCheck b1701 = true from (numericMixedCheck_eq b1701).symm.trans (by decide +kernel : numericMixedCheck b1701 = true), Bool.true_or]

private theorem pass1701 : (mixedCheck b1701 || distinguishes numericPairs b1701 || distinguishes (singletonReturnSignature [10,15]) b1701) = true := by
  rw [baseline1701, Bool.true_or]

def b1702 : Bucket := ([2058, 324, 880], [[7, 5, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1702 : b1702.2.all (fun w => decide (numericShortKey w = b1702.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1702 : (mixedCheck b1702 || distinguishes numericPairs b1702) = true := by
  rw [show mixedCheck b1702 = true from (numericMixedCheck_eq b1702).symm.trans (by decide +kernel : numericMixedCheck b1702 = true), Bool.true_or]

private theorem pass1702 : (mixedCheck b1702 || distinguishes numericPairs b1702 || distinguishes (singletonReturnSignature [10,15]) b1702) = true := by
  rw [baseline1702, Bool.true_or]

def b1703 : Bucket := ([2059, 309, 851], [[7, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1703 : b1703.2.all (fun w => decide (numericShortKey w = b1703.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1703 : (mixedCheck b1703 || distinguishes numericPairs b1703) = true := by
  rw [show mixedCheck b1703 = true from (numericMixedCheck_eq b1703).symm.trans (by decide +kernel : numericMixedCheck b1703 = true), Bool.true_or]

private theorem pass1703 : (mixedCheck b1703 || distinguishes numericPairs b1703 || distinguishes (singletonReturnSignature [10,15]) b1703) = true := by
  rw [baseline1703, Bool.true_or]

def b1704 : Bucket := ([2060, 282, 774], [[7, 4, 4, 4, 4, 3, 3, 3, 3]])

private theorem hs1704 : b1704.2.all (fun w => decide (numericShortKey w = b1704.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1704 : (mixedCheck b1704 || distinguishes numericPairs b1704) = true := by
  rw [show mixedCheck b1704 = true from (numericMixedCheck_eq b1704).symm.trans (by decide +kernel : numericMixedCheck b1704 = true), Bool.true_or]

private theorem pass1704 : (mixedCheck b1704 || distinguishes numericPairs b1704 || distinguishes (singletonReturnSignature [10,15]) b1704) = true := by
  rw [baseline1704, Bool.true_or]

def b1705 : Bucket := ([2061, 339, 957], [[10, 8, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1705 : b1705.2.all (fun w => decide (numericShortKey w = b1705.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1705 : (mixedCheck b1705 || distinguishes numericPairs b1705) = true := by
  rw [show mixedCheck b1705 = true from (numericMixedCheck_eq b1705).symm.trans (by decide +kernel : numericMixedCheck b1705 = true), Bool.true_or]

private theorem pass1705 : (mixedCheck b1705 || distinguishes numericPairs b1705 || distinguishes (singletonReturnSignature [10,15]) b1705) = true := by
  rw [baseline1705, Bool.true_or]

def b1706 : Bucket := ([2064, 274, 725], [[6, 6, 5, 5, 4, 4, 4, 1]])

private theorem hs1706 : b1706.2.all (fun w => decide (numericShortKey w = b1706.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1706 : (mixedCheck b1706 || distinguishes numericPairs b1706) = true := by
  rw [show mixedCheck b1706 = true from (numericMixedCheck_eq b1706).symm.trans (by decide +kernel : numericMixedCheck b1706 = true), Bool.true_or]

private theorem pass1706 : (mixedCheck b1706 || distinguishes numericPairs b1706 || distinguishes (singletonReturnSignature [10,15]) b1706) = true := by
  rw [baseline1706, Bool.true_or]

def b1707 : Bucket := ([2064, 281, 775], [[7, 4, 4, 4, 4, 4, 4, 2, 2]])

private theorem hs1707 : b1707.2.all (fun w => decide (numericShortKey w = b1707.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1707 : (mixedCheck b1707 || distinguishes numericPairs b1707) = true := by
  rw [show mixedCheck b1707 = true from (numericMixedCheck_eq b1707).symm.trans (by decide +kernel : numericMixedCheck b1707 = true), Bool.true_or]

private theorem pass1707 : (mixedCheck b1707 || distinguishes numericPairs b1707 || distinguishes (singletonReturnSignature [10,15]) b1707) = true := by
  rw [baseline1707, Bool.true_or]

def b1708 : Bucket := ([2064, 297, 805], [[5, 5, 5, 4, 4, 2, 2, 2, 2, 2, 2]])

private theorem hs1708 : b1708.2.all (fun w => decide (numericShortKey w = b1708.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1708 : (mixedCheck b1708 || distinguishes numericPairs b1708) = true := by
  rw [show mixedCheck b1708 = true from (numericMixedCheck_eq b1708).symm.trans (by decide +kernel : numericMixedCheck b1708 = true), Bool.true_or]

private theorem pass1708 : (mixedCheck b1708 || distinguishes numericPairs b1708 || distinguishes (singletonReturnSignature [10,15]) b1708) = true := by
  rw [baseline1708, Bool.true_or]

def b1709 : Bucket := ([2064, 302, 848], [[5, 4, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1709 : b1709.2.all (fun w => decide (numericShortKey w = b1709.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1709 : (mixedCheck b1709 || distinguishes numericPairs b1709) = true := by
  rw [show mixedCheck b1709 = true from (numericMixedCheck_eq b1709).symm.trans (by decide +kernel : numericMixedCheck b1709 = true), Bool.true_or]

private theorem pass1709 : (mixedCheck b1709 || distinguishes numericPairs b1709 || distinguishes (singletonReturnSignature [10,15]) b1709) = true := by
  rw [baseline1709, Bool.true_or]

def b1710 : Bucket := ([2064, 303, 857], [[5, 5, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1710 : b1710.2.all (fun w => decide (numericShortKey w = b1710.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1710 : (mixedCheck b1710 || distinguishes numericPairs b1710) = true := by
  rw [show mixedCheck b1710 = true from (numericMixedCheck_eq b1710).symm.trans (by decide +kernel : numericMixedCheck b1710 = true), Bool.true_or]

private theorem pass1710 : (mixedCheck b1710 || distinguishes numericPairs b1710 || distinguishes (singletonReturnSignature [10,15]) b1710) = true := by
  rw [baseline1710, Bool.true_or]

def b1711 : Bucket := ([2064, 318, 954], [[7, 5, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1711 : b1711.2.all (fun w => decide (numericShortKey w = b1711.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1711 : (mixedCheck b1711 || distinguishes numericPairs b1711) = true := by
  rw [show mixedCheck b1711 = true from (numericMixedCheck_eq b1711).symm.trans (by decide +kernel : numericMixedCheck b1711 = true), Bool.true_or]

private theorem pass1711 : (mixedCheck b1711 || distinguishes numericPairs b1711 || distinguishes (singletonReturnSignature [10,15]) b1711) = true := by
  rw [baseline1711, Bool.true_or]

def b1712 : Bucket := ([2066, 295, 824], [[5, 4, 4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs1712 : b1712.2.all (fun w => decide (numericShortKey w = b1712.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1712 : (mixedCheck b1712 || distinguishes numericPairs b1712) = true := by
  rw [show mixedCheck b1712 = true from (numericMixedCheck_eq b1712).symm.trans (by decide +kernel : numericMixedCheck b1712 = true), Bool.true_or]

private theorem pass1712 : (mixedCheck b1712 || distinguishes numericPairs b1712 || distinguishes (singletonReturnSignature [10,15]) b1712) = true := by
  rw [baseline1712, Bool.true_or]

def b1713 : Bucket := ([2066, 330, 980], [[10, 10, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1713 : b1713.2.all (fun w => decide (numericShortKey w = b1713.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1713 : (mixedCheck b1713 || distinguishes numericPairs b1713) = true := by
  rw [show mixedCheck b1713 = true from (numericMixedCheck_eq b1713).symm.trans (by decide +kernel : numericMixedCheck b1713 = true), Bool.true_or]

private theorem pass1713 : (mixedCheck b1713 || distinguishes numericPairs b1713 || distinguishes (singletonReturnSignature [10,15]) b1713) = true := by
  rw [baseline1713, Bool.true_or]

def b1714 : Bucket := ([2069, 298, 825], [[5, 5, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs1714 : b1714.2.all (fun w => decide (numericShortKey w = b1714.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1714 : (mixedCheck b1714 || distinguishes numericPairs b1714) = true := by
  rw [show mixedCheck b1714 = true from (numericMixedCheck_eq b1714).symm.trans (by decide +kernel : numericMixedCheck b1714 = true), Bool.true_or]

private theorem pass1714 : (mixedCheck b1714 || distinguishes numericPairs b1714 || distinguishes (singletonReturnSignature [10,15]) b1714) = true := by
  rw [baseline1714, Bool.true_or]

def b1715 : Bucket := ([2071, 320, 959], [[7, 5, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1715 : b1715.2.all (fun w => decide (numericShortKey w = b1715.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1715 : (mixedCheck b1715 || distinguishes numericPairs b1715) = true := by
  rw [show mixedCheck b1715 = true from (numericMixedCheck_eq b1715).symm.trans (by decide +kernel : numericMixedCheck b1715 = true), Bool.true_or]

private theorem pass1715 : (mixedCheck b1715 || distinguishes numericPairs b1715 || distinguishes (singletonReturnSignature [10,15]) b1715) = true := by
  rw [baseline1715, Bool.true_or]

def b1716 : Bucket := ([2074, 278, 755], [[6, 4, 4, 4, 4, 4, 4, 2, 2, 1]])

private theorem hs1716 : b1716.2.all (fun w => decide (numericShortKey w = b1716.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1716 : (mixedCheck b1716 || distinguishes numericPairs b1716) = true := by
  rw [show mixedCheck b1716 = true from (numericMixedCheck_eq b1716).symm.trans (by decide +kernel : numericMixedCheck b1716 = true), Bool.true_or]

private theorem pass1716 : (mixedCheck b1716 || distinguishes numericPairs b1716 || distinguishes (singletonReturnSignature [10,15]) b1716) = true := by
  rw [baseline1716, Bool.true_or]

def b1717 : Bucket := ([2074, 316, 938], [[7, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1717 : b1717.2.all (fun w => decide (numericShortKey w = b1717.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1717 : (mixedCheck b1717 || distinguishes numericPairs b1717) = true := by
  rw [show mixedCheck b1717 = true from (numericMixedCheck_eq b1717).symm.trans (by decide +kernel : numericMixedCheck b1717 = true), Bool.true_or]

private theorem pass1717 : (mixedCheck b1717 || distinguishes numericPairs b1717 || distinguishes (singletonReturnSignature [10,15]) b1717) = true := by
  rw [baseline1717, Bool.true_or]

def b1718 : Bucket := ([2076, 294, 833], [[5, 5, 3, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs1718 : b1718.2.all (fun w => decide (numericShortKey w = b1718.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1718 : (mixedCheck b1718 || distinguishes numericPairs b1718) = true := by
  rw [show mixedCheck b1718 = true from (numericMixedCheck_eq b1718).symm.trans (by decide +kernel : numericMixedCheck b1718 = true), Bool.true_or]

private theorem pass1718 : (mixedCheck b1718 || distinguishes numericPairs b1718 || distinguishes (singletonReturnSignature [10,15]) b1718) = true := by
  rw [baseline1718, Bool.true_or]

def b1719 : Bucket := ([2076, 312, 874], [[5, 5, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1719 : b1719.2.all (fun w => decide (numericShortKey w = b1719.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1719 : (mixedCheck b1719 || distinguishes numericPairs b1719) = true := by
  rw [show mixedCheck b1719 = true from (numericMixedCheck_eq b1719).symm.trans (by decide +kernel : numericMixedCheck b1719 = true), Bool.true_or]

private theorem pass1719 : (mixedCheck b1719 || distinguishes numericPairs b1719 || distinguishes (singletonReturnSignature [10,15]) b1719) = true := by
  rw [baseline1719, Bool.true_or]

def b1720 : Bucket := ([2076, 336, 989], [[10, 7, 7, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1720 : b1720.2.all (fun w => decide (numericShortKey w = b1720.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1720 : (mixedCheck b1720 || distinguishes numericPairs b1720) = true := by
  rw [show mixedCheck b1720 = true from (numericMixedCheck_eq b1720).symm.trans (by decide +kernel : numericMixedCheck b1720 = true), Bool.true_or]

private theorem pass1720 : (mixedCheck b1720 || distinguishes numericPairs b1720 || distinguishes (singletonReturnSignature [10,15]) b1720) = true := by
  rw [baseline1720, Bool.true_or]

def b1721 : Bucket := ([2077, 340, 987], [[12, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1721 : b1721.2.all (fun w => decide (numericShortKey w = b1721.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1721 : (mixedCheck b1721 || distinguishes numericPairs b1721) = true := by
  rw [show mixedCheck b1721 = true from (numericMixedCheck_eq b1721).symm.trans (by decide +kernel : numericMixedCheck b1721 = true), Bool.true_or]

private theorem pass1721 : (mixedCheck b1721 || distinguishes numericPairs b1721 || distinguishes (singletonReturnSignature [10,15]) b1721) = true := by
  rw [baseline1721, Bool.true_or]

def b1722 : Bucket := ([2078, 323, 864], [[7, 6, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1722 : b1722.2.all (fun w => decide (numericShortKey w = b1722.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1722 : (mixedCheck b1722 || distinguishes numericPairs b1722) = true := by
  rw [show mixedCheck b1722 = true from (numericMixedCheck_eq b1722).symm.trans (by decide +kernel : numericMixedCheck b1722 = true), Bool.true_or]

private theorem pass1722 : (mixedCheck b1722 || distinguishes numericPairs b1722 || distinguishes (singletonReturnSignature [10,15]) b1722) = true := by
  rw [baseline1722, Bool.true_or]

def b1723 : Bucket := ([2079, 288, 762], [[6, 6, 6, 5, 3, 3, 3, 3], [6, 6, 6, 6, 3, 3, 3, 2]])

private theorem hs1723 : b1723.2.all (fun w => decide (numericShortKey w = b1723.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1723 : (mixedCheck b1723 || distinguishes numericPairs b1723) = true := by
  have pass : numericMixedCheck b1723 = true :=
    numericMixedCheck_of_doubleton (a := [6, 6, 6, 5, 3, 3, 3, 3]) (b := [6, 6, 6, 6, 3, 3, 3, 2]) rfl
      ((numericEmptyRows_ne_of_return [6, 6, 6, 6, 3, 3, 3, 2] [6, 6, 6, 5, 3, 3, 3, 3] 10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm)
  rw [← numericMixedCheck_eq b1723, pass, Bool.true_or]

private theorem pass1723 : (mixedCheck b1723 || distinguishes numericPairs b1723 || distinguishes (singletonReturnSignature [10,15]) b1723) = true := by
  rw [baseline1723, Bool.true_or]

def b1724 : Bucket := ([2080, 277, 727], [[7, 6, 6, 4, 4, 4, 4], [7, 7, 7, 7, 3, 3, 1]])

private theorem hs1724 : b1724.2.all (fun w => decide (numericShortKey w = b1724.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1724 : (mixedCheck b1724 || distinguishes numericPairs b1724) = true := by
  rw [show mixedCheck b1724 = true from (numericMixedCheck_eq b1724).symm.trans (by decide +kernel : numericMixedCheck b1724 = true), Bool.true_or]

private theorem pass1724 : (mixedCheck b1724 || distinguishes numericPairs b1724 || distinguishes (singletonReturnSignature [10,15]) b1724) = true := by
  rw [baseline1724, Bool.true_or]

def b1725 : Bucket := ([2080, 294, 798], [[7, 7, 3, 3, 3, 3, 3, 3, 3]])

private theorem hs1725 : b1725.2.all (fun w => decide (numericShortKey w = b1725.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1725 : (mixedCheck b1725 || distinguishes numericPairs b1725) = true := by
  rw [show mixedCheck b1725 = true from (numericMixedCheck_eq b1725).symm.trans (by decide +kernel : numericMixedCheck b1725 = true), Bool.true_or]

private theorem pass1725 : (mixedCheck b1725 || distinguishes numericPairs b1725 || distinguishes (singletonReturnSignature [10,15]) b1725) = true := by
  rw [baseline1725, Bool.true_or]

def b1726 : Bucket := ([2080, 304, 838], [[5, 4, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1726 : b1726.2.all (fun w => decide (numericShortKey w = b1726.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1726 : (mixedCheck b1726 || distinguishes numericPairs b1726) = true := by
  rw [show mixedCheck b1726 = true from (numericMixedCheck_eq b1726).symm.trans (by decide +kernel : numericMixedCheck b1726 = true), Bool.true_or]

private theorem pass1726 : (mixedCheck b1726 || distinguishes numericPairs b1726 || distinguishes (singletonReturnSignature [10,15]) b1726) = true := by
  rw [baseline1726, Bool.true_or]

def b1727 : Bucket := ([2081, 291, 794], [[5, 5, 5, 4, 4, 3, 3, 2, 2, 2]])

private theorem hs1727 : b1727.2.all (fun w => decide (numericShortKey w = b1727.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1727 : (mixedCheck b1727 || distinguishes numericPairs b1727) = true := by
  rw [show mixedCheck b1727 = true from (numericMixedCheck_eq b1727).symm.trans (by decide +kernel : numericMixedCheck b1727 = true), Bool.true_or]

private theorem pass1727 : (mixedCheck b1727 || distinguishes numericPairs b1727 || distinguishes (singletonReturnSignature [10,15]) b1727) = true := by
  rw [baseline1727, Bool.true_or]

def b1728 : Bucket := ([2081, 297, 812], [[5, 5, 5, 3, 3, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs1728 : b1728.2.all (fun w => decide (numericShortKey w = b1728.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1728 : (mixedCheck b1728 || distinguishes numericPairs b1728) = true := by
  rw [show mixedCheck b1728 = true from (numericMixedCheck_eq b1728).symm.trans (by decide +kernel : numericMixedCheck b1728 = true), Bool.true_or]

private theorem pass1728 : (mixedCheck b1728 || distinguishes numericPairs b1728 || distinguishes (singletonReturnSignature [10,15]) b1728) = true := by
  rw [baseline1728, Bool.true_or]

def b1729 : Bucket := ([2081, 320, 969], [[8, 4, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1729 : b1729.2.all (fun w => decide (numericShortKey w = b1729.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1729 : (mixedCheck b1729 || distinguishes numericPairs b1729) = true := by
  rw [show mixedCheck b1729 = true from (numericMixedCheck_eq b1729).symm.trans (by decide +kernel : numericMixedCheck b1729 = true), Bool.true_or]

private theorem pass1729 : (mixedCheck b1729 || distinguishes numericPairs b1729 || distinguishes (singletonReturnSignature [10,15]) b1729) = true := by
  rw [baseline1729, Bool.true_or]

def b1730 : Bucket := ([2081, 329, 932], [[10, 9, 2, 2, 2, 2, 2, 2, 2, 2], [10, 10, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs1730 : b1730.2.all (fun w => decide (numericShortKey w = b1730.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1730 : (mixedCheck b1730 || distinguishes numericPairs b1730) = true := by
  rw [show mixedCheck b1730 = true from (numericMixedCheck_eq b1730).symm.trans (by decide +kernel : numericMixedCheck b1730 = true), Bool.true_or]

private theorem pass1730 : (mixedCheck b1730 || distinguishes numericPairs b1730 || distinguishes (singletonReturnSignature [10,15]) b1730) = true := by
  rw [baseline1730, Bool.true_or]

def b1731 : Bucket := ([2081, 341, 1004], [[10, 6, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1731 : b1731.2.all (fun w => decide (numericShortKey w = b1731.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1731 : (mixedCheck b1731 || distinguishes numericPairs b1731) = true := by
  rw [show mixedCheck b1731 = true from (numericMixedCheck_eq b1731).symm.trans (by decide +kernel : numericMixedCheck b1731 = true), Bool.true_or]

private theorem pass1731 : (mixedCheck b1731 || distinguishes numericPairs b1731 || distinguishes (singletonReturnSignature [10,15]) b1731) = true := by
  rw [baseline1731, Bool.true_or]

def b1732 : Bucket := ([2082, 297, 848], [[6, 4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs1732 : b1732.2.all (fun w => decide (numericShortKey w = b1732.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1732 : (mixedCheck b1732 || distinguishes numericPairs b1732) = true := by
  rw [show mixedCheck b1732 = true from (numericMixedCheck_eq b1732).symm.trans (by decide +kernel : numericMixedCheck b1732 = true), Bool.true_or]

private theorem pass1732 : (mixedCheck b1732 || distinguishes numericPairs b1732 || distinguishes (singletonReturnSignature [10,15]) b1732) = true := by
  rw [baseline1732, Bool.true_or]

def b1733 : Bucket := ([2083, 287, 784], [[5, 5, 5, 4, 4, 3, 3, 3, 2, 1]])

private theorem hs1733 : b1733.2.all (fun w => decide (numericShortKey w = b1733.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1733 : (mixedCheck b1733 || distinguishes numericPairs b1733) = true := by
  rw [show mixedCheck b1733 = true from (numericMixedCheck_eq b1733).symm.trans (by decide +kernel : numericMixedCheck b1733 = true), Bool.true_or]

private theorem pass1733 : (mixedCheck b1733 || distinguishes numericPairs b1733 || distinguishes (singletonReturnSignature [10,15]) b1733) = true := by
  rw [baseline1733, Bool.true_or]

def b1734 : Bucket := ([2084, 308, 920], [[8, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs1734 : b1734.2.all (fun w => decide (numericShortKey w = b1734.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1734 : (mixedCheck b1734 || distinguishes numericPairs b1734) = true := by
  rw [show mixedCheck b1734 = true from (numericMixedCheck_eq b1734).symm.trans (by decide +kernel : numericMixedCheck b1734 = true), Bool.true_or]

private theorem pass1734 : (mixedCheck b1734 || distinguishes numericPairs b1734 || distinguishes (singletonReturnSignature [10,15]) b1734) = true := by
  rw [baseline1734, Bool.true_or]

def b1735 : Bucket := ([2084, 350, 1074], [[13, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1735 : b1735.2.all (fun w => decide (numericShortKey w = b1735.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1735 : (mixedCheck b1735 || distinguishes numericPairs b1735) = true := by
  rw [show mixedCheck b1735 = true from (numericMixedCheck_eq b1735).symm.trans (by decide +kernel : numericMixedCheck b1735 = true), Bool.true_or]

private theorem pass1735 : (mixedCheck b1735 || distinguishes numericPairs b1735 || distinguishes (singletonReturnSignature [10,15]) b1735) = true := by
  rw [baseline1735, Bool.true_or]

def b1736 : Bucket := ([2085, 287, 785], [[5, 5, 5, 4, 4, 4, 3, 2, 2, 1]])

private theorem hs1736 : b1736.2.all (fun w => decide (numericShortKey w = b1736.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1736 : (mixedCheck b1736 || distinguishes numericPairs b1736) = true := by
  rw [show mixedCheck b1736 = true from (numericMixedCheck_eq b1736).symm.trans (by decide +kernel : numericMixedCheck b1736 = true), Bool.true_or]

private theorem pass1736 : (mixedCheck b1736 || distinguishes numericPairs b1736 || distinguishes (singletonReturnSignature [10,15]) b1736) = true := by
  rw [baseline1736, Bool.true_or]

def b1737 : Bucket := ([2085, 309, 925], [[8, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs1737 : b1737.2.all (fun w => decide (numericShortKey w = b1737.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1737 : (mixedCheck b1737 || distinguishes numericPairs b1737) = true := by
  rw [show mixedCheck b1737 = true from (numericMixedCheck_eq b1737).symm.trans (by decide +kernel : numericMixedCheck b1737 = true), Bool.true_or]

private theorem pass1737 : (mixedCheck b1737 || distinguishes numericPairs b1737 || distinguishes (singletonReturnSignature [10,15]) b1737) = true := by
  rw [baseline1737, Bool.true_or]

def b1738 : Bucket := ([2086, 269, 715], [[7, 6, 5, 5, 5, 5, 2], [7, 7, 6, 6, 6, 2, 1]])

private theorem hs1738 : b1738.2.all (fun w => decide (numericShortKey w = b1738.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1738 : (mixedCheck b1738 || distinguishes numericPairs b1738) = true := by
  rw [show mixedCheck b1738 = true from (numericMixedCheck_eq b1738).symm.trans (by decide +kernel : numericMixedCheck b1738 = true), Bool.true_or]

private theorem pass1738 : (mixedCheck b1738 || distinguishes numericPairs b1738 || distinguishes (singletonReturnSignature [10,15]) b1738) = true := by
  rw [baseline1738, Bool.true_or]

def b1739 : Bucket := ([2086, 292, 809], [[5, 5, 5, 3, 3, 3, 3, 3, 2, 2, 1]])

private theorem hs1739 : b1739.2.all (fun w => decide (numericShortKey w = b1739.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1739 : (mixedCheck b1739 || distinguishes numericPairs b1739) = true := by
  rw [show mixedCheck b1739 = true from (numericMixedCheck_eq b1739).symm.trans (by decide +kernel : numericMixedCheck b1739 = true), Bool.true_or]

private theorem pass1739 : (mixedCheck b1739 || distinguishes numericPairs b1739 || distinguishes (singletonReturnSignature [10,15]) b1739) = true := by
  rw [baseline1739, Bool.true_or]

def b1740 : Bucket := ([2086, 292, 814], [[5, 4, 3, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs1740 : b1740.2.all (fun w => decide (numericShortKey w = b1740.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1740 : (mixedCheck b1740 || distinguishes numericPairs b1740) = true := by
  rw [show mixedCheck b1740 = true from (numericMixedCheck_eq b1740).symm.trans (by decide +kernel : numericMixedCheck b1740 = true), Bool.true_or]

private theorem pass1740 : (mixedCheck b1740 || distinguishes numericPairs b1740 || distinguishes (singletonReturnSignature [10,15]) b1740) = true := by
  rw [baseline1740, Bool.true_or]

def b1741 : Bucket := ([2086, 318, 890], [[5, 5, 5, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1741 : b1741.2.all (fun w => decide (numericShortKey w = b1741.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1741 : (mixedCheck b1741 || distinguishes numericPairs b1741) = true := by
  rw [show mixedCheck b1741 = true from (numericMixedCheck_eq b1741).symm.trans (by decide +kernel : numericMixedCheck b1741 = true), Bool.true_or]

private theorem pass1741 : (mixedCheck b1741 || distinguishes numericPairs b1741 || distinguishes (singletonReturnSignature [10,15]) b1741) = true := by
  rw [baseline1741, Bool.true_or]

def b1742 : Bucket := ([2086, 320, 960], [[10, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2]])

private theorem hs1742 : b1742.2.all (fun w => decide (numericShortKey w = b1742.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1742 : (mixedCheck b1742 || distinguishes numericPairs b1742) = true := by
  rw [show mixedCheck b1742 = true from (numericMixedCheck_eq b1742).symm.trans (by decide +kernel : numericMixedCheck b1742 = true), Bool.true_or]

private theorem pass1742 : (mixedCheck b1742 || distinguishes numericPairs b1742 || distinguishes (singletonReturnSignature [10,15]) b1742) = true := by
  rw [baseline1742, Bool.true_or]

def b1743 : Bucket := ([2087, 326, 975], [[7, 6, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1743 : b1743.2.all (fun w => decide (numericShortKey w = b1743.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1743 : (mixedCheck b1743 || distinguishes numericPairs b1743) = true := by
  rw [show mixedCheck b1743 = true from (numericMixedCheck_eq b1743).symm.trans (by decide +kernel : numericMixedCheck b1743 = true), Bool.true_or]

private theorem pass1743 : (mixedCheck b1743 || distinguishes numericPairs b1743 || distinguishes (singletonReturnSignature [10,15]) b1743) = true := by
  rw [baseline1743, Bool.true_or]

def b1744 : Bucket := ([2087, 347, 1074], [[12, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1744 : b1744.2.all (fun w => decide (numericShortKey w = b1744.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1744 : (mixedCheck b1744 || distinguishes numericPairs b1744) = true := by
  rw [show mixedCheck b1744 = true from (numericMixedCheck_eq b1744).symm.trans (by decide +kernel : numericMixedCheck b1744 = true), Bool.true_or]

private theorem pass1744 : (mixedCheck b1744 || distinguishes numericPairs b1744 || distinguishes (singletonReturnSignature [10,15]) b1744) = true := by
  rw [baseline1744, Bool.true_or]

def b1745 : Bucket := ([2088, 311, 883], [[5, 5, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1745 : b1745.2.all (fun w => decide (numericShortKey w = b1745.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1745 : (mixedCheck b1745 || distinguishes numericPairs b1745) = true := by
  rw [show mixedCheck b1745 = true from (numericMixedCheck_eq b1745).symm.trans (by decide +kernel : numericMixedCheck b1745 = true), Bool.true_or]

private theorem pass1745 : (mixedCheck b1745 || distinguishes numericPairs b1745 || distinguishes (singletonReturnSignature [10,15]) b1745) = true := by
  rw [baseline1745, Bool.true_or]

def b1746 : Bucket := ([2089, 313, 881], [[5, 5, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1746 : b1746.2.all (fun w => decide (numericShortKey w = b1746.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1746 : (mixedCheck b1746 || distinguishes numericPairs b1746) = true := by
  rw [show mixedCheck b1746 = true from (numericMixedCheck_eq b1746).symm.trans (by decide +kernel : numericMixedCheck b1746 = true), Bool.true_or]

private theorem pass1746 : (mixedCheck b1746 || distinguishes numericPairs b1746 || distinguishes (singletonReturnSignature [10,15]) b1746) = true := by
  rw [baseline1746, Bool.true_or]

def b1747 : Bucket := ([2089, 318, 925], [[9, 6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs1747 : b1747.2.all (fun w => decide (numericShortKey w = b1747.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1747 : (mixedCheck b1747 || distinguishes numericPairs b1747) = true := by
  rw [show mixedCheck b1747 = true from (numericMixedCheck_eq b1747).symm.trans (by decide +kernel : numericMixedCheck b1747 = true), Bool.true_or]

private theorem pass1747 : (mixedCheck b1747 || distinguishes numericPairs b1747 || distinguishes (singletonReturnSignature [10,15]) b1747) = true := by
  rw [baseline1747, Bool.true_or]

def b1748 : Bucket := ([2089, 322, 975], [[8, 4, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1748 : b1748.2.all (fun w => decide (numericShortKey w = b1748.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1748 : (mixedCheck b1748 || distinguishes numericPairs b1748) = true := by
  rw [show mixedCheck b1748 = true from (numericMixedCheck_eq b1748).symm.trans (by decide +kernel : numericMixedCheck b1748 = true), Bool.true_or]

private theorem pass1748 : (mixedCheck b1748 || distinguishes numericPairs b1748 || distinguishes (singletonReturnSignature [10,15]) b1748) = true := by
  rw [baseline1748, Bool.true_or]

def b1749 : Bucket := ([2089, 338, 959], [[9, 9, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1749 : b1749.2.all (fun w => decide (numericShortKey w = b1749.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1749 : (mixedCheck b1749 || distinguishes numericPairs b1749) = true := by
  rw [show mixedCheck b1749 = true from (numericMixedCheck_eq b1749).symm.trans (by decide +kernel : numericMixedCheck b1749 = true), Bool.true_or]

private theorem pass1749 : (mixedCheck b1749 || distinguishes numericPairs b1749 || distinguishes (singletonReturnSignature [10,15]) b1749) = true := by
  rw [baseline1749, Bool.true_or]

def b1750 : Bucket := ([2090, 279, 760], [[6, 4, 4, 4, 4, 3, 3, 3, 3, 1]])

private theorem hs1750 : b1750.2.all (fun w => decide (numericShortKey w = b1750.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1750 : (mixedCheck b1750 || distinguishes numericPairs b1750) = true := by
  rw [show mixedCheck b1750 = true from (numericMixedCheck_eq b1750).symm.trans (by decide +kernel : numericMixedCheck b1750 = true), Bool.true_or]

private theorem pass1750 : (mixedCheck b1750 || distinguishes numericPairs b1750 || distinguishes (singletonReturnSignature [10,15]) b1750) = true := by
  rw [baseline1750, Bool.true_or]

def b1751 : Bucket := ([2091, 285, 785], [[5, 5, 4, 4, 4, 4, 3, 3, 1, 1, 1]])

private theorem hs1751 : b1751.2.all (fun w => decide (numericShortKey w = b1751.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1751 : (mixedCheck b1751 || distinguishes numericPairs b1751) = true := by
  rw [show mixedCheck b1751 = true from (numericMixedCheck_eq b1751).symm.trans (by decide +kernel : numericMixedCheck b1751 = true), Bool.true_or]

private theorem pass1751 : (mixedCheck b1751 || distinguishes numericPairs b1751 || distinguishes (singletonReturnSignature [10,15]) b1751) = true := by
  rw [baseline1751, Bool.true_or]

def b1752 : Bucket := ([2091, 297, 844], [[5, 5, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs1752 : b1752.2.all (fun w => decide (numericShortKey w = b1752.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1752 : (mixedCheck b1752 || distinguishes numericPairs b1752) = true := by
  rw [show mixedCheck b1752 = true from (numericMixedCheck_eq b1752).symm.trans (by decide +kernel : numericMixedCheck b1752 = true), Bool.true_or]

private theorem pass1752 : (mixedCheck b1752 || distinguishes numericPairs b1752 || distinguishes (singletonReturnSignature [10,15]) b1752) = true := by
  rw [baseline1752, Bool.true_or]

def b1753 : Bucket := ([2091, 315, 883], [[7, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1753 : b1753.2.all (fun w => decide (numericShortKey w = b1753.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1753 : (mixedCheck b1753 || distinguishes numericPairs b1753) = true := by
  rw [show mixedCheck b1753 = true from (numericMixedCheck_eq b1753).symm.trans (by decide +kernel : numericMixedCheck b1753 = true), Bool.true_or]

private theorem pass1753 : (mixedCheck b1753 || distinguishes numericPairs b1753 || distinguishes (singletonReturnSignature [10,15]) b1753) = true := by
  rw [baseline1753, Bool.true_or]

def b1754 : Bucket := ([2091, 317, 954], [[10, 3, 3, 3, 3, 3, 3, 3, 2, 1, 1]])

private theorem hs1754 : b1754.2.all (fun w => decide (numericShortKey w = b1754.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1754 : (mixedCheck b1754 || distinguishes numericPairs b1754) = true := by
  rw [show mixedCheck b1754 = true from (numericMixedCheck_eq b1754).symm.trans (by decide +kernel : numericMixedCheck b1754 = true), Bool.true_or]

private theorem pass1754 : (mixedCheck b1754 || distinguishes numericPairs b1754 || distinguishes (singletonReturnSignature [10,15]) b1754) = true := by
  rw [baseline1754, Bool.true_or]

def b1755 : Bucket := ([2092, 327, 985], [[9, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1755 : b1755.2.all (fun w => decide (numericShortKey w = b1755.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1755 : (mixedCheck b1755 || distinguishes numericPairs b1755) = true := by
  rw [show mixedCheck b1755 = true from (numericMixedCheck_eq b1755).symm.trans (by decide +kernel : numericMixedCheck b1755 = true), Bool.true_or]

private theorem pass1755 : (mixedCheck b1755 || distinguishes numericPairs b1755 || distinguishes (singletonReturnSignature [10,15]) b1755) = true := by
  rw [baseline1755, Bool.true_or]

def b1756 : Bucket := ([2093, 319, 968], [[8, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1756 : b1756.2.all (fun w => decide (numericShortKey w = b1756.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1756 : (mixedCheck b1756 || distinguishes numericPairs b1756) = true := by
  rw [show mixedCheck b1756 = true from (numericMixedCheck_eq b1756).symm.trans (by decide +kernel : numericMixedCheck b1756 = true), Bool.true_or]

private theorem pass1756 : (mixedCheck b1756 || distinguishes numericPairs b1756 || distinguishes (singletonReturnSignature [10,15]) b1756) = true := by
  rw [baseline1756, Bool.true_or]

def b1757 : Bucket := ([2093, 323, 974], [[7, 6, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1757 : b1757.2.all (fun w => decide (numericShortKey w = b1757.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1757 : (mixedCheck b1757 || distinguishes numericPairs b1757) = true := by
  rw [show mixedCheck b1757 = true from (numericMixedCheck_eq b1757).symm.trans (by decide +kernel : numericMixedCheck b1757 = true), Bool.true_or]

private theorem pass1757 : (mixedCheck b1757 || distinguishes numericPairs b1757 || distinguishes (singletonReturnSignature [10,15]) b1757) = true := by
  rw [baseline1757, Bool.true_or]

def b1758 : Bucket := ([2094, 279, 758], [[7, 7, 7, 7, 4, 1, 1, 1]])

private theorem hs1758 : b1758.2.all (fun w => decide (numericShortKey w = b1758.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1758 : (mixedCheck b1758 || distinguishes numericPairs b1758) = true := by
  rw [show mixedCheck b1758 = true from (numericMixedCheck_eq b1758).symm.trans (by decide +kernel : numericMixedCheck b1758 = true), Bool.true_or]

private theorem pass1758 : (mixedCheck b1758 || distinguishes numericPairs b1758 || distinguishes (singletonReturnSignature [10,15]) b1758) = true := by
  rw [baseline1758, Bool.true_or]

def b1759 : Bucket := ([2095, 294, 815], [[6, 5, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs1759 : b1759.2.all (fun w => decide (numericShortKey w = b1759.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1759 : (mixedCheck b1759 || distinguishes numericPairs b1759) = true := by
  rw [show mixedCheck b1759 = true from (numericMixedCheck_eq b1759).symm.trans (by decide +kernel : numericMixedCheck b1759 = true), Bool.true_or]

private theorem pass1759 : (mixedCheck b1759 || distinguishes numericPairs b1759 || distinguishes (singletonReturnSignature [10,15]) b1759) = true := by
  rw [baseline1759, Bool.true_or]

def b1760 : Bucket := ([2095, 313, 877], [[8, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1760 : b1760.2.all (fun w => decide (numericShortKey w = b1760.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1760 : (mixedCheck b1760 || distinguishes numericPairs b1760) = true := by
  rw [show mixedCheck b1760 = true from (numericMixedCheck_eq b1760).symm.trans (by decide +kernel : numericMixedCheck b1760 = true), Bool.true_or]

private theorem pass1760 : (mixedCheck b1760 || distinguishes numericPairs b1760 || distinguishes (singletonReturnSignature [10,15]) b1760) = true := by
  rw [baseline1760, Bool.true_or]

def b1761 : Bucket := ([2095, 321, 973], [[8, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1761 : b1761.2.all (fun w => decide (numericShortKey w = b1761.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1761 : (mixedCheck b1761 || distinguishes numericPairs b1761) = true := by
  rw [show mixedCheck b1761 = true from (numericMixedCheck_eq b1761).symm.trans (by decide +kernel : numericMixedCheck b1761 = true), Bool.true_or]

private theorem pass1761 : (mixedCheck b1761 || distinguishes numericPairs b1761 || distinguishes (singletonReturnSignature [10,15]) b1761) = true := by
  rw [baseline1761, Bool.true_or]

def b1762 : Bucket := ([2095, 322, 887], [[7, 5, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1762 : b1762.2.all (fun w => decide (numericShortKey w = b1762.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1762 : (mixedCheck b1762 || distinguishes numericPairs b1762) = true := by
  rw [show mixedCheck b1762 = true from (numericMixedCheck_eq b1762).symm.trans (by decide +kernel : numericMixedCheck b1762 = true), Bool.true_or]

private theorem pass1762 : (mixedCheck b1762 || distinguishes numericPairs b1762 || distinguishes (singletonReturnSignature [10,15]) b1762) = true := by
  rw [baseline1762, Bool.true_or]

def b1763 : Bucket := ([2095, 329, 983], [[10, 9, 7, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1763 : b1763.2.all (fun w => decide (numericShortKey w = b1763.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1763 : (mixedCheck b1763 || distinguishes numericPairs b1763) = true := by
  rw [show mixedCheck b1763 = true from (numericMixedCheck_eq b1763).symm.trans (by decide +kernel : numericMixedCheck b1763 = true), Bool.true_or]

private theorem pass1763 : (mixedCheck b1763 || distinguishes numericPairs b1763 || distinguishes (singletonReturnSignature [10,15]) b1763) = true := by
  rw [baseline1763, Bool.true_or]

def b1764 : Bucket := ([2095, 331, 963], [[12, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1], [12, 11, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1764 : b1764.2.all (fun w => decide (numericShortKey w = b1764.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1764 : (mixedCheck b1764 || distinguishes numericPairs b1764) = true := by
  rw [show mixedCheck b1764 = true from (numericMixedCheck_eq b1764).symm.trans (by decide +kernel : numericMixedCheck b1764 = true), Bool.true_or]

private theorem pass1764 : (mixedCheck b1764 || distinguishes numericPairs b1764 || distinguishes (singletonReturnSignature [10,15]) b1764) = true := by
  rw [baseline1764, Bool.true_or]

def b1765 : Bucket := ([2096, 291, 824], [[8, 8, 7, 7, 1, 1, 1, 1, 1]])

private theorem hs1765 : b1765.2.all (fun w => decide (numericShortKey w = b1765.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1765 : (mixedCheck b1765 || distinguishes numericPairs b1765) = true := by
  rw [show mixedCheck b1765 = true from (numericMixedCheck_eq b1765).symm.trans (by decide +kernel : numericMixedCheck b1765 = true), Bool.true_or]

private theorem pass1765 : (mixedCheck b1765 || distinguishes numericPairs b1765 || distinguishes (singletonReturnSignature [10,15]) b1765) = true := by
  rw [baseline1765, Bool.true_or]

def b1766 : Bucket := ([2096, 293, 803], [[5, 4, 4, 4, 3, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs1766 : b1766.2.all (fun w => decide (numericShortKey w = b1766.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1766 : (mixedCheck b1766 || distinguishes numericPairs b1766) = true := by
  rw [show mixedCheck b1766 = true from (numericMixedCheck_eq b1766).symm.trans (by decide +kernel : numericMixedCheck b1766 = true), Bool.true_or]

private theorem pass1766 : (mixedCheck b1766 || distinguishes numericPairs b1766 || distinguishes (singletonReturnSignature [10,15]) b1766) = true := by
  rw [baseline1766, Bool.true_or]

def b1767 : Bucket := ([2096, 306, 850], [[5, 4, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1767 : b1767.2.all (fun w => decide (numericShortKey w = b1767.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1767 : (mixedCheck b1767 || distinguishes numericPairs b1767) = true := by
  rw [show mixedCheck b1767 = true from (numericMixedCheck_eq b1767).symm.trans (by decide +kernel : numericMixedCheck b1767 = true), Bool.true_or]

private theorem pass1767 : (mixedCheck b1767 || distinguishes numericPairs b1767 || distinguishes (singletonReturnSignature [10,15]) b1767) = true := by
  rw [baseline1767, Bool.true_or]

def b1768 : Bucket := ([2096, 315, 881], [[5, 5, 5, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1768 : b1768.2.all (fun w => decide (numericShortKey w = b1768.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1768 : (mixedCheck b1768 || distinguishes numericPairs b1768) = true := by
  rw [show mixedCheck b1768 = true from (numericMixedCheck_eq b1768).symm.trans (by decide +kernel : numericMixedCheck b1768 = true), Bool.true_or]

private theorem pass1768 : (mixedCheck b1768 || distinguishes numericPairs b1768 || distinguishes (singletonReturnSignature [10,15]) b1768) = true := by
  rw [baseline1768, Bool.true_or]

def b1769 : Bucket := ([2096, 328, 890], [[7, 7, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1769 : b1769.2.all (fun w => decide (numericShortKey w = b1769.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1769 : (mixedCheck b1769 || distinguishes numericPairs b1769) = true := by
  rw [show mixedCheck b1769 = true from (numericMixedCheck_eq b1769).symm.trans (by decide +kernel : numericMixedCheck b1769 = true), Bool.true_or]

private theorem pass1769 : (mixedCheck b1769 || distinguishes numericPairs b1769 || distinguishes (singletonReturnSignature [10,15]) b1769) = true := by
  rw [baseline1769, Bool.true_or]

def b1770 : Bucket := ([2097, 336, 975], [[8, 8, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1770 : b1770.2.all (fun w => decide (numericShortKey w = b1770.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1770 : (mixedCheck b1770 || distinguishes numericPairs b1770) = true := by
  rw [show mixedCheck b1770 = true from (numericMixedCheck_eq b1770).symm.trans (by decide +kernel : numericMixedCheck b1770 = true), Bool.true_or]

private theorem pass1770 : (mixedCheck b1770 || distinguishes numericPairs b1770 || distinguishes (singletonReturnSignature [10,15]) b1770) = true := by
  rw [baseline1770, Bool.true_or]

def b1771 : Bucket := ([2098, 305, 843], [[5, 4, 4, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1771 : b1771.2.all (fun w => decide (numericShortKey w = b1771.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1771 : (mixedCheck b1771 || distinguishes numericPairs b1771) = true := by
  rw [show mixedCheck b1771 = true from (numericMixedCheck_eq b1771).symm.trans (by decide +kernel : numericMixedCheck b1771 = true), Bool.true_or]

private theorem pass1771 : (mixedCheck b1771 || distinguishes numericPairs b1771 || distinguishes (singletonReturnSignature [10,15]) b1771) = true := by
  rw [baseline1771, Bool.true_or]

def b1772 : Bucket := ([2098, 310, 932], [[7, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs1772 : b1772.2.all (fun w => decide (numericShortKey w = b1772.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1772 : (mixedCheck b1772 || distinguishes numericPairs b1772) = true := by
  rw [show mixedCheck b1772 = true from (numericMixedCheck_eq b1772).symm.trans (by decide +kernel : numericMixedCheck b1772 = true), Bool.true_or]

private theorem pass1772 : (mixedCheck b1772 || distinguishes numericPairs b1772 || distinguishes (singletonReturnSignature [10,15]) b1772) = true := by
  rw [baseline1772, Bool.true_or]

def b1773 : Bucket := ([2098, 330, 967], [[11, 11, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1773 : b1773.2.all (fun w => decide (numericShortKey w = b1773.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1773 : (mixedCheck b1773 || distinguishes numericPairs b1773) = true := by
  rw [show mixedCheck b1773 = true from (numericMixedCheck_eq b1773).symm.trans (by decide +kernel : numericMixedCheck b1773 = true), Bool.true_or]

private theorem pass1773 : (mixedCheck b1773 || distinguishes numericPairs b1773 || distinguishes (singletonReturnSignature [10,15]) b1773) = true := by
  rw [baseline1773, Bool.true_or]

def b1774 : Bucket := ([2099, 278, 748], [[6, 6, 5, 4, 4, 4, 4, 2]])

private theorem hs1774 : b1774.2.all (fun w => decide (numericShortKey w = b1774.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1774 : (mixedCheck b1774 || distinguishes numericPairs b1774) = true := by
  rw [show mixedCheck b1774 = true from (numericMixedCheck_eq b1774).symm.trans (by decide +kernel : numericMixedCheck b1774 = true), Bool.true_or]

private theorem pass1774 : (mixedCheck b1774 || distinguishes numericPairs b1774 || distinguishes (singletonReturnSignature [10,15]) b1774) = true := by
  rw [baseline1774, Bool.true_or]

def b1775 : Bucket := ([2099, 338, 969], [[11, 10, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1775 : b1775.2.all (fun w => decide (numericShortKey w = b1775.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1775 : (mixedCheck b1775 || distinguishes numericPairs b1775) = true := by
  rw [show mixedCheck b1775 = true from (numericMixedCheck_eq b1775).symm.trans (by decide +kernel : numericMixedCheck b1775 = true), Bool.true_or]

private theorem pass1775 : (mixedCheck b1775 || distinguishes numericPairs b1775 || distinguishes (singletonReturnSignature [10,15]) b1775) = true := by
  rw [baseline1775, Bool.true_or]

def b1776 : Bucket := ([2100, 303, 835], [[5, 5, 5, 5, 5, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1776 : b1776.2.all (fun w => decide (numericShortKey w = b1776.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1776 : (mixedCheck b1776 || distinguishes numericPairs b1776) = true := by
  rw [show mixedCheck b1776 = true from (numericMixedCheck_eq b1776).symm.trans (by decide +kernel : numericMixedCheck b1776 = true), Bool.true_or]

private theorem pass1776 : (mixedCheck b1776 || distinguishes numericPairs b1776 || distinguishes (singletonReturnSignature [10,15]) b1776) = true := by
  rw [baseline1776, Bool.true_or]

def b1777 : Bucket := ([2101, 299, 820], [[5, 5, 5, 5, 4, 2, 2, 2, 2, 2, 1]])

private theorem hs1777 : b1777.2.all (fun w => decide (numericShortKey w = b1777.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1777 : (mixedCheck b1777 || distinguishes numericPairs b1777) = true := by
  rw [show mixedCheck b1777 = true from (numericMixedCheck_eq b1777).symm.trans (by decide +kernel : numericMixedCheck b1777 = true), Bool.true_or]

private theorem pass1777 : (mixedCheck b1777 || distinguishes numericPairs b1777 || distinguishes (singletonReturnSignature [10,15]) b1777) = true := by
  rw [baseline1777, Bool.true_or]

def b1778 : Bucket := ([2101, 315, 875], [[5, 5, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1778 : b1778.2.all (fun w => decide (numericShortKey w = b1778.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1778 : (mixedCheck b1778 || distinguishes numericPairs b1778) = true := by
  rw [show mixedCheck b1778 = true from (numericMixedCheck_eq b1778).symm.trans (by decide +kernel : numericMixedCheck b1778 = true), Bool.true_or]

private theorem pass1778 : (mixedCheck b1778 || distinguishes numericPairs b1778 || distinguishes (singletonReturnSignature [10,15]) b1778) = true := by
  rw [baseline1778, Bool.true_or]

def b1779 : Bucket := ([2101, 318, 874], [[7, 5, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1779 : b1779.2.all (fun w => decide (numericShortKey w = b1779.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1779 : (mixedCheck b1779 || distinguishes numericPairs b1779) = true := by
  rw [show mixedCheck b1779 = true from (numericMixedCheck_eq b1779).symm.trans (by decide +kernel : numericMixedCheck b1779 = true), Bool.true_or]

private theorem pass1779 : (mixedCheck b1779 || distinguishes numericPairs b1779 || distinguishes (singletonReturnSignature [10,15]) b1779) = true := by
  rw [baseline1779, Bool.true_or]

def b1780 : Bucket := ([2101, 320, 935], [[10, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs1780 : b1780.2.all (fun w => decide (numericShortKey w = b1780.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1780 : (mixedCheck b1780 || distinguishes numericPairs b1780) = true := by
  rw [show mixedCheck b1780 = true from (numericMixedCheck_eq b1780).symm.trans (by decide +kernel : numericMixedCheck b1780 = true), Bool.true_or]

private theorem pass1780 : (mixedCheck b1780 || distinguishes numericPairs b1780 || distinguishes (singletonReturnSignature [10,15]) b1780) = true := by
  rw [baseline1780, Bool.true_or]

def b1781 : Bucket := ([2101, 335, 990], [[10, 10, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1781 : b1781.2.all (fun w => decide (numericShortKey w = b1781.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1781 : (mixedCheck b1781 || distinguishes numericPairs b1781) = true := by
  rw [show mixedCheck b1781 = true from (numericMixedCheck_eq b1781).symm.trans (by decide +kernel : numericMixedCheck b1781 = true), Bool.true_or]

private theorem pass1781 : (mixedCheck b1781 || distinguishes numericPairs b1781 || distinguishes (singletonReturnSignature [10,15]) b1781) = true := by
  rw [baseline1781, Bool.true_or]

def b1782 : Bucket := ([2102, 292, 794], [[5, 4, 4, 4, 4, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs1782 : b1782.2.all (fun w => decide (numericShortKey w = b1782.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1782 : (mixedCheck b1782 || distinguishes numericPairs b1782) = true := by
  rw [show mixedCheck b1782 = true from (numericMixedCheck_eq b1782).symm.trans (by decide +kernel : numericMixedCheck b1782 = true), Bool.true_or]

private theorem pass1782 : (mixedCheck b1782 || distinguishes numericPairs b1782 || distinguishes (singletonReturnSignature [10,15]) b1782) = true := by
  rw [baseline1782, Bool.true_or]

def b1783 : Bucket := ([2106, 289, 792], [[5, 4, 4, 4, 4, 4, 3, 2, 2, 1, 1, 1]])

private theorem hs1783 : b1783.2.all (fun w => decide (numericShortKey w = b1783.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1783 : (mixedCheck b1783 || distinguishes numericPairs b1783) = true := by
  rw [show mixedCheck b1783 = true from (numericMixedCheck_eq b1783).symm.trans (by decide +kernel : numericMixedCheck b1783 = true), Bool.true_or]

private theorem pass1783 : (mixedCheck b1783 || distinguishes numericPairs b1783 || distinguishes (singletonReturnSignature [10,15]) b1783) = true := by
  rw [baseline1783, Bool.true_or]

def b1784 : Bucket := ([2106, 291, 797], [[5, 5, 5, 5, 4, 3, 3, 2, 2, 1]])

private theorem hs1784 : b1784.2.all (fun w => decide (numericShortKey w = b1784.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1784 : (mixedCheck b1784 || distinguishes numericPairs b1784) = true := by
  rw [show mixedCheck b1784 = true from (numericMixedCheck_eq b1784).symm.trans (by decide +kernel : numericMixedCheck b1784 = true), Bool.true_or]

private theorem pass1784 : (mixedCheck b1784 || distinguishes numericPairs b1784 || distinguishes (singletonReturnSignature [10,15]) b1784) = true := by
  rw [baseline1784, Bool.true_or]

def b1785 : Bucket := ([2106, 296, 842], [[5, 5, 3, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs1785 : b1785.2.all (fun w => decide (numericShortKey w = b1785.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1785 : (mixedCheck b1785 || distinguishes numericPairs b1785) = true := by
  rw [show mixedCheck b1785 = true from (numericMixedCheck_eq b1785).symm.trans (by decide +kernel : numericMixedCheck b1785 = true), Bool.true_or]

private theorem pass1785 : (mixedCheck b1785 || distinguishes numericPairs b1785 || distinguishes (singletonReturnSignature [10,15]) b1785) = true := by
  rw [baseline1785, Bool.true_or]

def b1786 : Bucket := ([2106, 314, 940], [[9, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs1786 : b1786.2.all (fun w => decide (numericShortKey w = b1786.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1786 : (mixedCheck b1786 || distinguishes numericPairs b1786) = true := by
  rw [show mixedCheck b1786 = true from (numericMixedCheck_eq b1786).symm.trans (by decide +kernel : numericMixedCheck b1786 = true), Bool.true_or]

private theorem pass1786 : (mixedCheck b1786 || distinguishes numericPairs b1786 || distinguishes (singletonReturnSignature [10,15]) b1786) = true := by
  rw [baseline1786, Bool.true_or]

def b1787 : Bucket := ([2108, 274, 738], [[7, 5, 4, 4, 4, 4, 4, 3]])

private theorem hs1787 : b1787.2.all (fun w => decide (numericShortKey w = b1787.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1787 : (mixedCheck b1787 || distinguishes numericPairs b1787) = true := by
  rw [show mixedCheck b1787 = true from (numericMixedCheck_eq b1787).symm.trans (by decide +kernel : numericMixedCheck b1787 = true), Bool.true_or]

private theorem pass1787 : (mixedCheck b1787 || distinguishes numericPairs b1787 || distinguishes (singletonReturnSignature [10,15]) b1787) = true := by
  rw [baseline1787, Bool.true_or]

def b1788 : Bucket := ([2108, 306, 848], [[6, 6, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs1788 : b1788.2.all (fun w => decide (numericShortKey w = b1788.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1788 : (mixedCheck b1788 || distinguishes numericPairs b1788) = true := by
  rw [show mixedCheck b1788 = true from (numericMixedCheck_eq b1788).symm.trans (by decide +kernel : numericMixedCheck b1788 = true), Bool.true_or]

private theorem pass1788 : (mixedCheck b1788 || distinguishes numericPairs b1788 || distinguishes (singletonReturnSignature [10,15]) b1788) = true := by
  rw [baseline1788, Bool.true_or]

def b1789 : Bucket := ([2108, 343, 1001], [[11, 7, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1789 : b1789.2.all (fun w => decide (numericShortKey w = b1789.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1789 : (mixedCheck b1789 || distinguishes numericPairs b1789) = true := by
  rw [show mixedCheck b1789 = true from (numericMixedCheck_eq b1789).symm.trans (by decide +kernel : numericMixedCheck b1789 = true), Bool.true_or]

private theorem pass1789 : (mixedCheck b1789 || distinguishes numericPairs b1789 || distinguishes (singletonReturnSignature [10,15]) b1789) = true := by
  rw [baseline1789, Bool.true_or]

def b1790 : Bucket := ([2109, 277, 741], [[6, 6, 5, 5, 5, 4, 3, 1]])

private theorem hs1790 : b1790.2.all (fun w => decide (numericShortKey w = b1790.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1790 : (mixedCheck b1790 || distinguishes numericPairs b1790) = true := by
  rw [show mixedCheck b1790 = true from (numericMixedCheck_eq b1790).symm.trans (by decide +kernel : numericMixedCheck b1790 = true), Bool.true_or]

private theorem pass1790 : (mixedCheck b1790 || distinguishes numericPairs b1790 || distinguishes (singletonReturnSignature [10,15]) b1790) = true := by
  rw [baseline1790, Bool.true_or]

def b1791 : Bucket := ([2109, 311, 881], [[6, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1791 : b1791.2.all (fun w => decide (numericShortKey w = b1791.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1791 : (mixedCheck b1791 || distinguishes numericPairs b1791) = true := by
  rw [show mixedCheck b1791 = true from (numericMixedCheck_eq b1791).symm.trans (by decide +kernel : numericMixedCheck b1791 = true), Bool.true_or]

private theorem pass1791 : (mixedCheck b1791 || distinguishes numericPairs b1791 || distinguishes (singletonReturnSignature [10,15]) b1791) = true := by
  rw [baseline1791, Bool.true_or]

def chunk13 : List Bucket := [b1664, b1665, b1666, b1667, b1668, b1669, b1670, b1671, b1672, b1673, b1674, b1675, b1676, b1677, b1678, b1679, b1680, b1681, b1682, b1683, b1684, b1685, b1686, b1687, b1688, b1689, b1690, b1691, b1692, b1693, b1694, b1695, b1696, b1697, b1698, b1699, b1700, b1701, b1702, b1703, b1704, b1705, b1706, b1707, b1708, b1709, b1710, b1711, b1712, b1713, b1714, b1715, b1716, b1717, b1718, b1719, b1720, b1721, b1722, b1723, b1724, b1725, b1726, b1727, b1728, b1729, b1730, b1731, b1732, b1733, b1734, b1735, b1736, b1737, b1738, b1739, b1740, b1741, b1742, b1743, b1744, b1745, b1746, b1747, b1748, b1749, b1750, b1751, b1752, b1753, b1754, b1755, b1756, b1757, b1758, b1759, b1760, b1761, b1762, b1763, b1764, b1765, b1766, b1767, b1768, b1769, b1770, b1771, b1772, b1773, b1774, b1775, b1776, b1777, b1778, b1779, b1780, b1781, b1782, b1783, b1784, b1785, b1786, b1787, b1788, b1789, b1790, b1791]

theorem chunk13_checks : chunk13.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnSignature [10,15]) g) = true := by
  simp only [chunk13, List.all_cons, List.all_nil, Bool.true_and, pass1664, pass1665, pass1666, pass1667, pass1668, pass1669, pass1670, pass1671, pass1672, pass1673, pass1674, pass1675, pass1676, pass1677, pass1678, pass1679, pass1680, pass1681, pass1682, pass1683, pass1684, pass1685, pass1686, pass1687, pass1688, pass1689, pass1690, pass1691, pass1692, pass1693, pass1694, pass1695, pass1696, pass1697, pass1698, pass1699, pass1700, pass1701, pass1702, pass1703, pass1704, pass1705, pass1706, pass1707, pass1708, pass1709, pass1710, pass1711, pass1712, pass1713, pass1714, pass1715, pass1716, pass1717, pass1718, pass1719, pass1720, pass1721, pass1722, pass1723, pass1724, pass1725, pass1726, pass1727, pass1728, pass1729, pass1730, pass1731, pass1732, pass1733, pass1734, pass1735, pass1736, pass1737, pass1738, pass1739, pass1740, pass1741, pass1742, pass1743, pass1744, pass1745, pass1746, pass1747, pass1748, pass1749, pass1750, pass1751, pass1752, pass1753, pass1754, pass1755, pass1756, pass1757, pass1758, pass1759, pass1760, pass1761, pass1762, pass1763, pass1764, pass1765, pass1766, pass1767, pass1768, pass1769, pass1770, pass1771, pass1772, pass1773, pass1774, pass1775, pass1776, pass1777, pass1778, pass1779, pass1780, pass1781, pass1782, pass1783, pass1784, pass1785, pass1786, pass1787, pass1788, pass1789, pass1790, pass1791]

theorem chunk13_keys : chunk13.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk13, List.all_cons, List.all_nil, Bool.true_and, hs1664, hs1665, hs1666, hs1667, hs1668, hs1669, hs1670, hs1671, hs1672, hs1673, hs1674, hs1675, hs1676, hs1677, hs1678, hs1679, hs1680, hs1681, hs1682, hs1683, hs1684, hs1685, hs1686, hs1687, hs1688, hs1689, hs1690, hs1691, hs1692, hs1693, hs1694, hs1695, hs1696, hs1697, hs1698, hs1699, hs1700, hs1701, hs1702, hs1703, hs1704, hs1705, hs1706, hs1707, hs1708, hs1709, hs1710, hs1711, hs1712, hs1713, hs1714, hs1715, hs1716, hs1717, hs1718, hs1719, hs1720, hs1721, hs1722, hs1723, hs1724, hs1725, hs1726, hs1727, hs1728, hs1729, hs1730, hs1731, hs1732, hs1733, hs1734, hs1735, hs1736, hs1737, hs1738, hs1739, hs1740, hs1741, hs1742, hs1743, hs1744, hs1745, hs1746, hs1747, hs1748, hs1749, hs1750, hs1751, hs1752, hs1753, hs1754, hs1755, hs1756, hs1757, hs1758, hs1759, hs1760, hs1761, hs1762, hs1763, hs1764, hs1765, hs1766, hs1767, hs1768, hs1769, hs1770, hs1771, hs1772, hs1773, hs1774, hs1775, hs1776, hs1777, hs1778, hs1779, hs1780, hs1781, hs1782, hs1783, hs1784, hs1785, hs1786, hs1787, hs1788, hs1789, hs1790, hs1791]

end AllDiagrams.NumericCompact35
