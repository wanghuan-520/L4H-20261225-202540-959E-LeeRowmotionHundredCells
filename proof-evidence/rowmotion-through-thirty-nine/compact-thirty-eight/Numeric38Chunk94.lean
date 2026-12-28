import Area38Feature

import ListCornerPeriodComparison

import MemoKey

namespace AllDiagrams.NumericCompact38

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b12032 : Bucket := ([7566, 416, 1765], [[10, 5, 5, 5, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs12032 : b12032.2.all (fun w => decide (numericShortKey w = b12032.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12032 : (mixedCheck b12032 || distinguishes numericPairs b12032) = true := by
  rw [show mixedCheck b12032 = true from (numericMixedCheck_eq b12032).symm.trans (by decide +kernel : numericMixedCheck b12032 = true), Bool.true_or]

private theorem pass12032 : (mixedCheck b12032 || distinguishes numericPairs b12032 || distinguishes area38Feature b12032) = true := by
  rw [baseline12032, Bool.true_or]

def b12033 : Bucket := ([7566, 425, 1821], [[10, 6, 5, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12033 : b12033.2.all (fun w => decide (numericShortKey w = b12033.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12033 : (mixedCheck b12033 || distinguishes numericPairs b12033) = true := by
  rw [show mixedCheck b12033 = true from (numericMixedCheck_eq b12033).symm.trans (by decide +kernel : numericMixedCheck b12033 = true), Bool.true_or]

private theorem pass12033 : (mixedCheck b12033 || distinguishes numericPairs b12033 || distinguishes area38Feature b12033) = true := by
  rw [baseline12033, Bool.true_or]

def b12034 : Bucket := ([7570, 405, 1662], [[9, 7, 7, 4, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs12034 : b12034.2.all (fun w => decide (numericShortKey w = b12034.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12034 : (mixedCheck b12034 || distinguishes numericPairs b12034) = true := by
  rw [show mixedCheck b12034 = true from (numericMixedCheck_eq b12034).symm.trans (by decide +kernel : numericMixedCheck b12034 = true), Bool.true_or]

private theorem pass12034 : (mixedCheck b12034 || distinguishes numericPairs b12034 || distinguishes area38Feature b12034) = true := by
  rw [baseline12034, Bool.true_or]

def b12035 : Bucket := ([7570, 416, 1761], [[9, 5, 4, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12035 : b12035.2.all (fun w => decide (numericShortKey w = b12035.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12035 : (mixedCheck b12035 || distinguishes numericPairs b12035) = true := by
  rw [show mixedCheck b12035 = true from (numericMixedCheck_eq b12035).symm.trans (by decide +kernel : numericMixedCheck b12035 = true), Bool.true_or]

private theorem pass12035 : (mixedCheck b12035 || distinguishes numericPairs b12035 || distinguishes area38Feature b12035) = true := by
  rw [baseline12035, Bool.true_or]

def b12036 : Bucket := ([7572, 411, 1708], [[9, 8, 4, 4, 4, 2, 2, 2, 1, 1, 1]])

private theorem hs12036 : b12036.2.all (fun w => decide (numericShortKey w = b12036.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12036 : (mixedCheck b12036 || distinguishes numericPairs b12036) = true := by
  rw [show mixedCheck b12036 = true from (numericMixedCheck_eq b12036).symm.trans (by decide +kernel : numericMixedCheck b12036 = true), Bool.true_or]

private theorem pass12036 : (mixedCheck b12036 || distinguishes numericPairs b12036 || distinguishes area38Feature b12036) = true := by
  rw [baseline12036, Bool.true_or]

def b12037 : Bucket := ([7573, 425, 1820], [[11, 6, 5, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12037 : b12037.2.all (fun w => decide (numericShortKey w = b12037.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12037 : (mixedCheck b12037 || distinguishes numericPairs b12037) = true := by
  rw [show mixedCheck b12037 = true from (numericMixedCheck_eq b12037).symm.trans (by decide +kernel : numericMixedCheck b12037 = true), Bool.true_or]

private theorem pass12037 : (mixedCheck b12037 || distinguishes numericPairs b12037 || distinguishes area38Feature b12037) = true := by
  rw [baseline12037, Bool.true_or]

def b12038 : Bucket := ([7574, 415, 1741], [[9, 6, 6, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12038 : b12038.2.all (fun w => decide (numericShortKey w = b12038.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12038 : (mixedCheck b12038 || distinguishes numericPairs b12038) = true := by
  rw [show mixedCheck b12038 = true from (numericMixedCheck_eq b12038).symm.trans (by decide +kernel : numericMixedCheck b12038 = true), Bool.true_or]

private theorem pass12038 : (mixedCheck b12038 || distinguishes numericPairs b12038 || distinguishes area38Feature b12038) = true := by
  rw [baseline12038, Bool.true_or]

def b12039 : Bucket := ([7575, 406, 1677], [[10, 6, 4, 4, 4, 3, 2, 2, 2, 1], [10, 9, 6, 5, 2, 2, 1, 1, 1, 1]])

private theorem hs12039 : b12039.2.all (fun w => decide (numericShortKey w = b12039.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12039 : (mixedCheck b12039 || distinguishes numericPairs b12039) = true := by
  rw [show mixedCheck b12039 = true from (numericMixedCheck_eq b12039).symm.trans (by decide +kernel : numericMixedCheck b12039 = true), Bool.true_or]

private theorem pass12039 : (mixedCheck b12039 || distinguishes numericPairs b12039 || distinguishes area38Feature b12039) = true := by
  rw [baseline12039, Bool.true_or]

def b12040 : Bucket := ([7577, 393, 1569], [[8, 7, 5, 4, 4, 3, 3, 2, 1, 1]])

private theorem hs12040 : b12040.2.all (fun w => decide (numericShortKey w = b12040.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12040 : (mixedCheck b12040 || distinguishes numericPairs b12040) = true := by
  rw [show mixedCheck b12040 = true from (numericMixedCheck_eq b12040).symm.trans (by decide +kernel : numericMixedCheck b12040 = true), Bool.true_or]

private theorem pass12040 : (mixedCheck b12040 || distinguishes numericPairs b12040 || distinguishes area38Feature b12040) = true := by
  rw [baseline12040, Bool.true_or]

def b12041 : Bucket := ([7577, 401, 1621], [[9, 6, 5, 4, 3, 3, 2, 2, 2, 2]])

private theorem hs12041 : b12041.2.all (fun w => decide (numericShortKey w = b12041.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12041 : (mixedCheck b12041 || distinguishes numericPairs b12041) = true := by
  rw [show mixedCheck b12041 = true from (numericMixedCheck_eq b12041).symm.trans (by decide +kernel : numericMixedCheck b12041 = true), Bool.true_or]

private theorem pass12041 : (mixedCheck b12041 || distinguishes numericPairs b12041 || distinguishes area38Feature b12041) = true := by
  rw [baseline12041, Bool.true_or]

def b12042 : Bucket := ([7577, 417, 1733], [[9, 8, 5, 3, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs12042 : b12042.2.all (fun w => decide (numericShortKey w = b12042.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12042 : (mixedCheck b12042 || distinguishes numericPairs b12042) = true := by
  rw [show mixedCheck b12042 = true from (numericMixedCheck_eq b12042).symm.trans (by decide +kernel : numericMixedCheck b12042 = true), Bool.true_or]

private theorem pass12042 : (mixedCheck b12042 || distinguishes numericPairs b12042 || distinguishes area38Feature b12042) = true := by
  rw [baseline12042, Bool.true_or]

def b12043 : Bucket := ([7577, 432, 1877], [[12, 7, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12043 : b12043.2.all (fun w => decide (numericShortKey w = b12043.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12043 : (mixedCheck b12043 || distinguishes numericPairs b12043) = true := by
  rw [show mixedCheck b12043 = true from (numericMixedCheck_eq b12043).symm.trans (by decide +kernel : numericMixedCheck b12043 = true), Bool.true_or]

private theorem pass12043 : (mixedCheck b12043 || distinguishes numericPairs b12043 || distinguishes area38Feature b12043) = true := by
  rw [baseline12043, Bool.true_or]

def b12044 : Bucket := ([7578, 406, 1682], [[8, 6, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs12044 : b12044.2.all (fun w => decide (numericShortKey w = b12044.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12044 : (mixedCheck b12044 || distinguishes numericPairs b12044) = true := by
  rw [show mixedCheck b12044 = true from (numericMixedCheck_eq b12044).symm.trans (by decide +kernel : numericMixedCheck b12044 = true), Bool.true_or]

private theorem pass12044 : (mixedCheck b12044 || distinguishes numericPairs b12044 || distinguishes area38Feature b12044) = true := by
  rw [baseline12044, Bool.true_or]

def b12045 : Bucket := ([7578, 414, 1743], [[9, 6, 5, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs12045 : b12045.2.all (fun w => decide (numericShortKey w = b12045.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12045 : (mixedCheck b12045 || distinguishes numericPairs b12045) = true := by
  rw [show mixedCheck b12045 = true from (numericMixedCheck_eq b12045).symm.trans (by decide +kernel : numericMixedCheck b12045 = true), Bool.true_or]

private theorem pass12045 : (mixedCheck b12045 || distinguishes numericPairs b12045 || distinguishes area38Feature b12045) = true := by
  rw [baseline12045, Bool.true_or]

def b12046 : Bucket := ([7579, 418, 1743], [[9, 8, 6, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12046 : b12046.2.all (fun w => decide (numericShortKey w = b12046.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12046 : (mixedCheck b12046 || distinguishes numericPairs b12046) = true := by
  rw [show mixedCheck b12046 = true from (numericMixedCheck_eq b12046).symm.trans (by decide +kernel : numericMixedCheck b12046 = true), Bool.true_or]

private theorem pass12046 : (mixedCheck b12046 || distinguishes numericPairs b12046 || distinguishes area38Feature b12046) = true := by
  rw [baseline12046, Bool.true_or]

def b12047 : Bucket := ([7580, 403, 1646], [[8, 6, 6, 5, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs12047 : b12047.2.all (fun w => decide (numericShortKey w = b12047.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12047 : (mixedCheck b12047 || distinguishes numericPairs b12047) = true := by
  rw [show mixedCheck b12047 = true from (numericMixedCheck_eq b12047).symm.trans (by decide +kernel : numericMixedCheck b12047 = true), Bool.true_or]

private theorem pass12047 : (mixedCheck b12047 || distinguishes numericPairs b12047 || distinguishes area38Feature b12047) = true := by
  rw [baseline12047, Bool.true_or]

def b12048 : Bucket := ([7580, 417, 1740], [[9, 6, 5, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12048 : b12048.2.all (fun w => decide (numericShortKey w = b12048.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12048 : (mixedCheck b12048 || distinguishes numericPairs b12048) = true := by
  rw [show mixedCheck b12048 = true from (numericMixedCheck_eq b12048).symm.trans (by decide +kernel : numericMixedCheck b12048 = true), Bool.true_or]

private theorem pass12048 : (mixedCheck b12048 || distinguishes numericPairs b12048 || distinguishes area38Feature b12048) = true := by
  rw [baseline12048, Bool.true_or]

def b12049 : Bucket := ([7582, 396, 1584], [[8, 7, 5, 4, 4, 3, 2, 2, 2, 1]])

private theorem hs12049 : b12049.2.all (fun w => decide (numericShortKey w = b12049.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12049 : (mixedCheck b12049 || distinguishes numericPairs b12049) = true := by
  rw [show mixedCheck b12049 = true from (numericMixedCheck_eq b12049).symm.trans (by decide +kernel : numericMixedCheck b12049 = true), Bool.true_or]

private theorem pass12049 : (mixedCheck b12049 || distinguishes numericPairs b12049 || distinguishes area38Feature b12049) = true := by
  rw [baseline12049, Bool.true_or]

def b12050 : Bucket := ([7584, 421, 1765], [[9, 7, 6, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12050 : b12050.2.all (fun w => decide (numericShortKey w = b12050.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12050 : (mixedCheck b12050 || distinguishes numericPairs b12050) = true := by
  rw [show mixedCheck b12050 = true from (numericMixedCheck_eq b12050).symm.trans (by decide +kernel : numericMixedCheck b12050 = true), Bool.true_or]

private theorem pass12050 : (mixedCheck b12050 || distinguishes numericPairs b12050 || distinguishes area38Feature b12050) = true := by
  rw [baseline12050, Bool.true_or]

def b12051 : Bucket := ([7585, 398, 1589], [[8, 7, 6, 4, 3, 3, 2, 2, 2, 1]])

private theorem hs12051 : b12051.2.all (fun w => decide (numericShortKey w = b12051.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12051 : (mixedCheck b12051 || distinguishes numericPairs b12051) = true := by
  rw [show mixedCheck b12051 = true from (numericMixedCheck_eq b12051).symm.trans (by decide +kernel : numericMixedCheck b12051 = true), Bool.true_or]

private theorem pass12051 : (mixedCheck b12051 || distinguishes numericPairs b12051 || distinguishes area38Feature b12051) = true := by
  rw [baseline12051, Bool.true_or]

def b12052 : Bucket := ([7585, 409, 1697], [[9, 8, 4, 4, 4, 3, 2, 1, 1, 1, 1]])

private theorem hs12052 : b12052.2.all (fun w => decide (numericShortKey w = b12052.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12052 : (mixedCheck b12052 || distinguishes numericPairs b12052) = true := by
  rw [show mixedCheck b12052 = true from (numericMixedCheck_eq b12052).symm.trans (by decide +kernel : numericMixedCheck b12052 = true), Bool.true_or]

private theorem pass12052 : (mixedCheck b12052 || distinguishes numericPairs b12052 || distinguishes area38Feature b12052) = true := by
  rw [baseline12052, Bool.true_or]

def b12053 : Bucket := ([7585, 422, 1805], [[10, 5, 4, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12053 : b12053.2.all (fun w => decide (numericShortKey w = b12053.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12053 : (mixedCheck b12053 || distinguishes numericPairs b12053) = true := by
  rw [show mixedCheck b12053 = true from (numericMixedCheck_eq b12053).symm.trans (by decide +kernel : numericMixedCheck b12053 = true), Bool.true_or]

private theorem pass12053 : (mixedCheck b12053 || distinguishes numericPairs b12053 || distinguishes area38Feature b12053) = true := by
  rw [baseline12053, Bool.true_or]

def b12054 : Bucket := ([7586, 398, 1608], [[8, 6, 6, 4, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs12054 : b12054.2.all (fun w => decide (numericShortKey w = b12054.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12054 : (mixedCheck b12054 || distinguishes numericPairs b12054) = true := by
  rw [show mixedCheck b12054 = true from (numericMixedCheck_eq b12054).symm.trans (by decide +kernel : numericMixedCheck b12054 = true), Bool.true_or]

private theorem pass12054 : (mixedCheck b12054 || distinguishes numericPairs b12054 || distinguishes area38Feature b12054) = true := by
  rw [baseline12054, Bool.true_or]

def b12055 : Bucket := ([7587, 430, 1867], [[11, 5, 5, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12055 : b12055.2.all (fun w => decide (numericShortKey w = b12055.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12055 : (mixedCheck b12055 || distinguishes numericPairs b12055) = true := by
  rw [show mixedCheck b12055 = true from (numericMixedCheck_eq b12055).symm.trans (by decide +kernel : numericMixedCheck b12055 = true), Bool.true_or]

private theorem pass12055 : (mixedCheck b12055 || distinguishes numericPairs b12055 || distinguishes area38Feature b12055) = true := by
  rw [baseline12055, Bool.true_or]

def b12056 : Bucket := ([7589, 403, 1642], [[8, 8, 5, 4, 4, 3, 2, 1, 1, 1, 1]])

private theorem hs12056 : b12056.2.all (fun w => decide (numericShortKey w = b12056.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12056 : (mixedCheck b12056 || distinguishes numericPairs b12056) = true := by
  rw [show mixedCheck b12056 = true from (numericMixedCheck_eq b12056).symm.trans (by decide +kernel : numericMixedCheck b12056 = true), Bool.true_or]

private theorem pass12056 : (mixedCheck b12056 || distinguishes numericPairs b12056 || distinguishes area38Feature b12056) = true := by
  rw [baseline12056, Bool.true_or]

def b12057 : Bucket := ([7590, 428, 1840], [[10, 6, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12057 : b12057.2.all (fun w => decide (numericShortKey w = b12057.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12057 : (mixedCheck b12057 || distinguishes numericPairs b12057) = true := by
  rw [show mixedCheck b12057 = true from (numericMixedCheck_eq b12057).symm.trans (by decide +kernel : numericMixedCheck b12057 = true), Bool.true_or]

private theorem pass12057 : (mixedCheck b12057 || distinguishes numericPairs b12057 || distinguishes area38Feature b12057) = true := by
  rw [baseline12057, Bool.true_or]

def b12058 : Bucket := ([7595, 407, 1655], [[8, 8, 5, 4, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs12058 : b12058.2.all (fun w => decide (numericShortKey w = b12058.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12058 : (mixedCheck b12058 || distinguishes numericPairs b12058) = true := by
  rw [show mixedCheck b12058 = true from (numericMixedCheck_eq b12058).symm.trans (by decide +kernel : numericMixedCheck b12058 = true), Bool.true_or]

private theorem pass12058 : (mixedCheck b12058 || distinguishes numericPairs b12058 || distinguishes area38Feature b12058) = true := by
  rw [baseline12058, Bool.true_or]

def b12059 : Bucket := ([7595, 407, 1700], [[9, 5, 5, 4, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs12059 : b12059.2.all (fun w => decide (numericShortKey w = b12059.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12059 : (mixedCheck b12059 || distinguishes numericPairs b12059) = true := by
  rw [show mixedCheck b12059 = true from (numericMixedCheck_eq b12059).symm.trans (by decide +kernel : numericMixedCheck b12059 = true), Bool.true_or]

private theorem pass12059 : (mixedCheck b12059 || distinguishes numericPairs b12059 || distinguishes area38Feature b12059) = true := by
  rw [baseline12059, Bool.true_or]

def b12060 : Bucket := ([7595, 417, 1745], [[9, 6, 5, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12060 : b12060.2.all (fun w => decide (numericShortKey w = b12060.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12060 : (mixedCheck b12060 || distinguishes numericPairs b12060) = true := by
  rw [show mixedCheck b12060 = true from (numericMixedCheck_eq b12060).symm.trans (by decide +kernel : numericMixedCheck b12060 = true), Bool.true_or]

private theorem pass12060 : (mixedCheck b12060 || distinguishes numericPairs b12060 || distinguishes area38Feature b12060) = true := by
  rw [baseline12060, Bool.true_or]

def b12061 : Bucket := ([7595, 419, 1776], [[10, 8, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12061 : b12061.2.all (fun w => decide (numericShortKey w = b12061.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12061 : (mixedCheck b12061 || distinguishes numericPairs b12061) = true := by
  rw [show mixedCheck b12061 = true from (numericMixedCheck_eq b12061).symm.trans (by decide +kernel : numericMixedCheck b12061 = true), Bool.true_or]

private theorem pass12061 : (mixedCheck b12061 || distinguishes numericPairs b12061 || distinguishes area38Feature b12061) = true := by
  rw [baseline12061, Bool.true_or]

def b12062 : Bucket := ([7595, 425, 1825], [[10, 5, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12062 : b12062.2.all (fun w => decide (numericShortKey w = b12062.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12062 : (mixedCheck b12062 || distinguishes numericPairs b12062) = true := by
  rw [show mixedCheck b12062 = true from (numericMixedCheck_eq b12062).symm.trans (by decide +kernel : numericMixedCheck b12062 = true), Bool.true_or]

private theorem pass12062 : (mixedCheck b12062 || distinguishes numericPairs b12062 || distinguishes area38Feature b12062) = true := by
  rw [baseline12062, Bool.true_or]

def b12063 : Bucket := ([7600, 409, 1684], [[9, 8, 7, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs12063 : b12063.2.all (fun w => decide (numericShortKey w = b12063.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12063 : (mixedCheck b12063 || distinguishes numericPairs b12063) = true := by
  rw [show mixedCheck b12063 = true from (numericMixedCheck_eq b12063).symm.trans (by decide +kernel : numericMixedCheck b12063 = true), Bool.true_or]

private theorem pass12063 : (mixedCheck b12063 || distinguishes numericPairs b12063 || distinguishes area38Feature b12063) = true := by
  rw [baseline12063, Bool.true_or]

def b12064 : Bucket := ([7601, 423, 1814], [[11, 5, 5, 3, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs12064 : b12064.2.all (fun w => decide (numericShortKey w = b12064.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12064 : (mixedCheck b12064 || distinguishes numericPairs b12064) = true := by
  rw [show mixedCheck b12064 = true from (numericMixedCheck_eq b12064).symm.trans (by decide +kernel : numericMixedCheck b12064 = true), Bool.true_or]

private theorem pass12064 : (mixedCheck b12064 || distinguishes numericPairs b12064 || distinguishes area38Feature b12064) = true := by
  rw [baseline12064, Bool.true_or]

def b12065 : Bucket := ([7602, 417, 1774], [[11, 5, 5, 4, 4, 2, 2, 2, 1, 1, 1], [11, 8, 5, 5, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs12065 : b12065.2.all (fun w => decide (numericShortKey w = b12065.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12065 : (mixedCheck b12065 || distinguishes numericPairs b12065) = true := by
  rw [show mixedCheck b12065 = true from (numericMixedCheck_eq b12065).symm.trans (by decide +kernel : numericMixedCheck b12065 = true), Bool.true_or]

private theorem pass12065 : (mixedCheck b12065 || distinguishes numericPairs b12065 || distinguishes area38Feature b12065) = true := by
  rw [baseline12065, Bool.true_or]

def b12066 : Bucket := ([7603, 423, 1777], [[9, 8, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12066 : b12066.2.all (fun w => decide (numericShortKey w = b12066.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12066 : (mixedCheck b12066 || distinguishes numericPairs b12066) = true := by
  rw [show mixedCheck b12066 = true from (numericMixedCheck_eq b12066).symm.trans (by decide +kernel : numericMixedCheck b12066 = true), Bool.true_or]

private theorem pass12066 : (mixedCheck b12066 || distinguishes numericPairs b12066 || distinguishes area38Feature b12066) = true := by
  rw [baseline12066, Bool.true_or]

def b12067 : Bucket := ([7604, 415, 1738], [[9, 8, 5, 5, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12067 : b12067.2.all (fun w => decide (numericShortKey w = b12067.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12067 : (mixedCheck b12067 || distinguishes numericPairs b12067) = true := by
  rw [show mixedCheck b12067 = true from (numericMixedCheck_eq b12067).symm.trans (by decide +kernel : numericMixedCheck b12067 = true), Bool.true_or]

private theorem pass12067 : (mixedCheck b12067 || distinguishes numericPairs b12067 || distinguishes area38Feature b12067) = true := by
  rw [baseline12067, Bool.true_or]

def b12068 : Bucket := ([7606, 413, 1732], [[9, 6, 5, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12068 : b12068.2.all (fun w => decide (numericShortKey w = b12068.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12068 : (mixedCheck b12068 || distinguishes numericPairs b12068) = true := by
  rw [show mixedCheck b12068 = true from (numericMixedCheck_eq b12068).symm.trans (by decide +kernel : numericMixedCheck b12068 = true), Bool.true_or]

private theorem pass12068 : (mixedCheck b12068 || distinguishes numericPairs b12068 || distinguishes area38Feature b12068) = true := by
  rw [baseline12068, Bool.true_or]

def b12069 : Bucket := ([7606, 417, 1770], [[10, 6, 6, 5, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12069 : b12069.2.all (fun w => decide (numericShortKey w = b12069.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12069 : (mixedCheck b12069 || distinguishes numericPairs b12069) = true := by
  rw [show mixedCheck b12069 = true from (numericMixedCheck_eq b12069).symm.trans (by decide +kernel : numericMixedCheck b12069 = true), Bool.true_or]

private theorem pass12069 : (mixedCheck b12069 || distinguishes numericPairs b12069 || distinguishes area38Feature b12069) = true := by
  rw [baseline12069, Bool.true_or]

def b12070 : Bucket := ([7607, 425, 1826], [[11, 6, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12070 : b12070.2.all (fun w => decide (numericShortKey w = b12070.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12070 : (mixedCheck b12070 || distinguishes numericPairs b12070) = true := by
  rw [show mixedCheck b12070 = true from (numericMixedCheck_eq b12070).symm.trans (by decide +kernel : numericMixedCheck b12070 = true), Bool.true_or]

private theorem pass12070 : (mixedCheck b12070 || distinguishes numericPairs b12070 || distinguishes area38Feature b12070) = true := by
  rw [baseline12070, Bool.true_or]

def b12071 : Bucket := ([7607, 431, 1865], [[12, 6, 6, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12071 : b12071.2.all (fun w => decide (numericShortKey w = b12071.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12071 : (mixedCheck b12071 || distinguishes numericPairs b12071) = true := by
  rw [show mixedCheck b12071 = true from (numericMixedCheck_eq b12071).symm.trans (by decide +kernel : numericMixedCheck b12071 = true), Bool.true_or]

private theorem pass12071 : (mixedCheck b12071 || distinguishes numericPairs b12071 || distinguishes area38Feature b12071) = true := by
  rw [baseline12071, Bool.true_or]

def b12072 : Bucket := ([7608, 419, 1754], [[9, 8, 6, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12072 : b12072.2.all (fun w => decide (numericShortKey w = b12072.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12072 : (mixedCheck b12072 || distinguishes numericPairs b12072) = true := by
  rw [show mixedCheck b12072 = true from (numericMixedCheck_eq b12072).symm.trans (by decide +kernel : numericMixedCheck b12072 = true), Bool.true_or]

private theorem pass12072 : (mixedCheck b12072 || distinguishes numericPairs b12072 || distinguishes area38Feature b12072) = true := by
  rw [baseline12072, Bool.true_or]

def b12073 : Bucket := ([7608, 421, 1785], [[9, 6, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12073 : b12073.2.all (fun w => decide (numericShortKey w = b12073.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12073 : (mixedCheck b12073 || distinguishes numericPairs b12073) = true := by
  rw [show mixedCheck b12073 = true from (numericMixedCheck_eq b12073).symm.trans (by decide +kernel : numericMixedCheck b12073 = true), Bool.true_or]

private theorem pass12073 : (mixedCheck b12073 || distinguishes numericPairs b12073 || distinguishes area38Feature b12073) = true := by
  rw [baseline12073, Bool.true_or]

def b12074 : Bucket := ([7610, 409, 1698], [[9, 7, 4, 4, 4, 2, 2, 2, 2, 1, 1]])

private theorem hs12074 : b12074.2.all (fun w => decide (numericShortKey w = b12074.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12074 : (mixedCheck b12074 || distinguishes numericPairs b12074) = true := by
  rw [show mixedCheck b12074 = true from (numericMixedCheck_eq b12074).symm.trans (by decide +kernel : numericMixedCheck b12074 = true), Bool.true_or]

private theorem pass12074 : (mixedCheck b12074 || distinguishes numericPairs b12074 || distinguishes area38Feature b12074) = true := by
  rw [baseline12074, Bool.true_or]

def b12075 : Bucket := ([7611, 415, 1741], [[9, 8, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12075 : b12075.2.all (fun w => decide (numericShortKey w = b12075.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12075 : (mixedCheck b12075 || distinguishes numericPairs b12075) = true := by
  rw [show mixedCheck b12075 = true from (numericMixedCheck_eq b12075).symm.trans (by decide +kernel : numericMixedCheck b12075 = true), Bool.true_or]

private theorem pass12075 : (mixedCheck b12075 || distinguishes numericPairs b12075 || distinguishes area38Feature b12075) = true := by
  rw [baseline12075, Bool.true_or]

def b12076 : Bucket := ([7611, 416, 1743], [[10, 9, 5, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs12076 : b12076.2.all (fun w => decide (numericShortKey w = b12076.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12076 : (mixedCheck b12076 || distinguishes numericPairs b12076) = true := by
  rw [show mixedCheck b12076 = true from (numericMixedCheck_eq b12076).symm.trans (by decide +kernel : numericMixedCheck b12076 = true), Bool.true_or]

private theorem pass12076 : (mixedCheck b12076 || distinguishes numericPairs b12076 || distinguishes area38Feature b12076) = true := by
  rw [baseline12076, Bool.true_or]

def b12077 : Bucket := ([7611, 421, 1804], [[10, 5, 5, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs12077 : b12077.2.all (fun w => decide (numericShortKey w = b12077.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12077 : (mixedCheck b12077 || distinguishes numericPairs b12077) = true := by
  rw [show mixedCheck b12077 = true from (numericMixedCheck_eq b12077).symm.trans (by decide +kernel : numericMixedCheck b12077 = true), Bool.true_or]

private theorem pass12077 : (mixedCheck b12077 || distinguishes numericPairs b12077 || distinguishes area38Feature b12077) = true := by
  rw [baseline12077, Bool.true_or]

def b12078 : Bucket := ([7611, 434, 1880], [[13, 5, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1], [13, 7, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12078 : b12078.2.all (fun w => decide (numericShortKey w = b12078.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12078 : (mixedCheck b12078 || distinguishes numericPairs b12078) = true := by
  rw [show mixedCheck b12078 = true from (numericMixedCheck_eq b12078).symm.trans (by decide +kernel : numericMixedCheck b12078 = true), Bool.true_or]

private theorem pass12078 : (mixedCheck b12078 || distinguishes numericPairs b12078 || distinguishes area38Feature b12078) = true := by
  rw [baseline12078, Bool.true_or]

def b12079 : Bucket := ([7612, 405, 1666], [[9, 6, 4, 4, 3, 3, 2, 2, 2, 2, 1]])

private theorem hs12079 : b12079.2.all (fun w => decide (numericShortKey w = b12079.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12079 : (mixedCheck b12079 || distinguishes numericPairs b12079) = true := by
  rw [show mixedCheck b12079 = true from (numericMixedCheck_eq b12079).symm.trans (by decide +kernel : numericMixedCheck b12079 = true), Bool.true_or]

private theorem pass12079 : (mixedCheck b12079 || distinguishes numericPairs b12079 || distinguishes area38Feature b12079) = true := by
  rw [baseline12079, Bool.true_or]

def b12080 : Bucket := ([7613, 437, 1895], [[13, 6, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12080 : b12080.2.all (fun w => decide (numericShortKey w = b12080.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12080 : (mixedCheck b12080 || distinguishes numericPairs b12080) = true := by
  rw [show mixedCheck b12080 = true from (numericMixedCheck_eq b12080).symm.trans (by decide +kernel : numericMixedCheck b12080 = true), Bool.true_or]

private theorem pass12080 : (mixedCheck b12080 || distinguishes numericPairs b12080 || distinguishes area38Feature b12080) = true := by
  rw [baseline12080, Bool.true_or]

def b12081 : Bucket := ([7614, 414, 1718], [[8, 7, 6, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12081 : b12081.2.all (fun w => decide (numericShortKey w = b12081.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12081 : (mixedCheck b12081 || distinguishes numericPairs b12081) = true := by
  rw [show mixedCheck b12081 = true from (numericMixedCheck_eq b12081).symm.trans (by decide +kernel : numericMixedCheck b12081 = true), Bool.true_or]

private theorem pass12081 : (mixedCheck b12081 || distinguishes numericPairs b12081 || distinguishes area38Feature b12081) = true := by
  rw [baseline12081, Bool.true_or]

def b12082 : Bucket := ([7615, 425, 1816], [[11, 9, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12082 : b12082.2.all (fun w => decide (numericShortKey w = b12082.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12082 : (mixedCheck b12082 || distinguishes numericPairs b12082) = true := by
  rw [show mixedCheck b12082 = true from (numericMixedCheck_eq b12082).symm.trans (by decide +kernel : numericMixedCheck b12082 = true), Bool.true_or]

private theorem pass12082 : (mixedCheck b12082 || distinguishes numericPairs b12082 || distinguishes area38Feature b12082) = true := by
  rw [baseline12082, Bool.true_or]

def b12083 : Bucket := ([7616, 413, 1745], [[10, 5, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs12083 : b12083.2.all (fun w => decide (numericShortKey w = b12083.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12083 : (mixedCheck b12083 || distinguishes numericPairs b12083) = true := by
  rw [show mixedCheck b12083 = true from (numericMixedCheck_eq b12083).symm.trans (by decide +kernel : numericMixedCheck b12083 = true), Bool.true_or]

private theorem pass12083 : (mixedCheck b12083 || distinguishes numericPairs b12083 || distinguishes area38Feature b12083) = true := by
  rw [baseline12083, Bool.true_or]

def b12084 : Bucket := ([7616, 424, 1785], [[9, 7, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12084 : b12084.2.all (fun w => decide (numericShortKey w = b12084.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12084 : (mixedCheck b12084 || distinguishes numericPairs b12084) = true := by
  rw [show mixedCheck b12084 = true from (numericMixedCheck_eq b12084).symm.trans (by decide +kernel : numericMixedCheck b12084 = true), Bool.true_or]

private theorem pass12084 : (mixedCheck b12084 || distinguishes numericPairs b12084 || distinguishes area38Feature b12084) = true := by
  rw [baseline12084, Bool.true_or]

def b12085 : Bucket := ([7617, 413, 1708], [[9, 8, 5, 4, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs12085 : b12085.2.all (fun w => decide (numericShortKey w = b12085.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12085 : (mixedCheck b12085 || distinguishes numericPairs b12085) = true := by
  rw [show mixedCheck b12085 = true from (numericMixedCheck_eq b12085).symm.trans (by decide +kernel : numericMixedCheck b12085 = true), Bool.true_or]

private theorem pass12085 : (mixedCheck b12085 || distinguishes numericPairs b12085 || distinguishes area38Feature b12085) = true := by
  rw [baseline12085, Bool.true_or]

def b12086 : Bucket := ([7617, 426, 1821], [[12, 5, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1], [12, 9, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12086 : b12086.2.all (fun w => decide (numericShortKey w = b12086.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12086 : (mixedCheck b12086 || distinguishes numericPairs b12086) = true := by
  rw [show mixedCheck b12086 = true from (numericMixedCheck_eq b12086).symm.trans (by decide +kernel : numericMixedCheck b12086 = true), Bool.true_or]

private theorem pass12086 : (mixedCheck b12086 || distinguishes numericPairs b12086 || distinguishes area38Feature b12086) = true := by
  rw [baseline12086, Bool.true_or]

def b12087 : Bucket := ([7619, 428, 1820], [[11, 9, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12087 : b12087.2.all (fun w => decide (numericShortKey w = b12087.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12087 : (mixedCheck b12087 || distinguishes numericPairs b12087) = true := by
  rw [show mixedCheck b12087 = true from (numericMixedCheck_eq b12087).symm.trans (by decide +kernel : numericMixedCheck b12087 = true), Bool.true_or]

private theorem pass12087 : (mixedCheck b12087 || distinguishes numericPairs b12087 || distinguishes area38Feature b12087) = true := by
  rw [baseline12087, Bool.true_or]

def b12088 : Bucket := ([7622, 432, 1856], [[11, 6, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12088 : b12088.2.all (fun w => decide (numericShortKey w = b12088.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12088 : (mixedCheck b12088 || distinguishes numericPairs b12088) = true := by
  rw [show mixedCheck b12088 = true from (numericMixedCheck_eq b12088).symm.trans (by decide +kernel : numericMixedCheck b12088 = true), Bool.true_or]

private theorem pass12088 : (mixedCheck b12088 || distinguishes numericPairs b12088 || distinguishes area38Feature b12088) = true := by
  rw [baseline12088, Bool.true_or]

def b12089 : Bucket := ([7623, 409, 1701], [[9, 6, 4, 3, 3, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs12089 : b12089.2.all (fun w => decide (numericShortKey w = b12089.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12089 : (mixedCheck b12089 || distinguishes numericPairs b12089) = true := by
  rw [show mixedCheck b12089 = true from (numericMixedCheck_eq b12089).symm.trans (by decide +kernel : numericMixedCheck b12089 = true), Bool.true_or]

private theorem pass12089 : (mixedCheck b12089 || distinguishes numericPairs b12089 || distinguishes area38Feature b12089) = true := by
  rw [baseline12089, Bool.true_or]

def b12090 : Bucket := ([7623, 427, 1825], [[10, 6, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12090 : b12090.2.all (fun w => decide (numericShortKey w = b12090.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12090 : (mixedCheck b12090 || distinguishes numericPairs b12090) = true := by
  rw [show mixedCheck b12090 = true from (numericMixedCheck_eq b12090).symm.trans (by decide +kernel : numericMixedCheck b12090 = true), Bool.true_or]

private theorem pass12090 : (mixedCheck b12090 || distinguishes numericPairs b12090 || distinguishes area38Feature b12090) = true := by
  rw [baseline12090, Bool.true_or]

def b12091 : Bucket := ([7623, 433, 1878], [[12, 5, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12091 : b12091.2.all (fun w => decide (numericShortKey w = b12091.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12091 : (mixedCheck b12091 || distinguishes numericPairs b12091) = true := by
  rw [show mixedCheck b12091 = true from (numericMixedCheck_eq b12091).symm.trans (by decide +kernel : numericMixedCheck b12091 = true), Bool.true_or]

private theorem pass12091 : (mixedCheck b12091 || distinguishes numericPairs b12091 || distinguishes area38Feature b12091) = true := by
  rw [baseline12091, Bool.true_or]

def b12092 : Bucket := ([7624, 435, 1895], [[13, 6, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12092 : b12092.2.all (fun w => decide (numericShortKey w = b12092.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12092 : (mixedCheck b12092 || distinguishes numericPairs b12092) = true := by
  rw [show mixedCheck b12092 = true from (numericMixedCheck_eq b12092).symm.trans (by decide +kernel : numericMixedCheck b12092 = true), Bool.true_or]

private theorem pass12092 : (mixedCheck b12092 || distinguishes numericPairs b12092 || distinguishes area38Feature b12092) = true := by
  rw [baseline12092, Bool.true_or]

def b12093 : Bucket := ([7625, 409, 1714], [[10, 5, 5, 4, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs12093 : b12093.2.all (fun w => decide (numericShortKey w = b12093.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12093 : (mixedCheck b12093 || distinguishes numericPairs b12093) = true := by
  rw [show mixedCheck b12093 = true from (numericMixedCheck_eq b12093).symm.trans (by decide +kernel : numericMixedCheck b12093 = true), Bool.true_or]

private theorem pass12093 : (mixedCheck b12093 || distinguishes numericPairs b12093 || distinguishes area38Feature b12093) = true := by
  rw [baseline12093, Bool.true_or]

def b12094 : Bucket := ([7626, 419, 1784], [[10, 6, 4, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs12094 : b12094.2.all (fun w => decide (numericShortKey w = b12094.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12094 : (mixedCheck b12094 || distinguishes numericPairs b12094) = true := by
  rw [show mixedCheck b12094 = true from (numericMixedCheck_eq b12094).symm.trans (by decide +kernel : numericMixedCheck b12094 = true), Bool.true_or]

private theorem pass12094 : (mixedCheck b12094 || distinguishes numericPairs b12094 || distinguishes area38Feature b12094) = true := by
  rw [baseline12094, Bool.true_or]

def b12095 : Bucket := ([7626, 426, 1820], [[10, 6, 6, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12095 : b12095.2.all (fun w => decide (numericShortKey w = b12095.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12095 : (mixedCheck b12095 || distinguishes numericPairs b12095) = true := by
  rw [show mixedCheck b12095 = true from (numericMixedCheck_eq b12095).symm.trans (by decide +kernel : numericMixedCheck b12095 = true), Bool.true_or]

private theorem pass12095 : (mixedCheck b12095 || distinguishes numericPairs b12095 || distinguishes area38Feature b12095) = true := by
  rw [baseline12095, Bool.true_or]

def b12096 : Bucket := ([7627, 431, 1870], [[12, 6, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12096 : b12096.2.all (fun w => decide (numericShortKey w = b12096.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12096 : (mixedCheck b12096 || distinguishes numericPairs b12096) = true := by
  rw [show mixedCheck b12096 = true from (numericMixedCheck_eq b12096).symm.trans (by decide +kernel : numericMixedCheck b12096 = true), Bool.true_or]

private theorem pass12096 : (mixedCheck b12096 || distinguishes numericPairs b12096 || distinguishes area38Feature b12096) = true := by
  rw [baseline12096, Bool.true_or]

def b12097 : Bucket := ([7629, 409, 1692], [[10, 7, 7, 4, 2, 2, 2, 2, 1, 1], [10, 8, 4, 4, 3, 3, 3, 1, 1, 1]])

private theorem hs12097 : b12097.2.all (fun w => decide (numericShortKey w = b12097.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12097 : (mixedCheck b12097 || distinguishes numericPairs b12097) = true := by
  rw [show mixedCheck b12097 = true from (numericMixedCheck_eq b12097).symm.trans (by decide +kernel : numericMixedCheck b12097 = true), Bool.true_or]

private theorem pass12097 : (mixedCheck b12097 || distinguishes numericPairs b12097 || distinguishes area38Feature b12097) = true := by
  rw [baseline12097, Bool.true_or]

def b12098 : Bucket := ([7632, 409, 1682], [[9, 7, 7, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs12098 : b12098.2.all (fun w => decide (numericShortKey w = b12098.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12098 : (mixedCheck b12098 || distinguishes numericPairs b12098) = true := by
  rw [show mixedCheck b12098 = true from (numericMixedCheck_eq b12098).symm.trans (by decide +kernel : numericMixedCheck b12098 = true), Bool.true_or]

private theorem pass12098 : (mixedCheck b12098 || distinguishes numericPairs b12098 || distinguishes area38Feature b12098) = true := by
  rw [baseline12098, Bool.true_or]

def b12099 : Bucket := ([7632, 416, 1744], [[8, 6, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12099 : b12099.2.all (fun w => decide (numericShortKey w = b12099.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12099 : (mixedCheck b12099 || distinguishes numericPairs b12099) = true := by
  rw [show mixedCheck b12099 = true from (numericMixedCheck_eq b12099).symm.trans (by decide +kernel : numericMixedCheck b12099 = true), Bool.true_or]

private theorem pass12099 : (mixedCheck b12099 || distinguishes numericPairs b12099 || distinguishes area38Feature b12099) = true := by
  rw [baseline12099, Bool.true_or]

def b12100 : Bucket := ([7632, 416, 1754], [[11, 5, 4, 4, 3, 3, 2, 2, 2, 1, 1], [11, 9, 6, 4, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12100 : b12100.2.all (fun w => decide (numericShortKey w = b12100.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12100 : (mixedCheck b12100 || distinguishes numericPairs b12100) = true := by
  rw [show mixedCheck b12100 = true from (numericMixedCheck_eq b12100).symm.trans (by decide +kernel : numericMixedCheck b12100 = true), Bool.true_or]

private theorem pass12100 : (mixedCheck b12100 || distinguishes numericPairs b12100 || distinguishes area38Feature b12100) = true := by
  rw [baseline12100, Bool.true_or]

def b12101 : Bucket := ([7633, 412, 1700], [[8, 6, 5, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12101 : b12101.2.all (fun w => decide (numericShortKey w = b12101.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12101 : (mixedCheck b12101 || distinguishes numericPairs b12101) = true := by
  rw [show mixedCheck b12101 = true from (numericMixedCheck_eq b12101).symm.trans (by decide +kernel : numericMixedCheck b12101 = true), Bool.true_or]

private theorem pass12101 : (mixedCheck b12101 || distinguishes numericPairs b12101 || distinguishes area38Feature b12101) = true := by
  rw [baseline12101, Bool.true_or]

def b12102 : Bucket := ([7633, 417, 1747], [[8, 6, 5, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12102 : b12102.2.all (fun w => decide (numericShortKey w = b12102.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12102 : (mixedCheck b12102 || distinguishes numericPairs b12102) = true := by
  rw [show mixedCheck b12102 = true from (numericMixedCheck_eq b12102).symm.trans (by decide +kernel : numericMixedCheck b12102 = true), Bool.true_or]

private theorem pass12102 : (mixedCheck b12102 || distinguishes numericPairs b12102 || distinguishes area38Feature b12102) = true := by
  rw [baseline12102, Bool.true_or]

def b12103 : Bucket := ([7633, 420, 1787], [[11, 5, 4, 3, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs12103 : b12103.2.all (fun w => decide (numericShortKey w = b12103.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12103 : (mixedCheck b12103 || distinguishes numericPairs b12103) = true := by
  rw [show mixedCheck b12103 = true from (numericMixedCheck_eq b12103).symm.trans (by decide +kernel : numericMixedCheck b12103 = true), Bool.true_or]

private theorem pass12103 : (mixedCheck b12103 || distinguishes numericPairs b12103 || distinguishes area38Feature b12103) = true := by
  rw [baseline12103, Bool.true_or]

def b12104 : Bucket := ([7633, 423, 1804], [[9, 7, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12104 : b12104.2.all (fun w => decide (numericShortKey w = b12104.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12104 : (mixedCheck b12104 || distinguishes numericPairs b12104) = true := by
  rw [show mixedCheck b12104 = true from (numericMixedCheck_eq b12104).symm.trans (by decide +kernel : numericMixedCheck b12104 = true), Bool.true_or]

private theorem pass12104 : (mixedCheck b12104 || distinguishes numericPairs b12104 || distinguishes area38Feature b12104) = true := by
  rw [baseline12104, Bool.true_or]

def b12105 : Bucket := ([7637, 421, 1808], [[11, 5, 5, 4, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12105 : b12105.2.all (fun w => decide (numericShortKey w = b12105.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12105 : (mixedCheck b12105 || distinguishes numericPairs b12105) = true := by
  rw [show mixedCheck b12105 = true from (numericMixedCheck_eq b12105).symm.trans (by decide +kernel : numericMixedCheck b12105 = true), Bool.true_or]

private theorem pass12105 : (mixedCheck b12105 || distinguishes numericPairs b12105 || distinguishes area38Feature b12105) = true := by
  rw [baseline12105, Bool.true_or]

def b12106 : Bucket := ([7640, 405, 1673], [[9, 6, 5, 3, 3, 3, 3, 2, 2, 1, 1]])

private theorem hs12106 : b12106.2.all (fun w => decide (numericShortKey w = b12106.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12106 : (mixedCheck b12106 || distinguishes numericPairs b12106) = true := by
  rw [show mixedCheck b12106 = true from (numericMixedCheck_eq b12106).symm.trans (by decide +kernel : numericMixedCheck b12106 = true), Bool.true_or]

private theorem pass12106 : (mixedCheck b12106 || distinguishes numericPairs b12106 || distinguishes area38Feature b12106) = true := by
  rw [baseline12106, Bool.true_or]

def b12107 : Bucket := ([7640, 415, 1762], [[11, 5, 5, 4, 4, 3, 2, 1, 1, 1, 1], [11, 7, 6, 5, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs12107 : b12107.2.all (fun w => decide (numericShortKey w = b12107.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12107 : (mixedCheck b12107 || distinguishes numericPairs b12107) = true := by
  rw [show mixedCheck b12107 = true from (numericMixedCheck_eq b12107).symm.trans (by decide +kernel : numericMixedCheck b12107 = true), Bool.true_or]

private theorem pass12107 : (mixedCheck b12107 || distinguishes numericPairs b12107 || distinguishes area38Feature b12107) = true := by
  rw [baseline12107, Bool.true_or]

def b12108 : Bucket := ([7641, 399, 1607], [[9, 8, 5, 5, 3, 3, 2, 2, 1], [9, 8, 6, 4, 4, 2, 2, 2, 1]])

private theorem hs12108 : b12108.2.all (fun w => decide (numericShortKey w = b12108.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12108 : (mixedCheck b12108 || distinguishes numericPairs b12108) = true := by
  rw [show mixedCheck b12108 = true from (numericMixedCheck_eq b12108).symm.trans (by decide +kernel : numericMixedCheck b12108 = true), Bool.true_or]

private theorem pass12108 : (mixedCheck b12108 || distinguishes numericPairs b12108 || distinguishes area38Feature b12108) = true := by
  rw [baseline12108, Bool.true_or]

def b12109 : Bucket := ([7642, 394, 1576], [[9, 7, 5, 4, 4, 3, 3, 2, 1], [9, 8, 7, 5, 3, 2, 2, 1, 1]])

private theorem hs12109 : b12109.2.all (fun w => decide (numericShortKey w = b12109.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12109 : (mixedCheck b12109 || distinguishes numericPairs b12109) = true := by
  rw [show mixedCheck b12109 = true from (numericMixedCheck_eq b12109).symm.trans (by decide +kernel : numericMixedCheck b12109 = true), Bool.true_or]

private theorem pass12109 : (mixedCheck b12109 || distinguishes numericPairs b12109 || distinguishes area38Feature b12109) = true := by
  rw [baseline12109, Bool.true_or]

def b12110 : Bucket := ([7643, 420, 1760], [[9, 8, 6, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12110 : b12110.2.all (fun w => decide (numericShortKey w = b12110.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12110 : (mixedCheck b12110 || distinguishes numericPairs b12110) = true := by
  rw [show mixedCheck b12110 = true from (numericMixedCheck_eq b12110).symm.trans (by decide +kernel : numericMixedCheck b12110 = true), Bool.true_or]

private theorem pass12110 : (mixedCheck b12110 || distinguishes numericPairs b12110 || distinguishes area38Feature b12110) = true := by
  rw [baseline12110, Bool.true_or]

def b12111 : Bucket := ([7644, 407, 1690], [[8, 6, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12111 : b12111.2.all (fun w => decide (numericShortKey w = b12111.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12111 : (mixedCheck b12111 || distinguishes numericPairs b12111) = true := by
  rw [show mixedCheck b12111 = true from (numericMixedCheck_eq b12111).symm.trans (by decide +kernel : numericMixedCheck b12111 = true), Bool.true_or]

private theorem pass12111 : (mixedCheck b12111 || distinguishes numericPairs b12111 || distinguishes area38Feature b12111) = true := by
  rw [baseline12111, Bool.true_or]

def b12112 : Bucket := ([7644, 408, 1701], [[9, 6, 4, 3, 3, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs12112 : b12112.2.all (fun w => decide (numericShortKey w = b12112.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12112 : (mixedCheck b12112 || distinguishes numericPairs b12112) = true := by
  rw [show mixedCheck b12112 = true from (numericMixedCheck_eq b12112).symm.trans (by decide +kernel : numericMixedCheck b12112 = true), Bool.true_or]

private theorem pass12112 : (mixedCheck b12112 || distinguishes numericPairs b12112 || distinguishes area38Feature b12112) = true := by
  rw [baseline12112, Bool.true_or]

def b12113 : Bucket := ([7644, 423, 1797], [[9, 6, 5, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12113 : b12113.2.all (fun w => decide (numericShortKey w = b12113.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12113 : (mixedCheck b12113 || distinguishes numericPairs b12113) = true := by
  rw [show mixedCheck b12113 = true from (numericMixedCheck_eq b12113).symm.trans (by decide +kernel : numericMixedCheck b12113 = true), Bool.true_or]

private theorem pass12113 : (mixedCheck b12113 || distinguishes numericPairs b12113 || distinguishes area38Feature b12113) = true := by
  rw [baseline12113, Bool.true_or]

def b12114 : Bucket := ([7645, 398, 1613], [[9, 8, 7, 5, 3, 2, 1, 1, 1, 1]])

private theorem hs12114 : b12114.2.all (fun w => decide (numericShortKey w = b12114.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12114 : (mixedCheck b12114 || distinguishes numericPairs b12114) = true := by
  rw [show mixedCheck b12114 = true from (numericMixedCheck_eq b12114).symm.trans (by decide +kernel : numericMixedCheck b12114 = true), Bool.true_or]

private theorem pass12114 : (mixedCheck b12114 || distinguishes numericPairs b12114 || distinguishes area38Feature b12114) = true := by
  rw [baseline12114, Bool.true_or]

def b12115 : Bucket := ([7649, 403, 1636], [[8, 7, 5, 5, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs12115 : b12115.2.all (fun w => decide (numericShortKey w = b12115.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12115 : (mixedCheck b12115 || distinguishes numericPairs b12115) = true := by
  rw [show mixedCheck b12115 = true from (numericMixedCheck_eq b12115).symm.trans (by decide +kernel : numericMixedCheck b12115 = true), Bool.true_or]

private theorem pass12115 : (mixedCheck b12115 || distinguishes numericPairs b12115 || distinguishes area38Feature b12115) = true := by
  rw [baseline12115, Bool.true_or]

def b12116 : Bucket := ([7649, 413, 1716], [[9, 7, 4, 3, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs12116 : b12116.2.all (fun w => decide (numericShortKey w = b12116.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12116 : (mixedCheck b12116 || distinguishes numericPairs b12116) = true := by
  rw [show mixedCheck b12116 = true from (numericMixedCheck_eq b12116).symm.trans (by decide +kernel : numericMixedCheck b12116 = true), Bool.true_or]

private theorem pass12116 : (mixedCheck b12116 || distinguishes numericPairs b12116 || distinguishes area38Feature b12116) = true := by
  rw [baseline12116, Bool.true_or]

def b12117 : Bucket := ([7649, 427, 1826], [[11, 8, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12117 : b12117.2.all (fun w => decide (numericShortKey w = b12117.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12117 : (mixedCheck b12117 || distinguishes numericPairs b12117) = true := by
  rw [show mixedCheck b12117 = true from (numericMixedCheck_eq b12117).symm.trans (by decide +kernel : numericMixedCheck b12117 = true), Bool.true_or]

private theorem pass12117 : (mixedCheck b12117 || distinguishes numericPairs b12117 || distinguishes area38Feature b12117) = true := by
  rw [baseline12117, Bool.true_or]

def b12118 : Bucket := ([7651, 405, 1664], [[8, 6, 6, 4, 4, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs12118 : b12118.2.all (fun w => decide (numericShortKey w = b12118.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12118 : (mixedCheck b12118 || distinguishes numericPairs b12118) = true := by
  rw [show mixedCheck b12118 = true from (numericMixedCheck_eq b12118).symm.trans (by decide +kernel : numericMixedCheck b12118 = true), Bool.true_or]

private theorem pass12118 : (mixedCheck b12118 || distinguishes numericPairs b12118 || distinguishes area38Feature b12118) = true := by
  rw [baseline12118, Bool.true_or]

def b12119 : Bucket := ([7651, 410, 1710], [[10, 6, 4, 3, 3, 3, 3, 2, 2, 1, 1]])

private theorem hs12119 : b12119.2.all (fun w => decide (numericShortKey w = b12119.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12119 : (mixedCheck b12119 || distinguishes numericPairs b12119) = true := by
  rw [show mixedCheck b12119 = true from (numericMixedCheck_eq b12119).symm.trans (by decide +kernel : numericMixedCheck b12119 = true), Bool.true_or]

private theorem pass12119 : (mixedCheck b12119 || distinguishes numericPairs b12119 || distinguishes area38Feature b12119) = true := by
  rw [baseline12119, Bool.true_or]

def b12120 : Bucket := ([7651, 420, 1780], [[9, 6, 5, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12120 : b12120.2.all (fun w => decide (numericShortKey w = b12120.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12120 : (mixedCheck b12120 || distinguishes numericPairs b12120) = true := by
  rw [show mixedCheck b12120 = true from (numericMixedCheck_eq b12120).symm.trans (by decide +kernel : numericMixedCheck b12120 = true), Bool.true_or]

private theorem pass12120 : (mixedCheck b12120 || distinguishes numericPairs b12120 || distinguishes area38Feature b12120) = true := by
  rw [baseline12120, Bool.true_or]

def b12121 : Bucket := ([7652, 399, 1628], [[9, 6, 6, 5, 4, 2, 2, 2, 1, 1]])

private theorem hs12121 : b12121.2.all (fun w => decide (numericShortKey w = b12121.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12121 : (mixedCheck b12121 || distinguishes numericPairs b12121) = true := by
  rw [show mixedCheck b12121 = true from (numericMixedCheck_eq b12121).symm.trans (by decide +kernel : numericMixedCheck b12121 = true), Bool.true_or]

private theorem pass12121 : (mixedCheck b12121 || distinguishes numericPairs b12121 || distinguishes area38Feature b12121) = true := by
  rw [baseline12121, Bool.true_or]

def b12122 : Bucket := ([7652, 418, 1768], [[9, 6, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12122 : b12122.2.all (fun w => decide (numericShortKey w = b12122.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12122 : (mixedCheck b12122 || distinguishes numericPairs b12122) = true := by
  rw [show mixedCheck b12122 = true from (numericMixedCheck_eq b12122).symm.trans (by decide +kernel : numericMixedCheck b12122 = true), Bool.true_or]

private theorem pass12122 : (mixedCheck b12122 || distinguishes numericPairs b12122 || distinguishes area38Feature b12122) = true := by
  rw [baseline12122, Bool.true_or]

def b12123 : Bucket := ([7653, 413, 1741], [[9, 6, 4, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs12123 : b12123.2.all (fun w => decide (numericShortKey w = b12123.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12123 : (mixedCheck b12123 || distinguishes numericPairs b12123) = true := by
  rw [show mixedCheck b12123 = true from (numericMixedCheck_eq b12123).symm.trans (by decide +kernel : numericMixedCheck b12123 = true), Bool.true_or]

private theorem pass12123 : (mixedCheck b12123 || distinguishes numericPairs b12123 || distinguishes area38Feature b12123) = true := by
  rw [baseline12123, Bool.true_or]

def b12124 : Bucket := ([7655, 402, 1661], [[9, 6, 4, 4, 4, 3, 3, 2, 1, 1, 1]])

private theorem hs12124 : b12124.2.all (fun w => decide (numericShortKey w = b12124.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12124 : (mixedCheck b12124 || distinguishes numericPairs b12124) = true := by
  rw [show mixedCheck b12124 = true from (numericMixedCheck_eq b12124).symm.trans (by decide +kernel : numericMixedCheck b12124 = true), Bool.true_or]

private theorem pass12124 : (mixedCheck b12124 || distinguishes numericPairs b12124 || distinguishes area38Feature b12124) = true := by
  rw [baseline12124, Bool.true_or]

def b12125 : Bucket := ([7655, 405, 1652], [[9, 9, 5, 4, 4, 2, 2, 1, 1, 1]])

private theorem hs12125 : b12125.2.all (fun w => decide (numericShortKey w = b12125.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12125 : (mixedCheck b12125 || distinguishes numericPairs b12125) = true := by
  rw [show mixedCheck b12125 = true from (numericMixedCheck_eq b12125).symm.trans (by decide +kernel : numericMixedCheck b12125 = true), Bool.true_or]

private theorem pass12125 : (mixedCheck b12125 || distinguishes numericPairs b12125 || distinguishes area38Feature b12125) = true := by
  rw [baseline12125, Bool.true_or]

def b12126 : Bucket := ([7657, 422, 1809], [[10, 5, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12126 : b12126.2.all (fun w => decide (numericShortKey w = b12126.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12126 : (mixedCheck b12126 || distinguishes numericPairs b12126) = true := by
  rw [show mixedCheck b12126 = true from (numericMixedCheck_eq b12126).symm.trans (by decide +kernel : numericMixedCheck b12126 = true), Bool.true_or]

private theorem pass12126 : (mixedCheck b12126 || distinguishes numericPairs b12126 || distinguishes area38Feature b12126) = true := by
  rw [baseline12126, Bool.true_or]

def b12127 : Bucket := ([7659, 399, 1610], [[8, 6, 5, 4, 3, 3, 2, 2, 2, 2, 1]])

private theorem hs12127 : b12127.2.all (fun w => decide (numericShortKey w = b12127.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12127 : (mixedCheck b12127 || distinguishes numericPairs b12127) = true := by
  rw [show mixedCheck b12127 = true from (numericMixedCheck_eq b12127).symm.trans (by decide +kernel : numericMixedCheck b12127 = true), Bool.true_or]

private theorem pass12127 : (mixedCheck b12127 || distinguishes numericPairs b12127 || distinguishes area38Feature b12127) = true := by
  rw [baseline12127, Bool.true_or]

def b12128 : Bucket := ([7659, 420, 1770], [[9, 8, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12128 : b12128.2.all (fun w => decide (numericShortKey w = b12128.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12128 : (mixedCheck b12128 || distinguishes numericPairs b12128) = true := by
  rw [show mixedCheck b12128 = true from (numericMixedCheck_eq b12128).symm.trans (by decide +kernel : numericMixedCheck b12128 = true), Bool.true_or]

private theorem pass12128 : (mixedCheck b12128 || distinguishes numericPairs b12128 || distinguishes area38Feature b12128) = true := by
  rw [baseline12128, Bool.true_or]

def b12129 : Bucket := ([7660, 406, 1677], [[9, 8, 5, 5, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs12129 : b12129.2.all (fun w => decide (numericShortKey w = b12129.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12129 : (mixedCheck b12129 || distinguishes numericPairs b12129) = true := by
  rw [show mixedCheck b12129 = true from (numericMixedCheck_eq b12129).symm.trans (by decide +kernel : numericMixedCheck b12129 = true), Bool.true_or]

private theorem pass12129 : (mixedCheck b12129 || distinguishes numericPairs b12129 || distinguishes area38Feature b12129) = true := by
  rw [baseline12129, Bool.true_or]

def b12130 : Bucket := ([7661, 409, 1697], [[9, 8, 6, 5, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs12130 : b12130.2.all (fun w => decide (numericShortKey w = b12130.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12130 : (mixedCheck b12130 || distinguishes numericPairs b12130) = true := by
  rw [show mixedCheck b12130 = true from (numericMixedCheck_eq b12130).symm.trans (by decide +kernel : numericMixedCheck b12130 = true), Bool.true_or]

private theorem pass12130 : (mixedCheck b12130 || distinguishes numericPairs b12130 || distinguishes area38Feature b12130) = true := by
  rw [baseline12130, Bool.true_or]

def b12131 : Bucket := ([7661, 424, 1786], [[10, 9, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12131 : b12131.2.all (fun w => decide (numericShortKey w = b12131.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12131 : (mixedCheck b12131 || distinguishes numericPairs b12131) = true := by
  rw [show mixedCheck b12131 = true from (numericMixedCheck_eq b12131).symm.trans (by decide +kernel : numericMixedCheck b12131 = true), Bool.true_or]

private theorem pass12131 : (mixedCheck b12131 || distinguishes numericPairs b12131 || distinguishes area38Feature b12131) = true := by
  rw [baseline12131, Bool.true_or]

def b12132 : Bucket := ([7662, 422, 1775], [[9, 7, 6, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12132 : b12132.2.all (fun w => decide (numericShortKey w = b12132.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12132 : (mixedCheck b12132 || distinguishes numericPairs b12132) = true := by
  rw [show mixedCheck b12132 = true from (numericMixedCheck_eq b12132).symm.trans (by decide +kernel : numericMixedCheck b12132 = true), Bool.true_or]

private theorem pass12132 : (mixedCheck b12132 || distinguishes numericPairs b12132 || distinguishes area38Feature b12132) = true := by
  rw [baseline12132, Bool.true_or]

def b12133 : Bucket := ([7663, 396, 1583], [[9, 7, 6, 4, 3, 3, 3, 2, 1], [9, 8, 7, 4, 3, 3, 2, 1, 1]])

private theorem hs12133 : b12133.2.all (fun w => decide (numericShortKey w = b12133.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12133 : (mixedCheck b12133 || distinguishes numericPairs b12133) = true := by
  rw [show mixedCheck b12133 = true from (numericMixedCheck_eq b12133).symm.trans (by decide +kernel : numericMixedCheck b12133 = true), Bool.true_or]

private theorem pass12133 : (mixedCheck b12133 || distinguishes numericPairs b12133 || distinguishes area38Feature b12133) = true := by
  rw [baseline12133, Bool.true_or]

def b12134 : Bucket := ([7666, 401, 1639], [[9, 8, 6, 4, 4, 3, 1, 1, 1, 1]])

private theorem hs12134 : b12134.2.all (fun w => decide (numericShortKey w = b12134.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12134 : (mixedCheck b12134 || distinguishes numericPairs b12134) = true := by
  rw [show mixedCheck b12134 = true from (numericMixedCheck_eq b12134).symm.trans (by decide +kernel : numericMixedCheck b12134 = true), Bool.true_or]

private theorem pass12134 : (mixedCheck b12134 || distinguishes numericPairs b12134 || distinguishes area38Feature b12134) = true := by
  rw [baseline12134, Bool.true_or]

def b12135 : Bucket := ([7666, 432, 1864], [[11, 6, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12135 : b12135.2.all (fun w => decide (numericShortKey w = b12135.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12135 : (mixedCheck b12135 || distinguishes numericPairs b12135) = true := by
  rw [show mixedCheck b12135 = true from (numericMixedCheck_eq b12135).symm.trans (by decide +kernel : numericMixedCheck b12135 = true), Bool.true_or]

private theorem pass12135 : (mixedCheck b12135 || distinguishes numericPairs b12135 || distinguishes area38Feature b12135) = true := by
  rw [baseline12135, Bool.true_or]

def b12136 : Bucket := ([7668, 418, 1768], [[10, 8, 6, 4, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12136 : b12136.2.all (fun w => decide (numericShortKey w = b12136.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12136 : (mixedCheck b12136 || distinguishes numericPairs b12136) = true := by
  rw [show mixedCheck b12136 = true from (numericMixedCheck_eq b12136).symm.trans (by decide +kernel : numericMixedCheck b12136 = true), Bool.true_or]

private theorem pass12136 : (mixedCheck b12136 || distinguishes numericPairs b12136 || distinguishes area38Feature b12136) = true := by
  rw [baseline12136, Bool.true_or]

def b12137 : Bucket := ([7668, 421, 1788], [[11, 7, 7, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12137 : b12137.2.all (fun w => decide (numericShortKey w = b12137.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12137 : (mixedCheck b12137 || distinguishes numericPairs b12137) = true := by
  rw [show mixedCheck b12137 = true from (numericMixedCheck_eq b12137).symm.trans (by decide +kernel : numericMixedCheck b12137 = true), Bool.true_or]

private theorem pass12137 : (mixedCheck b12137 || distinguishes numericPairs b12137 || distinguishes area38Feature b12137) = true := by
  rw [baseline12137, Bool.true_or]

def b12138 : Bucket := ([7669, 417, 1741], [[9, 8, 6, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs12138 : b12138.2.all (fun w => decide (numericShortKey w = b12138.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12138 : (mixedCheck b12138 || distinguishes numericPairs b12138) = true := by
  rw [show mixedCheck b12138 = true from (numericMixedCheck_eq b12138).symm.trans (by decide +kernel : numericMixedCheck b12138 = true), Bool.true_or]

private theorem pass12138 : (mixedCheck b12138 || distinguishes numericPairs b12138 || distinguishes area38Feature b12138) = true := by
  rw [baseline12138, Bool.true_or]

def b12139 : Bucket := ([7669, 419, 1759], [[10, 9, 6, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12139 : b12139.2.all (fun w => decide (numericShortKey w = b12139.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12139 : (mixedCheck b12139 || distinguishes numericPairs b12139) = true := by
  rw [show mixedCheck b12139 = true from (numericMixedCheck_eq b12139).symm.trans (by decide +kernel : numericMixedCheck b12139 = true), Bool.true_or]

private theorem pass12139 : (mixedCheck b12139 || distinguishes numericPairs b12139 || distinguishes area38Feature b12139) = true := by
  rw [baseline12139, Bool.true_or]

def b12140 : Bucket := ([7670, 405, 1655], [[9, 9, 5, 5, 3, 2, 2, 1, 1, 1]])

private theorem hs12140 : b12140.2.all (fun w => decide (numericShortKey w = b12140.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12140 : (mixedCheck b12140 || distinguishes numericPairs b12140) = true := by
  rw [show mixedCheck b12140 = true from (numericMixedCheck_eq b12140).symm.trans (by decide +kernel : numericMixedCheck b12140 = true), Bool.true_or]

private theorem pass12140 : (mixedCheck b12140 || distinguishes numericPairs b12140 || distinguishes area38Feature b12140) = true := by
  rw [baseline12140, Bool.true_or]

def b12141 : Bucket := ([7671, 417, 1742], [[10, 9, 4, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs12141 : b12141.2.all (fun w => decide (numericShortKey w = b12141.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12141 : (mixedCheck b12141 || distinguishes numericPairs b12141) = true := by
  rw [show mixedCheck b12141 = true from (numericMixedCheck_eq b12141).symm.trans (by decide +kernel : numericMixedCheck b12141 = true), Bool.true_or]

private theorem pass12141 : (mixedCheck b12141 || distinguishes numericPairs b12141 || distinguishes area38Feature b12141) = true := by
  rw [baseline12141, Bool.true_or]

def b12142 : Bucket := ([7673, 414, 1758], [[10, 5, 5, 4, 4, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs12142 : b12142.2.all (fun w => decide (numericShortKey w = b12142.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12142 : (mixedCheck b12142 || distinguishes numericPairs b12142) = true := by
  rw [show mixedCheck b12142 = true from (numericMixedCheck_eq b12142).symm.trans (by decide +kernel : numericMixedCheck b12142 = true), Bool.true_or]

private theorem pass12142 : (mixedCheck b12142 || distinguishes numericPairs b12142 || distinguishes area38Feature b12142) = true := by
  rw [baseline12142, Bool.true_or]

def b12143 : Bucket := ([7675, 407, 1683], [[8, 6, 5, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs12143 : b12143.2.all (fun w => decide (numericShortKey w = b12143.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12143 : (mixedCheck b12143 || distinguishes numericPairs b12143) = true := by
  rw [show mixedCheck b12143 = true from (numericMixedCheck_eq b12143).symm.trans (by decide +kernel : numericMixedCheck b12143 = true), Bool.true_or]

private theorem pass12143 : (mixedCheck b12143 || distinguishes numericPairs b12143 || distinguishes area38Feature b12143) = true := by
  rw [baseline12143, Bool.true_or]

def b12144 : Bucket := ([7675, 409, 1697], [[9, 7, 6, 5, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs12144 : b12144.2.all (fun w => decide (numericShortKey w = b12144.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12144 : (mixedCheck b12144 || distinguishes numericPairs b12144) = true := by
  rw [show mixedCheck b12144 = true from (numericMixedCheck_eq b12144).symm.trans (by decide +kernel : numericMixedCheck b12144 = true), Bool.true_or]

private theorem pass12144 : (mixedCheck b12144 || distinguishes numericPairs b12144 || distinguishes area38Feature b12144) = true := by
  rw [baseline12144, Bool.true_or]

def b12145 : Bucket := ([7676, 423, 1793], [[9, 6, 5, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12145 : b12145.2.all (fun w => decide (numericShortKey w = b12145.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12145 : (mixedCheck b12145 || distinguishes numericPairs b12145) = true := by
  rw [show mixedCheck b12145 = true from (numericMixedCheck_eq b12145).symm.trans (by decide +kernel : numericMixedCheck b12145 = true), Bool.true_or]

private theorem pass12145 : (mixedCheck b12145 || distinguishes numericPairs b12145 || distinguishes area38Feature b12145) = true := by
  rw [baseline12145, Bool.true_or]

def b12146 : Bucket := ([7678, 418, 1767], [[9, 6, 6, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12146 : b12146.2.all (fun w => decide (numericShortKey w = b12146.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12146 : (mixedCheck b12146 || distinguishes numericPairs b12146) = true := by
  rw [show mixedCheck b12146 = true from (numericMixedCheck_eq b12146).symm.trans (by decide +kernel : numericMixedCheck b12146 = true), Bool.true_or]

private theorem pass12146 : (mixedCheck b12146 || distinguishes numericPairs b12146 || distinguishes area38Feature b12146) = true := by
  rw [baseline12146, Bool.true_or]

def b12147 : Bucket := ([7679, 418, 1782], [[10, 5, 4, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs12147 : b12147.2.all (fun w => decide (numericShortKey w = b12147.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12147 : (mixedCheck b12147 || distinguishes numericPairs b12147) = true := by
  rw [show mixedCheck b12147 = true from (numericMixedCheck_eq b12147).symm.trans (by decide +kernel : numericMixedCheck b12147 = true), Bool.true_or]

private theorem pass12147 : (mixedCheck b12147 || distinguishes numericPairs b12147 || distinguishes area38Feature b12147) = true := by
  rw [baseline12147, Bool.true_or]

def b12148 : Bucket := ([7679, 432, 1886], [[12, 5, 5, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12148 : b12148.2.all (fun w => decide (numericShortKey w = b12148.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12148 : (mixedCheck b12148 || distinguishes numericPairs b12148) = true := by
  rw [show mixedCheck b12148 = true from (numericMixedCheck_eq b12148).symm.trans (by decide +kernel : numericMixedCheck b12148 = true), Bool.true_or]

private theorem pass12148 : (mixedCheck b12148 || distinguishes numericPairs b12148 || distinguishes area38Feature b12148) = true := by
  rw [baseline12148, Bool.true_or]

def b12149 : Bucket := ([7680, 421, 1780], [[10, 9, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12149 : b12149.2.all (fun w => decide (numericShortKey w = b12149.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12149 : (mixedCheck b12149 || distinguishes numericPairs b12149) = true := by
  rw [show mixedCheck b12149 = true from (numericMixedCheck_eq b12149).symm.trans (by decide +kernel : numericMixedCheck b12149 = true), Bool.true_or]

private theorem pass12149 : (mixedCheck b12149 || distinguishes numericPairs b12149 || distinguishes area38Feature b12149) = true := by
  rw [baseline12149, Bool.true_or]

def b12150 : Bucket := ([7681, 403, 1653], [[8, 6, 5, 5, 4, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs12150 : b12150.2.all (fun w => decide (numericShortKey w = b12150.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12150 : (mixedCheck b12150 || distinguishes numericPairs b12150) = true := by
  rw [show mixedCheck b12150 = true from (numericMixedCheck_eq b12150).symm.trans (by decide +kernel : numericMixedCheck b12150 = true), Bool.true_or]

private theorem pass12150 : (mixedCheck b12150 || distinguishes numericPairs b12150 || distinguishes area38Feature b12150) = true := by
  rw [baseline12150, Bool.true_or]

def b12151 : Bucket := ([7681, 422, 1811], [[10, 5, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12151 : b12151.2.all (fun w => decide (numericShortKey w = b12151.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12151 : (mixedCheck b12151 || distinguishes numericPairs b12151) = true := by
  rw [show mixedCheck b12151 = true from (numericMixedCheck_eq b12151).symm.trans (by decide +kernel : numericMixedCheck b12151 = true), Bool.true_or]

private theorem pass12151 : (mixedCheck b12151 || distinguishes numericPairs b12151 || distinguishes area38Feature b12151) = true := by
  rw [baseline12151, Bool.true_or]

def b12152 : Bucket := ([7681, 425, 1836], [[10, 5, 5, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12152 : b12152.2.all (fun w => decide (numericShortKey w = b12152.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12152 : (mixedCheck b12152 || distinguishes numericPairs b12152) = true := by
  rw [show mixedCheck b12152 = true from (numericMixedCheck_eq b12152).symm.trans (by decide +kernel : numericMixedCheck b12152 = true), Bool.true_or]

private theorem pass12152 : (mixedCheck b12152 || distinguishes numericPairs b12152 || distinguishes area38Feature b12152) = true := by
  rw [baseline12152, Bool.true_or]

def b12153 : Bucket := ([7685, 413, 1724], [[8, 7, 4, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs12153 : b12153.2.all (fun w => decide (numericShortKey w = b12153.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12153 : (mixedCheck b12153 || distinguishes numericPairs b12153) = true := by
  rw [show mixedCheck b12153 = true from (numericMixedCheck_eq b12153).symm.trans (by decide +kernel : numericMixedCheck b12153 = true), Bool.true_or]

private theorem pass12153 : (mixedCheck b12153 || distinguishes numericPairs b12153 || distinguishes area38Feature b12153) = true := by
  rw [baseline12153, Bool.true_or]

def b12154 : Bucket := ([7685, 433, 1862], [[11, 7, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12154 : b12154.2.all (fun w => decide (numericShortKey w = b12154.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12154 : (mixedCheck b12154 || distinguishes numericPairs b12154) = true := by
  rw [show mixedCheck b12154 = true from (numericMixedCheck_eq b12154).symm.trans (by decide +kernel : numericMixedCheck b12154 = true), Bool.true_or]

private theorem pass12154 : (mixedCheck b12154 || distinguishes numericPairs b12154 || distinguishes area38Feature b12154) = true := by
  rw [baseline12154, Bool.true_or]

def b12155 : Bucket := ([7687, 411, 1700], [[9, 7, 6, 4, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs12155 : b12155.2.all (fun w => decide (numericShortKey w = b12155.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12155 : (mixedCheck b12155 || distinguishes numericPairs b12155) = true := by
  rw [show mixedCheck b12155 = true from (numericMixedCheck_eq b12155).symm.trans (by decide +kernel : numericMixedCheck b12155 = true), Bool.true_or]

private theorem pass12155 : (mixedCheck b12155 || distinguishes numericPairs b12155 || distinguishes area38Feature b12155) = true := by
  rw [baseline12155, Bool.true_or]

def b12156 : Bucket := ([7687, 422, 1803], [[10, 7, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12156 : b12156.2.all (fun w => decide (numericShortKey w = b12156.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12156 : (mixedCheck b12156 || distinguishes numericPairs b12156) = true := by
  rw [show mixedCheck b12156 = true from (numericMixedCheck_eq b12156).symm.trans (by decide +kernel : numericMixedCheck b12156 = true), Bool.true_or]

private theorem pass12156 : (mixedCheck b12156 || distinguishes numericPairs b12156 || distinguishes area38Feature b12156) = true := by
  rw [baseline12156, Bool.true_or]

def b12157 : Bucket := ([7688, 403, 1651], [[9, 7, 7, 5, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs12157 : b12157.2.all (fun w => decide (numericShortKey w = b12157.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12157 : (mixedCheck b12157 || distinguishes numericPairs b12157) = true := by
  rw [show mixedCheck b12157 = true from (numericMixedCheck_eq b12157).symm.trans (by decide +kernel : numericMixedCheck b12157 = true), Bool.true_or]

private theorem pass12157 : (mixedCheck b12157 || distinguishes numericPairs b12157 || distinguishes area38Feature b12157) = true := by
  rw [baseline12157, Bool.true_or]

def b12158 : Bucket := ([7688, 403, 1652], [[8, 6, 6, 4, 4, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs12158 : b12158.2.all (fun w => decide (numericShortKey w = b12158.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12158 : (mixedCheck b12158 || distinguishes numericPairs b12158) = true := by
  rw [show mixedCheck b12158 = true from (numericMixedCheck_eq b12158).symm.trans (by decide +kernel : numericMixedCheck b12158 = true), Bool.true_or]

private theorem pass12158 : (mixedCheck b12158 || distinguishes numericPairs b12158 || distinguishes area38Feature b12158) = true := by
  rw [baseline12158, Bool.true_or]

def b12159 : Bucket := ([7688, 414, 1712], [[9, 9, 5, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs12159 : b12159.2.all (fun w => decide (numericShortKey w = b12159.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12159 : (mixedCheck b12159 || distinguishes numericPairs b12159) = true := by
  rw [show mixedCheck b12159 = true from (numericMixedCheck_eq b12159).symm.trans (by decide +kernel : numericMixedCheck b12159 = true), Bool.true_or]

private theorem pass12159 : (mixedCheck b12159 || distinguishes numericPairs b12159 || distinguishes area38Feature b12159) = true := by
  rw [baseline12159, Bool.true_or]

def chunk94 : List Bucket := [b12032, b12033, b12034, b12035, b12036, b12037, b12038, b12039, b12040, b12041, b12042, b12043, b12044, b12045, b12046, b12047, b12048, b12049, b12050, b12051, b12052, b12053, b12054, b12055, b12056, b12057, b12058, b12059, b12060, b12061, b12062, b12063, b12064, b12065, b12066, b12067, b12068, b12069, b12070, b12071, b12072, b12073, b12074, b12075, b12076, b12077, b12078, b12079, b12080, b12081, b12082, b12083, b12084, b12085, b12086, b12087, b12088, b12089, b12090, b12091, b12092, b12093, b12094, b12095, b12096, b12097, b12098, b12099, b12100, b12101, b12102, b12103, b12104, b12105, b12106, b12107, b12108, b12109, b12110, b12111, b12112, b12113, b12114, b12115, b12116, b12117, b12118, b12119, b12120, b12121, b12122, b12123, b12124, b12125, b12126, b12127, b12128, b12129, b12130, b12131, b12132, b12133, b12134, b12135, b12136, b12137, b12138, b12139, b12140, b12141, b12142, b12143, b12144, b12145, b12146, b12147, b12148, b12149, b12150, b12151, b12152, b12153, b12154, b12155, b12156, b12157, b12158, b12159]

theorem chunk94_checks : chunk94.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes area38Feature g) = true := by
  simp only [chunk94, List.all_cons, List.all_nil, Bool.true_and, pass12032, pass12033, pass12034, pass12035, pass12036, pass12037, pass12038, pass12039, pass12040, pass12041, pass12042, pass12043, pass12044, pass12045, pass12046, pass12047, pass12048, pass12049, pass12050, pass12051, pass12052, pass12053, pass12054, pass12055, pass12056, pass12057, pass12058, pass12059, pass12060, pass12061, pass12062, pass12063, pass12064, pass12065, pass12066, pass12067, pass12068, pass12069, pass12070, pass12071, pass12072, pass12073, pass12074, pass12075, pass12076, pass12077, pass12078, pass12079, pass12080, pass12081, pass12082, pass12083, pass12084, pass12085, pass12086, pass12087, pass12088, pass12089, pass12090, pass12091, pass12092, pass12093, pass12094, pass12095, pass12096, pass12097, pass12098, pass12099, pass12100, pass12101, pass12102, pass12103, pass12104, pass12105, pass12106, pass12107, pass12108, pass12109, pass12110, pass12111, pass12112, pass12113, pass12114, pass12115, pass12116, pass12117, pass12118, pass12119, pass12120, pass12121, pass12122, pass12123, pass12124, pass12125, pass12126, pass12127, pass12128, pass12129, pass12130, pass12131, pass12132, pass12133, pass12134, pass12135, pass12136, pass12137, pass12138, pass12139, pass12140, pass12141, pass12142, pass12143, pass12144, pass12145, pass12146, pass12147, pass12148, pass12149, pass12150, pass12151, pass12152, pass12153, pass12154, pass12155, pass12156, pass12157, pass12158, pass12159]

theorem chunk94_keys : chunk94.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk94, List.all_cons, List.all_nil, Bool.true_and, hs12032, hs12033, hs12034, hs12035, hs12036, hs12037, hs12038, hs12039, hs12040, hs12041, hs12042, hs12043, hs12044, hs12045, hs12046, hs12047, hs12048, hs12049, hs12050, hs12051, hs12052, hs12053, hs12054, hs12055, hs12056, hs12057, hs12058, hs12059, hs12060, hs12061, hs12062, hs12063, hs12064, hs12065, hs12066, hs12067, hs12068, hs12069, hs12070, hs12071, hs12072, hs12073, hs12074, hs12075, hs12076, hs12077, hs12078, hs12079, hs12080, hs12081, hs12082, hs12083, hs12084, hs12085, hs12086, hs12087, hs12088, hs12089, hs12090, hs12091, hs12092, hs12093, hs12094, hs12095, hs12096, hs12097, hs12098, hs12099, hs12100, hs12101, hs12102, hs12103, hs12104, hs12105, hs12106, hs12107, hs12108, hs12109, hs12110, hs12111, hs12112, hs12113, hs12114, hs12115, hs12116, hs12117, hs12118, hs12119, hs12120, hs12121, hs12122, hs12123, hs12124, hs12125, hs12126, hs12127, hs12128, hs12129, hs12130, hs12131, hs12132, hs12133, hs12134, hs12135, hs12136, hs12137, hs12138, hs12139, hs12140, hs12141, hs12142, hs12143, hs12144, hs12145, hs12146, hs12147, hs12148, hs12149, hs12150, hs12151, hs12152, hs12153, hs12154, hs12155, hs12156, hs12157, hs12158, hs12159]

end AllDiagrams.NumericCompact38
