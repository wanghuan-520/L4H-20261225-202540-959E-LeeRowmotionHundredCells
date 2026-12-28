import ReturnFeature

import ListCornerPeriodComparison

import MemoKey

namespace AllDiagrams.NumericCompact37

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b9984 : Bucket := ([6466, 402, 1658], [[10, 6, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9984 : b9984.2.all (fun w => decide (numericShortKey w = b9984.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9984 : (mixedCheck b9984 || distinguishes numericPairs b9984) = true := by
  rw [show mixedCheck b9984 = true from (numericMixedCheck_eq b9984).symm.trans (by decide +kernel : numericMixedCheck b9984 = true), Bool.true_or]

private theorem pass9984 : (mixedCheck b9984 || distinguishes numericPairs b9984 || distinguishes (singletonReturnSignature [32]) b9984) = true := by
  rw [baseline9984, Bool.true_or]

def b9985 : Bucket := ([6467, 380, 1512], [[9, 6, 5, 5, 4, 3, 1, 1, 1, 1, 1]])

private theorem hs9985 : b9985.2.all (fun w => decide (numericShortKey w = b9985.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9985 : (mixedCheck b9985 || distinguishes numericPairs b9985) = true := by
  rw [show mixedCheck b9985 = true from (numericMixedCheck_eq b9985).symm.trans (by decide +kernel : numericMixedCheck b9985 = true), Bool.true_or]

private theorem pass9985 : (mixedCheck b9985 || distinguishes numericPairs b9985 || distinguishes (singletonReturnSignature [32]) b9985) = true := by
  rw [baseline9985, Bool.true_or]

def b9986 : Bucket := ([6467, 387, 1520], [[9, 9, 5, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs9986 : b9986.2.all (fun w => decide (numericShortKey w = b9986.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9986 : (mixedCheck b9986 || distinguishes numericPairs b9986) = true := by
  rw [show mixedCheck b9986 = true from (numericMixedCheck_eq b9986).symm.trans (by decide +kernel : numericMixedCheck b9986 = true), Bool.true_or]

private theorem pass9986 : (mixedCheck b9986 || distinguishes numericPairs b9986 || distinguishes (singletonReturnSignature [32]) b9986) = true := by
  rw [baseline9986, Bool.true_or]

def b9987 : Bucket := ([6468, 369, 1425], [[9, 6, 6, 5, 4, 3, 2, 1, 1], [9, 7, 6, 5, 4, 3, 1, 1, 1]])

private theorem hs9987 : b9987.2.all (fun w => decide (numericShortKey w = b9987.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9987 : (mixedCheck b9987 || distinguishes numericPairs b9987) = true := by
  rw [show mixedCheck b9987 = true from (numericMixedCheck_eq b9987).symm.trans (by decide +kernel : numericMixedCheck b9987 = true), Bool.true_or]

private theorem pass9987 : (mixedCheck b9987 || distinguishes numericPairs b9987 || distinguishes (singletonReturnSignature [32]) b9987) = true := by
  rw [baseline9987, Bool.true_or]

def b9988 : Bucket := ([6468, 401, 1623], [[9, 8, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9988 : b9988.2.all (fun w => decide (numericShortKey w = b9988.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9988 : (mixedCheck b9988 || distinguishes numericPairs b9988) = true := by
  rw [show mixedCheck b9988 = true from (numericMixedCheck_eq b9988).symm.trans (by decide +kernel : numericMixedCheck b9988 = true), Bool.true_or]

private theorem pass9988 : (mixedCheck b9988 || distinguishes numericPairs b9988 || distinguishes (singletonReturnSignature [32]) b9988) = true := by
  rw [baseline9988, Bool.true_or]

def b9989 : Bucket := ([6470, 381, 1473], [[9, 8, 5, 4, 3, 2, 2, 2, 2], [9, 9, 5, 4, 3, 2, 2, 2, 1]])

private theorem hs9989 : b9989.2.all (fun w => decide (numericShortKey w = b9989.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9989 : (mixedCheck b9989 || distinguishes numericPairs b9989) = true := by
  rw [show mixedCheck b9989 = true from (numericMixedCheck_eq b9989).symm.trans (by decide +kernel : numericMixedCheck b9989 = true), Bool.true_or]

private theorem pass9989 : (mixedCheck b9989 || distinguishes numericPairs b9989 || distinguishes (singletonReturnSignature [32]) b9989) = true := by
  rw [baseline9989, Bool.true_or]

def b9990 : Bucket := ([6470, 382, 1517], [[9, 6, 4, 3, 3, 3, 3, 2, 2, 1, 1]])

private theorem hs9990 : b9990.2.all (fun w => decide (numericShortKey w = b9990.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9990 : (mixedCheck b9990 || distinguishes numericPairs b9990) = true := by
  rw [show mixedCheck b9990 = true from (numericMixedCheck_eq b9990).symm.trans (by decide +kernel : numericMixedCheck b9990 = true), Bool.true_or]

private theorem pass9990 : (mixedCheck b9990 || distinguishes numericPairs b9990 || distinguishes (singletonReturnSignature [32]) b9990) = true := by
  rw [baseline9990, Bool.true_or]

def b9991 : Bucket := ([6470, 384, 1543], [[9, 5, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs9991 : b9991.2.all (fun w => decide (numericShortKey w = b9991.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9991 : (mixedCheck b9991 || distinguishes numericPairs b9991) = true := by
  rw [show mixedCheck b9991 = true from (numericMixedCheck_eq b9991).symm.trans (by decide +kernel : numericMixedCheck b9991 = true), Bool.true_or]

private theorem pass9991 : (mixedCheck b9991 || distinguishes numericPairs b9991 || distinguishes (singletonReturnSignature [32]) b9991) = true := by
  rw [baseline9991, Bool.true_or]

def b9992 : Bucket := ([6471, 369, 1419], [[9, 7, 5, 4, 4, 4, 2, 1, 1], [9, 7, 6, 6, 3, 2, 2, 1, 1]])

private theorem hs9992 : b9992.2.all (fun w => decide (numericShortKey w = b9992.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9992 : (mixedCheck b9992 || distinguishes numericPairs b9992) = true := by
  rw [show mixedCheck b9992 = true from (numericMixedCheck_eq b9992).symm.trans (by decide +kernel : numericMixedCheck b9992 = true), Bool.true_or]

private theorem pass9992 : (mixedCheck b9992 || distinguishes numericPairs b9992 || distinguishes (singletonReturnSignature [32]) b9992) = true := by
  rw [baseline9992, Bool.true_or]

def b9993 : Bucket := ([6472, 380, 1500], [[8, 7, 4, 4, 4, 3, 2, 2, 1, 1, 1]])

private theorem hs9993 : b9993.2.all (fun w => decide (numericShortKey w = b9993.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9993 : (mixedCheck b9993 || distinguishes numericPairs b9993) = true := by
  rw [show mixedCheck b9993 = true from (numericMixedCheck_eq b9993).symm.trans (by decide +kernel : numericMixedCheck b9993 = true), Bool.true_or]

private theorem pass9993 : (mixedCheck b9993 || distinguishes numericPairs b9993 || distinguishes (singletonReturnSignature [32]) b9993) = true := by
  rw [baseline9993, Bool.true_or]

def b9994 : Bucket := ([6472, 395, 1586], [[8, 7, 5, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9994 : b9994.2.all (fun w => decide (numericShortKey w = b9994.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9994 : (mixedCheck b9994 || distinguishes numericPairs b9994) = true := by
  rw [show mixedCheck b9994 = true from (numericMixedCheck_eq b9994).symm.trans (by decide +kernel : numericMixedCheck b9994 = true), Bool.true_or]

private theorem pass9994 : (mixedCheck b9994 || distinguishes numericPairs b9994 || distinguishes (singletonReturnSignature [32]) b9994) = true := by
  rw [baseline9994, Bool.true_or]

def b9995 : Bucket := ([6472, 405, 1689], [[11, 5, 5, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs9995 : b9995.2.all (fun w => decide (numericShortKey w = b9995.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9995 : (mixedCheck b9995 || distinguishes numericPairs b9995) = true := by
  rw [show mixedCheck b9995 = true from (numericMixedCheck_eq b9995).symm.trans (by decide +kernel : numericMixedCheck b9995 = true), Bool.true_or]

private theorem pass9995 : (mixedCheck b9995 || distinguishes numericPairs b9995 || distinguishes (singletonReturnSignature [32]) b9995) = true := by
  rw [baseline9995, Bool.true_or]

def b9996 : Bucket := ([6473, 382, 1508], [[9, 7, 6, 5, 2, 2, 2, 2, 1, 1]])

private theorem hs9996 : b9996.2.all (fun w => decide (numericShortKey w = b9996.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9996 : (mixedCheck b9996 || distinguishes numericPairs b9996) = true := by
  rw [show mixedCheck b9996 = true from (numericMixedCheck_eq b9996).symm.trans (by decide +kernel : numericMixedCheck b9996 = true), Bool.true_or]

private theorem pass9996 : (mixedCheck b9996 || distinguishes numericPairs b9996 || distinguishes (singletonReturnSignature [32]) b9996) = true := by
  rw [baseline9996, Bool.true_or]

def b9997 : Bucket := ([6473, 388, 1568], [[10, 7, 6, 5, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs9997 : b9997.2.all (fun w => decide (numericShortKey w = b9997.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9997 : (mixedCheck b9997 || distinguishes numericPairs b9997) = true := by
  rw [show mixedCheck b9997 = true from (numericMixedCheck_eq b9997).symm.trans (by decide +kernel : numericMixedCheck b9997 = true), Bool.true_or]

private theorem pass9997 : (mixedCheck b9997 || distinguishes numericPairs b9997 || distinguishes (singletonReturnSignature [32]) b9997) = true := by
  rw [baseline9997, Bool.true_or]

def b9998 : Bucket := ([6473, 406, 1700], [[12, 5, 5, 4, 2, 2, 2, 1, 1, 1, 1, 1], [12, 7, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9998 : b9998.2.all (fun w => decide (numericShortKey w = b9998.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9998 : (mixedCheck b9998 || distinguishes numericPairs b9998) = true := by
  rw [show mixedCheck b9998 = true from (numericMixedCheck_eq b9998).symm.trans (by decide +kernel : numericMixedCheck b9998 = true), Bool.true_or]

private theorem pass9998 : (mixedCheck b9998 || distinguishes numericPairs b9998 || distinguishes (singletonReturnSignature [32]) b9998) = true := by
  rw [baseline9998, Bool.true_or]

def b9999 : Bucket := ([6477, 386, 1535], [[8, 7, 4, 3, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs9999 : b9999.2.all (fun w => decide (numericShortKey w = b9999.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9999 : (mixedCheck b9999 || distinguishes numericPairs b9999) = true := by
  rw [show mixedCheck b9999 = true from (numericMixedCheck_eq b9999).symm.trans (by decide +kernel : numericMixedCheck b9999 = true), Bool.true_or]

private theorem pass9999 : (mixedCheck b9999 || distinguishes numericPairs b9999 || distinguishes (singletonReturnSignature [32]) b9999) = true := by
  rw [baseline9999, Bool.true_or]

def b10000 : Bucket := ([6477, 394, 1587], [[9, 7, 5, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10000 : b10000.2.all (fun w => decide (numericShortKey w = b10000.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10000 : (mixedCheck b10000 || distinguishes numericPairs b10000) = true := by
  rw [show mixedCheck b10000 = true from (numericMixedCheck_eq b10000).symm.trans (by decide +kernel : numericMixedCheck b10000 = true), Bool.true_or]

private theorem pass10000 : (mixedCheck b10000 || distinguishes numericPairs b10000 || distinguishes (singletonReturnSignature [32]) b10000) = true := by
  rw [baseline10000, Bool.true_or]

def b10001 : Bucket := ([6479, 377, 1467], [[7, 6, 5, 4, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs10001 : b10001.2.all (fun w => decide (numericShortKey w = b10001.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10001 : (mixedCheck b10001 || distinguishes numericPairs b10001) = true := by
  rw [show mixedCheck b10001 = true from (numericMixedCheck_eq b10001).symm.trans (by decide +kernel : numericMixedCheck b10001 = true), Bool.true_or]

private theorem pass10001 : (mixedCheck b10001 || distinguishes numericPairs b10001 || distinguishes (singletonReturnSignature [32]) b10001) = true := by
  rw [baseline10001, Bool.true_or]

def b10002 : Bucket := ([6479, 386, 1553], [[10, 5, 4, 4, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs10002 : b10002.2.all (fun w => decide (numericShortKey w = b10002.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10002 : (mixedCheck b10002 || distinguishes numericPairs b10002) = true := by
  rw [show mixedCheck b10002 = true from (numericMixedCheck_eq b10002).symm.trans (by decide +kernel : numericMixedCheck b10002 = true), Bool.true_or]

private theorem pass10002 : (mixedCheck b10002 || distinguishes numericPairs b10002 || distinguishes (singletonReturnSignature [32]) b10002) = true := by
  rw [baseline10002, Bool.true_or]

def b10003 : Bucket := ([6480, 373, 1446], [[9, 6, 6, 4, 4, 3, 2, 2, 1], [9, 8, 6, 5, 3, 3, 1, 1, 1]])

private theorem hs10003 : b10003.2.all (fun w => decide (numericShortKey w = b10003.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10003 : (mixedCheck b10003 || distinguishes numericPairs b10003) = true := by
  rw [show mixedCheck b10003 = true from (numericMixedCheck_eq b10003).symm.trans (by decide +kernel : numericMixedCheck b10003 = true), Bool.true_or]

private theorem pass10003 : (mixedCheck b10003 || distinguishes numericPairs b10003 || distinguishes (singletonReturnSignature [32]) b10003) = true := by
  rw [baseline10003, Bool.true_or]

def b10004 : Bucket := ([6481, 382, 1501], [[9, 8, 7, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs10004 : b10004.2.all (fun w => decide (numericShortKey w = b10004.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10004 : (mixedCheck b10004 || distinguishes numericPairs b10004) = true := by
  rw [show mixedCheck b10004 = true from (numericMixedCheck_eq b10004).symm.trans (by decide +kernel : numericMixedCheck b10004 = true), Bool.true_or]

private theorem pass10004 : (mixedCheck b10004 || distinguishes numericPairs b10004 || distinguishes (singletonReturnSignature [32]) b10004) = true := by
  rw [baseline10004, Bool.true_or]

def b10005 : Bucket := ([6483, 373, 1453], [[9, 7, 6, 6, 3, 2, 1, 1, 1, 1]])

private theorem hs10005 : b10005.2.all (fun w => decide (numericShortKey w = b10005.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10005 : (mixedCheck b10005 || distinguishes numericPairs b10005) = true := by
  rw [show mixedCheck b10005 = true from (numericMixedCheck_eq b10005).symm.trans (by decide +kernel : numericMixedCheck b10005 = true), Bool.true_or]

private theorem pass10005 : (mixedCheck b10005 || distinguishes numericPairs b10005 || distinguishes (singletonReturnSignature [32]) b10005) = true := by
  rw [baseline10005, Bool.true_or]

def b10006 : Bucket := ([6487, 402, 1674], [[11, 5, 5, 4, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs10006 : b10006.2.all (fun w => decide (numericShortKey w = b10006.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10006 : (mixedCheck b10006 || distinguishes numericPairs b10006) = true := by
  rw [show mixedCheck b10006 = true from (numericMixedCheck_eq b10006).symm.trans (by decide +kernel : numericMixedCheck b10006 = true), Bool.true_or]

private theorem pass10006 : (mixedCheck b10006 || distinguishes numericPairs b10006 || distinguishes (singletonReturnSignature [32]) b10006) = true := by
  rw [baseline10006, Bool.true_or]

def b10007 : Bucket := ([6488, 390, 1570], [[8, 5, 5, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10007 : b10007.2.all (fun w => decide (numericShortKey w = b10007.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10007 : (mixedCheck b10007 || distinguishes numericPairs b10007) = true := by
  rw [show mixedCheck b10007 = true from (numericMixedCheck_eq b10007).symm.trans (by decide +kernel : numericMixedCheck b10007 = true), Bool.true_or]

private theorem pass10007 : (mixedCheck b10007 || distinguishes numericPairs b10007 || distinguishes (singletonReturnSignature [32]) b10007) = true := by
  rw [baseline10007, Bool.true_or]

def b10008 : Bucket := ([6488, 404, 1677], [[11, 6, 5, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10008 : b10008.2.all (fun w => decide (numericShortKey w = b10008.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10008 : (mixedCheck b10008 || distinguishes numericPairs b10008) = true := by
  rw [show mixedCheck b10008 = true from (numericMixedCheck_eq b10008).symm.trans (by decide +kernel : numericMixedCheck b10008 = true), Bool.true_or]

private theorem pass10008 : (mixedCheck b10008 || distinguishes numericPairs b10008 || distinguishes (singletonReturnSignature [32]) b10008) = true := by
  rw [baseline10008, Bool.true_or]

def b10009 : Bucket := ([6490, 397, 1625], [[11, 5, 5, 3, 3, 2, 2, 2, 2, 1, 1], [11, 9, 5, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs10009 : b10009.2.all (fun w => decide (numericShortKey w = b10009.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10009 : (mixedCheck b10009 || distinguishes numericPairs b10009) = true := by
  rw [show mixedCheck b10009 = true from (numericMixedCheck_eq b10009).symm.trans (by decide +kernel : numericMixedCheck b10009 = true), Bool.true_or]

private theorem pass10009 : (mixedCheck b10009 || distinguishes numericPairs b10009 || distinguishes (singletonReturnSignature [32]) b10009) = true := by
  rw [baseline10009, Bool.true_or]

def b10010 : Bucket := ([6491, 407, 1674], [[11, 7, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10010 : b10010.2.all (fun w => decide (numericShortKey w = b10010.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10010 : (mixedCheck b10010 || distinguishes numericPairs b10010) = true := by
  rw [show mixedCheck b10010 = true from (numericMixedCheck_eq b10010).symm.trans (by decide +kernel : numericMixedCheck b10010 = true), Bool.true_or]

private theorem pass10010 : (mixedCheck b10010 || distinguishes numericPairs b10010 || distinguishes (singletonReturnSignature [32]) b10010) = true := by
  rw [baseline10010, Bool.true_or]

def b10011 : Bucket := ([6492, 382, 1518], [[8, 6, 5, 3, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs10011 : b10011.2.all (fun w => decide (numericShortKey w = b10011.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10011 : (mixedCheck b10011 || distinguishes numericPairs b10011) = true := by
  rw [show mixedCheck b10011 = true from (numericMixedCheck_eq b10011).symm.trans (by decide +kernel : numericMixedCheck b10011 = true), Bool.true_or]

private theorem pass10011 : (mixedCheck b10011 || distinguishes numericPairs b10011 || distinguishes (singletonReturnSignature [32]) b10011) = true := by
  rw [baseline10011, Bool.true_or]

def b10012 : Bucket := ([6492, 393, 1584], [[8, 6, 5, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10012 : b10012.2.all (fun w => decide (numericShortKey w = b10012.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10012 : (mixedCheck b10012 || distinguishes numericPairs b10012) = true := by
  rw [show mixedCheck b10012 = true from (numericMixedCheck_eq b10012).symm.trans (by decide +kernel : numericMixedCheck b10012 = true), Bool.true_or]

private theorem pass10012 : (mixedCheck b10012 || distinguishes numericPairs b10012 || distinguishes (singletonReturnSignature [32]) b10012) = true := by
  rw [baseline10012, Bool.true_or]

def b10013 : Bucket := ([6492, 394, 1598], [[11, 5, 4, 3, 3, 3, 2, 2, 2, 1, 1], [11, 9, 6, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10013 : b10013.2.all (fun w => decide (numericShortKey w = b10013.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10013 : (mixedCheck b10013 || distinguishes numericPairs b10013) = true := by
  rw [show mixedCheck b10013 = true from (numericMixedCheck_eq b10013).symm.trans (by decide +kernel : numericMixedCheck b10013 = true), Bool.true_or]

private theorem pass10013 : (mixedCheck b10013 || distinguishes numericPairs b10013 || distinguishes (singletonReturnSignature [32]) b10013) = true := by
  rw [baseline10013, Bool.true_or]

def b10014 : Bucket := ([6495, 391, 1551], [[9, 8, 5, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs10014 : b10014.2.all (fun w => decide (numericShortKey w = b10014.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10014 : (mixedCheck b10014 || distinguishes numericPairs b10014) = true := by
  rw [show mixedCheck b10014 = true from (numericMixedCheck_eq b10014).symm.trans (by decide +kernel : numericMixedCheck b10014 = true), Bool.true_or]

private theorem pass10014 : (mixedCheck b10014 || distinguishes numericPairs b10014 || distinguishes (singletonReturnSignature [32]) b10014) = true := by
  rw [baseline10014, Bool.true_or]

def b10015 : Bucket := ([6495, 394, 1606], [[9, 5, 4, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10015 : b10015.2.all (fun w => decide (numericShortKey w = b10015.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10015 : (mixedCheck b10015 || distinguishes numericPairs b10015) = true := by
  rw [show mixedCheck b10015 = true from (numericMixedCheck_eq b10015).symm.trans (by decide +kernel : numericMixedCheck b10015 = true), Bool.true_or]

private theorem pass10015 : (mixedCheck b10015 || distinguishes numericPairs b10015 || distinguishes (singletonReturnSignature [32]) b10015) = true := by
  rw [baseline10015, Bool.true_or]

def b10016 : Bucket := ([6496, 383, 1533], [[10, 5, 5, 4, 4, 3, 2, 2, 1, 1], [10, 8, 6, 5, 3, 1, 1, 1, 1, 1]])

private theorem hs10016 : b10016.2.all (fun w => decide (numericShortKey w = b10016.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10016 : (mixedCheck b10016 || distinguishes numericPairs b10016) = true := by
  rw [show mixedCheck b10016 = true from (numericMixedCheck_eq b10016).symm.trans (by decide +kernel : numericMixedCheck b10016 = true), Bool.true_or]

private theorem pass10016 : (mixedCheck b10016 || distinguishes numericPairs b10016 || distinguishes (singletonReturnSignature [32]) b10016) = true := by
  rw [baseline10016, Bool.true_or]

def b10017 : Bucket := ([6496, 396, 1626], [[10, 6, 6, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs10017 : b10017.2.all (fun w => decide (numericShortKey w = b10017.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10017 : (mixedCheck b10017 || distinguishes numericPairs b10017) = true := by
  rw [show mixedCheck b10017 = true from (numericMixedCheck_eq b10017).symm.trans (by decide +kernel : numericMixedCheck b10017 = true), Bool.true_or]

private theorem pass10017 : (mixedCheck b10017 || distinguishes numericPairs b10017 || distinguishes (singletonReturnSignature [32]) b10017) = true := by
  rw [baseline10017, Bool.true_or]

def b10018 : Bucket := ([6496, 398, 1639], [[11, 5, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10018 : b10018.2.all (fun w => decide (numericShortKey w = b10018.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10018 : (mixedCheck b10018 || distinguishes numericPairs b10018) = true := by
  rw [show mixedCheck b10018 = true from (numericMixedCheck_eq b10018).symm.trans (by decide +kernel : numericMixedCheck b10018 = true), Bool.true_or]

private theorem pass10018 : (mixedCheck b10018 || distinguishes numericPairs b10018 || distinguishes (singletonReturnSignature [32]) b10018) = true := by
  rw [baseline10018, Bool.true_or]

def b10019 : Bucket := ([6500, 381, 1521], [[9, 5, 5, 4, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs10019 : b10019.2.all (fun w => decide (numericShortKey w = b10019.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10019 : (mixedCheck b10019 || distinguishes numericPairs b10019) = true := by
  rw [show mixedCheck b10019 = true from (numericMixedCheck_eq b10019).symm.trans (by decide +kernel : numericMixedCheck b10019 = true), Bool.true_or]

private theorem pass10019 : (mixedCheck b10019 || distinguishes numericPairs b10019 || distinguishes (singletonReturnSignature [32]) b10019) = true := by
  rw [baseline10019, Bool.true_or]

def b10020 : Bucket := ([6500, 383, 1510], [[8, 7, 6, 3, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs10020 : b10020.2.all (fun w => decide (numericShortKey w = b10020.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10020 : (mixedCheck b10020 || distinguishes numericPairs b10020) = true := by
  rw [show mixedCheck b10020 = true from (numericMixedCheck_eq b10020).symm.trans (by decide +kernel : numericMixedCheck b10020 = true), Bool.true_or]

private theorem pass10020 : (mixedCheck b10020 || distinguishes numericPairs b10020 || distinguishes (singletonReturnSignature [32]) b10020) = true := by
  rw [baseline10020, Bool.true_or]

def b10021 : Bucket := ([6506, 378, 1482], [[9, 7, 7, 4, 3, 3, 1, 1, 1, 1]])

private theorem hs10021 : b10021.2.all (fun w => decide (numericShortKey w = b10021.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10021 : (mixedCheck b10021 || distinguishes numericPairs b10021) = true := by
  rw [show mixedCheck b10021 = true from (numericMixedCheck_eq b10021).symm.trans (by decide +kernel : numericMixedCheck b10021 = true), Bool.true_or]

private theorem pass10021 : (mixedCheck b10021 || distinguishes numericPairs b10021 || distinguishes (singletonReturnSignature [32]) b10021) = true := by
  rw [baseline10021, Bool.true_or]

def b10022 : Bucket := ([6506, 399, 1626], [[9, 8, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10022 : b10022.2.all (fun w => decide (numericShortKey w = b10022.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10022 : (mixedCheck b10022 || distinguishes numericPairs b10022) = true := by
  rw [show mixedCheck b10022 = true from (numericMixedCheck_eq b10022).symm.trans (by decide +kernel : numericMixedCheck b10022 = true), Bool.true_or]

private theorem pass10022 : (mixedCheck b10022 || distinguishes numericPairs b10022 || distinguishes (singletonReturnSignature [32]) b10022) = true := by
  rw [baseline10022, Bool.true_or]

def b10023 : Bucket := ([6509, 400, 1631], [[11, 9, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10023 : b10023.2.all (fun w => decide (numericShortKey w = b10023.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10023 : (mixedCheck b10023 || distinguishes numericPairs b10023) = true := by
  rw [show mixedCheck b10023 = true from (numericMixedCheck_eq b10023).symm.trans (by decide +kernel : numericMixedCheck b10023 = true), Bool.true_or]

private theorem pass10023 : (mixedCheck b10023 || distinguishes numericPairs b10023 || distinguishes (singletonReturnSignature [32]) b10023) = true := by
  rw [baseline10023, Bool.true_or]

def b10024 : Bucket := ([6510, 387, 1553], [[8, 6, 4, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10024 : b10024.2.all (fun w => decide (numericShortKey w = b10024.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10024 : (mixedCheck b10024 || distinguishes numericPairs b10024) = true := by
  rw [show mixedCheck b10024 = true from (numericMixedCheck_eq b10024).symm.trans (by decide +kernel : numericMixedCheck b10024 = true), Bool.true_or]

private theorem pass10024 : (mixedCheck b10024 || distinguishes numericPairs b10024 || distinguishes (singletonReturnSignature [32]) b10024) = true := by
  rw [baseline10024, Bool.true_or]

def b10025 : Bucket := ([6510, 393, 1605], [[9, 5, 5, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs10025 : b10025.2.all (fun w => decide (numericShortKey w = b10025.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10025 : (mixedCheck b10025 || distinguishes numericPairs b10025) = true := by
  rw [show mixedCheck b10025 = true from (numericMixedCheck_eq b10025).symm.trans (by decide +kernel : numericMixedCheck b10025 = true), Bool.true_or]

private theorem pass10025 : (mixedCheck b10025 || distinguishes numericPairs b10025 || distinguishes (singletonReturnSignature [32]) b10025) = true := by
  rw [baseline10025, Bool.true_or]

def b10026 : Bucket := ([6513, 406, 1690], [[11, 5, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10026 : b10026.2.all (fun w => decide (numericShortKey w = b10026.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10026 : (mixedCheck b10026 || distinguishes numericPairs b10026) = true := by
  rw [show mixedCheck b10026 = true from (numericMixedCheck_eq b10026).symm.trans (by decide +kernel : numericMixedCheck b10026 = true), Bool.true_or]

private theorem pass10026 : (mixedCheck b10026 || distinguishes numericPairs b10026 || distinguishes (singletonReturnSignature [32]) b10026) = true := by
  rw [baseline10026, Bool.true_or]

def b10027 : Bucket := ([6514, 385, 1551], [[9, 5, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs10027 : b10027.2.all (fun w => decide (numericShortKey w = b10027.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10027 : (mixedCheck b10027 || distinguishes numericPairs b10027) = true := by
  rw [show mixedCheck b10027 = true from (numericMixedCheck_eq b10027).symm.trans (by decide +kernel : numericMixedCheck b10027 = true), Bool.true_or]

private theorem pass10027 : (mixedCheck b10027 || distinguishes numericPairs b10027 || distinguishes (singletonReturnSignature [32]) b10027) = true := by
  rw [baseline10027, Bool.true_or]

def b10028 : Bucket := ([6515, 374, 1463], [[8, 6, 5, 4, 4, 3, 3, 1, 1, 1, 1]])

private theorem hs10028 : b10028.2.all (fun w => decide (numericShortKey w = b10028.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10028 : (mixedCheck b10028 || distinguishes numericPairs b10028) = true := by
  rw [show mixedCheck b10028 = true from (numericMixedCheck_eq b10028).symm.trans (by decide +kernel : numericMixedCheck b10028 = true), Bool.true_or]

private theorem pass10028 : (mixedCheck b10028 || distinguishes numericPairs b10028 || distinguishes (singletonReturnSignature [32]) b10028) = true := by
  rw [baseline10028, Bool.true_or]

def b10029 : Bucket := ([6515, 391, 1561], [[9, 9, 4, 4, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs10029 : b10029.2.all (fun w => decide (numericShortKey w = b10029.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10029 : (mixedCheck b10029 || distinguishes numericPairs b10029) = true := by
  rw [show mixedCheck b10029 = true from (numericMixedCheck_eq b10029).symm.trans (by decide +kernel : numericMixedCheck b10029 = true), Bool.true_or]

private theorem pass10029 : (mixedCheck b10029 || distinguishes numericPairs b10029 || distinguishes (singletonReturnSignature [32]) b10029) = true := by
  rw [baseline10029, Bool.true_or]

def b10030 : Bucket := ([6516, 394, 1590], [[10, 7, 7, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10030 : b10030.2.all (fun w => decide (numericShortKey w = b10030.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10030 : (mixedCheck b10030 || distinguishes numericPairs b10030) = true := by
  rw [show mixedCheck b10030 = true from (numericMixedCheck_eq b10030).symm.trans (by decide +kernel : numericMixedCheck b10030 = true), Bool.true_or]

private theorem pass10030 : (mixedCheck b10030 || distinguishes numericPairs b10030 || distinguishes (singletonReturnSignature [32]) b10030) = true := by
  rw [baseline10030, Bool.true_or]

def b10031 : Bucket := ([6517, 397, 1627], [[9, 5, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10031 : b10031.2.all (fun w => decide (numericShortKey w = b10031.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10031 : (mixedCheck b10031 || distinguishes numericPairs b10031) = true := by
  rw [show mixedCheck b10031 = true from (numericMixedCheck_eq b10031).symm.trans (by decide +kernel : numericMixedCheck b10031 = true), Bool.true_or]

private theorem pass10031 : (mixedCheck b10031 || distinguishes numericPairs b10031 || distinguishes (singletonReturnSignature [32]) b10031) = true := by
  rw [baseline10031, Bool.true_or]

def b10032 : Bucket := ([6519, 400, 1651], [[10, 5, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10032 : b10032.2.all (fun w => decide (numericShortKey w = b10032.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10032 : (mixedCheck b10032 || distinguishes numericPairs b10032) = true := by
  rw [show mixedCheck b10032 = true from (numericMixedCheck_eq b10032).symm.trans (by decide +kernel : numericMixedCheck b10032 = true), Bool.true_or]

private theorem pass10032 : (mixedCheck b10032 || distinguishes numericPairs b10032 || distinguishes (singletonReturnSignature [32]) b10032) = true := by
  rw [baseline10032, Bool.true_or]

def b10033 : Bucket := ([6520, 381, 1514], [[8, 5, 5, 4, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs10033 : b10033.2.all (fun w => decide (numericShortKey w = b10033.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10033 : (mixedCheck b10033 || distinguishes numericPairs b10033) = true := by
  rw [show mixedCheck b10033 = true from (numericMixedCheck_eq b10033).symm.trans (by decide +kernel : numericMixedCheck b10033 = true), Bool.true_or]

private theorem pass10033 : (mixedCheck b10033 || distinguishes numericPairs b10033 || distinguishes (singletonReturnSignature [32]) b10033) = true := by
  rw [baseline10033, Bool.true_or]

def b10034 : Bucket := ([6520, 390, 1560], [[8, 6, 6, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10034 : b10034.2.all (fun w => decide (numericShortKey w = b10034.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10034 : (mixedCheck b10034 || distinguishes numericPairs b10034) = true := by
  rw [show mixedCheck b10034 = true from (numericMixedCheck_eq b10034).symm.trans (by decide +kernel : numericMixedCheck b10034 = true), Bool.true_or]

private theorem pass10034 : (mixedCheck b10034 || distinguishes numericPairs b10034 || distinguishes (singletonReturnSignature [32]) b10034) = true := by
  rw [baseline10034, Bool.true_or]

def b10035 : Bucket := ([6520, 394, 1586], [[8, 6, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10035 : b10035.2.all (fun w => decide (numericShortKey w = b10035.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10035 : (mixedCheck b10035 || distinguishes numericPairs b10035) = true := by
  rw [show mixedCheck b10035 = true from (numericMixedCheck_eq b10035).symm.trans (by decide +kernel : numericMixedCheck b10035 = true), Bool.true_or]

private theorem pass10035 : (mixedCheck b10035 || distinguishes numericPairs b10035 || distinguishes (singletonReturnSignature [32]) b10035) = true := by
  rw [baseline10035, Bool.true_or]

def b10036 : Bucket := ([6521, 372, 1438], [[8, 6, 6, 4, 4, 3, 2, 2, 1, 1]])

private theorem hs10036 : b10036.2.all (fun w => decide (numericShortKey w = b10036.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10036 : (mixedCheck b10036 || distinguishes numericPairs b10036) = true := by
  rw [show mixedCheck b10036 = true from (numericMixedCheck_eq b10036).symm.trans (by decide +kernel : numericMixedCheck b10036 = true), Bool.true_or]

private theorem pass10036 : (mixedCheck b10036 || distinguishes numericPairs b10036 || distinguishes (singletonReturnSignature [32]) b10036) = true := by
  rw [baseline10036, Bool.true_or]

def b10037 : Bucket := ([6521, 378, 1458], [[8, 7, 6, 4, 3, 2, 2, 2, 2, 1]])

private theorem hs10037 : b10037.2.all (fun w => decide (numericShortKey w = b10037.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10037 : (mixedCheck b10037 || distinguishes numericPairs b10037) = true := by
  rw [show mixedCheck b10037 = true from (numericMixedCheck_eq b10037).symm.trans (by decide +kernel : numericMixedCheck b10037 = true), Bool.true_or]

private theorem pass10037 : (mixedCheck b10037 || distinguishes numericPairs b10037 || distinguishes (singletonReturnSignature [32]) b10037) = true := by
  rw [baseline10037, Bool.true_or]

def b10038 : Bucket := ([6521, 390, 1560], [[8, 7, 5, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10038 : b10038.2.all (fun w => decide (numericShortKey w = b10038.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10038 : (mixedCheck b10038 || distinguishes numericPairs b10038) = true := by
  rw [show mixedCheck b10038 = true from (numericMixedCheck_eq b10038).symm.trans (by decide +kernel : numericMixedCheck b10038 = true), Bool.true_or]

private theorem pass10038 : (mixedCheck b10038 || distinguishes numericPairs b10038 || distinguishes (singletonReturnSignature [32]) b10038) = true := by
  rw [baseline10038, Bool.true_or]

def b10039 : Bucket := ([6521, 390, 1585], [[10, 5, 5, 5, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs10039 : b10039.2.all (fun w => decide (numericShortKey w = b10039.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10039 : (mixedCheck b10039 || distinguishes numericPairs b10039) = true := by
  rw [show mixedCheck b10039 = true from (numericMixedCheck_eq b10039).symm.trans (by decide +kernel : numericMixedCheck b10039 = true), Bool.true_or]

private theorem pass10039 : (mixedCheck b10039 || distinguishes numericPairs b10039 || distinguishes (singletonReturnSignature [32]) b10039) = true := by
  rw [baseline10039, Bool.true_or]

def b10040 : Bucket := ([6522, 390, 1573], [[9, 7, 4, 3, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs10040 : b10040.2.all (fun w => decide (numericShortKey w = b10040.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10040 : (mixedCheck b10040 || distinguishes numericPairs b10040) = true := by
  rw [show mixedCheck b10040 = true from (numericMixedCheck_eq b10040).symm.trans (by decide +kernel : numericMixedCheck b10040 = true), Bool.true_or]

private theorem pass10040 : (mixedCheck b10040 || distinguishes numericPairs b10040 || distinguishes (singletonReturnSignature [32]) b10040) = true := by
  rw [baseline10040, Bool.true_or]

def b10041 : Bucket := ([6523, 383, 1511], [[8, 8, 5, 5, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs10041 : b10041.2.all (fun w => decide (numericShortKey w = b10041.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10041 : (mixedCheck b10041 || distinguishes numericPairs b10041) = true := by
  rw [show mixedCheck b10041 = true from (numericMixedCheck_eq b10041).symm.trans (by decide +kernel : numericMixedCheck b10041 = true), Bool.true_or]

private theorem pass10041 : (mixedCheck b10041 || distinguishes numericPairs b10041 || distinguishes (singletonReturnSignature [32]) b10041) = true := by
  rw [baseline10041, Bool.true_or]

def b10042 : Bucket := ([6523, 401, 1661], [[11, 7, 6, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10042 : b10042.2.all (fun w => decide (numericShortKey w = b10042.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10042 : (mixedCheck b10042 || distinguishes numericPairs b10042) = true := by
  rw [show mixedCheck b10042 = true from (numericMixedCheck_eq b10042).symm.trans (by decide +kernel : numericMixedCheck b10042 = true), Bool.true_or]

private theorem pass10042 : (mixedCheck b10042 || distinguishes numericPairs b10042 || distinguishes (singletonReturnSignature [32]) b10042) = true := by
  rw [baseline10042, Bool.true_or]

def b10043 : Bucket := ([6524, 395, 1600], [[10, 8, 6, 4, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10043 : b10043.2.all (fun w => decide (numericShortKey w = b10043.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10043 : (mixedCheck b10043 || distinguishes numericPairs b10043) = true := by
  rw [show mixedCheck b10043 = true from (numericMixedCheck_eq b10043).symm.trans (by decide +kernel : numericMixedCheck b10043 = true), Bool.true_or]

private theorem pass10043 : (mixedCheck b10043 || distinguishes numericPairs b10043 || distinguishes (singletonReturnSignature [32]) b10043) = true := by
  rw [baseline10043, Bool.true_or]

def b10044 : Bucket := ([6527, 369, 1422], [[8, 6, 5, 4, 4, 3, 3, 2, 1, 1]])

private theorem hs10044 : b10044.2.all (fun w => decide (numericShortKey w = b10044.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10044 : (mixedCheck b10044 || distinguishes numericPairs b10044) = true := by
  rw [show mixedCheck b10044 = true from (numericMixedCheck_eq b10044).symm.trans (by decide +kernel : numericMixedCheck b10044 = true), Bool.true_or]

private theorem pass10044 : (mixedCheck b10044 || distinguishes numericPairs b10044 || distinguishes (singletonReturnSignature [32]) b10044) = true := by
  rw [baseline10044, Bool.true_or]

def b10045 : Bucket := ([6527, 381, 1487], [[9, 6, 5, 4, 3, 2, 2, 2, 2, 2]])

private theorem hs10045 : b10045.2.all (fun w => decide (numericShortKey w = b10045.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10045 : (mixedCheck b10045 || distinguishes numericPairs b10045) = true := by
  rw [show mixedCheck b10045 = true from (numericMixedCheck_eq b10045).symm.trans (by decide +kernel : numericMixedCheck b10045 = true), Bool.true_or]

private theorem pass10045 : (mixedCheck b10045 || distinguishes numericPairs b10045 || distinguishes (singletonReturnSignature [32]) b10045) = true := by
  rw [baseline10045, Bool.true_or]

def b10046 : Bucket := ([6529, 390, 1551], [[10, 7, 6, 3, 2, 2, 2, 2, 2, 1], [10, 9, 4, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs10046 : b10046.2.all (fun w => decide (numericShortKey w = b10046.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10046 : (mixedCheck b10046 || distinguishes numericPairs b10046) = true := by
  rw [show mixedCheck b10046 = true from (numericMixedCheck_eq b10046).symm.trans (by decide +kernel : numericMixedCheck b10046 = true), Bool.true_or]

private theorem pass10046 : (mixedCheck b10046 || distinguishes numericPairs b10046 || distinguishes (singletonReturnSignature [32]) b10046) = true := by
  rw [baseline10046, Bool.true_or]

def b10047 : Bucket := ([6529, 396, 1608], [[9, 8, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs10047 : b10047.2.all (fun w => decide (numericShortKey w = b10047.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10047 : (mixedCheck b10047 || distinguishes numericPairs b10047) = true := by
  rw [show mixedCheck b10047 = true from (numericMixedCheck_eq b10047).symm.trans (by decide +kernel : numericMixedCheck b10047 = true), Bool.true_or]

private theorem pass10047 : (mixedCheck b10047 || distinguishes numericPairs b10047 || distinguishes (singletonReturnSignature [32]) b10047) = true := by
  rw [baseline10047, Bool.true_or]

def b10048 : Bucket := ([6530, 371, 1436], [[9, 6, 5, 5, 4, 3, 2, 2, 1], [9, 8, 6, 5, 4, 2, 1, 1, 1]])

private theorem hs10048 : b10048.2.all (fun w => decide (numericShortKey w = b10048.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10048 : (mixedCheck b10048 || distinguishes numericPairs b10048) = true := by
  rw [show mixedCheck b10048 = true from (numericMixedCheck_eq b10048).symm.trans (by decide +kernel : numericMixedCheck b10048 = true), Bool.true_or]

private theorem pass10048 : (mixedCheck b10048 || distinguishes numericPairs b10048 || distinguishes (singletonReturnSignature [32]) b10048) = true := by
  rw [baseline10048, Bool.true_or]

def b10049 : Bucket := ([6531, 394, 1617], [[11, 6, 4, 4, 4, 3, 1, 1, 1, 1, 1], [11, 6, 6, 5, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10049 : b10049.2.all (fun w => decide (numericShortKey w = b10049.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10049 : (mixedCheck b10049 || distinguishes numericPairs b10049) = true := by
  rw [show mixedCheck b10049 = true from (numericMixedCheck_eq b10049).symm.trans (by decide +kernel : numericMixedCheck b10049 = true), Bool.true_or]

private theorem pass10049 : (mixedCheck b10049 || distinguishes numericPairs b10049 || distinguishes (singletonReturnSignature [32]) b10049) = true := by
  rw [baseline10049, Bool.true_or]

def b10050 : Bucket := ([6533, 383, 1512], [[8, 8, 5, 4, 4, 2, 2, 1, 1, 1, 1]])

private theorem hs10050 : b10050.2.all (fun w => decide (numericShortKey w = b10050.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10050 : (mixedCheck b10050 || distinguishes numericPairs b10050) = true := by
  rw [show mixedCheck b10050 = true from (numericMixedCheck_eq b10050).symm.trans (by decide +kernel : numericMixedCheck b10050 = true), Bool.true_or]

private theorem pass10050 : (mixedCheck b10050 || distinguishes numericPairs b10050 || distinguishes (singletonReturnSignature [32]) b10050) = true := by
  rw [baseline10050, Bool.true_or]

def b10051 : Bucket := ([6534, 372, 1440], [[8, 7, 6, 5, 4, 2, 2, 1, 1, 1]])

private theorem hs10051 : b10051.2.all (fun w => decide (numericShortKey w = b10051.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10051 : (mixedCheck b10051 || distinguishes numericPairs b10051) = true := by
  rw [show mixedCheck b10051 = true from (numericMixedCheck_eq b10051).symm.trans (by decide +kernel : numericMixedCheck b10051 = true), Bool.true_or]

private theorem pass10051 : (mixedCheck b10051 || distinguishes numericPairs b10051 || distinguishes (singletonReturnSignature [32]) b10051) = true := by
  rw [baseline10051, Bool.true_or]

def b10052 : Bucket := ([6534, 389, 1559], [[9, 7, 6, 5, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10052 : b10052.2.all (fun w => decide (numericShortKey w = b10052.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10052 : (mixedCheck b10052 || distinguishes numericPairs b10052) = true := by
  rw [show mixedCheck b10052 = true from (numericMixedCheck_eq b10052).symm.trans (by decide +kernel : numericMixedCheck b10052 = true), Bool.true_or]

private theorem pass10052 : (mixedCheck b10052 || distinguishes numericPairs b10052 || distinguishes (singletonReturnSignature [32]) b10052) = true := by
  rw [baseline10052, Bool.true_or]

def b10053 : Bucket := ([6536, 393, 1608], [[10, 5, 4, 4, 4, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs10053 : b10053.2.all (fun w => decide (numericShortKey w = b10053.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10053 : (mixedCheck b10053 || distinguishes numericPairs b10053) = true := by
  rw [show mixedCheck b10053 = true from (numericMixedCheck_eq b10053).symm.trans (by decide +kernel : numericMixedCheck b10053 = true), Bool.true_or]

private theorem pass10053 : (mixedCheck b10053 || distinguishes numericPairs b10053 || distinguishes (singletonReturnSignature [32]) b10053) = true := by
  rw [baseline10053, Bool.true_or]

def b10054 : Bucket := ([6536, 398, 1628], [[10, 6, 5, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10054 : b10054.2.all (fun w => decide (numericShortKey w = b10054.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10054 : (mixedCheck b10054 || distinguishes numericPairs b10054) = true := by
  rw [show mixedCheck b10054 = true from (numericMixedCheck_eq b10054).symm.trans (by decide +kernel : numericMixedCheck b10054 = true), Bool.true_or]

private theorem pass10054 : (mixedCheck b10054 || distinguishes numericPairs b10054 || distinguishes (singletonReturnSignature [32]) b10054) = true := by
  rw [baseline10054, Bool.true_or]

def b10055 : Bucket := ([6536, 400, 1626], [[9, 6, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10055 : b10055.2.all (fun w => decide (numericShortKey w = b10055.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10055 : (mixedCheck b10055 || distinguishes numericPairs b10055) = true := by
  rw [show mixedCheck b10055 = true from (numericMixedCheck_eq b10055).symm.trans (by decide +kernel : numericMixedCheck b10055 = true), Bool.true_or]

private theorem pass10055 : (mixedCheck b10055 || distinguishes numericPairs b10055 || distinguishes (singletonReturnSignature [32]) b10055) = true := by
  rw [baseline10055, Bool.true_or]

def b10056 : Bucket := ([6537, 387, 1564], [[10, 5, 4, 4, 4, 3, 2, 2, 1, 1, 1]])

private theorem hs10056 : b10056.2.all (fun w => decide (numericShortKey w = b10056.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10056 : (mixedCheck b10056 || distinguishes numericPairs b10056) = true := by
  rw [show mixedCheck b10056 = true from (numericMixedCheck_eq b10056).symm.trans (by decide +kernel : numericMixedCheck b10056 = true), Bool.true_or]

private theorem pass10056 : (mixedCheck b10056 || distinguishes numericPairs b10056 || distinguishes (singletonReturnSignature [32]) b10056) = true := by
  rw [baseline10056, Bool.true_or]

def b10057 : Bucket := ([6538, 372, 1436], [[8, 6, 5, 4, 4, 3, 2, 2, 2, 1]])

private theorem hs10057 : b10057.2.all (fun w => decide (numericShortKey w = b10057.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10057 : (mixedCheck b10057 || distinguishes numericPairs b10057) = true := by
  rw [show mixedCheck b10057 = true from (numericMixedCheck_eq b10057).symm.trans (by decide +kernel : numericMixedCheck b10057 = true), Bool.true_or]

private theorem pass10057 : (mixedCheck b10057 || distinguishes numericPairs b10057 || distinguishes (singletonReturnSignature [32]) b10057) = true := by
  rw [baseline10057, Bool.true_or]

def b10058 : Bucket := ([6539, 379, 1475], [[8, 6, 5, 4, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs10058 : b10058.2.all (fun w => decide (numericShortKey w = b10058.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10058 : (mixedCheck b10058 || distinguishes numericPairs b10058) = true := by
  rw [show mixedCheck b10058 = true from (numericMixedCheck_eq b10058).symm.trans (by decide +kernel : numericMixedCheck b10058 = true), Bool.true_or]

private theorem pass10058 : (mixedCheck b10058 || distinguishes numericPairs b10058 || distinguishes (singletonReturnSignature [32]) b10058) = true := by
  rw [baseline10058, Bool.true_or]

def b10059 : Bucket := ([6539, 386, 1560], [[9, 5, 5, 4, 4, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs10059 : b10059.2.all (fun w => decide (numericShortKey w = b10059.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10059 : (mixedCheck b10059 || distinguishes numericPairs b10059) = true := by
  rw [show mixedCheck b10059 = true from (numericMixedCheck_eq b10059).symm.trans (by decide +kernel : numericMixedCheck b10059 = true), Bool.true_or]

private theorem pass10059 : (mixedCheck b10059 || distinguishes numericPairs b10059 || distinguishes (singletonReturnSignature [32]) b10059) = true := by
  rw [baseline10059, Bool.true_or]

def b10060 : Bucket := ([6539, 403, 1666], [[10, 5, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10060 : b10060.2.all (fun w => decide (numericShortKey w = b10060.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10060 : (mixedCheck b10060 || distinguishes numericPairs b10060) = true := by
  rw [show mixedCheck b10060 = true from (numericMixedCheck_eq b10060).symm.trans (by decide +kernel : numericMixedCheck b10060 = true), Bool.true_or]

private theorem pass10060 : (mixedCheck b10060 || distinguishes numericPairs b10060 || distinguishes (singletonReturnSignature [32]) b10060) = true := by
  rw [baseline10060, Bool.true_or]

def b10061 : Bucket := ([6541, 391, 1562], [[8, 8, 5, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs10061 : b10061.2.all (fun w => decide (numericShortKey w = b10061.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10061 : (mixedCheck b10061 || distinguishes numericPairs b10061) = true := by
  rw [show mixedCheck b10061 = true from (numericMixedCheck_eq b10061).symm.trans (by decide +kernel : numericMixedCheck b10061 = true), Bool.true_or]

private theorem pass10061 : (mixedCheck b10061 || distinguishes numericPairs b10061 || distinguishes (singletonReturnSignature [32]) b10061) = true := by
  rw [baseline10061, Bool.true_or]

def b10062 : Bucket := ([6542, 380, 1479], [[8, 8, 6, 4, 3, 2, 2, 2, 1, 1]])

private theorem hs10062 : b10062.2.all (fun w => decide (numericShortKey w = b10062.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10062 : (mixedCheck b10062 || distinguishes numericPairs b10062) = true := by
  rw [show mixedCheck b10062 = true from (numericMixedCheck_eq b10062).symm.trans (by decide +kernel : numericMixedCheck b10062 = true), Bool.true_or]

private theorem pass10062 : (mixedCheck b10062 || distinguishes numericPairs b10062 || distinguishes (singletonReturnSignature [32]) b10062) = true := by
  rw [baseline10062, Bool.true_or]

def b10063 : Bucket := ([6545, 395, 1590], [[8, 6, 5, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10063 : b10063.2.all (fun w => decide (numericShortKey w = b10063.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10063 : (mixedCheck b10063 || distinguishes numericPairs b10063) = true := by
  rw [show mixedCheck b10063 = true from (numericMixedCheck_eq b10063).symm.trans (by decide +kernel : numericMixedCheck b10063 = true), Bool.true_or]

private theorem pass10063 : (mixedCheck b10063 || distinguishes numericPairs b10063 || distinguishes (singletonReturnSignature [32]) b10063) = true := by
  rw [baseline10063, Bool.true_or]

def b10064 : Bucket := ([6545, 396, 1589], [[10, 9, 4, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs10064 : b10064.2.all (fun w => decide (numericShortKey w = b10064.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10064 : (mixedCheck b10064 || distinguishes numericPairs b10064) = true := by
  rw [show mixedCheck b10064 = true from (numericMixedCheck_eq b10064).symm.trans (by decide +kernel : numericMixedCheck b10064 = true), Bool.true_or]

private theorem pass10064 : (mixedCheck b10064 || distinguishes numericPairs b10064 || distinguishes (singletonReturnSignature [32]) b10064) = true := by
  rw [baseline10064, Bool.true_or]

def b10065 : Bucket := ([6548, 382, 1514], [[9, 8, 6, 5, 2, 2, 2, 1, 1, 1]])

private theorem hs10065 : b10065.2.all (fun w => decide (numericShortKey w = b10065.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10065 : (mixedCheck b10065 || distinguishes numericPairs b10065) = true := by
  rw [show mixedCheck b10065 = true from (numericMixedCheck_eq b10065).symm.trans (by decide +kernel : numericMixedCheck b10065 = true), Bool.true_or]

private theorem pass10065 : (mixedCheck b10065 || distinguishes numericPairs b10065 || distinguishes (singletonReturnSignature [32]) b10065) = true := by
  rw [baseline10065, Bool.true_or]

def b10066 : Bucket := ([6551, 378, 1472], [[8, 8, 6, 4, 3, 3, 2, 1, 1, 1]])

private theorem hs10066 : b10066.2.all (fun w => decide (numericShortKey w = b10066.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10066 : (mixedCheck b10066 || distinguishes numericPairs b10066) = true := by
  rw [show mixedCheck b10066 = true from (numericMixedCheck_eq b10066).symm.trans (by decide +kernel : numericMixedCheck b10066 = true), Bool.true_or]

private theorem pass10066 : (mixedCheck b10066 || distinguishes numericPairs b10066 || distinguishes (singletonReturnSignature [32]) b10066) = true := by
  rw [baseline10066, Bool.true_or]

def b10067 : Bucket := ([6554, 392, 1587], [[9, 7, 6, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs10067 : b10067.2.all (fun w => decide (numericShortKey w = b10067.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10067 : (mixedCheck b10067 || distinguishes numericPairs b10067) = true := by
  rw [show mixedCheck b10067 = true from (numericMixedCheck_eq b10067).symm.trans (by decide +kernel : numericMixedCheck b10067 = true), Bool.true_or]

private theorem pass10067 : (mixedCheck b10067 || distinguishes numericPairs b10067 || distinguishes (singletonReturnSignature [32]) b10067) = true := by
  rw [baseline10067, Bool.true_or]

def b10068 : Bucket := ([6555, 408, 1701], [[12, 5, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10068 : b10068.2.all (fun w => decide (numericShortKey w = b10068.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10068 : (mixedCheck b10068 || distinguishes numericPairs b10068) = true := by
  rw [show mixedCheck b10068 = true from (numericMixedCheck_eq b10068).symm.trans (by decide +kernel : numericMixedCheck b10068 = true), Bool.true_or]

private theorem pass10068 : (mixedCheck b10068 || distinguishes numericPairs b10068 || distinguishes (singletonReturnSignature [32]) b10068) = true := by
  rw [baseline10068, Bool.true_or]

def b10069 : Bucket := ([6558, 396, 1609], [[9, 6, 6, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10069 : b10069.2.all (fun w => decide (numericShortKey w = b10069.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10069 : (mixedCheck b10069 || distinguishes numericPairs b10069) = true := by
  rw [show mixedCheck b10069 = true from (numericMixedCheck_eq b10069).symm.trans (by decide +kernel : numericMixedCheck b10069 = true), Bool.true_or]

private theorem pass10069 : (mixedCheck b10069 || distinguishes numericPairs b10069 || distinguishes (singletonReturnSignature [32]) b10069) = true := by
  rw [baseline10069, Bool.true_or]

def b10070 : Bucket := ([6560, 391, 1565], [[9, 9, 5, 4, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs10070 : b10070.2.all (fun w => decide (numericShortKey w = b10070.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10070 : (mixedCheck b10070 || distinguishes numericPairs b10070) = true := by
  rw [show mixedCheck b10070 = true from (numericMixedCheck_eq b10070).symm.trans (by decide +kernel : numericMixedCheck b10070 = true), Bool.true_or]

private theorem pass10070 : (mixedCheck b10070 || distinguishes numericPairs b10070 || distinguishes (singletonReturnSignature [32]) b10070) = true := by
  rw [baseline10070, Bool.true_or]

def b10071 : Bucket := ([6561, 388, 1574], [[9, 5, 5, 4, 4, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs10071 : b10071.2.all (fun w => decide (numericShortKey w = b10071.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10071 : (mixedCheck b10071 || distinguishes numericPairs b10071) = true := by
  rw [show mixedCheck b10071 = true from (numericMixedCheck_eq b10071).symm.trans (by decide +kernel : numericMixedCheck b10071 = true), Bool.true_or]

private theorem pass10071 : (mixedCheck b10071 || distinguishes numericPairs b10071 || distinguishes (singletonReturnSignature [32]) b10071) = true := by
  rw [baseline10071, Bool.true_or]

def b10072 : Bucket := ([6561, 389, 1557], [[10, 6, 6, 3, 3, 2, 2, 2, 2, 1], [10, 9, 5, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs10072 : b10072.2.all (fun w => decide (numericShortKey w = b10072.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10072 : (mixedCheck b10072 || distinguishes numericPairs b10072) = true := by
  rw [show mixedCheck b10072 = true from (numericMixedCheck_eq b10072).symm.trans (by decide +kernel : numericMixedCheck b10072 = true), Bool.true_or]

private theorem pass10072 : (mixedCheck b10072 || distinguishes numericPairs b10072 || distinguishes (singletonReturnSignature [32]) b10072) = true := by
  rw [baseline10072, Bool.true_or]

def b10073 : Bucket := ([6561, 399, 1655], [[10, 5, 5, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10073 : b10073.2.all (fun w => decide (numericShortKey w = b10073.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10073 : (mixedCheck b10073 || distinguishes numericPairs b10073) = true := by
  rw [show mixedCheck b10073 = true from (numericMixedCheck_eq b10073).symm.trans (by decide +kernel : numericMixedCheck b10073 = true), Bool.true_or]

private theorem pass10073 : (mixedCheck b10073 || distinguishes numericPairs b10073 || distinguishes (singletonReturnSignature [32]) b10073) = true := by
  rw [baseline10073, Bool.true_or]

def b10074 : Bucket := ([6562, 376, 1452], [[9, 7, 7, 4, 3, 2, 2, 2, 1], [9, 8, 5, 4, 3, 3, 3, 1, 1]])

private theorem hs10074 : b10074.2.all (fun w => decide (numericShortKey w = b10074.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10074 : (mixedCheck b10074 || distinguishes numericPairs b10074) = true := by
  rw [show mixedCheck b10074 = true from (numericMixedCheck_eq b10074).symm.trans (by decide +kernel : numericMixedCheck b10074 = true), Bool.true_or]

private theorem pass10074 : (mixedCheck b10074 || distinguishes numericPairs b10074 || distinguishes (singletonReturnSignature [32]) b10074) = true := by
  rw [baseline10074, Bool.true_or]

def b10075 : Bucket := ([6562, 395, 1625], [[11, 5, 5, 5, 3, 2, 2, 1, 1, 1, 1], [11, 7, 5, 4, 4, 1, 1, 1, 1, 1, 1]])

private theorem hs10075 : b10075.2.all (fun w => decide (numericShortKey w = b10075.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10075 : (mixedCheck b10075 || distinguishes numericPairs b10075) = true := by
  rw [show mixedCheck b10075 = true from (numericMixedCheck_eq b10075).symm.trans (by decide +kernel : numericMixedCheck b10075 = true), Bool.true_or]

private theorem pass10075 : (mixedCheck b10075 || distinguishes numericPairs b10075 || distinguishes (singletonReturnSignature [32]) b10075) = true := by
  rw [baseline10075, Bool.true_or]

def b10076 : Bucket := ([6564, 394, 1596], [[9, 8, 5, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs10076 : b10076.2.all (fun w => decide (numericShortKey w = b10076.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10076 : (mixedCheck b10076 || distinguishes numericPairs b10076) = true := by
  rw [show mixedCheck b10076 = true from (numericMixedCheck_eq b10076).symm.trans (by decide +kernel : numericMixedCheck b10076 = true), Bool.true_or]

private theorem pass10076 : (mixedCheck b10076 || distinguishes numericPairs b10076 || distinguishes (singletonReturnSignature [32]) b10076) = true := by
  rw [baseline10076, Bool.true_or]

def b10077 : Bucket := ([6565, 391, 1571], [[8, 7, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs10077 : b10077.2.all (fun w => decide (numericShortKey w = b10077.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10077 : (mixedCheck b10077 || distinguishes numericPairs b10077) = true := by
  rw [show mixedCheck b10077 = true from (numericMixedCheck_eq b10077).symm.trans (by decide +kernel : numericMixedCheck b10077 = true), Bool.true_or]

private theorem pass10077 : (mixedCheck b10077 || distinguishes numericPairs b10077 || distinguishes (singletonReturnSignature [32]) b10077) = true := by
  rw [baseline10077, Bool.true_or]

def b10078 : Bucket := ([6566, 394, 1617], [[10, 5, 5, 5, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10078 : b10078.2.all (fun w => decide (numericShortKey w = b10078.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10078 : (mixedCheck b10078 || distinguishes numericPairs b10078) = true := by
  rw [show mixedCheck b10078 = true from (numericMixedCheck_eq b10078).symm.trans (by decide +kernel : numericMixedCheck b10078 = true), Bool.true_or]

private theorem pass10078 : (mixedCheck b10078 || distinguishes numericPairs b10078 || distinguishes (singletonReturnSignature [32]) b10078) = true := by
  rw [baseline10078, Bool.true_or]

def b10079 : Bucket := ([6567, 383, 1512], [[8, 7, 5, 3, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs10079 : b10079.2.all (fun w => decide (numericShortKey w = b10079.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10079 : (mixedCheck b10079 || distinguishes numericPairs b10079) = true := by
  rw [show mixedCheck b10079 = true from (numericMixedCheck_eq b10079).symm.trans (by decide +kernel : numericMixedCheck b10079 = true), Bool.true_or]

private theorem pass10079 : (mixedCheck b10079 || distinguishes numericPairs b10079 || distinguishes (singletonReturnSignature [32]) b10079) = true := by
  rw [baseline10079, Bool.true_or]

def b10080 : Bucket := ([6569, 382, 1509], [[8, 7, 4, 4, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs10080 : b10080.2.all (fun w => decide (numericShortKey w = b10080.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10080 : (mixedCheck b10080 || distinguishes numericPairs b10080) = true := by
  rw [show mixedCheck b10080 = true from (numericMixedCheck_eq b10080).symm.trans (by decide +kernel : numericMixedCheck b10080 = true), Bool.true_or]

private theorem pass10080 : (mixedCheck b10080 || distinguishes numericPairs b10080 || distinguishes (singletonReturnSignature [32]) b10080) = true := by
  rw [baseline10080, Bool.true_or]

def b10081 : Bucket := ([6569, 394, 1613], [[9, 5, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10081 : b10081.2.all (fun w => decide (numericShortKey w = b10081.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10081 : (mixedCheck b10081 || distinguishes numericPairs b10081) = true := by
  rw [show mixedCheck b10081 = true from (numericMixedCheck_eq b10081).symm.trans (by decide +kernel : numericMixedCheck b10081 = true), Bool.true_or]

private theorem pass10081 : (mixedCheck b10081 || distinguishes numericPairs b10081 || distinguishes (singletonReturnSignature [32]) b10081) = true := by
  rw [baseline10081, Bool.true_or]

def b10082 : Bucket := ([6570, 379, 1468], [[9, 7, 6, 4, 3, 2, 2, 2, 2], [9, 9, 5, 4, 3, 3, 2, 1, 1]])

private theorem hs10082 : b10082.2.all (fun w => decide (numericShortKey w = b10082.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10082 : (mixedCheck b10082 || distinguishes numericPairs b10082) = true := by
  rw [show mixedCheck b10082 = true from (numericMixedCheck_eq b10082).symm.trans (by decide +kernel : numericMixedCheck b10082 = true), Bool.true_or]

private theorem pass10082 : (mixedCheck b10082 || distinguishes numericPairs b10082 || distinguishes (singletonReturnSignature [32]) b10082) = true := by
  rw [baseline10082, Bool.true_or]

def b10083 : Bucket := ([6570, 395, 1617], [[9, 6, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs10083 : b10083.2.all (fun w => decide (numericShortKey w = b10083.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10083 : (mixedCheck b10083 || distinguishes numericPairs b10083) = true := by
  rw [show mixedCheck b10083 = true from (numericMixedCheck_eq b10083).symm.trans (by decide +kernel : numericMixedCheck b10083 = true), Bool.true_or]

private theorem pass10083 : (mixedCheck b10083 || distinguishes numericPairs b10083 || distinguishes (singletonReturnSignature [32]) b10083) = true := by
  rw [baseline10083, Bool.true_or]

def b10084 : Bucket := ([6571, 376, 1462], [[8, 7, 6, 4, 4, 2, 2, 2, 1, 1]])

private theorem hs10084 : b10084.2.all (fun w => decide (numericShortKey w = b10084.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10084 : (mixedCheck b10084 || distinguishes numericPairs b10084) = true := by
  rw [show mixedCheck b10084 = true from (numericMixedCheck_eq b10084).symm.trans (by decide +kernel : numericMixedCheck b10084 = true), Bool.true_or]

private theorem pass10084 : (mixedCheck b10084 || distinguishes numericPairs b10084 || distinguishes (singletonReturnSignature [32]) b10084) = true := by
  rw [baseline10084, Bool.true_or]

def b10085 : Bucket := ([6571, 397, 1634], [[9, 5, 5, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10085 : b10085.2.all (fun w => decide (numericShortKey w = b10085.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10085 : (mixedCheck b10085 || distinguishes numericPairs b10085) = true := by
  rw [show mixedCheck b10085 = true from (numericMixedCheck_eq b10085).symm.trans (by decide +kernel : numericMixedCheck b10085 = true), Bool.true_or]

private theorem pass10085 : (mixedCheck b10085 || distinguishes numericPairs b10085 || distinguishes (singletonReturnSignature [32]) b10085) = true := by
  rw [baseline10085, Bool.true_or]

def b10086 : Bucket := ([6572, 385, 1531], [[9, 6, 4, 4, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs10086 : b10086.2.all (fun w => decide (numericShortKey w = b10086.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10086 : (mixedCheck b10086 || distinguishes numericPairs b10086) = true := by
  rw [show mixedCheck b10086 = true from (numericMixedCheck_eq b10086).symm.trans (by decide +kernel : numericMixedCheck b10086 = true), Bool.true_or]

private theorem pass10086 : (mixedCheck b10086 || distinguishes numericPairs b10086 || distinguishes (singletonReturnSignature [32]) b10086) = true := by
  rw [baseline10086, Bool.true_or]

def b10087 : Bucket := ([6572, 392, 1581], [[8, 6, 5, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10087 : b10087.2.all (fun w => decide (numericShortKey w = b10087.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10087 : (mixedCheck b10087 || distinguishes numericPairs b10087) = true := by
  rw [show mixedCheck b10087 = true from (numericMixedCheck_eq b10087).symm.trans (by decide +kernel : numericMixedCheck b10087 = true), Bool.true_or]

private theorem pass10087 : (mixedCheck b10087 || distinguishes numericPairs b10087 || distinguishes (singletonReturnSignature [32]) b10087) = true := by
  rw [baseline10087, Bool.true_or]

def b10088 : Bucket := ([6574, 377, 1478], [[8, 6, 6, 5, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs10088 : b10088.2.all (fun w => decide (numericShortKey w = b10088.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10088 : (mixedCheck b10088 || distinguishes numericPairs b10088) = true := by
  rw [show mixedCheck b10088 = true from (numericMixedCheck_eq b10088).symm.trans (by decide +kernel : numericMixedCheck b10088 = true), Bool.true_or]

private theorem pass10088 : (mixedCheck b10088 || distinguishes numericPairs b10088 || distinguishes (singletonReturnSignature [32]) b10088) = true := by
  rw [baseline10088, Bool.true_or]

def b10089 : Bucket := ([6574, 380, 1482], [[8, 7, 7, 4, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs10089 : b10089.2.all (fun w => decide (numericShortKey w = b10089.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10089 : (mixedCheck b10089 || distinguishes numericPairs b10089) = true := by
  rw [show mixedCheck b10089 = true from (numericMixedCheck_eq b10089).symm.trans (by decide +kernel : numericMixedCheck b10089 = true), Bool.true_or]

private theorem pass10089 : (mixedCheck b10089 || distinguishes numericPairs b10089 || distinguishes (singletonReturnSignature [32]) b10089) = true := by
  rw [baseline10089, Bool.true_or]

def b10090 : Bucket := ([6574, 396, 1619], [[9, 7, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10090 : b10090.2.all (fun w => decide (numericShortKey w = b10090.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10090 : (mixedCheck b10090 || distinguishes numericPairs b10090) = true := by
  rw [show mixedCheck b10090 = true from (numericMixedCheck_eq b10090).symm.trans (by decide +kernel : numericMixedCheck b10090 = true), Bool.true_or]

private theorem pass10090 : (mixedCheck b10090 || distinguishes numericPairs b10090 || distinguishes (singletonReturnSignature [32]) b10090) = true := by
  rw [baseline10090, Bool.true_or]

def b10091 : Bucket := ([6575, 394, 1601], [[9, 7, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs10091 : b10091.2.all (fun w => decide (numericShortKey w = b10091.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10091 : (mixedCheck b10091 || distinguishes numericPairs b10091) = true := by
  rw [show mixedCheck b10091 = true from (numericMixedCheck_eq b10091).symm.trans (by decide +kernel : numericMixedCheck b10091 = true), Bool.true_or]

private theorem pass10091 : (mixedCheck b10091 || distinguishes numericPairs b10091 || distinguishes (singletonReturnSignature [32]) b10091) = true := by
  rw [baseline10091, Bool.true_or]

def b10092 : Bucket := ([6575, 396, 1609], [[10, 9, 4, 4, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs10092 : b10092.2.all (fun w => decide (numericShortKey w = b10092.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10092 : (mixedCheck b10092 || distinguishes numericPairs b10092) = true := by
  rw [show mixedCheck b10092 = true from (numericMixedCheck_eq b10092).symm.trans (by decide +kernel : numericMixedCheck b10092 = true), Bool.true_or]

private theorem pass10092 : (mixedCheck b10092 || distinguishes numericPairs b10092 || distinguishes (singletonReturnSignature [32]) b10092) = true := by
  rw [baseline10092, Bool.true_or]

def b10093 : Bucket := ([6576, 394, 1596], [[8, 6, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10093 : b10093.2.all (fun w => decide (numericShortKey w = b10093.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10093 : (mixedCheck b10093 || distinguishes numericPairs b10093) = true := by
  rw [show mixedCheck b10093 = true from (numericMixedCheck_eq b10093).symm.trans (by decide +kernel : numericMixedCheck b10093 = true), Bool.true_or]

private theorem pass10093 : (mixedCheck b10093 || distinguishes numericPairs b10093 || distinguishes (singletonReturnSignature [32]) b10093) = true := by
  rw [baseline10093, Bool.true_or]

def b10094 : Bucket := ([6582, 379, 1491], [[8, 6, 6, 4, 4, 2, 2, 2, 1, 1, 1]])

private theorem hs10094 : b10094.2.all (fun w => decide (numericShortKey w = b10094.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10094 : (mixedCheck b10094 || distinguishes numericPairs b10094) = true := by
  rw [show mixedCheck b10094 = true from (numericMixedCheck_eq b10094).symm.trans (by decide +kernel : numericMixedCheck b10094 = true), Bool.true_or]

private theorem pass10094 : (mixedCheck b10094 || distinguishes numericPairs b10094 || distinguishes (singletonReturnSignature [32]) b10094) = true := by
  rw [baseline10094, Bool.true_or]

def b10095 : Bucket := ([6584, 390, 1588], [[9, 5, 4, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs10095 : b10095.2.all (fun w => decide (numericShortKey w = b10095.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10095 : (mixedCheck b10095 || distinguishes numericPairs b10095) = true := by
  rw [show mixedCheck b10095 = true from (numericMixedCheck_eq b10095).symm.trans (by decide +kernel : numericMixedCheck b10095 = true), Bool.true_or]

private theorem pass10095 : (mixedCheck b10095 || distinguishes numericPairs b10095 || distinguishes (singletonReturnSignature [32]) b10095) = true := by
  rw [baseline10095, Bool.true_or]

def b10096 : Bucket := ([6584, 393, 1612], [[9, 5, 5, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10096 : b10096.2.all (fun w => decide (numericShortKey w = b10096.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10096 : (mixedCheck b10096 || distinguishes numericPairs b10096) = true := by
  rw [show mixedCheck b10096 = true from (numericMixedCheck_eq b10096).symm.trans (by decide +kernel : numericMixedCheck b10096 = true), Bool.true_or]

private theorem pass10096 : (mixedCheck b10096 || distinguishes numericPairs b10096 || distinguishes (singletonReturnSignature [32]) b10096) = true := by
  rw [baseline10096, Bool.true_or]

def b10097 : Bucket := ([6584, 394, 1601], [[9, 6, 5, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10097 : b10097.2.all (fun w => decide (numericShortKey w = b10097.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10097 : (mixedCheck b10097 || distinguishes numericPairs b10097) = true := by
  rw [show mixedCheck b10097 = true from (numericMixedCheck_eq b10097).symm.trans (by decide +kernel : numericMixedCheck b10097 = true), Bool.true_or]

private theorem pass10097 : (mixedCheck b10097 || distinguishes numericPairs b10097 || distinguishes (singletonReturnSignature [32]) b10097) = true := by
  rw [baseline10097, Bool.true_or]

def b10098 : Bucket := ([6584, 402, 1641], [[9, 7, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10098 : b10098.2.all (fun w => decide (numericShortKey w = b10098.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10098 : (mixedCheck b10098 || distinguishes numericPairs b10098) = true := by
  rw [show mixedCheck b10098 = true from (numericMixedCheck_eq b10098).symm.trans (by decide +kernel : numericMixedCheck b10098 = true), Bool.true_or]

private theorem pass10098 : (mixedCheck b10098 || distinguishes numericPairs b10098 || distinguishes (singletonReturnSignature [32]) b10098) = true := by
  rw [baseline10098, Bool.true_or]

def b10099 : Bucket := ([6584, 404, 1685], [[11, 5, 5, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10099 : b10099.2.all (fun w => decide (numericShortKey w = b10099.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10099 : (mixedCheck b10099 || distinguishes numericPairs b10099) = true := by
  rw [show mixedCheck b10099 = true from (numericMixedCheck_eq b10099).symm.trans (by decide +kernel : numericMixedCheck b10099 = true), Bool.true_or]

private theorem pass10099 : (mixedCheck b10099 || distinguishes numericPairs b10099 || distinguishes (singletonReturnSignature [32]) b10099) = true := by
  rw [baseline10099, Bool.true_or]

def b10100 : Bucket := ([6587, 394, 1614], [[9, 5, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10100 : b10100.2.all (fun w => decide (numericShortKey w = b10100.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10100 : (mixedCheck b10100 || distinguishes numericPairs b10100) = true := by
  rw [show mixedCheck b10100 = true from (numericMixedCheck_eq b10100).symm.trans (by decide +kernel : numericMixedCheck b10100 = true), Bool.true_or]

private theorem pass10100 : (mixedCheck b10100 || distinguishes numericPairs b10100 || distinguishes (singletonReturnSignature [32]) b10100) = true := by
  rw [baseline10100, Bool.true_or]

def b10101 : Bucket := ([6587, 398, 1637], [[10, 6, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10101 : b10101.2.all (fun w => decide (numericShortKey w = b10101.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10101 : (mixedCheck b10101 || distinguishes numericPairs b10101) = true := by
  rw [show mixedCheck b10101 = true from (numericMixedCheck_eq b10101).symm.trans (by decide +kernel : numericMixedCheck b10101 = true), Bool.true_or]

private theorem pass10101 : (mixedCheck b10101 || distinguishes numericPairs b10101 || distinguishes (singletonReturnSignature [32]) b10101) = true := by
  rw [baseline10101, Bool.true_or]

def b10102 : Bucket := ([6588, 392, 1570], [[8, 7, 6, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs10102 : b10102.2.all (fun w => decide (numericShortKey w = b10102.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10102 : (mixedCheck b10102 || distinguishes numericPairs b10102) = true := by
  rw [show mixedCheck b10102 = true from (numericMixedCheck_eq b10102).symm.trans (by decide +kernel : numericMixedCheck b10102 = true), Bool.true_or]

private theorem pass10102 : (mixedCheck b10102 || distinguishes numericPairs b10102 || distinguishes (singletonReturnSignature [32]) b10102) = true := by
  rw [baseline10102, Bool.true_or]

def b10103 : Bucket := ([6590, 386, 1538], [[9, 7, 7, 4, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs10103 : b10103.2.all (fun w => decide (numericShortKey w = b10103.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10103 : (mixedCheck b10103 || distinguishes numericPairs b10103) = true := by
  rw [show mixedCheck b10103 = true from (numericMixedCheck_eq b10103).symm.trans (by decide +kernel : numericMixedCheck b10103 = true), Bool.true_or]

private theorem pass10103 : (mixedCheck b10103 || distinguishes numericPairs b10103 || distinguishes (singletonReturnSignature [32]) b10103) = true := by
  rw [baseline10103, Bool.true_or]

def b10104 : Bucket := ([6591, 376, 1479], [[9, 6, 5, 5, 3, 3, 3, 1, 1, 1]])

private theorem hs10104 : b10104.2.all (fun w => decide (numericShortKey w = b10104.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10104 : (mixedCheck b10104 || distinguishes numericPairs b10104) = true := by
  rw [show mixedCheck b10104 = true from (numericMixedCheck_eq b10104).symm.trans (by decide +kernel : numericMixedCheck b10104 = true), Bool.true_or]

private theorem pass10104 : (mixedCheck b10104 || distinguishes numericPairs b10104 || distinguishes (singletonReturnSignature [32]) b10104) = true := by
  rw [baseline10104, Bool.true_or]

def b10105 : Bucket := ([6591, 379, 1497], [[9, 8, 5, 5, 4, 2, 1, 1, 1, 1]])

private theorem hs10105 : b10105.2.all (fun w => decide (numericShortKey w = b10105.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10105 : (mixedCheck b10105 || distinguishes numericPairs b10105) = true := by
  rw [show mixedCheck b10105 = true from (numericMixedCheck_eq b10105).symm.trans (by decide +kernel : numericMixedCheck b10105 = true), Bool.true_or]

private theorem pass10105 : (mixedCheck b10105 || distinguishes numericPairs b10105 || distinguishes (singletonReturnSignature [32]) b10105) = true := by
  rw [baseline10105, Bool.true_or]

def b10106 : Bucket := ([6595, 409, 1696], [[11, 6, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10106 : b10106.2.all (fun w => decide (numericShortKey w = b10106.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10106 : (mixedCheck b10106 || distinguishes numericPairs b10106) = true := by
  rw [show mixedCheck b10106 = true from (numericMixedCheck_eq b10106).symm.trans (by decide +kernel : numericMixedCheck b10106 = true), Bool.true_or]

private theorem pass10106 : (mixedCheck b10106 || distinguishes numericPairs b10106 || distinguishes (singletonReturnSignature [32]) b10106) = true := by
  rw [baseline10106, Bool.true_or]

def b10107 : Bucket := ([6596, 383, 1519], [[8, 6, 6, 4, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs10107 : b10107.2.all (fun w => decide (numericShortKey w = b10107.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10107 : (mixedCheck b10107 || distinguishes numericPairs b10107) = true := by
  rw [show mixedCheck b10107 = true from (numericMixedCheck_eq b10107).symm.trans (by decide +kernel : numericMixedCheck b10107 = true), Bool.true_or]

private theorem pass10107 : (mixedCheck b10107 || distinguishes numericPairs b10107 || distinguishes (singletonReturnSignature [32]) b10107) = true := by
  rw [baseline10107, Bool.true_or]

def b10108 : Bucket := ([6596, 386, 1534], [[9, 6, 5, 3, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs10108 : b10108.2.all (fun w => decide (numericShortKey w = b10108.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10108 : (mixedCheck b10108 || distinguishes numericPairs b10108) = true := by
  rw [show mixedCheck b10108 = true from (numericMixedCheck_eq b10108).symm.trans (by decide +kernel : numericMixedCheck b10108 = true), Bool.true_or]

private theorem pass10108 : (mixedCheck b10108 || distinguishes numericPairs b10108 || distinguishes (singletonReturnSignature [32]) b10108) = true := by
  rw [baseline10108, Bool.true_or]

def b10109 : Bucket := ([6596, 405, 1664], [[10, 6, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs10109 : b10109.2.all (fun w => decide (numericShortKey w = b10109.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10109 : (mixedCheck b10109 || distinguishes numericPairs b10109) = true := by
  rw [show mixedCheck b10109 = true from (numericMixedCheck_eq b10109).symm.trans (by decide +kernel : numericMixedCheck b10109 = true), Bool.true_or]

private theorem pass10109 : (mixedCheck b10109 || distinguishes numericPairs b10109 || distinguishes (singletonReturnSignature [32]) b10109) = true := by
  rw [baseline10109, Bool.true_or]

def b10110 : Bucket := ([6597, 370, 1430], [[8, 6, 5, 5, 4, 3, 2, 2, 1, 1]])

private theorem hs10110 : b10110.2.all (fun w => decide (numericShortKey w = b10110.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10110 : (mixedCheck b10110 || distinguishes numericPairs b10110) = true := by
  rw [show mixedCheck b10110 = true from (numericMixedCheck_eq b10110).symm.trans (by decide +kernel : numericMixedCheck b10110 = true), Bool.true_or]

private theorem pass10110 : (mixedCheck b10110 || distinguishes numericPairs b10110 || distinguishes (singletonReturnSignature [32]) b10110) = true := by
  rw [baseline10110, Bool.true_or]

def b10111 : Bucket := ([6597, 379, 1483], [[8, 6, 5, 5, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs10111 : b10111.2.all (fun w => decide (numericShortKey w = b10111.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline10111 : (mixedCheck b10111 || distinguishes numericPairs b10111) = true := by
  rw [show mixedCheck b10111 = true from (numericMixedCheck_eq b10111).symm.trans (by decide +kernel : numericMixedCheck b10111 = true), Bool.true_or]

private theorem pass10111 : (mixedCheck b10111 || distinguishes numericPairs b10111 || distinguishes (singletonReturnSignature [32]) b10111) = true := by
  rw [baseline10111, Bool.true_or]

def chunk78 : List Bucket := [b9984, b9985, b9986, b9987, b9988, b9989, b9990, b9991, b9992, b9993, b9994, b9995, b9996, b9997, b9998, b9999, b10000, b10001, b10002, b10003, b10004, b10005, b10006, b10007, b10008, b10009, b10010, b10011, b10012, b10013, b10014, b10015, b10016, b10017, b10018, b10019, b10020, b10021, b10022, b10023, b10024, b10025, b10026, b10027, b10028, b10029, b10030, b10031, b10032, b10033, b10034, b10035, b10036, b10037, b10038, b10039, b10040, b10041, b10042, b10043, b10044, b10045, b10046, b10047, b10048, b10049, b10050, b10051, b10052, b10053, b10054, b10055, b10056, b10057, b10058, b10059, b10060, b10061, b10062, b10063, b10064, b10065, b10066, b10067, b10068, b10069, b10070, b10071, b10072, b10073, b10074, b10075, b10076, b10077, b10078, b10079, b10080, b10081, b10082, b10083, b10084, b10085, b10086, b10087, b10088, b10089, b10090, b10091, b10092, b10093, b10094, b10095, b10096, b10097, b10098, b10099, b10100, b10101, b10102, b10103, b10104, b10105, b10106, b10107, b10108, b10109, b10110, b10111]

theorem chunk78_checks : chunk78.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnSignature [32]) g) = true := by
  simp only [chunk78, List.all_cons, List.all_nil, Bool.true_and, pass9984, pass9985, pass9986, pass9987, pass9988, pass9989, pass9990, pass9991, pass9992, pass9993, pass9994, pass9995, pass9996, pass9997, pass9998, pass9999, pass10000, pass10001, pass10002, pass10003, pass10004, pass10005, pass10006, pass10007, pass10008, pass10009, pass10010, pass10011, pass10012, pass10013, pass10014, pass10015, pass10016, pass10017, pass10018, pass10019, pass10020, pass10021, pass10022, pass10023, pass10024, pass10025, pass10026, pass10027, pass10028, pass10029, pass10030, pass10031, pass10032, pass10033, pass10034, pass10035, pass10036, pass10037, pass10038, pass10039, pass10040, pass10041, pass10042, pass10043, pass10044, pass10045, pass10046, pass10047, pass10048, pass10049, pass10050, pass10051, pass10052, pass10053, pass10054, pass10055, pass10056, pass10057, pass10058, pass10059, pass10060, pass10061, pass10062, pass10063, pass10064, pass10065, pass10066, pass10067, pass10068, pass10069, pass10070, pass10071, pass10072, pass10073, pass10074, pass10075, pass10076, pass10077, pass10078, pass10079, pass10080, pass10081, pass10082, pass10083, pass10084, pass10085, pass10086, pass10087, pass10088, pass10089, pass10090, pass10091, pass10092, pass10093, pass10094, pass10095, pass10096, pass10097, pass10098, pass10099, pass10100, pass10101, pass10102, pass10103, pass10104, pass10105, pass10106, pass10107, pass10108, pass10109, pass10110, pass10111]

theorem chunk78_keys : chunk78.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk78, List.all_cons, List.all_nil, Bool.true_and, hs9984, hs9985, hs9986, hs9987, hs9988, hs9989, hs9990, hs9991, hs9992, hs9993, hs9994, hs9995, hs9996, hs9997, hs9998, hs9999, hs10000, hs10001, hs10002, hs10003, hs10004, hs10005, hs10006, hs10007, hs10008, hs10009, hs10010, hs10011, hs10012, hs10013, hs10014, hs10015, hs10016, hs10017, hs10018, hs10019, hs10020, hs10021, hs10022, hs10023, hs10024, hs10025, hs10026, hs10027, hs10028, hs10029, hs10030, hs10031, hs10032, hs10033, hs10034, hs10035, hs10036, hs10037, hs10038, hs10039, hs10040, hs10041, hs10042, hs10043, hs10044, hs10045, hs10046, hs10047, hs10048, hs10049, hs10050, hs10051, hs10052, hs10053, hs10054, hs10055, hs10056, hs10057, hs10058, hs10059, hs10060, hs10061, hs10062, hs10063, hs10064, hs10065, hs10066, hs10067, hs10068, hs10069, hs10070, hs10071, hs10072, hs10073, hs10074, hs10075, hs10076, hs10077, hs10078, hs10079, hs10080, hs10081, hs10082, hs10083, hs10084, hs10085, hs10086, hs10087, hs10088, hs10089, hs10090, hs10091, hs10092, hs10093, hs10094, hs10095, hs10096, hs10097, hs10098, hs10099, hs10100, hs10101, hs10102, hs10103, hs10104, hs10105, hs10106, hs10107, hs10108, hs10109, hs10110, hs10111]

end AllDiagrams.NumericCompact37
