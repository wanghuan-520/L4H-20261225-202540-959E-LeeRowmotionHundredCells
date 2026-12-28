import Area38Feature

import ListCornerPeriodComparison

import MemoKey

namespace AllDiagrams.NumericCompact38

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b8960 : Bucket := ([5786, 426, 1739], [[11, 6, 6, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8960 : b8960.2.all (fun w => decide (numericShortKey w = b8960.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8960 : (mixedCheck b8960 || distinguishes numericPairs b8960) = true := by
  rw [show mixedCheck b8960 = true from (numericMixedCheck_eq b8960).symm.trans (by decide +kernel : numericMixedCheck b8960 = true), Bool.true_or]

private theorem pass8960 : (mixedCheck b8960 || distinguishes numericPairs b8960 || distinguishes area38Feature b8960) = true := by
  rw [baseline8960, Bool.true_or]

def b8961 : Bucket := ([5787, 379, 1403], [[8, 8, 5, 4, 4, 4, 3, 1, 1]])

private theorem hs8961 : b8961.2.all (fun w => decide (numericShortKey w = b8961.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8961 : (mixedCheck b8961 || distinguishes numericPairs b8961) = true := by
  rw [show mixedCheck b8961 = true from (numericMixedCheck_eq b8961).symm.trans (by decide +kernel : numericMixedCheck b8961 = true), Bool.true_or]

private theorem pass8961 : (mixedCheck b8961 || distinguishes numericPairs b8961 || distinguishes area38Feature b8961) = true := by
  rw [baseline8961, Bool.true_or]

def b8962 : Bucket := ([5787, 399, 1565], [[8, 5, 4, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs8962 : b8962.2.all (fun w => decide (numericShortKey w = b8962.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8962 : (mixedCheck b8962 || distinguishes numericPairs b8962) = true := by
  rw [show mixedCheck b8962 = true from (numericMixedCheck_eq b8962).symm.trans (by decide +kernel : numericMixedCheck b8962 = true), Bool.true_or]

private theorem pass8962 : (mixedCheck b8962 || distinguishes numericPairs b8962 || distinguishes area38Feature b8962) = true := by
  rw [baseline8962, Bool.true_or]

def b8963 : Bucket := ([5787, 411, 1587], [[9, 8, 7, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8963 : b8963.2.all (fun w => decide (numericShortKey w = b8963.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8963 : (mixedCheck b8963 || distinguishes numericPairs b8963) = true := by
  rw [show mixedCheck b8963 = true from (numericMixedCheck_eq b8963).symm.trans (by decide +kernel : numericMixedCheck b8963 = true), Bool.true_or]

private theorem pass8963 : (mixedCheck b8963 || distinguishes numericPairs b8963 || distinguishes area38Feature b8963) = true := by
  rw [baseline8963, Bool.true_or]

def b8964 : Bucket := ([5787, 411, 1601], [[11, 11, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8964 : b8964.2.all (fun w => decide (numericShortKey w = b8964.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8964 : (mixedCheck b8964 || distinguishes numericPairs b8964) = true := by
  rw [show mixedCheck b8964 = true from (numericMixedCheck_eq b8964).symm.trans (by decide +kernel : numericMixedCheck b8964 = true), Bool.true_or]

private theorem pass8964 : (mixedCheck b8964 || distinguishes numericPairs b8964 || distinguishes area38Feature b8964) = true := by
  rw [baseline8964, Bool.true_or]

def b8965 : Bucket := ([5787, 411, 1610], [[8, 6, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8965 : b8965.2.all (fun w => decide (numericShortKey w = b8965.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8965 : (mixedCheck b8965 || distinguishes numericPairs b8965) = true := by
  rw [show mixedCheck b8965 = true from (numericMixedCheck_eq b8965).symm.trans (by decide +kernel : numericMixedCheck b8965 = true), Bool.true_or]

private theorem pass8965 : (mixedCheck b8965 || distinguishes numericPairs b8965 || distinguishes area38Feature b8965) = true := by
  rw [baseline8965, Bool.true_or]

def b8966 : Bucket := ([5788, 375, 1377], [[8, 6, 6, 4, 4, 3, 3, 3, 1]])

private theorem hs8966 : b8966.2.all (fun w => decide (numericShortKey w = b8966.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8966 : (mixedCheck b8966 || distinguishes numericPairs b8966) = true := by
  rw [show mixedCheck b8966 = true from (numericMixedCheck_eq b8966).symm.trans (by decide +kernel : numericMixedCheck b8966 = true), Bool.true_or]

private theorem pass8966 : (mixedCheck b8966 || distinguishes numericPairs b8966 || distinguishes area38Feature b8966) = true := by
  rw [baseline8966, Bool.true_or]

def b8967 : Bucket := ([5788, 380, 1417], [[7, 7, 6, 4, 4, 4, 2, 2, 1, 1]])

private theorem hs8967 : b8967.2.all (fun w => decide (numericShortKey w = b8967.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8967 : (mixedCheck b8967 || distinguishes numericPairs b8967) = true := by
  rw [show mixedCheck b8967 = true from (numericMixedCheck_eq b8967).symm.trans (by decide +kernel : numericMixedCheck b8967 = true), Bool.true_or]

private theorem pass8967 : (mixedCheck b8967 || distinguishes numericPairs b8967 || distinguishes area38Feature b8967) = true := by
  rw [baseline8967, Bool.true_or]

def b8968 : Bucket := ([5788, 385, 1448], [[7, 7, 6, 6, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs8968 : b8968.2.all (fun w => decide (numericShortKey w = b8968.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8968 : (mixedCheck b8968 || distinguishes numericPairs b8968) = true := by
  rw [show mixedCheck b8968 = true from (numericMixedCheck_eq b8968).symm.trans (by decide +kernel : numericMixedCheck b8968 = true), Bool.true_or]

private theorem pass8968 : (mixedCheck b8968 || distinguishes numericPairs b8968 || distinguishes area38Feature b8968) = true := by
  rw [baseline8968, Bool.true_or]

def b8969 : Bucket := ([5788, 389, 1495], [[7, 5, 5, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs8969 : b8969.2.all (fun w => decide (numericShortKey w = b8969.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8969 : (mixedCheck b8969 || distinguishes numericPairs b8969) = true := by
  rw [show mixedCheck b8969 = true from (numericMixedCheck_eq b8969).symm.trans (by decide +kernel : numericMixedCheck b8969 = true), Bool.true_or]

private theorem pass8969 : (mixedCheck b8969 || distinguishes numericPairs b8969 || distinguishes area38Feature b8969) = true := by
  rw [baseline8969, Bool.true_or]

def b8970 : Bucket := ([5788, 392, 1491], [[7, 5, 5, 5, 3, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs8970 : b8970.2.all (fun w => decide (numericShortKey w = b8970.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8970 : (mixedCheck b8970 || distinguishes numericPairs b8970) = true := by
  rw [show mixedCheck b8970 = true from (numericMixedCheck_eq b8970).symm.trans (by decide +kernel : numericMixedCheck b8970 = true), Bool.true_or]

private theorem pass8970 : (mixedCheck b8970 || distinguishes numericPairs b8970 || distinguishes area38Feature b8970) = true := by
  rw [baseline8970, Bool.true_or]

def b8971 : Bucket := ([5788, 415, 1685], [[11, 4, 4, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs8971 : b8971.2.all (fun w => decide (numericShortKey w = b8971.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8971 : (mixedCheck b8971 || distinguishes numericPairs b8971) = true := by
  rw [show mixedCheck b8971 = true from (numericMixedCheck_eq b8971).symm.trans (by decide +kernel : numericMixedCheck b8971 = true), Bool.true_or]

private theorem pass8971 : (mixedCheck b8971 || distinguishes numericPairs b8971 || distinguishes area38Feature b8971) = true := by
  rw [baseline8971, Bool.true_or]

def b8972 : Bucket := ([5788, 429, 1768], [[12, 6, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8972 : b8972.2.all (fun w => decide (numericShortKey w = b8972.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8972 : (mixedCheck b8972 || distinguishes numericPairs b8972) = true := by
  rw [show mixedCheck b8972 = true from (numericMixedCheck_eq b8972).symm.trans (by decide +kernel : numericMixedCheck b8972 = true), Bool.true_or]

private theorem pass8972 : (mixedCheck b8972 || distinguishes numericPairs b8972 || distinguishes area38Feature b8972) = true := by
  rw [baseline8972, Bool.true_or]

def b8973 : Bucket := ([5789, 396, 1511], [[9, 6, 4, 3, 2, 2, 2, 2, 2, 2, 2, 2], [9, 6, 6, 5, 2, 2, 2, 2, 2, 2]])

private theorem hs8973 : b8973.2.all (fun w => decide (numericShortKey w = b8973.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8973 : (mixedCheck b8973 || distinguishes numericPairs b8973) = true := by
  have pass : numericMixedCheck b8973 = true :=
    numericMixedCheck_of_doubleton (a := [9, 6, 4, 3, 2, 2, 2, 2, 2, 2, 2, 2]) (b := [9, 6, 6, 5, 2, 2, 2, 2, 2, 2]) rfl
      (numericEmptyRows_ne_of_list_corner_return [9, 6, 4, 3, 2, 2, 2, 2, 2, 2, 2, 2] [9, 6, 6, 5, 2, 2, 2, 2, 2, 2] 61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  rw [← numericMixedCheck_eq b8973, pass, Bool.true_or]

private theorem pass8973 : (mixedCheck b8973 || distinguishes numericPairs b8973 || distinguishes area38Feature b8973) = true := by
  rw [baseline8973, Bool.true_or]

def b8974 : Bucket := ([5789, 411, 1615], [[8, 5, 5, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8974 : b8974.2.all (fun w => decide (numericShortKey w = b8974.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8974 : (mixedCheck b8974 || distinguishes numericPairs b8974) = true := by
  rw [show mixedCheck b8974 = true from (numericMixedCheck_eq b8974).symm.trans (by decide +kernel : numericMixedCheck b8974 = true), Bool.true_or]

private theorem pass8974 : (mixedCheck b8974 || distinguishes numericPairs b8974 || distinguishes area38Feature b8974) = true := by
  rw [baseline8974, Bool.true_or]

def b8975 : Bucket := ([5789, 427, 1743], [[12, 8, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8975 : b8975.2.all (fun w => decide (numericShortKey w = b8975.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8975 : (mixedCheck b8975 || distinguishes numericPairs b8975) = true := by
  rw [show mixedCheck b8975 = true from (numericMixedCheck_eq b8975).symm.trans (by decide +kernel : numericMixedCheck b8975 = true), Bool.true_or]

private theorem pass8975 : (mixedCheck b8975 || distinguishes numericPairs b8975 || distinguishes area38Feature b8975) = true := by
  rw [baseline8975, Bool.true_or]

def b8976 : Bucket := ([5789, 432, 1782], [[13, 5, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8976 : b8976.2.all (fun w => decide (numericShortKey w = b8976.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8976 : (mixedCheck b8976 || distinguishes numericPairs b8976) = true := by
  rw [show mixedCheck b8976 = true from (numericMixedCheck_eq b8976).symm.trans (by decide +kernel : numericMixedCheck b8976 = true), Bool.true_or]

private theorem pass8976 : (mixedCheck b8976 || distinguishes numericPairs b8976 || distinguishes area38Feature b8976) = true := by
  rw [baseline8976, Bool.true_or]

def b8977 : Bucket := ([5790, 383, 1429], [[7, 7, 5, 5, 3, 3, 3, 2, 2, 1]])

private theorem hs8977 : b8977.2.all (fun w => decide (numericShortKey w = b8977.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8977 : (mixedCheck b8977 || distinguishes numericPairs b8977) = true := by
  rw [show mixedCheck b8977 = true from (numericMixedCheck_eq b8977).symm.trans (by decide +kernel : numericMixedCheck b8977 = true), Bool.true_or]

private theorem pass8977 : (mixedCheck b8977 || distinguishes numericPairs b8977 || distinguishes area38Feature b8977) = true := by
  rw [baseline8977, Bool.true_or]

def b8978 : Bucket := ([5790, 393, 1513], [[7, 5, 4, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs8978 : b8978.2.all (fun w => decide (numericShortKey w = b8978.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8978 : (mixedCheck b8978 || distinguishes numericPairs b8978) = true := by
  rw [show mixedCheck b8978 = true from (numericMixedCheck_eq b8978).symm.trans (by decide +kernel : numericMixedCheck b8978 = true), Bool.true_or]

private theorem pass8978 : (mixedCheck b8978 || distinguishes numericPairs b8978 || distinguishes area38Feature b8978) = true := by
  rw [baseline8978, Bool.true_or]

def b8979 : Bucket := ([5790, 431, 1770], [[13, 8, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8979 : b8979.2.all (fun w => decide (numericShortKey w = b8979.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8979 : (mixedCheck b8979 || distinguishes numericPairs b8979) = true := by
  rw [show mixedCheck b8979 = true from (numericMixedCheck_eq b8979).symm.trans (by decide +kernel : numericMixedCheck b8979 = true), Bool.true_or]

private theorem pass8979 : (mixedCheck b8979 || distinguishes numericPairs b8979 || distinguishes area38Feature b8979) = true := by
  rw [baseline8979, Bool.true_or]

def b8980 : Bucket := ([5791, 381, 1430], [[7, 6, 4, 4, 4, 3, 3, 2, 2, 2, 1]])

private theorem hs8980 : b8980.2.all (fun w => decide (numericShortKey w = b8980.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8980 : (mixedCheck b8980 || distinguishes numericPairs b8980) = true := by
  rw [show mixedCheck b8980 = true from (numericMixedCheck_eq b8980).symm.trans (by decide +kernel : numericMixedCheck b8980 = true), Bool.true_or]

private theorem pass8980 : (mixedCheck b8980 || distinguishes numericPairs b8980 || distinguishes area38Feature b8980) = true := by
  rw [baseline8980, Bool.true_or]

def b8981 : Bucket := ([5791, 406, 1623], [[8, 6, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs8981 : b8981.2.all (fun w => decide (numericShortKey w = b8981.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8981 : (mixedCheck b8981 || distinguishes numericPairs b8981) = true := by
  rw [show mixedCheck b8981 = true from (numericMixedCheck_eq b8981).symm.trans (by decide +kernel : numericMixedCheck b8981 = true), Bool.true_or]

private theorem pass8981 : (mixedCheck b8981 || distinguishes numericPairs b8981 || distinguishes area38Feature b8981) = true := by
  rw [baseline8981, Bool.true_or]

def b8982 : Bucket := ([5791, 419, 1690], [[10, 6, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8982 : b8982.2.all (fun w => decide (numericShortKey w = b8982.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8982 : (mixedCheck b8982 || distinguishes numericPairs b8982) = true := by
  rw [show mixedCheck b8982 = true from (numericMixedCheck_eq b8982).symm.trans (by decide +kernel : numericMixedCheck b8982 = true), Bool.true_or]

private theorem pass8982 : (mixedCheck b8982 || distinguishes numericPairs b8982 || distinguishes area38Feature b8982) = true := by
  rw [baseline8982, Bool.true_or]

def b8983 : Bucket := ([5791, 423, 1733], [[10, 7, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8983 : b8983.2.all (fun w => decide (numericShortKey w = b8983.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8983 : (mixedCheck b8983 || distinguishes numericPairs b8983) = true := by
  rw [show mixedCheck b8983 = true from (numericMixedCheck_eq b8983).symm.trans (by decide +kernel : numericMixedCheck b8983 = true), Bool.true_or]

private theorem pass8983 : (mixedCheck b8983 || distinguishes numericPairs b8983 || distinguishes area38Feature b8983) = true := by
  rw [baseline8983, Bool.true_or]

def b8984 : Bucket := ([5791, 424, 1694], [[10, 8, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8984 : b8984.2.all (fun w => decide (numericShortKey w = b8984.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8984 : (mixedCheck b8984 || distinguishes numericPairs b8984) = true := by
  rw [show mixedCheck b8984 = true from (numericMixedCheck_eq b8984).symm.trans (by decide +kernel : numericMixedCheck b8984 = true), Bool.true_or]

private theorem pass8984 : (mixedCheck b8984 || distinguishes numericPairs b8984 || distinguishes area38Feature b8984) = true := by
  rw [baseline8984, Bool.true_or]

def b8985 : Bucket := ([5792, 378, 1412], [[8, 7, 7, 5, 5, 2, 1, 1, 1, 1]])

private theorem hs8985 : b8985.2.all (fun w => decide (numericShortKey w = b8985.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8985 : (mixedCheck b8985 || distinguishes numericPairs b8985) = true := by
  rw [show mixedCheck b8985 = true from (numericMixedCheck_eq b8985).symm.trans (by decide +kernel : numericMixedCheck b8985 = true), Bool.true_or]

private theorem pass8985 : (mixedCheck b8985 || distinguishes numericPairs b8985 || distinguishes area38Feature b8985) = true := by
  rw [baseline8985, Bool.true_or]

def b8986 : Bucket := ([5792, 407, 1564], [[7, 7, 6, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8986 : b8986.2.all (fun w => decide (numericShortKey w = b8986.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8986 : (mixedCheck b8986 || distinguishes numericPairs b8986) = true := by
  rw [show mixedCheck b8986 = true from (numericMixedCheck_eq b8986).symm.trans (by decide +kernel : numericMixedCheck b8986 = true), Bool.true_or]

private theorem pass8986 : (mixedCheck b8986 || distinguishes numericPairs b8986 || distinguishes area38Feature b8986) = true := by
  rw [baseline8986, Bool.true_or]

def b8987 : Bucket := ([5792, 420, 1686], [[9, 8, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8987 : b8987.2.all (fun w => decide (numericShortKey w = b8987.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8987 : (mixedCheck b8987 || distinguishes numericPairs b8987) = true := by
  rw [show mixedCheck b8987 = true from (numericMixedCheck_eq b8987).symm.trans (by decide +kernel : numericMixedCheck b8987 = true), Bool.true_or]

private theorem pass8987 : (mixedCheck b8987 || distinguishes numericPairs b8987 || distinguishes area38Feature b8987) = true := by
  rw [baseline8987, Bool.true_or]

def b8988 : Bucket := ([5793, 405, 1629], [[9, 5, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs8988 : b8988.2.all (fun w => decide (numericShortKey w = b8988.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8988 : (mixedCheck b8988 || distinguishes numericPairs b8988) = true := by
  rw [show mixedCheck b8988 = true from (numericMixedCheck_eq b8988).symm.trans (by decide +kernel : numericMixedCheck b8988 = true), Bool.true_or]

private theorem pass8988 : (mixedCheck b8988 || distinguishes numericPairs b8988 || distinguishes area38Feature b8988) = true := by
  rw [baseline8988, Bool.true_or]

def b8989 : Bucket := ([5793, 429, 1789], [[12, 5, 5, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8989 : b8989.2.all (fun w => decide (numericShortKey w = b8989.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8989 : (mixedCheck b8989 || distinguishes numericPairs b8989) = true := by
  rw [show mixedCheck b8989 = true from (numericMixedCheck_eq b8989).symm.trans (by decide +kernel : numericMixedCheck b8989 = true), Bool.true_or]

private theorem pass8989 : (mixedCheck b8989 || distinguishes numericPairs b8989 || distinguishes area38Feature b8989) = true := by
  rw [baseline8989, Bool.true_or]

def b8990 : Bucket := ([5794, 379, 1412], [[7, 7, 6, 5, 4, 3, 3, 1, 1, 1]])

private theorem hs8990 : b8990.2.all (fun w => decide (numericShortKey w = b8990.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8990 : (mixedCheck b8990 || distinguishes numericPairs b8990) = true := by
  rw [show mixedCheck b8990 = true from (numericMixedCheck_eq b8990).symm.trans (by decide +kernel : numericMixedCheck b8990 = true), Bool.true_or]

private theorem pass8990 : (mixedCheck b8990 || distinguishes numericPairs b8990 || distinguishes area38Feature b8990) = true := by
  rw [baseline8990, Bool.true_or]

def b8991 : Bucket := ([5794, 389, 1467], [[7, 6, 5, 5, 5, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8991 : b8991.2.all (fun w => decide (numericShortKey w = b8991.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8991 : (mixedCheck b8991 || distinguishes numericPairs b8991) = true := by
  rw [show mixedCheck b8991 = true from (numericMixedCheck_eq b8991).symm.trans (by decide +kernel : numericMixedCheck b8991 = true), Bool.true_or]

private theorem pass8991 : (mixedCheck b8991 || distinguishes numericPairs b8991 || distinguishes area38Feature b8991) = true := by
  rw [baseline8991, Bool.true_or]

def b8992 : Bucket := ([5794, 399, 1543], [[9, 8, 6, 6, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8992 : b8992.2.all (fun w => decide (numericShortKey w = b8992.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8992 : (mixedCheck b8992 || distinguishes numericPairs b8992) = true := by
  rw [show mixedCheck b8992 = true from (numericMixedCheck_eq b8992).symm.trans (by decide +kernel : numericMixedCheck b8992 = true), Bool.true_or]

private theorem pass8992 : (mixedCheck b8992 || distinguishes numericPairs b8992 || distinguishes area38Feature b8992) = true := by
  rw [baseline8992, Bool.true_or]

def b8993 : Bucket := ([5794, 412, 1643], [[9, 7, 5, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs8993 : b8993.2.all (fun w => decide (numericShortKey w = b8993.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8993 : (mixedCheck b8993 || distinguishes numericPairs b8993) = true := by
  rw [show mixedCheck b8993 = true from (numericMixedCheck_eq b8993).symm.trans (by decide +kernel : numericMixedCheck b8993 = true), Bool.true_or]

private theorem pass8993 : (mixedCheck b8993 || distinguishes numericPairs b8993 || distinguishes area38Feature b8993) = true := by
  rw [baseline8993, Bool.true_or]

def b8994 : Bucket := ([5795, 373, 1373], [[7, 6, 5, 4, 4, 4, 3, 2, 2, 1]])

private theorem hs8994 : b8994.2.all (fun w => decide (numericShortKey w = b8994.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8994 : (mixedCheck b8994 || distinguishes numericPairs b8994) = true := by
  rw [show mixedCheck b8994 = true from (numericMixedCheck_eq b8994).symm.trans (by decide +kernel : numericMixedCheck b8994 = true), Bool.true_or]

private theorem pass8994 : (mixedCheck b8994 || distinguishes numericPairs b8994 || distinguishes area38Feature b8994) = true := by
  rw [baseline8994, Bool.true_or]

def b8995 : Bucket := ([5795, 405, 1601], [[9, 6, 6, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8995 : b8995.2.all (fun w => decide (numericShortKey w = b8995.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8995 : (mixedCheck b8995 || distinguishes numericPairs b8995) = true := by
  rw [show mixedCheck b8995 = true from (numericMixedCheck_eq b8995).symm.trans (by decide +kernel : numericMixedCheck b8995 = true), Bool.true_or]

private theorem pass8995 : (mixedCheck b8995 || distinguishes numericPairs b8995 || distinguishes area38Feature b8995) = true := by
  rw [baseline8995, Bool.true_or]

def b8996 : Bucket := ([5795, 423, 1721], [[12, 9, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8996 : b8996.2.all (fun w => decide (numericShortKey w = b8996.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8996 : (mixedCheck b8996 || distinguishes numericPairs b8996) = true := by
  rw [show mixedCheck b8996 = true from (numericMixedCheck_eq b8996).symm.trans (by decide +kernel : numericMixedCheck b8996 = true), Bool.true_or]

private theorem pass8996 : (mixedCheck b8996 || distinguishes numericPairs b8996 || distinguishes area38Feature b8996) = true := by
  rw [baseline8996, Bool.true_or]

def b8997 : Bucket := ([5795, 433, 1785], [[14, 5, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], [14, 7, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8997 : b8997.2.all (fun w => decide (numericShortKey w = b8997.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8997 : (mixedCheck b8997 || distinguishes numericPairs b8997) = true := by
  rw [show mixedCheck b8997 = true from (numericMixedCheck_eq b8997).symm.trans (by decide +kernel : numericMixedCheck b8997 = true), Bool.true_or]

private theorem pass8997 : (mixedCheck b8997 || distinguishes numericPairs b8997 || distinguishes area38Feature b8997) = true := by
  rw [baseline8997, Bool.true_or]

def b8998 : Bucket := ([5796, 391, 1508], [[9, 7, 7, 6, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs8998 : b8998.2.all (fun w => decide (numericShortKey w = b8998.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8998 : (mixedCheck b8998 || distinguishes numericPairs b8998) = true := by
  rw [show mixedCheck b8998 = true from (numericMixedCheck_eq b8998).symm.trans (by decide +kernel : numericMixedCheck b8998 = true), Bool.true_or]

private theorem pass8998 : (mixedCheck b8998 || distinguishes numericPairs b8998 || distinguishes area38Feature b8998) = true := by
  rw [baseline8998, Bool.true_or]

def b8999 : Bucket := ([5796, 406, 1620], [[10, 5, 4, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs8999 : b8999.2.all (fun w => decide (numericShortKey w = b8999.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline8999 : (mixedCheck b8999 || distinguishes numericPairs b8999) = true := by
  rw [show mixedCheck b8999 = true from (numericMixedCheck_eq b8999).symm.trans (by decide +kernel : numericMixedCheck b8999 = true), Bool.true_or]

private theorem pass8999 : (mixedCheck b8999 || distinguishes numericPairs b8999 || distinguishes area38Feature b8999) = true := by
  rw [baseline8999, Bool.true_or]

def b9000 : Bucket := ([5796, 414, 1632], [[9, 5, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9000 : b9000.2.all (fun w => decide (numericShortKey w = b9000.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9000 : (mixedCheck b9000 || distinguishes numericPairs b9000) = true := by
  rw [show mixedCheck b9000 = true from (numericMixedCheck_eq b9000).symm.trans (by decide +kernel : numericMixedCheck b9000 = true), Bool.true_or]

private theorem pass9000 : (mixedCheck b9000 || distinguishes numericPairs b9000 || distinguishes area38Feature b9000) = true := by
  rw [baseline9000, Bool.true_or]

def b9001 : Bucket := ([5798, 381, 1444], [[8, 5, 4, 4, 3, 3, 3, 3, 2, 2, 1]])

private theorem hs9001 : b9001.2.all (fun w => decide (numericShortKey w = b9001.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9001 : (mixedCheck b9001 || distinguishes numericPairs b9001) = true := by
  rw [show mixedCheck b9001 = true from (numericMixedCheck_eq b9001).symm.trans (by decide +kernel : numericMixedCheck b9001 = true), Bool.true_or]

private theorem pass9001 : (mixedCheck b9001 || distinguishes numericPairs b9001 || distinguishes area38Feature b9001) = true := by
  rw [baseline9001, Bool.true_or]

def b9002 : Bucket := ([5798, 402, 1562], [[7, 6, 5, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs9002 : b9002.2.all (fun w => decide (numericShortKey w = b9002.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9002 : (mixedCheck b9002 || distinguishes numericPairs b9002) = true := by
  rw [show mixedCheck b9002 = true from (numericMixedCheck_eq b9002).symm.trans (by decide +kernel : numericMixedCheck b9002 = true), Bool.true_or]

private theorem pass9002 : (mixedCheck b9002 || distinguishes numericPairs b9002 || distinguishes area38Feature b9002) = true := by
  rw [baseline9002, Bool.true_or]

def b9003 : Bucket := ([5799, 416, 1648], [[10, 9, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs9003 : b9003.2.all (fun w => decide (numericShortKey w = b9003.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9003 : (mixedCheck b9003 || distinguishes numericPairs b9003) = true := by
  rw [show mixedCheck b9003 = true from (numericMixedCheck_eq b9003).symm.trans (by decide +kernel : numericMixedCheck b9003 = true), Bool.true_or]

private theorem pass9003 : (mixedCheck b9003 || distinguishes numericPairs b9003 || distinguishes area38Feature b9003) = true := by
  rw [baseline9003, Bool.true_or]

def b9004 : Bucket := ([5800, 399, 1517], [[9, 6, 6, 3, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs9004 : b9004.2.all (fun w => decide (numericShortKey w = b9004.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9004 : (mixedCheck b9004 || distinguishes numericPairs b9004) = true := by
  rw [show mixedCheck b9004 = true from (numericMixedCheck_eq b9004).symm.trans (by decide +kernel : numericMixedCheck b9004 = true), Bool.true_or]

private theorem pass9004 : (mixedCheck b9004 || distinguishes numericPairs b9004 || distinguishes area38Feature b9004) = true := by
  rw [baseline9004, Bool.true_or]

def b9005 : Bucket := ([5800, 399, 1534], [[8, 7, 4, 4, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs9005 : b9005.2.all (fun w => decide (numericShortKey w = b9005.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9005 : (mixedCheck b9005 || distinguishes numericPairs b9005) = true := by
  rw [show mixedCheck b9005 = true from (numericMixedCheck_eq b9005).symm.trans (by decide +kernel : numericMixedCheck b9005 = true), Bool.true_or]

private theorem pass9005 : (mixedCheck b9005 || distinguishes numericPairs b9005 || distinguishes area38Feature b9005) = true := by
  rw [baseline9005, Bool.true_or]

def b9006 : Bucket := ([5800, 407, 1582], [[7, 7, 5, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9006 : b9006.2.all (fun w => decide (numericShortKey w = b9006.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9006 : (mixedCheck b9006 || distinguishes numericPairs b9006) = true := by
  rw [show mixedCheck b9006 = true from (numericMixedCheck_eq b9006).symm.trans (by decide +kernel : numericMixedCheck b9006 = true), Bool.true_or]

private theorem pass9006 : (mixedCheck b9006 || distinguishes numericPairs b9006 || distinguishes area38Feature b9006) = true := by
  rw [baseline9006, Bool.true_or]

def b9007 : Bucket := ([5801, 409, 1575], [[7, 7, 5, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9007 : b9007.2.all (fun w => decide (numericShortKey w = b9007.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9007 : (mixedCheck b9007 || distinguishes numericPairs b9007) = true := by
  rw [show mixedCheck b9007 = true from (numericMixedCheck_eq b9007).symm.trans (by decide +kernel : numericMixedCheck b9007 = true), Bool.true_or]

private theorem pass9007 : (mixedCheck b9007 || distinguishes numericPairs b9007 || distinguishes area38Feature b9007) = true := by
  rw [baseline9007, Bool.true_or]

def b9008 : Bucket := ([5802, 371, 1366], [[8, 6, 6, 5, 4, 4, 3, 1, 1]])

private theorem hs9008 : b9008.2.all (fun w => decide (numericShortKey w = b9008.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9008 : (mixedCheck b9008 || distinguishes numericPairs b9008) = true := by
  rw [show mixedCheck b9008 = true from (numericMixedCheck_eq b9008).symm.trans (by decide +kernel : numericMixedCheck b9008 = true), Bool.true_or]

private theorem pass9008 : (mixedCheck b9008 || distinguishes numericPairs b9008 || distinguishes area38Feature b9008) = true := by
  rw [baseline9008, Bool.true_or]

def b9009 : Bucket := ([5803, 380, 1435], [[7, 5, 5, 4, 4, 4, 3, 2, 1, 1, 1, 1]])

private theorem hs9009 : b9009.2.all (fun w => decide (numericShortKey w = b9009.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9009 : (mixedCheck b9009 || distinguishes numericPairs b9009) = true := by
  rw [show mixedCheck b9009 = true from (numericMixedCheck_eq b9009).symm.trans (by decide +kernel : numericMixedCheck b9009 = true), Bool.true_or]

private theorem pass9009 : (mixedCheck b9009 || distinguishes numericPairs b9009 || distinguishes area38Feature b9009) = true := by
  rw [baseline9009, Bool.true_or]

def b9010 : Bucket := ([5803, 392, 1500], [[7, 5, 5, 5, 4, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs9010 : b9010.2.all (fun w => decide (numericShortKey w = b9010.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9010 : (mixedCheck b9010 || distinguishes numericPairs b9010) = true := by
  rw [show mixedCheck b9010 = true from (numericMixedCheck_eq b9010).symm.trans (by decide +kernel : numericMixedCheck b9010 = true), Bool.true_or]

private theorem pass9010 : (mixedCheck b9010 || distinguishes numericPairs b9010 || distinguishes area38Feature b9010) = true := by
  rw [baseline9010, Bool.true_or]

def b9011 : Bucket := ([5803, 412, 1675], [[10, 4, 4, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs9011 : b9011.2.all (fun w => decide (numericShortKey w = b9011.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9011 : (mixedCheck b9011 || distinguishes numericPairs b9011) = true := by
  rw [show mixedCheck b9011 = true from (numericMixedCheck_eq b9011).symm.trans (by decide +kernel : numericMixedCheck b9011 = true), Bool.true_or]

private theorem pass9011 : (mixedCheck b9011 || distinguishes numericPairs b9011 || distinguishes area38Feature b9011) = true := by
  rw [baseline9011, Bool.true_or]

def b9012 : Bucket := ([5804, 409, 1618], [[9, 6, 5, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9012 : b9012.2.all (fun w => decide (numericShortKey w = b9012.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9012 : (mixedCheck b9012 || distinguishes numericPairs b9012) = true := by
  rw [show mixedCheck b9012 = true from (numericMixedCheck_eq b9012).symm.trans (by decide +kernel : numericMixedCheck b9012 = true), Bool.true_or]

private theorem pass9012 : (mixedCheck b9012 || distinguishes numericPairs b9012 || distinguishes area38Feature b9012) = true := by
  rw [baseline9012, Bool.true_or]

def b9013 : Bucket := ([5804, 415, 1641], [[11, 8, 4, 2, 2, 2, 2, 2, 2, 2, 1], [11, 10, 3, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs9013 : b9013.2.all (fun w => decide (numericShortKey w = b9013.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9013 : (mixedCheck b9013 || distinguishes numericPairs b9013) = true := by
  rw [show mixedCheck b9013 = true from (numericMixedCheck_eq b9013).symm.trans (by decide +kernel : numericMixedCheck b9013 = true), Bool.true_or]

private theorem pass9013 : (mixedCheck b9013 || distinguishes numericPairs b9013 || distinguishes area38Feature b9013) = true := by
  rw [baseline9013, Bool.true_or]

def b9014 : Bucket := ([5805, 408, 1607], [[8, 5, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9014 : b9014.2.all (fun w => decide (numericShortKey w = b9014.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9014 : (mixedCheck b9014 || distinguishes numericPairs b9014) = true := by
  rw [show mixedCheck b9014 = true from (numericMixedCheck_eq b9014).symm.trans (by decide +kernel : numericMixedCheck b9014 = true), Bool.true_or]

private theorem pass9014 : (mixedCheck b9014 || distinguishes numericPairs b9014 || distinguishes area38Feature b9014) = true := by
  rw [baseline9014, Bool.true_or]

def b9015 : Bucket := ([5805, 412, 1616], [[9, 7, 7, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9015 : b9015.2.all (fun w => decide (numericShortKey w = b9015.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9015 : (mixedCheck b9015 || distinguishes numericPairs b9015) = true := by
  rw [show mixedCheck b9015 = true from (numericMixedCheck_eq b9015).symm.trans (by decide +kernel : numericMixedCheck b9015 = true), Bool.true_or]

private theorem pass9015 : (mixedCheck b9015 || distinguishes numericPairs b9015 || distinguishes area38Feature b9015) = true := by
  rw [baseline9015, Bool.true_or]

def b9016 : Bucket := ([5806, 371, 1368], [[8, 7, 6, 6, 5, 2, 2, 1, 1]])

private theorem hs9016 : b9016.2.all (fun w => decide (numericShortKey w = b9016.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9016 : (mixedCheck b9016 || distinguishes numericPairs b9016) = true := by
  rw [show mixedCheck b9016 = true from (numericMixedCheck_eq b9016).symm.trans (by decide +kernel : numericMixedCheck b9016 = true), Bool.true_or]

private theorem pass9016 : (mixedCheck b9016 || distinguishes numericPairs b9016 || distinguishes area38Feature b9016) = true := by
  rw [baseline9016, Bool.true_or]

def b9017 : Bucket := ([5806, 395, 1503], [[8, 8, 6, 5, 2, 2, 2, 2, 2, 1]])

private theorem hs9017 : b9017.2.all (fun w => decide (numericShortKey w = b9017.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9017 : (mixedCheck b9017 || distinguishes numericPairs b9017) = true := by
  rw [show mixedCheck b9017 = true from (numericMixedCheck_eq b9017).symm.trans (by decide +kernel : numericMixedCheck b9017 = true), Bool.true_or]

private theorem pass9017 : (mixedCheck b9017 || distinguishes numericPairs b9017 || distinguishes area38Feature b9017) = true := by
  rw [baseline9017, Bool.true_or]

def b9018 : Bucket := ([5807, 381, 1438], [[7, 5, 4, 4, 4, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs9018 : b9018.2.all (fun w => decide (numericShortKey w = b9018.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9018 : (mixedCheck b9018 || distinguishes numericPairs b9018) = true := by
  rw [show mixedCheck b9018 = true from (numericMixedCheck_eq b9018).symm.trans (by decide +kernel : numericMixedCheck b9018 = true), Bool.true_or]

private theorem pass9018 : (mixedCheck b9018 || distinguishes numericPairs b9018 || distinguishes area38Feature b9018) = true := by
  rw [baseline9018, Bool.true_or]

def b9019 : Bucket := ([5807, 402, 1514], [[9, 9, 5, 3, 2, 2, 2, 2, 2, 2]])

private theorem hs9019 : b9019.2.all (fun w => decide (numericShortKey w = b9019.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9019 : (mixedCheck b9019 || distinguishes numericPairs b9019) = true := by
  rw [show mixedCheck b9019 = true from (numericMixedCheck_eq b9019).symm.trans (by decide +kernel : numericMixedCheck b9019 = true), Bool.true_or]

private theorem pass9019 : (mixedCheck b9019 || distinguishes numericPairs b9019 || distinguishes area38Feature b9019) = true := by
  rw [baseline9019, Bool.true_or]

def b9020 : Bucket := ([5807, 408, 1598], [[7, 7, 5, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9020 : b9020.2.all (fun w => decide (numericShortKey w = b9020.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9020 : (mixedCheck b9020 || distinguishes numericPairs b9020) = true := by
  rw [show mixedCheck b9020 = true from (numericMixedCheck_eq b9020).symm.trans (by decide +kernel : numericMixedCheck b9020 = true), Bool.true_or]

private theorem pass9020 : (mixedCheck b9020 || distinguishes numericPairs b9020 || distinguishes area38Feature b9020) = true := by
  rw [baseline9020, Bool.true_or]

def b9021 : Bucket := ([5807, 428, 1770], [[12, 4, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9021 : b9021.2.all (fun w => decide (numericShortKey w = b9021.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9021 : (mixedCheck b9021 || distinguishes numericPairs b9021) = true := by
  rw [show mixedCheck b9021 = true from (numericMixedCheck_eq b9021).symm.trans (by decide +kernel : numericMixedCheck b9021 = true), Bool.true_or]

private theorem pass9021 : (mixedCheck b9021 || distinguishes numericPairs b9021 || distinguishes area38Feature b9021) = true := by
  rw [baseline9021, Bool.true_or]

def b9022 : Bucket := ([5808, 426, 1740], [[11, 8, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9022 : b9022.2.all (fun w => decide (numericShortKey w = b9022.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9022 : (mixedCheck b9022 || distinguishes numericPairs b9022) = true := by
  rw [show mixedCheck b9022 = true from (numericMixedCheck_eq b9022).symm.trans (by decide +kernel : numericMixedCheck b9022 = true), Bool.true_or]

private theorem pass9022 : (mixedCheck b9022 || distinguishes numericPairs b9022 || distinguishes area38Feature b9022) = true := by
  rw [baseline9022, Bool.true_or]

def b9023 : Bucket := ([5809, 382, 1406], [[8, 7, 6, 6, 3, 2, 2, 2, 2]])

private theorem hs9023 : b9023.2.all (fun w => decide (numericShortKey w = b9023.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9023 : (mixedCheck b9023 || distinguishes numericPairs b9023) = true := by
  rw [show mixedCheck b9023 = true from (numericMixedCheck_eq b9023).symm.trans (by decide +kernel : numericMixedCheck b9023 = true), Bool.true_or]

private theorem pass9023 : (mixedCheck b9023 || distinguishes numericPairs b9023 || distinguishes area38Feature b9023) = true := by
  rw [baseline9023, Bool.true_or]

def b9024 : Bucket := ([5809, 389, 1496], [[7, 5, 4, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs9024 : b9024.2.all (fun w => decide (numericShortKey w = b9024.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9024 : (mixedCheck b9024 || distinguishes numericPairs b9024) = true := by
  rw [show mixedCheck b9024 = true from (numericMixedCheck_eq b9024).symm.trans (by decide +kernel : numericMixedCheck b9024 = true), Bool.true_or]

private theorem pass9024 : (mixedCheck b9024 || distinguishes numericPairs b9024 || distinguishes area38Feature b9024) = true := by
  rw [baseline9024, Bool.true_or]

def b9025 : Bucket := ([5809, 403, 1564], [[7, 7, 6, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs9025 : b9025.2.all (fun w => decide (numericShortKey w = b9025.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9025 : (mixedCheck b9025 || distinguishes numericPairs b9025) = true := by
  rw [show mixedCheck b9025 = true from (numericMixedCheck_eq b9025).symm.trans (by decide +kernel : numericMixedCheck b9025 = true), Bool.true_or]

private theorem pass9025 : (mixedCheck b9025 || distinguishes numericPairs b9025 || distinguishes area38Feature b9025) = true := by
  rw [baseline9025, Bool.true_or]

def b9026 : Bucket := ([5809, 422, 1690], [[10, 6, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9026 : b9026.2.all (fun w => decide (numericShortKey w = b9026.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9026 : (mixedCheck b9026 || distinguishes numericPairs b9026) = true := by
  rw [show mixedCheck b9026 = true from (numericMixedCheck_eq b9026).symm.trans (by decide +kernel : numericMixedCheck b9026 = true), Bool.true_or]

private theorem pass9026 : (mixedCheck b9026 || distinguishes numericPairs b9026 || distinguishes area38Feature b9026) = true := by
  rw [baseline9026, Bool.true_or]

def b9027 : Bucket := ([5810, 388, 1456], [[8, 8, 5, 5, 4, 2, 2, 2, 2]])

private theorem hs9027 : b9027.2.all (fun w => decide (numericShortKey w = b9027.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9027 : (mixedCheck b9027 || distinguishes numericPairs b9027) = true := by
  rw [show mixedCheck b9027 = true from (numericMixedCheck_eq b9027).symm.trans (by decide +kernel : numericMixedCheck b9027 = true), Bool.true_or]

private theorem pass9027 : (mixedCheck b9027 || distinguishes numericPairs b9027 || distinguishes area38Feature b9027) = true := by
  rw [baseline9027, Bool.true_or]

def b9028 : Bucket := ([5810, 395, 1518], [[6, 6, 5, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs9028 : b9028.2.all (fun w => decide (numericShortKey w = b9028.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9028 : (mixedCheck b9028 || distinguishes numericPairs b9028) = true := by
  rw [show mixedCheck b9028 = true from (numericMixedCheck_eq b9028).symm.trans (by decide +kernel : numericMixedCheck b9028 = true), Bool.true_or]

private theorem pass9028 : (mixedCheck b9028 || distinguishes numericPairs b9028 || distinguishes area38Feature b9028) = true := by
  rw [baseline9028, Bool.true_or]

def b9029 : Bucket := ([5810, 403, 1608], [[8, 6, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs9029 : b9029.2.all (fun w => decide (numericShortKey w = b9029.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9029 : (mixedCheck b9029 || distinguishes numericPairs b9029) = true := by
  rw [show mixedCheck b9029 = true from (numericMixedCheck_eq b9029).symm.trans (by decide +kernel : numericMixedCheck b9029 = true), Bool.true_or]

private theorem pass9029 : (mixedCheck b9029 || distinguishes numericPairs b9029 || distinguishes area38Feature b9029) = true := by
  rw [baseline9029, Bool.true_or]

def b9030 : Bucket := ([5811, 393, 1494], [[9, 9, 8, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs9030 : b9030.2.all (fun w => decide (numericShortKey w = b9030.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9030 : (mixedCheck b9030 || distinguishes numericPairs b9030) = true := by
  rw [show mixedCheck b9030 = true from (numericMixedCheck_eq b9030).symm.trans (by decide +kernel : numericMixedCheck b9030 = true), Bool.true_or]

private theorem pass9030 : (mixedCheck b9030 || distinguishes numericPairs b9030 || distinguishes area38Feature b9030) = true := by
  rw [baseline9030, Bool.true_or]

def b9031 : Bucket := ([5812, 421, 1740], [[11, 4, 4, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9031 : b9031.2.all (fun w => decide (numericShortKey w = b9031.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9031 : (mixedCheck b9031 || distinguishes numericPairs b9031) = true := by
  rw [show mixedCheck b9031 = true from (numericMixedCheck_eq b9031).symm.trans (by decide +kernel : numericMixedCheck b9031 = true), Bool.true_or]

private theorem pass9031 : (mixedCheck b9031 || distinguishes numericPairs b9031 || distinguishes area38Feature b9031) = true := by
  rw [baseline9031, Bool.true_or]

def b9032 : Bucket := ([5813, 371, 1364], [[7, 6, 5, 5, 4, 4, 3, 2, 1, 1]])

private theorem hs9032 : b9032.2.all (fun w => decide (numericShortKey w = b9032.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9032 : (mixedCheck b9032 || distinguishes numericPairs b9032) = true := by
  rw [show mixedCheck b9032 = true from (numericMixedCheck_eq b9032).symm.trans (by decide +kernel : numericMixedCheck b9032 = true), Bool.true_or]

private theorem pass9032 : (mixedCheck b9032 || distinguishes numericPairs b9032 || distinguishes area38Feature b9032) = true := by
  rw [baseline9032, Bool.true_or]

def b9033 : Bucket := ([5813, 378, 1408], [[7, 6, 6, 5, 5, 3, 2, 1, 1, 1, 1]])

private theorem hs9033 : b9033.2.all (fun w => decide (numericShortKey w = b9033.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9033 : (mixedCheck b9033 || distinguishes numericPairs b9033) = true := by
  rw [show mixedCheck b9033 = true from (numericMixedCheck_eq b9033).symm.trans (by decide +kernel : numericMixedCheck b9033 = true), Bool.true_or]

private theorem pass9033 : (mixedCheck b9033 || distinguishes numericPairs b9033 || distinguishes area38Feature b9033) = true := by
  rw [baseline9033, Bool.true_or]

def b9034 : Bucket := ([5813, 387, 1454], [[7, 7, 6, 6, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs9034 : b9034.2.all (fun w => decide (numericShortKey w = b9034.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9034 : (mixedCheck b9034 || distinguishes numericPairs b9034) = true := by
  rw [show mixedCheck b9034 = true from (numericMixedCheck_eq b9034).symm.trans (by decide +kernel : numericMixedCheck b9034 = true), Bool.true_or]

private theorem pass9034 : (mixedCheck b9034 || distinguishes numericPairs b9034 || distinguishes area38Feature b9034) = true := by
  rw [baseline9034, Bool.true_or]

def b9035 : Bucket := ([5813, 410, 1595], [[8, 5, 5, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9035 : b9035.2.all (fun w => decide (numericShortKey w = b9035.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9035 : (mixedCheck b9035 || distinguishes numericPairs b9035) = true := by
  rw [show mixedCheck b9035 = true from (numericMixedCheck_eq b9035).symm.trans (by decide +kernel : numericMixedCheck b9035 = true), Bool.true_or]

private theorem pass9035 : (mixedCheck b9035 || distinguishes numericPairs b9035 || distinguishes area38Feature b9035) = true := by
  rw [baseline9035, Bool.true_or]

def b9036 : Bucket := ([5814, 375, 1389], [[8, 6, 5, 4, 4, 4, 3, 2, 2]])

private theorem hs9036 : b9036.2.all (fun w => decide (numericShortKey w = b9036.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9036 : (mixedCheck b9036 || distinguishes numericPairs b9036) = true := by
  rw [show mixedCheck b9036 = true from (numericMixedCheck_eq b9036).symm.trans (by decide +kernel : numericMixedCheck b9036 = true), Bool.true_or]

private theorem pass9036 : (mixedCheck b9036 || distinguishes numericPairs b9036 || distinguishes area38Feature b9036) = true := by
  rw [baseline9036, Bool.true_or]

def b9037 : Bucket := ([5814, 387, 1468], [[8, 6, 4, 3, 3, 3, 3, 2, 2, 2, 2]])

private theorem hs9037 : b9037.2.all (fun w => decide (numericShortKey w = b9037.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9037 : (mixedCheck b9037 || distinguishes numericPairs b9037) = true := by
  rw [show mixedCheck b9037 = true from (numericMixedCheck_eq b9037).symm.trans (by decide +kernel : numericMixedCheck b9037 = true), Bool.true_or]

private theorem pass9037 : (mixedCheck b9037 || distinguishes numericPairs b9037 || distinguishes area38Feature b9037) = true := by
  rw [baseline9037, Bool.true_or]

def b9038 : Bucket := ([5814, 409, 1658], [[9, 4, 4, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9038 : b9038.2.all (fun w => decide (numericShortKey w = b9038.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9038 : (mixedCheck b9038 || distinguishes numericPairs b9038) = true := by
  rw [show mixedCheck b9038 = true from (numericMixedCheck_eq b9038).symm.trans (by decide +kernel : numericMixedCheck b9038 = true), Bool.true_or]

private theorem pass9038 : (mixedCheck b9038 || distinguishes numericPairs b9038 || distinguishes area38Feature b9038) = true := by
  rw [baseline9038, Bool.true_or]

def b9039 : Bucket := ([5815, 378, 1410], [[7, 7, 5, 5, 4, 4, 2, 2, 1, 1]])

private theorem hs9039 : b9039.2.all (fun w => decide (numericShortKey w = b9039.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9039 : (mixedCheck b9039 || distinguishes numericPairs b9039) = true := by
  rw [show mixedCheck b9039 = true from (numericMixedCheck_eq b9039).symm.trans (by decide +kernel : numericMixedCheck b9039 = true), Bool.true_or]

private theorem pass9039 : (mixedCheck b9039 || distinguishes numericPairs b9039 || distinguishes area38Feature b9039) = true := by
  rw [baseline9039, Bool.true_or]

def b9040 : Bucket := ([5816, 387, 1490], [[9, 8, 6, 6, 4, 1, 1, 1, 1, 1]])

private theorem hs9040 : b9040.2.all (fun w => decide (numericShortKey w = b9040.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9040 : (mixedCheck b9040 || distinguishes numericPairs b9040) = true := by
  rw [show mixedCheck b9040 = true from (numericMixedCheck_eq b9040).symm.trans (by decide +kernel : numericMixedCheck b9040 = true), Bool.true_or]

private theorem pass9040 : (mixedCheck b9040 || distinguishes numericPairs b9040 || distinguishes area38Feature b9040) = true := by
  rw [baseline9040, Bool.true_or]

def b9041 : Bucket := ([5816, 415, 1652], [[10, 10, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs9041 : b9041.2.all (fun w => decide (numericShortKey w = b9041.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9041 : (mixedCheck b9041 || distinguishes numericPairs b9041) = true := by
  rw [show mixedCheck b9041 = true from (numericMixedCheck_eq b9041).symm.trans (by decide +kernel : numericMixedCheck b9041 = true), Bool.true_or]

private theorem pass9041 : (mixedCheck b9041 || distinguishes numericPairs b9041 || distinguishes area38Feature b9041) = true := by
  rw [baseline9041, Bool.true_or]

def b9042 : Bucket := ([5817, 376, 1393], [[8, 6, 5, 5, 4, 4, 2, 2, 2]])

private theorem hs9042 : b9042.2.all (fun w => decide (numericShortKey w = b9042.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9042 : (mixedCheck b9042 || distinguishes numericPairs b9042) = true := by
  rw [show mixedCheck b9042 = true from (numericMixedCheck_eq b9042).symm.trans (by decide +kernel : numericMixedCheck b9042 = true), Bool.true_or]

private theorem pass9042 : (mixedCheck b9042 || distinguishes numericPairs b9042 || distinguishes area38Feature b9042) = true := by
  rw [baseline9042, Bool.true_or]

def b9043 : Bucket := ([5817, 385, 1436], [[7, 6, 5, 5, 4, 2, 2, 2, 2, 2, 1]])

private theorem hs9043 : b9043.2.all (fun w => decide (numericShortKey w = b9043.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9043 : (mixedCheck b9043 || distinguishes numericPairs b9043) = true := by
  rw [show mixedCheck b9043 = true from (numericMixedCheck_eq b9043).symm.trans (by decide +kernel : numericMixedCheck b9043 = true), Bool.true_or]

private theorem pass9043 : (mixedCheck b9043 || distinguishes numericPairs b9043 || distinguishes area38Feature b9043) = true := by
  rw [baseline9043, Bool.true_or]

def b9044 : Bucket := ([5818, 404, 1560], [[7, 6, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9044 : b9044.2.all (fun w => decide (numericShortKey w = b9044.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9044 : (mixedCheck b9044 || distinguishes numericPairs b9044) = true := by
  rw [show mixedCheck b9044 = true from (numericMixedCheck_eq b9044).symm.trans (by decide +kernel : numericMixedCheck b9044 = true), Bool.true_or]

private theorem pass9044 : (mixedCheck b9044 || distinguishes numericPairs b9044 || distinguishes area38Feature b9044) = true := by
  rw [baseline9044, Bool.true_or]

def b9045 : Bucket := ([5819, 399, 1541], [[8, 8, 7, 5, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9045 : b9045.2.all (fun w => decide (numericShortKey w = b9045.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9045 : (mixedCheck b9045 || distinguishes numericPairs b9045) = true := by
  rw [show mixedCheck b9045 = true from (numericMixedCheck_eq b9045).symm.trans (by decide +kernel : numericMixedCheck b9045 = true), Bool.true_or]

private theorem pass9045 : (mixedCheck b9045 || distinguishes numericPairs b9045 || distinguishes area38Feature b9045) = true := by
  rw [baseline9045, Bool.true_or]

def b9046 : Bucket := ([5820, 383, 1457], [[7, 6, 4, 4, 4, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs9046 : b9046.2.all (fun w => decide (numericShortKey w = b9046.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9046 : (mixedCheck b9046 || distinguishes numericPairs b9046) = true := by
  rw [show mixedCheck b9046 = true from (numericMixedCheck_eq b9046).symm.trans (by decide +kernel : numericMixedCheck b9046 = true), Bool.true_or]

private theorem pass9046 : (mixedCheck b9046 || distinguishes numericPairs b9046 || distinguishes area38Feature b9046) = true := by
  rw [baseline9046, Bool.true_or]

def b9047 : Bucket := ([5820, 396, 1522], [[7, 5, 5, 5, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9047 : b9047.2.all (fun w => decide (numericShortKey w = b9047.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9047 : (mixedCheck b9047 || distinguishes numericPairs b9047) = true := by
  rw [show mixedCheck b9047 = true from (numericMixedCheck_eq b9047).symm.trans (by decide +kernel : numericMixedCheck b9047 = true), Bool.true_or]

private theorem pass9047 : (mixedCheck b9047 || distinguishes numericPairs b9047 || distinguishes area38Feature b9047) = true := by
  rw [baseline9047, Bool.true_or]

def b9048 : Bucket := ([5821, 371, 1380], [[8, 6, 5, 4, 4, 4, 4, 1, 1, 1]])

private theorem hs9048 : b9048.2.all (fun w => decide (numericShortKey w = b9048.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9048 : (mixedCheck b9048 || distinguishes numericPairs b9048) = true := by
  rw [show mixedCheck b9048 = true from (numericMixedCheck_eq b9048).symm.trans (by decide +kernel : numericMixedCheck b9048 = true), Bool.true_or]

private theorem pass9048 : (mixedCheck b9048 || distinguishes numericPairs b9048 || distinguishes area38Feature b9048) = true := by
  rw [baseline9048, Bool.true_or]

def b9049 : Bucket := ([5821, 394, 1529], [[10, 5, 5, 3, 3, 3, 3, 3, 2, 1], [10, 9, 8, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs9049 : b9049.2.all (fun w => decide (numericShortKey w = b9049.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9049 : (mixedCheck b9049 || distinguishes numericPairs b9049) = true := by
  rw [show mixedCheck b9049 = true from (numericMixedCheck_eq b9049).symm.trans (by decide +kernel : numericMixedCheck b9049 = true), Bool.true_or]

private theorem pass9049 : (mixedCheck b9049 || distinguishes numericPairs b9049 || distinguishes area38Feature b9049) = true := by
  rw [baseline9049, Bool.true_or]

def b9050 : Bucket := ([5822, 402, 1571], [[7, 7, 4, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9050 : b9050.2.all (fun w => decide (numericShortKey w = b9050.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9050 : (mixedCheck b9050 || distinguishes numericPairs b9050) = true := by
  rw [show mixedCheck b9050 = true from (numericMixedCheck_eq b9050).symm.trans (by decide +kernel : numericMixedCheck b9050 = true), Bool.true_or]

private theorem pass9050 : (mixedCheck b9050 || distinguishes numericPairs b9050 || distinguishes area38Feature b9050) = true := by
  rw [baseline9050, Bool.true_or]

def b9051 : Bucket := ([5822, 404, 1605], [[9, 6, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs9051 : b9051.2.all (fun w => decide (numericShortKey w = b9051.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9051 : (mixedCheck b9051 || distinguishes numericPairs b9051) = true := by
  rw [show mixedCheck b9051 = true from (numericMixedCheck_eq b9051).symm.trans (by decide +kernel : numericMixedCheck b9051 = true), Bool.true_or]

private theorem pass9051 : (mixedCheck b9051 || distinguishes numericPairs b9051 || distinguishes area38Feature b9051) = true := by
  rw [baseline9051, Bool.true_or]

def b9052 : Bucket := ([5823, 388, 1465], [[7, 7, 7, 5, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs9052 : b9052.2.all (fun w => decide (numericShortKey w = b9052.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9052 : (mixedCheck b9052 || distinguishes numericPairs b9052) = true := by
  rw [show mixedCheck b9052 = true from (numericMixedCheck_eq b9052).symm.trans (by decide +kernel : numericMixedCheck b9052 = true), Bool.true_or]

private theorem pass9052 : (mixedCheck b9052 || distinguishes numericPairs b9052 || distinguishes area38Feature b9052) = true := by
  rw [baseline9052, Bool.true_or]

def b9053 : Bucket := ([5823, 395, 1489], [[8, 8, 7, 3, 3, 2, 2, 2, 2, 1]])

private theorem hs9053 : b9053.2.all (fun w => decide (numericShortKey w = b9053.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9053 : (mixedCheck b9053 || distinguishes numericPairs b9053) = true := by
  rw [show mixedCheck b9053 = true from (numericMixedCheck_eq b9053).symm.trans (by decide +kernel : numericMixedCheck b9053 = true), Bool.true_or]

private theorem pass9053 : (mixedCheck b9053 || distinguishes numericPairs b9053 || distinguishes area38Feature b9053) = true := by
  rw [baseline9053, Bool.true_or]

def b9054 : Bucket := ([5823, 419, 1681], [[9, 7, 6, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9054 : b9054.2.all (fun w => decide (numericShortKey w = b9054.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9054 : (mixedCheck b9054 || distinguishes numericPairs b9054) = true := by
  rw [show mixedCheck b9054 = true from (numericMixedCheck_eq b9054).symm.trans (by decide +kernel : numericMixedCheck b9054 = true), Bool.true_or]

private theorem pass9054 : (mixedCheck b9054 || distinguishes numericPairs b9054 || distinguishes area38Feature b9054) = true := by
  rw [baseline9054, Bool.true_or]

def b9055 : Bucket := ([5824, 393, 1478], [[8, 6, 6, 3, 3, 2, 2, 2, 2, 2, 2]])

private theorem hs9055 : b9055.2.all (fun w => decide (numericShortKey w = b9055.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9055 : (mixedCheck b9055 || distinguishes numericPairs b9055) = true := by
  rw [show mixedCheck b9055 = true from (numericMixedCheck_eq b9055).symm.trans (by decide +kernel : numericMixedCheck b9055 = true), Bool.true_or]

private theorem pass9055 : (mixedCheck b9055 || distinguishes numericPairs b9055 || distinguishes area38Feature b9055) = true := by
  rw [baseline9055, Bool.true_or]

def b9056 : Bucket := ([5824, 401, 1556], [[7, 5, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9056 : b9056.2.all (fun w => decide (numericShortKey w = b9056.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9056 : (mixedCheck b9056 || distinguishes numericPairs b9056) = true := by
  rw [show mixedCheck b9056 = true from (numericMixedCheck_eq b9056).symm.trans (by decide +kernel : numericMixedCheck b9056 = true), Bool.true_or]

private theorem pass9056 : (mixedCheck b9056 || distinguishes numericPairs b9056 || distinguishes area38Feature b9056) = true := by
  rw [baseline9056, Bool.true_or]

def b9057 : Bucket := ([5824, 428, 1776], [[13, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1], [13, 7, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9057 : b9057.2.all (fun w => decide (numericShortKey w = b9057.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9057 : (mixedCheck b9057 || distinguishes numericPairs b9057) = true := by
  rw [show mixedCheck b9057 = true from (numericMixedCheck_eq b9057).symm.trans (by decide +kernel : numericMixedCheck b9057 = true), Bool.true_or]

private theorem pass9057 : (mixedCheck b9057 || distinguishes numericPairs b9057 || distinguishes area38Feature b9057) = true := by
  rw [baseline9057, Bool.true_or]

def b9058 : Bucket := ([5825, 387, 1453], [[7, 6, 6, 6, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs9058 : b9058.2.all (fun w => decide (numericShortKey w = b9058.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9058 : (mixedCheck b9058 || distinguishes numericPairs b9058) = true := by
  rw [show mixedCheck b9058 = true from (numericMixedCheck_eq b9058).symm.trans (by decide +kernel : numericMixedCheck b9058 = true), Bool.true_or]

private theorem pass9058 : (mixedCheck b9058 || distinguishes numericPairs b9058 || distinguishes area38Feature b9058) = true := by
  rw [baseline9058, Bool.true_or]

def b9059 : Bucket := ([5825, 388, 1492], [[9, 5, 4, 3, 3, 3, 3, 3, 2, 2, 1]])

private theorem hs9059 : b9059.2.all (fun w => decide (numericShortKey w = b9059.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9059 : (mixedCheck b9059 || distinguishes numericPairs b9059) = true := by
  rw [show mixedCheck b9059 = true from (numericMixedCheck_eq b9059).symm.trans (by decide +kernel : numericMixedCheck b9059 = true), Bool.true_or]

private theorem pass9059 : (mixedCheck b9059 || distinguishes numericPairs b9059 || distinguishes area38Feature b9059) = true := by
  rw [baseline9059, Bool.true_or]

def b9060 : Bucket := ([5825, 389, 1444], [[8, 8, 7, 4, 3, 2, 2, 2, 2]])

private theorem hs9060 : b9060.2.all (fun w => decide (numericShortKey w = b9060.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9060 : (mixedCheck b9060 || distinguishes numericPairs b9060) = true := by
  rw [show mixedCheck b9060 = true from (numericMixedCheck_eq b9060).symm.trans (by decide +kernel : numericMixedCheck b9060 = true), Bool.true_or]

private theorem pass9060 : (mixedCheck b9060 || distinguishes numericPairs b9060 || distinguishes area38Feature b9060) = true := by
  rw [baseline9060, Bool.true_or]

def b9061 : Bucket := ([5825, 403, 1588], [[9, 5, 5, 5, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs9061 : b9061.2.all (fun w => decide (numericShortKey w = b9061.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9061 : (mixedCheck b9061 || distinguishes numericPairs b9061) = true := by
  rw [show mixedCheck b9061 = true from (numericMixedCheck_eq b9061).symm.trans (by decide +kernel : numericMixedCheck b9061 = true), Bool.true_or]

private theorem pass9061 : (mixedCheck b9061 || distinguishes numericPairs b9061 || distinguishes area38Feature b9061) = true := by
  rw [baseline9061, Bool.true_or]

def b9062 : Bucket := ([5825, 411, 1670], [[9, 4, 4, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9062 : b9062.2.all (fun w => decide (numericShortKey w = b9062.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9062 : (mixedCheck b9062 || distinguishes numericPairs b9062) = true := by
  rw [show mixedCheck b9062 = true from (numericMixedCheck_eq b9062).symm.trans (by decide +kernel : numericMixedCheck b9062 = true), Bool.true_or]

private theorem pass9062 : (mixedCheck b9062 || distinguishes numericPairs b9062 || distinguishes area38Feature b9062) = true := by
  rw [baseline9062, Bool.true_or]

def b9063 : Bucket := ([5826, 402, 1563], [[7, 6, 5, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9063 : b9063.2.all (fun w => decide (numericShortKey w = b9063.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9063 : (mixedCheck b9063 || distinguishes numericPairs b9063) = true := by
  rw [show mixedCheck b9063 = true from (numericMixedCheck_eq b9063).symm.trans (by decide +kernel : numericMixedCheck b9063 = true), Bool.true_or]

private theorem pass9063 : (mixedCheck b9063 || distinguishes numericPairs b9063 || distinguishes area38Feature b9063) = true := by
  rw [baseline9063, Bool.true_or]

def b9064 : Bucket := ([5827, 390, 1477], [[8, 6, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs9064 : b9064.2.all (fun w => decide (numericShortKey w = b9064.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9064 : (mixedCheck b9064 || distinguishes numericPairs b9064) = true := by
  rw [show mixedCheck b9064 = true from (numericMixedCheck_eq b9064).symm.trans (by decide +kernel : numericMixedCheck b9064 = true), Bool.true_or]

private theorem pass9064 : (mixedCheck b9064 || distinguishes numericPairs b9064 || distinguishes area38Feature b9064) = true := by
  rw [baseline9064, Bool.true_or]

def b9065 : Bucket := ([5827, 430, 1780], [[13, 4, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9065 : b9065.2.all (fun w => decide (numericShortKey w = b9065.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9065 : (mixedCheck b9065 || distinguishes numericPairs b9065) = true := by
  rw [show mixedCheck b9065 = true from (numericMixedCheck_eq b9065).symm.trans (by decide +kernel : numericMixedCheck b9065 = true), Bool.true_or]

private theorem pass9065 : (mixedCheck b9065 || distinguishes numericPairs b9065 || distinguishes area38Feature b9065) = true := by
  rw [baseline9065, Bool.true_or]

def b9066 : Bucket := ([5827, 431, 1788], [[13, 5, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9066 : b9066.2.all (fun w => decide (numericShortKey w = b9066.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9066 : (mixedCheck b9066 || distinguishes numericPairs b9066) = true := by
  rw [show mixedCheck b9066 = true from (numericMixedCheck_eq b9066).symm.trans (by decide +kernel : numericMixedCheck b9066 = true), Bool.true_or]

private theorem pass9066 : (mixedCheck b9066 || distinguishes numericPairs b9066 || distinguishes area38Feature b9066) = true := by
  rw [baseline9066, Bool.true_or]

def b9067 : Bucket := ([5828, 381, 1431], [[8, 7, 7, 6, 3, 3, 1, 1, 1, 1]])

private theorem hs9067 : b9067.2.all (fun w => decide (numericShortKey w = b9067.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9067 : (mixedCheck b9067 || distinguishes numericPairs b9067) = true := by
  rw [show mixedCheck b9067 = true from (numericMixedCheck_eq b9067).symm.trans (by decide +kernel : numericMixedCheck b9067 = true), Bool.true_or]

private theorem pass9067 : (mixedCheck b9067 || distinguishes numericPairs b9067 || distinguishes area38Feature b9067) = true := by
  rw [baseline9067, Bool.true_or]

def b9068 : Bucket := ([5828, 423, 1751], [[12, 4, 4, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9068 : b9068.2.all (fun w => decide (numericShortKey w = b9068.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9068 : (mixedCheck b9068 || distinguishes numericPairs b9068) = true := by
  rw [show mixedCheck b9068 = true from (numericMixedCheck_eq b9068).symm.trans (by decide +kernel : numericMixedCheck b9068 = true), Bool.true_or]

private theorem pass9068 : (mixedCheck b9068 || distinguishes numericPairs b9068 || distinguishes area38Feature b9068) = true := by
  rw [baseline9068, Bool.true_or]

def b9069 : Bucket := ([5829, 387, 1461], [[9, 7, 4, 4, 3, 3, 3, 3, 2], [9, 9, 8, 4, 2, 2, 2, 1, 1]])

private theorem hs9069 : b9069.2.all (fun w => decide (numericShortKey w = b9069.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9069 : (mixedCheck b9069 || distinguishes numericPairs b9069) = true := by
  rw [show mixedCheck b9069 = true from (numericMixedCheck_eq b9069).symm.trans (by decide +kernel : numericMixedCheck b9069 = true), Bool.true_or]

private theorem pass9069 : (mixedCheck b9069 || distinguishes numericPairs b9069 || distinguishes area38Feature b9069) = true := by
  rw [baseline9069, Bool.true_or]

def b9070 : Bucket := ([5829, 408, 1612], [[8, 5, 5, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9070 : b9070.2.all (fun w => decide (numericShortKey w = b9070.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9070 : (mixedCheck b9070 || distinguishes numericPairs b9070) = true := by
  rw [show mixedCheck b9070 = true from (numericMixedCheck_eq b9070).symm.trans (by decide +kernel : numericMixedCheck b9070 = true), Bool.true_or]

private theorem pass9070 : (mixedCheck b9070 || distinguishes numericPairs b9070 || distinguishes area38Feature b9070) = true := by
  rw [baseline9070, Bool.true_or]

def b9071 : Bucket := ([5829, 409, 1608], [[8, 5, 5, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9071 : b9071.2.all (fun w => decide (numericShortKey w = b9071.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9071 : (mixedCheck b9071 || distinguishes numericPairs b9071) = true := by
  rw [show mixedCheck b9071 = true from (numericMixedCheck_eq b9071).symm.trans (by decide +kernel : numericMixedCheck b9071 = true), Bool.true_or]

private theorem pass9071 : (mixedCheck b9071 || distinguishes numericPairs b9071 || distinguishes area38Feature b9071) = true := by
  rw [baseline9071, Bool.true_or]

def b9072 : Bucket := ([5829, 412, 1654], [[8, 7, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9072 : b9072.2.all (fun w => decide (numericShortKey w = b9072.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9072 : (mixedCheck b9072 || distinguishes numericPairs b9072) = true := by
  rw [show mixedCheck b9072 = true from (numericMixedCheck_eq b9072).symm.trans (by decide +kernel : numericMixedCheck b9072 = true), Bool.true_or]

private theorem pass9072 : (mixedCheck b9072 || distinguishes numericPairs b9072 || distinguishes area38Feature b9072) = true := by
  rw [baseline9072, Bool.true_or]

def b9073 : Bucket := ([5829, 419, 1719], [[10, 4, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9073 : b9073.2.all (fun w => decide (numericShortKey w = b9073.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9073 : (mixedCheck b9073 || distinguishes numericPairs b9073) = true := by
  rw [show mixedCheck b9073 = true from (numericMixedCheck_eq b9073).symm.trans (by decide +kernel : numericMixedCheck b9073 = true), Bool.true_or]

private theorem pass9073 : (mixedCheck b9073 || distinguishes numericPairs b9073 || distinguishes area38Feature b9073) = true := by
  rw [baseline9073, Bool.true_or]

def b9074 : Bucket := ([5829, 426, 1756], [[12, 5, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs9074 : b9074.2.all (fun w => decide (numericShortKey w = b9074.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9074 : (mixedCheck b9074 || distinguishes numericPairs b9074) = true := by
  rw [show mixedCheck b9074 = true from (numericMixedCheck_eq b9074).symm.trans (by decide +kernel : numericMixedCheck b9074 = true), Bool.true_or]

private theorem pass9074 : (mixedCheck b9074 || distinguishes numericPairs b9074 || distinguishes area38Feature b9074) = true := by
  rw [baseline9074, Bool.true_or]

def b9075 : Bucket := ([5830, 392, 1470], [[7, 7, 7, 4, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs9075 : b9075.2.all (fun w => decide (numericShortKey w = b9075.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9075 : (mixedCheck b9075 || distinguishes numericPairs b9075) = true := by
  rw [show mixedCheck b9075 = true from (numericMixedCheck_eq b9075).symm.trans (by decide +kernel : numericMixedCheck b9075 = true), Bool.true_or]

private theorem pass9075 : (mixedCheck b9075 || distinguishes numericPairs b9075 || distinguishes area38Feature b9075) = true := by
  rw [baseline9075, Bool.true_or]

def b9076 : Bucket := ([5830, 411, 1597], [[8, 6, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9076 : b9076.2.all (fun w => decide (numericShortKey w = b9076.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9076 : (mixedCheck b9076 || distinguishes numericPairs b9076) = true := by
  rw [show mixedCheck b9076 = true from (numericMixedCheck_eq b9076).symm.trans (by decide +kernel : numericMixedCheck b9076 = true), Bool.true_or]

private theorem pass9076 : (mixedCheck b9076 || distinguishes numericPairs b9076 || distinguishes area38Feature b9076) = true := by
  rw [baseline9076, Bool.true_or]

def b9077 : Bucket := ([5831, 391, 1482], [[7, 7, 6, 6, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs9077 : b9077.2.all (fun w => decide (numericShortKey w = b9077.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9077 : (mixedCheck b9077 || distinguishes numericPairs b9077) = true := by
  rw [show mixedCheck b9077 = true from (numericMixedCheck_eq b9077).symm.trans (by decide +kernel : numericMixedCheck b9077 = true), Bool.true_or]

private theorem pass9077 : (mixedCheck b9077 || distinguishes numericPairs b9077 || distinguishes area38Feature b9077) = true := by
  rw [baseline9077, Bool.true_or]

def b9078 : Bucket := ([5831, 391, 1502], [[7, 5, 4, 4, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs9078 : b9078.2.all (fun w => decide (numericShortKey w = b9078.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9078 : (mixedCheck b9078 || distinguishes numericPairs b9078) = true := by
  rw [show mixedCheck b9078 = true from (numericMixedCheck_eq b9078).symm.trans (by decide +kernel : numericMixedCheck b9078 = true), Bool.true_or]

private theorem pass9078 : (mixedCheck b9078 || distinguishes numericPairs b9078 || distinguishes area38Feature b9078) = true := by
  rw [baseline9078, Bool.true_or]

def b9079 : Bucket := ([5831, 391, 1517], [[9, 7, 6, 5, 5, 1, 1, 1, 1, 1, 1]])

private theorem hs9079 : b9079.2.all (fun w => decide (numericShortKey w = b9079.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9079 : (mixedCheck b9079 || distinguishes numericPairs b9079) = true := by
  rw [show mixedCheck b9079 = true from (numericMixedCheck_eq b9079).symm.trans (by decide +kernel : numericMixedCheck b9079 = true), Bool.true_or]

private theorem pass9079 : (mixedCheck b9079 || distinguishes numericPairs b9079 || distinguishes area38Feature b9079) = true := by
  rw [baseline9079, Bool.true_or]

def b9080 : Bucket := ([5831, 401, 1590], [[10, 5, 5, 5, 5, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs9080 : b9080.2.all (fun w => decide (numericShortKey w = b9080.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9080 : (mixedCheck b9080 || distinguishes numericPairs b9080) = true := by
  rw [show mixedCheck b9080 = true from (numericMixedCheck_eq b9080).symm.trans (by decide +kernel : numericMixedCheck b9080 = true), Bool.true_or]

private theorem pass9080 : (mixedCheck b9080 || distinguishes numericPairs b9080 || distinguishes area38Feature b9080) = true := by
  rw [baseline9080, Bool.true_or]

def b9081 : Bucket := ([5831, 419, 1667], [[10, 5, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9081 : b9081.2.all (fun w => decide (numericShortKey w = b9081.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9081 : (mixedCheck b9081 || distinguishes numericPairs b9081) = true := by
  rw [show mixedCheck b9081 = true from (numericMixedCheck_eq b9081).symm.trans (by decide +kernel : numericMixedCheck b9081 = true), Bool.true_or]

private theorem pass9081 : (mixedCheck b9081 || distinguishes numericPairs b9081 || distinguishes area38Feature b9081) = true := by
  rw [baseline9081, Bool.true_or]

def b9082 : Bucket := ([5832, 402, 1523], [[9, 8, 4, 3, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs9082 : b9082.2.all (fun w => decide (numericShortKey w = b9082.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9082 : (mixedCheck b9082 || distinguishes numericPairs b9082) = true := by
  rw [show mixedCheck b9082 = true from (numericMixedCheck_eq b9082).symm.trans (by decide +kernel : numericMixedCheck b9082 = true), Bool.true_or]

private theorem pass9082 : (mixedCheck b9082 || distinguishes numericPairs b9082 || distinguishes area38Feature b9082) = true := by
  rw [baseline9082, Bool.true_or]

def b9083 : Bucket := ([5832, 418, 1676], [[9, 8, 6, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9083 : b9083.2.all (fun w => decide (numericShortKey w = b9083.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9083 : (mixedCheck b9083 || distinguishes numericPairs b9083) = true := by
  rw [show mixedCheck b9083 = true from (numericMixedCheck_eq b9083).symm.trans (by decide +kernel : numericMixedCheck b9083 = true), Bool.true_or]

private theorem pass9083 : (mixedCheck b9083 || distinguishes numericPairs b9083 || distinguishes area38Feature b9083) = true := by
  rw [baseline9083, Bool.true_or]

def b9084 : Bucket := ([5833, 420, 1712], [[11, 9, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs9084 : b9084.2.all (fun w => decide (numericShortKey w = b9084.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9084 : (mixedCheck b9084 || distinguishes numericPairs b9084) = true := by
  rw [show mixedCheck b9084 = true from (numericMixedCheck_eq b9084).symm.trans (by decide +kernel : numericMixedCheck b9084 = true), Bool.true_or]

private theorem pass9084 : (mixedCheck b9084 || distinguishes numericPairs b9084 || distinguishes area38Feature b9084) = true := by
  rw [baseline9084, Bool.true_or]

def b9085 : Bucket := ([5833, 426, 1720], [[12, 9, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9085 : b9085.2.all (fun w => decide (numericShortKey w = b9085.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9085 : (mixedCheck b9085 || distinguishes numericPairs b9085) = true := by
  rw [show mixedCheck b9085 = true from (numericMixedCheck_eq b9085).symm.trans (by decide +kernel : numericMixedCheck b9085 = true), Bool.true_or]

private theorem pass9085 : (mixedCheck b9085 || distinguishes numericPairs b9085 || distinguishes area38Feature b9085) = true := by
  rw [baseline9085, Bool.true_or]

def b9086 : Bucket := ([5834, 414, 1659], [[9, 7, 6, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs9086 : b9086.2.all (fun w => decide (numericShortKey w = b9086.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9086 : (mixedCheck b9086 || distinguishes numericPairs b9086) = true := by
  rw [show mixedCheck b9086 = true from (numericMixedCheck_eq b9086).symm.trans (by decide +kernel : numericMixedCheck b9086 = true), Bool.true_or]

private theorem pass9086 : (mixedCheck b9086 || distinguishes numericPairs b9086 || distinguishes area38Feature b9086) = true := by
  rw [baseline9086, Bool.true_or]

def b9087 : Bucket := ([5834, 425, 1744], [[11, 5, 5, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs9087 : b9087.2.all (fun w => decide (numericShortKey w = b9087.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline9087 : (mixedCheck b9087 || distinguishes numericPairs b9087) = true := by
  rw [show mixedCheck b9087 = true from (numericMixedCheck_eq b9087).symm.trans (by decide +kernel : numericMixedCheck b9087 = true), Bool.true_or]

private theorem pass9087 : (mixedCheck b9087 || distinguishes numericPairs b9087 || distinguishes area38Feature b9087) = true := by
  rw [baseline9087, Bool.true_or]

def chunk70 : List Bucket := [b8960, b8961, b8962, b8963, b8964, b8965, b8966, b8967, b8968, b8969, b8970, b8971, b8972, b8973, b8974, b8975, b8976, b8977, b8978, b8979, b8980, b8981, b8982, b8983, b8984, b8985, b8986, b8987, b8988, b8989, b8990, b8991, b8992, b8993, b8994, b8995, b8996, b8997, b8998, b8999, b9000, b9001, b9002, b9003, b9004, b9005, b9006, b9007, b9008, b9009, b9010, b9011, b9012, b9013, b9014, b9015, b9016, b9017, b9018, b9019, b9020, b9021, b9022, b9023, b9024, b9025, b9026, b9027, b9028, b9029, b9030, b9031, b9032, b9033, b9034, b9035, b9036, b9037, b9038, b9039, b9040, b9041, b9042, b9043, b9044, b9045, b9046, b9047, b9048, b9049, b9050, b9051, b9052, b9053, b9054, b9055, b9056, b9057, b9058, b9059, b9060, b9061, b9062, b9063, b9064, b9065, b9066, b9067, b9068, b9069, b9070, b9071, b9072, b9073, b9074, b9075, b9076, b9077, b9078, b9079, b9080, b9081, b9082, b9083, b9084, b9085, b9086, b9087]

theorem chunk70_checks : chunk70.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes area38Feature g) = true := by
  simp only [chunk70, List.all_cons, List.all_nil, Bool.true_and, pass8960, pass8961, pass8962, pass8963, pass8964, pass8965, pass8966, pass8967, pass8968, pass8969, pass8970, pass8971, pass8972, pass8973, pass8974, pass8975, pass8976, pass8977, pass8978, pass8979, pass8980, pass8981, pass8982, pass8983, pass8984, pass8985, pass8986, pass8987, pass8988, pass8989, pass8990, pass8991, pass8992, pass8993, pass8994, pass8995, pass8996, pass8997, pass8998, pass8999, pass9000, pass9001, pass9002, pass9003, pass9004, pass9005, pass9006, pass9007, pass9008, pass9009, pass9010, pass9011, pass9012, pass9013, pass9014, pass9015, pass9016, pass9017, pass9018, pass9019, pass9020, pass9021, pass9022, pass9023, pass9024, pass9025, pass9026, pass9027, pass9028, pass9029, pass9030, pass9031, pass9032, pass9033, pass9034, pass9035, pass9036, pass9037, pass9038, pass9039, pass9040, pass9041, pass9042, pass9043, pass9044, pass9045, pass9046, pass9047, pass9048, pass9049, pass9050, pass9051, pass9052, pass9053, pass9054, pass9055, pass9056, pass9057, pass9058, pass9059, pass9060, pass9061, pass9062, pass9063, pass9064, pass9065, pass9066, pass9067, pass9068, pass9069, pass9070, pass9071, pass9072, pass9073, pass9074, pass9075, pass9076, pass9077, pass9078, pass9079, pass9080, pass9081, pass9082, pass9083, pass9084, pass9085, pass9086, pass9087]

theorem chunk70_keys : chunk70.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk70, List.all_cons, List.all_nil, Bool.true_and, hs8960, hs8961, hs8962, hs8963, hs8964, hs8965, hs8966, hs8967, hs8968, hs8969, hs8970, hs8971, hs8972, hs8973, hs8974, hs8975, hs8976, hs8977, hs8978, hs8979, hs8980, hs8981, hs8982, hs8983, hs8984, hs8985, hs8986, hs8987, hs8988, hs8989, hs8990, hs8991, hs8992, hs8993, hs8994, hs8995, hs8996, hs8997, hs8998, hs8999, hs9000, hs9001, hs9002, hs9003, hs9004, hs9005, hs9006, hs9007, hs9008, hs9009, hs9010, hs9011, hs9012, hs9013, hs9014, hs9015, hs9016, hs9017, hs9018, hs9019, hs9020, hs9021, hs9022, hs9023, hs9024, hs9025, hs9026, hs9027, hs9028, hs9029, hs9030, hs9031, hs9032, hs9033, hs9034, hs9035, hs9036, hs9037, hs9038, hs9039, hs9040, hs9041, hs9042, hs9043, hs9044, hs9045, hs9046, hs9047, hs9048, hs9049, hs9050, hs9051, hs9052, hs9053, hs9054, hs9055, hs9056, hs9057, hs9058, hs9059, hs9060, hs9061, hs9062, hs9063, hs9064, hs9065, hs9066, hs9067, hs9068, hs9069, hs9070, hs9071, hs9072, hs9073, hs9074, hs9075, hs9076, hs9077, hs9078, hs9079, hs9080, hs9081, hs9082, hs9083, hs9084, hs9085, hs9086, hs9087]

end AllDiagrams.NumericCompact38
