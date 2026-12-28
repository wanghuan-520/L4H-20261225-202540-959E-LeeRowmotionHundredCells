import ListCornerPeriodComparison

import MemoKey

namespace AllDiagrams.NumericCompact36

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b8960 : Bucket := ([6714, 372, 1499], [[10, 7, 5, 3, 3, 3, 2, 1, 1, 1], [10, 7, 6, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs8960 : b8960.2.all (fun w => decide (numericShortKey w = b8960.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8960 : (mixedCheck b8960 || distinguishes numericPairs b8960) = true := by
  rw [show mixedCheck b8960 = true from (numericMixedCheck_eq b8960).symm.trans (by decide +kernel : numericMixedCheck b8960 = true), Bool.true_or]

def b8961 : Bucket := ([6719, 364, 1439], [[9, 6, 5, 4, 3, 3, 2, 2, 1, 1]])

private theorem hs8961 : b8961.2.all (fun w => decide (numericShortKey w = b8961.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8961 : (mixedCheck b8961 || distinguishes numericPairs b8961) = true := by
  rw [show mixedCheck b8961 = true from (numericMixedCheck_eq b8961).symm.trans (by decide +kernel : numericMixedCheck b8961 = true), Bool.true_or]

def b8962 : Bucket := ([6722, 373, 1500], [[9, 7, 5, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs8962 : b8962.2.all (fun w => decide (numericShortKey w = b8962.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8962 : (mixedCheck b8962 || distinguishes numericPairs b8962) = true := by
  rw [show mixedCheck b8962 = true from (numericMixedCheck_eq b8962).symm.trans (by decide +kernel : numericMixedCheck b8962 = true), Bool.true_or]

def b8963 : Bucket := ([6723, 381, 1563], [[11, 6, 4, 3, 3, 2, 2, 2, 1, 1, 1], [11, 8, 5, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs8963 : b8963.2.all (fun w => decide (numericShortKey w = b8963.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8963 : (mixedCheck b8963 || distinguishes numericPairs b8963) = true := by
  rw [show mixedCheck b8963 = true from (numericMixedCheck_eq b8963).symm.trans (by decide +kernel : numericMixedCheck b8963 = true), Bool.true_or]

def b8964 : Bucket := ([6740, 385, 1592], [[11, 7, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8964 : b8964.2.all (fun w => decide (numericShortKey w = b8964.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8964 : (mixedCheck b8964 || distinguishes numericPairs b8964) = true := by
  rw [show mixedCheck b8964 = true from (numericMixedCheck_eq b8964).symm.trans (by decide +kernel : numericMixedCheck b8964 = true), Bool.true_or]

def b8965 : Bucket := ([6744, 370, 1489], [[10, 6, 6, 4, 3, 2, 2, 1, 1, 1], [10, 7, 5, 4, 3, 3, 1, 1, 1, 1]])

private theorem hs8965 : b8965.2.all (fun w => decide (numericShortKey w = b8965.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8965 : (mixedCheck b8965 || distinguishes numericPairs b8965) = true := by
  rw [show mixedCheck b8965 = true from (numericMixedCheck_eq b8965).symm.trans (by decide +kernel : numericMixedCheck b8965 = true), Bool.true_or]

def b8966 : Bucket := ([6745, 380, 1561], [[10, 6, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs8966 : b8966.2.all (fun w => decide (numericShortKey w = b8966.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8966 : (mixedCheck b8966 || distinguishes numericPairs b8966) = true := by
  rw [show mixedCheck b8966 = true from (numericMixedCheck_eq b8966).symm.trans (by decide +kernel : numericMixedCheck b8966 = true), Bool.true_or]

def b8967 : Bucket := ([6754, 378, 1540], [[10, 7, 4, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs8967 : b8967.2.all (fun w => decide (numericShortKey w = b8967.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8967 : (mixedCheck b8967 || distinguishes numericPairs b8967) = true := by
  rw [show mixedCheck b8967 = true from (numericMixedCheck_eq b8967).symm.trans (by decide +kernel : numericMixedCheck b8967 = true), Bool.true_or]

def b8968 : Bucket := ([6766, 376, 1534], [[10, 6, 4, 4, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs8968 : b8968.2.all (fun w => decide (numericShortKey w = b8968.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8968 : (mixedCheck b8968 || distinguishes numericPairs b8968) = true := by
  rw [show mixedCheck b8968 = true from (numericMixedCheck_eq b8968).symm.trans (by decide +kernel : numericMixedCheck b8968 = true), Bool.true_or]

def b8969 : Bucket := ([6767, 381, 1565], [[10, 7, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8969 : b8969.2.all (fun w => decide (numericShortKey w = b8969.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8969 : (mixedCheck b8969 || distinguishes numericPairs b8969) = true := by
  rw [show mixedCheck b8969 = true from (numericMixedCheck_eq b8969).symm.trans (by decide +kernel : numericMixedCheck b8969 = true), Bool.true_or]

def b8970 : Bucket := ([6779, 375, 1515], [[9, 7, 5, 4, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8970 : b8970.2.all (fun w => decide (numericShortKey w = b8970.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8970 : (mixedCheck b8970 || distinguishes numericPairs b8970) = true := by
  rw [show mixedCheck b8970 = true from (numericMixedCheck_eq b8970).symm.trans (by decide +kernel : numericMixedCheck b8970 = true), Bool.true_or]

def b8971 : Bucket := ([6797, 377, 1533], [[9, 7, 5, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs8971 : b8971.2.all (fun w => decide (numericShortKey w = b8971.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8971 : (mixedCheck b8971 || distinguishes numericPairs b8971) = true := by
  rw [show mixedCheck b8971 = true from (numericMixedCheck_eq b8971).symm.trans (by decide +kernel : numericMixedCheck b8971 = true), Bool.true_or]

def b8972 : Bucket := ([6800, 382, 1571], [[10, 7, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs8972 : b8972.2.all (fun w => decide (numericShortKey w = b8972.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8972 : (mixedCheck b8972 || distinguishes numericPairs b8972) = true := by
  rw [show mixedCheck b8972 = true from (numericMixedCheck_eq b8972).symm.trans (by decide +kernel : numericMixedCheck b8972 = true), Bool.true_or]

def b8973 : Bucket := ([6801, 368, 1461], [[9, 8, 5, 4, 3, 2, 2, 1, 1, 1]])

private theorem hs8973 : b8973.2.all (fun w => decide (numericShortKey w = b8973.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8973 : (mixedCheck b8973 || distinguishes numericPairs b8973) = true := by
  rw [show mixedCheck b8973 = true from (numericMixedCheck_eq b8973).symm.trans (by decide +kernel : numericMixedCheck b8973 = true), Bool.true_or]

def b8974 : Bucket := ([6814, 385, 1599], [[11, 6, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs8974 : b8974.2.all (fun w => decide (numericShortKey w = b8974.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8974 : (mixedCheck b8974 || distinguishes numericPairs b8974) = true := by
  rw [show mixedCheck b8974 = true from (numericMixedCheck_eq b8974).symm.trans (by decide +kernel : numericMixedCheck b8974 = true), Bool.true_or]

def b8975 : Bucket := ([6828, 380, 1567], [[10, 6, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs8975 : b8975.2.all (fun w => decide (numericShortKey w = b8975.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8975 : (mixedCheck b8975 || distinguishes numericPairs b8975) = true := by
  rw [show mixedCheck b8975 = true from (numericMixedCheck_eq b8975).symm.trans (by decide +kernel : numericMixedCheck b8975 = true), Bool.true_or]

def b8976 : Bucket := ([6831, 374, 1511], [[10, 7, 5, 3, 3, 2, 2, 2, 1, 1], [10, 8, 5, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs8976 : b8976.2.all (fun w => decide (numericShortKey w = b8976.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8976 : (mixedCheck b8976 || distinguishes numericPairs b8976) = true := by
  rw [show mixedCheck b8976 = true from (numericMixedCheck_eq b8976).symm.trans (by decide +kernel : numericMixedCheck b8976 = true), Bool.true_or]

def b8977 : Bucket := ([6831, 377, 1541], [[10, 6, 5, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs8977 : b8977.2.all (fun w => decide (numericShortKey w = b8977.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8977 : (mixedCheck b8977 || distinguishes numericPairs b8977) = true := by
  rw [show mixedCheck b8977 = true from (numericMixedCheck_eq b8977).symm.trans (by decide +kernel : numericMixedCheck b8977 = true), Bool.true_or]

def b8978 : Bucket := ([6842, 379, 1555], [[10, 6, 5, 4, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs8978 : b8978.2.all (fun w => decide (numericShortKey w = b8978.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8978 : (mixedCheck b8978 || distinguishes numericPairs b8978) = true := by
  rw [show mixedCheck b8978 = true from (numericMixedCheck_eq b8978).symm.trans (by decide +kernel : numericMixedCheck b8978 = true), Bool.true_or]

def b8979 : Bucket := ([6842, 382, 1575], [[10, 7, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs8979 : b8979.2.all (fun w => decide (numericShortKey w = b8979.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8979 : (mixedCheck b8979 || distinguishes numericPairs b8979) = true := by
  rw [show mixedCheck b8979 = true from (numericMixedCheck_eq b8979).symm.trans (by decide +kernel : numericMixedCheck b8979 = true), Bool.true_or]

def b8980 : Bucket := ([6875, 381, 1575], [[11, 6, 4, 4, 3, 2, 2, 1, 1, 1, 1], [11, 7, 5, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs8980 : b8980.2.all (fun w => decide (numericShortKey w = b8980.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8980 : (mixedCheck b8980 || distinguishes numericPairs b8980) = true := by
  rw [show mixedCheck b8980 = true from (numericMixedCheck_eq b8980).symm.trans (by decide +kernel : numericMixedCheck b8980 = true), Bool.true_or]

def b8981 : Bucket := ([6901, 366, 1455], [[9, 7, 6, 4, 3, 2, 2, 1, 1, 1]])

private theorem hs8981 : b8981.2.all (fun w => decide (numericShortKey w = b8981.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8981 : (mixedCheck b8981 || distinguishes numericPairs b8981) = true := by
  rw [show mixedCheck b8981 = true from (numericMixedCheck_eq b8981).symm.trans (by decide +kernel : numericMixedCheck b8981 = true), Bool.true_or]

def b8982 : Bucket := ([6910, 369, 1486], [[9, 6, 5, 4, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs8982 : b8982.2.all (fun w => decide (numericShortKey w = b8982.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8982 : (mixedCheck b8982 || distinguishes numericPairs b8982) = true := by
  rw [show mixedCheck b8982 = true from (numericMixedCheck_eq b8982).symm.trans (by decide +kernel : numericMixedCheck b8982 = true), Bool.true_or]

def b8983 : Bucket := ([6911, 381, 1575], [[10, 6, 5, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs8983 : b8983.2.all (fun w => decide (numericShortKey w = b8983.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8983 : (mixedCheck b8983 || distinguishes numericPairs b8983) = true := by
  rw [show mixedCheck b8983 = true from (numericMixedCheck_eq b8983).symm.trans (by decide +kernel : numericMixedCheck b8983 = true), Bool.true_or]

def b8984 : Bucket := ([6915, 378, 1552], [[10, 7, 5, 4, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs8984 : b8984.2.all (fun w => decide (numericShortKey w = b8984.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8984 : (mixedCheck b8984 || distinguishes numericPairs b8984) = true := by
  rw [show mixedCheck b8984 = true from (numericMixedCheck_eq b8984).symm.trans (by decide +kernel : numericMixedCheck b8984 = true), Bool.true_or]

def b8985 : Bucket := ([6938, 366, 1458], [[9, 7, 5, 4, 3, 3, 2, 1, 1, 1]])

private theorem hs8985 : b8985.2.all (fun w => decide (numericShortKey w = b8985.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8985 : (mixedCheck b8985 || distinguishes numericPairs b8985) = true := by
  rw [show mixedCheck b8985 = true from (numericMixedCheck_eq b8985).symm.trans (by decide +kernel : numericMixedCheck b8985 = true), Bool.true_or]

def b8986 : Bucket := ([6942, 378, 1554], [[10, 7, 4, 4, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs8986 : b8986.2.all (fun w => decide (numericShortKey w = b8986.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8986 : (mixedCheck b8986 || distinguishes numericPairs b8986) = true := by
  rw [show mixedCheck b8986 = true from (numericMixedCheck_eq b8986).symm.trans (by decide +kernel : numericMixedCheck b8986 = true), Bool.true_or]

def b8987 : Bucket := ([6947, 368, 1467], [[9, 7, 5, 4, 3, 2, 2, 2, 1, 1]])

private theorem hs8987 : b8987.2.all (fun w => decide (numericShortKey w = b8987.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8987 : (mixedCheck b8987 || distinguishes numericPairs b8987) = true := by
  rw [show mixedCheck b8987 = true from (numericMixedCheck_eq b8987).symm.trans (by decide +kernel : numericMixedCheck b8987 = true), Bool.true_or]

def b8988 : Bucket := ([6966, 383, 1588], [[11, 7, 4, 3, 3, 2, 2, 1, 1, 1, 1], [11, 7, 5, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs8988 : b8988.2.all (fun w => decide (numericShortKey w = b8988.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8988 : (mixedCheck b8988 || distinguishes numericPairs b8988) = true := by
  rw [show mixedCheck b8988 = true from (numericMixedCheck_eq b8988).symm.trans (by decide +kernel : numericMixedCheck b8988 = true), Bool.true_or]

def b8989 : Bucket := ([6974, 380, 1570], [[11, 6, 5, 4, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs8989 : b8989.2.all (fun w => decide (numericShortKey w = b8989.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8989 : (mixedCheck b8989 || distinguishes numericPairs b8989) = true := by
  rw [show mixedCheck b8989 = true from (numericMixedCheck_eq b8989).symm.trans (by decide +kernel : numericMixedCheck b8989 = true), Bool.true_or]

def b8990 : Bucket := ([6978, 382, 1585], [[11, 6, 5, 3, 3, 2, 2, 1, 1, 1, 1], [11, 7, 5, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs8990 : b8990.2.all (fun w => decide (numericShortKey w = b8990.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8990 : (mixedCheck b8990 || distinguishes numericPairs b8990) = true := by
  rw [show mixedCheck b8990 = true from (numericMixedCheck_eq b8990).symm.trans (by decide +kernel : numericMixedCheck b8990 = true), Bool.true_or]

def b8991 : Bucket := ([6980, 370, 1495], [[10, 6, 5, 4, 3, 3, 2, 1, 1, 1], [10, 7, 6, 4, 3, 2, 1, 1, 1, 1]])

private theorem hs8991 : b8991.2.all (fun w => decide (numericShortKey w = b8991.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8991 : (mixedCheck b8991 || distinguishes numericPairs b8991) = true := by
  rw [show mixedCheck b8991 = true from (numericMixedCheck_eq b8991).symm.trans (by decide +kernel : numericMixedCheck b8991 = true), Bool.true_or]

def b8992 : Bucket := ([6998, 372, 1505], [[10, 6, 5, 4, 3, 2, 2, 2, 1, 1], [10, 8, 5, 4, 3, 2, 1, 1, 1, 1]])

private theorem hs8992 : b8992.2.all (fun w => decide (numericShortKey w = b8992.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8992 : (mixedCheck b8992 || distinguishes numericPairs b8992) = true := by
  rw [show mixedCheck b8992 = true from (numericMixedCheck_eq b8992).symm.trans (by decide +kernel : numericMixedCheck b8992 = true), Bool.true_or]

def b8993 : Bucket := ([7004, 371, 1499], [[9, 6, 5, 4, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs8993 : b8993.2.all (fun w => decide (numericShortKey w = b8993.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8993 : (mixedCheck b8993 || distinguishes numericPairs b8993) = true := by
  rw [show mixedCheck b8993 = true from (numericMixedCheck_eq b8993).symm.trans (by decide +kernel : numericMixedCheck b8993 = true), Bool.true_or]

def b8994 : Bucket := ([7049, 375, 1530], [[9, 6, 5, 4, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs8994 : b8994.2.all (fun w => decide (numericShortKey w = b8994.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8994 : (mixedCheck b8994 || distinguishes numericPairs b8994) = true := by
  rw [show mixedCheck b8994 = true from (numericMixedCheck_eq b8994).symm.trans (by decide +kernel : numericMixedCheck b8994 = true), Bool.true_or]

def b8995 : Bucket := ([7159, 379, 1565], [[10, 7, 5, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs8995 : b8995.2.all (fun w => decide (numericShortKey w = b8995.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8995 : (mixedCheck b8995 || distinguishes numericPairs b8995) = true := by
  rw [show mixedCheck b8995 = true from (numericMixedCheck_eq b8995).symm.trans (by decide +kernel : numericMixedCheck b8995 = true), Bool.true_or]

def b8996 : Bucket := ([7217, 377, 1552], [[10, 7, 5, 4, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs8996 : b8996.2.all (fun w => decide (numericShortKey w = b8996.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8996 : (mixedCheck b8996 || distinguishes numericPairs b8996) = true := by
  rw [show mixedCheck b8996 = true from (numericMixedCheck_eq b8996).symm.trans (by decide +kernel : numericMixedCheck b8996 = true), Bool.true_or]

def b8997 : Bucket := ([7250, 373, 1518], [[9, 7, 5, 4, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs8997 : b8997.2.all (fun w => decide (numericShortKey w = b8997.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8997 : (mixedCheck b8997 || distinguishes numericPairs b8997) = true := by
  rw [show mixedCheck b8997 = true from (numericMixedCheck_eq b8997).symm.trans (by decide +kernel : numericMixedCheck b8997 = true), Bool.true_or]

def b8998 : Bucket := ([7307, 377, 1557], [[10, 6, 5, 4, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs8998 : b8998.2.all (fun w => decide (numericShortKey w = b8998.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8998 : (mixedCheck b8998 || distinguishes numericPairs b8998) = true := by
  rw [show mixedCheck b8998 = true from (numericMixedCheck_eq b8998).symm.trans (by decide +kernel : numericMixedCheck b8998 = true), Bool.true_or]

def b8999 : Bucket := ([7480, 374, 1535], [[10, 7, 5, 4, 3, 2, 2, 1, 1, 1]])

private theorem hs8999 : b8999.2.all (fun w => decide (numericShortKey w = b8999.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass8999 : (mixedCheck b8999 || distinguishes numericPairs b8999) = true := by
  rw [show mixedCheck b8999 = true from (numericMixedCheck_eq b8999).symm.trans (by decide +kernel : numericMixedCheck b8999 = true), Bool.true_or]

def chunk70 : List Bucket := [b8960, b8961, b8962, b8963, b8964, b8965, b8966, b8967, b8968, b8969, b8970, b8971, b8972, b8973, b8974, b8975, b8976, b8977, b8978, b8979, b8980, b8981, b8982, b8983, b8984, b8985, b8986, b8987, b8988, b8989, b8990, b8991, b8992, b8993, b8994, b8995, b8996, b8997, b8998, b8999]

theorem chunk70_checks : chunk70.all (fun g => mixedCheck g || distinguishes numericPairs g) = true := by
  simp only [chunk70, List.all_cons, List.all_nil, Bool.true_and, pass8960, pass8961, pass8962, pass8963, pass8964, pass8965, pass8966, pass8967, pass8968, pass8969, pass8970, pass8971, pass8972, pass8973, pass8974, pass8975, pass8976, pass8977, pass8978, pass8979, pass8980, pass8981, pass8982, pass8983, pass8984, pass8985, pass8986, pass8987, pass8988, pass8989, pass8990, pass8991, pass8992, pass8993, pass8994, pass8995, pass8996, pass8997, pass8998, pass8999]

theorem chunk70_keys : chunk70.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk70, List.all_cons, List.all_nil, Bool.true_and, hs8960, hs8961, hs8962, hs8963, hs8964, hs8965, hs8966, hs8967, hs8968, hs8969, hs8970, hs8971, hs8972, hs8973, hs8974, hs8975, hs8976, hs8977, hs8978, hs8979, hs8980, hs8981, hs8982, hs8983, hs8984, hs8985, hs8986, hs8987, hs8988, hs8989, hs8990, hs8991, hs8992, hs8993, hs8994, hs8995, hs8996, hs8997, hs8998, hs8999]

end AllDiagrams.NumericCompact36
