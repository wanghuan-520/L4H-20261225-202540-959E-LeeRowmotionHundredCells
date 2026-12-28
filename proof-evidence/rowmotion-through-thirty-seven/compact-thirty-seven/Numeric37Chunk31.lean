import ReturnFeature

import ListCornerPeriodComparison

import MemoKey

namespace AllDiagrams.NumericCompact37

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b3968 : Bucket := ([3448, 374, 1276], [[9, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3968 : b3968.2.all (fun w => decide (numericShortKey w = b3968.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3968 : (mixedCheck b3968 || distinguishes numericPairs b3968) = true := by
  rw [show mixedCheck b3968 = true from (numericMixedCheck_eq b3968).symm.trans (by decide +kernel : numericMixedCheck b3968 = true), Bool.true_or]

private theorem pass3968 : (mixedCheck b3968 || distinguishes numericPairs b3968 || distinguishes (singletonReturnSignature [32]) b3968) = true := by
  rw [baseline3968, Bool.true_or]

def b3969 : Bucket := ([3449, 347, 1153], [[6, 4, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs3969 : b3969.2.all (fun w => decide (numericShortKey w = b3969.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3969 : (mixedCheck b3969 || distinguishes numericPairs b3969) = true := by
  rw [show mixedCheck b3969 = true from (numericMixedCheck_eq b3969).symm.trans (by decide +kernel : numericMixedCheck b3969 = true), Bool.true_or]

private theorem pass3969 : (mixedCheck b3969 || distinguishes numericPairs b3969 || distinguishes (singletonReturnSignature [32]) b3969) = true := by
  rw [baseline3969, Bool.true_or]

def b3970 : Bucket := ([3449, 354, 1179], [[5, 5, 5, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs3970 : b3970.2.all (fun w => decide (numericShortKey w = b3970.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3970 : (mixedCheck b3970 || distinguishes numericPairs b3970) = true := by
  rw [show mixedCheck b3970 = true from (numericMixedCheck_eq b3970).symm.trans (by decide +kernel : numericMixedCheck b3970 = true), Bool.true_or]

private theorem pass3970 : (mixedCheck b3970 || distinguishes numericPairs b3970 || distinguishes (singletonReturnSignature [32]) b3970) = true := by
  rw [baseline3970, Bool.true_or]

def b3971 : Bucket := ([3450, 337, 1083], [[6, 6, 6, 5, 5, 3, 3, 1, 1, 1]])

private theorem hs3971 : b3971.2.all (fun w => decide (numericShortKey w = b3971.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3971 : (mixedCheck b3971 || distinguishes numericPairs b3971) = true := by
  rw [show mixedCheck b3971 = true from (numericMixedCheck_eq b3971).symm.trans (by decide +kernel : numericMixedCheck b3971 = true), Bool.true_or]

private theorem pass3971 : (mixedCheck b3971 || distinguishes numericPairs b3971 || distinguishes (singletonReturnSignature [32]) b3971) = true := by
  rw [baseline3971, Bool.true_or]

def b3972 : Bucket := ([3450, 347, 1175], [[8, 4, 4, 4, 4, 4, 4, 1, 1, 1, 1, 1]])

private theorem hs3972 : b3972.2.all (fun w => decide (numericShortKey w = b3972.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3972 : (mixedCheck b3972 || distinguishes numericPairs b3972) = true := by
  rw [show mixedCheck b3972 = true from (numericMixedCheck_eq b3972).symm.trans (by decide +kernel : numericMixedCheck b3972 = true), Bool.true_or]

private theorem pass3972 : (mixedCheck b3972 || distinguishes numericPairs b3972 || distinguishes (singletonReturnSignature [32]) b3972) = true := by
  rw [baseline3972, Bool.true_or]

def b3973 : Bucket := ([3451, 347, 1160], [[6, 5, 3, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs3973 : b3973.2.all (fun w => decide (numericShortKey w = b3973.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3973 : (mixedCheck b3973 || distinguishes numericPairs b3973) = true := by
  rw [show mixedCheck b3973 = true from (numericMixedCheck_eq b3973).symm.trans (by decide +kernel : numericMixedCheck b3973 = true), Bool.true_or]

private theorem pass3973 : (mixedCheck b3973 || distinguishes numericPairs b3973 || distinguishes (singletonReturnSignature [32]) b3973) = true := by
  rw [baseline3973, Bool.true_or]

def b3974 : Bucket := ([3451, 366, 1168], [[7, 6, 6, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3974 : b3974.2.all (fun w => decide (numericShortKey w = b3974.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3974 : (mixedCheck b3974 || distinguishes numericPairs b3974) = true := by
  rw [show mixedCheck b3974 = true from (numericMixedCheck_eq b3974).symm.trans (by decide +kernel : numericMixedCheck b3974 = true), Bool.true_or]

private theorem pass3974 : (mixedCheck b3974 || distinguishes numericPairs b3974 || distinguishes (singletonReturnSignature [32]) b3974) = true := by
  rw [baseline3974, Bool.true_or]

def b3975 : Bucket := ([3452, 359, 1190], [[7, 6, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs3975 : b3975.2.all (fun w => decide (numericShortKey w = b3975.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3975 : (mixedCheck b3975 || distinguishes numericPairs b3975) = true := by
  rw [show mixedCheck b3975 = true from (numericMixedCheck_eq b3975).symm.trans (by decide +kernel : numericMixedCheck b3975 = true), Bool.true_or]

private theorem pass3975 : (mixedCheck b3975 || distinguishes numericPairs b3975 || distinguishes (singletonReturnSignature [32]) b3975) = true := by
  rw [baseline3975, Bool.true_or]

def b3976 : Bucket := ([3452, 371, 1262], [[7, 6, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3976 : b3976.2.all (fun w => decide (numericShortKey w = b3976.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3976 : (mixedCheck b3976 || distinguishes numericPairs b3976) = true := by
  rw [show mixedCheck b3976 = true from (numericMixedCheck_eq b3976).symm.trans (by decide +kernel : numericMixedCheck b3976 = true), Bool.true_or]

private theorem pass3976 : (mixedCheck b3976 || distinguishes numericPairs b3976 || distinguishes (singletonReturnSignature [32]) b3976) = true := by
  rw [baseline3976, Bool.true_or]

def b3977 : Bucket := ([3452, 373, 1279], [[7, 7, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs3977 : b3977.2.all (fun w => decide (numericShortKey w = b3977.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3977 : (mixedCheck b3977 || distinguishes numericPairs b3977) = true := by
  rw [show mixedCheck b3977 = true from (numericMixedCheck_eq b3977).symm.trans (by decide +kernel : numericMixedCheck b3977 = true), Bool.true_or]

private theorem pass3977 : (mixedCheck b3977 || distinguishes numericPairs b3977 || distinguishes (singletonReturnSignature [32]) b3977) = true := by
  rw [baseline3977, Bool.true_or]

def b3978 : Bucket := ([3452, 384, 1274], [[9, 7, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3978 : b3978.2.all (fun w => decide (numericShortKey w = b3978.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3978 : (mixedCheck b3978 || distinguishes numericPairs b3978) = true := by
  rw [show mixedCheck b3978 = true from (numericMixedCheck_eq b3978).symm.trans (by decide +kernel : numericMixedCheck b3978 = true), Bool.true_or]

private theorem pass3978 : (mixedCheck b3978 || distinguishes numericPairs b3978 || distinguishes (singletonReturnSignature [32]) b3978) = true := by
  rw [baseline3978, Bool.true_or]

def b3979 : Bucket := ([3454, 378, 1274], [[8, 7, 6, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3979 : b3979.2.all (fun w => decide (numericShortKey w = b3979.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3979 : (mixedCheck b3979 || distinguishes numericPairs b3979) = true := by
  rw [show mixedCheck b3979 = true from (numericMixedCheck_eq b3979).symm.trans (by decide +kernel : numericMixedCheck b3979 = true), Bool.true_or]

private theorem pass3979 : (mixedCheck b3979 || distinguishes numericPairs b3979 || distinguishes (singletonReturnSignature [32]) b3979) = true := by
  rw [baseline3979, Bool.true_or]

def b3980 : Bucket := ([3458, 372, 1252], [[7, 5, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3980 : b3980.2.all (fun w => decide (numericShortKey w = b3980.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3980 : (mixedCheck b3980 || distinguishes numericPairs b3980) = true := by
  rw [show mixedCheck b3980 = true from (numericMixedCheck_eq b3980).symm.trans (by decide +kernel : numericMixedCheck b3980 = true), Bool.true_or]

private theorem pass3980 : (mixedCheck b3980 || distinguishes numericPairs b3980 || distinguishes (singletonReturnSignature [32]) b3980) = true := by
  rw [baseline3980, Bool.true_or]

def b3981 : Bucket := ([3459, 331, 1050], [[7, 7, 7, 7, 4, 2, 1, 1, 1]])

private theorem hs3981 : b3981.2.all (fun w => decide (numericShortKey w = b3981.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3981 : (mixedCheck b3981 || distinguishes numericPairs b3981) = true := by
  rw [show mixedCheck b3981 = true from (numericMixedCheck_eq b3981).symm.trans (by decide +kernel : numericMixedCheck b3981 = true), Bool.true_or]

private theorem pass3981 : (mixedCheck b3981 || distinguishes numericPairs b3981 || distinguishes (singletonReturnSignature [32]) b3981) = true := by
  rw [baseline3981, Bool.true_or]

def b3982 : Bucket := ([3459, 355, 1197], [[10, 4, 3, 3, 3, 3, 3, 3, 3, 1, 1]])

private theorem hs3982 : b3982.2.all (fun w => decide (numericShortKey w = b3982.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3982 : (mixedCheck b3982 || distinguishes numericPairs b3982) = true := by
  rw [show mixedCheck b3982 = true from (numericMixedCheck_eq b3982).symm.trans (by decide +kernel : numericMixedCheck b3982 = true), Bool.true_or]

private theorem pass3982 : (mixedCheck b3982 || distinguishes numericPairs b3982 || distinguishes (singletonReturnSignature [32]) b3982) = true := by
  rw [baseline3982, Bool.true_or]

def b3983 : Bucket := ([3459, 367, 1289], [[8, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs3983 : b3983.2.all (fun w => decide (numericShortKey w = b3983.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3983 : (mixedCheck b3983 || distinguishes numericPairs b3983) = true := by
  rw [show mixedCheck b3983 = true from (numericMixedCheck_eq b3983).symm.trans (by decide +kernel : numericMixedCheck b3983 = true), Bool.true_or]

private theorem pass3983 : (mixedCheck b3983 || distinguishes numericPairs b3983 || distinguishes (singletonReturnSignature [32]) b3983) = true := by
  rw [baseline3983, Bool.true_or]

def b3984 : Bucket := ([3459, 401, 1456], [[13, 6, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3984 : b3984.2.all (fun w => decide (numericShortKey w = b3984.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3984 : (mixedCheck b3984 || distinguishes numericPairs b3984) = true := by
  rw [show mixedCheck b3984 = true from (numericMixedCheck_eq b3984).symm.trans (by decide +kernel : numericMixedCheck b3984 = true), Bool.true_or]

private theorem pass3984 : (mixedCheck b3984 || distinguishes numericPairs b3984 || distinguishes (singletonReturnSignature [32]) b3984) = true := by
  rw [baseline3984, Bool.true_or]

def b3985 : Bucket := ([3460, 333, 1045], [[6, 5, 5, 5, 5, 3, 3, 2, 2, 1]])

private theorem hs3985 : b3985.2.all (fun w => decide (numericShortKey w = b3985.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3985 : (mixedCheck b3985 || distinguishes numericPairs b3985) = true := by
  rw [show mixedCheck b3985 = true from (numericMixedCheck_eq b3985).symm.trans (by decide +kernel : numericMixedCheck b3985 = true), Bool.true_or]

private theorem pass3985 : (mixedCheck b3985 || distinguishes numericPairs b3985 || distinguishes (singletonReturnSignature [32]) b3985) = true := by
  rw [baseline3985, Bool.true_or]

def b3986 : Bucket := ([3461, 344, 1136], [[6, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs3986 : b3986.2.all (fun w => decide (numericShortKey w = b3986.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3986 : (mixedCheck b3986 || distinguishes numericPairs b3986) = true := by
  rw [show mixedCheck b3986 = true from (numericMixedCheck_eq b3986).symm.trans (by decide +kernel : numericMixedCheck b3986 = true), Bool.true_or]

private theorem pass3986 : (mixedCheck b3986 || distinguishes numericPairs b3986 || distinguishes (singletonReturnSignature [32]) b3986) = true := by
  rw [baseline3986, Bool.true_or]

def b3987 : Bucket := ([3461, 362, 1198], [[6, 4, 4, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3987 : b3987.2.all (fun w => decide (numericShortKey w = b3987.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3987 : (mixedCheck b3987 || distinguishes numericPairs b3987) = true := by
  rw [show mixedCheck b3987 = true from (numericMixedCheck_eq b3987).symm.trans (by decide +kernel : numericMixedCheck b3987 = true), Bool.true_or]

private theorem pass3987 : (mixedCheck b3987 || distinguishes numericPairs b3987 || distinguishes (singletonReturnSignature [32]) b3987) = true := by
  rw [baseline3987, Bool.true_or]

def b3988 : Bucket := ([3461, 388, 1342], [[10, 5, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3988 : b3988.2.all (fun w => decide (numericShortKey w = b3988.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3988 : (mixedCheck b3988 || distinguishes numericPairs b3988) = true := by
  rw [show mixedCheck b3988 = true from (numericMixedCheck_eq b3988).symm.trans (by decide +kernel : numericMixedCheck b3988 = true), Bool.true_or]

private theorem pass3988 : (mixedCheck b3988 || distinguishes numericPairs b3988 || distinguishes (singletonReturnSignature [32]) b3988) = true := by
  rw [baseline3988, Bool.true_or]

def b3989 : Bucket := ([3462, 326, 1032], [[7, 6, 4, 4, 4, 4, 4, 3, 1]])

private theorem hs3989 : b3989.2.all (fun w => decide (numericShortKey w = b3989.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3989 : (mixedCheck b3989 || distinguishes numericPairs b3989) = true := by
  rw [show mixedCheck b3989 = true from (numericMixedCheck_eq b3989).symm.trans (by decide +kernel : numericMixedCheck b3989 = true), Bool.true_or]

private theorem pass3989 : (mixedCheck b3989 || distinguishes numericPairs b3989 || distinguishes (singletonReturnSignature [32]) b3989) = true := by
  rw [baseline3989, Bool.true_or]

def b3990 : Bucket := ([3462, 351, 1193], [[10, 4, 4, 4, 4, 4, 4, 1, 1, 1], [10, 7, 7, 7, 1, 1, 1, 1, 1, 1]])

private theorem hs3990 : b3990.2.all (fun w => decide (numericShortKey w = b3990.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3990 : (mixedCheck b3990 || distinguishes numericPairs b3990) = true := by
  rw [show mixedCheck b3990 = true from (numericMixedCheck_eq b3990).symm.trans (by decide +kernel : numericMixedCheck b3990 = true), Bool.true_or]

private theorem pass3990 : (mixedCheck b3990 || distinguishes numericPairs b3990 || distinguishes (singletonReturnSignature [32]) b3990) = true := by
  rw [baseline3990, Bool.true_or]

def b3991 : Bucket := ([3462, 353, 1161], [[6, 6, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs3991 : b3991.2.all (fun w => decide (numericShortKey w = b3991.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3991 : (mixedCheck b3991 || distinguishes numericPairs b3991) = true := by
  rw [show mixedCheck b3991 = true from (numericMixedCheck_eq b3991).symm.trans (by decide +kernel : numericMixedCheck b3991 = true), Bool.true_or]

private theorem pass3991 : (mixedCheck b3991 || distinguishes numericPairs b3991 || distinguishes (singletonReturnSignature [32]) b3991) = true := by
  rw [baseline3991, Bool.true_or]

def b3992 : Bucket := ([3463, 382, 1273], [[8, 8, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3992 : b3992.2.all (fun w => decide (numericShortKey w = b3992.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3992 : (mixedCheck b3992 || distinguishes numericPairs b3992) = true := by
  rw [show mixedCheck b3992 = true from (numericMixedCheck_eq b3992).symm.trans (by decide +kernel : numericMixedCheck b3992 = true), Bool.true_or]

private theorem pass3992 : (mixedCheck b3992 || distinguishes numericPairs b3992 || distinguishes (singletonReturnSignature [32]) b3992) = true := by
  rw [baseline3992, Bool.true_or]

def b3993 : Bucket := ([3465, 352, 1170], [[6, 4, 4, 4, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3993 : b3993.2.all (fun w => decide (numericShortKey w = b3993.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3993 : (mixedCheck b3993 || distinguishes numericPairs b3993) = true := by
  rw [show mixedCheck b3993 = true from (numericMixedCheck_eq b3993).symm.trans (by decide +kernel : numericMixedCheck b3993 = true), Bool.true_or]

private theorem pass3993 : (mixedCheck b3993 || distinguishes numericPairs b3993 || distinguishes (singletonReturnSignature [32]) b3993) = true := by
  rw [baseline3993, Bool.true_or]

def b3994 : Bucket := ([3465, 354, 1196], [[7, 4, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs3994 : b3994.2.all (fun w => decide (numericShortKey w = b3994.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3994 : (mixedCheck b3994 || distinguishes numericPairs b3994) = true := by
  rw [show mixedCheck b3994 = true from (numericMixedCheck_eq b3994).symm.trans (by decide +kernel : numericMixedCheck b3994 = true), Bool.true_or]

private theorem pass3994 : (mixedCheck b3994 || distinguishes numericPairs b3994 || distinguishes (singletonReturnSignature [32]) b3994) = true := by
  rw [baseline3994, Bool.true_or]

def b3995 : Bucket := ([3465, 355, 1183], [[5, 5, 5, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs3995 : b3995.2.all (fun w => decide (numericShortKey w = b3995.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3995 : (mixedCheck b3995 || distinguishes numericPairs b3995) = true := by
  rw [show mixedCheck b3995 = true from (numericMixedCheck_eq b3995).symm.trans (by decide +kernel : numericMixedCheck b3995 = true), Bool.true_or]

private theorem pass3995 : (mixedCheck b3995 || distinguishes numericPairs b3995 || distinguishes (singletonReturnSignature [32]) b3995) = true := by
  rw [baseline3995, Bool.true_or]

def b3996 : Bucket := ([3465, 361, 1170], [[6, 6, 6, 6, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3996 : b3996.2.all (fun w => decide (numericShortKey w = b3996.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3996 : (mixedCheck b3996 || distinguishes numericPairs b3996) = true := by
  rw [show mixedCheck b3996 = true from (numericMixedCheck_eq b3996).symm.trans (by decide +kernel : numericMixedCheck b3996 = true), Bool.true_or]

private theorem pass3996 : (mixedCheck b3996 || distinguishes numericPairs b3996 || distinguishes (singletonReturnSignature [32]) b3996) = true := by
  rw [baseline3996, Bool.true_or]

def b3997 : Bucket := ([3466, 334, 1056], [[6, 5, 5, 4, 4, 4, 3, 2, 2, 2]])

private theorem hs3997 : b3997.2.all (fun w => decide (numericShortKey w = b3997.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3997 : (mixedCheck b3997 || distinguishes numericPairs b3997) = true := by
  rw [show mixedCheck b3997 = true from (numericMixedCheck_eq b3997).symm.trans (by decide +kernel : numericMixedCheck b3997 = true), Bool.true_or]

private theorem pass3997 : (mixedCheck b3997 || distinguishes numericPairs b3997 || distinguishes (singletonReturnSignature [32]) b3997) = true := by
  rw [baseline3997, Bool.true_or]

def b3998 : Bucket := ([3466, 354, 1178], [[5, 5, 4, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs3998 : b3998.2.all (fun w => decide (numericShortKey w = b3998.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3998 : (mixedCheck b3998 || distinguishes numericPairs b3998) = true := by
  rw [show mixedCheck b3998 = true from (numericMixedCheck_eq b3998).symm.trans (by decide +kernel : numericMixedCheck b3998 = true), Bool.true_or]

private theorem pass3998 : (mixedCheck b3998 || distinguishes numericPairs b3998 || distinguishes (singletonReturnSignature [32]) b3998) = true := by
  rw [baseline3998, Bool.true_or]

def b3999 : Bucket := ([3468, 364, 1186], [[6, 5, 4, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs3999 : b3999.2.all (fun w => decide (numericShortKey w = b3999.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline3999 : (mixedCheck b3999 || distinguishes numericPairs b3999) = true := by
  rw [show mixedCheck b3999 = true from (numericMixedCheck_eq b3999).symm.trans (by decide +kernel : numericMixedCheck b3999 = true), Bool.true_or]

private theorem pass3999 : (mixedCheck b3999 || distinguishes numericPairs b3999 || distinguishes (singletonReturnSignature [32]) b3999) = true := by
  rw [baseline3999, Bool.true_or]

def b4000 : Bucket := ([3469, 397, 1438], [[12, 9, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4000 : b4000.2.all (fun w => decide (numericShortKey w = b4000.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4000 : (mixedCheck b4000 || distinguishes numericPairs b4000) = true := by
  rw [show mixedCheck b4000 = true from (numericMixedCheck_eq b4000).symm.trans (by decide +kernel : numericMixedCheck b4000 = true), Bool.true_or]

private theorem pass4000 : (mixedCheck b4000 || distinguishes numericPairs b4000 || distinguishes (singletonReturnSignature [32]) b4000) = true := by
  rw [baseline4000, Bool.true_or]

def b4001 : Bucket := ([3470, 330, 1042], [[7, 5, 5, 4, 4, 3, 3, 3, 3]])

private theorem hs4001 : b4001.2.all (fun w => decide (numericShortKey w = b4001.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4001 : (mixedCheck b4001 || distinguishes numericPairs b4001) = true := by
  rw [show mixedCheck b4001 = true from (numericMixedCheck_eq b4001).symm.trans (by decide +kernel : numericMixedCheck b4001 = true), Bool.true_or]

private theorem pass4001 : (mixedCheck b4001 || distinguishes numericPairs b4001 || distinguishes (singletonReturnSignature [32]) b4001) = true := by
  rw [baseline4001, Bool.true_or]

def b4002 : Bucket := ([3470, 374, 1238], [[7, 6, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4002 : b4002.2.all (fun w => decide (numericShortKey w = b4002.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4002 : (mixedCheck b4002 || distinguishes numericPairs b4002) = true := by
  rw [show mixedCheck b4002 = true from (numericMixedCheck_eq b4002).symm.trans (by decide +kernel : numericMixedCheck b4002 = true), Bool.true_or]

private theorem pass4002 : (mixedCheck b4002 || distinguishes numericPairs b4002 || distinguishes (singletonReturnSignature [32]) b4002) = true := by
  rw [baseline4002, Bool.true_or]

def b4003 : Bucket := ([3470, 384, 1303], [[8, 8, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4003 : b4003.2.all (fun w => decide (numericShortKey w = b4003.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4003 : (mixedCheck b4003 || distinguishes numericPairs b4003) = true := by
  rw [show mixedCheck b4003 = true from (numericMixedCheck_eq b4003).symm.trans (by decide +kernel : numericMixedCheck b4003 = true), Bool.true_or]

private theorem pass4003 : (mixedCheck b4003 || distinguishes numericPairs b4003 || distinguishes (singletonReturnSignature [32]) b4003) = true := by
  rw [baseline4003, Bool.true_or]

def b4004 : Bucket := ([3471, 334, 1058], [[6, 5, 5, 4, 4, 3, 3, 3, 2, 2]])

private theorem hs4004 : b4004.2.all (fun w => decide (numericShortKey w = b4004.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4004 : (mixedCheck b4004 || distinguishes numericPairs b4004) = true := by
  rw [show mixedCheck b4004 = true from (numericMixedCheck_eq b4004).symm.trans (by decide +kernel : numericMixedCheck b4004 = true), Bool.true_or]

private theorem pass4004 : (mixedCheck b4004 || distinguishes numericPairs b4004 || distinguishes (singletonReturnSignature [32]) b4004) = true := by
  rw [baseline4004, Bool.true_or]

def b4005 : Bucket := ([3472, 341, 1124], [[7, 4, 4, 4, 4, 4, 3, 2, 2, 2, 1]])

private theorem hs4005 : b4005.2.all (fun w => decide (numericShortKey w = b4005.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4005 : (mixedCheck b4005 || distinguishes numericPairs b4005) = true := by
  rw [show mixedCheck b4005 = true from (numericMixedCheck_eq b4005).symm.trans (by decide +kernel : numericMixedCheck b4005 = true), Bool.true_or]

private theorem pass4005 : (mixedCheck b4005 || distinguishes numericPairs b4005 || distinguishes (singletonReturnSignature [32]) b4005) = true := by
  rw [baseline4005, Bool.true_or]

def b4006 : Bucket := ([3472, 352, 1182], [[6, 5, 3, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs4006 : b4006.2.all (fun w => decide (numericShortKey w = b4006.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4006 : (mixedCheck b4006 || distinguishes numericPairs b4006) = true := by
  rw [show mixedCheck b4006 = true from (numericMixedCheck_eq b4006).symm.trans (by decide +kernel : numericMixedCheck b4006 = true), Bool.true_or]

private theorem pass4006 : (mixedCheck b4006 || distinguishes numericPairs b4006 || distinguishes (singletonReturnSignature [32]) b4006) = true := by
  rw [baseline4006, Bool.true_or]

def b4007 : Bucket := ([3472, 365, 1225], [[7, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4007 : b4007.2.all (fun w => decide (numericShortKey w = b4007.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4007 : (mixedCheck b4007 || distinguishes numericPairs b4007) = true := by
  rw [show mixedCheck b4007 = true from (numericMixedCheck_eq b4007).symm.trans (by decide +kernel : numericMixedCheck b4007 = true), Bool.true_or]

private theorem pass4007 : (mixedCheck b4007 || distinguishes numericPairs b4007 || distinguishes (singletonReturnSignature [32]) b4007) = true := by
  rw [baseline4007, Bool.true_or]

def b4008 : Bucket := ([3472, 372, 1242], [[6, 6, 6, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4008 : b4008.2.all (fun w => decide (numericShortKey w = b4008.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4008 : (mixedCheck b4008 || distinguishes numericPairs b4008) = true := by
  rw [show mixedCheck b4008 = true from (numericMixedCheck_eq b4008).symm.trans (by decide +kernel : numericMixedCheck b4008 = true), Bool.true_or]

private theorem pass4008 : (mixedCheck b4008 || distinguishes numericPairs b4008 || distinguishes (singletonReturnSignature [32]) b4008) = true := by
  rw [baseline4008, Bool.true_or]

def b4009 : Bucket := ([3472, 387, 1378], [[10, 4, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4009 : b4009.2.all (fun w => decide (numericShortKey w = b4009.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4009 : (mixedCheck b4009 || distinguishes numericPairs b4009) = true := by
  rw [show mixedCheck b4009 = true from (numericMixedCheck_eq b4009).symm.trans (by decide +kernel : numericMixedCheck b4009 = true), Bool.true_or]

private theorem pass4009 : (mixedCheck b4009 || distinguishes numericPairs b4009 || distinguishes (singletonReturnSignature [32]) b4009) = true := by
  rw [baseline4009, Bool.true_or]

def b4010 : Bucket := ([3473, 365, 1250], [[7, 6, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs4010 : b4010.2.all (fun w => decide (numericShortKey w = b4010.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4010 : (mixedCheck b4010 || distinguishes numericPairs b4010) = true := by
  rw [show mixedCheck b4010 = true from (numericMixedCheck_eq b4010).symm.trans (by decide +kernel : numericMixedCheck b4010 = true), Bool.true_or]

private theorem pass4010 : (mixedCheck b4010 || distinguishes numericPairs b4010 || distinguishes (singletonReturnSignature [32]) b4010) = true := by
  rw [baseline4010, Bool.true_or]

def b4011 : Bucket := ([3473, 369, 1193], [[7, 6, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4011 : b4011.2.all (fun w => decide (numericShortKey w = b4011.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4011 : (mixedCheck b4011 || distinguishes numericPairs b4011) = true := by
  rw [show mixedCheck b4011 = true from (numericMixedCheck_eq b4011).symm.trans (by decide +kernel : numericMixedCheck b4011 = true), Bool.true_or]

private theorem pass4011 : (mixedCheck b4011 || distinguishes numericPairs b4011 || distinguishes (singletonReturnSignature [32]) b4011) = true := by
  rw [baseline4011, Bool.true_or]

def b4012 : Bucket := ([3474, 370, 1230], [[6, 6, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4012 : b4012.2.all (fun w => decide (numericShortKey w = b4012.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4012 : (mixedCheck b4012 || distinguishes numericPairs b4012) = true := by
  rw [show mixedCheck b4012 = true from (numericMixedCheck_eq b4012).symm.trans (by decide +kernel : numericMixedCheck b4012 = true), Bool.true_or]

private theorem pass4012 : (mixedCheck b4012 || distinguishes numericPairs b4012 || distinguishes (singletonReturnSignature [32]) b4012) = true := by
  rw [baseline4012, Bool.true_or]

def b4013 : Bucket := ([3474, 373, 1250], [[8, 6, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4013 : b4013.2.all (fun w => decide (numericShortKey w = b4013.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4013 : (mixedCheck b4013 || distinguishes numericPairs b4013) = true := by
  rw [show mixedCheck b4013 = true from (numericMixedCheck_eq b4013).symm.trans (by decide +kernel : numericMixedCheck b4013 = true), Bool.true_or]

private theorem pass4013 : (mixedCheck b4013 || distinguishes numericPairs b4013 || distinguishes (singletonReturnSignature [32]) b4013) = true := by
  rw [baseline4013, Bool.true_or]

def b4014 : Bucket := ([3475, 327, 1026], [[7, 6, 5, 5, 5, 4, 3, 2]])

private theorem hs4014 : b4014.2.all (fun w => decide (numericShortKey w = b4014.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4014 : (mixedCheck b4014 || distinguishes numericPairs b4014) = true := by
  rw [show mixedCheck b4014 = true from (numericMixedCheck_eq b4014).symm.trans (by decide +kernel : numericMixedCheck b4014 = true), Bool.true_or]

private theorem pass4014 : (mixedCheck b4014 || distinguishes numericPairs b4014 || distinguishes (singletonReturnSignature [32]) b4014) = true := by
  rw [baseline4014, Bool.true_or]

def b4015 : Bucket := ([3475, 384, 1345], [[10, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4015 : b4015.2.all (fun w => decide (numericShortKey w = b4015.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4015 : (mixedCheck b4015 || distinguishes numericPairs b4015) = true := by
  rw [show mixedCheck b4015 = true from (numericMixedCheck_eq b4015).symm.trans (by decide +kernel : numericMixedCheck b4015 = true), Bool.true_or]

private theorem pass4015 : (mixedCheck b4015 || distinguishes numericPairs b4015 || distinguishes (singletonReturnSignature [32]) b4015) = true := by
  rw [baseline4015, Bool.true_or]

def b4016 : Bucket := ([3476, 393, 1428], [[11, 8, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs4016 : b4016.2.all (fun w => decide (numericShortKey w = b4016.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4016 : (mixedCheck b4016 || distinguishes numericPairs b4016) = true := by
  rw [show mixedCheck b4016 = true from (numericMixedCheck_eq b4016).symm.trans (by decide +kernel : numericMixedCheck b4016 = true), Bool.true_or]

private theorem pass4016 : (mixedCheck b4016 || distinguishes numericPairs b4016 || distinguishes (singletonReturnSignature [32]) b4016) = true := by
  rw [baseline4016, Bool.true_or]

def b4017 : Bucket := ([3477, 325, 1012], [[7, 6, 6, 5, 5, 4, 3, 1]])

private theorem hs4017 : b4017.2.all (fun w => decide (numericShortKey w = b4017.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4017 : (mixedCheck b4017 || distinguishes numericPairs b4017) = true := by
  rw [show mixedCheck b4017 = true from (numericMixedCheck_eq b4017).symm.trans (by decide +kernel : numericMixedCheck b4017 = true), Bool.true_or]

private theorem pass4017 : (mixedCheck b4017 || distinguishes numericPairs b4017 || distinguishes (singletonReturnSignature [32]) b4017) = true := by
  rw [baseline4017, Bool.true_or]

def b4018 : Bucket := ([3477, 400, 1411], [[14, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4018 : b4018.2.all (fun w => decide (numericShortKey w = b4018.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4018 : (mixedCheck b4018 || distinguishes numericPairs b4018) = true := by
  rw [show mixedCheck b4018 = true from (numericMixedCheck_eq b4018).symm.trans (by decide +kernel : numericMixedCheck b4018 = true), Bool.true_or]

private theorem pass4018 : (mixedCheck b4018 || distinguishes numericPairs b4018 || distinguishes (singletonReturnSignature [32]) b4018) = true := by
  rw [baseline4018, Bool.true_or]

def b4019 : Bucket := ([3478, 329, 1037], [[7, 7, 5, 5, 5, 4, 3, 1]])

private theorem hs4019 : b4019.2.all (fun w => decide (numericShortKey w = b4019.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4019 : (mixedCheck b4019 || distinguishes numericPairs b4019) = true := by
  rw [show mixedCheck b4019 = true from (numericMixedCheck_eq b4019).symm.trans (by decide +kernel : numericMixedCheck b4019 = true), Bool.true_or]

private theorem pass4019 : (mixedCheck b4019 || distinguishes numericPairs b4019 || distinguishes (singletonReturnSignature [32]) b4019) = true := by
  rw [baseline4019, Bool.true_or]

def b4020 : Bucket := ([3479, 357, 1188], [[6, 6, 6, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4020 : b4020.2.all (fun w => decide (numericShortKey w = b4020.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4020 : (mixedCheck b4020 || distinguishes numericPairs b4020) = true := by
  rw [show mixedCheck b4020 = true from (numericMixedCheck_eq b4020).symm.trans (by decide +kernel : numericMixedCheck b4020 = true), Bool.true_or]

private theorem pass4020 : (mixedCheck b4020 || distinguishes numericPairs b4020 || distinguishes (singletonReturnSignature [32]) b4020) = true := by
  rw [baseline4020, Bool.true_or]

def b4021 : Bucket := ([3480, 339, 1077], [[7, 7, 4, 4, 3, 3, 3, 3, 3]])

private theorem hs4021 : b4021.2.all (fun w => decide (numericShortKey w = b4021.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4021 : (mixedCheck b4021 || distinguishes numericPairs b4021) = true := by
  rw [show mixedCheck b4021 = true from (numericMixedCheck_eq b4021).symm.trans (by decide +kernel : numericMixedCheck b4021 = true), Bool.true_or]

private theorem pass4021 : (mixedCheck b4021 || distinguishes numericPairs b4021 || distinguishes (singletonReturnSignature [32]) b4021) = true := by
  rw [baseline4021, Bool.true_or]

def b4022 : Bucket := ([3480, 342, 1100], [[7, 7, 7, 7, 2, 2, 2, 1, 1, 1]])

private theorem hs4022 : b4022.2.all (fun w => decide (numericShortKey w = b4022.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4022 : (mixedCheck b4022 || distinguishes numericPairs b4022) = true := by
  rw [show mixedCheck b4022 = true from (numericMixedCheck_eq b4022).symm.trans (by decide +kernel : numericMixedCheck b4022 = true), Bool.true_or]

private theorem pass4022 : (mixedCheck b4022 || distinguishes numericPairs b4022 || distinguishes (singletonReturnSignature [32]) b4022) = true := by
  rw [baseline4022, Bool.true_or]

def b4023 : Bucket := ([3480, 343, 1132], [[6, 4, 4, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs4023 : b4023.2.all (fun w => decide (numericShortKey w = b4023.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4023 : (mixedCheck b4023 || distinguishes numericPairs b4023) = true := by
  rw [show mixedCheck b4023 = true from (numericMixedCheck_eq b4023).symm.trans (by decide +kernel : numericMixedCheck b4023 = true), Bool.true_or]

private theorem pass4023 : (mixedCheck b4023 || distinguishes numericPairs b4023 || distinguishes (singletonReturnSignature [32]) b4023) = true := by
  rw [baseline4023, Bool.true_or]

def b4024 : Bucket := ([3480, 343, 1134], [[7, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2]])

private theorem hs4024 : b4024.2.all (fun w => decide (numericShortKey w = b4024.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4024 : (mixedCheck b4024 || distinguishes numericPairs b4024) = true := by
  rw [show mixedCheck b4024 = true from (numericMixedCheck_eq b4024).symm.trans (by decide +kernel : numericMixedCheck b4024 = true), Bool.true_or]

private theorem pass4024 : (mixedCheck b4024 || distinguishes numericPairs b4024 || distinguishes (singletonReturnSignature [32]) b4024) = true := by
  rw [baseline4024, Bool.true_or]

def b4025 : Bucket := ([3480, 372, 1250], [[7, 7, 7, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs4025 : b4025.2.all (fun w => decide (numericShortKey w = b4025.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4025 : (mixedCheck b4025 || distinguishes numericPairs b4025) = true := by
  rw [show mixedCheck b4025 = true from (numericMixedCheck_eq b4025).symm.trans (by decide +kernel : numericMixedCheck b4025 = true), Bool.true_or]

private theorem pass4025 : (mixedCheck b4025 || distinguishes numericPairs b4025 || distinguishes (singletonReturnSignature [32]) b4025) = true := by
  rw [baseline4025, Bool.true_or]

def b4026 : Bucket := ([3480, 376, 1262], [[9, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4026 : b4026.2.all (fun w => decide (numericShortKey w = b4026.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4026 : (mixedCheck b4026 || distinguishes numericPairs b4026) = true := by
  rw [show mixedCheck b4026 = true from (numericMixedCheck_eq b4026).symm.trans (by decide +kernel : numericMixedCheck b4026 = true), Bool.true_or]

private theorem pass4026 : (mixedCheck b4026 || distinguishes numericPairs b4026 || distinguishes (singletonReturnSignature [32]) b4026) = true := by
  rw [baseline4026, Bool.true_or]

def b4027 : Bucket := ([3480, 376, 1294], [[7, 7, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4027 : b4027.2.all (fun w => decide (numericShortKey w = b4027.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4027 : (mixedCheck b4027 || distinguishes numericPairs b4027) = true := by
  rw [show mixedCheck b4027 = true from (numericMixedCheck_eq b4027).symm.trans (by decide +kernel : numericMixedCheck b4027 = true), Bool.true_or]

private theorem pass4027 : (mixedCheck b4027 || distinguishes numericPairs b4027 || distinguishes (singletonReturnSignature [32]) b4027) = true := by
  rw [baseline4027, Bool.true_or]

def b4028 : Bucket := ([3480, 377, 1265], [[7, 7, 7, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4028 : b4028.2.all (fun w => decide (numericShortKey w = b4028.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4028 : (mixedCheck b4028 || distinguishes numericPairs b4028) = true := by
  rw [show mixedCheck b4028 = true from (numericMixedCheck_eq b4028).symm.trans (by decide +kernel : numericMixedCheck b4028 = true), Bool.true_or]

private theorem pass4028 : (mixedCheck b4028 || distinguishes numericPairs b4028 || distinguishes (singletonReturnSignature [32]) b4028) = true := by
  rw [baseline4028, Bool.true_or]

def b4029 : Bucket := ([3480, 391, 1346], [[10, 8, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4029 : b4029.2.all (fun w => decide (numericShortKey w = b4029.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4029 : (mixedCheck b4029 || distinguishes numericPairs b4029) = true := by
  rw [show mixedCheck b4029 = true from (numericMixedCheck_eq b4029).symm.trans (by decide +kernel : numericMixedCheck b4029 = true), Bool.true_or]

private theorem pass4029 : (mixedCheck b4029 || distinguishes numericPairs b4029 || distinguishes (singletonReturnSignature [32]) b4029) = true := by
  rw [baseline4029, Bool.true_or]

def b4030 : Bucket := ([3482, 365, 1215], [[7, 6, 6, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs4030 : b4030.2.all (fun w => decide (numericShortKey w = b4030.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4030 : (mixedCheck b4030 || distinguishes numericPairs b4030) = true := by
  rw [show mixedCheck b4030 = true from (numericMixedCheck_eq b4030).symm.trans (by decide +kernel : numericMixedCheck b4030 = true), Bool.true_or]

private theorem pass4030 : (mixedCheck b4030 || distinguishes numericPairs b4030 || distinguishes (singletonReturnSignature [32]) b4030) = true := by
  rw [baseline4030, Bool.true_or]

def b4031 : Bucket := ([3483, 385, 1315], [[8, 8, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4031 : b4031.2.all (fun w => decide (numericShortKey w = b4031.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4031 : (mixedCheck b4031 || distinguishes numericPairs b4031) = true := by
  rw [show mixedCheck b4031 = true from (numericMixedCheck_eq b4031).symm.trans (by decide +kernel : numericMixedCheck b4031 = true), Bool.true_or]

private theorem pass4031 : (mixedCheck b4031 || distinguishes numericPairs b4031 || distinguishes (singletonReturnSignature [32]) b4031) = true := by
  rw [baseline4031, Bool.true_or]

def b4032 : Bucket := ([3483, 392, 1363], [[12, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4032 : b4032.2.all (fun w => decide (numericShortKey w = b4032.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4032 : (mixedCheck b4032 || distinguishes numericPairs b4032) = true := by
  rw [show mixedCheck b4032 = true from (numericMixedCheck_eq b4032).symm.trans (by decide +kernel : numericMixedCheck b4032 = true), Bool.true_or]

private theorem pass4032 : (mixedCheck b4032 || distinguishes numericPairs b4032 || distinguishes (singletonReturnSignature [32]) b4032) = true := by
  rw [baseline4032, Bool.true_or]

def b4033 : Bucket := ([3484, 363, 1218], [[6, 5, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4033 : b4033.2.all (fun w => decide (numericShortKey w = b4033.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4033 : (mixedCheck b4033 || distinguishes numericPairs b4033) = true := by
  rw [show mixedCheck b4033 = true from (numericMixedCheck_eq b4033).symm.trans (by decide +kernel : numericMixedCheck b4033 = true), Bool.true_or]

private theorem pass4033 : (mixedCheck b4033 || distinguishes numericPairs b4033 || distinguishes (singletonReturnSignature [32]) b4033) = true := by
  rw [baseline4033, Bool.true_or]

def b4034 : Bucket := ([3484, 364, 1212], [[8, 7, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs4034 : b4034.2.all (fun w => decide (numericShortKey w = b4034.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4034 : (mixedCheck b4034 || distinguishes numericPairs b4034) = true := by
  rw [show mixedCheck b4034 = true from (numericMixedCheck_eq b4034).symm.trans (by decide +kernel : numericMixedCheck b4034 = true), Bool.true_or]

private theorem pass4034 : (mixedCheck b4034 || distinguishes numericPairs b4034 || distinguishes (singletonReturnSignature [32]) b4034) = true := by
  rw [baseline4034, Bool.true_or]

def b4035 : Bucket := ([3485, 346, 1136], [[6, 4, 4, 4, 4, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs4035 : b4035.2.all (fun w => decide (numericShortKey w = b4035.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4035 : (mixedCheck b4035 || distinguishes numericPairs b4035) = true := by
  rw [show mixedCheck b4035 = true from (numericMixedCheck_eq b4035).symm.trans (by decide +kernel : numericMixedCheck b4035 = true), Bool.true_or]

private theorem pass4035 : (mixedCheck b4035 || distinguishes numericPairs b4035 || distinguishes (singletonReturnSignature [32]) b4035) = true := by
  rw [baseline4035, Bool.true_or]

def b4036 : Bucket := ([3485, 349, 1187], [[8, 4, 3, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs4036 : b4036.2.all (fun w => decide (numericShortKey w = b4036.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4036 : (mixedCheck b4036 || distinguishes numericPairs b4036) = true := by
  rw [show mixedCheck b4036 = true from (numericMixedCheck_eq b4036).symm.trans (by decide +kernel : numericMixedCheck b4036 = true), Bool.true_or]

private theorem pass4036 : (mixedCheck b4036 || distinguishes numericPairs b4036 || distinguishes (singletonReturnSignature [32]) b4036) = true := by
  rw [baseline4036, Bool.true_or]

def b4037 : Bucket := ([3485, 361, 1201], [[6, 4, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4037 : b4037.2.all (fun w => decide (numericShortKey w = b4037.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4037 : (mixedCheck b4037 || distinguishes numericPairs b4037) = true := by
  rw [show mixedCheck b4037 = true from (numericMixedCheck_eq b4037).symm.trans (by decide +kernel : numericMixedCheck b4037 = true), Bool.true_or]

private theorem pass4037 : (mixedCheck b4037 || distinguishes numericPairs b4037 || distinguishes (singletonReturnSignature [32]) b4037) = true := by
  rw [baseline4037, Bool.true_or]

def b4038 : Bucket := ([3485, 363, 1241], [[7, 4, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4038 : b4038.2.all (fun w => decide (numericShortKey w = b4038.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4038 : (mixedCheck b4038 || distinguishes numericPairs b4038) = true := by
  rw [show mixedCheck b4038 = true from (numericMixedCheck_eq b4038).symm.trans (by decide +kernel : numericMixedCheck b4038 = true), Bool.true_or]

private theorem pass4038 : (mixedCheck b4038 || distinguishes numericPairs b4038 || distinguishes (singletonReturnSignature [32]) b4038) = true := by
  rw [baseline4038, Bool.true_or]

def b4039 : Bucket := ([3486, 343, 1094], [[6, 5, 4, 4, 4, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs4039 : b4039.2.all (fun w => decide (numericShortKey w = b4039.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4039 : (mixedCheck b4039 || distinguishes numericPairs b4039) = true := by
  rw [show mixedCheck b4039 = true from (numericMixedCheck_eq b4039).symm.trans (by decide +kernel : numericMixedCheck b4039 = true), Bool.true_or]

private theorem pass4039 : (mixedCheck b4039 || distinguishes numericPairs b4039 || distinguishes (singletonReturnSignature [32]) b4039) = true := by
  rw [baseline4039, Bool.true_or]

def b4040 : Bucket := ([3486, 359, 1181], [[6, 6, 6, 5, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs4040 : b4040.2.all (fun w => decide (numericShortKey w = b4040.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4040 : (mixedCheck b4040 || distinguishes numericPairs b4040) = true := by
  rw [show mixedCheck b4040 = true from (numericMixedCheck_eq b4040).symm.trans (by decide +kernel : numericMixedCheck b4040 = true), Bool.true_or]

private theorem pass4040 : (mixedCheck b4040 || distinguishes numericPairs b4040 || distinguishes (singletonReturnSignature [32]) b4040) = true := by
  rw [baseline4040, Bool.true_or]

def b4041 : Bucket := ([3486, 368, 1265], [[8, 4, 4, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4041 : b4041.2.all (fun w => decide (numericShortKey w = b4041.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4041 : (mixedCheck b4041 || distinguishes numericPairs b4041) = true := by
  rw [show mixedCheck b4041 = true from (numericMixedCheck_eq b4041).symm.trans (by decide +kernel : numericMixedCheck b4041 = true), Bool.true_or]

private theorem pass4041 : (mixedCheck b4041 || distinguishes numericPairs b4041 || distinguishes (singletonReturnSignature [32]) b4041) = true := by
  rw [baseline4041, Bool.true_or]

def b4042 : Bucket := ([3486, 388, 1318], [[10, 6, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4042 : b4042.2.all (fun w => decide (numericShortKey w = b4042.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4042 : (mixedCheck b4042 || distinguishes numericPairs b4042) = true := by
  rw [show mixedCheck b4042 = true from (numericMixedCheck_eq b4042).symm.trans (by decide +kernel : numericMixedCheck b4042 = true), Bool.true_or]

private theorem pass4042 : (mixedCheck b4042 || distinguishes numericPairs b4042 || distinguishes (singletonReturnSignature [32]) b4042) = true := by
  rw [baseline4042, Bool.true_or]

def b4043 : Bucket := ([3487, 338, 1122], [[7, 4, 4, 3, 3, 3, 3, 3, 3, 2, 1, 1]])

private theorem hs4043 : b4043.2.all (fun w => decide (numericShortKey w = b4043.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4043 : (mixedCheck b4043 || distinguishes numericPairs b4043) = true := by
  rw [show mixedCheck b4043 = true from (numericMixedCheck_eq b4043).symm.trans (by decide +kernel : numericMixedCheck b4043 = true), Bool.true_or]

private theorem pass4043 : (mixedCheck b4043 || distinguishes numericPairs b4043 || distinguishes (singletonReturnSignature [32]) b4043) = true := by
  rw [baseline4043, Bool.true_or]

def b4044 : Bucket := ([3487, 340, 1131], [[7, 5, 3, 3, 3, 3, 3, 3, 3, 2, 1, 1]])

private theorem hs4044 : b4044.2.all (fun w => decide (numericShortKey w = b4044.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4044 : (mixedCheck b4044 || distinguishes numericPairs b4044) = true := by
  rw [show mixedCheck b4044 = true from (numericMixedCheck_eq b4044).symm.trans (by decide +kernel : numericMixedCheck b4044 = true), Bool.true_or]

private theorem pass4044 : (mixedCheck b4044 || distinguishes numericPairs b4044 || distinguishes (singletonReturnSignature [32]) b4044) = true := by
  rw [baseline4044, Bool.true_or]

def b4045 : Bucket := ([3487, 375, 1210], [[7, 7, 7, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4045 : b4045.2.all (fun w => decide (numericShortKey w = b4045.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4045 : (mixedCheck b4045 || distinguishes numericPairs b4045) = true := by
  rw [show mixedCheck b4045 = true from (numericMixedCheck_eq b4045).symm.trans (by decide +kernel : numericMixedCheck b4045 = true), Bool.true_or]

private theorem pass4045 : (mixedCheck b4045 || distinguishes numericPairs b4045 || distinguishes (singletonReturnSignature [32]) b4045) = true := by
  rw [baseline4045, Bool.true_or]

def b4046 : Bucket := ([3488, 345, 1141], [[7, 5, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs4046 : b4046.2.all (fun w => decide (numericShortKey w = b4046.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4046 : (mixedCheck b4046 || distinguishes numericPairs b4046) = true := by
  rw [show mixedCheck b4046 = true from (numericMixedCheck_eq b4046).symm.trans (by decide +kernel : numericMixedCheck b4046 = true), Bool.true_or]

private theorem pass4046 : (mixedCheck b4046 || distinguishes numericPairs b4046 || distinguishes (singletonReturnSignature [32]) b4046) = true := by
  rw [baseline4046, Bool.true_or]

def b4047 : Bucket := ([3488, 372, 1222], [[7, 5, 5, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4047 : b4047.2.all (fun w => decide (numericShortKey w = b4047.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4047 : (mixedCheck b4047 || distinguishes numericPairs b4047) = true := by
  rw [show mixedCheck b4047 = true from (numericMixedCheck_eq b4047).symm.trans (by decide +kernel : numericMixedCheck b4047 = true), Bool.true_or]

private theorem pass4047 : (mixedCheck b4047 || distinguishes numericPairs b4047 || distinguishes (singletonReturnSignature [32]) b4047) = true := by
  rw [baseline4047, Bool.true_or]

def b4048 : Bucket := ([3489, 364, 1176], [[6, 5, 5, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4048 : b4048.2.all (fun w => decide (numericShortKey w = b4048.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4048 : (mixedCheck b4048 || distinguishes numericPairs b4048) = true := by
  rw [show mixedCheck b4048 = true from (numericMixedCheck_eq b4048).symm.trans (by decide +kernel : numericMixedCheck b4048 = true), Bool.true_or]

private theorem pass4048 : (mixedCheck b4048 || distinguishes numericPairs b4048 || distinguishes (singletonReturnSignature [32]) b4048) = true := by
  rw [baseline4048, Bool.true_or]

def b4049 : Bucket := ([3490, 369, 1246], [[7, 4, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4049 : b4049.2.all (fun w => decide (numericShortKey w = b4049.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4049 : (mixedCheck b4049 || distinguishes numericPairs b4049) = true := by
  rw [show mixedCheck b4049 = true from (numericMixedCheck_eq b4049).symm.trans (by decide +kernel : numericMixedCheck b4049 = true), Bool.true_or]

private theorem pass4049 : (mixedCheck b4049 || distinguishes numericPairs b4049 || distinguishes (singletonReturnSignature [32]) b4049) = true := by
  rw [baseline4049, Bool.true_or]

def b4050 : Bucket := ([3491, 369, 1214], [[6, 6, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4050 : b4050.2.all (fun w => decide (numericShortKey w = b4050.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4050 : (mixedCheck b4050 || distinguishes numericPairs b4050) = true := by
  rw [show mixedCheck b4050 = true from (numericMixedCheck_eq b4050).symm.trans (by decide +kernel : numericMixedCheck b4050 = true), Bool.true_or]

private theorem pass4050 : (mixedCheck b4050 || distinguishes numericPairs b4050 || distinguishes (singletonReturnSignature [32]) b4050) = true := by
  rw [baseline4050, Bool.true_or]

def b4051 : Bucket := ([3492, 337, 1092], [[6, 5, 5, 4, 4, 4, 4, 1, 1, 1, 1, 1]])

private theorem hs4051 : b4051.2.all (fun w => decide (numericShortKey w = b4051.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4051 : (mixedCheck b4051 || distinguishes numericPairs b4051) = true := by
  rw [show mixedCheck b4051 = true from (numericMixedCheck_eq b4051).symm.trans (by decide +kernel : numericMixedCheck b4051 = true), Bool.true_or]

private theorem pass4051 : (mixedCheck b4051 || distinguishes numericPairs b4051 || distinguishes (singletonReturnSignature [32]) b4051) = true := by
  rw [baseline4051, Bool.true_or]

def b4052 : Bucket := ([3492, 352, 1137], [[6, 6, 6, 3, 3, 3, 2, 2, 2, 2, 2]])

private theorem hs4052 : b4052.2.all (fun w => decide (numericShortKey w = b4052.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4052 : (mixedCheck b4052 || distinguishes numericPairs b4052) = true := by
  rw [show mixedCheck b4052 = true from (numericMixedCheck_eq b4052).symm.trans (by decide +kernel : numericMixedCheck b4052 = true), Bool.true_or]

private theorem pass4052 : (mixedCheck b4052 || distinguishes numericPairs b4052 || distinguishes (singletonReturnSignature [32]) b4052) = true := by
  rw [baseline4052, Bool.true_or]

def b4053 : Bucket := ([3492, 358, 1228], [[7, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs4053 : b4053.2.all (fun w => decide (numericShortKey w = b4053.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4053 : (mixedCheck b4053 || distinguishes numericPairs b4053) = true := by
  rw [show mixedCheck b4053 = true from (numericMixedCheck_eq b4053).symm.trans (by decide +kernel : numericMixedCheck b4053 = true), Bool.true_or]

private theorem pass4053 : (mixedCheck b4053 || distinguishes numericPairs b4053 || distinguishes (singletonReturnSignature [32]) b4053) = true := by
  rw [baseline4053, Bool.true_or]

def b4054 : Bucket := ([3492, 361, 1214], [[6, 5, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4054 : b4054.2.all (fun w => decide (numericShortKey w = b4054.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4054 : (mixedCheck b4054 || distinguishes numericPairs b4054) = true := by
  rw [show mixedCheck b4054 = true from (numericMixedCheck_eq b4054).symm.trans (by decide +kernel : numericMixedCheck b4054 = true), Bool.true_or]

private theorem pass4054 : (mixedCheck b4054 || distinguishes numericPairs b4054 || distinguishes (singletonReturnSignature [32]) b4054) = true := by
  rw [baseline4054, Bool.true_or]

def b4055 : Bucket := ([3493, 345, 1145], [[7, 5, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2]])

private theorem hs4055 : b4055.2.all (fun w => decide (numericShortKey w = b4055.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4055 : (mixedCheck b4055 || distinguishes numericPairs b4055) = true := by
  rw [show mixedCheck b4055 = true from (numericMixedCheck_eq b4055).symm.trans (by decide +kernel : numericMixedCheck b4055 = true), Bool.true_or]

private theorem pass4055 : (mixedCheck b4055 || distinguishes numericPairs b4055 || distinguishes (singletonReturnSignature [32]) b4055) = true := by
  rw [baseline4055, Bool.true_or]

def b4056 : Bucket := ([3494, 330, 1045], [[6, 5, 5, 4, 4, 4, 3, 3, 2, 1]])

private theorem hs4056 : b4056.2.all (fun w => decide (numericShortKey w = b4056.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4056 : (mixedCheck b4056 || distinguishes numericPairs b4056) = true := by
  rw [show mixedCheck b4056 = true from (numericMixedCheck_eq b4056).symm.trans (by decide +kernel : numericMixedCheck b4056 = true), Bool.true_or]

private theorem pass4056 : (mixedCheck b4056 || distinguishes numericPairs b4056 || distinguishes (singletonReturnSignature [32]) b4056) = true := by
  rw [baseline4056, Bool.true_or]

def b4057 : Bucket := ([3494, 346, 1090], [[7, 7, 7, 3, 3, 3, 3, 3, 1]])

private theorem hs4057 : b4057.2.all (fun w => decide (numericShortKey w = b4057.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4057 : (mixedCheck b4057 || distinguishes numericPairs b4057) = true := by
  rw [show mixedCheck b4057 = true from (numericMixedCheck_eq b4057).symm.trans (by decide +kernel : numericMixedCheck b4057 = true), Bool.true_or]

private theorem pass4057 : (mixedCheck b4057 || distinguishes numericPairs b4057 || distinguishes (singletonReturnSignature [32]) b4057) = true := by
  rw [baseline4057, Bool.true_or]

def b4058 : Bucket := ([3494, 360, 1196], [[7, 7, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs4058 : b4058.2.all (fun w => decide (numericShortKey w = b4058.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4058 : (mixedCheck b4058 || distinguishes numericPairs b4058) = true := by
  rw [show mixedCheck b4058 = true from (numericMixedCheck_eq b4058).symm.trans (by decide +kernel : numericMixedCheck b4058 = true), Bool.true_or]

private theorem pass4058 : (mixedCheck b4058 || distinguishes numericPairs b4058 || distinguishes (singletonReturnSignature [32]) b4058) = true := by
  rw [baseline4058, Bool.true_or]

def b4059 : Bucket := ([3495, 340, 1095], [[6, 5, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs4059 : b4059.2.all (fun w => decide (numericShortKey w = b4059.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4059 : (mixedCheck b4059 || distinguishes numericPairs b4059) = true := by
  rw [show mixedCheck b4059 = true from (numericMixedCheck_eq b4059).symm.trans (by decide +kernel : numericMixedCheck b4059 = true), Bool.true_or]

private theorem pass4059 : (mixedCheck b4059 || distinguishes numericPairs b4059 || distinguishes (singletonReturnSignature [32]) b4059) = true := by
  rw [baseline4059, Bool.true_or]

def b4060 : Bucket := ([3495, 354, 1158], [[6, 6, 5, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs4060 : b4060.2.all (fun w => decide (numericShortKey w = b4060.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4060 : (mixedCheck b4060 || distinguishes numericPairs b4060) = true := by
  rw [show mixedCheck b4060 = true from (numericMixedCheck_eq b4060).symm.trans (by decide +kernel : numericMixedCheck b4060 = true), Bool.true_or]

private theorem pass4060 : (mixedCheck b4060 || distinguishes numericPairs b4060 || distinguishes (singletonReturnSignature [32]) b4060) = true := by
  rw [baseline4060, Bool.true_or]

def b4061 : Bucket := ([3495, 362, 1185], [[6, 5, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4061 : b4061.2.all (fun w => decide (numericShortKey w = b4061.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4061 : (mixedCheck b4061 || distinguishes numericPairs b4061) = true := by
  rw [show mixedCheck b4061 = true from (numericMixedCheck_eq b4061).symm.trans (by decide +kernel : numericMixedCheck b4061 = true), Bool.true_or]

private theorem pass4061 : (mixedCheck b4061 || distinguishes numericPairs b4061 || distinguishes (singletonReturnSignature [32]) b4061) = true := by
  rw [baseline4061, Bool.true_or]

def b4062 : Bucket := ([3495, 375, 1224], [[7, 7, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4062 : b4062.2.all (fun w => decide (numericShortKey w = b4062.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4062 : (mixedCheck b4062 || distinguishes numericPairs b4062) = true := by
  rw [show mixedCheck b4062 = true from (numericMixedCheck_eq b4062).symm.trans (by decide +kernel : numericMixedCheck b4062 = true), Bool.true_or]

private theorem pass4062 : (mixedCheck b4062 || distinguishes numericPairs b4062 || distinguishes (singletonReturnSignature [32]) b4062) = true := by
  rw [baseline4062, Bool.true_or]

def b4063 : Bucket := ([3495, 378, 1286], [[8, 6, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4063 : b4063.2.all (fun w => decide (numericShortKey w = b4063.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4063 : (mixedCheck b4063 || distinguishes numericPairs b4063) = true := by
  rw [show mixedCheck b4063 = true from (numericMixedCheck_eq b4063).symm.trans (by decide +kernel : numericMixedCheck b4063 = true), Bool.true_or]

private theorem pass4063 : (mixedCheck b4063 || distinguishes numericPairs b4063 || distinguishes (singletonReturnSignature [32]) b4063) = true := by
  rw [baseline4063, Bool.true_or]

def b4064 : Bucket := ([3495, 379, 1246], [[8, 6, 6, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4064 : b4064.2.all (fun w => decide (numericShortKey w = b4064.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4064 : (mixedCheck b4064 || distinguishes numericPairs b4064) = true := by
  rw [show mixedCheck b4064 = true from (numericMixedCheck_eq b4064).symm.trans (by decide +kernel : numericMixedCheck b4064 = true), Bool.true_or]

private theorem pass4064 : (mixedCheck b4064 || distinguishes numericPairs b4064 || distinguishes (singletonReturnSignature [32]) b4064) = true := by
  rw [baseline4064, Bool.true_or]

def b4065 : Bucket := ([3495, 391, 1321], [[11, 9, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4065 : b4065.2.all (fun w => decide (numericShortKey w = b4065.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4065 : (mixedCheck b4065 || distinguishes numericPairs b4065) = true := by
  rw [show mixedCheck b4065 = true from (numericMixedCheck_eq b4065).symm.trans (by decide +kernel : numericMixedCheck b4065 = true), Bool.true_or]

private theorem pass4065 : (mixedCheck b4065 || distinguishes numericPairs b4065 || distinguishes (singletonReturnSignature [32]) b4065) = true := by
  rw [baseline4065, Bool.true_or]

def b4066 : Bucket := ([3495, 400, 1415], [[14, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4066 : b4066.2.all (fun w => decide (numericShortKey w = b4066.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4066 : (mixedCheck b4066 || distinguishes numericPairs b4066) = true := by
  rw [show mixedCheck b4066 = true from (numericMixedCheck_eq b4066).symm.trans (by decide +kernel : numericMixedCheck b4066 = true), Bool.true_or]

private theorem pass4066 : (mixedCheck b4066 || distinguishes numericPairs b4066 || distinguishes (singletonReturnSignature [32]) b4066) = true := by
  rw [baseline4066, Bool.true_or]

def b4067 : Bucket := ([3496, 330, 1034], [[7, 6, 6, 6, 5, 3, 2, 2]])

private theorem hs4067 : b4067.2.all (fun w => decide (numericShortKey w = b4067.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4067 : (mixedCheck b4067 || distinguishes numericPairs b4067) = true := by
  rw [show mixedCheck b4067 = true from (numericMixedCheck_eq b4067).symm.trans (by decide +kernel : numericMixedCheck b4067 = true), Bool.true_or]

private theorem pass4067 : (mixedCheck b4067 || distinguishes numericPairs b4067 || distinguishes (singletonReturnSignature [32]) b4067) = true := by
  rw [baseline4067, Bool.true_or]

def b4068 : Bucket := ([3498, 333, 1060], [[7, 5, 5, 5, 5, 4, 2, 2, 2]])

private theorem hs4068 : b4068.2.all (fun w => decide (numericShortKey w = b4068.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4068 : (mixedCheck b4068 || distinguishes numericPairs b4068) = true := by
  rw [show mixedCheck b4068 = true from (numericMixedCheck_eq b4068).symm.trans (by decide +kernel : numericMixedCheck b4068 = true), Bool.true_or]

private theorem pass4068 : (mixedCheck b4068 || distinguishes numericPairs b4068 || distinguishes (singletonReturnSignature [32]) b4068) = true := by
  rw [baseline4068, Bool.true_or]

def b4069 : Bucket := ([3498, 361, 1173], [[9, 8, 8, 2, 2, 2, 2, 2, 2], [9, 9, 3, 3, 3, 3, 3, 3, 1]])

private theorem hs4069 : b4069.2.all (fun w => decide (numericShortKey w = b4069.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4069 : (mixedCheck b4069 || distinguishes numericPairs b4069) = true := by
  rw [show mixedCheck b4069 = true from (numericMixedCheck_eq b4069).symm.trans (by decide +kernel : numericMixedCheck b4069 = true), Bool.true_or]

private theorem pass4069 : (mixedCheck b4069 || distinguishes numericPairs b4069 || distinguishes (singletonReturnSignature [32]) b4069) = true := by
  rw [baseline4069, Bool.true_or]

def b4070 : Bucket := ([3498, 372, 1232], [[7, 5, 5, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4070 : b4070.2.all (fun w => decide (numericShortKey w = b4070.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4070 : (mixedCheck b4070 || distinguishes numericPairs b4070) = true := by
  rw [show mixedCheck b4070 = true from (numericMixedCheck_eq b4070).symm.trans (by decide +kernel : numericMixedCheck b4070 = true), Bool.true_or]

private theorem pass4070 : (mixedCheck b4070 || distinguishes numericPairs b4070 || distinguishes (singletonReturnSignature [32]) b4070) = true := by
  rw [baseline4070, Bool.true_or]

def b4071 : Bucket := ([3498, 386, 1288], [[9, 8, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4071 : b4071.2.all (fun w => decide (numericShortKey w = b4071.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4071 : (mixedCheck b4071 || distinguishes numericPairs b4071) = true := by
  rw [show mixedCheck b4071 = true from (numericMixedCheck_eq b4071).symm.trans (by decide +kernel : numericMixedCheck b4071 = true), Bool.true_or]

private theorem pass4071 : (mixedCheck b4071 || distinguishes numericPairs b4071 || distinguishes (singletonReturnSignature [32]) b4071) = true := by
  rw [baseline4071, Bool.true_or]

def b4072 : Bucket := ([3499, 336, 1083], [[7, 5, 5, 3, 3, 3, 3, 3, 3, 2]])

private theorem hs4072 : b4072.2.all (fun w => decide (numericShortKey w = b4072.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4072 : (mixedCheck b4072 || distinguishes numericPairs b4072) = true := by
  rw [show mixedCheck b4072 = true from (numericMixedCheck_eq b4072).symm.trans (by decide +kernel : numericMixedCheck b4072 = true), Bool.true_or]

private theorem pass4072 : (mixedCheck b4072 || distinguishes numericPairs b4072 || distinguishes (singletonReturnSignature [32]) b4072) = true := by
  rw [baseline4072, Bool.true_or]

def b4073 : Bucket := ([3499, 392, 1369], [[11, 6, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4073 : b4073.2.all (fun w => decide (numericShortKey w = b4073.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4073 : (mixedCheck b4073 || distinguishes numericPairs b4073) = true := by
  rw [show mixedCheck b4073 = true from (numericMixedCheck_eq b4073).symm.trans (by decide +kernel : numericMixedCheck b4073 = true), Bool.true_or]

private theorem pass4073 : (mixedCheck b4073 || distinguishes numericPairs b4073 || distinguishes (singletonReturnSignature [32]) b4073) = true := by
  rw [baseline4073, Bool.true_or]

def b4074 : Bucket := ([3500, 350, 1157], [[6, 4, 4, 4, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs4074 : b4074.2.all (fun w => decide (numericShortKey w = b4074.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4074 : (mixedCheck b4074 || distinguishes numericPairs b4074) = true := by
  rw [show mixedCheck b4074 = true from (numericMixedCheck_eq b4074).symm.trans (by decide +kernel : numericMixedCheck b4074 = true), Bool.true_or]

private theorem pass4074 : (mixedCheck b4074 || distinguishes numericPairs b4074 || distinguishes (singletonReturnSignature [32]) b4074) = true := by
  rw [baseline4074, Bool.true_or]

def b4075 : Bucket := ([3500, 379, 1271], [[7, 7, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4075 : b4075.2.all (fun w => decide (numericShortKey w = b4075.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4075 : (mixedCheck b4075 || distinguishes numericPairs b4075) = true := by
  rw [show mixedCheck b4075 = true from (numericMixedCheck_eq b4075).symm.trans (by decide +kernel : numericMixedCheck b4075 = true), Bool.true_or]

private theorem pass4075 : (mixedCheck b4075 || distinguishes numericPairs b4075 || distinguishes (singletonReturnSignature [32]) b4075) = true := by
  rw [baseline4075, Bool.true_or]

def b4076 : Bucket := ([3500, 387, 1356], [[10, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4076 : b4076.2.all (fun w => decide (numericShortKey w = b4076.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4076 : (mixedCheck b4076 || distinguishes numericPairs b4076) = true := by
  rw [show mixedCheck b4076 = true from (numericMixedCheck_eq b4076).symm.trans (by decide +kernel : numericMixedCheck b4076 = true), Bool.true_or]

private theorem pass4076 : (mixedCheck b4076 || distinguishes numericPairs b4076 || distinguishes (singletonReturnSignature [32]) b4076) = true := by
  rw [baseline4076, Bool.true_or]

def b4077 : Bucket := ([3501, 343, 1149], [[7, 4, 4, 4, 4, 4, 3, 3, 1, 1, 1, 1]])

private theorem hs4077 : b4077.2.all (fun w => decide (numericShortKey w = b4077.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4077 : (mixedCheck b4077 || distinguishes numericPairs b4077) = true := by
  rw [show mixedCheck b4077 = true from (numericMixedCheck_eq b4077).symm.trans (by decide +kernel : numericMixedCheck b4077 = true), Bool.true_or]

private theorem pass4077 : (mixedCheck b4077 || distinguishes numericPairs b4077 || distinguishes (singletonReturnSignature [32]) b4077) = true := by
  rw [baseline4077, Bool.true_or]

def b4078 : Bucket := ([3501, 379, 1259], [[8, 8, 7, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4078 : b4078.2.all (fun w => decide (numericShortKey w = b4078.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4078 : (mixedCheck b4078 || distinguishes numericPairs b4078) = true := by
  rw [show mixedCheck b4078 = true from (numericMixedCheck_eq b4078).symm.trans (by decide +kernel : numericMixedCheck b4078 = true), Bool.true_or]

private theorem pass4078 : (mixedCheck b4078 || distinguishes numericPairs b4078 || distinguishes (singletonReturnSignature [32]) b4078) = true := by
  rw [baseline4078, Bool.true_or]

def b4079 : Bucket := ([3501, 382, 1261], [[8, 8, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4079 : b4079.2.all (fun w => decide (numericShortKey w = b4079.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4079 : (mixedCheck b4079 || distinguishes numericPairs b4079) = true := by
  rw [show mixedCheck b4079 = true from (numericMixedCheck_eq b4079).symm.trans (by decide +kernel : numericMixedCheck b4079 = true), Bool.true_or]

private theorem pass4079 : (mixedCheck b4079 || distinguishes numericPairs b4079 || distinguishes (singletonReturnSignature [32]) b4079) = true := by
  rw [baseline4079, Bool.true_or]

def b4080 : Bucket := ([3502, 331, 1038], [[7, 6, 6, 6, 4, 4, 2, 2]])

private theorem hs4080 : b4080.2.all (fun w => decide (numericShortKey w = b4080.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4080 : (mixedCheck b4080 || distinguishes numericPairs b4080) = true := by
  rw [show mixedCheck b4080 = true from (numericMixedCheck_eq b4080).symm.trans (by decide +kernel : numericMixedCheck b4080 = true), Bool.true_or]

private theorem pass4080 : (mixedCheck b4080 || distinguishes numericPairs b4080 || distinguishes (singletonReturnSignature [32]) b4080) = true := by
  rw [baseline4080, Bool.true_or]

def b4081 : Bucket := ([3503, 357, 1215], [[7, 5, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs4081 : b4081.2.all (fun w => decide (numericShortKey w = b4081.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4081 : (mixedCheck b4081 || distinguishes numericPairs b4081) = true := by
  rw [show mixedCheck b4081 = true from (numericMixedCheck_eq b4081).symm.trans (by decide +kernel : numericMixedCheck b4081 = true), Bool.true_or]

private theorem pass4081 : (mixedCheck b4081 || distinguishes numericPairs b4081 || distinguishes (singletonReturnSignature [32]) b4081) = true := by
  rw [baseline4081, Bool.true_or]

def b4082 : Bucket := ([3503, 395, 1405], [[12, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4082 : b4082.2.all (fun w => decide (numericShortKey w = b4082.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4082 : (mixedCheck b4082 || distinguishes numericPairs b4082) = true := by
  rw [show mixedCheck b4082 = true from (numericMixedCheck_eq b4082).symm.trans (by decide +kernel : numericMixedCheck b4082 = true), Bool.true_or]

private theorem pass4082 : (mixedCheck b4082 || distinguishes numericPairs b4082 || distinguishes (singletonReturnSignature [32]) b4082) = true := by
  rw [baseline4082, Bool.true_or]

def b4083 : Bucket := ([3504, 360, 1180], [[6, 6, 6, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs4083 : b4083.2.all (fun w => decide (numericShortKey w = b4083.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4083 : (mixedCheck b4083 || distinguishes numericPairs b4083) = true := by
  rw [show mixedCheck b4083 = true from (numericMixedCheck_eq b4083).symm.trans (by decide +kernel : numericMixedCheck b4083 = true), Bool.true_or]

private theorem pass4083 : (mixedCheck b4083 || distinguishes numericPairs b4083 || distinguishes (singletonReturnSignature [32]) b4083) = true := by
  rw [baseline4083, Bool.true_or]

def b4084 : Bucket := ([3505, 369, 1263], [[8, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4084 : b4084.2.all (fun w => decide (numericShortKey w = b4084.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4084 : (mixedCheck b4084 || distinguishes numericPairs b4084) = true := by
  rw [show mixedCheck b4084 = true from (numericMixedCheck_eq b4084).symm.trans (by decide +kernel : numericMixedCheck b4084 = true), Bool.true_or]

private theorem pass4084 : (mixedCheck b4084 || distinguishes numericPairs b4084 || distinguishes (singletonReturnSignature [32]) b4084) = true := by
  rw [baseline4084, Bool.true_or]

def b4085 : Bucket := ([3505, 385, 1289], [[9, 8, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4085 : b4085.2.all (fun w => decide (numericShortKey w = b4085.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4085 : (mixedCheck b4085 || distinguishes numericPairs b4085) = true := by
  rw [show mixedCheck b4085 = true from (numericMixedCheck_eq b4085).symm.trans (by decide +kernel : numericMixedCheck b4085 = true), Bool.true_or]

private theorem pass4085 : (mixedCheck b4085 || distinguishes numericPairs b4085 || distinguishes (singletonReturnSignature [32]) b4085) = true := by
  rw [baseline4085, Bool.true_or]

def b4086 : Bucket := ([3505, 394, 1435], [[12, 8, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1], [12, 9, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs4086 : b4086.2.all (fun w => decide (numericShortKey w = b4086.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4086 : (mixedCheck b4086 || distinguishes numericPairs b4086) = true := by
  rw [show mixedCheck b4086 = true from (numericMixedCheck_eq b4086).symm.trans (by decide +kernel : numericMixedCheck b4086 = true), Bool.true_or]

private theorem pass4086 : (mixedCheck b4086 || distinguishes numericPairs b4086 || distinguishes (singletonReturnSignature [32]) b4086) = true := by
  rw [baseline4086, Bool.true_or]

def b4087 : Bucket := ([3506, 359, 1202], [[5, 5, 4, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4087 : b4087.2.all (fun w => decide (numericShortKey w = b4087.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4087 : (mixedCheck b4087 || distinguishes numericPairs b4087) = true := by
  rw [show mixedCheck b4087 = true from (numericMixedCheck_eq b4087).symm.trans (by decide +kernel : numericMixedCheck b4087 = true), Bool.true_or]

private theorem pass4087 : (mixedCheck b4087 || distinguishes numericPairs b4087 || distinguishes (singletonReturnSignature [32]) b4087) = true := by
  rw [baseline4087, Bool.true_or]

def b4088 : Bucket := ([3506, 386, 1288], [[10, 10, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4088 : b4088.2.all (fun w => decide (numericShortKey w = b4088.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4088 : (mixedCheck b4088 || distinguishes numericPairs b4088) = true := by
  rw [show mixedCheck b4088 = true from (numericMixedCheck_eq b4088).symm.trans (by decide +kernel : numericMixedCheck b4088 = true), Bool.true_or]

private theorem pass4088 : (mixedCheck b4088 || distinguishes numericPairs b4088 || distinguishes (singletonReturnSignature [32]) b4088) = true := by
  rw [baseline4088, Bool.true_or]

def b4089 : Bucket := ([3507, 340, 1105], [[6, 6, 5, 3, 3, 3, 3, 3, 3, 1, 1]])

private theorem hs4089 : b4089.2.all (fun w => decide (numericShortKey w = b4089.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4089 : (mixedCheck b4089 || distinguishes numericPairs b4089) = true := by
  rw [show mixedCheck b4089 = true from (numericMixedCheck_eq b4089).symm.trans (by decide +kernel : numericMixedCheck b4089 = true), Bool.true_or]

private theorem pass4089 : (mixedCheck b4089 || distinguishes numericPairs b4089 || distinguishes (singletonReturnSignature [32]) b4089) = true := by
  rw [baseline4089, Bool.true_or]

def b4090 : Bucket := ([3507, 349, 1181], [[7, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs4090 : b4090.2.all (fun w => decide (numericShortKey w = b4090.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4090 : (mixedCheck b4090 || distinguishes numericPairs b4090) = true := by
  rw [show mixedCheck b4090 = true from (numericMixedCheck_eq b4090).symm.trans (by decide +kernel : numericMixedCheck b4090 = true), Bool.true_or]

private theorem pass4090 : (mixedCheck b4090 || distinguishes numericPairs b4090 || distinguishes (singletonReturnSignature [32]) b4090) = true := by
  rw [baseline4090, Bool.true_or]

def b4091 : Bucket := ([3507, 366, 1255], [[6, 6, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4091 : b4091.2.all (fun w => decide (numericShortKey w = b4091.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4091 : (mixedCheck b4091 || distinguishes numericPairs b4091) = true := by
  rw [show mixedCheck b4091 = true from (numericMixedCheck_eq b4091).symm.trans (by decide +kernel : numericMixedCheck b4091 = true), Bool.true_or]

private theorem pass4091 : (mixedCheck b4091 || distinguishes numericPairs b4091 || distinguishes (singletonReturnSignature [32]) b4091) = true := by
  rw [baseline4091, Bool.true_or]

def b4092 : Bucket := ([3507, 390, 1373], [[10, 5, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4092 : b4092.2.all (fun w => decide (numericShortKey w = b4092.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4092 : (mixedCheck b4092 || distinguishes numericPairs b4092) = true := by
  rw [show mixedCheck b4092 = true from (numericMixedCheck_eq b4092).symm.trans (by decide +kernel : numericMixedCheck b4092 = true), Bool.true_or]

private theorem pass4092 : (mixedCheck b4092 || distinguishes numericPairs b4092 || distinguishes (singletonReturnSignature [32]) b4092) = true := by
  rw [baseline4092, Bool.true_or]

def b4093 : Bucket := ([3508, 355, 1188], [[5, 5, 4, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs4093 : b4093.2.all (fun w => decide (numericShortKey w = b4093.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4093 : (mixedCheck b4093 || distinguishes numericPairs b4093) = true := by
  rw [show mixedCheck b4093 = true from (numericMixedCheck_eq b4093).symm.trans (by decide +kernel : numericMixedCheck b4093 = true), Bool.true_or]

private theorem pass4093 : (mixedCheck b4093 || distinguishes numericPairs b4093 || distinguishes (singletonReturnSignature [32]) b4093) = true := by
  rw [baseline4093, Bool.true_or]

def b4094 : Bucket := ([3508, 376, 1318], [[9, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4094 : b4094.2.all (fun w => decide (numericShortKey w = b4094.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4094 : (mixedCheck b4094 || distinguishes numericPairs b4094) = true := by
  rw [show mixedCheck b4094 = true from (numericMixedCheck_eq b4094).symm.trans (by decide +kernel : numericMixedCheck b4094 = true), Bool.true_or]

private theorem pass4094 : (mixedCheck b4094 || distinguishes numericPairs b4094 || distinguishes (singletonReturnSignature [32]) b4094) = true := by
  rw [baseline4094, Bool.true_or]

def b4095 : Bucket := ([3508, 400, 1460], [[12, 7, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs4095 : b4095.2.all (fun w => decide (numericShortKey w = b4095.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline4095 : (mixedCheck b4095 || distinguishes numericPairs b4095) = true := by
  rw [show mixedCheck b4095 = true from (numericMixedCheck_eq b4095).symm.trans (by decide +kernel : numericMixedCheck b4095 = true), Bool.true_or]

private theorem pass4095 : (mixedCheck b4095 || distinguishes numericPairs b4095 || distinguishes (singletonReturnSignature [32]) b4095) = true := by
  rw [baseline4095, Bool.true_or]

def chunk31 : List Bucket := [b3968, b3969, b3970, b3971, b3972, b3973, b3974, b3975, b3976, b3977, b3978, b3979, b3980, b3981, b3982, b3983, b3984, b3985, b3986, b3987, b3988, b3989, b3990, b3991, b3992, b3993, b3994, b3995, b3996, b3997, b3998, b3999, b4000, b4001, b4002, b4003, b4004, b4005, b4006, b4007, b4008, b4009, b4010, b4011, b4012, b4013, b4014, b4015, b4016, b4017, b4018, b4019, b4020, b4021, b4022, b4023, b4024, b4025, b4026, b4027, b4028, b4029, b4030, b4031, b4032, b4033, b4034, b4035, b4036, b4037, b4038, b4039, b4040, b4041, b4042, b4043, b4044, b4045, b4046, b4047, b4048, b4049, b4050, b4051, b4052, b4053, b4054, b4055, b4056, b4057, b4058, b4059, b4060, b4061, b4062, b4063, b4064, b4065, b4066, b4067, b4068, b4069, b4070, b4071, b4072, b4073, b4074, b4075, b4076, b4077, b4078, b4079, b4080, b4081, b4082, b4083, b4084, b4085, b4086, b4087, b4088, b4089, b4090, b4091, b4092, b4093, b4094, b4095]

theorem chunk31_checks : chunk31.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnSignature [32]) g) = true := by
  simp only [chunk31, List.all_cons, List.all_nil, Bool.true_and, pass3968, pass3969, pass3970, pass3971, pass3972, pass3973, pass3974, pass3975, pass3976, pass3977, pass3978, pass3979, pass3980, pass3981, pass3982, pass3983, pass3984, pass3985, pass3986, pass3987, pass3988, pass3989, pass3990, pass3991, pass3992, pass3993, pass3994, pass3995, pass3996, pass3997, pass3998, pass3999, pass4000, pass4001, pass4002, pass4003, pass4004, pass4005, pass4006, pass4007, pass4008, pass4009, pass4010, pass4011, pass4012, pass4013, pass4014, pass4015, pass4016, pass4017, pass4018, pass4019, pass4020, pass4021, pass4022, pass4023, pass4024, pass4025, pass4026, pass4027, pass4028, pass4029, pass4030, pass4031, pass4032, pass4033, pass4034, pass4035, pass4036, pass4037, pass4038, pass4039, pass4040, pass4041, pass4042, pass4043, pass4044, pass4045, pass4046, pass4047, pass4048, pass4049, pass4050, pass4051, pass4052, pass4053, pass4054, pass4055, pass4056, pass4057, pass4058, pass4059, pass4060, pass4061, pass4062, pass4063, pass4064, pass4065, pass4066, pass4067, pass4068, pass4069, pass4070, pass4071, pass4072, pass4073, pass4074, pass4075, pass4076, pass4077, pass4078, pass4079, pass4080, pass4081, pass4082, pass4083, pass4084, pass4085, pass4086, pass4087, pass4088, pass4089, pass4090, pass4091, pass4092, pass4093, pass4094, pass4095]

theorem chunk31_keys : chunk31.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk31, List.all_cons, List.all_nil, Bool.true_and, hs3968, hs3969, hs3970, hs3971, hs3972, hs3973, hs3974, hs3975, hs3976, hs3977, hs3978, hs3979, hs3980, hs3981, hs3982, hs3983, hs3984, hs3985, hs3986, hs3987, hs3988, hs3989, hs3990, hs3991, hs3992, hs3993, hs3994, hs3995, hs3996, hs3997, hs3998, hs3999, hs4000, hs4001, hs4002, hs4003, hs4004, hs4005, hs4006, hs4007, hs4008, hs4009, hs4010, hs4011, hs4012, hs4013, hs4014, hs4015, hs4016, hs4017, hs4018, hs4019, hs4020, hs4021, hs4022, hs4023, hs4024, hs4025, hs4026, hs4027, hs4028, hs4029, hs4030, hs4031, hs4032, hs4033, hs4034, hs4035, hs4036, hs4037, hs4038, hs4039, hs4040, hs4041, hs4042, hs4043, hs4044, hs4045, hs4046, hs4047, hs4048, hs4049, hs4050, hs4051, hs4052, hs4053, hs4054, hs4055, hs4056, hs4057, hs4058, hs4059, hs4060, hs4061, hs4062, hs4063, hs4064, hs4065, hs4066, hs4067, hs4068, hs4069, hs4070, hs4071, hs4072, hs4073, hs4074, hs4075, hs4076, hs4077, hs4078, hs4079, hs4080, hs4081, hs4082, hs4083, hs4084, hs4085, hs4086, hs4087, hs4088, hs4089, hs4090, hs4091, hs4092, hs4093, hs4094, hs4095]

end AllDiagrams.NumericCompact37
