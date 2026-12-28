import SingletonReturn

namespace AllDiagrams.NumericCompact29

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b960 : Bucket := ([1103, 219, 505], [[7, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs960 : b960.2.all (fun w => decide (numericShortKey w = b960.1)) = true := by decide +kernel

private theorem baseline960 : (mixedCheck b960 || distinguishes numericPairs b960) = true := by
  rw [show mixedCheck b960 = true from (numericMixedCheck_eq b960).symm.trans (by decide +kernel : numericMixedCheck b960 = true), Bool.true_or]

private theorem pass960 : (mixedCheck b960 || distinguishes numericPairs b960 || distinguishes (singletonReturnKey 10) b960) = true := by
  rw [baseline960, Bool.true_or]

def b961 : Bucket := ([1105, 194, 429], [[6, 6, 5, 5, 3, 3, 1]])

private theorem hs961 : b961.2.all (fun w => decide (numericShortKey w = b961.1)) = true := by decide +kernel

private theorem baseline961 : (mixedCheck b961 || distinguishes numericPairs b961) = true := by
  rw [show mixedCheck b961 = true from (numericMixedCheck_eq b961).symm.trans (by decide +kernel : numericMixedCheck b961 = true), Bool.true_or]

private theorem pass961 : (mixedCheck b961 || distinguishes numericPairs b961 || distinguishes (singletonReturnKey 10) b961) = true := by
  rw [baseline961, Bool.true_or]

def b962 : Bucket := ([1106, 212, 492], [[5, 5, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs962 : b962.2.all (fun w => decide (numericShortKey w = b962.1)) = true := by decide +kernel

private theorem baseline962 : (mixedCheck b962 || distinguishes numericPairs b962) = true := by
  rw [show mixedCheck b962 = true from (numericMixedCheck_eq b962).symm.trans (by decide +kernel : numericMixedCheck b962 = true), Bool.true_or]

private theorem pass962 : (mixedCheck b962 || distinguishes numericPairs b962 || distinguishes (singletonReturnKey 10) b962) = true := by
  rw [baseline962, Bool.true_or]

def b963 : Bucket := ([1106, 224, 522], [[7, 6, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs963 : b963.2.all (fun w => decide (numericShortKey w = b963.1)) = true := by decide +kernel

private theorem baseline963 : (mixedCheck b963 || distinguishes numericPairs b963) = true := by
  rw [show mixedCheck b963 = true from (numericMixedCheck_eq b963).symm.trans (by decide +kernel : numericMixedCheck b963 = true), Bool.true_or]

private theorem pass963 : (mixedCheck b963 || distinguishes numericPairs b963 || distinguishes (singletonReturnKey 10) b963) = true := by
  rw [baseline963, Bool.true_or]

def b964 : Bucket := ([1107, 216, 485], [[5, 5, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs964 : b964.2.all (fun w => decide (numericShortKey w = b964.1)) = true := by decide +kernel

private theorem baseline964 : (mixedCheck b964 || distinguishes numericPairs b964) = true := by
  rw [show mixedCheck b964 = true from (numericMixedCheck_eq b964).symm.trans (by decide +kernel : numericMixedCheck b964 = true), Bool.true_or]

private theorem pass964 : (mixedCheck b964 || distinguishes numericPairs b964 || distinguishes (singletonReturnKey 10) b964) = true := by
  rw [baseline964, Bool.true_or]

def b965 : Bucket := ([1107, 216, 493], [[5, 5, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs965 : b965.2.all (fun w => decide (numericShortKey w = b965.1)) = true := by decide +kernel

private theorem baseline965 : (mixedCheck b965 || distinguishes numericPairs b965) = true := by
  rw [show mixedCheck b965 = true from (numericMixedCheck_eq b965).symm.trans (by decide +kernel : numericMixedCheck b965 = true), Bool.true_or]

private theorem pass965 : (mixedCheck b965 || distinguishes numericPairs b965 || distinguishes (singletonReturnKey 10) b965) = true := by
  rw [baseline965, Bool.true_or]

def b966 : Bucket := ([1107, 218, 493], [[6, 5, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs966 : b966.2.all (fun w => decide (numericShortKey w = b966.1)) = true := by decide +kernel

private theorem baseline966 : (mixedCheck b966 || distinguishes numericPairs b966) = true := by
  rw [show mixedCheck b966 = true from (numericMixedCheck_eq b966).symm.trans (by decide +kernel : numericMixedCheck b966 = true), Bool.true_or]

private theorem pass966 : (mixedCheck b966 || distinguishes numericPairs b966 || distinguishes (singletonReturnKey 10) b966) = true := by
  rw [baseline966, Bool.true_or]

def b967 : Bucket := ([1107, 222, 525], [[7, 7, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs967 : b967.2.all (fun w => decide (numericShortKey w = b967.1)) = true := by decide +kernel

private theorem baseline967 : (mixedCheck b967 || distinguishes numericPairs b967) = true := by
  rw [show mixedCheck b967 = true from (numericMixedCheck_eq b967).symm.trans (by decide +kernel : numericMixedCheck b967 = true), Bool.true_or]

private theorem pass967 : (mixedCheck b967 || distinguishes numericPairs b967 || distinguishes (singletonReturnKey 10) b967) = true := by
  rw [baseline967, Bool.true_or]

def b968 : Bucket := ([1109, 198, 449], [[6, 6, 6, 4, 4, 1, 1, 1]])

private theorem hs968 : b968.2.all (fun w => decide (numericShortKey w = b968.1)) = true := by decide +kernel

private theorem baseline968 : (mixedCheck b968 || distinguishes numericPairs b968) = true := by
  rw [show mixedCheck b968 = true from (numericMixedCheck_eq b968).symm.trans (by decide +kernel : numericMixedCheck b968 = true), Bool.true_or]

private theorem pass968 : (mixedCheck b968 || distinguishes numericPairs b968 || distinguishes (singletonReturnKey 10) b968) = true := by
  rw [baseline968, Bool.true_or]

def b969 : Bucket := ([1111, 203, 465], [[5, 5, 5, 4, 4, 2, 1, 1, 1, 1]])

private theorem hs969 : b969.2.all (fun w => decide (numericShortKey w = b969.1)) = true := by decide +kernel

private theorem baseline969 : (mixedCheck b969 || distinguishes numericPairs b969) = true := by
  rw [show mixedCheck b969 = true from (numericMixedCheck_eq b969).symm.trans (by decide +kernel : numericMixedCheck b969 = true), Bool.true_or]

private theorem pass969 : (mixedCheck b969 || distinguishes numericPairs b969 || distinguishes (singletonReturnKey 10) b969) = true := by
  rw [baseline969, Bool.true_or]

def b970 : Bucket := ([1111, 206, 463], [[5, 5, 5, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs970 : b970.2.all (fun w => decide (numericShortKey w = b970.1)) = true := by decide +kernel

private theorem baseline970 : (mixedCheck b970 || distinguishes numericPairs b970) = true := by
  rw [show mixedCheck b970 = true from (numericMixedCheck_eq b970).symm.trans (by decide +kernel : numericMixedCheck b970 = true), Bool.true_or]

private theorem pass970 : (mixedCheck b970 || distinguishes numericPairs b970 || distinguishes (singletonReturnKey 10) b970) = true := by
  rw [baseline970, Bool.true_or]

def b971 : Bucket := ([1112, 214, 514], [[6, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs971 : b971.2.all (fun w => decide (numericShortKey w = b971.1)) = true := by decide +kernel

private theorem baseline971 : (mixedCheck b971 || distinguishes numericPairs b971) = true := by
  rw [show mixedCheck b971 = true from (numericMixedCheck_eq b971).symm.trans (by decide +kernel : numericMixedCheck b971 = true), Bool.true_or]

private theorem pass971 : (mixedCheck b971 || distinguishes numericPairs b971 || distinguishes (singletonReturnKey 10) b971) = true := by
  rw [baseline971, Bool.true_or]

def b972 : Bucket := ([1112, 215, 524], [[7, 4, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs972 : b972.2.all (fun w => decide (numericShortKey w = b972.1)) = true := by decide +kernel

private theorem baseline972 : (mixedCheck b972 || distinguishes numericPairs b972) = true := by
  rw [show mixedCheck b972 = true from (numericMixedCheck_eq b972).symm.trans (by decide +kernel : numericMixedCheck b972 = true), Bool.true_or]

private theorem pass972 : (mixedCheck b972 || distinguishes numericPairs b972 || distinguishes (singletonReturnKey 10) b972) = true := by
  rw [baseline972, Bool.true_or]

def b973 : Bucket := ([1113, 213, 501], [[5, 5, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs973 : b973.2.all (fun w => decide (numericShortKey w = b973.1)) = true := by decide +kernel

private theorem baseline973 : (mixedCheck b973 || distinguishes numericPairs b973) = true := by
  rw [show mixedCheck b973 = true from (numericMixedCheck_eq b973).symm.trans (by decide +kernel : numericMixedCheck b973 = true), Bool.true_or]

private theorem pass973 : (mixedCheck b973 || distinguishes numericPairs b973 || distinguishes (singletonReturnKey 10) b973) = true := by
  rw [baseline973, Bool.true_or]

def b974 : Bucket := ([1114, 199, 456], [[5, 4, 3, 3, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs974 : b974.2.all (fun w => decide (numericShortKey w = b974.1)) = true := by decide +kernel

private theorem baseline974 : (mixedCheck b974 || distinguishes numericPairs b974) = true := by
  rw [show mixedCheck b974 = true from (numericMixedCheck_eq b974).symm.trans (by decide +kernel : numericMixedCheck b974 = true), Bool.true_or]

private theorem pass974 : (mixedCheck b974 || distinguishes numericPairs b974 || distinguishes (singletonReturnKey 10) b974) = true := by
  rw [baseline974, Bool.true_or]

def b975 : Bucket := ([1114, 228, 532], [[9, 8, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs975 : b975.2.all (fun w => decide (numericShortKey w = b975.1)) = true := by decide +kernel

private theorem baseline975 : (mixedCheck b975 || distinguishes numericPairs b975) = true := by
  rw [show mixedCheck b975 = true from (numericMixedCheck_eq b975).symm.trans (by decide +kernel : numericMixedCheck b975 = true), Bool.true_or]

private theorem pass975 : (mixedCheck b975 || distinguishes numericPairs b975 || distinguishes (singletonReturnKey 10) b975) = true := by
  rw [baseline975, Bool.true_or]

def b976 : Bucket := ([1115, 196, 448], [[6, 6, 5, 5, 4, 1, 1, 1]])

private theorem hs976 : b976.2.all (fun w => decide (numericShortKey w = b976.1)) = true := by decide +kernel

private theorem baseline976 : (mixedCheck b976 || distinguishes numericPairs b976) = true := by
  rw [show mixedCheck b976 = true from (numericMixedCheck_eq b976).symm.trans (by decide +kernel : numericMixedCheck b976 = true), Bool.true_or]

private theorem pass976 : (mixedCheck b976 || distinguishes numericPairs b976 || distinguishes (singletonReturnKey 10) b976) = true := by
  rw [baseline976, Bool.true_or]

def b977 : Bucket := ([1115, 200, 449], [[5, 4, 4, 4, 3, 2, 2, 2, 2, 1]])

private theorem hs977 : b977.2.all (fun w => decide (numericShortKey w = b977.1)) = true := by decide +kernel

private theorem baseline977 : (mixedCheck b977 || distinguishes numericPairs b977) = true := by
  rw [show mixedCheck b977 = true from (numericMixedCheck_eq b977).symm.trans (by decide +kernel : numericMixedCheck b977 = true), Bool.true_or]

private theorem pass977 : (mixedCheck b977 || distinguishes numericPairs b977 || distinguishes (singletonReturnKey 10) b977) = true := by
  rw [baseline977, Bool.true_or]

def b978 : Bucket := ([1115, 204, 463], [[5, 4, 4, 4, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs978 : b978.2.all (fun w => decide (numericShortKey w = b978.1)) = true := by decide +kernel

private theorem baseline978 : (mixedCheck b978 || distinguishes numericPairs b978) = true := by
  rw [show mixedCheck b978 = true from (numericMixedCheck_eq b978).symm.trans (by decide +kernel : numericMixedCheck b978 = true), Bool.true_or]

private theorem pass978 : (mixedCheck b978 || distinguishes numericPairs b978 || distinguishes (singletonReturnKey 10) b978) = true := by
  rw [baseline978, Bool.true_or]

def b979 : Bucket := ([1116, 211, 478], [[5, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs979 : b979.2.all (fun w => decide (numericShortKey w = b979.1)) = true := by decide +kernel

private theorem baseline979 : (mixedCheck b979 || distinguishes numericPairs b979) = true := by
  rw [show mixedCheck b979 = true from (numericMixedCheck_eq b979).symm.trans (by decide +kernel : numericMixedCheck b979 = true), Bool.true_or]

private theorem pass979 : (mixedCheck b979 || distinguishes numericPairs b979 || distinguishes (singletonReturnKey 10) b979) = true := by
  rw [baseline979, Bool.true_or]

def b980 : Bucket := ([1118, 207, 473], [[5, 4, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs980 : b980.2.all (fun w => decide (numericShortKey w = b980.1)) = true := by decide +kernel

private theorem baseline980 : (mixedCheck b980 || distinguishes numericPairs b980) = true := by
  rw [show mixedCheck b980 = true from (numericMixedCheck_eq b980).symm.trans (by decide +kernel : numericMixedCheck b980 = true), Bool.true_or]

private theorem pass980 : (mixedCheck b980 || distinguishes numericPairs b980 || distinguishes (singletonReturnKey 10) b980) = true := by
  rw [baseline980, Bool.true_or]

def b981 : Bucket := ([1118, 218, 520], [[7, 6, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs981 : b981.2.all (fun w => decide (numericShortKey w = b981.1)) = true := by decide +kernel

private theorem baseline981 : (mixedCheck b981 || distinguishes numericPairs b981) = true := by
  rw [show mixedCheck b981 = true from (numericMixedCheck_eq b981).symm.trans (by decide +kernel : numericMixedCheck b981 = true), Bool.true_or]

private theorem pass981 : (mixedCheck b981 || distinguishes numericPairs b981 || distinguishes (singletonReturnKey 10) b981) = true := by
  rw [baseline981, Bool.true_or]

def b982 : Bucket := ([1119, 198, 449], [[5, 4, 4, 3, 3, 3, 2, 2, 2, 1]])

private theorem hs982 : b982.2.all (fun w => decide (numericShortKey w = b982.1)) = true := by decide +kernel

private theorem baseline982 : (mixedCheck b982 || distinguishes numericPairs b982) = true := by
  rw [show mixedCheck b982 = true from (numericMixedCheck_eq b982).symm.trans (by decide +kernel : numericMixedCheck b982 = true), Bool.true_or]

private theorem pass982 : (mixedCheck b982 || distinguishes numericPairs b982 || distinguishes (singletonReturnKey 10) b982) = true := by
  rw [baseline982, Bool.true_or]

def b983 : Bucket := ([1119, 202, 472], [[7, 7, 6, 5, 1, 1, 1, 1]])

private theorem hs983 : b983.2.all (fun w => decide (numericShortKey w = b983.1)) = true := by decide +kernel

private theorem baseline983 : (mixedCheck b983 || distinguishes numericPairs b983) = true := by
  rw [show mixedCheck b983 = true from (numericMixedCheck_eq b983).symm.trans (by decide +kernel : numericMixedCheck b983 = true), Bool.true_or]

private theorem pass983 : (mixedCheck b983 || distinguishes numericPairs b983 || distinguishes (singletonReturnKey 10) b983) = true := by
  rw [baseline983, Bool.true_or]

def b984 : Bucket := ([1120, 194, 433], [[6, 6, 5, 4, 4, 3, 1]])

private theorem hs984 : b984.2.all (fun w => decide (numericShortKey w = b984.1)) = true := by decide +kernel

private theorem baseline984 : (mixedCheck b984 || distinguishes numericPairs b984) = true := by
  rw [show mixedCheck b984 = true from (numericMixedCheck_eq b984).symm.trans (by decide +kernel : numericMixedCheck b984 = true), Bool.true_or]

private theorem pass984 : (mixedCheck b984 || distinguishes numericPairs b984 || distinguishes (singletonReturnKey 10) b984) = true := by
  rw [baseline984, Bool.true_or]

def b985 : Bucket := ([1120, 210, 470], [[6, 6, 6, 2, 2, 2, 2, 2, 1]])

private theorem hs985 : b985.2.all (fun w => decide (numericShortKey w = b985.1)) = true := by decide +kernel

private theorem baseline985 : (mixedCheck b985 || distinguishes numericPairs b985) = true := by
  rw [show mixedCheck b985 = true from (numericMixedCheck_eq b985).symm.trans (by decide +kernel : numericMixedCheck b985 = true), Bool.true_or]

private theorem pass985 : (mixedCheck b985 || distinguishes numericPairs b985 || distinguishes (singletonReturnKey 10) b985) = true := by
  rw [baseline985, Bool.true_or]

def b986 : Bucket := ([1120, 214, 524], [[7, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs986 : b986.2.all (fun w => decide (numericShortKey w = b986.1)) = true := by decide +kernel

private theorem baseline986 : (mixedCheck b986 || distinguishes numericPairs b986) = true := by
  rw [show mixedCheck b986 = true from (numericMixedCheck_eq b986).symm.trans (by decide +kernel : numericMixedCheck b986 = true), Bool.true_or]

private theorem pass986 : (mixedCheck b986 || distinguishes numericPairs b986 || distinguishes (singletonReturnKey 10) b986) = true := by
  rw [baseline986, Bool.true_or]

def b987 : Bucket := ([1120, 219, 496], [[6, 5, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs987 : b987.2.all (fun w => decide (numericShortKey w = b987.1)) = true := by decide +kernel

private theorem baseline987 : (mixedCheck b987 || distinguishes numericPairs b987) = true := by
  rw [show mixedCheck b987 = true from (numericMixedCheck_eq b987).symm.trans (by decide +kernel : numericMixedCheck b987 = true), Bool.true_or]

private theorem pass987 : (mixedCheck b987 || distinguishes numericPairs b987 || distinguishes (singletonReturnKey 10) b987) = true := by
  rw [baseline987, Bool.true_or]

def b988 : Bucket := ([1120, 225, 545], [[9, 6, 6, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs988 : b988.2.all (fun w => decide (numericShortKey w = b988.1)) = true := by decide +kernel

private theorem baseline988 : (mixedCheck b988 || distinguishes numericPairs b988) = true := by
  rw [show mixedCheck b988 = true from (numericMixedCheck_eq b988).symm.trans (by decide +kernel : numericMixedCheck b988 = true), Bool.true_or]

private theorem pass988 : (mixedCheck b988 || distinguishes numericPairs b988 || distinguishes (singletonReturnKey 10) b988) = true := by
  rw [baseline988, Bool.true_or]

def b989 : Bucket := ([1121, 198, 452], [[6, 6, 6, 5, 3, 1, 1, 1]])

private theorem hs989 : b989.2.all (fun w => decide (numericShortKey w = b989.1)) = true := by decide +kernel

private theorem baseline989 : (mixedCheck b989 || distinguishes numericPairs b989) = true := by
  rw [show mixedCheck b989 = true from (numericMixedCheck_eq b989).symm.trans (by decide +kernel : numericMixedCheck b989 = true), Bool.true_or]

private theorem pass989 : (mixedCheck b989 || distinguishes numericPairs b989 || distinguishes (singletonReturnKey 10) b989) = true := by
  rw [baseline989, Bool.true_or]

def b990 : Bucket := ([1123, 213, 517], [[6, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs990 : b990.2.all (fun w => decide (numericShortKey w = b990.1)) = true := by decide +kernel

private theorem baseline990 : (mixedCheck b990 || distinguishes numericPairs b990) = true := by
  rw [show mixedCheck b990 = true from (numericMixedCheck_eq b990).symm.trans (by decide +kernel : numericMixedCheck b990 = true), Bool.true_or]

private theorem pass990 : (mixedCheck b990 || distinguishes numericPairs b990 || distinguishes (singletonReturnKey 10) b990) = true := by
  rw [baseline990, Bool.true_or]

def b991 : Bucket := ([1125, 222, 520], [[7, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs991 : b991.2.all (fun w => decide (numericShortKey w = b991.1)) = true := by decide +kernel

private theorem baseline991 : (mixedCheck b991 || distinguishes numericPairs b991) = true := by
  rw [show mixedCheck b991 = true from (numericMixedCheck_eq b991).symm.trans (by decide +kernel : numericMixedCheck b991 = true), Bool.true_or]

private theorem pass991 : (mixedCheck b991 || distinguishes numericPairs b991 || distinguishes (singletonReturnKey 10) b991) = true := by
  rw [baseline991, Bool.true_or]

def b992 : Bucket := ([1125, 225, 550], [[8, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs992 : b992.2.all (fun w => decide (numericShortKey w = b992.1)) = true := by decide +kernel

private theorem baseline992 : (mixedCheck b992 || distinguishes numericPairs b992) = true := by
  rw [show mixedCheck b992 = true from (numericMixedCheck_eq b992).symm.trans (by decide +kernel : numericMixedCheck b992 = true), Bool.true_or]

private theorem pass992 : (mixedCheck b992 || distinguishes numericPairs b992 || distinguishes (singletonReturnKey 10) b992) = true := by
  rw [baseline992, Bool.true_or]

def b993 : Bucket := ([1125, 231, 556], [[9, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs993 : b993.2.all (fun w => decide (numericShortKey w = b993.1)) = true := by decide +kernel

private theorem baseline993 : (mixedCheck b993 || distinguishes numericPairs b993) = true := by
  rw [show mixedCheck b993 = true from (numericMixedCheck_eq b993).symm.trans (by decide +kernel : numericMixedCheck b993 = true), Bool.true_or]

private theorem pass993 : (mixedCheck b993 || distinguishes numericPairs b993 || distinguishes (singletonReturnKey 10) b993) = true := by
  rw [baseline993, Bool.true_or]

def b994 : Bucket := ([1126, 200, 460], [[5, 4, 4, 3, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs994 : b994.2.all (fun w => decide (numericShortKey w = b994.1)) = true := by decide +kernel

private theorem baseline994 : (mixedCheck b994 || distinguishes numericPairs b994) = true := by
  rw [show mixedCheck b994 = true from (numericMixedCheck_eq b994).symm.trans (by decide +kernel : numericMixedCheck b994 = true), Bool.true_or]

private theorem pass994 : (mixedCheck b994 || distinguishes numericPairs b994 || distinguishes (singletonReturnKey 10) b994) = true := by
  rw [baseline994, Bool.true_or]

def b995 : Bucket := ([1127, 210, 473], [[6, 6, 5, 2, 2, 2, 2, 2, 2]])

private theorem hs995 : b995.2.all (fun w => decide (numericShortKey w = b995.1)) = true := by decide +kernel

private theorem baseline995 : (mixedCheck b995 || distinguishes numericPairs b995) = true := by
  rw [show mixedCheck b995 = true from (numericMixedCheck_eq b995).symm.trans (by decide +kernel : numericMixedCheck b995 = true), Bool.true_or]

private theorem pass995 : (mixedCheck b995 || distinguishes numericPairs b995 || distinguishes (singletonReturnKey 10) b995) = true := by
  rw [baseline995, Bool.true_or]

def b996 : Bucket := ([1127, 233, 549], [[11, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs996 : b996.2.all (fun w => decide (numericShortKey w = b996.1)) = true := by decide +kernel

private theorem baseline996 : (mixedCheck b996 || distinguishes numericPairs b996) = true := by
  rw [show mixedCheck b996 = true from (numericMixedCheck_eq b996).symm.trans (by decide +kernel : numericMixedCheck b996 = true), Bool.true_or]

private theorem pass996 : (mixedCheck b996 || distinguishes numericPairs b996 || distinguishes (singletonReturnKey 10) b996) = true := by
  rw [baseline996, Bool.true_or]

def b997 : Bucket := ([1129, 223, 533], [[10, 3, 3, 2, 2, 2, 2, 2, 2, 1], [10, 9, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs997 : b997.2.all (fun w => decide (numericShortKey w = b997.1)) = true := by decide +kernel

private theorem baseline997 : (mixedCheck b997 || distinguishes numericPairs b997) = true := by
  rw [show mixedCheck b997 = true from (numericMixedCheck_eq b997).symm.trans (by decide +kernel : numericMixedCheck b997 = true), Bool.true_or]

private theorem pass997 : (mixedCheck b997 || distinguishes numericPairs b997 || distinguishes (singletonReturnKey 10) b997) = true := by
  rw [baseline997, Bool.true_or]

def b998 : Bucket := ([1130, 205, 468], [[5, 5, 4, 4, 2, 2, 2, 2, 2, 1]])

private theorem hs998 : b998.2.all (fun w => decide (numericShortKey w = b998.1)) = true := by decide +kernel

private theorem baseline998 : (mixedCheck b998 || distinguishes numericPairs b998) = true := by
  rw [show mixedCheck b998 = true from (numericMixedCheck_eq b998).symm.trans (by decide +kernel : numericMixedCheck b998 = true), Bool.true_or]

private theorem pass998 : (mixedCheck b998 || distinguishes numericPairs b998 || distinguishes (singletonReturnKey 10) b998) = true := by
  rw [baseline998, Bool.true_or]

def b999 : Bucket := ([1130, 212, 516], [[6, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs999 : b999.2.all (fun w => decide (numericShortKey w = b999.1)) = true := by decide +kernel

private theorem baseline999 : (mixedCheck b999 || distinguishes numericPairs b999) = true := by
  rw [show mixedCheck b999 = true from (numericMixedCheck_eq b999).symm.trans (by decide +kernel : numericMixedCheck b999 = true), Bool.true_or]

private theorem pass999 : (mixedCheck b999 || distinguishes numericPairs b999 || distinguishes (singletonReturnKey 10) b999) = true := by
  rw [baseline999, Bool.true_or]

def b1000 : Bucket := ([1130, 213, 481], [[5, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1000 : b1000.2.all (fun w => decide (numericShortKey w = b1000.1)) = true := by decide +kernel

private theorem baseline1000 : (mixedCheck b1000 || distinguishes numericPairs b1000) = true := by
  rw [show mixedCheck b1000 = true from (numericMixedCheck_eq b1000).symm.trans (by decide +kernel : numericMixedCheck b1000 = true), Bool.true_or]

private theorem pass1000 : (mixedCheck b1000 || distinguishes numericPairs b1000 || distinguishes (singletonReturnKey 10) b1000) = true := by
  rw [baseline1000, Bool.true_or]

def b1001 : Bucket := ([1130, 221, 513], [[6, 6, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1001 : b1001.2.all (fun w => decide (numericShortKey w = b1001.1)) = true := by decide +kernel

private theorem baseline1001 : (mixedCheck b1001 || distinguishes numericPairs b1001) = true := by
  rw [show mixedCheck b1001 = true from (numericMixedCheck_eq b1001).symm.trans (by decide +kernel : numericMixedCheck b1001 = true), Bool.true_or]

private theorem pass1001 : (mixedCheck b1001 || distinguishes numericPairs b1001 || distinguishes (singletonReturnKey 10) b1001) = true := by
  rw [baseline1001, Bool.true_or]

def b1002 : Bucket := ([1133, 220, 498], [[6, 5, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1002 : b1002.2.all (fun w => decide (numericShortKey w = b1002.1)) = true := by decide +kernel

private theorem baseline1002 : (mixedCheck b1002 || distinguishes numericPairs b1002) = true := by
  rw [show mixedCheck b1002 = true from (numericMixedCheck_eq b1002).symm.trans (by decide +kernel : numericMixedCheck b1002 = true), Bool.true_or]

private theorem pass1002 : (mixedCheck b1002 || distinguishes numericPairs b1002 || distinguishes (singletonReturnKey 10) b1002) = true := by
  rw [baseline1002, Bool.true_or]

def b1003 : Bucket := ([1134, 189, 428], [[6, 5, 4, 4, 4, 4, 1, 1]])

private theorem hs1003 : b1003.2.all (fun w => decide (numericShortKey w = b1003.1)) = true := by decide +kernel

private theorem baseline1003 : (mixedCheck b1003 || distinguishes numericPairs b1003) = true := by
  rw [show mixedCheck b1003 = true from (numericMixedCheck_eq b1003).symm.trans (by decide +kernel : numericMixedCheck b1003 = true), Bool.true_or]

private theorem pass1003 : (mixedCheck b1003 || distinguishes numericPairs b1003 || distinguishes (singletonReturnKey 10) b1003) = true := by
  rw [baseline1003, Bool.true_or]

def b1004 : Bucket := ([1135, 216, 495], [[6, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1004 : b1004.2.all (fun w => decide (numericShortKey w = b1004.1)) = true := by decide +kernel

private theorem baseline1004 : (mixedCheck b1004 || distinguishes numericPairs b1004) = true := by
  rw [show mixedCheck b1004 = true from (numericMixedCheck_eq b1004).symm.trans (by decide +kernel : numericMixedCheck b1004 = true), Bool.true_or]

private theorem pass1004 : (mixedCheck b1004 || distinguishes numericPairs b1004 || distinguishes (singletonReturnKey 10) b1004) = true := by
  rw [baseline1004, Bool.true_or]

def b1005 : Bucket := ([1136, 219, 512], [[6, 6, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1005 : b1005.2.all (fun w => decide (numericShortKey w = b1005.1)) = true := by decide +kernel

private theorem baseline1005 : (mixedCheck b1005 || distinguishes numericPairs b1005) = true := by
  rw [show mixedCheck b1005 = true from (numericMixedCheck_eq b1005).symm.trans (by decide +kernel : numericMixedCheck b1005 = true), Bool.true_or]

private theorem pass1005 : (mixedCheck b1005 || distinguishes numericPairs b1005 || distinguishes (singletonReturnKey 10) b1005) = true := by
  rw [baseline1005, Bool.true_or]

def b1006 : Bucket := ([1137, 205, 477], [[5, 5, 5, 4, 3, 3, 1, 1, 1, 1]])

private theorem hs1006 : b1006.2.all (fun w => decide (numericShortKey w = b1006.1)) = true := by decide +kernel

private theorem baseline1006 : (mixedCheck b1006 || distinguishes numericPairs b1006) = true := by
  rw [show mixedCheck b1006 = true from (numericMixedCheck_eq b1006).symm.trans (by decide +kernel : numericMixedCheck b1006 = true), Bool.true_or]

private theorem pass1006 : (mixedCheck b1006 || distinguishes numericPairs b1006 || distinguishes (singletonReturnKey 10) b1006) = true := by
  rw [baseline1006, Bool.true_or]

def b1007 : Bucket := ([1138, 200, 448], [[6, 6, 6, 4, 3, 2, 2]])

private theorem hs1007 : b1007.2.all (fun w => decide (numericShortKey w = b1007.1)) = true := by decide +kernel

private theorem baseline1007 : (mixedCheck b1007 || distinguishes numericPairs b1007) = true := by
  rw [show mixedCheck b1007 = true from (numericMixedCheck_eq b1007).symm.trans (by decide +kernel : numericMixedCheck b1007 = true), Bool.true_or]

private theorem pass1007 : (mixedCheck b1007 || distinguishes numericPairs b1007 || distinguishes (singletonReturnKey 10) b1007) = true := by
  rw [baseline1007, Bool.true_or]

def b1008 : Bucket := ([1138, 203, 463], [[5, 4, 4, 4, 4, 2, 2, 1, 1, 1, 1]])

private theorem hs1008 : b1008.2.all (fun w => decide (numericShortKey w = b1008.1)) = true := by decide +kernel

private theorem baseline1008 : (mixedCheck b1008 || distinguishes numericPairs b1008) = true := by
  rw [show mixedCheck b1008 = true from (numericMixedCheck_eq b1008).symm.trans (by decide +kernel : numericMixedCheck b1008 = true), Bool.true_or]

private theorem pass1008 : (mixedCheck b1008 || distinguishes numericPairs b1008 || distinguishes (singletonReturnKey 10) b1008) = true := by
  rw [baseline1008, Bool.true_or]

def b1009 : Bucket := ([1138, 228, 556], [[9, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1009 : b1009.2.all (fun w => decide (numericShortKey w = b1009.1)) = true := by decide +kernel

private theorem baseline1009 : (mixedCheck b1009 || distinguishes numericPairs b1009) = true := by
  rw [show mixedCheck b1009 = true from (numericMixedCheck_eq b1009).symm.trans (by decide +kernel : numericMixedCheck b1009 = true), Bool.true_or]

private theorem pass1009 : (mixedCheck b1009 || distinguishes numericPairs b1009 || distinguishes (singletonReturnKey 10) b1009) = true := by
  rw [baseline1009, Bool.true_or]

def b1010 : Bucket := ([1139, 198, 446], [[6, 6, 5, 5, 3, 2, 2]])

private theorem hs1010 : b1010.2.all (fun w => decide (numericShortKey w = b1010.1)) = true := by decide +kernel

private theorem baseline1010 : (mixedCheck b1010 || distinguishes numericPairs b1010) = true := by
  rw [show mixedCheck b1010 = true from (numericMixedCheck_eq b1010).symm.trans (by decide +kernel : numericMixedCheck b1010 = true), Bool.true_or]

private theorem pass1010 : (mixedCheck b1010 || distinguishes numericPairs b1010 || distinguishes (singletonReturnKey 10) b1010) = true := by
  rw [baseline1010, Bool.true_or]

def b1011 : Bucket := ([1140, 219, 539], [[7, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1011 : b1011.2.all (fun w => decide (numericShortKey w = b1011.1)) = true := by decide +kernel

private theorem baseline1011 : (mixedCheck b1011 || distinguishes numericPairs b1011) = true := by
  rw [show mixedCheck b1011 = true from (numericMixedCheck_eq b1011).symm.trans (by decide +kernel : numericMixedCheck b1011 = true), Bool.true_or]

private theorem pass1011 : (mixedCheck b1011 || distinguishes numericPairs b1011 || distinguishes (singletonReturnKey 10) b1011) = true := by
  rw [baseline1011, Bool.true_or]

def b1012 : Bucket := ([1141, 220, 541], [[7, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1012 : b1012.2.all (fun w => decide (numericShortKey w = b1012.1)) = true := by decide +kernel

private theorem baseline1012 : (mixedCheck b1012 || distinguishes numericPairs b1012) = true := by
  rw [show mixedCheck b1012 = true from (numericMixedCheck_eq b1012).symm.trans (by decide +kernel : numericMixedCheck b1012 = true), Bool.true_or]

private theorem pass1012 : (mixedCheck b1012 || distinguishes numericPairs b1012 || distinguishes (singletonReturnKey 10) b1012) = true := by
  rw [baseline1012, Bool.true_or]

def b1013 : Bucket := ([1141, 231, 550], [[9, 6, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1013 : b1013.2.all (fun w => decide (numericShortKey w = b1013.1)) = true := by decide +kernel

private theorem baseline1013 : (mixedCheck b1013 || distinguishes numericPairs b1013) = true := by
  rw [show mixedCheck b1013 = true from (numericMixedCheck_eq b1013).symm.trans (by decide +kernel : numericMixedCheck b1013 = true), Bool.true_or]

private theorem pass1013 : (mixedCheck b1013 || distinguishes numericPairs b1013 || distinguishes (singletonReturnKey 10) b1013) = true := by
  rw [baseline1013, Bool.true_or]

def b1014 : Bucket := ([1142, 203, 463], [[5, 5, 5, 4, 3, 2, 2, 2, 1]])

private theorem hs1014 : b1014.2.all (fun w => decide (numericShortKey w = b1014.1)) = true := by decide +kernel

private theorem baseline1014 : (mixedCheck b1014 || distinguishes numericPairs b1014) = true := by
  rw [show mixedCheck b1014 = true from (numericMixedCheck_eq b1014).symm.trans (by decide +kernel : numericMixedCheck b1014 = true), Bool.true_or]

private theorem pass1014 : (mixedCheck b1014 || distinguishes numericPairs b1014 || distinguishes (singletonReturnKey 10) b1014) = true := by
  rw [baseline1014, Bool.true_or]

def b1015 : Bucket := ([1142, 227, 545], [[7, 7, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1015 : b1015.2.all (fun w => decide (numericShortKey w = b1015.1)) = true := by decide +kernel

private theorem baseline1015 : (mixedCheck b1015 || distinguishes numericPairs b1015) = true := by
  rw [show mixedCheck b1015 = true from (numericMixedCheck_eq b1015).symm.trans (by decide +kernel : numericMixedCheck b1015 = true), Bool.true_or]

private theorem pass1015 : (mixedCheck b1015 || distinguishes numericPairs b1015 || distinguishes (singletonReturnKey 10) b1015) = true := by
  rw [baseline1015, Bool.true_or]

def b1016 : Bucket := ([1143, 233, 561], [[10, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1016 : b1016.2.all (fun w => decide (numericShortKey w = b1016.1)) = true := by decide +kernel

private theorem baseline1016 : (mixedCheck b1016 || distinguishes numericPairs b1016) = true := by
  rw [show mixedCheck b1016 = true from (numericMixedCheck_eq b1016).symm.trans (by decide +kernel : numericMixedCheck b1016 = true), Bool.true_or]

private theorem pass1016 : (mixedCheck b1016 || distinguishes numericPairs b1016 || distinguishes (singletonReturnKey 10) b1016) = true := by
  rw [baseline1016, Bool.true_or]

def b1017 : Bucket := ([1144, 201, 462], [[5, 5, 5, 4, 3, 3, 2, 1, 1]])

private theorem hs1017 : b1017.2.all (fun w => decide (numericShortKey w = b1017.1)) = true := by decide +kernel

private theorem baseline1017 : (mixedCheck b1017 || distinguishes numericPairs b1017) = true := by
  rw [show mixedCheck b1017 = true from (numericMixedCheck_eq b1017).symm.trans (by decide +kernel : numericMixedCheck b1017 = true), Bool.true_or]

private theorem pass1017 : (mixedCheck b1017 || distinguishes numericPairs b1017 || distinguishes (singletonReturnKey 10) b1017) = true := by
  rw [baseline1017, Bool.true_or]

def b1018 : Bucket := ([1145, 198, 449], [[6, 6, 5, 4, 4, 2, 2]])

private theorem hs1018 : b1018.2.all (fun w => decide (numericShortKey w = b1018.1)) = true := by decide +kernel

private theorem baseline1018 : (mixedCheck b1018 || distinguishes numericPairs b1018) = true := by
  rw [show mixedCheck b1018 = true from (numericMixedCheck_eq b1018).symm.trans (by decide +kernel : numericMixedCheck b1018 = true), Bool.true_or]

private theorem pass1018 : (mixedCheck b1018 || distinguishes numericPairs b1018 || distinguishes (singletonReturnKey 10) b1018) = true := by
  rw [baseline1018, Bool.true_or]

def b1019 : Bucket := ([1145, 215, 530], [[8, 3, 3, 3, 3, 2, 2, 2, 2, 1]])

private theorem hs1019 : b1019.2.all (fun w => decide (numericShortKey w = b1019.1)) = true := by decide +kernel

private theorem baseline1019 : (mixedCheck b1019 || distinguishes numericPairs b1019) = true := by
  rw [show mixedCheck b1019 = true from (numericMixedCheck_eq b1019).symm.trans (by decide +kernel : numericMixedCheck b1019 = true), Bool.true_or]

private theorem pass1019 : (mixedCheck b1019 || distinguishes numericPairs b1019 || distinguishes (singletonReturnKey 10) b1019) = true := by
  rw [baseline1019, Bool.true_or]

def b1020 : Bucket := ([1146, 210, 485], [[5, 4, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1020 : b1020.2.all (fun w => decide (numericShortKey w = b1020.1)) = true := by decide +kernel

private theorem baseline1020 : (mixedCheck b1020 || distinguishes numericPairs b1020) = true := by
  rw [show mixedCheck b1020 = true from (numericMixedCheck_eq b1020).symm.trans (by decide +kernel : numericMixedCheck b1020 = true), Bool.true_or]

private theorem pass1020 : (mixedCheck b1020 || distinguishes numericPairs b1020 || distinguishes (singletonReturnKey 10) b1020) = true := by
  rw [baseline1020, Bool.true_or]

def b1021 : Bucket := ([1147, 212, 525], [[7, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs1021 : b1021.2.all (fun w => decide (numericShortKey w = b1021.1)) = true := by decide +kernel

private theorem baseline1021 : (mixedCheck b1021 || distinguishes numericPairs b1021) = true := by
  rw [show mixedCheck b1021 = true from (numericMixedCheck_eq b1021).symm.trans (by decide +kernel : numericMixedCheck b1021 = true), Bool.true_or]

private theorem pass1021 : (mixedCheck b1021 || distinguishes numericPairs b1021 || distinguishes (singletonReturnKey 10) b1021) = true := by
  rw [baseline1021, Bool.true_or]

def b1022 : Bucket := ([1147, 235, 559], [[12, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1022 : b1022.2.all (fun w => decide (numericShortKey w = b1022.1)) = true := by decide +kernel

private theorem baseline1022 : (mixedCheck b1022 || distinguishes numericPairs b1022) = true := by
  rw [show mixedCheck b1022 = true from (numericMixedCheck_eq b1022).symm.trans (by decide +kernel : numericMixedCheck b1022 = true), Bool.true_or]

private theorem pass1022 : (mixedCheck b1022 || distinguishes numericPairs b1022 || distinguishes (singletonReturnKey 10) b1022) = true := by
  rw [baseline1022, Bool.true_or]

def b1023 : Bucket := ([1148, 211, 490], [[6, 4, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1023 : b1023.2.all (fun w => decide (numericShortKey w = b1023.1)) = true := by decide +kernel

private theorem baseline1023 : (mixedCheck b1023 || distinguishes numericPairs b1023) = true := by
  rw [show mixedCheck b1023 = true from (numericMixedCheck_eq b1023).symm.trans (by decide +kernel : numericMixedCheck b1023 = true), Bool.true_or]

private theorem pass1023 : (mixedCheck b1023 || distinguishes numericPairs b1023 || distinguishes (singletonReturnKey 10) b1023) = true := by
  rw [baseline1023, Bool.true_or]

def chunk15 : List Bucket := [b960, b961, b962, b963, b964, b965, b966, b967, b968, b969, b970, b971, b972, b973, b974, b975, b976, b977, b978, b979, b980, b981, b982, b983, b984, b985, b986, b987, b988, b989, b990, b991, b992, b993, b994, b995, b996, b997, b998, b999, b1000, b1001, b1002, b1003, b1004, b1005, b1006, b1007, b1008, b1009, b1010, b1011, b1012, b1013, b1014, b1015, b1016, b1017, b1018, b1019, b1020, b1021, b1022, b1023]

theorem chunk15_checks : chunk15.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnKey 10) g) = true := by
  simp only [chunk15, List.all_cons, List.all_nil, Bool.true_and, pass960, pass961, pass962, pass963, pass964, pass965, pass966, pass967, pass968, pass969, pass970, pass971, pass972, pass973, pass974, pass975, pass976, pass977, pass978, pass979, pass980, pass981, pass982, pass983, pass984, pass985, pass986, pass987, pass988, pass989, pass990, pass991, pass992, pass993, pass994, pass995, pass996, pass997, pass998, pass999, pass1000, pass1001, pass1002, pass1003, pass1004, pass1005, pass1006, pass1007, pass1008, pass1009, pass1010, pass1011, pass1012, pass1013, pass1014, pass1015, pass1016, pass1017, pass1018, pass1019, pass1020, pass1021, pass1022, pass1023]

theorem chunk15_keys : chunk15.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk15, List.all_cons, List.all_nil, Bool.true_and, hs960, hs961, hs962, hs963, hs964, hs965, hs966, hs967, hs968, hs969, hs970, hs971, hs972, hs973, hs974, hs975, hs976, hs977, hs978, hs979, hs980, hs981, hs982, hs983, hs984, hs985, hs986, hs987, hs988, hs989, hs990, hs991, hs992, hs993, hs994, hs995, hs996, hs997, hs998, hs999, hs1000, hs1001, hs1002, hs1003, hs1004, hs1005, hs1006, hs1007, hs1008, hs1009, hs1010, hs1011, hs1012, hs1013, hs1014, hs1015, hs1016, hs1017, hs1018, hs1019, hs1020, hs1021, hs1022, hs1023]

end AllDiagrams.NumericCompact29
