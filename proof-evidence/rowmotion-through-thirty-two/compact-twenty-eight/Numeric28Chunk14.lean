import PeriodPrefix

namespace AllDiagrams.NumericCompact28

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b896 : Bucket := ([1005, 215, 488], [[10, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs896 : b896.2.all (fun w => decide (numericShortKey w = b896.1)) = true := by decide +kernel

private theorem pass896 : (mixedCheck b896 || distinguishes numericPairs b896) = true := by
  rw [show mixedCheck b896 = true from (numericMixedCheck_eq b896).symm.trans (by decide +kernel : numericMixedCheck b896 = true), Bool.true_or]

def b897 : Bucket := ([1006, 190, 416], [[5, 5, 5, 3, 3, 2, 2, 2, 1]])

private theorem hs897 : b897.2.all (fun w => decide (numericShortKey w = b897.1)) = true := by decide +kernel

private theorem pass897 : (mixedCheck b897 || distinguishes numericPairs b897) = true := by
  rw [show mixedCheck b897 = true from (numericMixedCheck_eq b897).symm.trans (by decide +kernel : numericMixedCheck b897 = true), Bool.true_or]

def b898 : Bucket := ([1006, 205, 478], [[7, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs898 : b898.2.all (fun w => decide (numericShortKey w = b898.1)) = true := by decide +kernel

private theorem pass898 : (mixedCheck b898 || distinguishes numericPairs b898) = true := by
  rw [show mixedCheck b898 = true from (numericMixedCheck_eq b898).symm.trans (by decide +kernel : numericMixedCheck b898 = true), Bool.true_or]

def b899 : Bucket := ([1006, 207, 473], [[7, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs899 : b899.2.all (fun w => decide (numericShortKey w = b899.1)) = true := by decide +kernel

private theorem pass899 : (mixedCheck b899 || distinguishes numericPairs b899) = true := by
  rw [show mixedCheck b899 = true from (numericMixedCheck_eq b899).symm.trans (by decide +kernel : numericMixedCheck b899 = true), Bool.true_or]

def b900 : Bucket := ([1007, 193, 416], [[6, 5, 5, 2, 2, 2, 2, 2, 2]])

private theorem hs900 : b900.2.all (fun w => decide (numericShortKey w = b900.1)) = true := by decide +kernel

private theorem pass900 : (mixedCheck b900 || distinguishes numericPairs b900) = true := by
  rw [show mixedCheck b900 = true from (numericMixedCheck_eq b900).symm.trans (by decide +kernel : numericMixedCheck b900 = true), Bool.true_or]

def b901 : Bucket := ([1008, 201, 448], [[5, 5, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs901 : b901.2.all (fun w => decide (numericShortKey w = b901.1)) = true := by decide +kernel

private theorem pass901 : (mixedCheck b901 || distinguishes numericPairs b901) = true := by
  rw [show mixedCheck b901 = true from (numericMixedCheck_eq b901).symm.trans (by decide +kernel : numericMixedCheck b901 = true), Bool.true_or]

def b902 : Bucket := ([1008, 211, 480], [[9, 8, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs902 : b902.2.all (fun w => decide (numericShortKey w = b902.1)) = true := by decide +kernel

private theorem pass902 : (mixedCheck b902 || distinguishes numericPairs b902) = true := by
  rw [show mixedCheck b902 = true from (numericMixedCheck_eq b902).symm.trans (by decide +kernel : numericMixedCheck b902 = true), Bool.true_or]

def b903 : Bucket := ([1010, 198, 465], [[6, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs903 : b903.2.all (fun w => decide (numericShortKey w = b903.1)) = true := by decide +kernel

private theorem pass903 : (mixedCheck b903 || distinguishes numericPairs b903) = true := by
  rw [show mixedCheck b903 = true from (numericMixedCheck_eq b903).symm.trans (by decide +kernel : numericMixedCheck b903 = true), Bool.true_or]

def b904 : Bucket := ([1010, 213, 488], [[8, 6, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs904 : b904.2.all (fun w => decide (numericShortKey w = b904.1)) = true := by decide +kernel

private theorem pass904 : (mixedCheck b904 || distinguishes numericPairs b904) = true := by
  rw [show mixedCheck b904 = true from (numericMixedCheck_eq b904).symm.trans (by decide +kernel : numericMixedCheck b904 = true), Bool.true_or]

def b905 : Bucket := ([1011, 197, 435], [[5, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs905 : b905.2.all (fun w => decide (numericShortKey w = b905.1)) = true := by decide +kernel

private theorem pass905 : (mixedCheck b905 || distinguishes numericPairs b905) = true := by
  rw [show mixedCheck b905 = true from (numericMixedCheck_eq b905).symm.trans (by decide +kernel : numericMixedCheck b905 = true), Bool.true_or]

def b906 : Bucket := ([1011, 203, 479], [[9, 3, 3, 3, 3, 3, 2, 1, 1], [9, 7, 6, 1, 1, 1, 1, 1, 1]])

private theorem hs906 : b906.2.all (fun w => decide (numericShortKey w = b906.1)) = true := by decide +kernel

private theorem pass906 : (mixedCheck b906 || distinguishes numericPairs b906) = true := by
  rw [show mixedCheck b906 = true from (numericMixedCheck_eq b906).symm.trans (by decide +kernel : numericMixedCheck b906 = true), Bool.true_or]

def b907 : Bucket := ([1012, 187, 421], [[7, 6, 6, 5, 1, 1, 1, 1]])

private theorem hs907 : b907.2.all (fun w => decide (numericShortKey w = b907.1)) = true := by decide +kernel

private theorem pass907 : (mixedCheck b907 || distinguishes numericPairs b907) = true := by
  rw [show mixedCheck b907 = true from (numericMixedCheck_eq b907).symm.trans (by decide +kernel : numericMixedCheck b907 = true), Bool.true_or]

def b908 : Bucket := ([1013, 212, 478], [[8, 6, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs908 : b908.2.all (fun w => decide (numericShortKey w = b908.1)) = true := by decide +kernel

private theorem pass908 : (mixedCheck b908 || distinguishes numericPairs b908) = true := by
  rw [show mixedCheck b908 = true from (numericMixedCheck_eq b908).symm.trans (by decide +kernel : numericMixedCheck b908 = true), Bool.true_or]

def b909 : Bucket := ([1014, 183, 396], [[6, 5, 5, 4, 3, 3, 2]])

private theorem hs909 : b909.2.all (fun w => decide (numericShortKey w = b909.1)) = true := by decide +kernel

private theorem pass909 : (mixedCheck b909 || distinguishes numericPairs b909) = true := by
  rw [show mixedCheck b909 = true from (numericMixedCheck_eq b909).symm.trans (by decide +kernel : numericMixedCheck b909 = true), Bool.true_or]

def b910 : Bucket := ([1014, 201, 469], [[7, 5, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs910 : b910.2.all (fun w => decide (numericShortKey w = b910.1)) = true := by decide +kernel

private theorem pass910 : (mixedCheck b910 || distinguishes numericPairs b910) = true := by
  rw [show mixedCheck b910 = true from (numericMixedCheck_eq b910).symm.trans (by decide +kernel : numericMixedCheck b910 = true), Bool.true_or]

def b911 : Bucket := ([1015, 190, 418], [[6, 5, 3, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs911 : b911.2.all (fun w => decide (numericShortKey w = b911.1)) = true := by decide +kernel

private theorem pass911 : (mixedCheck b911 || distinguishes numericPairs b911) = true := by
  rw [show mixedCheck b911 = true from (numericMixedCheck_eq b911).symm.trans (by decide +kernel : numericMixedCheck b911 = true), Bool.true_or]

def b912 : Bucket := ([1015, 205, 473], [[9, 4, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs912 : b912.2.all (fun w => decide (numericShortKey w = b912.1)) = true := by decide +kernel

private theorem pass912 : (mixedCheck b912 || distinguishes numericPairs b912) = true := by
  rw [show mixedCheck b912 = true from (numericMixedCheck_eq b912).symm.trans (by decide +kernel : numericMixedCheck b912 = true), Bool.true_or]

def b913 : Bucket := ([1016, 186, 407], [[6, 6, 4, 4, 3, 3, 2]])

private theorem hs913 : b913.2.all (fun w => decide (numericShortKey w = b913.1)) = true := by decide +kernel

private theorem pass913 : (mixedCheck b913 || distinguishes numericPairs b913) = true := by
  rw [show mixedCheck b913 = true from (numericMixedCheck_eq b913).symm.trans (by decide +kernel : numericMixedCheck b913 = true), Bool.true_or]

def b914 : Bucket := ([1016, 189, 421], [[5, 5, 4, 4, 4, 2, 1, 1, 1, 1]])

private theorem hs914 : b914.2.all (fun w => decide (numericShortKey w = b914.1)) = true := by decide +kernel

private theorem pass914 : (mixedCheck b914 || distinguishes numericPairs b914) = true := by
  rw [show mixedCheck b914 = true from (numericMixedCheck_eq b914).symm.trans (by decide +kernel : numericMixedCheck b914 = true), Bool.true_or]

def b915 : Bucket := ([1016, 206, 460], [[7, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs915 : b915.2.all (fun w => decide (numericShortKey w = b915.1)) = true := by decide +kernel

private theorem pass915 : (mixedCheck b915 || distinguishes numericPairs b915) = true := by
  rw [show mixedCheck b915 = true from (numericMixedCheck_eq b915).symm.trans (by decide +kernel : numericMixedCheck b915 = true), Bool.true_or]

def b916 : Bucket := ([1017, 202, 445], [[5, 5, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs916 : b916.2.all (fun w => decide (numericShortKey w = b916.1)) = true := by decide +kernel

private theorem pass916 : (mixedCheck b916 || distinguishes numericPairs b916) = true := by
  rw [show mixedCheck b916 = true from (numericMixedCheck_eq b916).symm.trans (by decide +kernel : numericMixedCheck b916 = true), Bool.true_or]

def b917 : Bucket := ([1017, 202, 476], [[8, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs917 : b917.2.all (fun w => decide (numericShortKey w = b917.1)) = true := by decide +kernel

private theorem pass917 : (mixedCheck b917 || distinguishes numericPairs b917) = true := by
  rw [show mixedCheck b917 = true from (numericMixedCheck_eq b917).symm.trans (by decide +kernel : numericMixedCheck b917 = true), Bool.true_or]

def b918 : Bucket := ([1018, 199, 442], [[6, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs918 : b918.2.all (fun w => decide (numericShortKey w = b918.1)) = true := by decide +kernel

private theorem pass918 : (mixedCheck b918 || distinguishes numericPairs b918) = true := by
  rw [show mixedCheck b918 = true from (numericMixedCheck_eq b918).symm.trans (by decide +kernel : numericMixedCheck b918 = true), Bool.true_or]

def b919 : Bucket := ([1018, 205, 469], [[9, 5, 2, 2, 2, 2, 2, 2, 2], [9, 9, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs919 : b919.2.all (fun w => decide (numericShortKey w = b919.1)) = true := by decide +kernel

private theorem pass919 : (mixedCheck b919 || distinguishes numericPairs b919) = true := by
  rw [show mixedCheck b919 = true from (numericMixedCheck_eq b919).symm.trans (by decide +kernel : numericMixedCheck b919 = true), Bool.true_or]

def b920 : Bucket := ([1018, 206, 468], [[8, 7, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs920 : b920.2.all (fun w => decide (numericShortKey w = b920.1)) = true := by decide +kernel

private theorem pass920 : (mixedCheck b920 || distinguishes numericPairs b920) = true := by
  rw [show mixedCheck b920 = true from (numericMixedCheck_eq b920).symm.trans (by decide +kernel : numericMixedCheck b920 = true), Bool.true_or]

def b921 : Bucket := ([1019, 202, 458], [[6, 6, 5, 4, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs921 : b921.2.all (fun w => decide (numericShortKey w = b921.1)) = true := by decide +kernel

private theorem pass921 : (mixedCheck b921 || distinguishes numericPairs b921) = true := by
  rw [show mixedCheck b921 = true from (numericMixedCheck_eq b921).symm.trans (by decide +kernel : numericMixedCheck b921 = true), Bool.true_or]

def b922 : Bucket := ([1019, 210, 480], [[7, 6, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs922 : b922.2.all (fun w => decide (numericShortKey w = b922.1)) = true := by decide +kernel

private theorem pass922 : (mixedCheck b922 || distinguishes numericPairs b922) = true := by
  rw [show mixedCheck b922 = true from (numericMixedCheck_eq b922).symm.trans (by decide +kernel : numericMixedCheck b922 = true), Bool.true_or]

def b923 : Bucket := ([1021, 187, 413], [[5, 4, 4, 3, 3, 2, 2, 2, 2, 1]])

private theorem hs923 : b923.2.all (fun w => decide (numericShortKey w = b923.1)) = true := by decide +kernel

private theorem pass923 : (mixedCheck b923 || distinguishes numericPairs b923) = true := by
  rw [show mixedCheck b923 = true from (numericMixedCheck_eq b923).symm.trans (by decide +kernel : numericMixedCheck b923 = true), Bool.true_or]

def b924 : Bucket := ([1021, 197, 437], [[5, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs924 : b924.2.all (fun w => decide (numericShortKey w = b924.1)) = true := by decide +kernel

private theorem pass924 : (mixedCheck b924 || distinguishes numericPairs b924) = true := by
  rw [show mixedCheck b924 = true from (numericMixedCheck_eq b924).symm.trans (by decide +kernel : numericMixedCheck b924 = true), Bool.true_or]

def b925 : Bucket := ([1021, 209, 486], [[8, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs925 : b925.2.all (fun w => decide (numericShortKey w = b925.1)) = true := by decide +kernel

private theorem pass925 : (mixedCheck b925 || distinguishes numericPairs b925) = true := by
  rw [show mixedCheck b925 = true from (numericMixedCheck_eq b925).symm.trans (by decide +kernel : numericMixedCheck b925 = true), Bool.true_or]

def b926 : Bucket := ([1022, 194, 436], [[6, 4, 4, 4, 4, 1, 1, 1, 1, 1, 1]])

private theorem hs926 : b926.2.all (fun w => decide (numericShortKey w = b926.1)) = true := by decide +kernel

private theorem pass926 : (mixedCheck b926 || distinguishes numericPairs b926) = true := by
  rw [show mixedCheck b926 = true from (numericMixedCheck_eq b926).symm.trans (by decide +kernel : numericMixedCheck b926 = true), Bool.true_or]

def b927 : Bucket := ([1023, 189, 427], [[6, 4, 3, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs927 : b927.2.all (fun w => decide (numericShortKey w = b927.1)) = true := by decide +kernel

private theorem pass927 : (mixedCheck b927 || distinguishes numericPairs b927) = true := by
  rw [show mixedCheck b927 = true from (numericMixedCheck_eq b927).symm.trans (by decide +kernel : numericMixedCheck b927 = true), Bool.true_or]

def b928 : Bucket := ([1023, 199, 475], [[7, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs928 : b928.2.all (fun w => decide (numericShortKey w = b928.1)) = true := by decide +kernel

private theorem pass928 : (mixedCheck b928 || distinguishes numericPairs b928) = true := by
  rw [show mixedCheck b928 = true from (numericMixedCheck_eq b928).symm.trans (by decide +kernel : numericMixedCheck b928 = true), Bool.true_or]

def b929 : Bucket := ([1023, 209, 485], [[7, 7, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs929 : b929.2.all (fun w => decide (numericShortKey w = b929.1)) = true := by decide +kernel

private theorem pass929 : (mixedCheck b929 || distinguishes numericPairs b929) = true := by
  rw [show mixedCheck b929 = true from (numericMixedCheck_eq b929).symm.trans (by decide +kernel : numericMixedCheck b929 = true), Bool.true_or]

def b930 : Bucket := ([1024, 188, 422], [[5, 4, 3, 3, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs930 : b930.2.all (fun w => decide (numericShortKey w = b930.1)) = true := by decide +kernel

private theorem pass930 : (mixedCheck b930 || distinguishes numericPairs b930) = true := by
  rw [show mixedCheck b930 = true from (numericMixedCheck_eq b930).symm.trans (by decide +kernel : numericMixedCheck b930 = true), Bool.true_or]

def b931 : Bucket := ([1024, 206, 468], [[7, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs931 : b931.2.all (fun w => decide (numericShortKey w = b931.1)) = true := by decide +kernel

private theorem pass931 : (mixedCheck b931 || distinguishes numericPairs b931) = true := by
  rw [show mixedCheck b931 = true from (numericMixedCheck_eq b931).symm.trans (by decide +kernel : numericMixedCheck b931 = true), Bool.true_or]

def b932 : Bucket := ([1025, 198, 436], [[5, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs932 : b932.2.all (fun w => decide (numericShortKey w = b932.1)) = true := by decide +kernel

private theorem pass932 : (mixedCheck b932 || distinguishes numericPairs b932) = true := by
  rw [show mixedCheck b932 = true from (numericMixedCheck_eq b932).symm.trans (by decide +kernel : numericMixedCheck b932 = true), Bool.true_or]

def b933 : Bucket := ([1025, 198, 470], [[7, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs933 : b933.2.all (fun w => decide (numericShortKey w = b933.1)) = true := by decide +kernel

private theorem pass933 : (mixedCheck b933 || distinguishes numericPairs b933) = true := by
  rw [show mixedCheck b933 = true from (numericMixedCheck_eq b933).symm.trans (by decide +kernel : numericMixedCheck b933 = true), Bool.true_or]

def b934 : Bucket := ([1025, 201, 475], [[8, 3, 3, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs934 : b934.2.all (fun w => decide (numericShortKey w = b934.1)) = true := by decide +kernel

private theorem pass934 : (mixedCheck b934 || distinguishes numericPairs b934) = true := by
  rw [show mixedCheck b934 = true from (numericMixedCheck_eq b934).symm.trans (by decide +kernel : numericMixedCheck b934 = true), Bool.true_or]

def b935 : Bucket := ([1025, 203, 478], [[8, 4, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs935 : b935.2.all (fun w => decide (numericShortKey w = b935.1)) = true := by decide +kernel

private theorem pass935 : (mixedCheck b935 || distinguishes numericPairs b935) = true := by
  rw [show mixedCheck b935 = true from (numericMixedCheck_eq b935).symm.trans (by decide +kernel : numericMixedCheck b935 = true), Bool.true_or]

def b936 : Bucket := ([1025, 204, 453], [[6, 5, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs936 : b936.2.all (fun w => decide (numericShortKey w = b936.1)) = true := by decide +kernel

private theorem pass936 : (mixedCheck b936 || distinguishes numericPairs b936) = true := by
  rw [show mixedCheck b936 = true from (numericMixedCheck_eq b936).symm.trans (by decide +kernel : numericMixedCheck b936 = true), Bool.true_or]

def b937 : Bucket := ([1025, 205, 464], [[6, 6, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs937 : b937.2.all (fun w => decide (numericShortKey w = b937.1)) = true := by decide +kernel

private theorem pass937 : (mixedCheck b937 || distinguishes numericPairs b937) = true := by
  rw [show mixedCheck b937 = true from (numericMixedCheck_eq b937).symm.trans (by decide +kernel : numericMixedCheck b937 = true), Bool.true_or]

def b938 : Bucket := ([1026, 187, 416], [[5, 4, 4, 4, 3, 3, 2, 1, 1, 1], [5, 5, 4, 3, 3, 3, 2, 2, 1]])

private theorem hs938 : b938.2.all (fun w => decide (numericShortKey w = b938.1)) = true := by decide +kernel

private theorem pass938 : (mixedCheck b938 || distinguishes numericPairs b938) = true := by
  have pass : numericMixedCheck b938 = true :=
    numericMixedCheck_of_doubleton (a := [5, 4, 4, 4, 3, 3, 2, 1, 1, 1]) (b := [5, 5, 4, 3, 3, 3, 2, 2, 1]) rfl
      ((numericEmptyRows_ne_of_return [5, 5, 4, 3, 3, 3, 2, 2, 1] [5, 4, 4, 4, 3, 3, 2, 1, 1, 1] 112 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm)
  rw [← numericMixedCheck_eq b938, pass, Bool.true_or]

def b939 : Bucket := ([1026, 193, 438], [[5, 5, 3, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs939 : b939.2.all (fun w => decide (numericShortKey w = b939.1)) = true := by decide +kernel

private theorem pass939 : (mixedCheck b939 || distinguishes numericPairs b939) = true := by
  rw [show mixedCheck b939 = true from (numericMixedCheck_eq b939).symm.trans (by decide +kernel : numericMixedCheck b939 = true), Bool.true_or]

def b940 : Bucket := ([1026, 194, 434], [[5, 4, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs940 : b940.2.all (fun w => decide (numericShortKey w = b940.1)) = true := by decide +kernel

private theorem pass940 : (mixedCheck b940 || distinguishes numericPairs b940) = true := by
  rw [show mixedCheck b940 = true from (numericMixedCheck_eq b940).symm.trans (by decide +kernel : numericMixedCheck b940 = true), Bool.true_or]

def b941 : Bucket := ([1026, 199, 457], [[5, 5, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs941 : b941.2.all (fun w => decide (numericShortKey w = b941.1)) = true := by decide +kernel

private theorem pass941 : (mixedCheck b941 || distinguishes numericPairs b941) = true := by
  rw [show mixedCheck b941 = true from (numericMixedCheck_eq b941).symm.trans (by decide +kernel : numericMixedCheck b941 = true), Bool.true_or]

def b942 : Bucket := ([1027, 180, 400], [[7, 5, 5, 5, 4, 1, 1]])

private theorem hs942 : b942.2.all (fun w => decide (numericShortKey w = b942.1)) = true := by decide +kernel

private theorem pass942 : (mixedCheck b942 || distinguishes numericPairs b942) = true := by
  rw [show mixedCheck b942 = true from (numericMixedCheck_eq b942).symm.trans (by decide +kernel : numericMixedCheck b942 = true), Bool.true_or]

def b943 : Bucket := ([1027, 188, 423], [[5, 4, 3, 3, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs943 : b943.2.all (fun w => decide (numericShortKey w = b943.1)) = true := by decide +kernel

private theorem pass943 : (mixedCheck b943 || distinguishes numericPairs b943) = true := by
  rw [show mixedCheck b943 = true from (numericMixedCheck_eq b943).symm.trans (by decide +kernel : numericMixedCheck b943 = true), Bool.true_or]

def b944 : Bucket := ([1029, 205, 495], [[8, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs944 : b944.2.all (fun w => decide (numericShortKey w = b944.1)) = true := by decide +kernel

private theorem pass944 : (mixedCheck b944 || distinguishes numericPairs b944) = true := by
  rw [show mixedCheck b944 = true from (numericMixedCheck_eq b944).symm.trans (by decide +kernel : numericMixedCheck b944 = true), Bool.true_or]

def b945 : Bucket := ([1030, 207, 475], [[7, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs945 : b945.2.all (fun w => decide (numericShortKey w = b945.1)) = true := by decide +kernel

private theorem pass945 : (mixedCheck b945 || distinguishes numericPairs b945) = true := by
  rw [show mixedCheck b945 = true from (numericMixedCheck_eq b945).symm.trans (by decide +kernel : numericMixedCheck b945 = true), Bool.true_or]

def b946 : Bucket := ([1030, 211, 490], [[7, 7, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs946 : b946.2.all (fun w => decide (numericShortKey w = b946.1)) = true := by decide +kernel

private theorem pass946 : (mixedCheck b946 || distinguishes numericPairs b946) = true := by
  rw [show mixedCheck b946 = true from (numericMixedCheck_eq b946).symm.trans (by decide +kernel : numericMixedCheck b946 = true), Bool.true_or]

def b947 : Bucket := ([1034, 205, 488], [[9, 3, 3, 3, 3, 2, 2, 2, 1], [9, 8, 5, 1, 1, 1, 1, 1, 1]])

private theorem hs947 : b947.2.all (fun w => decide (numericShortKey w = b947.1)) = true := by decide +kernel

private theorem pass947 : (mixedCheck b947 || distinguishes numericPairs b947) = true := by
  rw [show mixedCheck b947 = true from (numericMixedCheck_eq b947).symm.trans (by decide +kernel : numericMixedCheck b947 = true), Bool.true_or]

def b948 : Bucket := ([1035, 211, 505], [[8, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs948 : b948.2.all (fun w => decide (numericShortKey w = b948.1)) = true := by decide +kernel

private theorem pass948 : (mixedCheck b948 || distinguishes numericPairs b948) = true := by
  rw [show mixedCheck b948 = true from (numericMixedCheck_eq b948).symm.trans (by decide +kernel : numericMixedCheck b948 = true), Bool.true_or]

def b949 : Bucket := ([1035, 216, 510], [[9, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs949 : b949.2.all (fun w => decide (numericShortKey w = b949.1)) = true := by decide +kernel

private theorem pass949 : (mixedCheck b949 || distinguishes numericPairs b949) = true := by
  rw [show mixedCheck b949 = true from (numericMixedCheck_eq b949).symm.trans (by decide +kernel : numericMixedCheck b949 = true), Bool.true_or]

def b950 : Bucket := ([1035, 218, 503], [[11, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs950 : b950.2.all (fun w => decide (numericShortKey w = b950.1)) = true := by decide +kernel

private theorem pass950 : (mixedCheck b950 || distinguishes numericPairs b950) = true := by
  rw [show mixedCheck b950 = true from (numericMixedCheck_eq b950).symm.trans (by decide +kernel : numericMixedCheck b950 = true), Bool.true_or]

def b951 : Bucket := ([1036, 207, 500], [[9, 3, 3, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs951 : b951.2.all (fun w => decide (numericShortKey w = b951.1)) = true := by decide +kernel

private theorem pass951 : (mixedCheck b951 || distinguishes numericPairs b951) = true := by
  rw [show mixedCheck b951 = true from (numericMixedCheck_eq b951).symm.trans (by decide +kernel : numericMixedCheck b951 = true), Bool.true_or]

def b952 : Bucket := ([1037, 204, 489], [[7, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs952 : b952.2.all (fun w => decide (numericShortKey w = b952.1)) = true := by decide +kernel

private theorem pass952 : (mixedCheck b952 || distinguishes numericPairs b952) = true := by
  rw [show mixedCheck b952 = true from (numericMixedCheck_eq b952).symm.trans (by decide +kernel : numericMixedCheck b952 = true), Bool.true_or]

def b953 : Bucket := ([1037, 205, 455], [[6, 5, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs953 : b953.2.all (fun w => decide (numericShortKey w = b953.1)) = true := by decide +kernel

private theorem pass953 : (mixedCheck b953 || distinguishes numericPairs b953) = true := by
  rw [show mixedCheck b953 = true from (numericMixedCheck_eq b953).symm.trans (by decide +kernel : numericMixedCheck b953 = true), Bool.true_or]

def b954 : Bucket := ([1038, 185, 419], [[6, 4, 4, 4, 4, 3, 1, 1, 1]])

private theorem hs954 : b954.2.all (fun w => decide (numericShortKey w = b954.1)) = true := by decide +kernel

private theorem pass954 : (mixedCheck b954 || distinguishes numericPairs b954) = true := by
  rw [show mixedCheck b954 = true from (numericMixedCheck_eq b954).symm.trans (by decide +kernel : numericMixedCheck b954 = true), Bool.true_or]

def b955 : Bucket := ([1040, 190, 422], [[6, 4, 4, 4, 2, 2, 2, 2, 2]])

private theorem hs955 : b955.2.all (fun w => decide (numericShortKey w = b955.1)) = true := by decide +kernel

private theorem pass955 : (mixedCheck b955 || distinguishes numericPairs b955) = true := by
  rw [show mixedCheck b955 = true from (numericMixedCheck_eq b955).symm.trans (by decide +kernel : numericMixedCheck b955 = true), Bool.true_or]

def b956 : Bucket := ([1040, 192, 434], [[5, 4, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs956 : b956.2.all (fun w => decide (numericShortKey w = b956.1)) = true := by decide +kernel

private theorem pass956 : (mixedCheck b956 || distinguishes numericPairs b956) = true := by
  rw [show mixedCheck b956 = true from (numericMixedCheck_eq b956).symm.trans (by decide +kernel : numericMixedCheck b956 = true), Bool.true_or]

def b957 : Bucket := ([1040, 193, 433], [[5, 4, 4, 4, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs957 : b957.2.all (fun w => decide (numericShortKey w = b957.1)) = true := by decide +kernel

private theorem pass957 : (mixedCheck b957 || distinguishes numericPairs b957) = true := by
  rw [show mixedCheck b957 = true from (numericMixedCheck_eq b957).symm.trans (by decide +kernel : numericMixedCheck b957 = true), Bool.true_or]

def b958 : Bucket := ([1040, 203, 488], [[7, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs958 : b958.2.all (fun w => decide (numericShortKey w = b958.1)) = true := by decide +kernel

private theorem pass958 : (mixedCheck b958 || distinguishes numericPairs b958) = true := by
  rw [show mixedCheck b958 = true from (numericMixedCheck_eq b958).symm.trans (by decide +kernel : numericMixedCheck b958 = true), Bool.true_or]

def b959 : Bucket := ([1041, 191, 435], [[5, 4, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs959 : b959.2.all (fun w => decide (numericShortKey w = b959.1)) = true := by decide +kernel

private theorem pass959 : (mixedCheck b959 || distinguishes numericPairs b959) = true := by
  rw [show mixedCheck b959 = true from (numericMixedCheck_eq b959).symm.trans (by decide +kernel : numericMixedCheck b959 = true), Bool.true_or]

def chunk14 : List Bucket := [b896, b897, b898, b899, b900, b901, b902, b903, b904, b905, b906, b907, b908, b909, b910, b911, b912, b913, b914, b915, b916, b917, b918, b919, b920, b921, b922, b923, b924, b925, b926, b927, b928, b929, b930, b931, b932, b933, b934, b935, b936, b937, b938, b939, b940, b941, b942, b943, b944, b945, b946, b947, b948, b949, b950, b951, b952, b953, b954, b955, b956, b957, b958, b959]

theorem chunk14_checks : chunk14.all (fun g => mixedCheck g || distinguishes numericPairs g) = true := by
  simp only [chunk14, List.all_cons, List.all_nil, Bool.true_and, pass896, pass897, pass898, pass899, pass900, pass901, pass902, pass903, pass904, pass905, pass906, pass907, pass908, pass909, pass910, pass911, pass912, pass913, pass914, pass915, pass916, pass917, pass918, pass919, pass920, pass921, pass922, pass923, pass924, pass925, pass926, pass927, pass928, pass929, pass930, pass931, pass932, pass933, pass934, pass935, pass936, pass937, pass938, pass939, pass940, pass941, pass942, pass943, pass944, pass945, pass946, pass947, pass948, pass949, pass950, pass951, pass952, pass953, pass954, pass955, pass956, pass957, pass958, pass959]

theorem chunk14_keys : chunk14.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk14, List.all_cons, List.all_nil, Bool.true_and, hs896, hs897, hs898, hs899, hs900, hs901, hs902, hs903, hs904, hs905, hs906, hs907, hs908, hs909, hs910, hs911, hs912, hs913, hs914, hs915, hs916, hs917, hs918, hs919, hs920, hs921, hs922, hs923, hs924, hs925, hs926, hs927, hs928, hs929, hs930, hs931, hs932, hs933, hs934, hs935, hs936, hs937, hs938, hs939, hs940, hs941, hs942, hs943, hs944, hs945, hs946, hs947, hs948, hs949, hs950, hs951, hs952, hs953, hs954, hs955, hs956, hs957, hs958, hs959]

end AllDiagrams.NumericCompact28
