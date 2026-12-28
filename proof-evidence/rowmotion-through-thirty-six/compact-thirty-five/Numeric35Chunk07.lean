import ReturnFeature

import MemoKey

namespace AllDiagrams.NumericCompact35

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b896 : Bucket := ([1482, 276, 680], [[5, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1], [5, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs896 : b896.2.all (fun w => decide (numericShortKey w = b896.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline896 : (mixedCheck b896 || distinguishes numericPairs b896) = true := by
  have pass : numericMixedCheck b896 = true :=
    numericMixedCheck_of_doubleton (a := [5, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1]) (b := [5, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1]) rfl
      (numericEmptyRows_ne_of_return [5, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1] [5, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1] 153 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  rw [← numericMixedCheck_eq b896, pass, Bool.true_or]

private theorem pass896 : (mixedCheck b896 || distinguishes numericPairs b896 || distinguishes (singletonReturnSignature [10,15]) b896) = true := by
  rw [baseline896, Bool.true_or]

def b897 : Bucket := ([1482, 297, 697], [[5, 5, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs897 : b897.2.all (fun w => decide (numericShortKey w = b897.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline897 : (mixedCheck b897 || distinguishes numericPairs b897) = true := by
  rw [show mixedCheck b897 = true from (numericMixedCheck_eq b897).symm.trans (by decide +kernel : numericMixedCheck b897 = true), Bool.true_or]

private theorem pass897 : (mixedCheck b897 || distinguishes numericPairs b897 || distinguishes (singletonReturnSignature [10,15]) b897) = true := by
  rw [baseline897, Bool.true_or]

def b898 : Bucket := ([1483, 295, 728], [[7, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs898 : b898.2.all (fun w => decide (numericShortKey w = b898.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline898 : (mixedCheck b898 || distinguishes numericPairs b898) = true := by
  rw [show mixedCheck b898 = true from (numericMixedCheck_eq b898).symm.trans (by decide +kernel : numericMixedCheck b898 = true), Bool.true_or]

private theorem pass898 : (mixedCheck b898 || distinguishes numericPairs b898 || distinguishes (singletonReturnSignature [10,15]) b898) = true := by
  rw [baseline898, Bool.true_or]

def b899 : Bucket := ([1483, 309, 742], [[8, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs899 : b899.2.all (fun w => decide (numericShortKey w = b899.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline899 : (mixedCheck b899 || distinguishes numericPairs b899) = true := by
  rw [show mixedCheck b899 = true from (numericMixedCheck_eq b899).symm.trans (by decide +kernel : numericMixedCheck b899 = true), Bool.true_or]

private theorem pass899 : (mixedCheck b899 || distinguishes numericPairs b899 || distinguishes (singletonReturnSignature [10,15]) b899) = true := by
  rw [baseline899, Bool.true_or]

def b900 : Bucket := ([1484, 288, 673], [[5, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs900 : b900.2.all (fun w => decide (numericShortKey w = b900.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline900 : (mixedCheck b900 || distinguishes numericPairs b900) = true := by
  rw [show mixedCheck b900 = true from (numericMixedCheck_eq b900).symm.trans (by decide +kernel : numericMixedCheck b900 = true), Bool.true_or]

private theorem pass900 : (mixedCheck b900 || distinguishes numericPairs b900 || distinguishes (singletonReturnSignature [10,15]) b900) = true := by
  rw [baseline900, Bool.true_or]

def b901 : Bucket := ([1485, 252, 602], [[7, 4, 4, 4, 4, 4, 4, 4]])

private theorem hs901 : b901.2.all (fun w => decide (numericShortKey w = b901.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline901 : (mixedCheck b901 || distinguishes numericPairs b901) = true := by
  rw [show mixedCheck b901 = true from (numericMixedCheck_eq b901).symm.trans (by decide +kernel : numericMixedCheck b901 = true), Bool.true_or]

private theorem pass901 : (mixedCheck b901 || distinguishes numericPairs b901 || distinguishes (singletonReturnSignature [10,15]) b901) = true := by
  rw [baseline901, Bool.true_or]

def b902 : Bucket := ([1485, 255, 591], [[6, 6, 5, 5, 5, 5, 3]])

private theorem hs902 : b902.2.all (fun w => decide (numericShortKey w = b902.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline902 : (mixedCheck b902 || distinguishes numericPairs b902) = true := by
  rw [show mixedCheck b902 = true from (numericMixedCheck_eq b902).symm.trans (by decide +kernel : numericMixedCheck b902 = true), Bool.true_or]

private theorem pass902 : (mixedCheck b902 || distinguishes numericPairs b902 || distinguishes (singletonReturnSignature [10,15]) b902) = true := by
  rw [baseline902, Bool.true_or]

def b903 : Bucket := ([1485, 315, 749], [[8, 8, 8, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs903 : b903.2.all (fun w => decide (numericShortKey w = b903.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline903 : (mixedCheck b903 || distinguishes numericPairs b903) = true := by
  rw [show mixedCheck b903 = true from (numericMixedCheck_eq b903).symm.trans (by decide +kernel : numericMixedCheck b903 = true), Bool.true_or]

private theorem pass903 : (mixedCheck b903 || distinguishes numericPairs b903 || distinguishes (singletonReturnSignature [10,15]) b903) = true := by
  rw [baseline903, Bool.true_or]

def b904 : Bucket := ([1485, 321, 805], [[10, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs904 : b904.2.all (fun w => decide (numericShortKey w = b904.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline904 : (mixedCheck b904 || distinguishes numericPairs b904) = true := by
  rw [show mixedCheck b904 = true from (numericMixedCheck_eq b904).symm.trans (by decide +kernel : numericMixedCheck b904 = true), Bool.true_or]

private theorem pass904 : (mixedCheck b904 || distinguishes numericPairs b904 || distinguishes (singletonReturnSignature [10,15]) b904) = true := by
  rw [baseline904, Bool.true_or]

def b905 : Bucket := ([1486, 282, 696], [[4, 4, 3, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs905 : b905.2.all (fun w => decide (numericShortKey w = b905.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline905 : (mixedCheck b905 || distinguishes numericPairs b905) = true := by
  rw [show mixedCheck b905 = true from (numericMixedCheck_eq b905).symm.trans (by decide +kernel : numericMixedCheck b905 = true), Bool.true_or]

private theorem pass905 : (mixedCheck b905 || distinguishes numericPairs b905 || distinguishes (singletonReturnSignature [10,15]) b905) = true := by
  rw [baseline905, Bool.true_or]

def b906 : Bucket := ([1486, 309, 727], [[8, 6, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs906 : b906.2.all (fun w => decide (numericShortKey w = b906.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline906 : (mixedCheck b906 || distinguishes numericPairs b906) = true := by
  rw [show mixedCheck b906 = true from (numericMixedCheck_eq b906).symm.trans (by decide +kernel : numericMixedCheck b906 = true), Bool.true_or]

private theorem pass906 : (mixedCheck b906 || distinguishes numericPairs b906 || distinguishes (singletonReturnSignature [10,15]) b906) = true := by
  rw [baseline906, Bool.true_or]

def b907 : Bucket := ([1488, 257, 592], [[6, 6, 5, 5, 5, 4, 4]])

private theorem hs907 : b907.2.all (fun w => decide (numericShortKey w = b907.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline907 : (mixedCheck b907 || distinguishes numericPairs b907) = true := by
  rw [show mixedCheck b907 = true from (numericMixedCheck_eq b907).symm.trans (by decide +kernel : numericMixedCheck b907 = true), Bool.true_or]

private theorem pass907 : (mixedCheck b907 || distinguishes numericPairs b907 || distinguishes (singletonReturnSignature [10,15]) b907) = true := by
  rw [baseline907, Bool.true_or]

def b908 : Bucket := ([1488, 275, 697], [[7, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2]])

private theorem hs908 : b908.2.all (fun w => decide (numericShortKey w = b908.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline908 : (mixedCheck b908 || distinguishes numericPairs b908) = true := by
  rw [show mixedCheck b908 = true from (numericMixedCheck_eq b908).symm.trans (by decide +kernel : numericMixedCheck b908 = true), Bool.true_or]

private theorem pass908 : (mixedCheck b908 || distinguishes numericPairs b908 || distinguishes (singletonReturnSignature [10,15]) b908) = true := by
  rw [baseline908, Bool.true_or]

def b909 : Bucket := ([1489, 296, 736], [[4, 4, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs909 : b909.2.all (fun w => decide (numericShortKey w = b909.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline909 : (mixedCheck b909 || distinguishes numericPairs b909) = true := by
  rw [show mixedCheck b909 = true from (numericMixedCheck_eq b909).symm.trans (by decide +kernel : numericMixedCheck b909 = true), Bool.true_or]

private theorem pass909 : (mixedCheck b909 || distinguishes numericPairs b909 || distinguishes (singletonReturnSignature [10,15]) b909) = true := by
  rw [baseline909, Bool.true_or]

def b910 : Bucket := ([1490, 275, 695], [[7, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs910 : b910.2.all (fun w => decide (numericShortKey w = b910.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline910 : (mixedCheck b910 || distinguishes numericPairs b910) = true := by
  rw [show mixedCheck b910 = true from (numericMixedCheck_eq b910).symm.trans (by decide +kernel : numericMixedCheck b910 = true), Bool.true_or]

private theorem pass910 : (mixedCheck b910 || distinguishes numericPairs b910 || distinguishes (singletonReturnSignature [10,15]) b910) = true := by
  rw [baseline910, Bool.true_or]

def b911 : Bucket := ([1490, 320, 734], [[8, 8, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs911 : b911.2.all (fun w => decide (numericShortKey w = b911.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline911 : (mixedCheck b911 || distinguishes numericPairs b911) = true := by
  rw [show mixedCheck b911 = true from (numericMixedCheck_eq b911).symm.trans (by decide +kernel : numericMixedCheck b911 = true), Bool.true_or]

private theorem pass911 : (mixedCheck b911 || distinguishes numericPairs b911 || distinguishes (singletonReturnSignature [10,15]) b911) = true := by
  rw [baseline911, Bool.true_or]

def b912 : Bucket := ([1491, 291, 733], [[4, 4, 4, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs912 : b912.2.all (fun w => decide (numericShortKey w = b912.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline912 : (mixedCheck b912 || distinguishes numericPairs b912) = true := by
  rw [show mixedCheck b912 = true from (numericMixedCheck_eq b912).symm.trans (by decide +kernel : numericMixedCheck b912 = true), Bool.true_or]

private theorem pass912 : (mixedCheck b912 || distinguishes numericPairs b912 || distinguishes (singletonReturnSignature [10,15]) b912) = true := by
  rw [baseline912, Bool.true_or]

def b913 : Bucket := ([1491, 300, 730], [[4, 4, 4, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs913 : b913.2.all (fun w => decide (numericShortKey w = b913.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline913 : (mixedCheck b913 || distinguishes numericPairs b913) = true := by
  rw [show mixedCheck b913 = true from (numericMixedCheck_eq b913).symm.trans (by decide +kernel : numericMixedCheck b913 = true), Bool.true_or]

private theorem pass913 : (mixedCheck b913 || distinguishes numericPairs b913 || distinguishes (singletonReturnSignature [10,15]) b913) = true := by
  rw [baseline913, Bool.true_or]

def b914 : Bucket := ([1492, 288, 715], [[6, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs914 : b914.2.all (fun w => decide (numericShortKey w = b914.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline914 : (mixedCheck b914 || distinguishes numericPairs b914) = true := by
  rw [show mixedCheck b914 = true from (numericMixedCheck_eq b914).symm.trans (by decide +kernel : numericMixedCheck b914 = true), Bool.true_or]

private theorem pass914 : (mixedCheck b914 || distinguishes numericPairs b914 || distinguishes (singletonReturnSignature [10,15]) b914) = true := by
  rw [baseline914, Bool.true_or]

def b915 : Bucket := ([1492, 302, 754], [[7, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs915 : b915.2.all (fun w => decide (numericShortKey w = b915.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline915 : (mixedCheck b915 || distinguishes numericPairs b915) = true := by
  rw [show mixedCheck b915 = true from (numericMixedCheck_eq b915).symm.trans (by decide +kernel : numericMixedCheck b915 = true), Bool.true_or]

private theorem pass915 : (mixedCheck b915 || distinguishes numericPairs b915 || distinguishes (singletonReturnSignature [10,15]) b915) = true := by
  rw [baseline915, Bool.true_or]

def b916 : Bucket := ([1495, 261, 609], [[5, 5, 4, 4, 4, 4, 3, 3, 3]])

private theorem hs916 : b916.2.all (fun w => decide (numericShortKey w = b916.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline916 : (mixedCheck b916 || distinguishes numericPairs b916) = true := by
  rw [show mixedCheck b916 = true from (numericMixedCheck_eq b916).symm.trans (by decide +kernel : numericMixedCheck b916 = true), Bool.true_or]

private theorem pass916 : (mixedCheck b916 || distinguishes numericPairs b916 || distinguishes (singletonReturnSignature [10,15]) b916) = true := by
  rw [baseline916, Bool.true_or]

def b917 : Bucket := ([1495, 294, 685], [[6, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs917 : b917.2.all (fun w => decide (numericShortKey w = b917.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline917 : (mixedCheck b917 || distinguishes numericPairs b917) = true := by
  rw [show mixedCheck b917 = true from (numericMixedCheck_eq b917).symm.trans (by decide +kernel : numericMixedCheck b917 = true), Bool.true_or]

private theorem pass917 : (mixedCheck b917 || distinguishes numericPairs b917 || distinguishes (singletonReturnSignature [10,15]) b917) = true := by
  rw [baseline917, Bool.true_or]

def b918 : Bucket := ([1496, 320, 766], [[10, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs918 : b918.2.all (fun w => decide (numericShortKey w = b918.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline918 : (mixedCheck b918 || distinguishes numericPairs b918) = true := by
  rw [show mixedCheck b918 = true from (numericMixedCheck_eq b918).symm.trans (by decide +kernel : numericMixedCheck b918 = true), Bool.true_or]

private theorem pass918 : (mixedCheck b918 || distinguishes numericPairs b918 || distinguishes (singletonReturnSignature [10,15]) b918) = true := by
  rw [baseline918, Bool.true_or]

def b919 : Bucket := ([1497, 300, 717], [[8, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs919 : b919.2.all (fun w => decide (numericShortKey w = b919.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline919 : (mixedCheck b919 || distinguishes numericPairs b919) = true := by
  rw [show mixedCheck b919 = true from (numericMixedCheck_eq b919).symm.trans (by decide +kernel : numericMixedCheck b919 = true), Bool.true_or]

private theorem pass919 : (mixedCheck b919 || distinguishes numericPairs b919 || distinguishes (singletonReturnSignature [10,15]) b919) = true := by
  rw [baseline919, Bool.true_or]

def b920 : Bucket := ([1500, 281, 700], [[4, 4, 4, 4, 3, 3, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs920 : b920.2.all (fun w => decide (numericShortKey w = b920.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline920 : (mixedCheck b920 || distinguishes numericPairs b920) = true := by
  rw [show mixedCheck b920 = true from (numericMixedCheck_eq b920).symm.trans (by decide +kernel : numericMixedCheck b920 = true), Bool.true_or]

private theorem pass920 : (mixedCheck b920 || distinguishes numericPairs b920 || distinguishes (singletonReturnSignature [10,15]) b920) = true := by
  rw [baseline920, Bool.true_or]

def b921 : Bucket := ([1500, 290, 712], [[6, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs921 : b921.2.all (fun w => decide (numericShortKey w = b921.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline921 : (mixedCheck b921 || distinguishes numericPairs b921) = true := by
  rw [show mixedCheck b921 = true from (numericMixedCheck_eq b921).symm.trans (by decide +kernel : numericMixedCheck b921 = true), Bool.true_or]

private theorem pass921 : (mixedCheck b921 || distinguishes numericPairs b921 || distinguishes (singletonReturnSignature [10,15]) b921) = true := by
  rw [baseline921, Bool.true_or]

def b922 : Bucket := ([1502, 296, 774], [[7, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs922 : b922.2.all (fun w => decide (numericShortKey w = b922.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline922 : (mixedCheck b922 || distinguishes numericPairs b922) = true := by
  rw [show mixedCheck b922 = true from (numericMixedCheck_eq b922).symm.trans (by decide +kernel : numericMixedCheck b922 = true), Bool.true_or]

private theorem pass922 : (mixedCheck b922 || distinguishes numericPairs b922 || distinguishes (singletonReturnSignature [10,15]) b922) = true := by
  rw [baseline922, Bool.true_or]

def b923 : Bucket := ([1504, 260, 613], [[5, 5, 4, 4, 4, 4, 4, 3, 2]])

private theorem hs923 : b923.2.all (fun w => decide (numericShortKey w = b923.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline923 : (mixedCheck b923 || distinguishes numericPairs b923) = true := by
  rw [show mixedCheck b923 = true from (numericMixedCheck_eq b923).symm.trans (by decide +kernel : numericMixedCheck b923 = true), Bool.true_or]

private theorem pass923 : (mixedCheck b923 || distinguishes numericPairs b923 || distinguishes (singletonReturnSignature [10,15]) b923) = true := by
  rw [baseline923, Bool.true_or]

def b924 : Bucket := ([1505, 290, 692], [[5, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs924 : b924.2.all (fun w => decide (numericShortKey w = b924.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline924 : (mixedCheck b924 || distinguishes numericPairs b924) = true := by
  rw [show mixedCheck b924 = true from (numericMixedCheck_eq b924).symm.trans (by decide +kernel : numericMixedCheck b924 = true), Bool.true_or]

private theorem pass924 : (mixedCheck b924 || distinguishes numericPairs b924 || distinguishes (singletonReturnSignature [10,15]) b924) = true := by
  rw [baseline924, Bool.true_or]

def b925 : Bucket := ([1505, 293, 723], [[4, 4, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs925 : b925.2.all (fun w => decide (numericShortKey w = b925.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline925 : (mixedCheck b925 || distinguishes numericPairs b925) = true := by
  rw [show mixedCheck b925 = true from (numericMixedCheck_eq b925).symm.trans (by decide +kernel : numericMixedCheck b925 = true), Bool.true_or]

private theorem pass925 : (mixedCheck b925 || distinguishes numericPairs b925 || distinguishes (singletonReturnSignature [10,15]) b925) = true := by
  rw [baseline925, Bool.true_or]

def b926 : Bucket := ([1505, 299, 778], [[7, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs926 : b926.2.all (fun w => decide (numericShortKey w = b926.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline926 : (mixedCheck b926 || distinguishes numericPairs b926) = true := by
  rw [show mixedCheck b926 = true from (numericMixedCheck_eq b926).symm.trans (by decide +kernel : numericMixedCheck b926 = true), Bool.true_or]

private theorem pass926 : (mixedCheck b926 || distinguishes numericPairs b926 || distinguishes (singletonReturnSignature [10,15]) b926) = true := by
  rw [baseline926, Bool.true_or]

def b927 : Bucket := ([1506, 285, 685], [[5, 5, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs927 : b927.2.all (fun w => decide (numericShortKey w = b927.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline927 : (mixedCheck b927 || distinguishes numericPairs b927) = true := by
  rw [show mixedCheck b927 = true from (numericMixedCheck_eq b927).symm.trans (by decide +kernel : numericMixedCheck b927 = true), Bool.true_or]

private theorem pass927 : (mixedCheck b927 || distinguishes numericPairs b927 || distinguishes (singletonReturnSignature [10,15]) b927) = true := by
  rw [baseline927, Bool.true_or]

def b928 : Bucket := ([1509, 291, 715], [[4, 4, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs928 : b928.2.all (fun w => decide (numericShortKey w = b928.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline928 : (mixedCheck b928 || distinguishes numericPairs b928) = true := by
  rw [show mixedCheck b928 = true from (numericMixedCheck_eq b928).symm.trans (by decide +kernel : numericMixedCheck b928 = true), Bool.true_or]

private theorem pass928 : (mixedCheck b928 || distinguishes numericPairs b928 || distinguishes (singletonReturnSignature [10,15]) b928) = true := by
  rw [baseline928, Bool.true_or]

def b929 : Bucket := ([1511, 295, 745], [[4, 4, 4, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs929 : b929.2.all (fun w => decide (numericShortKey w = b929.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline929 : (mixedCheck b929 || distinguishes numericPairs b929) = true := by
  rw [show mixedCheck b929 = true from (numericMixedCheck_eq b929).symm.trans (by decide +kernel : numericMixedCheck b929 = true), Bool.true_or]

private theorem pass929 : (mixedCheck b929 || distinguishes numericPairs b929 || distinguishes (singletonReturnSignature [10,15]) b929) = true := by
  rw [baseline929, Bool.true_or]

def b930 : Bucket := ([1512, 258, 600], [[6, 6, 6, 6, 6, 3, 2]])

private theorem hs930 : b930.2.all (fun w => decide (numericShortKey w = b930.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline930 : (mixedCheck b930 || distinguishes numericPairs b930) = true := by
  rw [show mixedCheck b930 = true from (numericMixedCheck_eq b930).symm.trans (by decide +kernel : numericMixedCheck b930 = true), Bool.true_or]

private theorem pass930 : (mixedCheck b930 || distinguishes numericPairs b930 || distinguishes (singletonReturnSignature [10,15]) b930) = true := by
  rw [baseline930, Bool.true_or]

def b931 : Bucket := ([1512, 261, 614], [[5, 5, 5, 5, 5, 5, 2, 2, 1]])

private theorem hs931 : b931.2.all (fun w => decide (numericShortKey w = b931.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline931 : (mixedCheck b931 || distinguishes numericPairs b931) = true := by
  rw [show mixedCheck b931 = true from (numericMixedCheck_eq b931).symm.trans (by decide +kernel : numericMixedCheck b931 = true), Bool.true_or]

private theorem pass931 : (mixedCheck b931 || distinguishes numericPairs b931 || distinguishes (singletonReturnSignature [10,15]) b931) = true := by
  rw [baseline931, Bool.true_or]

def b932 : Bucket := ([1512, 270, 650], [[5, 5, 5, 5, 5, 5, 1, 1, 1, 1, 1]])

private theorem hs932 : b932.2.all (fun w => decide (numericShortKey w = b932.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline932 : (mixedCheck b932 || distinguishes numericPairs b932) = true := by
  rw [show mixedCheck b932 = true from (numericMixedCheck_eq b932).symm.trans (by decide +kernel : numericMixedCheck b932 = true), Bool.true_or]

private theorem pass932 : (mixedCheck b932 || distinguishes numericPairs b932 || distinguishes (singletonReturnSignature [10,15]) b932) = true := by
  rw [baseline932, Bool.true_or]

def b933 : Bucket := ([1512, 300, 700], [[5, 5, 5, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs933 : b933.2.all (fun w => decide (numericShortKey w = b933.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline933 : (mixedCheck b933 || distinguishes numericPairs b933) = true := by
  rw [show mixedCheck b933 = true from (numericMixedCheck_eq b933).symm.trans (by decide +kernel : numericMixedCheck b933 = true), Bool.true_or]

private theorem pass933 : (mixedCheck b933 || distinguishes numericPairs b933 || distinguishes (singletonReturnSignature [10,15]) b933) = true := by
  rw [baseline933, Bool.true_or]

def b934 : Bucket := ([1513, 282, 704], [[4, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs934 : b934.2.all (fun w => decide (numericShortKey w = b934.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline934 : (mixedCheck b934 || distinguishes numericPairs b934) = true := by
  rw [show mixedCheck b934 = true from (numericMixedCheck_eq b934).symm.trans (by decide +kernel : numericMixedCheck b934 = true), Bool.true_or]

private theorem pass934 : (mixedCheck b934 || distinguishes numericPairs b934 || distinguishes (singletonReturnSignature [10,15]) b934) = true := by
  rw [baseline934, Bool.true_or]

def b935 : Bucket := ([1514, 295, 681], [[5, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs935 : b935.2.all (fun w => decide (numericShortKey w = b935.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline935 : (mixedCheck b935 || distinguishes numericPairs b935) = true := by
  rw [show mixedCheck b935 = true from (numericMixedCheck_eq b935).symm.trans (by decide +kernel : numericMixedCheck b935 = true), Bool.true_or]

private theorem pass935 : (mixedCheck b935 || distinguishes numericPairs b935 || distinguishes (singletonReturnSignature [10,15]) b935) = true := by
  rw [baseline935, Bool.true_or]

def b936 : Bucket := ([1515, 283, 705], [[4, 4, 4, 4, 3, 3, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs936 : b936.2.all (fun w => decide (numericShortKey w = b936.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline936 : (mixedCheck b936 || distinguishes numericPairs b936) = true := by
  rw [show mixedCheck b936 = true from (numericMixedCheck_eq b936).symm.trans (by decide +kernel : numericMixedCheck b936 = true), Bool.true_or]

private theorem pass936 : (mixedCheck b936 || distinguishes numericPairs b936 || distinguishes (singletonReturnSignature [10,15]) b936) = true := by
  rw [baseline936, Bool.true_or]

def b937 : Bucket := ([1516, 285, 710], [[4, 4, 4, 4, 4, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs937 : b937.2.all (fun w => decide (numericShortKey w = b937.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline937 : (mixedCheck b937 || distinguishes numericPairs b937) = true := by
  rw [show mixedCheck b937 = true from (numericMixedCheck_eq b937).symm.trans (by decide +kernel : numericMixedCheck b937 = true), Bool.true_or]

private theorem pass937 : (mixedCheck b937 || distinguishes numericPairs b937 || distinguishes (singletonReturnSignature [10,15]) b937) = true := by
  rw [baseline937, Bool.true_or]

def b938 : Bucket := ([1517, 294, 732], [[4, 4, 4, 4, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs938 : b938.2.all (fun w => decide (numericShortKey w = b938.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline938 : (mixedCheck b938 || distinguishes numericPairs b938) = true := by
  rw [show mixedCheck b938 = true from (numericMixedCheck_eq b938).symm.trans (by decide +kernel : numericMixedCheck b938 = true), Bool.true_or]

private theorem pass938 : (mixedCheck b938 || distinguishes numericPairs b938 || distinguishes (singletonReturnSignature [10,15]) b938) = true := by
  rw [baseline938, Bool.true_or]

def b939 : Bucket := ([1517, 301, 673], [[6, 5, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs939 : b939.2.all (fun w => decide (numericShortKey w = b939.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline939 : (mixedCheck b939 || distinguishes numericPairs b939) = true := by
  rw [show mixedCheck b939 = true from (numericMixedCheck_eq b939).symm.trans (by decide +kernel : numericMixedCheck b939 = true), Bool.true_or]

private theorem pass939 : (mixedCheck b939 || distinguishes numericPairs b939 || distinguishes (singletonReturnSignature [10,15]) b939) = true := by
  rw [baseline939, Bool.true_or]

def b940 : Bucket := ([1518, 282, 712], [[5, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs940 : b940.2.all (fun w => decide (numericShortKey w = b940.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline940 : (mixedCheck b940 || distinguishes numericPairs b940) = true := by
  rw [show mixedCheck b940 = true from (numericMixedCheck_eq b940).symm.trans (by decide +kernel : numericMixedCheck b940 = true), Bool.true_or]

private theorem pass940 : (mixedCheck b940 || distinguishes numericPairs b940 || distinguishes (singletonReturnSignature [10,15]) b940) = true := by
  rw [baseline940, Bool.true_or]

def b941 : Bucket := ([1518, 288, 724], [[4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs941 : b941.2.all (fun w => decide (numericShortKey w = b941.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline941 : (mixedCheck b941 || distinguishes numericPairs b941) = true := by
  rw [show mixedCheck b941 = true from (numericMixedCheck_eq b941).symm.trans (by decide +kernel : numericMixedCheck b941 = true), Bool.true_or]

private theorem pass941 : (mixedCheck b941 || distinguishes numericPairs b941 || distinguishes (singletonReturnSignature [10,15]) b941) = true := by
  rw [baseline941, Bool.true_or]

def b942 : Bucket := ([1519, 279, 715], [[6, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs942 : b942.2.all (fun w => decide (numericShortKey w = b942.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline942 : (mixedCheck b942 || distinguishes numericPairs b942) = true := by
  rw [show mixedCheck b942 = true from (numericMixedCheck_eq b942).symm.trans (by decide +kernel : numericMixedCheck b942 = true), Bool.true_or]

private theorem pass942 : (mixedCheck b942 || distinguishes numericPairs b942 || distinguishes (singletonReturnSignature [10,15]) b942) = true := by
  rw [baseline942, Bool.true_or]

def b943 : Bucket := ([1519, 286, 735], [[6, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs943 : b943.2.all (fun w => decide (numericShortKey w = b943.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline943 : (mixedCheck b943 || distinguishes numericPairs b943) = true := by
  rw [show mixedCheck b943 = true from (numericMixedCheck_eq b943).symm.trans (by decide +kernel : numericMixedCheck b943 = true), Bool.true_or]

private theorem pass943 : (mixedCheck b943 || distinguishes numericPairs b943 || distinguishes (singletonReturnSignature [10,15]) b943) = true := by
  rw [baseline943, Bool.true_or]

def b944 : Bucket := ([1519, 294, 671], [[6, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs944 : b944.2.all (fun w => decide (numericShortKey w = b944.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline944 : (mixedCheck b944 || distinguishes numericPairs b944) = true := by
  rw [show mixedCheck b944 = true from (numericMixedCheck_eq b944).symm.trans (by decide +kernel : numericMixedCheck b944 = true), Bool.true_or]

private theorem pass944 : (mixedCheck b944 || distinguishes numericPairs b944 || distinguishes (singletonReturnSignature [10,15]) b944) = true := by
  rw [baseline944, Bool.true_or]

def b945 : Bucket := ([1520, 299, 785], [[7, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs945 : b945.2.all (fun w => decide (numericShortKey w = b945.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline945 : (mixedCheck b945 || distinguishes numericPairs b945) = true := by
  rw [show mixedCheck b945 = true from (numericMixedCheck_eq b945).symm.trans (by decide +kernel : numericMixedCheck b945 = true), Bool.true_or]

private theorem pass945 : (mixedCheck b945 || distinguishes numericPairs b945 || distinguishes (singletonReturnSignature [10,15]) b945) = true := by
  rw [baseline945, Bool.true_or]

def b946 : Bucket := ([1520, 316, 743], [[8, 7, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs946 : b946.2.all (fun w => decide (numericShortKey w = b946.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline946 : (mixedCheck b946 || distinguishes numericPairs b946) = true := by
  rw [show mixedCheck b946 = true from (numericMixedCheck_eq b946).symm.trans (by decide +kernel : numericMixedCheck b946 = true), Bool.true_or]

private theorem pass946 : (mixedCheck b946 || distinguishes numericPairs b946 || distinguishes (singletonReturnSignature [10,15]) b946) = true := by
  rw [baseline946, Bool.true_or]

def b947 : Bucket := ([1523, 285, 719], [[4, 4, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs947 : b947.2.all (fun w => decide (numericShortKey w = b947.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline947 : (mixedCheck b947 || distinguishes numericPairs b947) = true := by
  rw [show mixedCheck b947 = true from (numericMixedCheck_eq b947).symm.trans (by decide +kernel : numericMixedCheck b947 = true), Bool.true_or]

private theorem pass947 : (mixedCheck b947 || distinguishes numericPairs b947 || distinguishes (singletonReturnSignature [10,15]) b947) = true := by
  rw [baseline947, Bool.true_or]

def b948 : Bucket := ([1526, 270, 630], [[5, 5, 5, 5, 3, 3, 3, 3, 3]])

private theorem hs948 : b948.2.all (fun w => decide (numericShortKey w = b948.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline948 : (mixedCheck b948 || distinguishes numericPairs b948) = true := by
  rw [show mixedCheck b948 = true from (numericMixedCheck_eq b948).symm.trans (by decide +kernel : numericMixedCheck b948 = true), Bool.true_or]

private theorem pass948 : (mixedCheck b948 || distinguishes numericPairs b948 || distinguishes (singletonReturnSignature [10,15]) b948) = true := by
  rw [baseline948, Bool.true_or]

def b949 : Bucket := ([1526, 295, 740], [[4, 4, 4, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs949 : b949.2.all (fun w => decide (numericShortKey w = b949.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline949 : (mixedCheck b949 || distinguishes numericPairs b949) = true := by
  rw [show mixedCheck b949 = true from (numericMixedCheck_eq b949).symm.trans (by decide +kernel : numericMixedCheck b949 = true), Bool.true_or]

private theorem pass949 : (mixedCheck b949 || distinguishes numericPairs b949 || distinguishes (singletonReturnSignature [10,15]) b949) = true := by
  rw [baseline949, Bool.true_or]

def b950 : Bucket := ([1526, 300, 740], [[6, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs950 : b950.2.all (fun w => decide (numericShortKey w = b950.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline950 : (mixedCheck b950 || distinguishes numericPairs b950) = true := by
  rw [show mixedCheck b950 = true from (numericMixedCheck_eq b950).symm.trans (by decide +kernel : numericMixedCheck b950 = true), Bool.true_or]

private theorem pass950 : (mixedCheck b950 || distinguishes numericPairs b950 || distinguishes (singletonReturnSignature [10,15]) b950) = true := by
  rw [baseline950, Bool.true_or]

def b951 : Bucket := ([1526, 322, 794], [[11, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs951 : b951.2.all (fun w => decide (numericShortKey w = b951.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline951 : (mixedCheck b951 || distinguishes numericPairs b951) = true := by
  rw [show mixedCheck b951 = true from (numericMixedCheck_eq b951).symm.trans (by decide +kernel : numericMixedCheck b951 = true), Bool.true_or]

private theorem pass951 : (mixedCheck b951 || distinguishes numericPairs b951 || distinguishes (singletonReturnSignature [10,15]) b951) = true := by
  rw [baseline951, Bool.true_or]

def b952 : Bucket := ([1529, 288, 719], [[4, 4, 3, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs952 : b952.2.all (fun w => decide (numericShortKey w = b952.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline952 : (mixedCheck b952 || distinguishes numericPairs b952) = true := by
  rw [show mixedCheck b952 = true from (numericMixedCheck_eq b952).symm.trans (by decide +kernel : numericMixedCheck b952 = true), Bool.true_or]

private theorem pass952 : (mixedCheck b952 || distinguishes numericPairs b952 || distinguishes (singletonReturnSignature [10,15]) b952) = true := by
  rw [baseline952, Bool.true_or]

def b953 : Bucket := ([1529, 300, 691], [[5, 4, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs953 : b953.2.all (fun w => decide (numericShortKey w = b953.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline953 : (mixedCheck b953 || distinguishes numericPairs b953) = true := by
  rw [show mixedCheck b953 = true from (numericMixedCheck_eq b953).symm.trans (by decide +kernel : numericMixedCheck b953 = true), Bool.true_or]

private theorem pass953 : (mixedCheck b953 || distinguishes numericPairs b953 || distinguishes (singletonReturnSignature [10,15]) b953) = true := by
  rw [baseline953, Bool.true_or]

def b954 : Bucket := ([1530, 324, 774], [[11, 11, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs954 : b954.2.all (fun w => decide (numericShortKey w = b954.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline954 : (mixedCheck b954 || distinguishes numericPairs b954) = true := by
  rw [show mixedCheck b954 = true from (numericMixedCheck_eq b954).symm.trans (by decide +kernel : numericMixedCheck b954 = true), Bool.true_or]

private theorem pass954 : (mixedCheck b954 || distinguishes numericPairs b954 || distinguishes (singletonReturnSignature [10,15]) b954) = true := by
  rw [baseline954, Bool.true_or]

def b955 : Bucket := ([1531, 315, 775], [[12, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [12, 12, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs955 : b955.2.all (fun w => decide (numericShortKey w = b955.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline955 : (mixedCheck b955 || distinguishes numericPairs b955) = true := by
  rw [show mixedCheck b955 = true from (numericMixedCheck_eq b955).symm.trans (by decide +kernel : numericMixedCheck b955 = true), Bool.true_or]

private theorem pass955 : (mixedCheck b955 || distinguishes numericPairs b955 || distinguishes (singletonReturnSignature [10,15]) b955) = true := by
  rw [baseline955, Bool.true_or]

def b956 : Bucket := ([1532, 258, 609], [[6, 6, 6, 5, 5, 5, 2]])

private theorem hs956 : b956.2.all (fun w => decide (numericShortKey w = b956.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline956 : (mixedCheck b956 || distinguishes numericPairs b956) = true := by
  rw [show mixedCheck b956 = true from (numericMixedCheck_eq b956).symm.trans (by decide +kernel : numericMixedCheck b956 = true), Bool.true_or]

private theorem pass956 : (mixedCheck b956 || distinguishes numericPairs b956 || distinguishes (singletonReturnSignature [10,15]) b956) = true := by
  rw [baseline956, Bool.true_or]

def b957 : Bucket := ([1532, 262, 642], [[5, 5, 3, 3, 3, 3, 3, 3, 3, 3, 1]])

private theorem hs957 : b957.2.all (fun w => decide (numericShortKey w = b957.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline957 : (mixedCheck b957 || distinguishes numericPairs b957) = true := by
  rw [show mixedCheck b957 = true from (numericMixedCheck_eq b957).symm.trans (by decide +kernel : numericMixedCheck b957 = true), Bool.true_or]

private theorem pass957 : (mixedCheck b957 || distinguishes numericPairs b957 || distinguishes (singletonReturnSignature [10,15]) b957) = true := by
  rw [baseline957, Bool.true_or]

def b958 : Bucket := ([1532, 304, 721], [[6, 6, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs958 : b958.2.all (fun w => decide (numericShortKey w = b958.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline958 : (mixedCheck b958 || distinguishes numericPairs b958) = true := by
  rw [show mixedCheck b958 = true from (numericMixedCheck_eq b958).symm.trans (by decide +kernel : numericMixedCheck b958 = true), Bool.true_or]

private theorem pass958 : (mixedCheck b958 || distinguishes numericPairs b958 || distinguishes (singletonReturnSignature [10,15]) b958) = true := by
  rw [baseline958, Bool.true_or]

def b959 : Bucket := ([1533, 299, 753], [[8, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs959 : b959.2.all (fun w => decide (numericShortKey w = b959.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline959 : (mixedCheck b959 || distinguishes numericPairs b959) = true := by
  rw [show mixedCheck b959 = true from (numericMixedCheck_eq b959).symm.trans (by decide +kernel : numericMixedCheck b959 = true), Bool.true_or]

private theorem pass959 : (mixedCheck b959 || distinguishes numericPairs b959 || distinguishes (singletonReturnSignature [10,15]) b959) = true := by
  rw [baseline959, Bool.true_or]

def b960 : Bucket := ([1534, 292, 734], [[4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs960 : b960.2.all (fun w => decide (numericShortKey w = b960.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline960 : (mixedCheck b960 || distinguishes numericPairs b960) = true := by
  rw [show mixedCheck b960 = true from (numericMixedCheck_eq b960).symm.trans (by decide +kernel : numericMixedCheck b960 = true), Bool.true_or]

private theorem pass960 : (mixedCheck b960 || distinguishes numericPairs b960 || distinguishes (singletonReturnSignature [10,15]) b960) = true := by
  rw [baseline960, Bool.true_or]

def b961 : Bucket := ([1534, 304, 794], [[8, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs961 : b961.2.all (fun w => decide (numericShortKey w = b961.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline961 : (mixedCheck b961 || distinguishes numericPairs b961) = true := by
  rw [show mixedCheck b961 = true from (numericMixedCheck_eq b961).symm.trans (by decide +kernel : numericMixedCheck b961 = true), Bool.true_or]

private theorem pass961 : (mixedCheck b961 || distinguishes numericPairs b961 || distinguishes (singletonReturnSignature [10,15]) b961) = true := by
  rw [baseline961, Bool.true_or]

def b962 : Bucket := ([1535, 283, 713], [[4, 4, 4, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs962 : b962.2.all (fun w => decide (numericShortKey w = b962.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline962 : (mixedCheck b962 || distinguishes numericPairs b962) = true := by
  rw [show mixedCheck b962 = true from (numericMixedCheck_eq b962).symm.trans (by decide +kernel : numericMixedCheck b962 = true), Bool.true_or]

private theorem pass962 : (mixedCheck b962 || distinguishes numericPairs b962 || distinguishes (singletonReturnSignature [10,15]) b962) = true := by
  rw [baseline962, Bool.true_or]

def b963 : Bucket := ([1535, 287, 723], [[4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs963 : b963.2.all (fun w => decide (numericShortKey w = b963.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline963 : (mixedCheck b963 || distinguishes numericPairs b963) = true := by
  rw [show mixedCheck b963 = true from (numericMixedCheck_eq b963).symm.trans (by decide +kernel : numericMixedCheck b963 = true), Bool.true_or]

private theorem pass963 : (mixedCheck b963 || distinguishes numericPairs b963 || distinguishes (singletonReturnSignature [10,15]) b963) = true := by
  rw [baseline963, Bool.true_or]

def b964 : Bucket := ([1535, 321, 835], [[10, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs964 : b964.2.all (fun w => decide (numericShortKey w = b964.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline964 : (mixedCheck b964 || distinguishes numericPairs b964) = true := by
  rw [show mixedCheck b964 = true from (numericMixedCheck_eq b964).symm.trans (by decide +kernel : numericMixedCheck b964 = true), Bool.true_or]

private theorem pass964 : (mixedCheck b964 || distinguishes numericPairs b964 || distinguishes (singletonReturnSignature [10,15]) b964) = true := by
  rw [baseline964, Bool.true_or]

def b965 : Bucket := ([1535, 329, 778], [[10, 9, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs965 : b965.2.all (fun w => decide (numericShortKey w = b965.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline965 : (mixedCheck b965 || distinguishes numericPairs b965) = true := by
  rw [show mixedCheck b965 = true from (numericMixedCheck_eq b965).symm.trans (by decide +kernel : numericMixedCheck b965 = true), Bool.true_or]

private theorem pass965 : (mixedCheck b965 || distinguishes numericPairs b965 || distinguishes (singletonReturnSignature [10,15]) b965) = true := by
  rw [baseline965, Bool.true_or]

def b966 : Bucket := ([1536, 264, 617], [[5, 4, 4, 4, 4, 4, 4, 2, 2, 2]])

private theorem hs966 : b966.2.all (fun w => decide (numericShortKey w = b966.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline966 : (mixedCheck b966 || distinguishes numericPairs b966) = true := by
  rw [show mixedCheck b966 = true from (numericMixedCheck_eq b966).symm.trans (by decide +kernel : numericMixedCheck b966 = true), Bool.true_or]

private theorem pass966 : (mixedCheck b966 || distinguishes numericPairs b966 || distinguishes (singletonReturnSignature [10,15]) b966) = true := by
  rw [baseline966, Bool.true_or]

def b967 : Bucket := ([1537, 294, 731], [[4, 4, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs967 : b967.2.all (fun w => decide (numericShortKey w = b967.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline967 : (mixedCheck b967 || distinguishes numericPairs b967) = true := by
  rw [show mixedCheck b967 = true from (numericMixedCheck_eq b967).symm.trans (by decide +kernel : numericMixedCheck b967 = true), Bool.true_or]

private theorem pass967 : (mixedCheck b967 || distinguishes numericPairs b967 || distinguishes (singletonReturnSignature [10,15]) b967) = true := by
  rw [baseline967, Bool.true_or]

def b968 : Bucket := ([1540, 287, 726], [[4, 4, 4, 4, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs968 : b968.2.all (fun w => decide (numericShortKey w = b968.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline968 : (mixedCheck b968 || distinguishes numericPairs b968) = true := by
  rw [show mixedCheck b968 = true from (numericMixedCheck_eq b968).symm.trans (by decide +kernel : numericMixedCheck b968 = true), Bool.true_or]

private theorem pass968 : (mixedCheck b968 || distinguishes numericPairs b968 || distinguishes (singletonReturnSignature [10,15]) b968) = true := by
  rw [baseline968, Bool.true_or]

def b969 : Bucket := ([1540, 299, 750], [[4, 4, 4, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs969 : b969.2.all (fun w => decide (numericShortKey w = b969.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline969 : (mixedCheck b969 || distinguishes numericPairs b969) = true := by
  rw [show mixedCheck b969 = true from (numericMixedCheck_eq b969).symm.trans (by decide +kernel : numericMixedCheck b969 = true), Bool.true_or]

private theorem pass969 : (mixedCheck b969 || distinguishes numericPairs b969 || distinguishes (singletonReturnSignature [10,15]) b969) = true := by
  rw [baseline969, Bool.true_or]

def b970 : Bucket := ([1540, 300, 756], [[9, 9, 9, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs970 : b970.2.all (fun w => decide (numericShortKey w = b970.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline970 : (mixedCheck b970 || distinguishes numericPairs b970) = true := by
  rw [show mixedCheck b970 = true from (numericMixedCheck_eq b970).symm.trans (by decide +kernel : numericMixedCheck b970 = true), Bool.true_or]

private theorem pass970 : (mixedCheck b970 || distinguishes numericPairs b970 || distinguishes (singletonReturnSignature [10,15]) b970) = true := by
  rw [baseline970, Bool.true_or]

def b971 : Bucket := ([1540, 309, 799], [[9, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs971 : b971.2.all (fun w => decide (numericShortKey w = b971.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline971 : (mixedCheck b971 || distinguishes numericPairs b971) = true := by
  rw [show mixedCheck b971 = true from (numericMixedCheck_eq b971).symm.trans (by decide +kernel : numericMixedCheck b971 = true), Bool.true_or]

private theorem pass971 : (mixedCheck b971 || distinguishes numericPairs b971 || distinguishes (singletonReturnSignature [10,15]) b971) = true := by
  rw [baseline971, Bool.true_or]

def b972 : Bucket := ([1540, 312, 698], [[6, 6, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs972 : b972.2.all (fun w => decide (numericShortKey w = b972.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline972 : (mixedCheck b972 || distinguishes numericPairs b972) = true := by
  rw [show mixedCheck b972 = true from (numericMixedCheck_eq b972).symm.trans (by decide +kernel : numericMixedCheck b972 = true), Bool.true_or]

private theorem pass972 : (mixedCheck b972 || distinguishes numericPairs b972 || distinguishes (singletonReturnSignature [10,15]) b972) = true := by
  rw [baseline972, Bool.true_or]

def b973 : Bucket := ([1541, 287, 714], [[5, 3, 3, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs973 : b973.2.all (fun w => decide (numericShortKey w = b973.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline973 : (mixedCheck b973 || distinguishes numericPairs b973) = true := by
  rw [show mixedCheck b973 = true from (numericMixedCheck_eq b973).symm.trans (by decide +kernel : numericMixedCheck b973 = true), Bool.true_or]

private theorem pass973 : (mixedCheck b973 || distinguishes numericPairs b973 || distinguishes (singletonReturnSignature [10,15]) b973) = true := by
  rw [baseline973, Bool.true_or]

def b974 : Bucket := ([1542, 294, 722], [[5, 3, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs974 : b974.2.all (fun w => decide (numericShortKey w = b974.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline974 : (mixedCheck b974 || distinguishes numericPairs b974) = true := by
  rw [show mixedCheck b974 = true from (numericMixedCheck_eq b974).symm.trans (by decide +kernel : numericMixedCheck b974 = true), Bool.true_or]

private theorem pass974 : (mixedCheck b974 || distinguishes numericPairs b974 || distinguishes (singletonReturnSignature [10,15]) b974) = true := by
  rw [baseline974, Bool.true_or]

def b975 : Bucket := ([1543, 283, 673], [[6, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs975 : b975.2.all (fun w => decide (numericShortKey w = b975.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline975 : (mixedCheck b975 || distinguishes numericPairs b975) = true := by
  rw [show mixedCheck b975 = true from (numericMixedCheck_eq b975).symm.trans (by decide +kernel : numericMixedCheck b975 = true), Bool.true_or]

private theorem pass975 : (mixedCheck b975 || distinguishes numericPairs b975 || distinguishes (singletonReturnSignature [10,15]) b975) = true := by
  rw [baseline975, Bool.true_or]

def b976 : Bucket := ([1545, 261, 615], [[5, 4, 4, 4, 4, 4, 3, 3, 3, 1]])

private theorem hs976 : b976.2.all (fun w => decide (numericShortKey w = b976.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline976 : (mixedCheck b976 || distinguishes numericPairs b976) = true := by
  rw [show mixedCheck b976 = true from (numericMixedCheck_eq b976).symm.trans (by decide +kernel : numericMixedCheck b976 = true), Bool.true_or]

private theorem pass976 : (mixedCheck b976 || distinguishes numericPairs b976 || distinguishes (singletonReturnSignature [10,15]) b976) = true := by
  rw [baseline976, Bool.true_or]

def b977 : Bucket := ([1545, 288, 726], [[4, 4, 4, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs977 : b977.2.all (fun w => decide (numericShortKey w = b977.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline977 : (mixedCheck b977 || distinguishes numericPairs b977) = true := by
  rw [show mixedCheck b977 = true from (numericMixedCheck_eq b977).symm.trans (by decide +kernel : numericMixedCheck b977 = true), Bool.true_or]

private theorem pass977 : (mixedCheck b977 || distinguishes numericPairs b977 || distinguishes (singletonReturnSignature [10,15]) b977) = true := by
  rw [baseline977, Bool.true_or]

def b978 : Bucket := ([1545, 291, 730], [[5, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs978 : b978.2.all (fun w => decide (numericShortKey w = b978.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline978 : (mixedCheck b978 || distinguishes numericPairs b978) = true := by
  rw [show mixedCheck b978 = true from (numericMixedCheck_eq b978).symm.trans (by decide +kernel : numericMixedCheck b978 = true), Bool.true_or]

private theorem pass978 : (mixedCheck b978 || distinguishes numericPairs b978 || distinguishes (singletonReturnSignature [10,15]) b978) = true := by
  rw [baseline978, Bool.true_or]

def b979 : Bucket := ([1546, 312, 766], [[9, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs979 : b979.2.all (fun w => decide (numericShortKey w = b979.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline979 : (mixedCheck b979 || distinguishes numericPairs b979) = true := by
  rw [show mixedCheck b979 = true from (numericMixedCheck_eq b979).symm.trans (by decide +kernel : numericMixedCheck b979 = true), Bool.true_or]

private theorem pass979 : (mixedCheck b979 || distinguishes numericPairs b979 || distinguishes (singletonReturnSignature [10,15]) b979) = true := by
  rw [baseline979, Bool.true_or]

def b980 : Bucket := ([1547, 260, 615], [[5, 4, 4, 4, 4, 4, 4, 3, 2, 1]])

private theorem hs980 : b980.2.all (fun w => decide (numericShortKey w = b980.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline980 : (mixedCheck b980 || distinguishes numericPairs b980) = true := by
  rw [show mixedCheck b980 = true from (numericMixedCheck_eq b980).symm.trans (by decide +kernel : numericMixedCheck b980 = true), Bool.true_or]

private theorem pass980 : (mixedCheck b980 || distinguishes numericPairs b980 || distinguishes (singletonReturnSignature [10,15]) b980) = true := by
  rw [baseline980, Bool.true_or]

def b981 : Bucket := ([1548, 264, 618], [[6, 6, 6, 5, 4, 4, 4]])

private theorem hs981 : b981.2.all (fun w => decide (numericShortKey w = b981.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline981 : (mixedCheck b981 || distinguishes numericPairs b981) = true := by
  rw [show mixedCheck b981 = true from (numericMixedCheck_eq b981).symm.trans (by decide +kernel : numericMixedCheck b981 = true), Bool.true_or]

private theorem pass981 : (mixedCheck b981 || distinguishes numericPairs b981 || distinguishes (singletonReturnSignature [10,15]) b981) = true := by
  rw [baseline981, Bool.true_or]

def b982 : Bucket := ([1549, 283, 712], [[5, 3, 3, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs982 : b982.2.all (fun w => decide (numericShortKey w = b982.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline982 : (mixedCheck b982 || distinguishes numericPairs b982) = true := by
  rw [show mixedCheck b982 = true from (numericMixedCheck_eq b982).symm.trans (by decide +kernel : numericMixedCheck b982 = true), Bool.true_or]

private theorem pass982 : (mixedCheck b982 || distinguishes numericPairs b982 || distinguishes (singletonReturnSignature [10,15]) b982) = true := by
  rw [baseline982, Bool.true_or]

def b983 : Bucket := ([1551, 299, 747], [[4, 4, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs983 : b983.2.all (fun w => decide (numericShortKey w = b983.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline983 : (mixedCheck b983 || distinguishes numericPairs b983) = true := by
  rw [show mixedCheck b983 = true from (numericMixedCheck_eq b983).symm.trans (by decide +kernel : numericMixedCheck b983 = true), Bool.true_or]

private theorem pass983 : (mixedCheck b983 || distinguishes numericPairs b983 || distinguishes (singletonReturnSignature [10,15]) b983) = true := by
  rw [baseline983, Bool.true_or]

def b984 : Bucket := ([1551, 321, 810], [[11, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs984 : b984.2.all (fun w => decide (numericShortKey w = b984.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline984 : (mixedCheck b984 || distinguishes numericPairs b984) = true := by
  rw [show mixedCheck b984 = true from (numericMixedCheck_eq b984).symm.trans (by decide +kernel : numericMixedCheck b984 = true), Bool.true_or]

private theorem pass984 : (mixedCheck b984 || distinguishes numericPairs b984 || distinguishes (singletonReturnSignature [10,15]) b984) = true := by
  rw [baseline984, Bool.true_or]

def b985 : Bucket := ([1552, 299, 747], [[4, 4, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs985 : b985.2.all (fun w => decide (numericShortKey w = b985.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline985 : (mixedCheck b985 || distinguishes numericPairs b985) = true := by
  rw [show mixedCheck b985 = true from (numericMixedCheck_eq b985).symm.trans (by decide +kernel : numericMixedCheck b985 = true), Bool.true_or]

private theorem pass985 : (mixedCheck b985 || distinguishes numericPairs b985 || distinguishes (singletonReturnSignature [10,15]) b985) = true := by
  rw [baseline985, Bool.true_or]

def b986 : Bucket := ([1553, 297, 740], [[6, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs986 : b986.2.all (fun w => decide (numericShortKey w = b986.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline986 : (mixedCheck b986 || distinguishes numericPairs b986) = true := by
  rw [show mixedCheck b986 = true from (numericMixedCheck_eq b986).symm.trans (by decide +kernel : numericMixedCheck b986 = true), Bool.true_or]

private theorem pass986 : (mixedCheck b986 || distinguishes numericPairs b986 || distinguishes (singletonReturnSignature [10,15]) b986) = true := by
  rw [baseline986, Bool.true_or]

def b987 : Bucket := ([1555, 289, 755], [[6, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs987 : b987.2.all (fun w => decide (numericShortKey w = b987.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline987 : (mixedCheck b987 || distinguishes numericPairs b987) = true := by
  rw [show mixedCheck b987 = true from (numericMixedCheck_eq b987).symm.trans (by decide +kernel : numericMixedCheck b987 = true), Bool.true_or]

private theorem pass987 : (mixedCheck b987 || distinguishes numericPairs b987 || distinguishes (singletonReturnSignature [10,15]) b987) = true := by
  rw [baseline987, Bool.true_or]

def b988 : Bucket := ([1555, 295, 759], [[6, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs988 : b988.2.all (fun w => decide (numericShortKey w = b988.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline988 : (mixedCheck b988 || distinguishes numericPairs b988) = true := by
  rw [show mixedCheck b988 = true from (numericMixedCheck_eq b988).symm.trans (by decide +kernel : numericMixedCheck b988 = true), Bool.true_or]

private theorem pass988 : (mixedCheck b988 || distinguishes numericPairs b988 || distinguishes (singletonReturnSignature [10,15]) b988) = true := by
  rw [baseline988, Bool.true_or]

def b989 : Bucket := ([1555, 297, 743], [[4, 4, 4, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs989 : b989.2.all (fun w => decide (numericShortKey w = b989.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline989 : (mixedCheck b989 || distinguishes numericPairs b989) = true := by
  rw [show mixedCheck b989 = true from (numericMixedCheck_eq b989).symm.trans (by decide +kernel : numericMixedCheck b989 = true), Bool.true_or]

private theorem pass989 : (mixedCheck b989 || distinguishes numericPairs b989 || distinguishes (singletonReturnSignature [10,15]) b989) = true := by
  rw [baseline989, Bool.true_or]

def b990 : Bucket := ([1556, 326, 794], [[10, 7, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs990 : b990.2.all (fun w => decide (numericShortKey w = b990.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline990 : (mixedCheck b990 || distinguishes numericPairs b990) = true := by
  rw [show mixedCheck b990 = true from (numericMixedCheck_eq b990).symm.trans (by decide +kernel : numericMixedCheck b990 = true), Bool.true_or]

private theorem pass990 : (mixedCheck b990 || distinguishes numericPairs b990 || distinguishes (singletonReturnSignature [10,15]) b990) = true := by
  rw [baseline990, Bool.true_or]

def b991 : Bucket := ([1558, 267, 627], [[6, 6, 6, 6, 5, 3, 3]])

private theorem hs991 : b991.2.all (fun w => decide (numericShortKey w = b991.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline991 : (mixedCheck b991 || distinguishes numericPairs b991) = true := by
  rw [show mixedCheck b991 = true from (numericMixedCheck_eq b991).symm.trans (by decide +kernel : numericMixedCheck b991 = true), Bool.true_or]

private theorem pass991 : (mixedCheck b991 || distinguishes numericPairs b991 || distinguishes (singletonReturnSignature [10,15]) b991) = true := by
  rw [baseline991, Bool.true_or]

def b992 : Bucket := ([1559, 298, 739], [[7, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs992 : b992.2.all (fun w => decide (numericShortKey w = b992.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline992 : (mixedCheck b992 || distinguishes numericPairs b992) = true := by
  rw [show mixedCheck b992 = true from (numericMixedCheck_eq b992).symm.trans (by decide +kernel : numericMixedCheck b992 = true), Bool.true_or]

private theorem pass992 : (mixedCheck b992 || distinguishes numericPairs b992 || distinguishes (singletonReturnSignature [10,15]) b992) = true := by
  rw [baseline992, Bool.true_or]

def b993 : Bucket := ([1559, 299, 799], [[8, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs993 : b993.2.all (fun w => decide (numericShortKey w = b993.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline993 : (mixedCheck b993 || distinguishes numericPairs b993) = true := by
  rw [show mixedCheck b993 = true from (numericMixedCheck_eq b993).symm.trans (by decide +kernel : numericMixedCheck b993 = true), Bool.true_or]

private theorem pass993 : (mixedCheck b993 || distinguishes numericPairs b993 || distinguishes (singletonReturnSignature [10,15]) b993) = true := by
  rw [baseline993, Bool.true_or]

def b994 : Bucket := ([1559, 329, 810], [[12, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs994 : b994.2.all (fun w => decide (numericShortKey w = b994.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline994 : (mixedCheck b994 || distinguishes numericPairs b994) = true := by
  rw [show mixedCheck b994 = true from (numericMixedCheck_eq b994).symm.trans (by decide +kernel : numericMixedCheck b994 = true), Bool.true_or]

private theorem pass994 : (mixedCheck b994 || distinguishes numericPairs b994 || distinguishes (singletonReturnSignature [10,15]) b994) = true := by
  rw [baseline994, Bool.true_or]

def b995 : Bucket := ([1560, 250, 602], [[6, 4, 4, 4, 4, 4, 4, 4, 1]])

private theorem hs995 : b995.2.all (fun w => decide (numericShortKey w = b995.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline995 : (mixedCheck b995 || distinguishes numericPairs b995) = true := by
  rw [show mixedCheck b995 = true from (numericMixedCheck_eq b995).symm.trans (by decide +kernel : numericMixedCheck b995 = true), Bool.true_or]

private theorem pass995 : (mixedCheck b995 || distinguishes numericPairs b995 || distinguishes (singletonReturnSignature [10,15]) b995) = true := by
  rw [baseline995, Bool.true_or]

def b996 : Bucket := ([1560, 286, 696], [[5, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs996 : b996.2.all (fun w => decide (numericShortKey w = b996.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline996 : (mixedCheck b996 || distinguishes numericPairs b996) = true := by
  rw [show mixedCheck b996 = true from (numericMixedCheck_eq b996).symm.trans (by decide +kernel : numericMixedCheck b996 = true), Bool.true_or]

private theorem pass996 : (mixedCheck b996 || distinguishes numericPairs b996 || distinguishes (singletonReturnSignature [10,15]) b996) = true := by
  rw [baseline996, Bool.true_or]

def b997 : Bucket := ([1560, 302, 757], [[4, 4, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs997 : b997.2.all (fun w => decide (numericShortKey w = b997.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline997 : (mixedCheck b997 || distinguishes numericPairs b997) = true := by
  rw [show mixedCheck b997 = true from (numericMixedCheck_eq b997).symm.trans (by decide +kernel : numericMixedCheck b997 = true), Bool.true_or]

private theorem pass997 : (mixedCheck b997 || distinguishes numericPairs b997 || distinguishes (singletonReturnSignature [10,15]) b997) = true := by
  rw [baseline997, Bool.true_or]

def b998 : Bucket := ([1562, 297, 712], [[7, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs998 : b998.2.all (fun w => decide (numericShortKey w = b998.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline998 : (mixedCheck b998 || distinguishes numericPairs b998) = true := by
  rw [show mixedCheck b998 = true from (numericMixedCheck_eq b998).symm.trans (by decide +kernel : numericMixedCheck b998 = true), Bool.true_or]

private theorem pass998 : (mixedCheck b998 || distinguishes numericPairs b998 || distinguishes (singletonReturnSignature [10,15]) b998) = true := by
  rw [baseline998, Bool.true_or]

def b999 : Bucket := ([1562, 322, 812], [[11, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs999 : b999.2.all (fun w => decide (numericShortKey w = b999.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline999 : (mixedCheck b999 || distinguishes numericPairs b999) = true := by
  rw [show mixedCheck b999 = true from (numericMixedCheck_eq b999).symm.trans (by decide +kernel : numericMixedCheck b999 = true), Bool.true_or]

private theorem pass999 : (mixedCheck b999 || distinguishes numericPairs b999 || distinguishes (singletonReturnSignature [10,15]) b999) = true := by
  rw [baseline999, Bool.true_or]

def b1000 : Bucket := ([1563, 264, 625], [[6, 6, 6, 6, 5, 4, 2]])

private theorem hs1000 : b1000.2.all (fun w => decide (numericShortKey w = b1000.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1000 : (mixedCheck b1000 || distinguishes numericPairs b1000) = true := by
  rw [show mixedCheck b1000 = true from (numericMixedCheck_eq b1000).symm.trans (by decide +kernel : numericMixedCheck b1000 = true), Bool.true_or]

private theorem pass1000 : (mixedCheck b1000 || distinguishes numericPairs b1000 || distinguishes (singletonReturnSignature [10,15]) b1000) = true := by
  rw [baseline1000, Bool.true_or]

def b1001 : Bucket := ([1563, 292, 739], [[4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1001 : b1001.2.all (fun w => decide (numericShortKey w = b1001.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1001 : (mixedCheck b1001 || distinguishes numericPairs b1001) = true := by
  rw [show mixedCheck b1001 = true from (numericMixedCheck_eq b1001).symm.trans (by decide +kernel : numericMixedCheck b1001 = true), Bool.true_or]

private theorem pass1001 : (mixedCheck b1001 || distinguishes numericPairs b1001 || distinguishes (singletonReturnSignature [10,15]) b1001) = true := by
  rw [baseline1001, Bool.true_or]

def b1002 : Bucket := ([1563, 294, 733], [[5, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1002 : b1002.2.all (fun w => decide (numericShortKey w = b1002.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1002 : (mixedCheck b1002 || distinguishes numericPairs b1002) = true := by
  rw [show mixedCheck b1002 = true from (numericMixedCheck_eq b1002).symm.trans (by decide +kernel : numericMixedCheck b1002 = true), Bool.true_or]

private theorem pass1002 : (mixedCheck b1002 || distinguishes numericPairs b1002 || distinguishes (singletonReturnSignature [10,15]) b1002) = true := by
  rw [baseline1002, Bool.true_or]

def b1003 : Bucket := ([1565, 265, 632], [[5, 4, 4, 4, 4, 3, 3, 3, 3, 2]])

private theorem hs1003 : b1003.2.all (fun w => decide (numericShortKey w = b1003.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1003 : (mixedCheck b1003 || distinguishes numericPairs b1003) = true := by
  rw [show mixedCheck b1003 = true from (numericMixedCheck_eq b1003).symm.trans (by decide +kernel : numericMixedCheck b1003 = true), Bool.true_or]

private theorem pass1003 : (mixedCheck b1003 || distinguishes numericPairs b1003 || distinguishes (singletonReturnSignature [10,15]) b1003) = true := by
  rw [baseline1003, Bool.true_or]

def b1004 : Bucket := ([1566, 288, 736], [[5, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1004 : b1004.2.all (fun w => decide (numericShortKey w = b1004.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1004 : (mixedCheck b1004 || distinguishes numericPairs b1004) = true := by
  rw [show mixedCheck b1004 = true from (numericMixedCheck_eq b1004).symm.trans (by decide +kernel : numericMixedCheck b1004 = true), Bool.true_or]

private theorem pass1004 : (mixedCheck b1004 || distinguishes numericPairs b1004 || distinguishes (singletonReturnSignature [10,15]) b1004) = true := by
  rw [baseline1004, Bool.true_or]

def b1005 : Bucket := ([1566, 291, 739], [[4, 4, 4, 4, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs1005 : b1005.2.all (fun w => decide (numericShortKey w = b1005.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1005 : (mixedCheck b1005 || distinguishes numericPairs b1005) = true := by
  rw [show mixedCheck b1005 = true from (numericMixedCheck_eq b1005).symm.trans (by decide +kernel : numericMixedCheck b1005 = true), Bool.true_or]

private theorem pass1005 : (mixedCheck b1005 || distinguishes numericPairs b1005 || distinguishes (singletonReturnSignature [10,15]) b1005) = true := by
  rw [baseline1005, Bool.true_or]

def b1006 : Bucket := ([1567, 282, 719], [[5, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs1006 : b1006.2.all (fun w => decide (numericShortKey w = b1006.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1006 : (mixedCheck b1006 || distinguishes numericPairs b1006) = true := by
  rw [show mixedCheck b1006 = true from (numericMixedCheck_eq b1006).symm.trans (by decide +kernel : numericMixedCheck b1006 = true), Bool.true_or]

private theorem pass1006 : (mixedCheck b1006 || distinguishes numericPairs b1006 || distinguishes (singletonReturnSignature [10,15]) b1006) = true := by
  rw [baseline1006, Bool.true_or]

def b1007 : Bucket := ([1567, 285, 725], [[4, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs1007 : b1007.2.all (fun w => decide (numericShortKey w = b1007.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1007 : (mixedCheck b1007 || distinguishes numericPairs b1007) = true := by
  rw [show mixedCheck b1007 = true from (numericMixedCheck_eq b1007).symm.trans (by decide +kernel : numericMixedCheck b1007 = true), Bool.true_or]

private theorem pass1007 : (mixedCheck b1007 || distinguishes numericPairs b1007 || distinguishes (singletonReturnSignature [10,15]) b1007) = true := by
  rw [baseline1007, Bool.true_or]

def b1008 : Bucket := ([1567, 329, 797], [[10, 8, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1008 : b1008.2.all (fun w => decide (numericShortKey w = b1008.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1008 : (mixedCheck b1008 || distinguishes numericPairs b1008) = true := by
  rw [show mixedCheck b1008 = true from (numericMixedCheck_eq b1008).symm.trans (by decide +kernel : numericMixedCheck b1008 = true), Bool.true_or]

private theorem pass1008 : (mixedCheck b1008 || distinguishes numericPairs b1008 || distinguishes (singletonReturnSignature [10,15]) b1008) = true := by
  rw [baseline1008, Bool.true_or]

def b1009 : Bucket := ([1568, 268, 630], [[6, 6, 6, 6, 4, 4, 3]])

private theorem hs1009 : b1009.2.all (fun w => decide (numericShortKey w = b1009.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1009 : (mixedCheck b1009 || distinguishes numericPairs b1009) = true := by
  rw [show mixedCheck b1009 = true from (numericMixedCheck_eq b1009).symm.trans (by decide +kernel : numericMixedCheck b1009 = true), Bool.true_or]

private theorem pass1009 : (mixedCheck b1009 || distinguishes numericPairs b1009 || distinguishes (singletonReturnSignature [10,15]) b1009) = true := by
  rw [baseline1009, Bool.true_or]

def b1010 : Bucket := ([1570, 295, 755], [[7, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1010 : b1010.2.all (fun w => decide (numericShortKey w = b1010.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1010 : (mixedCheck b1010 || distinguishes numericPairs b1010) = true := by
  rw [show mixedCheck b1010 = true from (numericMixedCheck_eq b1010).symm.trans (by decide +kernel : numericMixedCheck b1010 = true), Bool.true_or]

private theorem pass1010 : (mixedCheck b1010 || distinguishes numericPairs b1010 || distinguishes (singletonReturnSignature [10,15]) b1010) = true := by
  rw [baseline1010, Bool.true_or]

def b1011 : Bucket := ([1572, 270, 668], [[5, 5, 3, 3, 3, 3, 3, 3, 3, 2, 2]])

private theorem hs1011 : b1011.2.all (fun w => decide (numericShortKey w = b1011.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1011 : (mixedCheck b1011 || distinguishes numericPairs b1011) = true := by
  rw [show mixedCheck b1011 = true from (numericMixedCheck_eq b1011).symm.trans (by decide +kernel : numericMixedCheck b1011 = true), Bool.true_or]

private theorem pass1011 : (mixedCheck b1011 || distinguishes numericPairs b1011 || distinguishes (singletonReturnSignature [10,15]) b1011) = true := by
  rw [baseline1011, Bool.true_or]

def b1012 : Bucket := ([1574, 304, 710], [[6, 6, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1012 : b1012.2.all (fun w => decide (numericShortKey w = b1012.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1012 : (mixedCheck b1012 || distinguishes numericPairs b1012) = true := by
  rw [show mixedCheck b1012 = true from (numericMixedCheck_eq b1012).symm.trans (by decide +kernel : numericMixedCheck b1012 = true), Bool.true_or]

private theorem pass1012 : (mixedCheck b1012 || distinguishes numericPairs b1012 || distinguishes (singletonReturnSignature [10,15]) b1012) = true := by
  rw [baseline1012, Bool.true_or]

def b1013 : Bucket := ([1575, 249, 590], [[6, 5, 4, 4, 4, 4, 4, 4]])

private theorem hs1013 : b1013.2.all (fun w => decide (numericShortKey w = b1013.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1013 : (mixedCheck b1013 || distinguishes numericPairs b1013) = true := by
  rw [show mixedCheck b1013 = true from (numericMixedCheck_eq b1013).symm.trans (by decide +kernel : numericMixedCheck b1013 = true), Bool.true_or]

private theorem pass1013 : (mixedCheck b1013 || distinguishes numericPairs b1013 || distinguishes (singletonReturnSignature [10,15]) b1013) = true := by
  rw [baseline1013, Bool.true_or]

def b1014 : Bucket := ([1575, 291, 742], [[5, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1014 : b1014.2.all (fun w => decide (numericShortKey w = b1014.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1014 : (mixedCheck b1014 || distinguishes numericPairs b1014) = true := by
  rw [show mixedCheck b1014 = true from (numericMixedCheck_eq b1014).symm.trans (by decide +kernel : numericMixedCheck b1014 = true), Bool.true_or]

private theorem pass1014 : (mixedCheck b1014 || distinguishes numericPairs b1014 || distinguishes (singletonReturnSignature [10,15]) b1014) = true := by
  rw [baseline1014, Bool.true_or]

def b1015 : Bucket := ([1575, 292, 742], [[4, 4, 4, 4, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs1015 : b1015.2.all (fun w => decide (numericShortKey w = b1015.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1015 : (mixedCheck b1015 || distinguishes numericPairs b1015) = true := by
  rw [show mixedCheck b1015 = true from (numericMixedCheck_eq b1015).symm.trans (by decide +kernel : numericMixedCheck b1015 = true), Bool.true_or]

private theorem pass1015 : (mixedCheck b1015 || distinguishes numericPairs b1015 || distinguishes (singletonReturnSignature [10,15]) b1015) = true := by
  rw [baseline1015, Bool.true_or]

def b1016 : Bucket := ([1575, 293, 751], [[4, 4, 4, 4, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs1016 : b1016.2.all (fun w => decide (numericShortKey w = b1016.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1016 : (mixedCheck b1016 || distinguishes numericPairs b1016) = true := by
  rw [show mixedCheck b1016 = true from (numericMixedCheck_eq b1016).symm.trans (by decide +kernel : numericMixedCheck b1016 = true), Bool.true_or]

private theorem pass1016 : (mixedCheck b1016 || distinguishes numericPairs b1016 || distinguishes (singletonReturnSignature [10,15]) b1016) = true := by
  rw [baseline1016, Bool.true_or]

def b1017 : Bucket := ([1575, 298, 756], [[4, 4, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1017 : b1017.2.all (fun w => decide (numericShortKey w = b1017.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1017 : (mixedCheck b1017 || distinguishes numericPairs b1017) = true := by
  rw [show mixedCheck b1017 = true from (numericMixedCheck_eq b1017).symm.trans (by decide +kernel : numericMixedCheck b1017 = true), Bool.true_or]

private theorem pass1017 : (mixedCheck b1017 || distinguishes numericPairs b1017 || distinguishes (singletonReturnSignature [10,15]) b1017) = true := by
  rw [baseline1017, Bool.true_or]

def b1018 : Bucket := ([1576, 300, 790], [[6, 6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs1018 : b1018.2.all (fun w => decide (numericShortKey w = b1018.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1018 : (mixedCheck b1018 || distinguishes numericPairs b1018) = true := by
  rw [show mixedCheck b1018 = true from (numericMixedCheck_eq b1018).symm.trans (by decide +kernel : numericMixedCheck b1018 = true), Bool.true_or]

private theorem pass1018 : (mixedCheck b1018 || distinguishes numericPairs b1018 || distinguishes (singletonReturnSignature [10,15]) b1018) = true := by
  rw [baseline1018, Bool.true_or]

def b1019 : Bucket := ([1577, 297, 727], [[7, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1019 : b1019.2.all (fun w => decide (numericShortKey w = b1019.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1019 : (mixedCheck b1019 || distinguishes numericPairs b1019) = true := by
  rw [show mixedCheck b1019 = true from (numericMixedCheck_eq b1019).symm.trans (by decide +kernel : numericMixedCheck b1019 = true), Bool.true_or]

private theorem pass1019 : (mixedCheck b1019 || distinguishes numericPairs b1019 || distinguishes (singletonReturnSignature [10,15]) b1019) = true := by
  rw [baseline1019, Bool.true_or]

def b1020 : Bucket := ([1578, 263, 635], [[5, 5, 5, 4, 4, 4, 4, 3, 1]])

private theorem hs1020 : b1020.2.all (fun w => decide (numericShortKey w = b1020.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1020 : (mixedCheck b1020 || distinguishes numericPairs b1020) = true := by
  rw [show mixedCheck b1020 = true from (numericMixedCheck_eq b1020).symm.trans (by decide +kernel : numericMixedCheck b1020 = true), Bool.true_or]

private theorem pass1020 : (mixedCheck b1020 || distinguishes numericPairs b1020 || distinguishes (singletonReturnSignature [10,15]) b1020) = true := by
  rw [baseline1020, Bool.true_or]

def b1021 : Bucket := ([1579, 313, 775], [[10, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1021 : b1021.2.all (fun w => decide (numericShortKey w = b1021.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1021 : (mixedCheck b1021 || distinguishes numericPairs b1021) = true := by
  rw [show mixedCheck b1021 = true from (numericMixedCheck_eq b1021).symm.trans (by decide +kernel : numericMixedCheck b1021 = true), Bool.true_or]

private theorem pass1021 : (mixedCheck b1021 || distinguishes numericPairs b1021 || distinguishes (singletonReturnSignature [10,15]) b1021) = true := by
  rw [baseline1021, Bool.true_or]

def b1022 : Bucket := ([1580, 296, 758], [[7, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1022 : b1022.2.all (fun w => decide (numericShortKey w = b1022.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1022 : (mixedCheck b1022 || distinguishes numericPairs b1022) = true := by
  rw [show mixedCheck b1022 = true from (numericMixedCheck_eq b1022).symm.trans (by decide +kernel : numericMixedCheck b1022 = true), Bool.true_or]

private theorem pass1022 : (mixedCheck b1022 || distinguishes numericPairs b1022 || distinguishes (singletonReturnSignature [10,15]) b1022) = true := by
  rw [baseline1022, Bool.true_or]

def b1023 : Bucket := ([1580, 330, 862], [[11, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1023 : b1023.2.all (fun w => decide (numericShortKey w = b1023.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline1023 : (mixedCheck b1023 || distinguishes numericPairs b1023) = true := by
  rw [show mixedCheck b1023 = true from (numericMixedCheck_eq b1023).symm.trans (by decide +kernel : numericMixedCheck b1023 = true), Bool.true_or]

private theorem pass1023 : (mixedCheck b1023 || distinguishes numericPairs b1023 || distinguishes (singletonReturnSignature [10,15]) b1023) = true := by
  rw [baseline1023, Bool.true_or]

def chunk07 : List Bucket := [b896, b897, b898, b899, b900, b901, b902, b903, b904, b905, b906, b907, b908, b909, b910, b911, b912, b913, b914, b915, b916, b917, b918, b919, b920, b921, b922, b923, b924, b925, b926, b927, b928, b929, b930, b931, b932, b933, b934, b935, b936, b937, b938, b939, b940, b941, b942, b943, b944, b945, b946, b947, b948, b949, b950, b951, b952, b953, b954, b955, b956, b957, b958, b959, b960, b961, b962, b963, b964, b965, b966, b967, b968, b969, b970, b971, b972, b973, b974, b975, b976, b977, b978, b979, b980, b981, b982, b983, b984, b985, b986, b987, b988, b989, b990, b991, b992, b993, b994, b995, b996, b997, b998, b999, b1000, b1001, b1002, b1003, b1004, b1005, b1006, b1007, b1008, b1009, b1010, b1011, b1012, b1013, b1014, b1015, b1016, b1017, b1018, b1019, b1020, b1021, b1022, b1023]

theorem chunk07_checks : chunk07.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnSignature [10,15]) g) = true := by
  simp only [chunk07, List.all_cons, List.all_nil, Bool.true_and, pass896, pass897, pass898, pass899, pass900, pass901, pass902, pass903, pass904, pass905, pass906, pass907, pass908, pass909, pass910, pass911, pass912, pass913, pass914, pass915, pass916, pass917, pass918, pass919, pass920, pass921, pass922, pass923, pass924, pass925, pass926, pass927, pass928, pass929, pass930, pass931, pass932, pass933, pass934, pass935, pass936, pass937, pass938, pass939, pass940, pass941, pass942, pass943, pass944, pass945, pass946, pass947, pass948, pass949, pass950, pass951, pass952, pass953, pass954, pass955, pass956, pass957, pass958, pass959, pass960, pass961, pass962, pass963, pass964, pass965, pass966, pass967, pass968, pass969, pass970, pass971, pass972, pass973, pass974, pass975, pass976, pass977, pass978, pass979, pass980, pass981, pass982, pass983, pass984, pass985, pass986, pass987, pass988, pass989, pass990, pass991, pass992, pass993, pass994, pass995, pass996, pass997, pass998, pass999, pass1000, pass1001, pass1002, pass1003, pass1004, pass1005, pass1006, pass1007, pass1008, pass1009, pass1010, pass1011, pass1012, pass1013, pass1014, pass1015, pass1016, pass1017, pass1018, pass1019, pass1020, pass1021, pass1022, pass1023]

theorem chunk07_keys : chunk07.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk07, List.all_cons, List.all_nil, Bool.true_and, hs896, hs897, hs898, hs899, hs900, hs901, hs902, hs903, hs904, hs905, hs906, hs907, hs908, hs909, hs910, hs911, hs912, hs913, hs914, hs915, hs916, hs917, hs918, hs919, hs920, hs921, hs922, hs923, hs924, hs925, hs926, hs927, hs928, hs929, hs930, hs931, hs932, hs933, hs934, hs935, hs936, hs937, hs938, hs939, hs940, hs941, hs942, hs943, hs944, hs945, hs946, hs947, hs948, hs949, hs950, hs951, hs952, hs953, hs954, hs955, hs956, hs957, hs958, hs959, hs960, hs961, hs962, hs963, hs964, hs965, hs966, hs967, hs968, hs969, hs970, hs971, hs972, hs973, hs974, hs975, hs976, hs977, hs978, hs979, hs980, hs981, hs982, hs983, hs984, hs985, hs986, hs987, hs988, hs989, hs990, hs991, hs992, hs993, hs994, hs995, hs996, hs997, hs998, hs999, hs1000, hs1001, hs1002, hs1003, hs1004, hs1005, hs1006, hs1007, hs1008, hs1009, hs1010, hs1011, hs1012, hs1013, hs1014, hs1015, hs1016, hs1017, hs1018, hs1019, hs1020, hs1021, hs1022, hs1023]

end AllDiagrams.NumericCompact35
