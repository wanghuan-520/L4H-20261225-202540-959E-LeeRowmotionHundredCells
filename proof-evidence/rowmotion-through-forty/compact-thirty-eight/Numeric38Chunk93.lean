import Area38Feature

import ListCornerPeriodComparison

import MemoKey

namespace AllDiagrams.NumericCompact38

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b11904 : Bucket := ([7449, 411, 1703], [[8, 7, 4, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs11904 : b11904.2.all (fun w => decide (numericShortKey w = b11904.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11904 : (mixedCheck b11904 || distinguishes numericPairs b11904) = true := by
  rw [show mixedCheck b11904 = true from (numericMixedCheck_eq b11904).symm.trans (by decide +kernel : numericMixedCheck b11904 = true), Bool.true_or]

private theorem pass11904 : (mixedCheck b11904 || distinguishes numericPairs b11904 || distinguishes area38Feature b11904) = true := by
  rw [baseline11904, Bool.true_or]

def b11905 : Bucket := ([7450, 415, 1728], [[8, 7, 4, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11905 : b11905.2.all (fun w => decide (numericShortKey w = b11905.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11905 : (mixedCheck b11905 || distinguishes numericPairs b11905) = true := by
  rw [show mixedCheck b11905 = true from (numericMixedCheck_eq b11905).symm.trans (by decide +kernel : numericMixedCheck b11905 = true), Bool.true_or]

private theorem pass11905 : (mixedCheck b11905 || distinguishes numericPairs b11905 || distinguishes area38Feature b11905) = true := by
  rw [baseline11905, Bool.true_or]

def b11906 : Bucket := ([7450, 428, 1822], [[10, 6, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11906 : b11906.2.all (fun w => decide (numericShortKey w = b11906.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11906 : (mixedCheck b11906 || distinguishes numericPairs b11906) = true := by
  rw [show mixedCheck b11906 = true from (numericMixedCheck_eq b11906).symm.trans (by decide +kernel : numericMixedCheck b11906 = true), Bool.true_or]

private theorem pass11906 : (mixedCheck b11906 || distinguishes numericPairs b11906 || distinguishes area38Feature b11906) = true := by
  rw [baseline11906, Bool.true_or]

def b11907 : Bucket := ([7451, 423, 1767], [[9, 7, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11907 : b11907.2.all (fun w => decide (numericShortKey w = b11907.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11907 : (mixedCheck b11907 || distinguishes numericPairs b11907) = true := by
  rw [show mixedCheck b11907 = true from (numericMixedCheck_eq b11907).symm.trans (by decide +kernel : numericMixedCheck b11907 = true), Bool.true_or]

private theorem pass11907 : (mixedCheck b11907 || distinguishes numericPairs b11907 || distinguishes area38Feature b11907) = true := by
  rw [baseline11907, Bool.true_or]

def b11908 : Bucket := ([7451, 424, 1800], [[10, 8, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11908 : b11908.2.all (fun w => decide (numericShortKey w = b11908.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11908 : (mixedCheck b11908 || distinguishes numericPairs b11908) = true := by
  rw [show mixedCheck b11908 = true from (numericMixedCheck_eq b11908).symm.trans (by decide +kernel : numericMixedCheck b11908 = true), Bool.true_or]

private theorem pass11908 : (mixedCheck b11908 || distinguishes numericPairs b11908 || distinguishes area38Feature b11908) = true := by
  rw [baseline11908, Bool.true_or]

def b11909 : Bucket := ([7452, 420, 1769], [[11, 6, 6, 3, 2, 2, 2, 2, 2, 1, 1], [11, 9, 4, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs11909 : b11909.2.all (fun w => decide (numericShortKey w = b11909.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11909 : (mixedCheck b11909 || distinguishes numericPairs b11909) = true := by
  rw [show mixedCheck b11909 = true from (numericMixedCheck_eq b11909).symm.trans (by decide +kernel : numericMixedCheck b11909 = true), Bool.true_or]

private theorem pass11909 : (mixedCheck b11909 || distinguishes numericPairs b11909 || distinguishes area38Feature b11909) = true := by
  rw [baseline11909, Bool.true_or]

def b11910 : Bucket := ([7454, 400, 1606], [[8, 7, 7, 4, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs11910 : b11910.2.all (fun w => decide (numericShortKey w = b11910.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11910 : (mixedCheck b11910 || distinguishes numericPairs b11910) = true := by
  rw [show mixedCheck b11910 = true from (numericMixedCheck_eq b11910).symm.trans (by decide +kernel : numericMixedCheck b11910 = true), Bool.true_or]

private theorem pass11910 : (mixedCheck b11910 || distinguishes numericPairs b11910 || distinguishes area38Feature b11910) = true := by
  rw [baseline11910, Bool.true_or]

def b11911 : Bucket := ([7454, 408, 1674], [[8, 6, 6, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11911 : b11911.2.all (fun w => decide (numericShortKey w = b11911.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11911 : (mixedCheck b11911 || distinguishes numericPairs b11911) = true := by
  rw [show mixedCheck b11911 = true from (numericMixedCheck_eq b11911).symm.trans (by decide +kernel : numericMixedCheck b11911 = true), Bool.true_or]

private theorem pass11911 : (mixedCheck b11911 || distinguishes numericPairs b11911 || distinguishes area38Feature b11911) = true := by
  rw [baseline11911, Bool.true_or]

def b11912 : Bucket := ([7455, 429, 1847], [[11, 6, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11912 : b11912.2.all (fun w => decide (numericShortKey w = b11912.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11912 : (mixedCheck b11912 || distinguishes numericPairs b11912) = true := by
  rw [show mixedCheck b11912 = true from (numericMixedCheck_eq b11912).symm.trans (by decide +kernel : numericMixedCheck b11912 = true), Bool.true_or]

private theorem pass11912 : (mixedCheck b11912 || distinguishes numericPairs b11912 || distinguishes area38Feature b11912) = true := by
  rw [baseline11912, Bool.true_or]

def b11913 : Bucket := ([7457, 410, 1710], [[10, 8, 6, 5, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs11913 : b11913.2.all (fun w => decide (numericShortKey w = b11913.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11913 : (mixedCheck b11913 || distinguishes numericPairs b11913) = true := by
  rw [show mixedCheck b11913 = true from (numericMixedCheck_eq b11913).symm.trans (by decide +kernel : numericMixedCheck b11913 = true), Bool.true_or]

private theorem pass11913 : (mixedCheck b11913 || distinguishes numericPairs b11913 || distinguishes area38Feature b11913) = true := by
  rw [baseline11913, Bool.true_or]

def b11914 : Bucket := ([7459, 405, 1664], [[8, 7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs11914 : b11914.2.all (fun w => decide (numericShortKey w = b11914.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11914 : (mixedCheck b11914 || distinguishes numericPairs b11914) = true := by
  rw [show mixedCheck b11914 = true from (numericMixedCheck_eq b11914).symm.trans (by decide +kernel : numericMixedCheck b11914 = true), Bool.true_or]

private theorem pass11914 : (mixedCheck b11914 || distinguishes numericPairs b11914 || distinguishes area38Feature b11914) = true := by
  rw [baseline11914, Bool.true_or]

def b11915 : Bucket := ([7460, 403, 1645], [[9, 7, 7, 4, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs11915 : b11915.2.all (fun w => decide (numericShortKey w = b11915.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11915 : (mixedCheck b11915 || distinguishes numericPairs b11915) = true := by
  rw [show mixedCheck b11915 = true from (numericMixedCheck_eq b11915).symm.trans (by decide +kernel : numericMixedCheck b11915 = true), Bool.true_or]

private theorem pass11915 : (mixedCheck b11915 || distinguishes numericPairs b11915 || distinguishes area38Feature b11915) = true := by
  rw [baseline11915, Bool.true_or]

def b11916 : Bucket := ([7460, 410, 1686], [[9, 9, 5, 4, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs11916 : b11916.2.all (fun w => decide (numericShortKey w = b11916.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11916 : (mixedCheck b11916 || distinguishes numericPairs b11916) = true := by
  rw [show mixedCheck b11916 = true from (numericMixedCheck_eq b11916).symm.trans (by decide +kernel : numericMixedCheck b11916 = true), Bool.true_or]

private theorem pass11916 : (mixedCheck b11916 || distinguishes numericPairs b11916 || distinguishes area38Feature b11916) = true := by
  rw [baseline11916, Bool.true_or]

def b11917 : Bucket := ([7460, 413, 1721], [[10, 9, 5, 5, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs11917 : b11917.2.all (fun w => decide (numericShortKey w = b11917.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11917 : (mixedCheck b11917 || distinguishes numericPairs b11917) = true := by
  rw [show mixedCheck b11917 = true from (numericMixedCheck_eq b11917).symm.trans (by decide +kernel : numericMixedCheck b11917 = true), Bool.true_or]

private theorem pass11917 : (mixedCheck b11917 || distinguishes numericPairs b11917 || distinguishes area38Feature b11917) = true := by
  rw [baseline11917, Bool.true_or]

def b11918 : Bucket := ([7463, 435, 1871], [[12, 6, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11918 : b11918.2.all (fun w => decide (numericShortKey w = b11918.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11918 : (mixedCheck b11918 || distinguishes numericPairs b11918) = true := by
  rw [show mixedCheck b11918 = true from (numericMixedCheck_eq b11918).symm.trans (by decide +kernel : numericMixedCheck b11918 = true), Bool.true_or]

private theorem pass11918 : (mixedCheck b11918 || distinguishes numericPairs b11918 || distinguishes area38Feature b11918) = true := by
  rw [baseline11918, Bool.true_or]

def b11919 : Bucket := ([7464, 411, 1702], [[9, 8, 5, 5, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs11919 : b11919.2.all (fun w => decide (numericShortKey w = b11919.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11919 : (mixedCheck b11919 || distinguishes numericPairs b11919) = true := by
  rw [show mixedCheck b11919 = true from (numericMixedCheck_eq b11919).symm.trans (by decide +kernel : numericMixedCheck b11919 = true), Bool.true_or]

private theorem pass11919 : (mixedCheck b11919 || distinguishes numericPairs b11919 || distinguishes area38Feature b11919) = true := by
  rw [baseline11919, Bool.true_or]

def b11920 : Bucket := ([7464, 422, 1762], [[9, 8, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11920 : b11920.2.all (fun w => decide (numericShortKey w = b11920.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11920 : (mixedCheck b11920 || distinguishes numericPairs b11920) = true := by
  rw [show mixedCheck b11920 = true from (numericMixedCheck_eq b11920).symm.trans (by decide +kernel : numericMixedCheck b11920 = true), Bool.true_or]

private theorem pass11920 : (mixedCheck b11920 || distinguishes numericPairs b11920 || distinguishes area38Feature b11920) = true := by
  rw [baseline11920, Bool.true_or]

def b11921 : Bucket := ([7465, 421, 1780], [[10, 7, 6, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11921 : b11921.2.all (fun w => decide (numericShortKey w = b11921.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11921 : (mixedCheck b11921 || distinguishes numericPairs b11921) = true := by
  rw [show mixedCheck b11921 = true from (numericMixedCheck_eq b11921).symm.trans (by decide +kernel : numericMixedCheck b11921 = true), Bool.true_or]

private theorem pass11921 : (mixedCheck b11921 || distinguishes numericPairs b11921 || distinguishes area38Feature b11921) = true := by
  rw [baseline11921, Bool.true_or]

def b11922 : Bucket := ([7465, 430, 1850], [[11, 5, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11922 : b11922.2.all (fun w => decide (numericShortKey w = b11922.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11922 : (mixedCheck b11922 || distinguishes numericPairs b11922) = true := by
  rw [show mixedCheck b11922 = true from (numericMixedCheck_eq b11922).symm.trans (by decide +kernel : numericMixedCheck b11922 = true), Bool.true_or]

private theorem pass11922 : (mixedCheck b11922 || distinguishes numericPairs b11922 || distinguishes area38Feature b11922) = true := by
  rw [baseline11922, Bool.true_or]

def b11923 : Bucket := ([7466, 411, 1688], [[9, 8, 4, 3, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs11923 : b11923.2.all (fun w => decide (numericShortKey w = b11923.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11923 : (mixedCheck b11923 || distinguishes numericPairs b11923) = true := by
  rw [show mixedCheck b11923 = true from (numericMixedCheck_eq b11923).symm.trans (by decide +kernel : numericMixedCheck b11923 = true), Bool.true_or]

private theorem pass11923 : (mixedCheck b11923 || distinguishes numericPairs b11923 || distinguishes area38Feature b11923) = true := by
  rw [baseline11923, Bool.true_or]

def b11924 : Bucket := ([7466, 413, 1734], [[10, 6, 6, 5, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs11924 : b11924.2.all (fun w => decide (numericShortKey w = b11924.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11924 : (mixedCheck b11924 || distinguishes numericPairs b11924) = true := by
  rw [show mixedCheck b11924 = true from (numericMixedCheck_eq b11924).symm.trans (by decide +kernel : numericMixedCheck b11924 = true), Bool.true_or]

private theorem pass11924 : (mixedCheck b11924 || distinguishes numericPairs b11924 || distinguishes area38Feature b11924) = true := by
  rw [baseline11924, Bool.true_or]

def b11925 : Bucket := ([7466, 418, 1744], [[10, 7, 4, 3, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs11925 : b11925.2.all (fun w => decide (numericShortKey w = b11925.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11925 : (mixedCheck b11925 || distinguishes numericPairs b11925) = true := by
  rw [show mixedCheck b11925 = true from (numericMixedCheck_eq b11925).symm.trans (by decide +kernel : numericMixedCheck b11925 = true), Bool.true_or]

private theorem pass11925 : (mixedCheck b11925 || distinguishes numericPairs b11925 || distinguishes area38Feature b11925) = true := by
  rw [baseline11925, Bool.true_or]

def b11926 : Bucket := ([7467, 405, 1648], [[8, 8, 5, 5, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs11926 : b11926.2.all (fun w => decide (numericShortKey w = b11926.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11926 : (mixedCheck b11926 || distinguishes numericPairs b11926) = true := by
  rw [show mixedCheck b11926 = true from (numericMixedCheck_eq b11926).symm.trans (by decide +kernel : numericMixedCheck b11926 = true), Bool.true_or]

private theorem pass11926 : (mixedCheck b11926 || distinguishes numericPairs b11926 || distinguishes area38Feature b11926) = true := by
  rw [baseline11926, Bool.true_or]

def b11927 : Bucket := ([7470, 397, 1588], [[9, 7, 5, 4, 4, 3, 2, 2, 2], [9, 9, 6, 5, 3, 2, 2, 1, 1]])

private theorem hs11927 : b11927.2.all (fun w => decide (numericShortKey w = b11927.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11927 : (mixedCheck b11927 || distinguishes numericPairs b11927) = true := by
  rw [show mixedCheck b11927 = true from (numericMixedCheck_eq b11927).symm.trans (by decide +kernel : numericMixedCheck b11927 = true), Bool.true_or]

private theorem pass11927 : (mixedCheck b11927 || distinguishes numericPairs b11927 || distinguishes area38Feature b11927) = true := by
  rw [baseline11927, Bool.true_or]

def b11928 : Bucket := ([7470, 409, 1684], [[9, 8, 5, 3, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs11928 : b11928.2.all (fun w => decide (numericShortKey w = b11928.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11928 : (mixedCheck b11928 || distinguishes numericPairs b11928) = true := by
  rw [show mixedCheck b11928 = true from (numericMixedCheck_eq b11928).symm.trans (by decide +kernel : numericMixedCheck b11928 = true), Bool.true_or]

private theorem pass11928 : (mixedCheck b11928 || distinguishes numericPairs b11928 || distinguishes area38Feature b11928) = true := by
  rw [baseline11928, Bool.true_or]

def b11929 : Bucket := ([7470, 413, 1738], [[9, 5, 5, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs11929 : b11929.2.all (fun w => decide (numericShortKey w = b11929.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11929 : (mixedCheck b11929 || distinguishes numericPairs b11929) = true := by
  rw [show mixedCheck b11929 = true from (numericMixedCheck_eq b11929).symm.trans (by decide +kernel : numericMixedCheck b11929 = true), Bool.true_or]

private theorem pass11929 : (mixedCheck b11929 || distinguishes numericPairs b11929 || distinguishes area38Feature b11929) = true := by
  rw [baseline11929, Bool.true_or]

def b11930 : Bucket := ([7470, 418, 1750], [[10, 8, 4, 4, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs11930 : b11930.2.all (fun w => decide (numericShortKey w = b11930.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11930 : (mixedCheck b11930 || distinguishes numericPairs b11930) = true := by
  rw [show mixedCheck b11930 = true from (numericMixedCheck_eq b11930).symm.trans (by decide +kernel : numericMixedCheck b11930 = true), Bool.true_or]

private theorem pass11930 : (mixedCheck b11930 || distinguishes numericPairs b11930 || distinguishes area38Feature b11930) = true := by
  rw [baseline11930, Bool.true_or]

def b11931 : Bucket := ([7472, 402, 1630], [[7, 6, 5, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs11931 : b11931.2.all (fun w => decide (numericShortKey w = b11931.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11931 : (mixedCheck b11931 || distinguishes numericPairs b11931) = true := by
  rw [show mixedCheck b11931 = true from (numericMixedCheck_eq b11931).symm.trans (by decide +kernel : numericMixedCheck b11931 = true), Bool.true_or]

private theorem pass11931 : (mixedCheck b11931 || distinguishes numericPairs b11931 || distinguishes area38Feature b11931) = true := by
  rw [baseline11931, Bool.true_or]

def b11932 : Bucket := ([7472, 410, 1704], [[8, 5, 5, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11932 : b11932.2.all (fun w => decide (numericShortKey w = b11932.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11932 : (mixedCheck b11932 || distinguishes numericPairs b11932) = true := by
  rw [show mixedCheck b11932 = true from (numericMixedCheck_eq b11932).symm.trans (by decide +kernel : numericMixedCheck b11932 = true), Bool.true_or]

private theorem pass11932 : (mixedCheck b11932 || distinguishes numericPairs b11932 || distinguishes area38Feature b11932) = true := by
  rw [baseline11932, Bool.true_or]

def b11933 : Bucket := ([7473, 406, 1662], [[8, 6, 5, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11933 : b11933.2.all (fun w => decide (numericShortKey w = b11933.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11933 : (mixedCheck b11933 || distinguishes numericPairs b11933) = true := by
  rw [show mixedCheck b11933 = true from (numericMixedCheck_eq b11933).symm.trans (by decide +kernel : numericMixedCheck b11933 = true), Bool.true_or]

private theorem pass11933 : (mixedCheck b11933 || distinguishes numericPairs b11933 || distinguishes area38Feature b11933) = true := by
  rw [baseline11933, Bool.true_or]

def b11934 : Bucket := ([7474, 413, 1725], [[9, 6, 5, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11934 : b11934.2.all (fun w => decide (numericShortKey w = b11934.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11934 : (mixedCheck b11934 || distinguishes numericPairs b11934) = true := by
  rw [show mixedCheck b11934 = true from (numericMixedCheck_eq b11934).symm.trans (by decide +kernel : numericMixedCheck b11934 = true), Bool.true_or]

private theorem pass11934 : (mixedCheck b11934 || distinguishes numericPairs b11934 || distinguishes area38Feature b11934) = true := by
  rw [baseline11934, Bool.true_or]

def b11935 : Bucket := ([7475, 407, 1677], [[9, 7, 6, 3, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs11935 : b11935.2.all (fun w => decide (numericShortKey w = b11935.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11935 : (mixedCheck b11935 || distinguishes numericPairs b11935) = true := by
  rw [show mixedCheck b11935 = true from (numericMixedCheck_eq b11935).symm.trans (by decide +kernel : numericMixedCheck b11935 = true), Bool.true_or]

private theorem pass11935 : (mixedCheck b11935 || distinguishes numericPairs b11935 || distinguishes area38Feature b11935) = true := by
  rw [baseline11935, Bool.true_or]

def b11936 : Bucket := ([7475, 417, 1734], [[9, 9, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs11936 : b11936.2.all (fun w => decide (numericShortKey w = b11936.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11936 : (mixedCheck b11936 || distinguishes numericPairs b11936) = true := by
  rw [show mixedCheck b11936 = true from (numericMixedCheck_eq b11936).symm.trans (by decide +kernel : numericMixedCheck b11936 = true), Bool.true_or]

private theorem pass11936 : (mixedCheck b11936 || distinguishes numericPairs b11936 || distinguishes area38Feature b11936) = true := by
  rw [baseline11936, Bool.true_or]

def b11937 : Bucket := ([7475, 425, 1815], [[10, 5, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11937 : b11937.2.all (fun w => decide (numericShortKey w = b11937.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11937 : (mixedCheck b11937 || distinguishes numericPairs b11937) = true := by
  rw [show mixedCheck b11937 = true from (numericMixedCheck_eq b11937).symm.trans (by decide +kernel : numericMixedCheck b11937 = true), Bool.true_or]

private theorem pass11937 : (mixedCheck b11937 || distinguishes numericPairs b11937 || distinguishes area38Feature b11937) = true := by
  rw [baseline11937, Bool.true_or]

def b11938 : Bucket := ([7476, 420, 1789], [[11, 5, 4, 4, 4, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs11938 : b11938.2.all (fun w => decide (numericShortKey w = b11938.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11938 : (mixedCheck b11938 || distinguishes numericPairs b11938) = true := by
  rw [show mixedCheck b11938 = true from (numericMixedCheck_eq b11938).symm.trans (by decide +kernel : numericMixedCheck b11938 = true), Bool.true_or]

private theorem pass11938 : (mixedCheck b11938 || distinguishes numericPairs b11938 || distinguishes area38Feature b11938) = true := by
  rw [baseline11938, Bool.true_or]

def b11939 : Bucket := ([7480, 401, 1626], [[9, 9, 6, 5, 3, 2, 1, 1, 1, 1]])

private theorem hs11939 : b11939.2.all (fun w => decide (numericShortKey w = b11939.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11939 : (mixedCheck b11939 || distinguishes numericPairs b11939) = true := by
  rw [show mixedCheck b11939 = true from (numericMixedCheck_eq b11939).symm.trans (by decide +kernel : numericMixedCheck b11939 = true), Bool.true_or]

private theorem pass11939 : (mixedCheck b11939 || distinguishes numericPairs b11939 || distinguishes area38Feature b11939) = true := by
  rw [baseline11939, Bool.true_or]

def b11940 : Bucket := ([7480, 412, 1697], [[9, 9, 5, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs11940 : b11940.2.all (fun w => decide (numericShortKey w = b11940.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11940 : (mixedCheck b11940 || distinguishes numericPairs b11940) = true := by
  rw [show mixedCheck b11940 = true from (numericMixedCheck_eq b11940).symm.trans (by decide +kernel : numericMixedCheck b11940 = true), Bool.true_or]

private theorem pass11940 : (mixedCheck b11940 || distinguishes numericPairs b11940 || distinguishes area38Feature b11940) = true := by
  rw [baseline11940, Bool.true_or]

def b11941 : Bucket := ([7480, 428, 1836], [[11, 8, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11941 : b11941.2.all (fun w => decide (numericShortKey w = b11941.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11941 : (mixedCheck b11941 || distinguishes numericPairs b11941) = true := by
  rw [show mixedCheck b11941 = true from (numericMixedCheck_eq b11941).symm.trans (by decide +kernel : numericMixedCheck b11941 = true), Bool.true_or]

private theorem pass11941 : (mixedCheck b11941 || distinguishes numericPairs b11941 || distinguishes area38Feature b11941) = true := by
  rw [baseline11941, Bool.true_or]

def b11942 : Bucket := ([7481, 420, 1766], [[9, 6, 6, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11942 : b11942.2.all (fun w => decide (numericShortKey w = b11942.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11942 : (mixedCheck b11942 || distinguishes numericPairs b11942) = true := by
  rw [show mixedCheck b11942 = true from (numericMixedCheck_eq b11942).symm.trans (by decide +kernel : numericMixedCheck b11942 = true), Bool.true_or]

private theorem pass11942 : (mixedCheck b11942 || distinguishes numericPairs b11942 || distinguishes area38Feature b11942) = true := by
  rw [baseline11942, Bool.true_or]

def b11943 : Bucket := ([7482, 414, 1741], [[11, 5, 4, 4, 4, 3, 2, 2, 1, 1, 1], [11, 8, 6, 5, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11943 : b11943.2.all (fun w => decide (numericShortKey w = b11943.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11943 : (mixedCheck b11943 || distinguishes numericPairs b11943) = true := by
  rw [show mixedCheck b11943 = true from (numericMixedCheck_eq b11943).symm.trans (by decide +kernel : numericMixedCheck b11943 = true), Bool.true_or]

private theorem pass11943 : (mixedCheck b11943 || distinguishes numericPairs b11943 || distinguishes area38Feature b11943) = true := by
  rw [baseline11943, Bool.true_or]

def b11944 : Bucket := ([7482, 417, 1768], [[11, 5, 5, 5, 3, 2, 2, 2, 1, 1, 1], [11, 8, 5, 4, 4, 1, 1, 1, 1, 1, 1]])

private theorem hs11944 : b11944.2.all (fun w => decide (numericShortKey w = b11944.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11944 : (mixedCheck b11944 || distinguishes numericPairs b11944) = true := by
  rw [show mixedCheck b11944 = true from (numericMixedCheck_eq b11944).symm.trans (by decide +kernel : numericMixedCheck b11944 = true), Bool.true_or]

private theorem pass11944 : (mixedCheck b11944 || distinguishes numericPairs b11944 || distinguishes area38Feature b11944) = true := by
  rw [baseline11944, Bool.true_or]

def b11945 : Bucket := ([7485, 419, 1774], [[9, 5, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11945 : b11945.2.all (fun w => decide (numericShortKey w = b11945.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11945 : (mixedCheck b11945 || distinguishes numericPairs b11945) = true := by
  rw [show mixedCheck b11945 = true from (numericMixedCheck_eq b11945).symm.trans (by decide +kernel : numericMixedCheck b11945 = true), Bool.true_or]

private theorem pass11945 : (mixedCheck b11945 || distinguishes numericPairs b11945 || distinguishes area38Feature b11945) = true := by
  rw [baseline11945, Bool.true_or]

def b11946 : Bucket := ([7486, 426, 1820], [[10, 7, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11946 : b11946.2.all (fun w => decide (numericShortKey w = b11946.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11946 : (mixedCheck b11946 || distinguishes numericPairs b11946) = true := by
  rw [show mixedCheck b11946 = true from (numericMixedCheck_eq b11946).symm.trans (by decide +kernel : numericMixedCheck b11946 = true), Bool.true_or]

private theorem pass11946 : (mixedCheck b11946 || distinguishes numericPairs b11946 || distinguishes area38Feature b11946) = true := by
  rw [baseline11946, Bool.true_or]

def b11947 : Bucket := ([7487, 407, 1655], [[9, 8, 5, 3, 3, 3, 2, 2, 2, 1]])

private theorem hs11947 : b11947.2.all (fun w => decide (numericShortKey w = b11947.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11947 : (mixedCheck b11947 || distinguishes numericPairs b11947) = true := by
  rw [show mixedCheck b11947 = true from (numericMixedCheck_eq b11947).symm.trans (by decide +kernel : numericMixedCheck b11947 = true), Bool.true_or]

private theorem pass11947 : (mixedCheck b11947 || distinguishes numericPairs b11947 || distinguishes area38Feature b11947) = true := by
  rw [baseline11947, Bool.true_or]

def b11948 : Bucket := ([7489, 425, 1808], [[11, 7, 6, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11948 : b11948.2.all (fun w => decide (numericShortKey w = b11948.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11948 : (mixedCheck b11948 || distinguishes numericPairs b11948) = true := by
  rw [show mixedCheck b11948 = true from (numericMixedCheck_eq b11948).symm.trans (by decide +kernel : numericMixedCheck b11948 = true), Bool.true_or]

private theorem pass11948 : (mixedCheck b11948 || distinguishes numericPairs b11948 || distinguishes area38Feature b11948) = true := by
  rw [baseline11948, Bool.true_or]

def b11949 : Bucket := ([7490, 416, 1733], [[8, 7, 5, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11949 : b11949.2.all (fun w => decide (numericShortKey w = b11949.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11949 : (mixedCheck b11949 || distinguishes numericPairs b11949) = true := by
  rw [show mixedCheck b11949 = true from (numericMixedCheck_eq b11949).symm.trans (by decide +kernel : numericMixedCheck b11949 = true), Bool.true_or]

private theorem pass11949 : (mixedCheck b11949 || distinguishes numericPairs b11949 || distinguishes area38Feature b11949) = true := by
  rw [baseline11949, Bool.true_or]

def b11950 : Bucket := ([7491, 427, 1844], [[12, 5, 5, 3, 3, 3, 2, 1, 1, 1, 1, 1], [12, 7, 6, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11950 : b11950.2.all (fun w => decide (numericShortKey w = b11950.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11950 : (mixedCheck b11950 || distinguishes numericPairs b11950) = true := by
  rw [show mixedCheck b11950 = true from (numericMixedCheck_eq b11950).symm.trans (by decide +kernel : numericMixedCheck b11950 = true), Bool.true_or]

private theorem pass11950 : (mixedCheck b11950 || distinguishes numericPairs b11950 || distinguishes area38Feature b11950) = true := by
  rw [baseline11950, Bool.true_or]

def b11951 : Bucket := ([7495, 392, 1559], [[9, 7, 6, 4, 4, 3, 3, 1, 1], [9, 7, 7, 5, 3, 3, 2, 1, 1]])

private theorem hs11951 : b11951.2.all (fun w => decide (numericShortKey w = b11951.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11951 : (mixedCheck b11951 || distinguishes numericPairs b11951) = true := by
  rw [show mixedCheck b11951 = true from (numericMixedCheck_eq b11951).symm.trans (by decide +kernel : numericMixedCheck b11951 = true), Bool.true_or]

private theorem pass11951 : (mixedCheck b11951 || distinguishes numericPairs b11951 || distinguishes area38Feature b11951) = true := by
  rw [baseline11951, Bool.true_or]

def b11952 : Bucket := ([7495, 405, 1648], [[9, 7, 6, 3, 3, 3, 2, 2, 2, 1]])

private theorem hs11952 : b11952.2.all (fun w => decide (numericShortKey w = b11952.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11952 : (mixedCheck b11952 || distinguishes numericPairs b11952) = true := by
  rw [show mixedCheck b11952 = true from (numericMixedCheck_eq b11952).symm.trans (by decide +kernel : numericMixedCheck b11952 = true), Bool.true_or]

private theorem pass11952 : (mixedCheck b11952 || distinguishes numericPairs b11952 || distinguishes area38Feature b11952) = true := by
  rw [baseline11952, Bool.true_or]

def b11953 : Bucket := ([7495, 422, 1785], [[11, 9, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11953 : b11953.2.all (fun w => decide (numericShortKey w = b11953.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11953 : (mixedCheck b11953 || distinguishes numericPairs b11953) = true := by
  rw [show mixedCheck b11953 = true from (numericMixedCheck_eq b11953).symm.trans (by decide +kernel : numericMixedCheck b11953 = true), Bool.true_or]

private theorem pass11953 : (mixedCheck b11953 || distinguishes numericPairs b11953 || distinguishes area38Feature b11953) = true := by
  rw [baseline11953, Bool.true_or]

def b11954 : Bucket := ([7496, 409, 1680], [[8, 8, 5, 5, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs11954 : b11954.2.all (fun w => decide (numericShortKey w = b11954.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11954 : (mixedCheck b11954 || distinguishes numericPairs b11954) = true := by
  rw [show mixedCheck b11954 = true from (numericMixedCheck_eq b11954).symm.trans (by decide +kernel : numericMixedCheck b11954 = true), Bool.true_or]

private theorem pass11954 : (mixedCheck b11954 || distinguishes numericPairs b11954 || distinguishes area38Feature b11954) = true := by
  rw [baseline11954, Bool.true_or]

def b11955 : Bucket := ([7496, 410, 1719], [[10, 5, 5, 5, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs11955 : b11955.2.all (fun w => decide (numericShortKey w = b11955.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11955 : (mixedCheck b11955 || distinguishes numericPairs b11955) = true := by
  rw [show mixedCheck b11955 = true from (numericMixedCheck_eq b11955).symm.trans (by decide +kernel : numericMixedCheck b11955 = true), Bool.true_or]

private theorem pass11955 : (mixedCheck b11955 || distinguishes numericPairs b11955 || distinguishes area38Feature b11955) = true := by
  rw [baseline11955, Bool.true_or]

def b11956 : Bucket := ([7496, 417, 1745], [[10, 6, 5, 3, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs11956 : b11956.2.all (fun w => decide (numericShortKey w = b11956.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11956 : (mixedCheck b11956 || distinguishes numericPairs b11956) = true := by
  rw [show mixedCheck b11956 = true from (numericMixedCheck_eq b11956).symm.trans (by decide +kernel : numericMixedCheck b11956 = true), Bool.true_or]

private theorem pass11956 : (mixedCheck b11956 || distinguishes numericPairs b11956 || distinguishes area38Feature b11956) = true := by
  rw [baseline11956, Bool.true_or]

def b11957 : Bucket := ([7497, 393, 1580], [[8, 6, 5, 4, 4, 4, 2, 2, 1, 1, 1]])

private theorem hs11957 : b11957.2.all (fun w => decide (numericShortKey w = b11957.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11957 : (mixedCheck b11957 || distinguishes numericPairs b11957) = true := by
  rw [show mixedCheck b11957 = true from (numericMixedCheck_eq b11957).symm.trans (by decide +kernel : numericMixedCheck b11957 = true), Bool.true_or]

private theorem pass11957 : (mixedCheck b11957 || distinguishes numericPairs b11957 || distinguishes area38Feature b11957) = true := by
  rw [baseline11957, Bool.true_or]

def b11958 : Bucket := ([7497, 405, 1651], [[8, 8, 5, 4, 4, 2, 2, 2, 1, 1, 1]])

private theorem hs11958 : b11958.2.all (fun w => decide (numericShortKey w = b11958.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11958 : (mixedCheck b11958 || distinguishes numericPairs b11958) = true := by
  rw [show mixedCheck b11958 = true from (numericMixedCheck_eq b11958).symm.trans (by decide +kernel : numericMixedCheck b11958 = true), Bool.true_or]

private theorem pass11958 : (mixedCheck b11958 || distinguishes numericPairs b11958 || distinguishes area38Feature b11958) = true := by
  rw [baseline11958, Bool.true_or]

def b11959 : Bucket := ([7498, 405, 1673], [[10, 7, 4, 4, 4, 3, 3, 1, 1, 1], [10, 7, 7, 5, 2, 2, 2, 1, 1, 1]])

private theorem hs11959 : b11959.2.all (fun w => decide (numericShortKey w = b11959.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11959 : (mixedCheck b11959 || distinguishes numericPairs b11959) = true := by
  rw [show mixedCheck b11959 = true from (numericMixedCheck_eq b11959).symm.trans (by decide +kernel : numericMixedCheck b11959 = true), Bool.true_or]

private theorem pass11959 : (mixedCheck b11959 || distinguishes numericPairs b11959 || distinguishes area38Feature b11959) = true := by
  rw [baseline11959, Bool.true_or]

def b11960 : Bucket := ([7498, 408, 1676], [[9, 8, 7, 4, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs11960 : b11960.2.all (fun w => decide (numericShortKey w = b11960.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11960 : (mixedCheck b11960 || distinguishes numericPairs b11960) = true := by
  rw [show mixedCheck b11960 = true from (numericMixedCheck_eq b11960).symm.trans (by decide +kernel : numericMixedCheck b11960 = true), Bool.true_or]

private theorem pass11960 : (mixedCheck b11960 || distinguishes numericPairs b11960 || distinguishes area38Feature b11960) = true := by
  rw [baseline11960, Bool.true_or]

def b11961 : Bucket := ([7501, 419, 1765], [[10, 6, 6, 3, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs11961 : b11961.2.all (fun w => decide (numericShortKey w = b11961.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11961 : (mixedCheck b11961 || distinguishes numericPairs b11961) = true := by
  rw [show mixedCheck b11961 = true from (numericMixedCheck_eq b11961).symm.trans (by decide +kernel : numericMixedCheck b11961 = true), Bool.true_or]

private theorem pass11961 : (mixedCheck b11961 || distinguishes numericPairs b11961 || distinguishes area38Feature b11961) = true := by
  rw [baseline11961, Bool.true_or]

def b11962 : Bucket := ([7501, 421, 1798], [[11, 7, 5, 5, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11962 : b11962.2.all (fun w => decide (numericShortKey w = b11962.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11962 : (mixedCheck b11962 || distinguishes numericPairs b11962) = true := by
  rw [show mixedCheck b11962 = true from (numericMixedCheck_eq b11962).symm.trans (by decide +kernel : numericMixedCheck b11962 = true), Bool.true_or]

private theorem pass11962 : (mixedCheck b11962 || distinguishes numericPairs b11962 || distinguishes area38Feature b11962) = true := by
  rw [baseline11962, Bool.true_or]

def b11963 : Bucket := ([7502, 395, 1590], [[8, 6, 6, 5, 4, 3, 2, 1, 1, 1, 1]])

private theorem hs11963 : b11963.2.all (fun w => decide (numericShortKey w = b11963.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11963 : (mixedCheck b11963 || distinguishes numericPairs b11963) = true := by
  rw [show mixedCheck b11963 = true from (numericMixedCheck_eq b11963).symm.trans (by decide +kernel : numericMixedCheck b11963 = true), Bool.true_or]

private theorem pass11963 : (mixedCheck b11963 || distinguishes numericPairs b11963 || distinguishes area38Feature b11963) = true := by
  rw [baseline11963, Bool.true_or]

def b11964 : Bucket := ([7505, 417, 1736], [[9, 9, 5, 4, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs11964 : b11964.2.all (fun w => decide (numericShortKey w = b11964.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11964 : (mixedCheck b11964 || distinguishes numericPairs b11964) = true := by
  rw [show mixedCheck b11964 = true from (numericMixedCheck_eq b11964).symm.trans (by decide +kernel : numericMixedCheck b11964 = true), Bool.true_or]

private theorem pass11964 : (mixedCheck b11964 || distinguishes numericPairs b11964 || distinguishes area38Feature b11964) = true := by
  rw [baseline11964, Bool.true_or]

def b11965 : Bucket := ([7506, 408, 1670], [[8, 6, 6, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11965 : b11965.2.all (fun w => decide (numericShortKey w = b11965.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11965 : (mixedCheck b11965 || distinguishes numericPairs b11965) = true := by
  rw [show mixedCheck b11965 = true from (numericMixedCheck_eq b11965).symm.trans (by decide +kernel : numericMixedCheck b11965 = true), Bool.true_or]

private theorem pass11965 : (mixedCheck b11965 || distinguishes numericPairs b11965 || distinguishes area38Feature b11965) = true := by
  rw [baseline11965, Bool.true_or]

def b11966 : Bucket := ([7507, 396, 1575], [[9, 7, 7, 4, 3, 3, 2, 2, 1], [9, 8, 6, 4, 3, 3, 3, 1, 1]])

private theorem hs11966 : b11966.2.all (fun w => decide (numericShortKey w = b11966.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11966 : (mixedCheck b11966 || distinguishes numericPairs b11966) = true := by
  rw [show mixedCheck b11966 = true from (numericMixedCheck_eq b11966).symm.trans (by decide +kernel : numericMixedCheck b11966 = true), Bool.true_or]

private theorem pass11966 : (mixedCheck b11966 || distinguishes numericPairs b11966 || distinguishes area38Feature b11966) = true := by
  rw [baseline11966, Bool.true_or]

def b11967 : Bucket := ([7507, 423, 1793], [[10, 8, 5, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11967 : b11967.2.all (fun w => decide (numericShortKey w = b11967.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11967 : (mixedCheck b11967 || distinguishes numericPairs b11967) = true := by
  rw [show mixedCheck b11967 = true from (numericMixedCheck_eq b11967).symm.trans (by decide +kernel : numericMixedCheck b11967 = true), Bool.true_or]

private theorem pass11967 : (mixedCheck b11967 || distinguishes numericPairs b11967 || distinguishes area38Feature b11967) = true := by
  rw [baseline11967, Bool.true_or]

def b11968 : Bucket := ([7507, 423, 1808], [[11, 8, 6, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11968 : b11968.2.all (fun w => decide (numericShortKey w = b11968.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11968 : (mixedCheck b11968 || distinguishes numericPairs b11968) = true := by
  rw [show mixedCheck b11968 = true from (numericMixedCheck_eq b11968).symm.trans (by decide +kernel : numericMixedCheck b11968 = true), Bool.true_or]

private theorem pass11968 : (mixedCheck b11968 || distinguishes numericPairs b11968 || distinguishes area38Feature b11968) = true := by
  rw [baseline11968, Bool.true_or]

def b11969 : Bucket := ([7510, 415, 1715], [[10, 7, 5, 3, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs11969 : b11969.2.all (fun w => decide (numericShortKey w = b11969.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11969 : (mixedCheck b11969 || distinguishes numericPairs b11969) = true := by
  rw [show mixedCheck b11969 = true from (numericMixedCheck_eq b11969).symm.trans (by decide +kernel : numericMixedCheck b11969 = true), Bool.true_or]

private theorem pass11969 : (mixedCheck b11969 || distinguishes numericPairs b11969 || distinguishes area38Feature b11969) = true := by
  rw [baseline11969, Bool.true_or]

def b11970 : Bucket := ([7510, 424, 1814], [[10, 6, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11970 : b11970.2.all (fun w => decide (numericShortKey w = b11970.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11970 : (mixedCheck b11970 || distinguishes numericPairs b11970) = true := by
  rw [show mixedCheck b11970 = true from (numericMixedCheck_eq b11970).symm.trans (by decide +kernel : numericMixedCheck b11970 = true), Bool.true_or]

private theorem pass11970 : (mixedCheck b11970 || distinguishes numericPairs b11970 || distinguishes area38Feature b11970) = true := by
  rw [baseline11970, Bool.true_or]

def b11971 : Bucket := ([7510, 426, 1841], [[11, 5, 5, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11971 : b11971.2.all (fun w => decide (numericShortKey w = b11971.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11971 : (mixedCheck b11971 || distinguishes numericPairs b11971) = true := by
  rw [show mixedCheck b11971 = true from (numericMixedCheck_eq b11971).symm.trans (by decide +kernel : numericMixedCheck b11971 = true), Bool.true_or]

private theorem pass11971 : (mixedCheck b11971 || distinguishes numericPairs b11971 || distinguishes area38Feature b11971) = true := by
  rw [baseline11971, Bool.true_or]

def b11972 : Bucket := ([7511, 395, 1572], [[8, 7, 6, 4, 3, 3, 3, 2, 1, 1]])

private theorem hs11972 : b11972.2.all (fun w => decide (numericShortKey w = b11972.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11972 : (mixedCheck b11972 || distinguishes numericPairs b11972) = true := by
  rw [show mixedCheck b11972 = true from (numericMixedCheck_eq b11972).symm.trans (by decide +kernel : numericMixedCheck b11972 = true), Bool.true_or]

private theorem pass11972 : (mixedCheck b11972 || distinguishes numericPairs b11972 || distinguishes area38Feature b11972) = true := by
  rw [baseline11972, Bool.true_or]

def b11973 : Bucket := ([7511, 409, 1682], [[8, 8, 5, 4, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs11973 : b11973.2.all (fun w => decide (numericShortKey w = b11973.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11973 : (mixedCheck b11973 || distinguishes numericPairs b11973) = true := by
  rw [show mixedCheck b11973 = true from (numericMixedCheck_eq b11973).symm.trans (by decide +kernel : numericMixedCheck b11973 = true), Bool.true_or]

private theorem pass11973 : (mixedCheck b11973 || distinguishes numericPairs b11973 || distinguishes area38Feature b11973) = true := by
  rw [baseline11973, Bool.true_or]

def b11974 : Bucket := ([7511, 414, 1724], [[10, 8, 4, 3, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs11974 : b11974.2.all (fun w => decide (numericShortKey w = b11974.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11974 : (mixedCheck b11974 || distinguishes numericPairs b11974) = true := by
  rw [show mixedCheck b11974 = true from (numericMixedCheck_eq b11974).symm.trans (by decide +kernel : numericMixedCheck b11974 = true), Bool.true_or]

private theorem pass11974 : (mixedCheck b11974 || distinguishes numericPairs b11974 || distinguishes area38Feature b11974) = true := by
  rw [baseline11974, Bool.true_or]

def b11975 : Bucket := ([7513, 402, 1649], [[8, 6, 4, 4, 4, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs11975 : b11975.2.all (fun w => decide (numericShortKey w = b11975.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11975 : (mixedCheck b11975 || distinguishes numericPairs b11975) = true := by
  rw [show mixedCheck b11975 = true from (numericMixedCheck_eq b11975).symm.trans (by decide +kernel : numericMixedCheck b11975 = true), Bool.true_or]

private theorem pass11975 : (mixedCheck b11975 || distinguishes numericPairs b11975 || distinguishes area38Feature b11975) = true := by
  rw [baseline11975, Bool.true_or]

def b11976 : Bucket := ([7514, 398, 1586], [[9, 8, 5, 4, 3, 3, 3, 2, 1], [9, 8, 7, 4, 3, 2, 2, 2, 1]])

private theorem hs11976 : b11976.2.all (fun w => decide (numericShortKey w = b11976.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11976 : (mixedCheck b11976 || distinguishes numericPairs b11976) = true := by
  rw [show mixedCheck b11976 = true from (numericMixedCheck_eq b11976).symm.trans (by decide +kernel : numericMixedCheck b11976 = true), Bool.true_or]

private theorem pass11976 : (mixedCheck b11976 || distinguishes numericPairs b11976 || distinguishes area38Feature b11976) = true := by
  rw [baseline11976, Bool.true_or]

def b11977 : Bucket := ([7514, 416, 1749], [[9, 6, 5, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs11977 : b11977.2.all (fun w => decide (numericShortKey w = b11977.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11977 : (mixedCheck b11977 || distinguishes numericPairs b11977) = true := by
  rw [show mixedCheck b11977 = true from (numericMixedCheck_eq b11977).symm.trans (by decide +kernel : numericMixedCheck b11977 = true), Bool.true_or]

private theorem pass11977 : (mixedCheck b11977 || distinguishes numericPairs b11977 || distinguishes area38Feature b11977) = true := by
  rw [baseline11977, Bool.true_or]

def b11978 : Bucket := ([7515, 394, 1592], [[9, 6, 5, 5, 4, 3, 3, 1, 1, 1]])

private theorem hs11978 : b11978.2.all (fun w => decide (numericShortKey w = b11978.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11978 : (mixedCheck b11978 || distinguishes numericPairs b11978) = true := by
  rw [show mixedCheck b11978 = true from (numericMixedCheck_eq b11978).symm.trans (by decide +kernel : numericMixedCheck b11978 = true), Bool.true_or]

private theorem pass11978 : (mixedCheck b11978 || distinguishes numericPairs b11978 || distinguishes area38Feature b11978) = true := by
  rw [baseline11978, Bool.true_or]

def b11979 : Bucket := ([7515, 406, 1680], [[8, 5, 5, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs11979 : b11979.2.all (fun w => decide (numericShortKey w = b11979.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11979 : (mixedCheck b11979 || distinguishes numericPairs b11979) = true := by
  rw [show mixedCheck b11979 = true from (numericMixedCheck_eq b11979).symm.trans (by decide +kernel : numericMixedCheck b11979 = true), Bool.true_or]

private theorem pass11979 : (mixedCheck b11979 || distinguishes numericPairs b11979 || distinguishes area38Feature b11979) = true := by
  rw [baseline11979, Bool.true_or]

def b11980 : Bucket := ([7515, 419, 1771], [[9, 7, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs11980 : b11980.2.all (fun w => decide (numericShortKey w = b11980.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11980 : (mixedCheck b11980 || distinguishes numericPairs b11980) = true := by
  rw [show mixedCheck b11980 = true from (numericMixedCheck_eq b11980).symm.trans (by decide +kernel : numericMixedCheck b11980 = true), Bool.true_or]

private theorem pass11980 : (mixedCheck b11980 || distinguishes numericPairs b11980 || distinguishes area38Feature b11980) = true := by
  rw [baseline11980, Bool.true_or]

def b11981 : Bucket := ([7515, 422, 1783], [[10, 9, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs11981 : b11981.2.all (fun w => decide (numericShortKey w = b11981.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11981 : (mixedCheck b11981 || distinguishes numericPairs b11981) = true := by
  rw [show mixedCheck b11981 = true from (numericMixedCheck_eq b11981).symm.trans (by decide +kernel : numericMixedCheck b11981 = true), Bool.true_or]

private theorem pass11981 : (mixedCheck b11981 || distinguishes numericPairs b11981 || distinguishes area38Feature b11981) = true := by
  rw [baseline11981, Bool.true_or]

def b11982 : Bucket := ([7515, 429, 1848], [[12, 5, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11982 : b11982.2.all (fun w => decide (numericShortKey w = b11982.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11982 : (mixedCheck b11982 || distinguishes numericPairs b11982) = true := by
  rw [show mixedCheck b11982 = true from (numericMixedCheck_eq b11982).symm.trans (by decide +kernel : numericMixedCheck b11982 = true), Bool.true_or]

private theorem pass11982 : (mixedCheck b11982 || distinguishes numericPairs b11982 || distinguishes area38Feature b11982) = true := by
  rw [baseline11982, Bool.true_or]

def b11983 : Bucket := ([7516, 406, 1667], [[9, 6, 5, 3, 3, 3, 2, 2, 2, 2, 1]])

private theorem hs11983 : b11983.2.all (fun w => decide (numericShortKey w = b11983.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11983 : (mixedCheck b11983 || distinguishes numericPairs b11983) = true := by
  rw [show mixedCheck b11983 = true from (numericMixedCheck_eq b11983).symm.trans (by decide +kernel : numericMixedCheck b11983 = true), Bool.true_or]

private theorem pass11983 : (mixedCheck b11983 || distinguishes numericPairs b11983 || distinguishes area38Feature b11983) = true := by
  rw [baseline11983, Bool.true_or]

def b11984 : Bucket := ([7516, 420, 1751], [[9, 7, 6, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11984 : b11984.2.all (fun w => decide (numericShortKey w = b11984.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11984 : (mixedCheck b11984 || distinguishes numericPairs b11984) = true := by
  rw [show mixedCheck b11984 = true from (numericMixedCheck_eq b11984).symm.trans (by decide +kernel : numericMixedCheck b11984 = true), Bool.true_or]

private theorem pass11984 : (mixedCheck b11984 || distinguishes numericPairs b11984 || distinguishes area38Feature b11984) = true := by
  rw [baseline11984, Bool.true_or]

def b11985 : Bucket := ([7517, 412, 1695], [[10, 8, 4, 3, 3, 3, 2, 2, 2, 1], [10, 9, 6, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs11985 : b11985.2.all (fun w => decide (numericShortKey w = b11985.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11985 : (mixedCheck b11985 || distinguishes numericPairs b11985) = true := by
  rw [show mixedCheck b11985 = true from (numericMixedCheck_eq b11985).symm.trans (by decide +kernel : numericMixedCheck b11985 = true), Bool.true_or]

private theorem pass11985 : (mixedCheck b11985 || distinguishes numericPairs b11985 || distinguishes area38Feature b11985) = true := by
  rw [baseline11985, Bool.true_or]

def b11986 : Bucket := ([7519, 401, 1643], [[8, 6, 4, 4, 3, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs11986 : b11986.2.all (fun w => decide (numericShortKey w = b11986.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11986 : (mixedCheck b11986 || distinguishes numericPairs b11986) = true := by
  rw [show mixedCheck b11986 = true from (numericMixedCheck_eq b11986).symm.trans (by decide +kernel : numericMixedCheck b11986 = true), Bool.true_or]

private theorem pass11986 : (mixedCheck b11986 || distinguishes numericPairs b11986 || distinguishes area38Feature b11986) = true := by
  rw [baseline11986, Bool.true_or]

def b11987 : Bucket := ([7519, 419, 1786], [[10, 5, 5, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11987 : b11987.2.all (fun w => decide (numericShortKey w = b11987.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11987 : (mixedCheck b11987 || distinguishes numericPairs b11987) = true := by
  rw [show mixedCheck b11987 = true from (numericMixedCheck_eq b11987).symm.trans (by decide +kernel : numericMixedCheck b11987 = true), Bool.true_or]

private theorem pass11987 : (mixedCheck b11987 || distinguishes numericPairs b11987 || distinguishes area38Feature b11987) = true := by
  rw [baseline11987, Bool.true_or]

def b11988 : Bucket := ([7521, 401, 1645], [[10, 6, 6, 6, 3, 2, 2, 1, 1, 1], [10, 7, 5, 4, 4, 4, 1, 1, 1, 1]])

private theorem hs11988 : b11988.2.all (fun w => decide (numericShortKey w = b11988.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11988 : (mixedCheck b11988 || distinguishes numericPairs b11988) = true := by
  rw [show mixedCheck b11988 = true from (numericMixedCheck_eq b11988).symm.trans (by decide +kernel : numericMixedCheck b11988 = true), Bool.true_or]

private theorem pass11988 : (mixedCheck b11988 || distinguishes numericPairs b11988 || distinguishes area38Feature b11988) = true := by
  rw [baseline11988, Bool.true_or]

def b11989 : Bucket := ([7521, 405, 1665], [[10, 6, 4, 4, 3, 3, 3, 2, 2, 1], [10, 9, 7, 4, 2, 2, 1, 1, 1, 1]])

private theorem hs11989 : b11989.2.all (fun w => decide (numericShortKey w = b11989.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11989 : (mixedCheck b11989 || distinguishes numericPairs b11989) = true := by
  rw [show mixedCheck b11989 = true from (numericMixedCheck_eq b11989).symm.trans (by decide +kernel : numericMixedCheck b11989 = true), Bool.true_or]

private theorem pass11989 : (mixedCheck b11989 || distinguishes numericPairs b11989 || distinguishes area38Feature b11989) = true := by
  rw [baseline11989, Bool.true_or]

def b11990 : Bucket := ([7521, 416, 1734], [[10, 8, 7, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs11990 : b11990.2.all (fun w => decide (numericShortKey w = b11990.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11990 : (mixedCheck b11990 || distinguishes numericPairs b11990) = true := by
  rw [show mixedCheck b11990 = true from (numericMixedCheck_eq b11990).symm.trans (by decide +kernel : numericMixedCheck b11990 = true), Bool.true_or]

private theorem pass11990 : (mixedCheck b11990 || distinguishes numericPairs b11990 || distinguishes area38Feature b11990) = true := by
  rw [baseline11990, Bool.true_or]

def b11991 : Bucket := ([7521, 416, 1765], [[10, 5, 5, 3, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs11991 : b11991.2.all (fun w => decide (numericShortKey w = b11991.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11991 : (mixedCheck b11991 || distinguishes numericPairs b11991) = true := by
  rw [show mixedCheck b11991 = true from (numericMixedCheck_eq b11991).symm.trans (by decide +kernel : numericMixedCheck b11991 = true), Bool.true_or]

private theorem pass11991 : (mixedCheck b11991 || distinguishes numericPairs b11991 || distinguishes area38Feature b11991) = true := by
  rw [baseline11991, Bool.true_or]

def b11992 : Bucket := ([7522, 402, 1616], [[8, 7, 7, 4, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs11992 : b11992.2.all (fun w => decide (numericShortKey w = b11992.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11992 : (mixedCheck b11992 || distinguishes numericPairs b11992) = true := by
  rw [show mixedCheck b11992 = true from (numericMixedCheck_eq b11992).symm.trans (by decide +kernel : numericMixedCheck b11992 = true), Bool.true_or]

private theorem pass11992 : (mixedCheck b11992 || distinguishes numericPairs b11992 || distinguishes area38Feature b11992) = true := by
  rw [baseline11992, Bool.true_or]

def b11993 : Bucket := ([7522, 413, 1716], [[9, 6, 6, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11993 : b11993.2.all (fun w => decide (numericShortKey w = b11993.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11993 : (mixedCheck b11993 || distinguishes numericPairs b11993) = true := by
  rw [show mixedCheck b11993 = true from (numericMixedCheck_eq b11993).symm.trans (by decide +kernel : numericMixedCheck b11993 = true), Bool.true_or]

private theorem pass11993 : (mixedCheck b11993 || distinguishes numericPairs b11993 || distinguishes area38Feature b11993) = true := by
  rw [baseline11993, Bool.true_or]

def b11994 : Bucket := ([7525, 403, 1638], [[8, 8, 6, 5, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs11994 : b11994.2.all (fun w => decide (numericShortKey w = b11994.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11994 : (mixedCheck b11994 || distinguishes numericPairs b11994) = true := by
  rw [show mixedCheck b11994 = true from (numericMixedCheck_eq b11994).symm.trans (by decide +kernel : numericMixedCheck b11994 = true), Bool.true_or]

private theorem pass11994 : (mixedCheck b11994 || distinguishes numericPairs b11994 || distinguishes area38Feature b11994) = true := by
  rw [baseline11994, Bool.true_or]

def b11995 : Bucket := ([7526, 425, 1809], [[10, 6, 6, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs11995 : b11995.2.all (fun w => decide (numericShortKey w = b11995.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11995 : (mixedCheck b11995 || distinguishes numericPairs b11995) = true := by
  rw [show mixedCheck b11995 = true from (numericMixedCheck_eq b11995).symm.trans (by decide +kernel : numericMixedCheck b11995 = true), Bool.true_or]

private theorem pass11995 : (mixedCheck b11995 || distinguishes numericPairs b11995 || distinguishes area38Feature b11995) = true := by
  rw [baseline11995, Bool.true_or]

def b11996 : Bucket := ([7530, 400, 1627], [[9, 7, 6, 6, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs11996 : b11996.2.all (fun w => decide (numericShortKey w = b11996.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11996 : (mixedCheck b11996 || distinguishes numericPairs b11996) = true := by
  rw [show mixedCheck b11996 = true from (numericMixedCheck_eq b11996).symm.trans (by decide +kernel : numericMixedCheck b11996 = true), Bool.true_or]

private theorem pass11996 : (mixedCheck b11996 || distinguishes numericPairs b11996 || distinguishes area38Feature b11996) = true := by
  rw [baseline11996, Bool.true_or]

def b11997 : Bucket := ([7531, 403, 1622], [[8, 7, 5, 4, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs11997 : b11997.2.all (fun w => decide (numericShortKey w = b11997.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11997 : (mixedCheck b11997 || distinguishes numericPairs b11997) = true := by
  rw [show mixedCheck b11997 = true from (numericMixedCheck_eq b11997).symm.trans (by decide +kernel : numericMixedCheck b11997 = true), Bool.true_or]

private theorem pass11997 : (mixedCheck b11997 || distinguishes numericPairs b11997 || distinguishes area38Feature b11997) = true := by
  rw [baseline11997, Bool.true_or]

def b11998 : Bucket := ([7532, 400, 1633], [[8, 6, 5, 4, 4, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs11998 : b11998.2.all (fun w => decide (numericShortKey w = b11998.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11998 : (mixedCheck b11998 || distinguishes numericPairs b11998) = true := by
  rw [show mixedCheck b11998 = true from (numericMixedCheck_eq b11998).symm.trans (by decide +kernel : numericMixedCheck b11998 = true), Bool.true_or]

private theorem pass11998 : (mixedCheck b11998 || distinguishes numericPairs b11998 || distinguishes area38Feature b11998) = true := by
  rw [baseline11998, Bool.true_or]

def b11999 : Bucket := ([7532, 417, 1772], [[10, 7, 4, 4, 4, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs11999 : b11999.2.all (fun w => decide (numericShortKey w = b11999.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline11999 : (mixedCheck b11999 || distinguishes numericPairs b11999) = true := by
  rw [show mixedCheck b11999 = true from (numericMixedCheck_eq b11999).symm.trans (by decide +kernel : numericMixedCheck b11999 = true), Bool.true_or]

private theorem pass11999 : (mixedCheck b11999 || distinguishes numericPairs b11999 || distinguishes area38Feature b11999) = true := by
  rw [baseline11999, Bool.true_or]

def b12000 : Bucket := ([7532, 421, 1803], [[11, 5, 5, 5, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12000 : b12000.2.all (fun w => decide (numericShortKey w = b12000.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12000 : (mixedCheck b12000 || distinguishes numericPairs b12000) = true := by
  rw [show mixedCheck b12000 = true from (numericMixedCheck_eq b12000).symm.trans (by decide +kernel : numericMixedCheck b12000 = true), Bool.true_or]

private theorem pass12000 : (mixedCheck b12000 || distinguishes numericPairs b12000 || distinguishes area38Feature b12000) = true := by
  rw [baseline12000, Bool.true_or]

def b12001 : Bucket := ([7533, 403, 1659], [[10, 6, 4, 4, 4, 3, 3, 2, 1, 1], [10, 8, 7, 5, 2, 2, 1, 1, 1, 1]])

private theorem hs12001 : b12001.2.all (fun w => decide (numericShortKey w = b12001.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12001 : (mixedCheck b12001 || distinguishes numericPairs b12001) = true := by
  rw [show mixedCheck b12001 = true from (numericMixedCheck_eq b12001).symm.trans (by decide +kernel : numericMixedCheck b12001 = true), Bool.true_or]

private theorem pass12001 : (mixedCheck b12001 || distinguishes numericPairs b12001 || distinguishes area38Feature b12001) = true := by
  rw [baseline12001, Bool.true_or]

def b12002 : Bucket := ([7533, 411, 1715], [[8, 6, 4, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12002 : b12002.2.all (fun w => decide (numericShortKey w = b12002.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12002 : (mixedCheck b12002 || distinguishes numericPairs b12002) = true := by
  rw [show mixedCheck b12002 = true from (numericMixedCheck_eq b12002).symm.trans (by decide +kernel : numericMixedCheck b12002 = true), Bool.true_or]

private theorem pass12002 : (mixedCheck b12002 || distinguishes numericPairs b12002 || distinguishes area38Feature b12002) = true := by
  rw [baseline12002, Bool.true_or]

def b12003 : Bucket := ([7533, 423, 1818], [[11, 6, 6, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs12003 : b12003.2.all (fun w => decide (numericShortKey w = b12003.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12003 : (mixedCheck b12003 || distinguishes numericPairs b12003) = true := by
  rw [show mixedCheck b12003 = true from (numericMixedCheck_eq b12003).symm.trans (by decide +kernel : numericMixedCheck b12003 = true), Bool.true_or]

private theorem pass12003 : (mixedCheck b12003 || distinguishes numericPairs b12003 || distinguishes area38Feature b12003) = true := by
  rw [baseline12003, Bool.true_or]

def b12004 : Bucket := ([7536, 424, 1795], [[9, 7, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12004 : b12004.2.all (fun w => decide (numericShortKey w = b12004.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12004 : (mixedCheck b12004 || distinguishes numericPairs b12004) = true := by
  rw [show mixedCheck b12004 = true from (numericMixedCheck_eq b12004).symm.trans (by decide +kernel : numericMixedCheck b12004 = true), Bool.true_or]

private theorem pass12004 : (mixedCheck b12004 || distinguishes numericPairs b12004 || distinguishes area38Feature b12004) = true := by
  rw [baseline12004, Bool.true_or]

def b12005 : Bucket := ([7537, 421, 1777], [[9, 7, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12005 : b12005.2.all (fun w => decide (numericShortKey w = b12005.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12005 : (mixedCheck b12005 || distinguishes numericPairs b12005) = true := by
  rw [show mixedCheck b12005 = true from (numericMixedCheck_eq b12005).symm.trans (by decide +kernel : numericMixedCheck b12005 = true), Bool.true_or]

private theorem pass12005 : (mixedCheck b12005 || distinguishes numericPairs b12005 || distinguishes area38Feature b12005) = true := by
  rw [baseline12005, Bool.true_or]

def b12006 : Bucket := ([7537, 425, 1789], [[10, 9, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12006 : b12006.2.all (fun w => decide (numericShortKey w = b12006.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12006 : (mixedCheck b12006 || distinguishes numericPairs b12006) = true := by
  rw [show mixedCheck b12006 = true from (numericMixedCheck_eq b12006).symm.trans (by decide +kernel : numericMixedCheck b12006 = true), Bool.true_or]

private theorem pass12006 : (mixedCheck b12006 || distinguishes numericPairs b12006 || distinguishes area38Feature b12006) = true := by
  rw [baseline12006, Bool.true_or]

def b12007 : Bucket := ([7538, 400, 1606], [[8, 8, 6, 4, 3, 3, 2, 2, 1, 1]])

private theorem hs12007 : b12007.2.all (fun w => decide (numericShortKey w = b12007.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12007 : (mixedCheck b12007 || distinguishes numericPairs b12007) = true := by
  rw [show mixedCheck b12007 = true from (numericMixedCheck_eq b12007).symm.trans (by decide +kernel : numericMixedCheck b12007 = true), Bool.true_or]

private theorem pass12007 : (mixedCheck b12007 || distinguishes numericPairs b12007 || distinguishes area38Feature b12007) = true := by
  rw [baseline12007, Bool.true_or]

def b12008 : Bucket := ([7538, 423, 1787], [[9, 6, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12008 : b12008.2.all (fun w => decide (numericShortKey w = b12008.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12008 : (mixedCheck b12008 || distinguishes numericPairs b12008) = true := by
  rw [show mixedCheck b12008 = true from (numericMixedCheck_eq b12008).symm.trans (by decide +kernel : numericMixedCheck b12008 = true), Bool.true_or]

private theorem pass12008 : (mixedCheck b12008 || distinguishes numericPairs b12008 || distinguishes area38Feature b12008) = true := by
  rw [baseline12008, Bool.true_or]

def b12009 : Bucket := ([7540, 434, 1882], [[12, 6, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12009 : b12009.2.all (fun w => decide (numericShortKey w = b12009.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12009 : (mixedCheck b12009 || distinguishes numericPairs b12009) = true := by
  rw [show mixedCheck b12009 = true from (numericMixedCheck_eq b12009).symm.trans (by decide +kernel : numericMixedCheck b12009 = true), Bool.true_or]

private theorem pass12009 : (mixedCheck b12009 || distinguishes numericPairs b12009 || distinguishes area38Feature b12009) = true := by
  rw [baseline12009, Bool.true_or]

def b12010 : Bucket := ([7542, 412, 1706], [[9, 7, 7, 4, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12010 : b12010.2.all (fun w => decide (numericShortKey w = b12010.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12010 : (mixedCheck b12010 || distinguishes numericPairs b12010) = true := by
  rw [show mixedCheck b12010 = true from (numericMixedCheck_eq b12010).symm.trans (by decide +kernel : numericMixedCheck b12010 = true), Bool.true_or]

private theorem pass12010 : (mixedCheck b12010 || distinguishes numericPairs b12010 || distinguishes area38Feature b12010) = true := by
  rw [baseline12010, Bool.true_or]

def b12011 : Bucket := ([7542, 414, 1721], [[10, 7, 7, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs12011 : b12011.2.all (fun w => decide (numericShortKey w = b12011.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12011 : (mixedCheck b12011 || distinguishes numericPairs b12011) = true := by
  rw [show mixedCheck b12011 = true from (numericMixedCheck_eq b12011).symm.trans (by decide +kernel : numericMixedCheck b12011 = true), Bool.true_or]

private theorem pass12011 : (mixedCheck b12011 || distinguishes numericPairs b12011 || distinguishes area38Feature b12011) = true := by
  rw [baseline12011, Bool.true_or]

def b12012 : Bucket := ([7544, 400, 1618], [[8, 7, 6, 4, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs12012 : b12012.2.all (fun w => decide (numericShortKey w = b12012.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12012 : (mixedCheck b12012 || distinguishes numericPairs b12012) = true := by
  rw [show mixedCheck b12012 = true from (numericMixedCheck_eq b12012).symm.trans (by decide +kernel : numericMixedCheck b12012 = true), Bool.true_or]

private theorem pass12012 : (mixedCheck b12012 || distinguishes numericPairs b12012 || distinguishes area38Feature b12012) = true := by
  rw [baseline12012, Bool.true_or]

def b12013 : Bucket := ([7545, 396, 1598], [[8, 6, 5, 5, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs12013 : b12013.2.all (fun w => decide (numericShortKey w = b12013.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12013 : (mixedCheck b12013 || distinguishes numericPairs b12013) = true := by
  rw [show mixedCheck b12013 = true from (numericMixedCheck_eq b12013).symm.trans (by decide +kernel : numericMixedCheck b12013 = true), Bool.true_or]

private theorem pass12013 : (mixedCheck b12013 || distinguishes numericPairs b12013 || distinguishes area38Feature b12013) = true := by
  rw [baseline12013, Bool.true_or]

def b12014 : Bucket := ([7545, 411, 1706], [[10, 6, 4, 3, 3, 3, 2, 2, 2, 2, 1]])

private theorem hs12014 : b12014.2.all (fun w => decide (numericShortKey w = b12014.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12014 : (mixedCheck b12014 || distinguishes numericPairs b12014) = true := by
  rw [show mixedCheck b12014 = true from (numericMixedCheck_eq b12014).symm.trans (by decide +kernel : numericMixedCheck b12014 = true), Bool.true_or]

private theorem pass12014 : (mixedCheck b12014 || distinguishes numericPairs b12014 || distinguishes area38Feature b12014) = true := by
  rw [baseline12014, Bool.true_or]

def b12015 : Bucket := ([7545, 415, 1722], [[9, 7, 6, 3, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs12015 : b12015.2.all (fun w => decide (numericShortKey w = b12015.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12015 : (mixedCheck b12015 || distinguishes numericPairs b12015) = true := by
  rw [show mixedCheck b12015 = true from (numericMixedCheck_eq b12015).symm.trans (by decide +kernel : numericMixedCheck b12015 = true), Bool.true_or]

private theorem pass12015 : (mixedCheck b12015 || distinguishes numericPairs b12015 || distinguishes area38Feature b12015) = true := by
  rw [baseline12015, Bool.true_or]

def b12016 : Bucket := ([7545, 422, 1767], [[10, 9, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs12016 : b12016.2.all (fun w => decide (numericShortKey w = b12016.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12016 : (mixedCheck b12016 || distinguishes numericPairs b12016) = true := by
  rw [show mixedCheck b12016 = true from (numericMixedCheck_eq b12016).symm.trans (by decide +kernel : numericMixedCheck b12016 = true), Bool.true_or]

private theorem pass12016 : (mixedCheck b12016 || distinguishes numericPairs b12016 || distinguishes area38Feature b12016) = true := by
  rw [baseline12016, Bool.true_or]

def b12017 : Bucket := ([7547, 406, 1676], [[8, 7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs12017 : b12017.2.all (fun w => decide (numericShortKey w = b12017.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12017 : (mixedCheck b12017 || distinguishes numericPairs b12017) = true := by
  rw [show mixedCheck b12017 = true from (numericMixedCheck_eq b12017).symm.trans (by decide +kernel : numericMixedCheck b12017 = true), Bool.true_or]

private theorem pass12017 : (mixedCheck b12017 || distinguishes numericPairs b12017 || distinguishes area38Feature b12017) = true := by
  rw [baseline12017, Bool.true_or]

def b12018 : Bucket := ([7551, 398, 1613], [[8, 7, 5, 4, 4, 3, 3, 1, 1, 1, 1]])

private theorem hs12018 : b12018.2.all (fun w => decide (numericShortKey w = b12018.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12018 : (mixedCheck b12018 || distinguishes numericPairs b12018) = true := by
  rw [show mixedCheck b12018 = true from (numericMixedCheck_eq b12018).symm.trans (by decide +kernel : numericMixedCheck b12018 = true), Bool.true_or]

private theorem pass12018 : (mixedCheck b12018 || distinguishes numericPairs b12018 || distinguishes area38Feature b12018) = true := by
  rw [baseline12018, Bool.true_or]

def b12019 : Bucket := ([7551, 411, 1685], [[10, 7, 5, 3, 3, 2, 2, 2, 2, 2], [10, 10, 5, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs12019 : b12019.2.all (fun w => decide (numericShortKey w = b12019.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12019 : (mixedCheck b12019 || distinguishes numericPairs b12019) = true := by
  rw [show mixedCheck b12019 = true from (numericMixedCheck_eq b12019).symm.trans (by decide +kernel : numericMixedCheck b12019 = true), Bool.true_or]

private theorem pass12019 : (mixedCheck b12019 || distinguishes numericPairs b12019 || distinguishes area38Feature b12019) = true := by
  rw [baseline12019, Bool.true_or]

def b12020 : Bucket := ([7553, 415, 1740], [[10, 6, 6, 4, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs12020 : b12020.2.all (fun w => decide (numericShortKey w = b12020.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12020 : (mixedCheck b12020 || distinguishes numericPairs b12020) = true := by
  rw [show mixedCheck b12020 = true from (numericMixedCheck_eq b12020).symm.trans (by decide +kernel : numericMixedCheck b12020 = true), Bool.true_or]

private theorem pass12020 : (mixedCheck b12020 || distinguishes numericPairs b12020 || distinguishes area38Feature b12020) = true := by
  rw [baseline12020, Bool.true_or]

def b12021 : Bucket := ([7553, 427, 1815], [[10, 6, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12021 : b12021.2.all (fun w => decide (numericShortKey w = b12021.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12021 : (mixedCheck b12021 || distinguishes numericPairs b12021) = true := by
  rw [show mixedCheck b12021 = true from (numericMixedCheck_eq b12021).symm.trans (by decide +kernel : numericMixedCheck b12021 = true), Bool.true_or]

private theorem pass12021 : (mixedCheck b12021 || distinguishes numericPairs b12021 || distinguishes area38Feature b12021) = true := by
  rw [baseline12021, Bool.true_or]

def b12022 : Bucket := ([7554, 406, 1648], [[8, 7, 7, 4, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12022 : b12022.2.all (fun w => decide (numericShortKey w = b12022.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12022 : (mixedCheck b12022 || distinguishes numericPairs b12022) = true := by
  rw [show mixedCheck b12022 = true from (numericMixedCheck_eq b12022).symm.trans (by decide +kernel : numericMixedCheck b12022 = true), Bool.true_or]

private theorem pass12022 : (mixedCheck b12022 || distinguishes numericPairs b12022 || distinguishes area38Feature b12022) = true := by
  rw [baseline12022, Bool.true_or]

def b12023 : Bucket := ([7555, 410, 1701], [[10, 7, 4, 4, 4, 2, 2, 2, 2, 1], [10, 9, 5, 5, 2, 2, 2, 1, 1, 1]])

private theorem hs12023 : b12023.2.all (fun w => decide (numericShortKey w = b12023.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12023 : (mixedCheck b12023 || distinguishes numericPairs b12023) = true := by
  rw [show mixedCheck b12023 = true from (numericMixedCheck_eq b12023).symm.trans (by decide +kernel : numericMixedCheck b12023 = true), Bool.true_or]

private theorem pass12023 : (mixedCheck b12023 || distinguishes numericPairs b12023 || distinguishes area38Feature b12023) = true := by
  rw [baseline12023, Bool.true_or]

def b12024 : Bucket := ([7556, 409, 1681], [[9, 7, 4, 4, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs12024 : b12024.2.all (fun w => decide (numericShortKey w = b12024.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12024 : (mixedCheck b12024 || distinguishes numericPairs b12024) = true := by
  rw [show mixedCheck b12024 = true from (numericMixedCheck_eq b12024).symm.trans (by decide +kernel : numericMixedCheck b12024 = true), Bool.true_or]

private theorem pass12024 : (mixedCheck b12024 || distinguishes numericPairs b12024 || distinguishes area38Feature b12024) = true := by
  rw [baseline12024, Bool.true_or]

def b12025 : Bucket := ([7558, 408, 1706], [[10, 6, 4, 4, 4, 3, 3, 1, 1, 1, 1]])

private theorem hs12025 : b12025.2.all (fun w => decide (numericShortKey w = b12025.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12025 : (mixedCheck b12025 || distinguishes numericPairs b12025) = true := by
  rw [show mixedCheck b12025 = true from (numericMixedCheck_eq b12025).symm.trans (by decide +kernel : numericMixedCheck b12025 = true), Bool.true_or]

private theorem pass12025 : (mixedCheck b12025 || distinguishes numericPairs b12025 || distinguishes area38Feature b12025) = true := by
  rw [baseline12025, Bool.true_or]

def b12026 : Bucket := ([7560, 399, 1597], [[9, 7, 6, 4, 3, 3, 2, 2, 2], [9, 9, 6, 4, 3, 3, 2, 1, 1]])

private theorem hs12026 : b12026.2.all (fun w => decide (numericShortKey w = b12026.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12026 : (mixedCheck b12026 || distinguishes numericPairs b12026) = true := by
  rw [show mixedCheck b12026 = true from (numericMixedCheck_eq b12026).symm.trans (by decide +kernel : numericMixedCheck b12026 = true), Bool.true_or]

private theorem pass12026 : (mixedCheck b12026 || distinguishes numericPairs b12026 || distinguishes area38Feature b12026) = true := by
  rw [baseline12026, Bool.true_or]

def b12027 : Bucket := ([7560, 408, 1686], [[9, 6, 6, 3, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs12027 : b12027.2.all (fun w => decide (numericShortKey w = b12027.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12027 : (mixedCheck b12027 || distinguishes numericPairs b12027) = true := by
  rw [show mixedCheck b12027 = true from (numericMixedCheck_eq b12027).symm.trans (by decide +kernel : numericMixedCheck b12027 = true), Bool.true_or]

private theorem pass12027 : (mixedCheck b12027 || distinguishes numericPairs b12027 || distinguishes area38Feature b12027) = true := by
  rw [baseline12027, Bool.true_or]

def b12028 : Bucket := ([7561, 409, 1686], [[8, 7, 6, 3, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs12028 : b12028.2.all (fun w => decide (numericShortKey w = b12028.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12028 : (mixedCheck b12028 || distinguishes numericPairs b12028) = true := by
  rw [show mixedCheck b12028 = true from (numericMixedCheck_eq b12028).symm.trans (by decide +kernel : numericMixedCheck b12028 = true), Bool.true_or]

private theorem pass12028 : (mixedCheck b12028 || distinguishes numericPairs b12028 || distinguishes area38Feature b12028) = true := by
  rw [baseline12028, Bool.true_or]

def b12029 : Bucket := ([7561, 412, 1735], [[10, 5, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs12029 : b12029.2.all (fun w => decide (numericShortKey w = b12029.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12029 : (mixedCheck b12029 || distinguishes numericPairs b12029) = true := by
  rw [show mixedCheck b12029 = true from (numericMixedCheck_eq b12029).symm.trans (by decide +kernel : numericMixedCheck b12029 = true), Bool.true_or]

private theorem pass12029 : (mixedCheck b12029 || distinguishes numericPairs b12029 || distinguishes area38Feature b12029) = true := by
  rw [baseline12029, Bool.true_or]

def b12030 : Bucket := ([7565, 417, 1764], [[9, 5, 5, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12030 : b12030.2.all (fun w => decide (numericShortKey w = b12030.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12030 : (mixedCheck b12030 || distinguishes numericPairs b12030) = true := by
  rw [show mixedCheck b12030 = true from (numericMixedCheck_eq b12030).symm.trans (by decide +kernel : numericMixedCheck b12030 = true), Bool.true_or]

private theorem pass12030 : (mixedCheck b12030 || distinguishes numericPairs b12030 || distinguishes area38Feature b12030) = true := by
  rw [baseline12030, Bool.true_or]

def b12031 : Bucket := ([7566, 412, 1703], [[9, 9, 6, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs12031 : b12031.2.all (fun w => decide (numericShortKey w = b12031.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12031 : (mixedCheck b12031 || distinguishes numericPairs b12031) = true := by
  rw [show mixedCheck b12031 = true from (numericMixedCheck_eq b12031).symm.trans (by decide +kernel : numericMixedCheck b12031 = true), Bool.true_or]

private theorem pass12031 : (mixedCheck b12031 || distinguishes numericPairs b12031 || distinguishes area38Feature b12031) = true := by
  rw [baseline12031, Bool.true_or]

def chunk93 : List Bucket := [b11904, b11905, b11906, b11907, b11908, b11909, b11910, b11911, b11912, b11913, b11914, b11915, b11916, b11917, b11918, b11919, b11920, b11921, b11922, b11923, b11924, b11925, b11926, b11927, b11928, b11929, b11930, b11931, b11932, b11933, b11934, b11935, b11936, b11937, b11938, b11939, b11940, b11941, b11942, b11943, b11944, b11945, b11946, b11947, b11948, b11949, b11950, b11951, b11952, b11953, b11954, b11955, b11956, b11957, b11958, b11959, b11960, b11961, b11962, b11963, b11964, b11965, b11966, b11967, b11968, b11969, b11970, b11971, b11972, b11973, b11974, b11975, b11976, b11977, b11978, b11979, b11980, b11981, b11982, b11983, b11984, b11985, b11986, b11987, b11988, b11989, b11990, b11991, b11992, b11993, b11994, b11995, b11996, b11997, b11998, b11999, b12000, b12001, b12002, b12003, b12004, b12005, b12006, b12007, b12008, b12009, b12010, b12011, b12012, b12013, b12014, b12015, b12016, b12017, b12018, b12019, b12020, b12021, b12022, b12023, b12024, b12025, b12026, b12027, b12028, b12029, b12030, b12031]

theorem chunk93_checks : chunk93.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes area38Feature g) = true := by
  simp only [chunk93, List.all_cons, List.all_nil, Bool.true_and, pass11904, pass11905, pass11906, pass11907, pass11908, pass11909, pass11910, pass11911, pass11912, pass11913, pass11914, pass11915, pass11916, pass11917, pass11918, pass11919, pass11920, pass11921, pass11922, pass11923, pass11924, pass11925, pass11926, pass11927, pass11928, pass11929, pass11930, pass11931, pass11932, pass11933, pass11934, pass11935, pass11936, pass11937, pass11938, pass11939, pass11940, pass11941, pass11942, pass11943, pass11944, pass11945, pass11946, pass11947, pass11948, pass11949, pass11950, pass11951, pass11952, pass11953, pass11954, pass11955, pass11956, pass11957, pass11958, pass11959, pass11960, pass11961, pass11962, pass11963, pass11964, pass11965, pass11966, pass11967, pass11968, pass11969, pass11970, pass11971, pass11972, pass11973, pass11974, pass11975, pass11976, pass11977, pass11978, pass11979, pass11980, pass11981, pass11982, pass11983, pass11984, pass11985, pass11986, pass11987, pass11988, pass11989, pass11990, pass11991, pass11992, pass11993, pass11994, pass11995, pass11996, pass11997, pass11998, pass11999, pass12000, pass12001, pass12002, pass12003, pass12004, pass12005, pass12006, pass12007, pass12008, pass12009, pass12010, pass12011, pass12012, pass12013, pass12014, pass12015, pass12016, pass12017, pass12018, pass12019, pass12020, pass12021, pass12022, pass12023, pass12024, pass12025, pass12026, pass12027, pass12028, pass12029, pass12030, pass12031]

theorem chunk93_keys : chunk93.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk93, List.all_cons, List.all_nil, Bool.true_and, hs11904, hs11905, hs11906, hs11907, hs11908, hs11909, hs11910, hs11911, hs11912, hs11913, hs11914, hs11915, hs11916, hs11917, hs11918, hs11919, hs11920, hs11921, hs11922, hs11923, hs11924, hs11925, hs11926, hs11927, hs11928, hs11929, hs11930, hs11931, hs11932, hs11933, hs11934, hs11935, hs11936, hs11937, hs11938, hs11939, hs11940, hs11941, hs11942, hs11943, hs11944, hs11945, hs11946, hs11947, hs11948, hs11949, hs11950, hs11951, hs11952, hs11953, hs11954, hs11955, hs11956, hs11957, hs11958, hs11959, hs11960, hs11961, hs11962, hs11963, hs11964, hs11965, hs11966, hs11967, hs11968, hs11969, hs11970, hs11971, hs11972, hs11973, hs11974, hs11975, hs11976, hs11977, hs11978, hs11979, hs11980, hs11981, hs11982, hs11983, hs11984, hs11985, hs11986, hs11987, hs11988, hs11989, hs11990, hs11991, hs11992, hs11993, hs11994, hs11995, hs11996, hs11997, hs11998, hs11999, hs12000, hs12001, hs12002, hs12003, hs12004, hs12005, hs12006, hs12007, hs12008, hs12009, hs12010, hs12011, hs12012, hs12013, hs12014, hs12015, hs12016, hs12017, hs12018, hs12019, hs12020, hs12021, hs12022, hs12023, hs12024, hs12025, hs12026, hs12027, hs12028, hs12029, hs12030, hs12031]

end AllDiagrams.NumericCompact38
