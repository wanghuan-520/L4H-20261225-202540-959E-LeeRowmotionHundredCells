import Area38Feature

import ListCornerPeriodComparison

import MemoKey

namespace AllDiagrams.NumericCompact38

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b12416 : Bucket := ([7985, 397, 1606], [[9, 7, 6, 5, 3, 3, 2, 2, 1], [9, 8, 6, 4, 4, 3, 2, 1, 1]])

private theorem hs12416 : b12416.2.all (fun w => decide (numericShortKey w = b12416.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12416 : (mixedCheck b12416 || distinguishes numericPairs b12416) = true := by
  rw [show mixedCheck b12416 = true from (numericMixedCheck_eq b12416).symm.trans (by decide +kernel : numericMixedCheck b12416 = true), Bool.true_or]

private theorem pass12416 : (mixedCheck b12416 || distinguishes numericPairs b12416 || distinguishes area38Feature b12416) = true := by
  rw [baseline12416, Bool.true_or]

def b12417 : Bucket := ([7985, 416, 1773], [[9, 6, 4, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12417 : b12417.2.all (fun w => decide (numericShortKey w = b12417.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12417 : (mixedCheck b12417 || distinguishes numericPairs b12417) = true := by
  rw [show mixedCheck b12417 = true from (numericMixedCheck_eq b12417).symm.trans (by decide +kernel : numericMixedCheck b12417 = true), Bool.true_or]

private theorem pass12417 : (mixedCheck b12417 || distinguishes numericPairs b12417 || distinguishes area38Feature b12417) = true := by
  rw [baseline12417, Bool.true_or]

def b12418 : Bucket := ([7985, 421, 1788], [[10, 9, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12418 : b12418.2.all (fun w => decide (numericShortKey w = b12418.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12418 : (mixedCheck b12418 || distinguishes numericPairs b12418) = true := by
  rw [show mixedCheck b12418 = true from (numericMixedCheck_eq b12418).symm.trans (by decide +kernel : numericMixedCheck b12418 = true), Bool.true_or]

private theorem pass12418 : (mixedCheck b12418 || distinguishes numericPairs b12418 || distinguishes area38Feature b12418) = true := by
  rw [baseline12418, Bool.true_or]

def b12419 : Bucket := ([7985, 423, 1809], [[9, 6, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12419 : b12419.2.all (fun w => decide (numericShortKey w = b12419.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12419 : (mixedCheck b12419 || distinguishes numericPairs b12419) = true := by
  rw [show mixedCheck b12419 = true from (numericMixedCheck_eq b12419).symm.trans (by decide +kernel : numericMixedCheck b12419 = true), Bool.true_or]

private theorem pass12419 : (mixedCheck b12419 || distinguishes numericPairs b12419 || distinguishes area38Feature b12419) = true := by
  rw [baseline12419, Bool.true_or]

def b12420 : Bucket := ([7988, 424, 1824], [[10, 8, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs12420 : b12420.2.all (fun w => decide (numericShortKey w = b12420.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12420 : (mixedCheck b12420 || distinguishes numericPairs b12420) = true := by
  rw [show mixedCheck b12420 = true from (numericMixedCheck_eq b12420).symm.trans (by decide +kernel : numericMixedCheck b12420 = true), Bool.true_or]

private theorem pass12420 : (mixedCheck b12420 || distinguishes numericPairs b12420 || distinguishes area38Feature b12420) = true := by
  rw [baseline12420, Bool.true_or]

def b12421 : Bucket := ([7989, 414, 1752], [[9, 6, 6, 3, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs12421 : b12421.2.all (fun w => decide (numericShortKey w = b12421.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12421 : (mixedCheck b12421 || distinguishes numericPairs b12421) = true := by
  rw [show mixedCheck b12421 = true from (numericMixedCheck_eq b12421).symm.trans (by decide +kernel : numericMixedCheck b12421 = true), Bool.true_or]

private theorem pass12421 : (mixedCheck b12421 || distinguishes numericPairs b12421 || distinguishes area38Feature b12421) = true := by
  rw [baseline12421, Bool.true_or]

def b12422 : Bucket := ([7994, 407, 1688], [[8, 7, 5, 5, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs12422 : b12422.2.all (fun w => decide (numericShortKey w = b12422.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12422 : (mixedCheck b12422 || distinguishes numericPairs b12422) = true := by
  rw [show mixedCheck b12422 = true from (numericMixedCheck_eq b12422).symm.trans (by decide +kernel : numericMixedCheck b12422 = true), Bool.true_or]

private theorem pass12422 : (mixedCheck b12422 || distinguishes numericPairs b12422 || distinguishes area38Feature b12422) = true := by
  rw [baseline12422, Bool.true_or]

def b12423 : Bucket := ([7995, 419, 1764], [[10, 8, 5, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs12423 : b12423.2.all (fun w => decide (numericShortKey w = b12423.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12423 : (mixedCheck b12423 || distinguishes numericPairs b12423) = true := by
  rw [show mixedCheck b12423 = true from (numericMixedCheck_eq b12423).symm.trans (by decide +kernel : numericMixedCheck b12423 = true), Bool.true_or]

private theorem pass12423 : (mixedCheck b12423 || distinguishes numericPairs b12423 || distinguishes area38Feature b12423) = true := by
  rw [baseline12423, Bool.true_or]

def b12424 : Bucket := ([7999, 411, 1735], [[9, 6, 5, 3, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs12424 : b12424.2.all (fun w => decide (numericShortKey w = b12424.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12424 : (mixedCheck b12424 || distinguishes numericPairs b12424) = true := by
  rw [show mixedCheck b12424 = true from (numericMixedCheck_eq b12424).symm.trans (by decide +kernel : numericMixedCheck b12424 = true), Bool.true_or]

private theorem pass12424 : (mixedCheck b12424 || distinguishes numericPairs b12424 || distinguishes area38Feature b12424) = true := by
  rw [baseline12424, Bool.true_or]

def b12425 : Bucket := ([7999, 422, 1809], [[9, 6, 5, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12425 : b12425.2.all (fun w => decide (numericShortKey w = b12425.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12425 : (mixedCheck b12425 || distinguishes numericPairs b12425) = true := by
  rw [show mixedCheck b12425 = true from (numericMixedCheck_eq b12425).symm.trans (by decide +kernel : numericMixedCheck b12425 = true), Bool.true_or]

private theorem pass12425 : (mixedCheck b12425 || distinguishes numericPairs b12425 || distinguishes area38Feature b12425) = true := by
  rw [baseline12425, Bool.true_or]

def b12426 : Bucket := ([8000, 406, 1691], [[9, 7, 6, 5, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs12426 : b12426.2.all (fun w => decide (numericShortKey w = b12426.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12426 : (mixedCheck b12426 || distinguishes numericPairs b12426) = true := by
  rw [show mixedCheck b12426 = true from (numericMixedCheck_eq b12426).symm.trans (by decide +kernel : numericMixedCheck b12426 = true), Bool.true_or]

private theorem pass12426 : (mixedCheck b12426 || distinguishes numericPairs b12426 || distinguishes area38Feature b12426) = true := by
  rw [baseline12426, Bool.true_or]

def b12427 : Bucket := ([8000, 436, 1912], [[13, 6, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1], [13, 6, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12427 : b12427.2.all (fun w => decide (numericShortKey w = b12427.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12427 : (mixedCheck b12427 || distinguishes numericPairs b12427) = true := by
  rw [show mixedCheck b12427 = true from (numericMixedCheck_eq b12427).symm.trans (by decide +kernel : numericMixedCheck b12427 = true), Bool.true_or]

private theorem pass12427 : (mixedCheck b12427 || distinguishes numericPairs b12427 || distinguishes area38Feature b12427) = true := by
  rw [baseline12427, Bool.true_or]

def b12428 : Bucket := ([8001, 408, 1698], [[9, 8, 6, 4, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs12428 : b12428.2.all (fun w => decide (numericShortKey w = b12428.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12428 : (mixedCheck b12428 || distinguishes numericPairs b12428) = true := by
  rw [show mixedCheck b12428 = true from (numericMixedCheck_eq b12428).symm.trans (by decide +kernel : numericMixedCheck b12428 = true), Bool.true_or]

private theorem pass12428 : (mixedCheck b12428 || distinguishes numericPairs b12428 || distinguishes area38Feature b12428) = true := by
  rw [baseline12428, Bool.true_or]

def b12429 : Bucket := ([8002, 414, 1748], [[10, 7, 4, 3, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs12429 : b12429.2.all (fun w => decide (numericShortKey w = b12429.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12429 : (mixedCheck b12429 || distinguishes numericPairs b12429) = true := by
  rw [show mixedCheck b12429 = true from (numericMixedCheck_eq b12429).symm.trans (by decide +kernel : numericMixedCheck b12429 = true), Bool.true_or]

private theorem pass12429 : (mixedCheck b12429 || distinguishes numericPairs b12429 || distinguishes area38Feature b12429) = true := by
  rw [baseline12429, Bool.true_or]

def b12430 : Bucket := ([8002, 418, 1787], [[11, 6, 5, 3, 3, 3, 3, 1, 1, 1, 1], [11, 7, 7, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs12430 : b12430.2.all (fun w => decide (numericShortKey w = b12430.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12430 : (mixedCheck b12430 || distinguishes numericPairs b12430) = true := by
  rw [show mixedCheck b12430 = true from (numericMixedCheck_eq b12430).symm.trans (by decide +kernel : numericMixedCheck b12430 = true), Bool.true_or]

private theorem pass12430 : (mixedCheck b12430 || distinguishes numericPairs b12430 || distinguishes area38Feature b12430) = true := by
  rw [baseline12430, Bool.true_or]

def b12431 : Bucket := ([8006, 401, 1649], [[9, 6, 6, 5, 3, 3, 2, 2, 1, 1]])

private theorem hs12431 : b12431.2.all (fun w => decide (numericShortKey w = b12431.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12431 : (mixedCheck b12431 || distinguishes numericPairs b12431) = true := by
  rw [show mixedCheck b12431 = true from (numericMixedCheck_eq b12431).symm.trans (by decide +kernel : numericMixedCheck b12431 = true), Bool.true_or]

private theorem pass12431 : (mixedCheck b12431 || distinguishes numericPairs b12431 || distinguishes area38Feature b12431) = true := by
  rw [baseline12431, Bool.true_or]

def b12432 : Bucket := ([8006, 416, 1778], [[10, 6, 4, 4, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs12432 : b12432.2.all (fun w => decide (numericShortKey w = b12432.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12432 : (mixedCheck b12432 || distinguishes numericPairs b12432) = true := by
  rw [show mixedCheck b12432 = true from (numericMixedCheck_eq b12432).symm.trans (by decide +kernel : numericMixedCheck b12432 = true), Bool.true_or]

private theorem pass12432 : (mixedCheck b12432 || distinguishes numericPairs b12432 || distinguishes area38Feature b12432) = true := by
  rw [baseline12432, Bool.true_or]

def b12433 : Bucket := ([8007, 423, 1798], [[10, 9, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12433 : b12433.2.all (fun w => decide (numericShortKey w = b12433.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12433 : (mixedCheck b12433 || distinguishes numericPairs b12433) = true := by
  rw [show mixedCheck b12433 = true from (numericMixedCheck_eq b12433).symm.trans (by decide +kernel : numericMixedCheck b12433 = true), Bool.true_or]

private theorem pass12433 : (mixedCheck b12433 || distinguishes numericPairs b12433 || distinguishes area38Feature b12433) = true := by
  rw [baseline12433, Bool.true_or]

def b12434 : Bucket := ([8009, 414, 1739], [[9, 8, 5, 5, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12434 : b12434.2.all (fun w => decide (numericShortKey w = b12434.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12434 : (mixedCheck b12434 || distinguishes numericPairs b12434) = true := by
  rw [show mixedCheck b12434 = true from (numericMixedCheck_eq b12434).symm.trans (by decide +kernel : numericMixedCheck b12434 = true), Bool.true_or]

private theorem pass12434 : (mixedCheck b12434 || distinguishes numericPairs b12434 || distinguishes area38Feature b12434) = true := by
  rw [baseline12434, Bool.true_or]

def b12435 : Bucket := ([8010, 422, 1794], [[9, 8, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12435 : b12435.2.all (fun w => decide (numericShortKey w = b12435.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12435 : (mixedCheck b12435 || distinguishes numericPairs b12435) = true := by
  rw [show mixedCheck b12435 = true from (numericMixedCheck_eq b12435).symm.trans (by decide +kernel : numericMixedCheck b12435 = true), Bool.true_or]

private theorem pass12435 : (mixedCheck b12435 || distinguishes numericPairs b12435 || distinguishes area38Feature b12435) = true := by
  rw [baseline12435, Bool.true_or]

def b12436 : Bucket := ([8010, 429, 1864], [[10, 7, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12436 : b12436.2.all (fun w => decide (numericShortKey w = b12436.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12436 : (mixedCheck b12436 || distinguishes numericPairs b12436) = true := by
  rw [show mixedCheck b12436 = true from (numericMixedCheck_eq b12436).symm.trans (by decide +kernel : numericMixedCheck b12436 = true), Bool.true_or]

private theorem pass12436 : (mixedCheck b12436 || distinguishes numericPairs b12436 || distinguishes area38Feature b12436) = true := by
  rw [baseline12436, Bool.true_or]

def b12437 : Bucket := ([8010, 429, 1875], [[12, 6, 5, 3, 3, 3, 1, 1, 1, 1, 1, 1], [12, 6, 6, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12437 : b12437.2.all (fun w => decide (numericShortKey w = b12437.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12437 : (mixedCheck b12437 || distinguishes numericPairs b12437) = true := by
  rw [show mixedCheck b12437 = true from (numericMixedCheck_eq b12437).symm.trans (by decide +kernel : numericMixedCheck b12437 = true), Bool.true_or]

private theorem pass12437 : (mixedCheck b12437 || distinguishes numericPairs b12437 || distinguishes area38Feature b12437) = true := by
  rw [baseline12437, Bool.true_or]

def b12438 : Bucket := ([8012, 407, 1677], [[8, 8, 5, 4, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs12438 : b12438.2.all (fun w => decide (numericShortKey w = b12438.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12438 : (mixedCheck b12438 || distinguishes numericPairs b12438) = true := by
  rw [show mixedCheck b12438 = true from (numericMixedCheck_eq b12438).symm.trans (by decide +kernel : numericMixedCheck b12438 = true), Bool.true_or]

private theorem pass12438 : (mixedCheck b12438 || distinguishes numericPairs b12438 || distinguishes area38Feature b12438) = true := by
  rw [baseline12438, Bool.true_or]

def b12439 : Bucket := ([8014, 436, 1906], [[12, 7, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12439 : b12439.2.all (fun w => decide (numericShortKey w = b12439.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12439 : (mixedCheck b12439 || distinguishes numericPairs b12439) = true := by
  rw [show mixedCheck b12439 = true from (numericMixedCheck_eq b12439).symm.trans (by decide +kernel : numericMixedCheck b12439 = true), Bool.true_or]

private theorem pass12439 : (mixedCheck b12439 || distinguishes numericPairs b12439 || distinguishes area38Feature b12439) = true := by
  rw [baseline12439, Bool.true_or]

def b12440 : Bucket := ([8015, 407, 1672], [[9, 9, 5, 4, 3, 3, 2, 1, 1, 1]])

private theorem hs12440 : b12440.2.all (fun w => decide (numericShortKey w = b12440.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12440 : (mixedCheck b12440 || distinguishes numericPairs b12440) = true := by
  rw [show mixedCheck b12440 = true from (numericMixedCheck_eq b12440).symm.trans (by decide +kernel : numericMixedCheck b12440 = true), Bool.true_or]

private theorem pass12440 : (mixedCheck b12440 || distinguishes numericPairs b12440 || distinguishes area38Feature b12440) = true := by
  rw [baseline12440, Bool.true_or]

def b12441 : Bucket := ([8015, 409, 1681], [[9, 9, 5, 4, 3, 2, 2, 2, 1, 1]])

private theorem hs12441 : b12441.2.all (fun w => decide (numericShortKey w = b12441.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12441 : (mixedCheck b12441 || distinguishes numericPairs b12441) = true := by
  rw [show mixedCheck b12441 = true from (numericMixedCheck_eq b12441).symm.trans (by decide +kernel : numericMixedCheck b12441 = true), Bool.true_or]

private theorem pass12441 : (mixedCheck b12441 || distinguishes numericPairs b12441 || distinguishes area38Feature b12441) = true := by
  rw [baseline12441, Bool.true_or]

def b12442 : Bucket := ([8015, 416, 1758], [[10, 9, 6, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs12442 : b12442.2.all (fun w => decide (numericShortKey w = b12442.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12442 : (mixedCheck b12442 || distinguishes numericPairs b12442) = true := by
  rw [show mixedCheck b12442 = true from (numericMixedCheck_eq b12442).symm.trans (by decide +kernel : numericMixedCheck b12442 = true), Bool.true_or]

private theorem pass12442 : (mixedCheck b12442 || distinguishes numericPairs b12442 || distinguishes area38Feature b12442) = true := by
  rw [baseline12442, Bool.true_or]

def b12443 : Bucket := ([8015, 424, 1837], [[11, 7, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12443 : b12443.2.all (fun w => decide (numericShortKey w = b12443.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12443 : (mixedCheck b12443 || distinguishes numericPairs b12443) = true := by
  rw [show mixedCheck b12443 = true from (numericMixedCheck_eq b12443).symm.trans (by decide +kernel : numericMixedCheck b12443 = true), Bool.true_or]

private theorem pass12443 : (mixedCheck b12443 || distinguishes numericPairs b12443 || distinguishes area38Feature b12443) = true := by
  rw [baseline12443, Bool.true_or]

def b12444 : Bucket := ([8015, 428, 1856], [[11, 6, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs12444 : b12444.2.all (fun w => decide (numericShortKey w = b12444.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12444 : (mixedCheck b12444 || distinguishes numericPairs b12444) = true := by
  rw [show mixedCheck b12444 = true from (numericMixedCheck_eq b12444).symm.trans (by decide +kernel : numericMixedCheck b12444 = true), Bool.true_or]

private theorem pass12444 : (mixedCheck b12444 || distinguishes numericPairs b12444 || distinguishes area38Feature b12444) = true := by
  rw [baseline12444, Bool.true_or]

def b12445 : Bucket := ([8016, 399, 1630], [[8, 6, 5, 4, 4, 3, 2, 2, 2, 1, 1]])

private theorem hs12445 : b12445.2.all (fun w => decide (numericShortKey w = b12445.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12445 : (mixedCheck b12445 || distinguishes numericPairs b12445) = true := by
  rw [show mixedCheck b12445 = true from (numericMixedCheck_eq b12445).symm.trans (by decide +kernel : numericMixedCheck b12445 = true), Bool.true_or]

private theorem pass12445 : (mixedCheck b12445 || distinguishes numericPairs b12445 || distinguishes area38Feature b12445) = true := by
  rw [baseline12445, Bool.true_or]

def b12446 : Bucket := ([8016, 412, 1717], [[9, 7, 6, 3, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs12446 : b12446.2.all (fun w => decide (numericShortKey w = b12446.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12446 : (mixedCheck b12446 || distinguishes numericPairs b12446) = true := by
  rw [show mixedCheck b12446 = true from (numericMixedCheck_eq b12446).symm.trans (by decide +kernel : numericMixedCheck b12446 = true), Bool.true_or]

private theorem pass12446 : (mixedCheck b12446 || distinguishes numericPairs b12446 || distinguishes area38Feature b12446) = true := by
  rw [baseline12446, Bool.true_or]

def b12447 : Bucket := ([8019, 397, 1608], [[9, 7, 6, 4, 4, 3, 2, 2, 1], [9, 8, 6, 5, 3, 3, 2, 1, 1]])

private theorem hs12447 : b12447.2.all (fun w => decide (numericShortKey w = b12447.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12447 : (mixedCheck b12447 || distinguishes numericPairs b12447) = true := by
  rw [show mixedCheck b12447 = true from (numericMixedCheck_eq b12447).symm.trans (by decide +kernel : numericMixedCheck b12447 = true), Bool.true_or]

private theorem pass12447 : (mixedCheck b12447 || distinguishes numericPairs b12447 || distinguishes area38Feature b12447) = true := by
  rw [baseline12447, Bool.true_or]

def b12448 : Bucket := ([8020, 404, 1675], [[9, 7, 6, 5, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs12448 : b12448.2.all (fun w => decide (numericShortKey w = b12448.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12448 : (mixedCheck b12448 || distinguishes numericPairs b12448) = true := by
  rw [show mixedCheck b12448 = true from (numericMixedCheck_eq b12448).symm.trans (by decide +kernel : numericMixedCheck b12448 = true), Bool.true_or]

private theorem pass12448 : (mixedCheck b12448 || distinguishes numericPairs b12448 || distinguishes area38Feature b12448) = true := by
  rw [baseline12448, Bool.true_or]

def b12449 : Bucket := ([8020, 414, 1726], [[9, 8, 5, 3, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs12449 : b12449.2.all (fun w => decide (numericShortKey w = b12449.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12449 : (mixedCheck b12449 || distinguishes numericPairs b12449) = true := by
  rw [show mixedCheck b12449 = true from (numericMixedCheck_eq b12449).symm.trans (by decide +kernel : numericMixedCheck b12449 = true), Bool.true_or]

private theorem pass12449 : (mixedCheck b12449 || distinguishes numericPairs b12449 || distinguishes area38Feature b12449) = true := by
  rw [baseline12449, Bool.true_or]

def b12450 : Bucket := ([8021, 416, 1774], [[10, 6, 4, 3, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs12450 : b12450.2.all (fun w => decide (numericShortKey w = b12450.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12450 : (mixedCheck b12450 || distinguishes numericPairs b12450) = true := by
  rw [show mixedCheck b12450 = true from (numericMixedCheck_eq b12450).symm.trans (by decide +kernel : numericMixedCheck b12450 = true), Bool.true_or]

private theorem pass12450 : (mixedCheck b12450 || distinguishes numericPairs b12450 || distinguishes area38Feature b12450) = true := by
  rw [baseline12450, Bool.true_or]

def b12451 : Bucket := ([8022, 424, 1830], [[10, 6, 6, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12451 : b12451.2.all (fun w => decide (numericShortKey w = b12451.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12451 : (mixedCheck b12451 || distinguishes numericPairs b12451) = true := by
  rw [show mixedCheck b12451 = true from (numericMixedCheck_eq b12451).symm.trans (by decide +kernel : numericMixedCheck b12451 = true), Bool.true_or]

private theorem pass12451 : (mixedCheck b12451 || distinguishes numericPairs b12451 || distinguishes area38Feature b12451) = true := by
  rw [baseline12451, Bool.true_or]

def b12452 : Bucket := ([8024, 408, 1698], [[8, 6, 5, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12452 : b12452.2.all (fun w => decide (numericShortKey w = b12452.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12452 : (mixedCheck b12452 || distinguishes numericPairs b12452) = true := by
  rw [show mixedCheck b12452 = true from (numericMixedCheck_eq b12452).symm.trans (by decide +kernel : numericMixedCheck b12452 = true), Bool.true_or]

private theorem pass12452 : (mixedCheck b12452 || distinguishes numericPairs b12452 || distinguishes area38Feature b12452) = true := by
  rw [baseline12452, Bool.true_or]

def b12453 : Bucket := ([8025, 431, 1879], [[11, 6, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12453 : b12453.2.all (fun w => decide (numericShortKey w = b12453.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12453 : (mixedCheck b12453 || distinguishes numericPairs b12453) = true := by
  rw [show mixedCheck b12453 = true from (numericMixedCheck_eq b12453).symm.trans (by decide +kernel : numericMixedCheck b12453 = true), Bool.true_or]

private theorem pass12453 : (mixedCheck b12453 || distinguishes numericPairs b12453 || distinguishes area38Feature b12453) = true := by
  rw [baseline12453, Bool.true_or]

def b12454 : Bucket := ([8026, 416, 1771], [[10, 6, 6, 5, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12454 : b12454.2.all (fun w => decide (numericShortKey w = b12454.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12454 : (mixedCheck b12454 || distinguishes numericPairs b12454) = true := by
  rw [show mixedCheck b12454 = true from (numericMixedCheck_eq b12454).symm.trans (by decide +kernel : numericMixedCheck b12454 = true), Bool.true_or]

private theorem pass12454 : (mixedCheck b12454 || distinguishes numericPairs b12454 || distinguishes area38Feature b12454) = true := by
  rw [baseline12454, Bool.true_or]

def b12455 : Bucket := ([8027, 400, 1637], [[9, 7, 7, 5, 3, 2, 2, 1, 1, 1]])

private theorem hs12455 : b12455.2.all (fun w => decide (numericShortKey w = b12455.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12455 : (mixedCheck b12455 || distinguishes numericPairs b12455) = true := by
  rw [show mixedCheck b12455 = true from (numericMixedCheck_eq b12455).symm.trans (by decide +kernel : numericMixedCheck b12455 = true), Bool.true_or]

private theorem pass12455 : (mixedCheck b12455 || distinguishes numericPairs b12455 || distinguishes area38Feature b12455) = true := by
  rw [baseline12455, Bool.true_or]

def b12456 : Bucket := ([8027, 405, 1664], [[9, 7, 5, 5, 3, 2, 2, 2, 2, 1]])

private theorem hs12456 : b12456.2.all (fun w => decide (numericShortKey w = b12456.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12456 : (mixedCheck b12456 || distinguishes numericPairs b12456) = true := by
  rw [show mixedCheck b12456 = true from (numericMixedCheck_eq b12456).symm.trans (by decide +kernel : numericMixedCheck b12456 = true), Bool.true_or]

private theorem pass12456 : (mixedCheck b12456 || distinguishes numericPairs b12456 || distinguishes area38Feature b12456) = true := by
  rw [baseline12456, Bool.true_or]

def b12457 : Bucket := ([8027, 415, 1770], [[11, 6, 5, 5, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs12457 : b12457.2.all (fun w => decide (numericShortKey w = b12457.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12457 : (mixedCheck b12457 || distinguishes numericPairs b12457) = true := by
  rw [show mixedCheck b12457 = true from (numericMixedCheck_eq b12457).symm.trans (by decide +kernel : numericMixedCheck b12457 = true), Bool.true_or]

private theorem pass12457 : (mixedCheck b12457 || distinguishes numericPairs b12457 || distinguishes area38Feature b12457) = true := by
  rw [baseline12457, Bool.true_or]

def b12458 : Bucket := ([8027, 417, 1781], [[11, 6, 4, 4, 3, 3, 3, 1, 1, 1, 1], [11, 7, 7, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12458 : b12458.2.all (fun w => decide (numericShortKey w = b12458.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12458 : (mixedCheck b12458 || distinguishes numericPairs b12458) = true := by
  rw [show mixedCheck b12458 = true from (numericMixedCheck_eq b12458).symm.trans (by decide +kernel : numericMixedCheck b12458 = true), Bool.true_or]

private theorem pass12458 : (mixedCheck b12458 || distinguishes numericPairs b12458 || distinguishes area38Feature b12458) = true := by
  rw [baseline12458, Bool.true_or]

def b12459 : Bucket := ([8027, 425, 1840], [[11, 8, 5, 4, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12459 : b12459.2.all (fun w => decide (numericShortKey w = b12459.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12459 : (mixedCheck b12459 || distinguishes numericPairs b12459) = true := by
  rw [show mixedCheck b12459 = true from (numericMixedCheck_eq b12459).symm.trans (by decide +kernel : numericMixedCheck b12459 = true), Bool.true_or]

private theorem pass12459 : (mixedCheck b12459 || distinguishes numericPairs b12459 || distinguishes area38Feature b12459) = true := by
  rw [baseline12459, Bool.true_or]

def b12460 : Bucket := ([8028, 413, 1750], [[9, 7, 4, 4, 4, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs12460 : b12460.2.all (fun w => decide (numericShortKey w = b12460.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12460 : (mixedCheck b12460 || distinguishes numericPairs b12460) = true := by
  rw [show mixedCheck b12460 = true from (numericMixedCheck_eq b12460).symm.trans (by decide +kernel : numericMixedCheck b12460 = true), Bool.true_or]

private theorem pass12460 : (mixedCheck b12460 || distinguishes numericPairs b12460 || distinguishes area38Feature b12460) = true := by
  rw [baseline12460, Bool.true_or]

def b12461 : Bucket := ([8030, 408, 1706], [[9, 7, 4, 4, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs12461 : b12461.2.all (fun w => decide (numericShortKey w = b12461.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12461 : (mixedCheck b12461 || distinguishes numericPairs b12461) = true := by
  rw [show mixedCheck b12461 = true from (numericMixedCheck_eq b12461).symm.trans (by decide +kernel : numericMixedCheck b12461 = true), Bool.true_or]

private theorem pass12461 : (mixedCheck b12461 || distinguishes numericPairs b12461 || distinguishes area38Feature b12461) = true := by
  rw [baseline12461, Bool.true_or]

def b12462 : Bucket := ([8031, 409, 1703], [[10, 6, 5, 5, 3, 2, 2, 2, 2, 1], [10, 9, 5, 4, 4, 2, 1, 1, 1, 1]])

private theorem hs12462 : b12462.2.all (fun w => decide (numericShortKey w = b12462.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12462 : (mixedCheck b12462 || distinguishes numericPairs b12462) = true := by
  rw [show mixedCheck b12462 = true from (numericMixedCheck_eq b12462).symm.trans (by decide +kernel : numericMixedCheck b12462 = true), Bool.true_or]

private theorem pass12462 : (mixedCheck b12462 || distinguishes numericPairs b12462 || distinguishes area38Feature b12462) = true := by
  rw [baseline12462, Bool.true_or]

def b12463 : Bucket := ([8032, 420, 1810], [[10, 5, 4, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12463 : b12463.2.all (fun w => decide (numericShortKey w = b12463.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12463 : (mixedCheck b12463 || distinguishes numericPairs b12463) = true := by
  rw [show mixedCheck b12463 = true from (numericMixedCheck_eq b12463).symm.trans (by decide +kernel : numericMixedCheck b12463 = true), Bool.true_or]

private theorem pass12463 : (mixedCheck b12463 || distinguishes numericPairs b12463 || distinguishes area38Feature b12463) = true := by
  rw [baseline12463, Bool.true_or]

def b12464 : Bucket := ([8033, 423, 1817], [[9, 6, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12464 : b12464.2.all (fun w => decide (numericShortKey w = b12464.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12464 : (mixedCheck b12464 || distinguishes numericPairs b12464) = true := by
  rw [show mixedCheck b12464 = true from (numericMixedCheck_eq b12464).symm.trans (by decide +kernel : numericMixedCheck b12464 = true), Bool.true_or]

private theorem pass12464 : (mixedCheck b12464 || distinguishes numericPairs b12464 || distinguishes area38Feature b12464) = true := by
  rw [baseline12464, Bool.true_or]

def b12465 : Bucket := ([8034, 412, 1738], [[9, 7, 5, 4, 4, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs12465 : b12465.2.all (fun w => decide (numericShortKey w = b12465.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12465 : (mixedCheck b12465 || distinguishes numericPairs b12465) = true := by
  rw [show mixedCheck b12465 = true from (numericMixedCheck_eq b12465).symm.trans (by decide +kernel : numericMixedCheck b12465 = true), Bool.true_or]

private theorem pass12465 : (mixedCheck b12465 || distinguishes numericPairs b12465 || distinguishes area38Feature b12465) = true := by
  rw [baseline12465, Bool.true_or]

def b12466 : Bucket := ([8035, 425, 1828], [[10, 7, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs12466 : b12466.2.all (fun w => decide (numericShortKey w = b12466.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12466 : (mixedCheck b12466 || distinguishes numericPairs b12466) = true := by
  rw [show mixedCheck b12466 = true from (numericMixedCheck_eq b12466).symm.trans (by decide +kernel : numericMixedCheck b12466 = true), Bool.true_or]

private theorem pass12466 : (mixedCheck b12466 || distinguishes numericPairs b12466 || distinguishes area38Feature b12466) = true := by
  rw [baseline12466, Bool.true_or]

def b12467 : Bucket := ([8035, 427, 1834], [[11, 9, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12467 : b12467.2.all (fun w => decide (numericShortKey w = b12467.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12467 : (mixedCheck b12467 || distinguishes numericPairs b12467) = true := by
  rw [show mixedCheck b12467 = true from (numericMixedCheck_eq b12467).symm.trans (by decide +kernel : numericMixedCheck b12467 = true), Bool.true_or]

private theorem pass12467 : (mixedCheck b12467 || distinguishes numericPairs b12467 || distinguishes area38Feature b12467) = true := by
  rw [baseline12467, Bool.true_or]

def b12468 : Bucket := ([8036, 404, 1658], [[9, 8, 5, 4, 3, 3, 3, 1, 1, 1]])

private theorem hs12468 : b12468.2.all (fun w => decide (numericShortKey w = b12468.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12468 : (mixedCheck b12468 || distinguishes numericPairs b12468) = true := by
  rw [show mixedCheck b12468 = true from (numericMixedCheck_eq b12468).symm.trans (by decide +kernel : numericMixedCheck b12468 = true), Bool.true_or]

private theorem pass12468 : (mixedCheck b12468 || distinguishes numericPairs b12468 || distinguishes area38Feature b12468) = true := by
  rw [baseline12468, Bool.true_or]

def b12469 : Bucket := ([8039, 403, 1664], [[9, 8, 5, 5, 4, 2, 2, 1, 1, 1]])

private theorem hs12469 : b12469.2.all (fun w => decide (numericShortKey w = b12469.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12469 : (mixedCheck b12469 || distinguishes numericPairs b12469) = true := by
  rw [show mixedCheck b12469 = true from (numericMixedCheck_eq b12469).symm.trans (by decide +kernel : numericMixedCheck b12469 = true), Bool.true_or]

private theorem pass12469 : (mixedCheck b12469 || distinguishes numericPairs b12469 || distinguishes area38Feature b12469) = true := by
  rw [baseline12469, Bool.true_or]

def b12470 : Bucket := ([8040, 415, 1771], [[9, 5, 5, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12470 : b12470.2.all (fun w => decide (numericShortKey w = b12470.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12470 : (mixedCheck b12470 || distinguishes numericPairs b12470) = true := by
  rw [show mixedCheck b12470 = true from (numericMixedCheck_eq b12470).symm.trans (by decide +kernel : numericMixedCheck b12470 = true), Bool.true_or]

private theorem pass12470 : (mixedCheck b12470 || distinguishes numericPairs b12470 || distinguishes area38Feature b12470) = true := by
  rw [baseline12470, Bool.true_or]

def b12471 : Bucket := ([8040, 430, 1880], [[12, 6, 6, 3, 2, 2, 2, 1, 1, 1, 1, 1], [12, 7, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs12471 : b12471.2.all (fun w => decide (numericShortKey w = b12471.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12471 : (mixedCheck b12471 || distinguishes numericPairs b12471) = true := by
  rw [show mixedCheck b12471 = true from (numericMixedCheck_eq b12471).symm.trans (by decide +kernel : numericMixedCheck b12471 = true), Bool.true_or]

private theorem pass12471 : (mixedCheck b12471 || distinguishes numericPairs b12471 || distinguishes area38Feature b12471) = true := by
  rw [baseline12471, Bool.true_or]

def b12472 : Bucket := ([8042, 409, 1710], [[9, 7, 5, 3, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs12472 : b12472.2.all (fun w => decide (numericShortKey w = b12472.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12472 : (mixedCheck b12472 || distinguishes numericPairs b12472) = true := by
  rw [show mixedCheck b12472 = true from (numericMixedCheck_eq b12472).symm.trans (by decide +kernel : numericMixedCheck b12472 = true), Bool.true_or]

private theorem pass12472 : (mixedCheck b12472 || distinguishes numericPairs b12472 || distinguishes area38Feature b12472) = true := by
  rw [baseline12472, Bool.true_or]

def b12473 : Bucket := ([8043, 409, 1710], [[10, 7, 4, 4, 3, 3, 3, 2, 1, 1], [10, 8, 7, 4, 2, 2, 2, 1, 1, 1]])

private theorem hs12473 : b12473.2.all (fun w => decide (numericShortKey w = b12473.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12473 : (mixedCheck b12473 || distinguishes numericPairs b12473) = true := by
  rw [show mixedCheck b12473 = true from (numericMixedCheck_eq b12473).symm.trans (by decide +kernel : numericMixedCheck b12473 = true), Bool.true_or]

private theorem pass12473 : (mixedCheck b12473 || distinguishes numericPairs b12473 || distinguishes area38Feature b12473) = true := by
  rw [baseline12473, Bool.true_or]

def b12474 : Bucket := ([8046, 414, 1751], [[10, 7, 7, 4, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs12474 : b12474.2.all (fun w => decide (numericShortKey w = b12474.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12474 : (mixedCheck b12474 || distinguishes numericPairs b12474) = true := by
  rw [show mixedCheck b12474 = true from (numericMixedCheck_eq b12474).symm.trans (by decide +kernel : numericMixedCheck b12474 = true), Bool.true_or]

private theorem pass12474 : (mixedCheck b12474 || distinguishes numericPairs b12474 || distinguishes area38Feature b12474) = true := by
  rw [baseline12474, Bool.true_or]

def b12475 : Bucket := ([8047, 424, 1814], [[9, 7, 5, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12475 : b12475.2.all (fun w => decide (numericShortKey w = b12475.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12475 : (mixedCheck b12475 || distinguishes numericPairs b12475) = true := by
  rw [show mixedCheck b12475 = true from (numericMixedCheck_eq b12475).symm.trans (by decide +kernel : numericMixedCheck b12475 = true), Bool.true_or]

private theorem pass12475 : (mixedCheck b12475 || distinguishes numericPairs b12475 || distinguishes area38Feature b12475) = true := by
  rw [baseline12475, Bool.true_or]

def b12476 : Bucket := ([8048, 415, 1752], [[10, 9, 6, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12476 : b12476.2.all (fun w => decide (numericShortKey w = b12476.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12476 : (mixedCheck b12476 || distinguishes numericPairs b12476) = true := by
  rw [show mixedCheck b12476 = true from (numericMixedCheck_eq b12476).symm.trans (by decide +kernel : numericMixedCheck b12476 = true), Bool.true_or]

private theorem pass12476 : (mixedCheck b12476 || distinguishes numericPairs b12476 || distinguishes area38Feature b12476) = true := by
  rw [baseline12476, Bool.true_or]

def b12477 : Bucket := ([8048, 424, 1815], [[9, 6, 5, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12477 : b12477.2.all (fun w => decide (numericShortKey w = b12477.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12477 : (mixedCheck b12477 || distinguishes numericPairs b12477) = true := by
  rw [show mixedCheck b12477 = true from (numericMixedCheck_eq b12477).symm.trans (by decide +kernel : numericMixedCheck b12477 = true), Bool.true_or]

private theorem pass12477 : (mixedCheck b12477 || distinguishes numericPairs b12477 || distinguishes area38Feature b12477) = true := by
  rw [baseline12477, Bool.true_or]

def b12478 : Bucket := ([8049, 413, 1726], [[10, 7, 6, 3, 3, 2, 2, 2, 2, 1], [10, 9, 5, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs12478 : b12478.2.all (fun w => decide (numericShortKey w = b12478.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12478 : (mixedCheck b12478 || distinguishes numericPairs b12478) = true := by
  rw [show mixedCheck b12478 = true from (numericMixedCheck_eq b12478).symm.trans (by decide +kernel : numericMixedCheck b12478 = true), Bool.true_or]

private theorem pass12478 : (mixedCheck b12478 || distinguishes numericPairs b12478 || distinguishes area38Feature b12478) = true := by
  rw [baseline12478, Bool.true_or]

def b12479 : Bucket := ([8055, 427, 1836], [[10, 8, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12479 : b12479.2.all (fun w => decide (numericShortKey w = b12479.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12479 : (mixedCheck b12479 || distinguishes numericPairs b12479) = true := by
  rw [show mixedCheck b12479 = true from (numericMixedCheck_eq b12479).symm.trans (by decide +kernel : numericMixedCheck b12479 = true), Bool.true_or]

private theorem pass12479 : (mixedCheck b12479 || distinguishes numericPairs b12479 || distinguishes area38Feature b12479) = true := by
  rw [baseline12479, Bool.true_or]

def b12480 : Bucket := ([8055, 427, 1860], [[11, 5, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12480 : b12480.2.all (fun w => decide (numericShortKey w = b12480.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12480 : (mixedCheck b12480 || distinguishes numericPairs b12480) = true := by
  rw [show mixedCheck b12480 = true from (numericMixedCheck_eq b12480).symm.trans (by decide +kernel : numericMixedCheck b12480 = true), Bool.true_or]

private theorem pass12480 : (mixedCheck b12480 || distinguishes numericPairs b12480 || distinguishes area38Feature b12480) = true := by
  rw [baseline12480, Bool.true_or]

def b12481 : Bucket := ([8056, 401, 1627], [[9, 8, 6, 4, 3, 3, 2, 2, 1]])

private theorem hs12481 : b12481.2.all (fun w => decide (numericShortKey w = b12481.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12481 : (mixedCheck b12481 || distinguishes numericPairs b12481) = true := by
  rw [show mixedCheck b12481 = true from (numericMixedCheck_eq b12481).symm.trans (by decide +kernel : numericMixedCheck b12481 = true), Bool.true_or]

private theorem pass12481 : (mixedCheck b12481 || distinguishes numericPairs b12481 || distinguishes area38Feature b12481) = true := by
  rw [baseline12481, Bool.true_or]

def b12482 : Bucket := ([8057, 410, 1715], [[8, 6, 5, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12482 : b12482.2.all (fun w => decide (numericShortKey w = b12482.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12482 : (mixedCheck b12482 || distinguishes numericPairs b12482) = true := by
  rw [show mixedCheck b12482 = true from (numericMixedCheck_eq b12482).symm.trans (by decide +kernel : numericMixedCheck b12482 = true), Bool.true_or]

private theorem pass12482 : (mixedCheck b12482 || distinguishes numericPairs b12482 || distinguishes area38Feature b12482) = true := by
  rw [baseline12482, Bool.true_or]

def b12483 : Bucket := ([8058, 419, 1786], [[9, 6, 6, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12483 : b12483.2.all (fun w => decide (numericShortKey w = b12483.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12483 : (mixedCheck b12483 || distinguishes numericPairs b12483) = true := by
  rw [show mixedCheck b12483 = true from (numericMixedCheck_eq b12483).symm.trans (by decide +kernel : numericMixedCheck b12483 = true), Bool.true_or]

private theorem pass12483 : (mixedCheck b12483 || distinguishes numericPairs b12483 || distinguishes area38Feature b12483) = true := by
  rw [baseline12483, Bool.true_or]

def b12484 : Bucket := ([8058, 422, 1822], [[11, 5, 4, 4, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs12484 : b12484.2.all (fun w => decide (numericShortKey w = b12484.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12484 : (mixedCheck b12484 || distinguishes numericPairs b12484) = true := by
  rw [show mixedCheck b12484 = true from (numericMixedCheck_eq b12484).symm.trans (by decide +kernel : numericMixedCheck b12484 = true), Bool.true_or]

private theorem pass12484 : (mixedCheck b12484 || distinguishes numericPairs b12484 || distinguishes area38Feature b12484) = true := by
  rw [baseline12484, Bool.true_or]

def b12485 : Bucket := ([8059, 423, 1836], [[11, 5, 5, 4, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs12485 : b12485.2.all (fun w => decide (numericShortKey w = b12485.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12485 : (mixedCheck b12485 || distinguishes numericPairs b12485) = true := by
  rw [show mixedCheck b12485 = true from (numericMixedCheck_eq b12485).symm.trans (by decide +kernel : numericMixedCheck b12485 = true), Bool.true_or]

private theorem pass12485 : (mixedCheck b12485 || distinguishes numericPairs b12485 || distinguishes area38Feature b12485) = true := by
  rw [baseline12485, Bool.true_or]

def b12486 : Bucket := ([8060, 412, 1720], [[8, 6, 6, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12486 : b12486.2.all (fun w => decide (numericShortKey w = b12486.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12486 : (mixedCheck b12486 || distinguishes numericPairs b12486) = true := by
  rw [show mixedCheck b12486 = true from (numericMixedCheck_eq b12486).symm.trans (by decide +kernel : numericMixedCheck b12486 = true), Bool.true_or]

private theorem pass12486 : (mixedCheck b12486 || distinguishes numericPairs b12486 || distinguishes area38Feature b12486) = true := by
  rw [baseline12486, Bool.true_or]

def b12487 : Bucket := ([8060, 418, 1792], [[10, 6, 6, 4, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs12487 : b12487.2.all (fun w => decide (numericShortKey w = b12487.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12487 : (mixedCheck b12487 || distinguishes numericPairs b12487) = true := by
  rw [show mixedCheck b12487 = true from (numericMixedCheck_eq b12487).symm.trans (by decide +kernel : numericMixedCheck b12487 = true), Bool.true_or]

private theorem pass12487 : (mixedCheck b12487 || distinguishes numericPairs b12487 || distinguishes area38Feature b12487) = true := by
  rw [baseline12487, Bool.true_or]

def b12488 : Bucket := ([8062, 417, 1768], [[9, 8, 4, 4, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs12488 : b12488.2.all (fun w => decide (numericShortKey w = b12488.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12488 : (mixedCheck b12488 || distinguishes numericPairs b12488) = true := by
  rw [show mixedCheck b12488 = true from (numericMixedCheck_eq b12488).symm.trans (by decide +kernel : numericMixedCheck b12488 = true), Bool.true_or]

private theorem pass12488 : (mixedCheck b12488 || distinguishes numericPairs b12488 || distinguishes area38Feature b12488) = true := by
  rw [baseline12488, Bool.true_or]

def b12489 : Bucket := ([8063, 405, 1669], [[9, 7, 5, 4, 4, 2, 2, 2, 2, 1]])

private theorem hs12489 : b12489.2.all (fun w => decide (numericShortKey w = b12489.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12489 : (mixedCheck b12489 || distinguishes numericPairs b12489) = true := by
  rw [show mixedCheck b12489 = true from (numericMixedCheck_eq b12489).symm.trans (by decide +kernel : numericMixedCheck b12489 = true), Bool.true_or]

private theorem pass12489 : (mixedCheck b12489 || distinguishes numericPairs b12489 || distinguishes area38Feature b12489) = true := by
  rw [baseline12489, Bool.true_or]

def b12490 : Bucket := ([8063, 424, 1839], [[11, 6, 5, 5, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12490 : b12490.2.all (fun w => decide (numericShortKey w = b12490.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12490 : (mixedCheck b12490 || distinguishes numericPairs b12490) = true := by
  rw [show mixedCheck b12490 = true from (numericMixedCheck_eq b12490).symm.trans (by decide +kernel : numericMixedCheck b12490 = true), Bool.true_or]

private theorem pass12490 : (mixedCheck b12490 || distinguishes numericPairs b12490 || distinguishes area38Feature b12490) = true := by
  rw [baseline12490, Bool.true_or]

def b12491 : Bucket := ([8064, 413, 1747], [[10, 8, 6, 5, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12491 : b12491.2.all (fun w => decide (numericShortKey w = b12491.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12491 : (mixedCheck b12491 || distinguishes numericPairs b12491) = true := by
  rw [show mixedCheck b12491 = true from (numericMixedCheck_eq b12491).symm.trans (by decide +kernel : numericMixedCheck b12491 = true), Bool.true_or]

private theorem pass12491 : (mixedCheck b12491 || distinguishes numericPairs b12491 || distinguishes area38Feature b12491) = true := by
  rw [baseline12491, Bool.true_or]

def b12492 : Bucket := ([8066, 413, 1723], [[8, 8, 5, 4, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs12492 : b12492.2.all (fun w => decide (numericShortKey w = b12492.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12492 : (mixedCheck b12492 || distinguishes numericPairs b12492) = true := by
  rw [show mixedCheck b12492 = true from (numericMixedCheck_eq b12492).symm.trans (by decide +kernel : numericMixedCheck b12492 = true), Bool.true_or]

private theorem pass12492 : (mixedCheck b12492 || distinguishes numericPairs b12492 || distinguishes area38Feature b12492) = true := by
  rw [baseline12492, Bool.true_or]

def b12493 : Bucket := ([8066, 424, 1828], [[10, 6, 5, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs12493 : b12493.2.all (fun w => decide (numericShortKey w = b12493.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12493 : (mixedCheck b12493 || distinguishes numericPairs b12493) = true := by
  rw [show mixedCheck b12493 = true from (numericMixedCheck_eq b12493).symm.trans (by decide +kernel : numericMixedCheck b12493 = true), Bool.true_or]

private theorem pass12493 : (mixedCheck b12493 || distinguishes numericPairs b12493 || distinguishes area38Feature b12493) = true := by
  rw [baseline12493, Bool.true_or]

def b12494 : Bucket := ([8067, 434, 1909], [[12, 7, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12494 : b12494.2.all (fun w => decide (numericShortKey w = b12494.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12494 : (mixedCheck b12494 || distinguishes numericPairs b12494) = true := by
  rw [show mixedCheck b12494 = true from (numericMixedCheck_eq b12494).symm.trans (by decide +kernel : numericMixedCheck b12494 = true), Bool.true_or]

private theorem pass12494 : (mixedCheck b12494 || distinguishes numericPairs b12494 || distinguishes area38Feature b12494) = true := by
  rw [baseline12494, Bool.true_or]

def b12495 : Bucket := ([8068, 416, 1779], [[10, 6, 5, 4, 4, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs12495 : b12495.2.all (fun w => decide (numericShortKey w = b12495.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12495 : (mixedCheck b12495 || distinguishes numericPairs b12495) = true := by
  rw [show mixedCheck b12495 = true from (numericMixedCheck_eq b12495).symm.trans (by decide +kernel : numericMixedCheck b12495 = true), Bool.true_or]

private theorem pass12495 : (mixedCheck b12495 || distinguishes numericPairs b12495 || distinguishes area38Feature b12495) = true := by
  rw [baseline12495, Bool.true_or]

def b12496 : Bucket := ([8071, 421, 1812], [[10, 6, 6, 4, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs12496 : b12496.2.all (fun w => decide (numericShortKey w = b12496.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12496 : (mixedCheck b12496 || distinguishes numericPairs b12496) = true := by
  rw [show mixedCheck b12496 = true from (numericMixedCheck_eq b12496).symm.trans (by decide +kernel : numericMixedCheck b12496 = true), Bool.true_or]

private theorem pass12496 : (mixedCheck b12496 || distinguishes numericPairs b12496 || distinguishes area38Feature b12496) = true := by
  rw [baseline12496, Bool.true_or]

def b12497 : Bucket := ([8076, 403, 1677], [[9, 6, 5, 4, 4, 3, 3, 1, 1, 1, 1]])

private theorem hs12497 : b12497.2.all (fun w => decide (numericShortKey w = b12497.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12497 : (mixedCheck b12497 || distinguishes numericPairs b12497) = true := by
  rw [show mixedCheck b12497 = true from (numericMixedCheck_eq b12497).symm.trans (by decide +kernel : numericMixedCheck b12497 = true), Bool.true_or]

private theorem pass12497 : (mixedCheck b12497 || distinguishes numericPairs b12497 || distinguishes area38Feature b12497) = true := by
  rw [baseline12497, Bool.true_or]

def b12498 : Bucket := ([8081, 415, 1765], [[9, 7, 4, 4, 4, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs12498 : b12498.2.all (fun w => decide (numericShortKey w = b12498.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12498 : (mixedCheck b12498 || distinguishes numericPairs b12498) = true := by
  rw [show mixedCheck b12498 = true from (numericMixedCheck_eq b12498).symm.trans (by decide +kernel : numericMixedCheck b12498 = true), Bool.true_or]

private theorem pass12498 : (mixedCheck b12498 || distinguishes numericPairs b12498 || distinguishes area38Feature b12498) = true := by
  rw [baseline12498, Bool.true_or]

def b12499 : Bucket := ([8082, 417, 1789], [[11, 6, 5, 5, 3, 3, 1, 1, 1, 1, 1], [11, 6, 6, 4, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs12499 : b12499.2.all (fun w => decide (numericShortKey w = b12499.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12499 : (mixedCheck b12499 || distinguishes numericPairs b12499) = true := by
  rw [show mixedCheck b12499 = true from (numericMixedCheck_eq b12499).symm.trans (by decide +kernel : numericMixedCheck b12499 = true), Bool.true_or]

private theorem pass12499 : (mixedCheck b12499 || distinguishes numericPairs b12499 || distinguishes area38Feature b12499) = true := by
  rw [baseline12499, Bool.true_or]

def b12500 : Bucket := ([8084, 408, 1690], [[9, 6, 5, 4, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs12500 : b12500.2.all (fun w => decide (numericShortKey w = b12500.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12500 : (mixedCheck b12500 || distinguishes numericPairs b12500) = true := by
  rw [show mixedCheck b12500 = true from (numericMixedCheck_eq b12500).symm.trans (by decide +kernel : numericMixedCheck b12500 = true), Bool.true_or]

private theorem pass12500 : (mixedCheck b12500 || distinguishes numericPairs b12500 || distinguishes area38Feature b12500) = true := by
  rw [baseline12500, Bool.true_or]

def b12501 : Bucket := ([8084, 417, 1763], [[9, 8, 6, 4, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12501 : b12501.2.all (fun w => decide (numericShortKey w = b12501.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12501 : (mixedCheck b12501 || distinguishes numericPairs b12501) = true := by
  rw [show mixedCheck b12501 = true from (numericMixedCheck_eq b12501).symm.trans (by decide +kernel : numericMixedCheck b12501 = true), Bool.true_or]

private theorem pass12501 : (mixedCheck b12501 || distinguishes numericPairs b12501 || distinguishes area38Feature b12501) = true := by
  rw [baseline12501, Bool.true_or]

def b12502 : Bucket := ([8086, 405, 1696], [[10, 6, 6, 5, 4, 2, 2, 1, 1, 1], [10, 7, 5, 5, 4, 3, 1, 1, 1, 1]])

private theorem hs12502 : b12502.2.all (fun w => decide (numericShortKey w = b12502.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12502 : (mixedCheck b12502 || distinguishes numericPairs b12502) = true := by
  rw [show mixedCheck b12502 = true from (numericMixedCheck_eq b12502).symm.trans (by decide +kernel : numericMixedCheck b12502 = true), Bool.true_or]

private theorem pass12502 : (mixedCheck b12502 || distinguishes numericPairs b12502 || distinguishes area38Feature b12502) = true := by
  rw [baseline12502, Bool.true_or]

def b12503 : Bucket := ([8087, 422, 1798], [[10, 9, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12503 : b12503.2.all (fun w => decide (numericShortKey w = b12503.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12503 : (mixedCheck b12503 || distinguishes numericPairs b12503) = true := by
  rw [show mixedCheck b12503 = true from (numericMixedCheck_eq b12503).symm.trans (by decide +kernel : numericMixedCheck b12503 = true), Bool.true_or]

private theorem pass12503 : (mixedCheck b12503 || distinguishes numericPairs b12503 || distinguishes area38Feature b12503) = true := by
  rw [baseline12503, Bool.true_or]

def b12504 : Bucket := ([8087, 426, 1837], [[10, 8, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12504 : b12504.2.all (fun w => decide (numericShortKey w = b12504.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12504 : (mixedCheck b12504 || distinguishes numericPairs b12504) = true := by
  rw [show mixedCheck b12504 = true from (numericMixedCheck_eq b12504).symm.trans (by decide +kernel : numericMixedCheck b12504 = true), Bool.true_or]

private theorem pass12504 : (mixedCheck b12504 || distinguishes numericPairs b12504 || distinguishes area38Feature b12504) = true := by
  rw [baseline12504, Bool.true_or]

def b12505 : Bucket := ([8088, 422, 1798], [[9, 8, 5, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12505 : b12505.2.all (fun w => decide (numericShortKey w = b12505.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12505 : (mixedCheck b12505 || distinguishes numericPairs b12505) = true := by
  rw [show mixedCheck b12505 = true from (numericMixedCheck_eq b12505).symm.trans (by decide +kernel : numericMixedCheck b12505 = true), Bool.true_or]

private theorem pass12505 : (mixedCheck b12505 || distinguishes numericPairs b12505 || distinguishes area38Feature b12505) = true := by
  rw [baseline12505, Bool.true_or]

def b12506 : Bucket := ([8089, 421, 1805], [[9, 6, 5, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12506 : b12506.2.all (fun w => decide (numericShortKey w = b12506.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12506 : (mixedCheck b12506 || distinguishes numericPairs b12506) = true := by
  rw [show mixedCheck b12506 = true from (numericMixedCheck_eq b12506).symm.trans (by decide +kernel : numericMixedCheck b12506 = true), Bool.true_or]

private theorem pass12506 : (mixedCheck b12506 || distinguishes numericPairs b12506 || distinguishes area38Feature b12506) = true := by
  rw [baseline12506, Bool.true_or]

def b12507 : Bucket := ([8090, 429, 1878], [[12, 5, 5, 4, 3, 2, 2, 1, 1, 1, 1, 1], [12, 7, 5, 4, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12507 : b12507.2.all (fun w => decide (numericShortKey w = b12507.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12507 : (mixedCheck b12507 || distinguishes numericPairs b12507) = true := by
  rw [show mixedCheck b12507 = true from (numericMixedCheck_eq b12507).symm.trans (by decide +kernel : numericMixedCheck b12507 = true), Bool.true_or]

private theorem pass12507 : (mixedCheck b12507 || distinguishes numericPairs b12507 || distinguishes area38Feature b12507) = true := by
  rw [baseline12507, Bool.true_or]

def b12508 : Bucket := ([8091, 422, 1813], [[10, 8, 5, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs12508 : b12508.2.all (fun w => decide (numericShortKey w = b12508.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12508 : (mixedCheck b12508 || distinguishes numericPairs b12508) = true := by
  rw [show mixedCheck b12508 = true from (numericMixedCheck_eq b12508).symm.trans (by decide +kernel : numericMixedCheck b12508 = true), Bool.true_or]

private theorem pass12508 : (mixedCheck b12508 || distinguishes numericPairs b12508 || distinguishes area38Feature b12508) = true := by
  rw [baseline12508, Bool.true_or]

def b12509 : Bucket := ([8094, 409, 1709], [[10, 6, 5, 4, 4, 2, 2, 2, 2, 1], [10, 9, 5, 5, 3, 2, 1, 1, 1, 1]])

private theorem hs12509 : b12509.2.all (fun w => decide (numericShortKey w = b12509.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12509 : (mixedCheck b12509 || distinguishes numericPairs b12509) = true := by
  rw [show mixedCheck b12509 = true from (numericMixedCheck_eq b12509).symm.trans (by decide +kernel : numericMixedCheck b12509 = true), Bool.true_or]

private theorem pass12509 : (mixedCheck b12509 || distinguishes numericPairs b12509 || distinguishes area38Feature b12509) = true := by
  rw [baseline12509, Bool.true_or]

def b12510 : Bucket := ([8095, 419, 1770], [[10, 8, 4, 3, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs12510 : b12510.2.all (fun w => decide (numericShortKey w = b12510.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12510 : (mixedCheck b12510 || distinguishes numericPairs b12510) = true := by
  rw [show mixedCheck b12510 = true from (numericMixedCheck_eq b12510).symm.trans (by decide +kernel : numericMixedCheck b12510 = true), Bool.true_or]

private theorem pass12510 : (mixedCheck b12510 || distinguishes numericPairs b12510 || distinguishes area38Feature b12510) = true := by
  rw [baseline12510, Bool.true_or]

def b12511 : Bucket := ([8096, 428, 1853], [[10, 7, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12511 : b12511.2.all (fun w => decide (numericShortKey w = b12511.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12511 : (mixedCheck b12511 || distinguishes numericPairs b12511) = true := by
  rw [show mixedCheck b12511 = true from (numericMixedCheck_eq b12511).symm.trans (by decide +kernel : numericMixedCheck b12511 = true), Bool.true_or]

private theorem pass12511 : (mixedCheck b12511 || distinguishes numericPairs b12511 || distinguishes area38Feature b12511) = true := by
  rw [baseline12511, Bool.true_or]

def b12512 : Bucket := ([8096, 428, 1872], [[11, 5, 5, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12512 : b12512.2.all (fun w => decide (numericShortKey w = b12512.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12512 : (mixedCheck b12512 || distinguishes numericPairs b12512) = true := by
  rw [show mixedCheck b12512 = true from (numericMixedCheck_eq b12512).symm.trans (by decide +kernel : numericMixedCheck b12512 = true), Bool.true_or]

private theorem pass12512 : (mixedCheck b12512 || distinguishes numericPairs b12512 || distinguishes area38Feature b12512) = true := by
  rw [baseline12512, Bool.true_or]

def b12513 : Bucket := ([8097, 398, 1632], [[9, 6, 5, 4, 4, 3, 3, 2, 1, 1]])

private theorem hs12513 : b12513.2.all (fun w => decide (numericShortKey w = b12513.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12513 : (mixedCheck b12513 || distinguishes numericPairs b12513) = true := by
  rw [show mixedCheck b12513 = true from (numericMixedCheck_eq b12513).symm.trans (by decide +kernel : numericMixedCheck b12513 = true), Bool.true_or]

private theorem pass12513 : (mixedCheck b12513 || distinguishes numericPairs b12513 || distinguishes area38Feature b12513) = true := by
  rw [baseline12513, Bool.true_or]

def b12514 : Bucket := ([8099, 417, 1767], [[9, 7, 5, 4, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs12514 : b12514.2.all (fun w => decide (numericShortKey w = b12514.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12514 : (mixedCheck b12514 || distinguishes numericPairs b12514) = true := by
  rw [show mixedCheck b12514 = true from (numericMixedCheck_eq b12514).symm.trans (by decide +kernel : numericMixedCheck b12514 = true), Bool.true_or]

private theorem pass12514 : (mixedCheck b12514 || distinguishes numericPairs b12514 || distinguishes area38Feature b12514) = true := by
  rw [baseline12514, Bool.true_or]

def b12515 : Bucket := ([8104, 410, 1716], [[10, 7, 5, 3, 3, 3, 3, 2, 1, 1], [10, 8, 7, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs12515 : b12515.2.all (fun w => decide (numericShortKey w = b12515.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12515 : (mixedCheck b12515 || distinguishes numericPairs b12515) = true := by
  rw [show mixedCheck b12515 = true from (numericMixedCheck_eq b12515).symm.trans (by decide +kernel : numericMixedCheck b12515 = true), Bool.true_or]

private theorem pass12515 : (mixedCheck b12515 || distinguishes numericPairs b12515 || distinguishes area38Feature b12515) = true := by
  rw [baseline12515, Bool.true_or]

def b12516 : Bucket := ([8105, 402, 1651], [[8, 7, 5, 4, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs12516 : b12516.2.all (fun w => decide (numericShortKey w = b12516.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12516 : (mixedCheck b12516 || distinguishes numericPairs b12516) = true := by
  rw [show mixedCheck b12516 = true from (numericMixedCheck_eq b12516).symm.trans (by decide +kernel : numericMixedCheck b12516 = true), Bool.true_or]

private theorem pass12516 : (mixedCheck b12516 || distinguishes numericPairs b12516 || distinguishes area38Feature b12516) = true := by
  rw [baseline12516, Bool.true_or]

def b12517 : Bucket := ([8105, 420, 1802], [[9, 6, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12517 : b12517.2.all (fun w => decide (numericShortKey w = b12517.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12517 : (mixedCheck b12517 || distinguishes numericPairs b12517) = true := by
  rw [show mixedCheck b12517 = true from (numericMixedCheck_eq b12517).symm.trans (by decide +kernel : numericMixedCheck b12517 = true), Bool.true_or]

private theorem pass12517 : (mixedCheck b12517 || distinguishes numericPairs b12517 || distinguishes area38Feature b12517) = true := by
  rw [baseline12517, Bool.true_or]

def b12518 : Bucket := ([8105, 423, 1802], [[10, 9, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs12518 : b12518.2.all (fun w => decide (numericShortKey w = b12518.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12518 : (mixedCheck b12518 || distinguishes numericPairs b12518) = true := by
  rw [show mixedCheck b12518 = true from (numericMixedCheck_eq b12518).symm.trans (by decide +kernel : numericMixedCheck b12518 = true), Bool.true_or]

private theorem pass12518 : (mixedCheck b12518 || distinguishes numericPairs b12518 || distinguishes area38Feature b12518) = true := by
  rw [baseline12518, Bool.true_or]

def b12519 : Bucket := ([8107, 401, 1648], [[9, 6, 5, 4, 4, 3, 2, 2, 2, 1]])

private theorem hs12519 : b12519.2.all (fun w => decide (numericShortKey w = b12519.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12519 : (mixedCheck b12519 || distinguishes numericPairs b12519) = true := by
  rw [show mixedCheck b12519 = true from (numericMixedCheck_eq b12519).symm.trans (by decide +kernel : numericMixedCheck b12519 = true), Bool.true_or]

private theorem pass12519 : (mixedCheck b12519 || distinguishes numericPairs b12519 || distinguishes area38Feature b12519) = true := by
  rw [baseline12519, Bool.true_or]

def b12520 : Bucket := ([8108, 417, 1765], [[9, 7, 5, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12520 : b12520.2.all (fun w => decide (numericShortKey w = b12520.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12520 : (mixedCheck b12520 || distinguishes numericPairs b12520) = true := by
  rw [show mixedCheck b12520 = true from (numericMixedCheck_eq b12520).symm.trans (by decide +kernel : numericMixedCheck b12520 = true), Bool.true_or]

private theorem pass12520 : (mixedCheck b12520 || distinguishes numericPairs b12520 || distinguishes area38Feature b12520) = true := by
  rw [baseline12520, Bool.true_or]

def b12521 : Bucket := ([8108, 436, 1916], [[12, 6, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12521 : b12521.2.all (fun w => decide (numericShortKey w = b12521.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12521 : (mixedCheck b12521 || distinguishes numericPairs b12521) = true := by
  rw [show mixedCheck b12521 = true from (numericMixedCheck_eq b12521).symm.trans (by decide +kernel : numericMixedCheck b12521 = true), Bool.true_or]

private theorem pass12521 : (mixedCheck b12521 || distinguishes numericPairs b12521 || distinguishes area38Feature b12521) = true := by
  rw [baseline12521, Bool.true_or]

def b12522 : Bucket := ([8109, 415, 1757], [[9, 7, 4, 3, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs12522 : b12522.2.all (fun w => decide (numericShortKey w = b12522.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12522 : (mixedCheck b12522 || distinguishes numericPairs b12522) = true := by
  rw [show mixedCheck b12522 = true from (numericMixedCheck_eq b12522).symm.trans (by decide +kernel : numericMixedCheck b12522 = true), Bool.true_or]

private theorem pass12522 : (mixedCheck b12522 || distinguishes numericPairs b12522 || distinguishes area38Feature b12522) = true := by
  rw [baseline12522, Bool.true_or]

def b12523 : Bucket := ([8111, 425, 1840], [[10, 7, 5, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12523 : b12523.2.all (fun w => decide (numericShortKey w = b12523.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12523 : (mixedCheck b12523 || distinguishes numericPairs b12523) = true := by
  rw [show mixedCheck b12523 = true from (numericMixedCheck_eq b12523).symm.trans (by decide +kernel : numericMixedCheck b12523 = true), Bool.true_or]

private theorem pass12523 : (mixedCheck b12523 || distinguishes numericPairs b12523 || distinguishes area38Feature b12523) = true := by
  rw [baseline12523, Bool.true_or]

def b12524 : Bucket := ([8112, 422, 1823], [[11, 6, 6, 4, 2, 2, 2, 2, 1, 1, 1], [11, 8, 4, 4, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs12524 : b12524.2.all (fun w => decide (numericShortKey w = b12524.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12524 : (mixedCheck b12524 || distinguishes numericPairs b12524) = true := by
  rw [show mixedCheck b12524 = true from (numericMixedCheck_eq b12524).symm.trans (by decide +kernel : numericMixedCheck b12524 = true), Bool.true_or]

private theorem pass12524 : (mixedCheck b12524 || distinguishes numericPairs b12524 || distinguishes area38Feature b12524) = true := by
  rw [baseline12524, Bool.true_or]

def b12525 : Bucket := ([8114, 403, 1660], [[8, 7, 5, 5, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs12525 : b12525.2.all (fun w => decide (numericShortKey w = b12525.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12525 : (mixedCheck b12525 || distinguishes numericPairs b12525) = true := by
  rw [show mixedCheck b12525 = true from (numericMixedCheck_eq b12525).symm.trans (by decide +kernel : numericMixedCheck b12525 = true), Bool.true_or]

private theorem pass12525 : (mixedCheck b12525 || distinguishes numericPairs b12525 || distinguishes area38Feature b12525) = true := by
  rw [baseline12525, Bool.true_or]

def b12526 : Bucket := ([8114, 422, 1802], [[9, 8, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12526 : b12526.2.all (fun w => decide (numericShortKey w = b12526.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12526 : (mixedCheck b12526 || distinguishes numericPairs b12526) = true := by
  rw [show mixedCheck b12526 = true from (numericMixedCheck_eq b12526).symm.trans (by decide +kernel : numericMixedCheck b12526 = true), Bool.true_or]

private theorem pass12526 : (mixedCheck b12526 || distinguishes numericPairs b12526 || distinguishes area38Feature b12526) = true := by
  rw [baseline12526, Bool.true_or]

def b12527 : Bucket := ([8118, 400, 1645], [[9, 7, 5, 4, 4, 3, 3, 1, 1, 1]])

private theorem hs12527 : b12527.2.all (fun w => decide (numericShortKey w = b12527.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12527 : (mixedCheck b12527 || distinguishes numericPairs b12527) = true := by
  rw [show mixedCheck b12527 = true from (numericMixedCheck_eq b12527).symm.trans (by decide +kernel : numericMixedCheck b12527 = true), Bool.true_or]

private theorem pass12527 : (mixedCheck b12527 || distinguishes numericPairs b12527 || distinguishes area38Feature b12527) = true := by
  rw [baseline12527, Bool.true_or]

def b12528 : Bucket := ([8118, 412, 1732], [[9, 7, 6, 4, 4, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12528 : b12528.2.all (fun w => decide (numericShortKey w = b12528.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12528 : (mixedCheck b12528 || distinguishes numericPairs b12528) = true := by
  rw [show mixedCheck b12528 = true from (numericMixedCheck_eq b12528).symm.trans (by decide +kernel : numericMixedCheck b12528 = true), Bool.true_or]

private theorem pass12528 : (mixedCheck b12528 || distinguishes numericPairs b12528 || distinguishes area38Feature b12528) = true := by
  rw [baseline12528, Bool.true_or]

def b12529 : Bucket := ([8119, 409, 1702], [[8, 7, 5, 5, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs12529 : b12529.2.all (fun w => decide (numericShortKey w = b12529.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12529 : (mixedCheck b12529 || distinguishes numericPairs b12529) = true := by
  rw [show mixedCheck b12529 = true from (numericMixedCheck_eq b12529).symm.trans (by decide +kernel : numericMixedCheck b12529 = true), Bool.true_or]

private theorem pass12529 : (mixedCheck b12529 || distinguishes numericPairs b12529 || distinguishes area38Feature b12529) = true := by
  rw [baseline12529, Bool.true_or]

def b12530 : Bucket := ([8120, 410, 1716], [[9, 8, 6, 4, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs12530 : b12530.2.all (fun w => decide (numericShortKey w = b12530.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12530 : (mixedCheck b12530 || distinguishes numericPairs b12530) = true := by
  rw [show mixedCheck b12530 = true from (numericMixedCheck_eq b12530).symm.trans (by decide +kernel : numericMixedCheck b12530 = true), Bool.true_or]

private theorem pass12530 : (mixedCheck b12530 || distinguishes numericPairs b12530 || distinguishes area38Feature b12530) = true := by
  rw [baseline12530, Bool.true_or]

def b12531 : Bucket := ([8120, 434, 1914], [[12, 6, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12531 : b12531.2.all (fun w => decide (numericShortKey w = b12531.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12531 : (mixedCheck b12531 || distinguishes numericPairs b12531) = true := by
  rw [show mixedCheck b12531 = true from (numericMixedCheck_eq b12531).symm.trans (by decide +kernel : numericMixedCheck b12531 = true), Bool.true_or]

private theorem pass12531 : (mixedCheck b12531 || distinguishes numericPairs b12531 || distinguishes area38Feature b12531) = true := by
  rw [baseline12531, Bool.true_or]

def b12532 : Bucket := ([8124, 422, 1813], [[11, 6, 5, 4, 2, 2, 2, 2, 2, 1, 1], [11, 9, 4, 4, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs12532 : b12532.2.all (fun w => decide (numericShortKey w = b12532.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12532 : (mixedCheck b12532 || distinguishes numericPairs b12532) = true := by
  rw [show mixedCheck b12532 = true from (numericMixedCheck_eq b12532).symm.trans (by decide +kernel : numericMixedCheck b12532 = true), Bool.true_or]

private theorem pass12532 : (mixedCheck b12532 || distinguishes numericPairs b12532 || distinguishes area38Feature b12532) = true := by
  rw [baseline12532, Bool.true_or]

def b12533 : Bucket := ([8126, 414, 1760], [[10, 7, 4, 4, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs12533 : b12533.2.all (fun w => decide (numericShortKey w = b12533.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12533 : (mixedCheck b12533 || distinguishes numericPairs b12533) = true := by
  rw [show mixedCheck b12533 = true from (numericMixedCheck_eq b12533).symm.trans (by decide +kernel : numericMixedCheck b12533 = true), Bool.true_or]

private theorem pass12533 : (mixedCheck b12533 || distinguishes numericPairs b12533 || distinguishes area38Feature b12533) = true := by
  rw [baseline12533, Bool.true_or]

def b12534 : Bucket := ([8126, 417, 1763], [[9, 7, 5, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12534 : b12534.2.all (fun w => decide (numericShortKey w = b12534.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12534 : (mixedCheck b12534 || distinguishes numericPairs b12534) = true := by
  rw [show mixedCheck b12534 = true from (numericMixedCheck_eq b12534).symm.trans (by decide +kernel : numericMixedCheck b12534 = true), Bool.true_or]

private theorem pass12534 : (mixedCheck b12534 || distinguishes numericPairs b12534 || distinguishes area38Feature b12534) = true := by
  rw [baseline12534, Bool.true_or]

def b12535 : Bucket := ([8128, 404, 1683], [[10, 6, 5, 4, 4, 3, 3, 1, 1, 1], [10, 7, 7, 5, 3, 2, 1, 1, 1, 1]])

private theorem hs12535 : b12535.2.all (fun w => decide (numericShortKey w = b12535.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12535 : (mixedCheck b12535 || distinguishes numericPairs b12535) = true := by
  rw [show mixedCheck b12535 = true from (numericMixedCheck_eq b12535).symm.trans (by decide +kernel : numericMixedCheck b12535 = true), Bool.true_or]

private theorem pass12535 : (mixedCheck b12535 || distinguishes numericPairs b12535 || distinguishes area38Feature b12535) = true := by
  rw [baseline12535, Bool.true_or]

def b12536 : Bucket := ([8128, 416, 1760], [[9, 8, 5, 4, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs12536 : b12536.2.all (fun w => decide (numericShortKey w = b12536.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12536 : (mixedCheck b12536 || distinguishes numericPairs b12536) = true := by
  rw [show mixedCheck b12536 = true from (numericMixedCheck_eq b12536).symm.trans (by decide +kernel : numericMixedCheck b12536 = true), Bool.true_or]

private theorem pass12536 : (mixedCheck b12536 || distinguishes numericPairs b12536 || distinguishes area38Feature b12536) = true := by
  rw [baseline12536, Bool.true_or]

def b12537 : Bucket := ([8130, 414, 1739], [[8, 6, 5, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12537 : b12537.2.all (fun w => decide (numericShortKey w = b12537.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12537 : (mixedCheck b12537 || distinguishes numericPairs b12537) = true := by
  rw [show mixedCheck b12537 = true from (numericMixedCheck_eq b12537).symm.trans (by decide +kernel : numericMixedCheck b12537 = true), Bool.true_or]

private theorem pass12537 : (mixedCheck b12537 || distinguishes numericPairs b12537 || distinguishes area38Feature b12537) = true := by
  rw [baseline12537, Bool.true_or]

def b12538 : Bucket := ([8131, 401, 1654], [[9, 6, 6, 4, 4, 3, 2, 2, 1, 1]])

private theorem hs12538 : b12538.2.all (fun w => decide (numericShortKey w = b12538.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12538 : (mixedCheck b12538 || distinguishes numericPairs b12538) = true := by
  rw [show mixedCheck b12538 = true from (numericMixedCheck_eq b12538).symm.trans (by decide +kernel : numericMixedCheck b12538 = true), Bool.true_or]

private theorem pass12538 : (mixedCheck b12538 || distinguishes numericPairs b12538 || distinguishes area38Feature b12538) = true := by
  rw [baseline12538, Bool.true_or]

def b12539 : Bucket := ([8131, 420, 1801], [[9, 6, 4, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs12539 : b12539.2.all (fun w => decide (numericShortKey w = b12539.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12539 : (mixedCheck b12539 || distinguishes numericPairs b12539) = true := by
  rw [show mixedCheck b12539 = true from (numericMixedCheck_eq b12539).symm.trans (by decide +kernel : numericMixedCheck b12539 = true), Bool.true_or]

private theorem pass12539 : (mixedCheck b12539 || distinguishes numericPairs b12539 || distinguishes area38Feature b12539) = true := by
  rw [baseline12539, Bool.true_or]

def b12540 : Bucket := ([8133, 417, 1780], [[10, 8, 4, 4, 4, 2, 2, 1, 1, 1, 1]])

private theorem hs12540 : b12540.2.all (fun w => decide (numericShortKey w = b12540.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12540 : (mixedCheck b12540 || distinguishes numericPairs b12540) = true := by
  rw [show mixedCheck b12540 = true from (numericMixedCheck_eq b12540).symm.trans (by decide +kernel : numericMixedCheck b12540 = true), Bool.true_or]

private theorem pass12540 : (mixedCheck b12540 || distinguishes numericPairs b12540 || distinguishes area38Feature b12540) = true := by
  rw [baseline12540, Bool.true_or]

def b12541 : Bucket := ([8134, 410, 1734], [[9, 6, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs12541 : b12541.2.all (fun w => decide (numericShortKey w = b12541.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12541 : (mixedCheck b12541 || distinguishes numericPairs b12541) = true := by
  rw [show mixedCheck b12541 = true from (numericMixedCheck_eq b12541).symm.trans (by decide +kernel : numericMixedCheck b12541 = true), Bool.true_or]

private theorem pass12541 : (mixedCheck b12541 || distinguishes numericPairs b12541 || distinguishes area38Feature b12541) = true := by
  rw [baseline12541, Bool.true_or]

def b12542 : Bucket := ([8134, 422, 1824], [[10, 6, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs12542 : b12542.2.all (fun w => decide (numericShortKey w = b12542.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12542 : (mixedCheck b12542 || distinguishes numericPairs b12542) = true := by
  rw [show mixedCheck b12542 = true from (numericMixedCheck_eq b12542).symm.trans (by decide +kernel : numericMixedCheck b12542 = true), Bool.true_or]

private theorem pass12542 : (mixedCheck b12542 || distinguishes numericPairs b12542 || distinguishes area38Feature b12542) = true := by
  rw [baseline12542, Bool.true_or]

def b12543 : Bucket := ([8137, 404, 1657], [[9, 7, 7, 4, 3, 2, 2, 2, 1, 1]])

private theorem hs12543 : b12543.2.all (fun w => decide (numericShortKey w = b12543.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline12543 : (mixedCheck b12543 || distinguishes numericPairs b12543) = true := by
  rw [show mixedCheck b12543 = true from (numericMixedCheck_eq b12543).symm.trans (by decide +kernel : numericMixedCheck b12543 = true), Bool.true_or]

private theorem pass12543 : (mixedCheck b12543 || distinguishes numericPairs b12543 || distinguishes area38Feature b12543) = true := by
  rw [baseline12543, Bool.true_or]

def chunk97 : List Bucket := [b12416, b12417, b12418, b12419, b12420, b12421, b12422, b12423, b12424, b12425, b12426, b12427, b12428, b12429, b12430, b12431, b12432, b12433, b12434, b12435, b12436, b12437, b12438, b12439, b12440, b12441, b12442, b12443, b12444, b12445, b12446, b12447, b12448, b12449, b12450, b12451, b12452, b12453, b12454, b12455, b12456, b12457, b12458, b12459, b12460, b12461, b12462, b12463, b12464, b12465, b12466, b12467, b12468, b12469, b12470, b12471, b12472, b12473, b12474, b12475, b12476, b12477, b12478, b12479, b12480, b12481, b12482, b12483, b12484, b12485, b12486, b12487, b12488, b12489, b12490, b12491, b12492, b12493, b12494, b12495, b12496, b12497, b12498, b12499, b12500, b12501, b12502, b12503, b12504, b12505, b12506, b12507, b12508, b12509, b12510, b12511, b12512, b12513, b12514, b12515, b12516, b12517, b12518, b12519, b12520, b12521, b12522, b12523, b12524, b12525, b12526, b12527, b12528, b12529, b12530, b12531, b12532, b12533, b12534, b12535, b12536, b12537, b12538, b12539, b12540, b12541, b12542, b12543]

theorem chunk97_checks : chunk97.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes area38Feature g) = true := by
  simp only [chunk97, List.all_cons, List.all_nil, Bool.true_and, pass12416, pass12417, pass12418, pass12419, pass12420, pass12421, pass12422, pass12423, pass12424, pass12425, pass12426, pass12427, pass12428, pass12429, pass12430, pass12431, pass12432, pass12433, pass12434, pass12435, pass12436, pass12437, pass12438, pass12439, pass12440, pass12441, pass12442, pass12443, pass12444, pass12445, pass12446, pass12447, pass12448, pass12449, pass12450, pass12451, pass12452, pass12453, pass12454, pass12455, pass12456, pass12457, pass12458, pass12459, pass12460, pass12461, pass12462, pass12463, pass12464, pass12465, pass12466, pass12467, pass12468, pass12469, pass12470, pass12471, pass12472, pass12473, pass12474, pass12475, pass12476, pass12477, pass12478, pass12479, pass12480, pass12481, pass12482, pass12483, pass12484, pass12485, pass12486, pass12487, pass12488, pass12489, pass12490, pass12491, pass12492, pass12493, pass12494, pass12495, pass12496, pass12497, pass12498, pass12499, pass12500, pass12501, pass12502, pass12503, pass12504, pass12505, pass12506, pass12507, pass12508, pass12509, pass12510, pass12511, pass12512, pass12513, pass12514, pass12515, pass12516, pass12517, pass12518, pass12519, pass12520, pass12521, pass12522, pass12523, pass12524, pass12525, pass12526, pass12527, pass12528, pass12529, pass12530, pass12531, pass12532, pass12533, pass12534, pass12535, pass12536, pass12537, pass12538, pass12539, pass12540, pass12541, pass12542, pass12543]

theorem chunk97_keys : chunk97.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk97, List.all_cons, List.all_nil, Bool.true_and, hs12416, hs12417, hs12418, hs12419, hs12420, hs12421, hs12422, hs12423, hs12424, hs12425, hs12426, hs12427, hs12428, hs12429, hs12430, hs12431, hs12432, hs12433, hs12434, hs12435, hs12436, hs12437, hs12438, hs12439, hs12440, hs12441, hs12442, hs12443, hs12444, hs12445, hs12446, hs12447, hs12448, hs12449, hs12450, hs12451, hs12452, hs12453, hs12454, hs12455, hs12456, hs12457, hs12458, hs12459, hs12460, hs12461, hs12462, hs12463, hs12464, hs12465, hs12466, hs12467, hs12468, hs12469, hs12470, hs12471, hs12472, hs12473, hs12474, hs12475, hs12476, hs12477, hs12478, hs12479, hs12480, hs12481, hs12482, hs12483, hs12484, hs12485, hs12486, hs12487, hs12488, hs12489, hs12490, hs12491, hs12492, hs12493, hs12494, hs12495, hs12496, hs12497, hs12498, hs12499, hs12500, hs12501, hs12502, hs12503, hs12504, hs12505, hs12506, hs12507, hs12508, hs12509, hs12510, hs12511, hs12512, hs12513, hs12514, hs12515, hs12516, hs12517, hs12518, hs12519, hs12520, hs12521, hs12522, hs12523, hs12524, hs12525, hs12526, hs12527, hs12528, hs12529, hs12530, hs12531, hs12532, hs12533, hs12534, hs12535, hs12536, hs12537, hs12538, hs12539, hs12540, hs12541, hs12542, hs12543]

end AllDiagrams.NumericCompact38
