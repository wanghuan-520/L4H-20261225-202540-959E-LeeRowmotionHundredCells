import PeriodComparison

namespace AllDiagrams.NumericCompact27

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b832 : Bucket := ([913, 192, 423], [[8, 8, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs832 : b832.2.all (fun w => decide (numericShortKey w = b832.1)) = true := by decide +kernel

private theorem pass832 : (mixedCheck b832 || distinguishes numericPairs b832) = true :=
  by rw [show mixedCheck b832 = true from (numericMixedCheck_eq b832).symm.trans (by decide +kernel : numericMixedCheck b832 = true), Bool.true_or]

def b833 : Bucket := ([914, 191, 435], [[7, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs833 : b833.2.all (fun w => decide (numericShortKey w = b833.1)) = true := by decide +kernel

private theorem pass833 : (mixedCheck b833 || distinguishes numericPairs b833) = true :=
  by rw [show mixedCheck b833 = true from (numericMixedCheck_eq b833).symm.trans (by decide +kernel : numericMixedCheck b833 = true), Bool.true_or]

def b834 : Bucket := ([914, 200, 446], [[9, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs834 : b834.2.all (fun w => decide (numericShortKey w = b834.1)) = true := by decide +kernel

private theorem pass834 : (mixedCheck b834 || distinguishes numericPairs b834) = true :=
  by rw [show mixedCheck b834 = true from (numericMixedCheck_eq b834).symm.trans (by decide +kernel : numericMixedCheck b834 = true), Bool.true_or]

def b835 : Bucket := ([915, 169, 354], [[6, 5, 5, 4, 3, 3, 1]])

private theorem hs835 : b835.2.all (fun w => decide (numericShortKey w = b835.1)) = true := by decide +kernel

private theorem pass835 : (mixedCheck b835 || distinguishes numericPairs b835) = true :=
  by rw [show mixedCheck b835 = true from (numericMixedCheck_eq b835).symm.trans (by decide +kernel : numericMixedCheck b835 = true), Bool.true_or]

def b836 : Bucket := ([916, 190, 410], [[7, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs836 : b836.2.all (fun w => decide (numericShortKey w = b836.1)) = true := by decide +kernel

private theorem pass836 : (mixedCheck b836 || distinguishes numericPairs b836) = true :=
  by rw [show mixedCheck b836 = true from (numericMixedCheck_eq b836).symm.trans (by decide +kernel : numericMixedCheck b836 = true), Bool.true_or]

def b837 : Bucket := ([918, 195, 435], [[7, 7, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs837 : b837.2.all (fun w => decide (numericShortKey w = b837.1)) = true := by decide +kernel

private theorem pass837 : (mixedCheck b837 || distinguishes numericPairs b837) = true :=
  by rw [show mixedCheck b837 = true from (numericMixedCheck_eq b837).symm.trans (by decide +kernel : numericMixedCheck b837 = true), Bool.true_or]

def b838 : Bucket := ([919, 172, 364], [[6, 6, 4, 4, 3, 3, 1]])

private theorem hs838 : b838.2.all (fun w => decide (numericShortKey w = b838.1)) = true := by decide +kernel

private theorem pass838 : (mixedCheck b838 || distinguishes numericPairs b838) = true :=
  by rw [show mixedCheck b838 = true from (numericMixedCheck_eq b838).symm.trans (by decide +kernel : numericMixedCheck b838 = true), Bool.true_or]

def b839 : Bucket := ([920, 174, 373], [[6, 4, 4, 4, 3, 2, 2, 2]])

private theorem hs839 : b839.2.all (fun w => decide (numericShortKey w = b839.1)) = true := by decide +kernel

private theorem pass839 : (mixedCheck b839 || distinguishes numericPairs b839) = true :=
  by rw [show mixedCheck b839 = true from (numericMixedCheck_eq b839).symm.trans (by decide +kernel : numericMixedCheck b839 = true), Bool.true_or]

def b840 : Bucket := ([920, 179, 377], [[7, 6, 6, 2, 2, 2, 2], [7, 7, 3, 3, 3, 3, 1]])

private theorem hs840 : b840.2.all (fun w => decide (numericShortKey w = b840.1)) = true := by decide +kernel

private theorem pass840 : (mixedCheck b840 || distinguishes numericPairs b840) = true :=
  by rw [show mixedCheck b840 = true from (numericMixedCheck_eq b840).symm.trans (by decide +kernel : numericMixedCheck b840 = true), Bool.true_or]

def b841 : Bucket := ([920, 183, 391], [[5, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs841 : b841.2.all (fun w => decide (numericShortKey w = b841.1)) = true := by decide +kernel

private theorem pass841 : (mixedCheck b841 || distinguishes numericPairs b841) = true :=
  by rw [show mixedCheck b841 = true from (numericMixedCheck_eq b841).symm.trans (by decide +kernel : numericMixedCheck b841 = true), Bool.true_or]

def b842 : Bucket := ([920, 189, 415], [[6, 6, 4, 4, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs842 : b842.2.all (fun w => decide (numericShortKey w = b842.1)) = true := by decide +kernel

private theorem pass842 : (mixedCheck b842 || distinguishes numericPairs b842) = true :=
  by rw [show mixedCheck b842 = true from (numericMixedCheck_eq b842).symm.trans (by decide +kernel : numericMixedCheck b842 = true), Bool.true_or]

def b843 : Bucket := ([921, 194, 429], [[8, 8, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs843 : b843.2.all (fun w => decide (numericShortKey w = b843.1)) = true := by decide +kernel

private theorem pass843 : (mixedCheck b843 || distinguishes numericPairs b843) = true :=
  by rw [show mixedCheck b843 = true from (numericMixedCheck_eq b843).symm.trans (by decide +kernel : numericMixedCheck b843 = true), Bool.true_or]

def b844 : Bucket := ([922, 171, 367], [[6, 5, 5, 5, 3, 1, 1, 1]])

private theorem hs844 : b844.2.all (fun w => decide (numericShortKey w = b844.1)) = true := by decide +kernel

private theorem pass844 : (mixedCheck b844 || distinguishes numericPairs b844) = true :=
  by rw [show mixedCheck b844 = true from (numericMixedCheck_eq b844).symm.trans (by decide +kernel : numericMixedCheck b844 = true), Bool.true_or]

def b845 : Bucket := ([922, 198, 444], [[8, 6, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs845 : b845.2.all (fun w => decide (numericShortKey w = b845.1)) = true := by decide +kernel

private theorem pass845 : (mixedCheck b845 || distinguishes numericPairs b845) = true :=
  by rw [show mixedCheck b845 = true from (numericMixedCheck_eq b845).symm.trans (by decide +kernel : numericMixedCheck b845 = true), Bool.true_or]

def b846 : Bucket := ([923, 176, 374], [[6, 6, 5, 4, 2, 2, 2]])

private theorem hs846 : b846.2.all (fun w => decide (numericShortKey w = b846.1)) = true := by decide +kernel

private theorem pass846 : (mixedCheck b846 || distinguishes numericPairs b846) = true :=
  by rw [show mixedCheck b846 = true from (numericMixedCheck_eq b846).symm.trans (by decide +kernel : numericMixedCheck b846 = true), Bool.true_or]

def b847 : Bucket := ([923, 201, 447], [[10, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs847 : b847.2.all (fun w => decide (numericShortKey w = b847.1)) = true := by decide +kernel

private theorem pass847 : (mixedCheck b847 || distinguishes numericPairs b847) = true :=
  by rw [show mixedCheck b847 = true from (numericMixedCheck_eq b847).symm.trans (by decide +kernel : numericMixedCheck b847 = true), Bool.true_or]

def b848 : Bucket := ([924, 171, 369], [[6, 5, 5, 4, 4, 1, 1, 1]])

private theorem hs848 : b848.2.all (fun w => decide (numericShortKey w = b848.1)) = true := by decide +kernel

private theorem pass848 : (mixedCheck b848 || distinguishes numericPairs b848) = true :=
  by rw [show mixedCheck b848 = true from (numericMixedCheck_eq b848).symm.trans (by decide +kernel : numericMixedCheck b848 = true), Bool.true_or]

def b849 : Bucket := ([924, 192, 438], [[7, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs849 : b849.2.all (fun w => decide (numericShortKey w = b849.1)) = true := by decide +kernel

private theorem pass849 : (mixedCheck b849 || distinguishes numericPairs b849) = true :=
  by rw [show mixedCheck b849 = true from (numericMixedCheck_eq b849).symm.trans (by decide +kernel : numericMixedCheck b849 = true), Bool.true_or]

def b850 : Bucket := ([925, 189, 435], [[7, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs850 : b850.2.all (fun w => decide (numericShortKey w = b850.1)) = true := by decide +kernel

private theorem pass850 : (mixedCheck b850 || distinguishes numericPairs b850) = true :=
  by rw [show mixedCheck b850 = true from (numericMixedCheck_eq b850).symm.trans (by decide +kernel : numericMixedCheck b850 = true), Bool.true_or]

def b851 : Bucket := ([926, 178, 384], [[5, 5, 5, 3, 3, 2, 2, 1, 1]])

private theorem hs851 : b851.2.all (fun w => decide (numericShortKey w = b851.1)) = true := by decide +kernel

private theorem pass851 : (mixedCheck b851 || distinguishes numericPairs b851) = true :=
  by rw [show mixedCheck b851 = true from (numericMixedCheck_eq b851).symm.trans (by decide +kernel : numericMixedCheck b851 = true), Bool.true_or]

def b852 : Bucket := ([926, 183, 396], [[5, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs852 : b852.2.all (fun w => decide (numericShortKey w = b852.1)) = true := by decide +kernel

private theorem pass852 : (mixedCheck b852 || distinguishes numericPairs b852) = true :=
  by rw [show mixedCheck b852 = true from (numericMixedCheck_eq b852).symm.trans (by decide +kernel : numericMixedCheck b852 = true), Bool.true_or]

def b853 : Bucket := ([926, 184, 398], [[5, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs853 : b853.2.all (fun w => decide (numericShortKey w = b853.1)) = true := by decide +kernel

private theorem pass853 : (mixedCheck b853 || distinguishes numericPairs b853) = true :=
  by rw [show mixedCheck b853 = true from (numericMixedCheck_eq b853).symm.trans (by decide +kernel : numericMixedCheck b853 = true), Bool.true_or]

def b854 : Bucket := ([926, 188, 434], [[7, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs854 : b854.2.all (fun w => decide (numericShortKey w = b854.1)) = true := by decide +kernel

private theorem pass854 : (mixedCheck b854 || distinguishes numericPairs b854) = true :=
  by rw [show mixedCheck b854 = true from (numericMixedCheck_eq b854).symm.trans (by decide +kernel : numericMixedCheck b854 = true), Bool.true_or]

def b855 : Bucket := ([927, 179, 394], [[5, 5, 3, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs855 : b855.2.all (fun w => decide (numericShortKey w = b855.1)) = true := by decide +kernel

private theorem pass855 : (mixedCheck b855 || distinguishes numericPairs b855) = true :=
  by rw [show mixedCheck b855 = true from (numericMixedCheck_eq b855).symm.trans (by decide +kernel : numericMixedCheck b855 = true), Bool.true_or]

def b856 : Bucket := ([927, 188, 405], [[5, 5, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs856 : b856.2.all (fun w => decide (numericShortKey w = b856.1)) = true := by decide +kernel

private theorem pass856 : (mixedCheck b856 || distinguishes numericPairs b856) = true :=
  by rw [show mixedCheck b856 = true from (numericMixedCheck_eq b856).symm.trans (by decide +kernel : numericMixedCheck b856 = true), Bool.true_or]

def b857 : Bucket := ([927, 194, 435], [[7, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs857 : b857.2.all (fun w => decide (numericShortKey w = b857.1)) = true := by decide +kernel

private theorem pass857 : (mixedCheck b857 || distinguishes numericPairs b857) = true :=
  by rw [show mixedCheck b857 = true from (numericMixedCheck_eq b857).symm.trans (by decide +kernel : numericMixedCheck b857 = true), Bool.true_or]

def b858 : Bucket := ([929, 174, 379], [[6, 6, 4, 4, 4, 1, 1, 1]])

private theorem hs858 : b858.2.all (fun w => decide (numericShortKey w = b858.1)) = true := by decide +kernel

private theorem pass858 : (mixedCheck b858 || distinguishes numericPairs b858) = true :=
  by rw [show mixedCheck b858 = true from (numericMixedCheck_eq b858).symm.trans (by decide +kernel : numericMixedCheck b858 = true), Bool.true_or]

def b859 : Bucket := ([929, 180, 388], [[6, 6, 3, 3, 3, 2, 2, 2]])

private theorem hs859 : b859.2.all (fun w => decide (numericShortKey w = b859.1)) = true := by decide +kernel

private theorem pass859 : (mixedCheck b859 || distinguishes numericPairs b859) = true :=
  by rw [show mixedCheck b859 = true from (numericMixedCheck_eq b859).symm.trans (by decide +kernel : numericMixedCheck b859 = true), Bool.true_or]

def b860 : Bucket := ([930, 189, 410], [[6, 5, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs860 : b860.2.all (fun w => decide (numericShortKey w = b860.1)) = true := by decide +kernel

private theorem pass860 : (mixedCheck b860 || distinguishes numericPairs b860) = true :=
  by rw [show mixedCheck b860 = true from (numericMixedCheck_eq b860).symm.trans (by decide +kernel : numericMixedCheck b860 = true), Bool.true_or]

def b861 : Bucket := ([930, 198, 438], [[8, 6, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs861 : b861.2.all (fun w => decide (numericShortKey w = b861.1)) = true := by decide +kernel

private theorem pass861 : (mixedCheck b861 || distinguishes numericPairs b861) = true :=
  by rw [show mixedCheck b861 = true from (numericMixedCheck_eq b861).symm.trans (by decide +kernel : numericMixedCheck b861 = true), Bool.true_or]

def b862 : Bucket := ([931, 185, 398], [[6, 6, 6, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs862 : b862.2.all (fun w => decide (numericShortKey w = b862.1)) = true := by decide +kernel

private theorem pass862 : (mixedCheck b862 || distinguishes numericPairs b862) = true :=
  by rw [show mixedCheck b862 = true from (numericMixedCheck_eq b862).symm.trans (by decide +kernel : numericMixedCheck b862 = true), Bool.true_or]

def b863 : Bucket := ([931, 187, 416], [[5, 5, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs863 : b863.2.all (fun w => decide (numericShortKey w = b863.1)) = true := by decide +kernel

private theorem pass863 : (mixedCheck b863 || distinguishes numericPairs b863) = true :=
  by rw [show mixedCheck b863 = true from (numericMixedCheck_eq b863).symm.trans (by decide +kernel : numericMixedCheck b863 = true), Bool.true_or]

def b864 : Bucket := ([931, 195, 435], [[9, 8, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs864 : b864.2.all (fun w => decide (numericShortKey w = b864.1)) = true := by decide +kernel

private theorem pass864 : (mixedCheck b864 || distinguishes numericPairs b864) = true :=
  by rw [show mixedCheck b864 = true from (numericMixedCheck_eq b864).symm.trans (by decide +kernel : numericMixedCheck b864 = true), Bool.true_or]

def b865 : Bucket := ([931, 199, 466], [[10, 3, 3, 3, 3, 1, 1, 1, 1, 1], [10, 5, 5, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs865 : b865.2.all (fun w => decide (numericShortKey w = b865.1)) = true := by decide +kernel

private theorem pass865 : (mixedCheck b865 || distinguishes numericPairs b865) = true :=
  by rw [show mixedCheck b865 = true from (numericMixedCheck_eq b865).symm.trans (by decide +kernel : numericMixedCheck b865 = true), Bool.true_or]

def b866 : Bucket := ([932, 180, 389], [[5, 4, 4, 4, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs866 : b866.2.all (fun w => decide (numericShortKey w = b866.1)) = true := by decide +kernel

private theorem pass866 : (mixedCheck b866 || distinguishes numericPairs b866) = true :=
  by rw [show mixedCheck b866 = true from (numericMixedCheck_eq b866).symm.trans (by decide +kernel : numericMixedCheck b866 = true), Bool.true_or]

def b867 : Bucket := ([932, 196, 438], [[7, 6, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs867 : b867.2.all (fun w => decide (numericShortKey w = b867.1)) = true := by decide +kernel

private theorem pass867 : (mixedCheck b867 || distinguishes numericPairs b867) = true :=
  by rw [show mixedCheck b867 = true from (numericMixedCheck_eq b867).symm.trans (by decide +kernel : numericMixedCheck b867 = true), Bool.true_or]

def b868 : Bucket := ([932, 198, 466], [[9, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs868 : b868.2.all (fun w => decide (numericShortKey w = b868.1)) = true := by decide +kernel

private theorem pass868 : (mixedCheck b868 || distinguishes numericPairs b868) = true :=
  by rw [show mixedCheck b868 = true from (numericMixedCheck_eq b868).symm.trans (by decide +kernel : numericMixedCheck b868 = true), Bool.true_or]

def b869 : Bucket := ([934, 175, 381], [[5, 4, 4, 3, 3, 3, 2, 1, 1, 1], [5, 5, 4, 3, 3, 3, 2, 1, 1]])

private theorem hs869 : b869.2.all (fun w => decide (numericShortKey w = b869.1)) = true := by decide +kernel

private theorem pass869 : (mixedCheck b869 || distinguishes numericPairs b869) = true := by
  have different : numericEmptyRows [5, 4, 4, 3, 3, 3, 2, 1, 1, 1] ≠ numericEmptyRows [5, 5, 4, 3, 3, 3, 2, 1, 1] :=
    numericEmptyRows_ne_of_return _ _ 72 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have pass : numericMixedCheck b869 = true :=
    numericMixedCheck_of_doubleton (a := [5, 4, 4, 3, 3, 3, 2, 1, 1, 1]) (b := [5, 5, 4, 3, 3, 3, 2, 1, 1]) rfl different
  rw [← numericMixedCheck_eq b869, pass, Bool.true_or]

def b870 : Bucket := ([934, 178, 386], [[6, 6, 3, 3, 3, 3, 2, 1]])

private theorem hs870 : b870.2.all (fun w => decide (numericShortKey w = b870.1)) = true := by decide +kernel

private theorem pass870 : (mixedCheck b870 || distinguishes numericPairs b870) = true :=
  by rw [show mixedCheck b870 = true from (numericMixedCheck_eq b870).symm.trans (by decide +kernel : numericMixedCheck b870 = true), Bool.true_or]

def b871 : Bucket := ([935, 175, 381], [[6, 4, 3, 3, 3, 2, 2, 2, 2]])

private theorem hs871 : b871.2.all (fun w => decide (numericShortKey w = b871.1)) = true := by decide +kernel

private theorem pass871 : (mixedCheck b871 || distinguishes numericPairs b871) = true :=
  by rw [show mixedCheck b871 = true from (numericMixedCheck_eq b871).symm.trans (by decide +kernel : numericMixedCheck b871 = true), Bool.true_or]

def b872 : Bucket := ([935, 192, 430], [[7, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs872 : b872.2.all (fun w => decide (numericShortKey w = b872.1)) = true := by decide +kernel

private theorem pass872 : (mixedCheck b872 || distinguishes numericPairs b872) = true :=
  by rw [show mixedCheck b872 = true from (numericMixedCheck_eq b872).symm.trans (by decide +kernel : numericMixedCheck b872 = true), Bool.true_or]

def b873 : Bucket := ([936, 192, 440], [[9, 3, 3, 3, 2, 2, 2, 2, 1], [9, 8, 4, 1, 1, 1, 1, 1, 1]])

private theorem hs873 : b873.2.all (fun w => decide (numericShortKey w = b873.1)) = true := by decide +kernel

private theorem pass873 : (mixedCheck b873 || distinguishes numericPairs b873) = true :=
  by rw [show mixedCheck b873 = true from (numericMixedCheck_eq b873).symm.trans (by decide +kernel : numericMixedCheck b873 = true), Bool.true_or]

def b874 : Bucket := ([937, 172, 374], [[6, 4, 4, 4, 3, 3, 2, 1]])

private theorem hs874 : b874.2.all (fun w => decide (numericShortKey w = b874.1)) = true := by decide +kernel

private theorem pass874 : (mixedCheck b874 || distinguishes numericPairs b874) = true :=
  by rw [show mixedCheck b874 = true from (numericMixedCheck_eq b874).symm.trans (by decide +kernel : numericMixedCheck b874 = true), Bool.true_or]

def b875 : Bucket := ([938, 180, 400], [[7, 5, 5, 5, 1, 1, 1, 1, 1]])

private theorem hs875 : b875.2.all (fun w => decide (numericShortKey w = b875.1)) = true := by decide +kernel

private theorem pass875 : (mixedCheck b875 || distinguishes numericPairs b875) = true :=
  by rw [show mixedCheck b875 = true from (numericMixedCheck_eq b875).symm.trans (by decide +kernel : numericMixedCheck b875 = true), Bool.true_or]

def b876 : Bucket := ([938, 193, 424], [[7, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs876 : b876.2.all (fun w => decide (numericShortKey w = b876.1)) = true := by decide +kernel

private theorem pass876 : (mixedCheck b876 || distinguishes numericPairs b876) = true :=
  by rw [show mixedCheck b876 = true from (numericMixedCheck_eq b876).symm.trans (by decide +kernel : numericMixedCheck b876 = true), Bool.true_or]

def b877 : Bucket := ([939, 177, 383], [[6, 6, 6, 3, 3, 1, 1, 1]])

private theorem hs877 : b877.2.all (fun w => decide (numericShortKey w = b877.1)) = true := by decide +kernel

private theorem pass877 : (mixedCheck b877 || distinguishes numericPairs b877) = true :=
  by rw [show mixedCheck b877 = true from (numericMixedCheck_eq b877).symm.trans (by decide +kernel : numericMixedCheck b877 = true), Bool.true_or]

def b878 : Bucket := ([939, 180, 397], [[6, 4, 4, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs878 : b878.2.all (fun w => decide (numericShortKey w = b878.1)) = true := by decide +kernel

private theorem pass878 : (mixedCheck b878 || distinguishes numericPairs b878) = true :=
  by rw [show mixedCheck b878 = true from (numericMixedCheck_eq b878).symm.trans (by decide +kernel : numericMixedCheck b878 = true), Bool.true_or]

def b879 : Bucket := ([940, 181, 394], [[5, 4, 4, 4, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs879 : b879.2.all (fun w => decide (numericShortKey w = b879.1)) = true := by decide +kernel

private theorem pass879 : (mixedCheck b879 || distinguishes numericPairs b879) = true :=
  by rw [show mixedCheck b879 = true from (numericMixedCheck_eq b879).symm.trans (by decide +kernel : numericMixedCheck b879 = true), Bool.true_or]

def b880 : Bucket := ([941, 179, 395], [[5, 5, 4, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs880 : b880.2.all (fun w => decide (numericShortKey w = b880.1)) = true := by decide +kernel

private theorem pass880 : (mixedCheck b880 || distinguishes numericPairs b880) = true :=
  by rw [show mixedCheck b880 = true from (numericMixedCheck_eq b880).symm.trans (by decide +kernel : numericMixedCheck b880 = true), Bool.true_or]

def b881 : Bucket := ([941, 190, 412], [[6, 5, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs881 : b881.2.all (fun w => decide (numericShortKey w = b881.1)) = true := by decide +kernel

private theorem pass881 : (mixedCheck b881 || distinguishes numericPairs b881) = true :=
  by rw [show mixedCheck b881 = true from (numericMixedCheck_eq b881).symm.trans (by decide +kernel : numericMixedCheck b881 = true), Bool.true_or]

def b882 : Bucket := ([941, 196, 447], [[8, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs882 : b882.2.all (fun w => decide (numericShortKey w = b882.1)) = true := by decide +kernel

private theorem pass882 : (mixedCheck b882 || distinguishes numericPairs b882) = true :=
  by rw [show mixedCheck b882 = true from (numericMixedCheck_eq b882).symm.trans (by decide +kernel : numericMixedCheck b882 = true), Bool.true_or]

def b883 : Bucket := ([943, 174, 379], [[6, 6, 5, 5, 2, 1, 1, 1]])

private theorem hs883 : b883.2.all (fun w => decide (numericShortKey w = b883.1)) = true := by decide +kernel

private theorem pass883 : (mixedCheck b883 || distinguishes numericPairs b883) = true :=
  by rw [show mixedCheck b883 = true from (numericMixedCheck_eq b883).symm.trans (by decide +kernel : numericMixedCheck b883 = true), Bool.true_or]

def b884 : Bucket := ([943, 187, 409], [[6, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs884 : b884.2.all (fun w => decide (numericShortKey w = b884.1)) = true := by decide +kernel

private theorem pass884 : (mixedCheck b884 || distinguishes numericPairs b884) = true :=
  by rw [show mixedCheck b884 = true from (numericMixedCheck_eq b884).symm.trans (by decide +kernel : numericMixedCheck b884 = true), Bool.true_or]

def b885 : Bucket := ([943, 203, 457], [[11, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs885 : b885.2.all (fun w => decide (numericShortKey w = b885.1)) = true := by decide +kernel

private theorem pass885 : (mixedCheck b885 || distinguishes numericPairs b885) = true :=
  by rw [show mixedCheck b885 = true from (numericMixedCheck_eq b885).symm.trans (by decide +kernel : numericMixedCheck b885 = true), Bool.true_or]

def b886 : Bucket := ([944, 191, 445], [[7, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs886 : b886.2.all (fun w => decide (numericShortKey w = b886.1)) = true := by decide +kernel

private theorem pass886 : (mixedCheck b886 || distinguishes numericPairs b886) = true :=
  by rw [show mixedCheck b886 = true from (numericMixedCheck_eq b886).symm.trans (by decide +kernel : numericMixedCheck b886 = true), Bool.true_or]

def b887 : Bucket := ([945, 173, 369], [[6, 5, 5, 4, 3, 2, 2]])

private theorem hs887 : b887.2.all (fun w => decide (numericShortKey w = b887.1)) = true := by decide +kernel

private theorem pass887 : (mixedCheck b887 || distinguishes numericPairs b887) = true :=
  by rw [show mixedCheck b887 = true from (numericMixedCheck_eq b887).symm.trans (by decide +kernel : numericMixedCheck b887 = true), Bool.true_or]

def b888 : Bucket := ([945, 177, 385], [[5, 4, 4, 4, 3, 2, 2, 1, 1, 1], [5, 5, 4, 3, 3, 2, 2, 2, 1]])

private theorem hs888 : b888.2.all (fun w => decide (numericShortKey w = b888.1)) = true := by decide +kernel

private theorem pass888 : (mixedCheck b888 || distinguishes numericPairs b888) = true := by
  have different : numericEmptyRows [5, 5, 4, 3, 3, 2, 2, 2, 1] ≠ numericEmptyRows [5, 4, 4, 4, 3, 2, 2, 1, 1, 1] :=
    numericEmptyRows_ne_of_return _ _ 104 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have pass : numericMixedCheck b888 = true :=
    numericMixedCheck_of_doubleton (a := [5, 4, 4, 4, 3, 2, 2, 1, 1, 1]) (b := [5, 5, 4, 3, 3, 2, 2, 2, 1]) rfl different.symm
  rw [← numericMixedCheck_eq b888, pass, Bool.true_or]

def b889 : Bucket := ([945, 177, 391], [[7, 4, 3, 3, 3, 3, 2, 2]])

private theorem hs889 : b889.2.all (fun w => decide (numericShortKey w = b889.1)) = true := by decide +kernel

private theorem pass889 : (mixedCheck b889 || distinguishes numericPairs b889) = true :=
  by rw [show mixedCheck b889 = true from (numericMixedCheck_eq b889).symm.trans (by decide +kernel : numericMixedCheck b889 = true), Bool.true_or]

def b890 : Bucket := ([945, 183, 398], [[6, 6, 6, 2, 2, 2, 1, 1, 1]])

private theorem hs890 : b890.2.all (fun w => decide (numericShortKey w = b890.1)) = true := by decide +kernel

private theorem pass890 : (mixedCheck b890 || distinguishes numericPairs b890) = true :=
  by rw [show mixedCheck b890 = true from (numericMixedCheck_eq b890).symm.trans (by decide +kernel : numericMixedCheck b890 = true), Bool.true_or]

def b891 : Bucket := ([945, 191, 446], [[7, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs891 : b891.2.all (fun w => decide (numericShortKey w = b891.1)) = true := by decide +kernel

private theorem pass891 : (mixedCheck b891 || distinguishes numericPairs b891) = true :=
  by rw [show mixedCheck b891 = true from (numericMixedCheck_eq b891).symm.trans (by decide +kernel : numericMixedCheck b891 = true), Bool.true_or]

def b892 : Bucket := ([945, 193, 431], [[7, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs892 : b892.2.all (fun w => decide (numericShortKey w = b892.1)) = true := by decide +kernel

private theorem pass892 : (mixedCheck b892 || distinguishes numericPairs b892) = true :=
  by rw [show mixedCheck b892 = true from (numericMixedCheck_eq b892).symm.trans (by decide +kernel : numericMixedCheck b892 = true), Bool.true_or]

def b893 : Bucket := ([945, 197, 460], [[8, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs893 : b893.2.all (fun w => decide (numericShortKey w = b893.1)) = true := by decide +kernel

private theorem pass893 : (mixedCheck b893 || distinguishes numericPairs b893) = true :=
  by rw [show mixedCheck b893 = true from (numericMixedCheck_eq b893).symm.trans (by decide +kernel : numericMixedCheck b893 = true), Bool.true_or]

def b894 : Bucket := ([945, 201, 464], [[9, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs894 : b894.2.all (fun w => decide (numericShortKey w = b894.1)) = true := by decide +kernel

private theorem pass894 : (mixedCheck b894 || distinguishes numericPairs b894) = true :=
  by rw [show mixedCheck b894 = true from (numericMixedCheck_eq b894).symm.trans (by decide +kernel : numericMixedCheck b894 = true), Bool.true_or]

def b895 : Bucket := ([946, 179, 389], [[7, 6, 3, 3, 3, 3, 2], [7, 7, 6, 2, 2, 2, 1]])

private theorem hs895 : b895.2.all (fun w => decide (numericShortKey w = b895.1)) = true := by decide +kernel

private theorem pass895 : (mixedCheck b895 || distinguishes numericPairs b895) = true :=
  by rw [show mixedCheck b895 = true from (numericMixedCheck_eq b895).symm.trans (by decide +kernel : numericMixedCheck b895 = true), Bool.true_or]

def chunk13 : List Bucket := [b832, b833, b834, b835, b836, b837, b838, b839, b840, b841, b842, b843, b844, b845, b846, b847, b848, b849, b850, b851, b852, b853, b854, b855, b856, b857, b858, b859, b860, b861, b862, b863, b864, b865, b866, b867, b868, b869, b870, b871, b872, b873, b874, b875, b876, b877, b878, b879, b880, b881, b882, b883, b884, b885, b886, b887, b888, b889, b890, b891, b892, b893, b894, b895]

theorem chunk13_checks : chunk13.all (fun g => mixedCheck g || distinguishes numericPairs g) = true := by
  simp only [chunk13, List.all_cons, List.all_nil, Bool.true_and, pass832, pass833, pass834, pass835, pass836, pass837, pass838, pass839, pass840, pass841, pass842, pass843, pass844, pass845, pass846, pass847, pass848, pass849, pass850, pass851, pass852, pass853, pass854, pass855, pass856, pass857, pass858, pass859, pass860, pass861, pass862, pass863, pass864, pass865, pass866, pass867, pass868, pass869, pass870, pass871, pass872, pass873, pass874, pass875, pass876, pass877, pass878, pass879, pass880, pass881, pass882, pass883, pass884, pass885, pass886, pass887, pass888, pass889, pass890, pass891, pass892, pass893, pass894, pass895]

theorem chunk13_keys : chunk13.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk13, List.all_cons, List.all_nil, Bool.true_and, hs832, hs833, hs834, hs835, hs836, hs837, hs838, hs839, hs840, hs841, hs842, hs843, hs844, hs845, hs846, hs847, hs848, hs849, hs850, hs851, hs852, hs853, hs854, hs855, hs856, hs857, hs858, hs859, hs860, hs861, hs862, hs863, hs864, hs865, hs866, hs867, hs868, hs869, hs870, hs871, hs872, hs873, hs874, hs875, hs876, hs877, hs878, hs879, hs880, hs881, hs882, hs883, hs884, hs885, hs886, hs887, hs888, hs889, hs890, hs891, hs892, hs893, hs894, hs895]

end AllDiagrams.NumericCompact27
