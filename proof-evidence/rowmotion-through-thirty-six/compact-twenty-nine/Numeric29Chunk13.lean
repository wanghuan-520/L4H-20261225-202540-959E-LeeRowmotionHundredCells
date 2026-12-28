import SingletonReturn

namespace AllDiagrams.NumericCompact29

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b832 : Bucket := ([1045, 217, 483], [[8, 7, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs832 : b832.2.all (fun w => decide (numericShortKey w = b832.1)) = true := by decide +kernel

private theorem baseline832 : (mixedCheck b832 || distinguishes numericPairs b832) = true := by
  rw [show mixedCheck b832 = true from (numericMixedCheck_eq b832).symm.trans (by decide +kernel : numericMixedCheck b832 = true), Bool.true_or]

private theorem pass832 : (mixedCheck b832 || distinguishes numericPairs b832 || distinguishes (singletonReturnKey 10) b832) = true := by
  rw [baseline832, Bool.true_or]

def b833 : Bucket := ([1045, 225, 511], [[8, 8, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs833 : b833.2.all (fun w => decide (numericShortKey w = b833.1)) = true := by decide +kernel

private theorem baseline833 : (mixedCheck b833 || distinguishes numericPairs b833) = true := by
  rw [show mixedCheck b833 = true from (numericMixedCheck_eq b833).symm.trans (by decide +kernel : numericMixedCheck b833 = true), Bool.true_or]

private theorem pass833 : (mixedCheck b833 || distinguishes numericPairs b833 || distinguishes (singletonReturnKey 10) b833) = true := by
  rw [baseline833, Bool.true_or]

def b834 : Bucket := ([1046, 193, 425], [[6, 4, 4, 4, 4, 3, 2, 2]])

private theorem hs834 : b834.2.all (fun w => decide (numericShortKey w = b834.1)) = true := by decide +kernel

private theorem baseline834 : (mixedCheck b834 || distinguishes numericPairs b834) = true := by
  rw [show mixedCheck b834 = true from (numericMixedCheck_eq b834).symm.trans (by decide +kernel : numericMixedCheck b834 = true), Bool.true_or]

private theorem pass834 : (mixedCheck b834 || distinguishes numericPairs b834 || distinguishes (singletonReturnKey 10) b834) = true := by
  rw [baseline834, Bool.true_or]

def b835 : Bucket := ([1046, 201, 437], [[5, 5, 5, 3, 3, 2, 2, 2, 2]])

private theorem hs835 : b835.2.all (fun w => decide (numericShortKey w = b835.1)) = true := by decide +kernel

private theorem baseline835 : (mixedCheck b835 || distinguishes numericPairs b835) = true := by
  rw [show mixedCheck b835 = true from (numericMixedCheck_eq b835).symm.trans (by decide +kernel : numericMixedCheck b835 = true), Bool.true_or]

private theorem pass835 : (mixedCheck b835 || distinguishes numericPairs b835 || distinguishes (singletonReturnKey 10) b835) = true := by
  rw [baseline835, Bool.true_or]

def b836 : Bucket := ([1046, 220, 487], [[6, 6, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs836 : b836.2.all (fun w => decide (numericShortKey w = b836.1)) = true := by decide +kernel

private theorem baseline836 : (mixedCheck b836 || distinguishes numericPairs b836) = true := by
  rw [show mixedCheck b836 = true from (numericMixedCheck_eq b836).symm.trans (by decide +kernel : numericMixedCheck b836 = true), Bool.true_or]

private theorem pass836 : (mixedCheck b836 || distinguishes numericPairs b836 || distinguishes (singletonReturnKey 10) b836) = true := by
  rw [baseline836, Bool.true_or]

def b837 : Bucket := ([1046, 232, 536], [[11, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs837 : b837.2.all (fun w => decide (numericShortKey w = b837.1)) = true := by decide +kernel

private theorem baseline837 : (mixedCheck b837 || distinguishes numericPairs b837) = true := by
  rw [show mixedCheck b837 = true from (numericMixedCheck_eq b837).symm.trans (by decide +kernel : numericMixedCheck b837 = true), Bool.true_or]

private theorem pass837 : (mixedCheck b837 || distinguishes numericPairs b837 || distinguishes (singletonReturnKey 10) b837) = true := by
  rw [baseline837, Bool.true_or]

def b838 : Bucket := ([1047, 193, 429], [[6, 4, 3, 3, 3, 3, 3, 2, 2]])

private theorem hs838 : b838.2.all (fun w => decide (numericShortKey w = b838.1)) = true := by decide +kernel

private theorem baseline838 : (mixedCheck b838 || distinguishes numericPairs b838) = true := by
  rw [show mixedCheck b838 = true from (numericMixedCheck_eq b838).symm.trans (by decide +kernel : numericMixedCheck b838 = true), Bool.true_or]

private theorem pass838 : (mixedCheck b838 || distinguishes numericPairs b838 || distinguishes (singletonReturnKey 10) b838) = true := by
  rw [baseline838, Bool.true_or]

def b839 : Bucket := ([1048, 207, 491], [[7, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs839 : b839.2.all (fun w => decide (numericShortKey w = b839.1)) = true := by decide +kernel

private theorem baseline839 : (mixedCheck b839 || distinguishes numericPairs b839) = true := by
  rw [show mixedCheck b839 = true from (numericMixedCheck_eq b839).symm.trans (by decide +kernel : numericMixedCheck b839 = true), Bool.true_or]

private theorem pass839 : (mixedCheck b839 || distinguishes numericPairs b839 || distinguishes (singletonReturnKey 10) b839) = true := by
  rw [baseline839, Bool.true_or]

def b840 : Bucket := ([1050, 190, 425], [[6, 4, 4, 4, 4, 4, 1, 1, 1]])

private theorem hs840 : b840.2.all (fun w => decide (numericShortKey w = b840.1)) = true := by decide +kernel

private theorem baseline840 : (mixedCheck b840 || distinguishes numericPairs b840) = true := by
  rw [show mixedCheck b840 = true from (numericMixedCheck_eq b840).symm.trans (by decide +kernel : numericMixedCheck b840 = true), Bool.true_or]

private theorem pass840 : (mixedCheck b840 || distinguishes numericPairs b840 || distinguishes (singletonReturnKey 10) b840) = true := by
  rw [baseline840, Bool.true_or]

def b841 : Bucket := ([1050, 210, 486], [[7, 5, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs841 : b841.2.all (fun w => decide (numericShortKey w = b841.1)) = true := by decide +kernel

private theorem baseline841 : (mixedCheck b841 || distinguishes numericPairs b841) = true := by
  rw [show mixedCheck b841 = true from (numericMixedCheck_eq b841).symm.trans (by decide +kernel : numericMixedCheck b841 = true), Bool.true_or]

private theorem pass841 : (mixedCheck b841 || distinguishes numericPairs b841 || distinguishes (singletonReturnKey 10) b841) = true := by
  rw [baseline841, Bool.true_or]

def b842 : Bucket := ([1050, 210, 490], [[8, 3, 3, 3, 2, 2, 2, 2, 2, 2]])

private theorem hs842 : b842.2.all (fun w => decide (numericShortKey w = b842.1)) = true := by decide +kernel

private theorem baseline842 : (mixedCheck b842 || distinguishes numericPairs b842) = true := by
  rw [show mixedCheck b842 = true from (numericMixedCheck_eq b842).symm.trans (by decide +kernel : numericMixedCheck b842 = true), Bool.true_or]

private theorem pass842 : (mixedCheck b842 || distinguishes numericPairs b842 || distinguishes (singletonReturnKey 10) b842) = true := by
  rw [baseline842, Bool.true_or]

def b843 : Bucket := ([1050, 234, 562], [[11, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs843 : b843.2.all (fun w => decide (numericShortKey w = b843.1)) = true := by decide +kernel

private theorem baseline843 : (mixedCheck b843 || distinguishes numericPairs b843) = true := by
  rw [show mixedCheck b843 = true from (numericMixedCheck_eq b843).symm.trans (by decide +kernel : numericMixedCheck b843 = true), Bool.true_or]

private theorem pass843 : (mixedCheck b843 || distinguishes numericPairs b843 || distinguishes (singletonReturnKey 10) b843) = true := by
  rw [baseline843, Bool.true_or]

def b844 : Bucket := ([1051, 196, 428], [[5, 4, 4, 3, 3, 2, 2, 2, 2, 2]])

private theorem hs844 : b844.2.all (fun w => decide (numericShortKey w = b844.1)) = true := by decide +kernel

private theorem baseline844 : (mixedCheck b844 || distinguishes numericPairs b844) = true := by
  rw [show mixedCheck b844 = true from (numericMixedCheck_eq b844).symm.trans (by decide +kernel : numericMixedCheck b844 = true), Bool.true_or]

private theorem pass844 : (mixedCheck b844 || distinguishes numericPairs b844 || distinguishes (singletonReturnKey 10) b844) = true := by
  rw [baseline844, Bool.true_or]

def b845 : Bucket := ([1052, 192, 413], [[6, 5, 5, 5, 3, 3, 2]])

private theorem hs845 : b845.2.all (fun w => decide (numericShortKey w = b845.1)) = true := by decide +kernel

private theorem baseline845 : (mixedCheck b845 || distinguishes numericPairs b845) = true := by
  rw [show mixedCheck b845 = true from (numericMixedCheck_eq b845).symm.trans (by decide +kernel : numericMixedCheck b845 = true), Bool.true_or]

private theorem pass845 : (mixedCheck b845 || distinguishes numericPairs b845 || distinguishes (singletonReturnKey 10) b845) = true := by
  rw [baseline845, Bool.true_or]

def b846 : Bucket := ([1052, 213, 479], [[6, 6, 6, 4, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs846 : b846.2.all (fun w => decide (numericShortKey w = b846.1)) = true := by decide +kernel

private theorem baseline846 : (mixedCheck b846 || distinguishes numericPairs b846) = true := by
  rw [show mixedCheck b846 = true from (numericMixedCheck_eq b846).symm.trans (by decide +kernel : numericMixedCheck b846 = true), Bool.true_or]

private theorem pass846 : (mixedCheck b846 || distinguishes numericPairs b846 || distinguishes (singletonReturnKey 10) b846) = true := by
  rw [baseline846, Bool.true_or]

def b847 : Bucket := ([1052, 214, 470], [[5, 5, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs847 : b847.2.all (fun w => decide (numericShortKey w = b847.1)) = true := by decide +kernel

private theorem baseline847 : (mixedCheck b847 || distinguishes numericPairs b847) = true := by
  rw [show mixedCheck b847 = true from (numericMixedCheck_eq b847).symm.trans (by decide +kernel : numericMixedCheck b847 = true), Bool.true_or]

private theorem pass847 : (mixedCheck b847 || distinguishes numericPairs b847 || distinguishes (singletonReturnKey 10) b847) = true := by
  rw [baseline847, Bool.true_or]

def b848 : Bucket := ([1053, 219, 489], [[8, 8, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs848 : b848.2.all (fun w => decide (numericShortKey w = b848.1)) = true := by decide +kernel

private theorem baseline848 : (mixedCheck b848 || distinguishes numericPairs b848) = true := by
  rw [show mixedCheck b848 = true from (numericMixedCheck_eq b848).symm.trans (by decide +kernel : numericMixedCheck b848 = true), Bool.true_or]

private theorem pass848 : (mixedCheck b848 || distinguishes numericPairs b848 || distinguishes (singletonReturnKey 10) b848) = true := by
  rw [baseline848, Bool.true_or]

def b849 : Bucket := ([1053, 222, 501], [[8, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs849 : b849.2.all (fun w => decide (numericShortKey w = b849.1)) = true := by decide +kernel

private theorem baseline849 : (mixedCheck b849 || distinguishes numericPairs b849) = true := by
  rw [show mixedCheck b849 = true from (numericMixedCheck_eq b849).symm.trans (by decide +kernel : numericMixedCheck b849 = true), Bool.true_or]

private theorem pass849 : (mixedCheck b849 || distinguishes numericPairs b849 || distinguishes (singletonReturnKey 10) b849) = true := by
  rw [baseline849, Bool.true_or]

def b850 : Bucket := ([1053, 228, 531], [[11, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1], [11, 8, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs850 : b850.2.all (fun w => decide (numericShortKey w = b850.1)) = true := by decide +kernel

private theorem baseline850 : (mixedCheck b850 || distinguishes numericPairs b850) = true := by
  rw [show mixedCheck b850 = true from (numericMixedCheck_eq b850).symm.trans (by decide +kernel : numericMixedCheck b850 = true), Bool.true_or]

private theorem pass850 : (mixedCheck b850 || distinguishes numericPairs b850 || distinguishes (singletonReturnKey 10) b850) = true := by
  rw [baseline850, Bool.true_or]

def b851 : Bucket := ([1055, 211, 494], [[8, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs851 : b851.2.all (fun w => decide (numericShortKey w = b851.1)) = true := by decide +kernel

private theorem baseline851 : (mixedCheck b851 || distinguishes numericPairs b851) = true := by
  rw [show mixedCheck b851 = true from (numericMixedCheck_eq b851).symm.trans (by decide +kernel : numericMixedCheck b851 = true), Bool.true_or]

private theorem pass851 : (mixedCheck b851 || distinguishes numericPairs b851 || distinguishes (singletonReturnKey 10) b851) = true := by
  rw [baseline851, Bool.true_or]

def b852 : Bucket := ([1055, 235, 565], [[12, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], [12, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs852 : b852.2.all (fun w => decide (numericShortKey w = b852.1)) = true := by decide +kernel

private theorem baseline852 : (mixedCheck b852 || distinguishes numericPairs b852) = true := by
  rw [show mixedCheck b852 = true from (numericMixedCheck_eq b852).symm.trans (by decide +kernel : numericMixedCheck b852 = true), Bool.true_or]

private theorem pass852 : (mixedCheck b852 || distinguishes numericPairs b852 || distinguishes (singletonReturnKey 10) b852) = true := by
  rw [baseline852, Bool.true_or]

def b853 : Bucket := ([1056, 208, 468], [[5, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs853 : b853.2.all (fun w => decide (numericShortKey w = b853.1)) = true := by decide +kernel

private theorem baseline853 : (mixedCheck b853 || distinguishes numericPairs b853) = true := by
  rw [show mixedCheck b853 = true from (numericMixedCheck_eq b853).symm.trans (by decide +kernel : numericMixedCheck b853 = true), Bool.true_or]

private theorem pass853 : (mixedCheck b853 || distinguishes numericPairs b853 || distinguishes (singletonReturnKey 10) b853) = true := by
  rw [baseline853, Bool.true_or]

def b854 : Bucket := ([1056, 214, 474], [[7, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs854 : b854.2.all (fun w => decide (numericShortKey w = b854.1)) = true := by decide +kernel

private theorem baseline854 : (mixedCheck b854 || distinguishes numericPairs b854) = true := by
  rw [show mixedCheck b854 = true from (numericMixedCheck_eq b854).symm.trans (by decide +kernel : numericMixedCheck b854 = true), Bool.true_or]

private theorem pass854 : (mixedCheck b854 || distinguishes numericPairs b854 || distinguishes (singletonReturnKey 10) b854) = true := by
  rw [baseline854, Bool.true_or]

def b855 : Bucket := ([1056, 234, 542], [[12, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs855 : b855.2.all (fun w => decide (numericShortKey w = b855.1)) = true := by decide +kernel

private theorem baseline855 : (mixedCheck b855 || distinguishes numericPairs b855) = true := by
  rw [show mixedCheck b855 = true from (numericMixedCheck_eq b855).symm.trans (by decide +kernel : numericMixedCheck b855 = true), Bool.true_or]

private theorem pass855 : (mixedCheck b855 || distinguishes numericPairs b855 || distinguishes (singletonReturnKey 10) b855) = true := by
  rw [baseline855, Bool.true_or]

def b856 : Bucket := ([1057, 217, 510], [[6, 5, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs856 : b856.2.all (fun w => decide (numericShortKey w = b856.1)) = true := by decide +kernel

private theorem baseline856 : (mixedCheck b856 || distinguishes numericPairs b856) = true := by
  rw [show mixedCheck b856 = true from (numericMixedCheck_eq b856).symm.trans (by decide +kernel : numericMixedCheck b856 = true), Bool.true_or]

private theorem pass856 : (mixedCheck b856 || distinguishes numericPairs b856 || distinguishes (singletonReturnKey 10) b856) = true := by
  rw [baseline856, Bool.true_or]

def b857 : Bucket := ([1060, 234, 544], [[12, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs857 : b857.2.all (fun w => decide (numericShortKey w = b857.1)) = true := by decide +kernel

private theorem baseline857 : (mixedCheck b857 || distinguishes numericPairs b857) = true := by
  rw [show mixedCheck b857 = true from (numericMixedCheck_eq b857).symm.trans (by decide +kernel : numericMixedCheck b857 = true), Bool.true_or]

private theorem pass857 : (mixedCheck b857 || distinguishes numericPairs b857 || distinguishes (singletonReturnKey 10) b857) = true := by
  rw [baseline857, Bool.true_or]

def b858 : Bucket := ([1061, 212, 478], [[5, 5, 5, 4, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs858 : b858.2.all (fun w => decide (numericShortKey w = b858.1)) = true := by decide +kernel

private theorem baseline858 : (mixedCheck b858 || distinguishes numericPairs b858) = true := by
  rw [show mixedCheck b858 = true from (numericMixedCheck_eq b858).symm.trans (by decide +kernel : numericMixedCheck b858 = true), Bool.true_or]

private theorem pass858 : (mixedCheck b858 || distinguishes numericPairs b858 || distinguishes (singletonReturnKey 10) b858) = true := by
  rw [baseline858, Bool.true_or]

def b859 : Bucket := ([1061, 212, 495], [[8, 4, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs859 : b859.2.all (fun w => decide (numericShortKey w = b859.1)) = true := by decide +kernel

private theorem baseline859 : (mixedCheck b859 || distinguishes numericPairs b859) = true := by
  rw [show mixedCheck b859 = true from (numericMixedCheck_eq b859).symm.trans (by decide +kernel : numericMixedCheck b859 = true), Bool.true_or]

private theorem pass859 : (mixedCheck b859 || distinguishes numericPairs b859 || distinguishes (singletonReturnKey 10) b859) = true := by
  rw [baseline859, Bool.true_or]

def b860 : Bucket := ([1062, 195, 434], [[5, 4, 4, 4, 3, 3, 3, 1, 1, 1]])

private theorem hs860 : b860.2.all (fun w => decide (numericShortKey w = b860.1)) = true := by decide +kernel

private theorem baseline860 : (mixedCheck b860 || distinguishes numericPairs b860) = true := by
  rw [show mixedCheck b860 = true from (numericMixedCheck_eq b860).symm.trans (by decide +kernel : numericMixedCheck b860 = true), Bool.true_or]

private theorem pass860 : (mixedCheck b860 || distinguishes numericPairs b860 || distinguishes (singletonReturnKey 10) b860) = true := by
  rw [baseline860, Bool.true_or]

def b861 : Bucket := ([1062, 220, 478], [[6, 6, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs861 : b861.2.all (fun w => decide (numericShortKey w = b861.1)) = true := by decide +kernel

private theorem baseline861 : (mixedCheck b861 || distinguishes numericPairs b861) = true := by
  rw [show mixedCheck b861 = true from (numericMixedCheck_eq b861).symm.trans (by decide +kernel : numericMixedCheck b861 = true), Bool.true_or]

private theorem pass861 : (mixedCheck b861 || distinguishes numericPairs b861 || distinguishes (singletonReturnKey 10) b861) = true := by
  rw [baseline861, Bool.true_or]

def b862 : Bucket := ([1063, 216, 467], [[6, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs862 : b862.2.all (fun w => decide (numericShortKey w = b862.1)) = true := by decide +kernel

private theorem baseline862 : (mixedCheck b862 || distinguishes numericPairs b862) = true := by
  rw [show mixedCheck b862 = true from (numericMixedCheck_eq b862).symm.trans (by decide +kernel : numericMixedCheck b862 = true), Bool.true_or]

private theorem pass862 : (mixedCheck b862 || distinguishes numericPairs b862 || distinguishes (singletonReturnKey 10) b862) = true := by
  rw [baseline862, Bool.true_or]

def b863 : Bucket := ([1063, 224, 539], [[9, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs863 : b863.2.all (fun w => decide (numericShortKey w = b863.1)) = true := by decide +kernel

private theorem baseline863 : (mixedCheck b863 || distinguishes numericPairs b863) = true := by
  rw [show mixedCheck b863 = true from (numericMixedCheck_eq b863).symm.trans (by decide +kernel : numericMixedCheck b863 = true), Bool.true_or]

private theorem pass863 : (mixedCheck b863 || distinguishes numericPairs b863 || distinguishes (singletonReturnKey 10) b863) = true := by
  rw [baseline863, Bool.true_or]

def b864 : Bucket := ([1064, 210, 494], [[6, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs864 : b864.2.all (fun w => decide (numericShortKey w = b864.1)) = true := by decide +kernel

private theorem baseline864 : (mixedCheck b864 || distinguishes numericPairs b864) = true := by
  rw [show mixedCheck b864 = true from (numericMixedCheck_eq b864).symm.trans (by decide +kernel : numericMixedCheck b864 = true), Bool.true_or]

private theorem pass864 : (mixedCheck b864 || distinguishes numericPairs b864 || distinguishes (singletonReturnKey 10) b864) = true := by
  rw [baseline864, Bool.true_or]

def b865 : Bucket := ([1064, 233, 541], [[11, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs865 : b865.2.all (fun w => decide (numericShortKey w = b865.1)) = true := by decide +kernel

private theorem baseline865 : (mixedCheck b865 || distinguishes numericPairs b865) = true := by
  rw [show mixedCheck b865 = true from (numericMixedCheck_eq b865).symm.trans (by decide +kernel : numericMixedCheck b865 = true), Bool.true_or]

private theorem pass865 : (mixedCheck b865 || distinguishes numericPairs b865 || distinguishes (singletonReturnKey 10) b865) = true := by
  rw [baseline865, Bool.true_or]

def b866 : Bucket := ([1065, 216, 513], [[6, 5, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs866 : b866.2.all (fun w => decide (numericShortKey w = b866.1)) = true := by decide +kernel

private theorem baseline866 : (mixedCheck b866 || distinguishes numericPairs b866) = true := by
  rw [show mixedCheck b866 = true from (numericMixedCheck_eq b866).symm.trans (by decide +kernel : numericMixedCheck b866 = true), Bool.true_or]

private theorem pass866 : (mixedCheck b866 || distinguishes numericPairs b866 || distinguishes (singletonReturnKey 10) b866) = true := by
  rw [baseline866, Bool.true_or]

def b867 : Bucket := ([1065, 221, 519], [[8, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs867 : b867.2.all (fun w => decide (numericShortKey w = b867.1)) = true := by decide +kernel

private theorem baseline867 : (mixedCheck b867 || distinguishes numericPairs b867) = true := by
  rw [show mixedCheck b867 = true from (numericMixedCheck_eq b867).symm.trans (by decide +kernel : numericMixedCheck b867 = true), Bool.true_or]

private theorem pass867 : (mixedCheck b867 || distinguishes numericPairs b867 || distinguishes (singletonReturnKey 10) b867) = true := by
  rw [baseline867, Bool.true_or]

def b868 : Bucket := ([1065, 225, 510], [[7, 7, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs868 : b868.2.all (fun w => decide (numericShortKey w = b868.1)) = true := by decide +kernel

private theorem baseline868 : (mixedCheck b868 || distinguishes numericPairs b868) = true := by
  rw [show mixedCheck b868 = true from (numericMixedCheck_eq b868).symm.trans (by decide +kernel : numericMixedCheck b868 = true), Bool.true_or]

private theorem pass868 : (mixedCheck b868 || distinguishes numericPairs b868 || distinguishes (singletonReturnKey 10) b868) = true := by
  rw [baseline868, Bool.true_or]

def b869 : Bucket := ([1066, 208, 462], [[5, 4, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs869 : b869.2.all (fun w => decide (numericShortKey w = b869.1)) = true := by decide +kernel

private theorem baseline869 : (mixedCheck b869 || distinguishes numericPairs b869) = true := by
  rw [show mixedCheck b869 = true from (numericMixedCheck_eq b869).symm.trans (by decide +kernel : numericMixedCheck b869 = true), Bool.true_or]

private theorem pass869 : (mixedCheck b869 || distinguishes numericPairs b869 || distinguishes (singletonReturnKey 10) b869) = true := by
  rw [baseline869, Bool.true_or]

def b870 : Bucket := ([1066, 215, 483], [[5, 5, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs870 : b870.2.all (fun w => decide (numericShortKey w = b870.1)) = true := by decide +kernel

private theorem baseline870 : (mixedCheck b870 || distinguishes numericPairs b870) = true := by
  rw [show mixedCheck b870 = true from (numericMixedCheck_eq b870).symm.trans (by decide +kernel : numericMixedCheck b870 = true), Bool.true_or]

private theorem pass870 : (mixedCheck b870 || distinguishes numericPairs b870 || distinguishes (singletonReturnKey 10) b870) = true := by
  rw [baseline870, Bool.true_or]

def b871 : Bucket := ([1067, 200, 453], [[5, 5, 3, 3, 3, 3, 2, 2, 2, 1]])

private theorem hs871 : b871.2.all (fun w => decide (numericShortKey w = b871.1)) = true := by decide +kernel

private theorem baseline871 : (mixedCheck b871 || distinguishes numericPairs b871) = true := by
  rw [show mixedCheck b871 = true from (numericMixedCheck_eq b871).symm.trans (by decide +kernel : numericMixedCheck b871 = true), Bool.true_or]

private theorem pass871 : (mixedCheck b871 || distinguishes numericPairs b871 || distinguishes (singletonReturnKey 10) b871) = true := by
  rw [baseline871, Bool.true_or]

def b872 : Bucket := ([1067, 207, 490], [[7, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs872 : b872.2.all (fun w => decide (numericShortKey w = b872.1)) = true := by decide +kernel

private theorem baseline872 : (mixedCheck b872 || distinguishes numericPairs b872) = true := by
  rw [show mixedCheck b872 = true from (numericMixedCheck_eq b872).symm.trans (by decide +kernel : numericMixedCheck b872 = true), Bool.true_or]

private theorem pass872 : (mixedCheck b872 || distinguishes numericPairs b872 || distinguishes (singletonReturnKey 10) b872) = true := by
  rw [baseline872, Bool.true_or]

def b873 : Bucket := ([1068, 210, 503], [[8, 3, 3, 3, 3, 3, 3, 1, 1, 1]])

private theorem hs873 : b873.2.all (fun w => decide (numericShortKey w = b873.1)) = true := by decide +kernel

private theorem baseline873 : (mixedCheck b873 || distinguishes numericPairs b873) = true := by
  rw [show mixedCheck b873 = true from (numericMixedCheck_eq b873).symm.trans (by decide +kernel : numericMixedCheck b873 = true), Bool.true_or]

private theorem pass873 : (mixedCheck b873 || distinguishes numericPairs b873 || distinguishes (singletonReturnKey 10) b873) = true := by
  rw [baseline873, Bool.true_or]

def b874 : Bucket := ([1070, 195, 431], [[6, 6, 4, 4, 4, 3, 2]])

private theorem hs874 : b874.2.all (fun w => decide (numericShortKey w = b874.1)) = true := by decide +kernel

private theorem baseline874 : (mixedCheck b874 || distinguishes numericPairs b874) = true := by
  rw [show mixedCheck b874 = true from (numericMixedCheck_eq b874).symm.trans (by decide +kernel : numericMixedCheck b874 = true), Bool.true_or]

private theorem pass874 : (mixedCheck b874 || distinguishes numericPairs b874 || distinguishes (singletonReturnKey 10) b874) = true := by
  rw [baseline874, Bool.true_or]

def b875 : Bucket := ([1070, 200, 450], [[5, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs875 : b875.2.all (fun w => decide (numericShortKey w = b875.1)) = true := by decide +kernel

private theorem baseline875 : (mixedCheck b875 || distinguishes numericPairs b875) = true := by
  rw [show mixedCheck b875 = true from (numericMixedCheck_eq b875).symm.trans (by decide +kernel : numericMixedCheck b875 = true), Bool.true_or]

private theorem pass875 : (mixedCheck b875 || distinguishes numericPairs b875 || distinguishes (singletonReturnKey 10) b875) = true := by
  rw [baseline875, Bool.true_or]

def b876 : Bucket := ([1070, 202, 457], [[5, 5, 3, 3, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs876 : b876.2.all (fun w => decide (numericShortKey w = b876.1)) = true := by decide +kernel

private theorem baseline876 : (mixedCheck b876 || distinguishes numericPairs b876) = true := by
  rw [show mixedCheck b876 = true from (numericMixedCheck_eq b876).symm.trans (by decide +kernel : numericMixedCheck b876 = true), Bool.true_or]

private theorem pass876 : (mixedCheck b876 || distinguishes numericPairs b876 || distinguishes (singletonReturnKey 10) b876) = true := by
  rw [baseline876, Bool.true_or]

def b877 : Bucket := ([1070, 205, 470], [[5, 4, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs877 : b877.2.all (fun w => decide (numericShortKey w = b877.1)) = true := by decide +kernel

private theorem baseline877 : (mixedCheck b877 || distinguishes numericPairs b877) = true := by
  rw [show mixedCheck b877 = true from (numericMixedCheck_eq b877).symm.trans (by decide +kernel : numericMixedCheck b877 = true), Bool.true_or]

private theorem pass877 : (mixedCheck b877 || distinguishes numericPairs b877 || distinguishes (singletonReturnKey 10) b877) = true := by
  rw [baseline877, Bool.true_or]

def b878 : Bucket := ([1070, 207, 475], [[5, 4, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs878 : b878.2.all (fun w => decide (numericShortKey w = b878.1)) = true := by decide +kernel

private theorem baseline878 : (mixedCheck b878 || distinguishes numericPairs b878) = true := by
  rw [show mixedCheck b878 = true from (numericMixedCheck_eq b878).symm.trans (by decide +kernel : numericMixedCheck b878 = true), Bool.true_or]

private theorem pass878 : (mixedCheck b878 || distinguishes numericPairs b878 || distinguishes (singletonReturnKey 10) b878) = true := by
  rw [baseline878, Bool.true_or]

def b879 : Bucket := ([1070, 216, 512], [[9, 3, 3, 3, 3, 2, 2, 2, 2], [9, 9, 5, 1, 1, 1, 1, 1, 1]])

private theorem hs879 : b879.2.all (fun w => decide (numericShortKey w = b879.1)) = true := by decide +kernel

private theorem baseline879 : (mixedCheck b879 || distinguishes numericPairs b879) = true := by
  rw [show mixedCheck b879 = true from (numericMixedCheck_eq b879).symm.trans (by decide +kernel : numericMixedCheck b879 = true), Bool.true_or]

private theorem pass879 : (mixedCheck b879 || distinguishes numericPairs b879 || distinguishes (singletonReturnKey 10) b879) = true := by
  rw [baseline879, Bool.true_or]

def b880 : Bucket := ([1071, 195, 435], [[5, 5, 4, 3, 3, 3, 3, 2, 1]])

private theorem hs880 : b880.2.all (fun w => decide (numericShortKey w = b880.1)) = true := by decide +kernel

private theorem baseline880 : (mixedCheck b880 || distinguishes numericPairs b880) = true := by
  rw [show mixedCheck b880 = true from (numericMixedCheck_eq b880).symm.trans (by decide +kernel : numericMixedCheck b880 = true), Bool.true_or]

private theorem pass880 : (mixedCheck b880 || distinguishes numericPairs b880 || distinguishes (singletonReturnKey 10) b880) = true := by
  rw [baseline880, Bool.true_or]

def b881 : Bucket := ([1071, 204, 454], [[5, 5, 5, 5, 2, 2, 2, 1, 1, 1]])

private theorem hs881 : b881.2.all (fun w => decide (numericShortKey w = b881.1)) = true := by decide +kernel

private theorem baseline881 : (mixedCheck b881 || distinguishes numericPairs b881) = true := by
  rw [show mixedCheck b881 = true from (numericMixedCheck_eq b881).symm.trans (by decide +kernel : numericMixedCheck b881 = true), Bool.true_or]

private theorem pass881 : (mixedCheck b881 || distinguishes numericPairs b881 || distinguishes (singletonReturnKey 10) b881) = true := by
  rw [baseline881, Bool.true_or]

def b882 : Bucket := ([1071, 207, 460], [[5, 5, 5, 5, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs882 : b882.2.all (fun w => decide (numericShortKey w = b882.1)) = true := by decide +kernel

private theorem baseline882 : (mixedCheck b882 || distinguishes numericPairs b882) = true := by
  rw [show mixedCheck b882 = true from (numericMixedCheck_eq b882).symm.trans (by decide +kernel : numericMixedCheck b882 = true), Bool.true_or]

private theorem pass882 : (mixedCheck b882 || distinguishes numericPairs b882 || distinguishes (singletonReturnKey 10) b882) = true := by
  rw [baseline882, Bool.true_or]

def b883 : Bucket := ([1071, 213, 487], [[5, 5, 5, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs883 : b883.2.all (fun w => decide (numericShortKey w = b883.1)) = true := by decide +kernel

private theorem baseline883 : (mixedCheck b883 || distinguishes numericPairs b883) = true := by
  rw [show mixedCheck b883 = true from (numericMixedCheck_eq b883).symm.trans (by decide +kernel : numericMixedCheck b883 = true), Bool.true_or]

private theorem pass883 : (mixedCheck b883 || distinguishes numericPairs b883 || distinguishes (singletonReturnKey 10) b883) = true := by
  rw [baseline883, Bool.true_or]

def b884 : Bucket := ([1071, 213, 492], [[8, 5, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs884 : b884.2.all (fun w => decide (numericShortKey w = b884.1)) = true := by decide +kernel

private theorem baseline884 : (mixedCheck b884 || distinguishes numericPairs b884) = true := by
  rw [show mixedCheck b884 = true from (numericMixedCheck_eq b884).symm.trans (by decide +kernel : numericMixedCheck b884 = true), Bool.true_or]

private theorem pass884 : (mixedCheck b884 || distinguishes numericPairs b884 || distinguishes (singletonReturnKey 10) b884) = true := by
  rw [baseline884, Bool.true_or]

def b885 : Bucket := ([1071, 216, 475], [[5, 5, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs885 : b885.2.all (fun w => decide (numericShortKey w = b885.1)) = true := by decide +kernel

private theorem baseline885 : (mixedCheck b885 || distinguishes numericPairs b885) = true := by
  rw [show mixedCheck b885 = true from (numericMixedCheck_eq b885).symm.trans (by decide +kernel : numericMixedCheck b885 = true), Bool.true_or]

private theorem pass885 : (mixedCheck b885 || distinguishes numericPairs b885 || distinguishes (singletonReturnKey 10) b885) = true := by
  rw [baseline885, Bool.true_or]

def b886 : Bucket := ([1072, 196, 442], [[5, 4, 3, 3, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs886 : b886.2.all (fun w => decide (numericShortKey w = b886.1)) = true := by decide +kernel

private theorem baseline886 : (mixedCheck b886 || distinguishes numericPairs b886) = true := by
  rw [show mixedCheck b886 = true from (numericMixedCheck_eq b886).symm.trans (by decide +kernel : numericMixedCheck b886 = true), Bool.true_or]

private theorem pass886 : (mixedCheck b886 || distinguishes numericPairs b886 || distinguishes (singletonReturnKey 10) b886) = true := by
  rw [baseline886, Bool.true_or]

def b887 : Bucket := ([1072, 197, 442], [[5, 4, 3, 3, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs887 : b887.2.all (fun w => decide (numericShortKey w = b887.1)) = true := by decide +kernel

private theorem baseline887 : (mixedCheck b887 || distinguishes numericPairs b887) = true := by
  rw [show mixedCheck b887 = true from (numericMixedCheck_eq b887).symm.trans (by decide +kernel : numericMixedCheck b887 = true), Bool.true_or]

private theorem pass887 : (mixedCheck b887 || distinguishes numericPairs b887 || distinguishes (singletonReturnKey 10) b887) = true := by
  rw [baseline887, Bool.true_or]

def b888 : Bucket := ([1072, 198, 440], [[5, 5, 4, 3, 3, 3, 2, 2, 2]])

private theorem hs888 : b888.2.all (fun w => decide (numericShortKey w = b888.1)) = true := by decide +kernel

private theorem baseline888 : (mixedCheck b888 || distinguishes numericPairs b888) = true := by
  rw [show mixedCheck b888 = true from (numericMixedCheck_eq b888).symm.trans (by decide +kernel : numericMixedCheck b888 = true), Bool.true_or]

private theorem pass888 : (mixedCheck b888 || distinguishes numericPairs b888 || distinguishes (singletonReturnKey 10) b888) = true := by
  rw [baseline888, Bool.true_or]

def b889 : Bucket := ([1072, 223, 504], [[9, 9, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs889 : b889.2.all (fun w => decide (numericShortKey w = b889.1)) = true := by decide +kernel

private theorem baseline889 : (mixedCheck b889 || distinguishes numericPairs b889) = true := by
  rw [show mixedCheck b889 = true from (numericMixedCheck_eq b889).symm.trans (by decide +kernel : numericMixedCheck b889 = true), Bool.true_or]

private theorem pass889 : (mixedCheck b889 || distinguishes numericPairs b889 || distinguishes (singletonReturnKey 10) b889) = true := by
  rw [baseline889, Bool.true_or]

def b890 : Bucket := ([1072, 226, 546], [[9, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs890 : b890.2.all (fun w => decide (numericShortKey w = b890.1)) = true := by decide +kernel

private theorem baseline890 : (mixedCheck b890 || distinguishes numericPairs b890) = true := by
  rw [show mixedCheck b890 = true from (numericMixedCheck_eq b890).symm.trans (by decide +kernel : numericMixedCheck b890 = true), Bool.true_or]

private theorem pass890 : (mixedCheck b890 || distinguishes numericPairs b890 || distinguishes (singletonReturnKey 10) b890) = true := by
  rw [baseline890, Bool.true_or]

def b891 : Bucket := ([1072, 228, 526], [[9, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs891 : b891.2.all (fun w => decide (numericShortKey w = b891.1)) = true := by decide +kernel

private theorem baseline891 : (mixedCheck b891 || distinguishes numericPairs b891) = true := by
  rw [show mixedCheck b891 = true from (numericMixedCheck_eq b891).symm.trans (by decide +kernel : numericMixedCheck b891 = true), Bool.true_or]

private theorem pass891 : (mixedCheck b891 || distinguishes numericPairs b891 || distinguishes (singletonReturnKey 10) b891) = true := by
  rw [baseline891, Bool.true_or]

def b892 : Bucket := ([1073, 207, 491], [[6, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs892 : b892.2.all (fun w => decide (numericShortKey w = b892.1)) = true := by decide +kernel

private theorem baseline892 : (mixedCheck b892 || distinguishes numericPairs b892) = true := by
  rw [show mixedCheck b892 = true from (numericMixedCheck_eq b892).symm.trans (by decide +kernel : numericMixedCheck b892 = true), Bool.true_or]

private theorem pass892 : (mixedCheck b892 || distinguishes numericPairs b892 || distinguishes (singletonReturnKey 10) b892) = true := by
  rw [baseline892, Bool.true_or]

def b893 : Bucket := ([1073, 227, 543], [[10, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs893 : b893.2.all (fun w => decide (numericShortKey w = b893.1)) = true := by decide +kernel

private theorem baseline893 : (mixedCheck b893 || distinguishes numericPairs b893) = true := by
  rw [show mixedCheck b893 = true from (numericMixedCheck_eq b893).symm.trans (by decide +kernel : numericMixedCheck b893 = true), Bool.true_or]

private theorem pass893 : (mixedCheck b893 || distinguishes numericPairs b893 || distinguishes (singletonReturnKey 10) b893) = true := by
  rw [baseline893, Bool.true_or]

def b894 : Bucket := ([1074, 196, 436], [[5, 4, 4, 4, 4, 3, 2, 1, 1, 1]])

private theorem hs894 : b894.2.all (fun w => decide (numericShortKey w = b894.1)) = true := by decide +kernel

private theorem baseline894 : (mixedCheck b894 || distinguishes numericPairs b894) = true := by
  rw [show mixedCheck b894 = true from (numericMixedCheck_eq b894).symm.trans (by decide +kernel : numericMixedCheck b894 = true), Bool.true_or]

private theorem pass894 : (mixedCheck b894 || distinguishes numericPairs b894 || distinguishes (singletonReturnKey 10) b894) = true := by
  rw [baseline894, Bool.true_or]

def b895 : Bucket := ([1076, 199, 441], [[5, 5, 5, 5, 3, 2, 2, 1, 1]])

private theorem hs895 : b895.2.all (fun w => decide (numericShortKey w = b895.1)) = true := by decide +kernel

private theorem baseline895 : (mixedCheck b895 || distinguishes numericPairs b895) = true := by
  rw [show mixedCheck b895 = true from (numericMixedCheck_eq b895).symm.trans (by decide +kernel : numericMixedCheck b895 = true), Bool.true_or]

private theorem pass895 : (mixedCheck b895 || distinguishes numericPairs b895 || distinguishes (singletonReturnKey 10) b895) = true := by
  rw [baseline895, Bool.true_or]

def chunk13 : List Bucket := [b832, b833, b834, b835, b836, b837, b838, b839, b840, b841, b842, b843, b844, b845, b846, b847, b848, b849, b850, b851, b852, b853, b854, b855, b856, b857, b858, b859, b860, b861, b862, b863, b864, b865, b866, b867, b868, b869, b870, b871, b872, b873, b874, b875, b876, b877, b878, b879, b880, b881, b882, b883, b884, b885, b886, b887, b888, b889, b890, b891, b892, b893, b894, b895]

theorem chunk13_checks : chunk13.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnKey 10) g) = true := by
  simp only [chunk13, List.all_cons, List.all_nil, Bool.true_and, pass832, pass833, pass834, pass835, pass836, pass837, pass838, pass839, pass840, pass841, pass842, pass843, pass844, pass845, pass846, pass847, pass848, pass849, pass850, pass851, pass852, pass853, pass854, pass855, pass856, pass857, pass858, pass859, pass860, pass861, pass862, pass863, pass864, pass865, pass866, pass867, pass868, pass869, pass870, pass871, pass872, pass873, pass874, pass875, pass876, pass877, pass878, pass879, pass880, pass881, pass882, pass883, pass884, pass885, pass886, pass887, pass888, pass889, pass890, pass891, pass892, pass893, pass894, pass895]

theorem chunk13_keys : chunk13.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk13, List.all_cons, List.all_nil, Bool.true_and, hs832, hs833, hs834, hs835, hs836, hs837, hs838, hs839, hs840, hs841, hs842, hs843, hs844, hs845, hs846, hs847, hs848, hs849, hs850, hs851, hs852, hs853, hs854, hs855, hs856, hs857, hs858, hs859, hs860, hs861, hs862, hs863, hs864, hs865, hs866, hs867, hs868, hs869, hs870, hs871, hs872, hs873, hs874, hs875, hs876, hs877, hs878, hs879, hs880, hs881, hs882, hs883, hs884, hs885, hs886, hs887, hs888, hs889, hs890, hs891, hs892, hs893, hs894, hs895]

end AllDiagrams.NumericCompact29
