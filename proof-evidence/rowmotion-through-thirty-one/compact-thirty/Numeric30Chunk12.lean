import PeriodPrefix

namespace AllDiagrams.NumericCompact30

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b768 : Bucket := ([1060, 216, 498], [[7, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs768 : b768.2.all (fun w => decide (numericShortKey w = b768.1)) = true := by decide +kernel

private theorem pass768 : (mixedCheck b768 || distinguishes numericPairs b768) = true := by
  rw [show mixedCheck b768 = true from (numericMixedCheck_eq b768).symm.trans (by decide +kernel : numericMixedCheck b768 = true), Bool.true_or]

def b769 : Bucket := ([1060, 223, 472], [[6, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs769 : b769.2.all (fun w => decide (numericShortKey w = b769.1)) = true := by decide +kernel

private theorem pass769 : (mixedCheck b769 || distinguishes numericPairs b769) = true := by
  rw [show mixedCheck b769 = true from (numericMixedCheck_eq b769).symm.trans (by decide +kernel : numericMixedCheck b769 = true), Bool.true_or]

def b770 : Bucket := ([1064, 199, 434], [[6, 4, 4, 4, 4, 4, 2, 2]])

private theorem hs770 : b770.2.all (fun w => decide (numericShortKey w = b770.1)) = true := by decide +kernel

private theorem pass770 : (mixedCheck b770 || distinguishes numericPairs b770) = true := by
  rw [show mixedCheck b770 = true from (numericMixedCheck_eq b770).symm.trans (by decide +kernel : numericMixedCheck b770 = true), Bool.true_or]

def b771 : Bucket := ([1065, 216, 494], [[5, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs771 : b771.2.all (fun w => decide (numericShortKey w = b771.1)) = true := by decide +kernel

private theorem pass771 : (mixedCheck b771 || distinguishes numericPairs b771) = true := by
  rw [show mixedCheck b771 = true from (numericMixedCheck_eq b771).symm.trans (by decide +kernel : numericMixedCheck b771 = true), Bool.true_or]

def b772 : Bucket := ([1065, 224, 469], [[5, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs772 : b772.2.all (fun w => decide (numericShortKey w = b772.1)) = true := by decide +kernel

private theorem pass772 : (mixedCheck b772 || distinguishes numericPairs b772) = true := by
  rw [show mixedCheck b772 = true from (numericMixedCheck_eq b772).symm.trans (by decide +kernel : numericMixedCheck b772 = true), Bool.true_or]

def b773 : Bucket := ([1065, 240, 519], [[8, 8, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs773 : b773.2.all (fun w => decide (numericShortKey w = b773.1)) = true := by decide +kernel

private theorem pass773 : (mixedCheck b773 || distinguishes numericPairs b773) = true := by
  rw [show mixedCheck b773 = true from (numericMixedCheck_eq b773).symm.trans (by decide +kernel : numericMixedCheck b773 = true), Bool.true_or]

def b774 : Bucket := ([1066, 215, 500], [[7, 3, 3, 3, 3, 3, 2, 2, 2, 2]])

private theorem hs774 : b774.2.all (fun w => decide (numericShortKey w = b774.1)) = true := by decide +kernel

private theorem pass774 : (mixedCheck b774 || distinguishes numericPairs b774) = true := by
  rw [show mixedCheck b774 = true from (numericMixedCheck_eq b774).symm.trans (by decide +kernel : numericMixedCheck b774 = true), Bool.true_or]

def b775 : Bucket := ([1067, 242, 547], [[10, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs775 : b775.2.all (fun w => decide (numericShortKey w = b775.1)) = true := by decide +kernel

private theorem pass775 : (mixedCheck b775 || distinguishes numericPairs b775) = true := by
  rw [show mixedCheck b775 = true from (numericMixedCheck_eq b775).symm.trans (by decide +kernel : numericMixedCheck b775 = true), Bool.true_or]

def b776 : Bucket := ([1068, 199, 439], [[6, 4, 3, 3, 3, 3, 3, 3, 2]])

private theorem hs776 : b776.2.all (fun w => decide (numericShortKey w = b776.1)) = true := by decide +kernel

private theorem pass776 : (mixedCheck b776 || distinguishes numericPairs b776) = true := by
  rw [show mixedCheck b776 = true from (numericMixedCheck_eq b776).symm.trans (by decide +kernel : numericMixedCheck b776 = true), Bool.true_or]

def b777 : Bucket := ([1068, 218, 495], [[7, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs777 : b777.2.all (fun w => decide (numericShortKey w = b777.1)) = true := by decide +kernel

private theorem pass777 : (mixedCheck b777 || distinguishes numericPairs b777) = true := by
  rw [show mixedCheck b777 = true from (numericMixedCheck_eq b777).symm.trans (by decide +kernel : numericMixedCheck b777 = true), Bool.true_or]

def b778 : Bucket := ([1068, 219, 498], [[5, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs778 : b778.2.all (fun w => decide (numericShortKey w = b778.1)) = true := by decide +kernel

private theorem pass778 : (mixedCheck b778 || distinguishes numericPairs b778) = true := by
  rw [show mixedCheck b778 = true from (numericMixedCheck_eq b778).symm.trans (by decide +kernel : numericMixedCheck b778 = true), Bool.true_or]

def b779 : Bucket := ([1068, 229, 484], [[6, 6, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs779 : b779.2.all (fun w => decide (numericShortKey w = b779.1)) = true := by decide +kernel

private theorem pass779 : (mixedCheck b779 || distinguishes numericPairs b779) = true := by
  rw [show mixedCheck b779 = true from (numericMixedCheck_eq b779).symm.trans (by decide +kernel : numericMixedCheck b779 = true), Bool.true_or]

def b780 : Bucket := ([1070, 215, 500], [[7, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs780 : b780.2.all (fun w => decide (numericShortKey w = b780.1)) = true := by decide +kernel

private theorem pass780 : (mixedCheck b780 || distinguishes numericPairs b780) = true := by
  rw [show mixedCheck b780 = true from (numericMixedCheck_eq b780).symm.trans (by decide +kernel : numericMixedCheck b780 = true), Bool.true_or]

def b781 : Bucket := ([1071, 224, 478], [[5, 5, 5, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs781 : b781.2.all (fun w => decide (numericShortKey w = b781.1)) = true := by decide +kernel

private theorem pass781 : (mixedCheck b781 || distinguishes numericPairs b781) = true := by
  rw [show mixedCheck b781 = true from (numericMixedCheck_eq b781).symm.trans (by decide +kernel : numericMixedCheck b781 = true), Bool.true_or]

def b782 : Bucket := ([1071, 225, 515], [[6, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs782 : b782.2.all (fun w => decide (numericShortKey w = b782.1)) = true := by decide +kernel

private theorem pass782 : (mixedCheck b782 || distinguishes numericPairs b782) = true := by
  rw [show mixedCheck b782 = true from (numericMixedCheck_eq b782).symm.trans (by decide +kernel : numericMixedCheck b782 = true), Bool.true_or]

def b783 : Bucket := ([1072, 233, 532], [[6, 6, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs783 : b783.2.all (fun w => decide (numericShortKey w = b783.1)) = true := by decide +kernel

private theorem pass783 : (mixedCheck b783 || distinguishes numericPairs b783) = true := by
  rw [show mixedCheck b783 = true from (numericMixedCheck_eq b783).symm.trans (by decide +kernel : numericMixedCheck b783 = true), Bool.true_or]

def b784 : Bucket := ([1073, 227, 494], [[6, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs784 : b784.2.all (fun w => decide (numericShortKey w = b784.1)) = true := by decide +kernel

private theorem pass784 : (mixedCheck b784 || distinguishes numericPairs b784) = true := by
  rw [show mixedCheck b784 = true from (numericMixedCheck_eq b784).symm.trans (by decide +kernel : numericMixedCheck b784 = true), Bool.true_or]

def b785 : Bucket := ([1074, 219, 504], [[8, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs785 : b785.2.all (fun w => decide (numericShortKey w = b785.1)) = true := by decide +kernel

private theorem pass785 : (mixedCheck b785 || distinguishes numericPairs b785) = true := by
  rw [show mixedCheck b785 = true from (numericMixedCheck_eq b785).symm.trans (by decide +kernel : numericMixedCheck b785 = true), Bool.true_or]

def b786 : Bucket := ([1075, 224, 520], [[6, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs786 : b786.2.all (fun w => decide (numericShortKey w = b786.1)) = true := by decide +kernel

private theorem pass786 : (mixedCheck b786 || distinguishes numericPairs b786) = true := by
  rw [show mixedCheck b786 = true from (numericMixedCheck_eq b786).symm.trans (by decide +kernel : numericMixedCheck b786 = true), Bool.true_or]

def b787 : Bucket := ([1077, 201, 425], [[6, 5, 5, 5, 3, 3, 3]])

private theorem hs787 : b787.2.all (fun w => decide (numericShortKey w = b787.1)) = true := by decide +kernel

private theorem pass787 : (mixedCheck b787 || distinguishes numericPairs b787) = true := by
  rw [show mixedCheck b787 = true from (numericMixedCheck_eq b787).symm.trans (by decide +kernel : numericMixedCheck b787 = true), Bool.true_or]

def b788 : Bucket := ([1077, 227, 502], [[5, 5, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs788 : b788.2.all (fun w => decide (numericShortKey w = b788.1)) = true := by decide +kernel

private theorem pass788 : (mixedCheck b788 || distinguishes numericPairs b788) = true := by
  rw [show mixedCheck b788 = true from (numericMixedCheck_eq b788).symm.trans (by decide +kernel : numericMixedCheck b788 = true), Bool.true_or]

def b789 : Bucket := ([1079, 220, 504], [[8, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs789 : b789.2.all (fun w => decide (numericShortKey w = b789.1)) = true := by decide +kernel

private theorem pass789 : (mixedCheck b789 || distinguishes numericPairs b789) = true := by
  rw [show mixedCheck b789 = true from (numericMixedCheck_eq b789).symm.trans (by decide +kernel : numericMixedCheck b789 = true), Bool.true_or]

def b790 : Bucket := ([1079, 240, 544], [[8, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs790 : b790.2.all (fun w => decide (numericShortKey w = b790.1)) = true := by decide +kernel

private theorem pass790 : (mixedCheck b790 || distinguishes numericPairs b790) = true := by
  rw [show mixedCheck b790 = true from (numericMixedCheck_eq b790).symm.trans (by decide +kernel : numericMixedCheck b790 = true), Bool.true_or]

def b791 : Bucket := ([1079, 241, 555], [[10, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs791 : b791.2.all (fun w => decide (numericShortKey w = b791.1)) = true := by decide +kernel

private theorem pass791 : (mixedCheck b791 || distinguishes numericPairs b791) = true := by
  rw [show mixedCheck b791 = true from (numericMixedCheck_eq b791).symm.trans (by decide +kernel : numericMixedCheck b791 = true), Bool.true_or]

def b792 : Bucket := ([1080, 214, 503], [[7, 3, 3, 3, 3, 3, 3, 2, 2, 1]])

private theorem hs792 : b792.2.all (fun w => decide (numericShortKey w = b792.1)) = true := by decide +kernel

private theorem pass792 : (mixedCheck b792 || distinguishes numericPairs b792) = true := by
  rw [show mixedCheck b792 = true from (numericMixedCheck_eq b792).symm.trans (by decide +kernel : numericMixedCheck b792 = true), Bool.true_or]

def b793 : Bucket := ([1080, 225, 492], [[5, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs793 : b793.2.all (fun w => decide (numericShortKey w = b793.1)) = true := by decide +kernel

private theorem pass793 : (mixedCheck b793 || distinguishes numericPairs b793) = true := by
  rw [show mixedCheck b793 = true from (numericMixedCheck_eq b793).symm.trans (by decide +kernel : numericMixedCheck b793 = true), Bool.true_or]

def b794 : Bucket := ([1081, 231, 504], [[8, 8, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs794 : b794.2.all (fun w => decide (numericShortKey w = b794.1)) = true := by decide +kernel

private theorem pass794 : (mixedCheck b794 || distinguishes numericPairs b794) = true := by
  rw [show mixedCheck b794 = true from (numericMixedCheck_eq b794).symm.trans (by decide +kernel : numericMixedCheck b794 = true), Bool.true_or]

def b795 : Bucket := ([1083, 228, 524], [[6, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs795 : b795.2.all (fun w => decide (numericShortKey w = b795.1)) = true := by decide +kernel

private theorem pass795 : (mixedCheck b795 || distinguishes numericPairs b795) = true := by
  rw [show mixedCheck b795 = true from (numericMixedCheck_eq b795).symm.trans (by decide +kernel : numericMixedCheck b795 = true), Bool.true_or]

def b796 : Bucket := ([1084, 223, 500], [[6, 6, 6, 5, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs796 : b796.2.all (fun w => decide (numericShortKey w = b796.1)) = true := by decide +kernel

private theorem pass796 : (mixedCheck b796 || distinguishes numericPairs b796) = true := by
  rw [show mixedCheck b796 = true from (numericMixedCheck_eq b796).symm.trans (by decide +kernel : numericMixedCheck b796 = true), Bool.true_or]

def b797 : Bucket := ([1084, 225, 486], [[5, 4, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs797 : b797.2.all (fun w => decide (numericShortKey w = b797.1)) = true := by decide +kernel

private theorem pass797 : (mixedCheck b797 || distinguishes numericPairs b797) = true := by
  rw [show mixedCheck b797 = true from (numericMixedCheck_eq b797).symm.trans (by decide +kernel : numericMixedCheck b797 = true), Bool.true_or]

def b798 : Bucket := ([1084, 246, 555], [[11, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs798 : b798.2.all (fun w => decide (numericShortKey w = b798.1)) = true := by decide +kernel

private theorem pass798 : (mixedCheck b798 || distinguishes numericPairs b798) = true := by
  rw [show mixedCheck b798 = true from (numericMixedCheck_eq b798).symm.trans (by decide +kernel : numericMixedCheck b798 = true), Bool.true_or]

def b799 : Bucket := ([1085, 232, 488], [[6, 6, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs799 : b799.2.all (fun w => decide (numericShortKey w = b799.1)) = true := by decide +kernel

private theorem pass799 : (mixedCheck b799 || distinguishes numericPairs b799) = true := by
  rw [show mixedCheck b799 = true from (numericMixedCheck_eq b799).symm.trans (by decide +kernel : numericMixedCheck b799 = true), Bool.true_or]

def b800 : Bucket := ([1085, 246, 580], [[10, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs800 : b800.2.all (fun w => decide (numericShortKey w = b800.1)) = true := by decide +kernel

private theorem pass800 : (mixedCheck b800 || distinguishes numericPairs b800) = true := by
  rw [show mixedCheck b800 = true from (numericMixedCheck_eq b800).symm.trans (by decide +kernel : numericMixedCheck b800 = true), Bool.true_or]

def b801 : Bucket := ([1086, 217, 511], [[6, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs801 : b801.2.all (fun w => decide (numericShortKey w = b801.1)) = true := by decide +kernel

private theorem pass801 : (mixedCheck b801 || distinguishes numericPairs b801) = true := by
  rw [show mixedCheck b801 = true from (numericMixedCheck_eq b801).symm.trans (by decide +kernel : numericMixedCheck b801 = true), Bool.true_or]

def b802 : Bucket := ([1086, 222, 492], [[5, 5, 5, 5, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs802 : b802.2.all (fun w => decide (numericShortKey w = b802.1)) = true := by decide +kernel

private theorem pass802 : (mixedCheck b802 || distinguishes numericPairs b802) = true := by
  rw [show mixedCheck b802 = true from (numericMixedCheck_eq b802).symm.trans (by decide +kernel : numericMixedCheck b802 = true), Bool.true_or]

def b803 : Bucket := ([1087, 222, 522], [[6, 5, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs803 : b803.2.all (fun w => decide (numericShortKey w = b803.1)) = true := by decide +kernel

private theorem pass803 : (mixedCheck b803 || distinguishes numericPairs b803) = true := by
  rw [show mixedCheck b803 = true from (numericMixedCheck_eq b803).symm.trans (by decide +kernel : numericMixedCheck b803 = true), Bool.true_or]

def b804 : Bucket := ([1087, 232, 544], [[7, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs804 : b804.2.all (fun w => decide (numericShortKey w = b804.1)) = true := by decide +kernel

private theorem pass804 : (mixedCheck b804 || distinguishes numericPairs b804) = true := by
  rw [show mixedCheck b804 = true from (numericMixedCheck_eq b804).symm.trans (by decide +kernel : numericMixedCheck b804 = true), Bool.true_or]

def b805 : Bucket := ([1088, 201, 440], [[6, 6, 4, 4, 4, 4, 2]])

private theorem hs805 : b805.2.all (fun w => decide (numericShortKey w = b805.1)) = true := by decide +kernel

private theorem pass805 : (mixedCheck b805 || distinguishes numericPairs b805) = true := by
  rw [show mixedCheck b805 = true from (numericMixedCheck_eq b805).symm.trans (by decide +kernel : numericMixedCheck b805 = true), Bool.true_or]

def b806 : Bucket := ([1088, 215, 502], [[7, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs806 : b806.2.all (fun w => decide (numericShortKey w = b806.1)) = true := by decide +kernel

private theorem pass806 : (mixedCheck b806 || distinguishes numericPairs b806) = true := by
  rw [show mixedCheck b806 = true from (numericMixedCheck_eq b806).symm.trans (by decide +kernel : numericMixedCheck b806 = true), Bool.true_or]

def b807 : Bucket := ([1089, 201, 443], [[5, 5, 4, 3, 3, 3, 3, 3, 1]])

private theorem hs807 : b807.2.all (fun w => decide (numericShortKey w = b807.1)) = true := by decide +kernel

private theorem pass807 : (mixedCheck b807 || distinguishes numericPairs b807) = true := by
  rw [show mixedCheck b807 = true from (numericMixedCheck_eq b807).symm.trans (by decide +kernel : numericMixedCheck b807 = true), Bool.true_or]

def b808 : Bucket := ([1089, 234, 544], [[8, 8, 6, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs808 : b808.2.all (fun w => decide (numericShortKey w = b808.1)) = true := by decide +kernel

private theorem pass808 : (mixedCheck b808 || distinguishes numericPairs b808) = true := by
  rw [show mixedCheck b808 = true from (numericMixedCheck_eq b808).symm.trans (by decide +kernel : numericMixedCheck b808 = true), Bool.true_or]

def b809 : Bucket := ([1091, 223, 479], [[5, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs809 : b809.2.all (fun w => decide (numericShortKey w = b809.1)) = true := by decide +kernel

private theorem pass809 : (mixedCheck b809 || distinguishes numericPairs b809) = true := by
  rw [show mixedCheck b809 = true from (numericMixedCheck_eq b809).symm.trans (by decide +kernel : numericMixedCheck b809 = true), Bool.true_or]

def b810 : Bucket := ([1091, 242, 559], [[10, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs810 : b810.2.all (fun w => decide (numericShortKey w = b810.1)) = true := by decide +kernel

private theorem pass810 : (mixedCheck b810 || distinguishes numericPairs b810) = true := by
  rw [show mixedCheck b810 = true from (numericMixedCheck_eq b810).symm.trans (by decide +kernel : numericMixedCheck b810 = true), Bool.true_or]

def b811 : Bucket := ([1092, 202, 444], [[5, 4, 4, 4, 4, 4, 2, 1, 1, 1]])

private theorem hs811 : b811.2.all (fun w => decide (numericShortKey w = b811.1)) = true := by decide +kernel

private theorem pass811 : (mixedCheck b811 || distinguishes numericPairs b811) = true := by
  rw [show mixedCheck b811 = true from (numericMixedCheck_eq b811).symm.trans (by decide +kernel : numericMixedCheck b811 = true), Bool.true_or]

def b812 : Bucket := ([1092, 202, 452], [[5, 4, 3, 3, 3, 3, 3, 3, 1, 1, 1]])

private theorem hs812 : b812.2.all (fun w => decide (numericShortKey w = b812.1)) = true := by decide +kernel

private theorem pass812 : (mixedCheck b812 || distinguishes numericPairs b812) = true := by
  rw [show mixedCheck b812 = true from (numericMixedCheck_eq b812).symm.trans (by decide +kernel : numericMixedCheck b812 = true), Bool.true_or]

def b813 : Bucket := ([1092, 210, 468], [[5, 5, 3, 3, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs813 : b813.2.all (fun w => decide (numericShortKey w = b813.1)) = true := by decide +kernel

private theorem pass813 : (mixedCheck b813 || distinguishes numericPairs b813) = true := by
  rw [show mixedCheck b813 = true from (numericMixedCheck_eq b813).symm.trans (by decide +kernel : numericMixedCheck b813 = true), Bool.true_or]

def b814 : Bucket := ([1092, 219, 512], [[6, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs814 : b814.2.all (fun w => decide (numericShortKey w = b814.1)) = true := by decide +kernel

private theorem pass814 : (mixedCheck b814 || distinguishes numericPairs b814) = true := by
  rw [show mixedCheck b814 = true from (numericMixedCheck_eq b814).symm.trans (by decide +kernel : numericMixedCheck b814 = true), Bool.true_or]

def b815 : Bucket := ([1092, 223, 520], [[6, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs815 : b815.2.all (fun w => decide (numericShortKey w = b815.1)) = true := by decide +kernel

private theorem pass815 : (mixedCheck b815 || distinguishes numericPairs b815) = true := by
  rw [show mixedCheck b815 = true from (numericMixedCheck_eq b815).symm.trans (by decide +kernel : numericMixedCheck b815 = true), Bool.true_or]

def b816 : Bucket := ([1093, 222, 499], [[5, 5, 5, 4, 4, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs816 : b816.2.all (fun w => decide (numericShortKey w = b816.1)) = true := by decide +kernel

private theorem pass816 : (mixedCheck b816 || distinguishes numericPairs b816) = true := by
  rw [show mixedCheck b816 = true from (numericMixedCheck_eq b816).symm.trans (by decide +kernel : numericMixedCheck b816 = true), Bool.true_or]

def b817 : Bucket := ([1094, 202, 447], [[6, 4, 4, 4, 4, 3, 3, 2]])

private theorem hs817 : b817.2.all (fun w => decide (numericShortKey w = b817.1)) = true := by decide +kernel

private theorem pass817 : (mixedCheck b817 || distinguishes numericPairs b817) = true := by
  rw [show mixedCheck b817 = true from (numericMixedCheck_eq b817).symm.trans (by decide +kernel : numericMixedCheck b817 = true), Bool.true_or]

def b818 : Bucket := ([1094, 223, 493], [[5, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs818 : b818.2.all (fun w => decide (numericShortKey w = b818.1)) = true := by decide +kernel

private theorem pass818 : (mixedCheck b818 || distinguishes numericPairs b818) = true := by
  rw [show mixedCheck b818 = true from (numericMixedCheck_eq b818).symm.trans (by decide +kernel : numericMixedCheck b818 = true), Bool.true_or]

def b819 : Bucket := ([1096, 205, 454], [[5, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2]])

private theorem hs819 : b819.2.all (fun w => decide (numericShortKey w = b819.1)) = true := by decide +kernel

private theorem pass819 : (mixedCheck b819 || distinguishes numericPairs b819) = true := by
  rw [show mixedCheck b819 = true from (numericMixedCheck_eq b819).symm.trans (by decide +kernel : numericMixedCheck b819 = true), Bool.true_or]

def b820 : Bucket := ([1096, 245, 556], [[10, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs820 : b820.2.all (fun w => decide (numericShortKey w = b820.1)) = true := by decide +kernel

private theorem pass820 : (mixedCheck b820 || distinguishes numericPairs b820) = true := by
  rw [show mixedCheck b820 = true from (numericMixedCheck_eq b820).symm.trans (by decide +kernel : numericMixedCheck b820 = true), Bool.true_or]

def b821 : Bucket := ([1097, 244, 552], [[10, 8, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs821 : b821.2.all (fun w => decide (numericShortKey w = b821.1)) = true := by decide +kernel

private theorem pass821 : (mixedCheck b821 || distinguishes numericPairs b821) = true := by
  rw [show mixedCheck b821 = true from (numericMixedCheck_eq b821).symm.trans (by decide +kernel : numericMixedCheck b821 = true), Bool.true_or]

def b822 : Bucket := ([1098, 198, 431], [[6, 5, 5, 4, 4, 4, 2]])

private theorem hs822 : b822.2.all (fun w => decide (numericShortKey w = b822.1)) = true := by decide +kernel

private theorem pass822 : (mixedCheck b822 || distinguishes numericPairs b822) = true := by
  rw [show mixedCheck b822 = true from (numericMixedCheck_eq b822).symm.trans (by decide +kernel : numericMixedCheck b822 = true), Bool.true_or]

def b823 : Bucket := ([1098, 204, 446], [[6, 6, 4, 4, 4, 3, 3]])

private theorem hs823 : b823.2.all (fun w => decide (numericShortKey w = b823.1)) = true := by decide +kernel

private theorem pass823 : (mixedCheck b823 || distinguishes numericPairs b823) = true := by
  rw [show mixedCheck b823 = true from (numericMixedCheck_eq b823).symm.trans (by decide +kernel : numericMixedCheck b823 = true), Bool.true_or]

def b824 : Bucket := ([1099, 223, 530], [[6, 4, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs824 : b824.2.all (fun w => decide (numericShortKey w = b824.1)) = true := by decide +kernel

private theorem pass824 : (mixedCheck b824 || distinguishes numericPairs b824) = true := by
  rw [show mixedCheck b824 = true from (numericMixedCheck_eq b824).symm.trans (by decide +kernel : numericMixedCheck b824 = true), Bool.true_or]

def b825 : Bucket := ([1099, 225, 491], [[5, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs825 : b825.2.all (fun w => decide (numericShortKey w = b825.1)) = true := by decide +kernel

private theorem pass825 : (mixedCheck b825 || distinguishes numericPairs b825) = true := by
  rw [show mixedCheck b825 = true from (numericMixedCheck_eq b825).symm.trans (by decide +kernel : numericMixedCheck b825 = true), Bool.true_or]

def b826 : Bucket := ([1099, 230, 544], [[6, 6, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs826 : b826.2.all (fun w => decide (numericShortKey w = b826.1)) = true := by decide +kernel

private theorem pass826 : (mixedCheck b826 || distinguishes numericPairs b826) = true := by
  rw [show mixedCheck b826 = true from (numericMixedCheck_eq b826).symm.trans (by decide +kernel : numericMixedCheck b826 = true), Bool.true_or]

def b827 : Bucket := ([1099, 236, 535], [[9, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs827 : b827.2.all (fun w => decide (numericShortKey w = b827.1)) = true := by decide +kernel

private theorem pass827 : (mixedCheck b827 || distinguishes numericPairs b827) = true := by
  rw [show mixedCheck b827 = true from (numericMixedCheck_eq b827).symm.trans (by decide +kernel : numericMixedCheck b827 = true), Bool.true_or]

def b828 : Bucket := ([1101, 210, 472], [[5, 5, 3, 3, 3, 3, 2, 2, 2, 2]])

private theorem hs828 : b828.2.all (fun w => decide (numericShortKey w = b828.1)) = true := by decide +kernel

private theorem pass828 : (mixedCheck b828 || distinguishes numericPairs b828) = true := by
  rw [show mixedCheck b828 = true from (numericMixedCheck_eq b828).symm.trans (by decide +kernel : numericMixedCheck b828 = true), Bool.true_or]

def b829 : Bucket := ([1101, 231, 559], [[8, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs829 : b829.2.all (fun w => decide (numericShortKey w = b829.1)) = true := by decide +kernel

private theorem pass829 : (mixedCheck b829 || distinguishes numericPairs b829) = true := by
  rw [show mixedCheck b829 = true from (numericMixedCheck_eq b829).symm.trans (by decide +kernel : numericMixedCheck b829 = true), Bool.true_or]

def b830 : Bucket := ([1103, 230, 538], [[7, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs830 : b830.2.all (fun w => decide (numericShortKey w = b830.1)) = true := by decide +kernel

private theorem pass830 : (mixedCheck b830 || distinguishes numericPairs b830) = true := by
  rw [show mixedCheck b830 = true from (numericMixedCheck_eq b830).symm.trans (by decide +kernel : numericMixedCheck b830 = true), Bool.true_or]

def b831 : Bucket := ([1103, 239, 547], [[8, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs831 : b831.2.all (fun w => decide (numericShortKey w = b831.1)) = true := by decide +kernel

private theorem pass831 : (mixedCheck b831 || distinguishes numericPairs b831) = true := by
  rw [show mixedCheck b831 = true from (numericMixedCheck_eq b831).symm.trans (by decide +kernel : numericMixedCheck b831 = true), Bool.true_or]

def chunk12 : List Bucket := [b768, b769, b770, b771, b772, b773, b774, b775, b776, b777, b778, b779, b780, b781, b782, b783, b784, b785, b786, b787, b788, b789, b790, b791, b792, b793, b794, b795, b796, b797, b798, b799, b800, b801, b802, b803, b804, b805, b806, b807, b808, b809, b810, b811, b812, b813, b814, b815, b816, b817, b818, b819, b820, b821, b822, b823, b824, b825, b826, b827, b828, b829, b830, b831]

theorem chunk12_checks : chunk12.all (fun g => mixedCheck g || distinguishes numericPairs g) = true := by
  simp only [chunk12, List.all_cons, List.all_nil, Bool.true_and, pass768, pass769, pass770, pass771, pass772, pass773, pass774, pass775, pass776, pass777, pass778, pass779, pass780, pass781, pass782, pass783, pass784, pass785, pass786, pass787, pass788, pass789, pass790, pass791, pass792, pass793, pass794, pass795, pass796, pass797, pass798, pass799, pass800, pass801, pass802, pass803, pass804, pass805, pass806, pass807, pass808, pass809, pass810, pass811, pass812, pass813, pass814, pass815, pass816, pass817, pass818, pass819, pass820, pass821, pass822, pass823, pass824, pass825, pass826, pass827, pass828, pass829, pass830, pass831]

theorem chunk12_keys : chunk12.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk12, List.all_cons, List.all_nil, Bool.true_and, hs768, hs769, hs770, hs771, hs772, hs773, hs774, hs775, hs776, hs777, hs778, hs779, hs780, hs781, hs782, hs783, hs784, hs785, hs786, hs787, hs788, hs789, hs790, hs791, hs792, hs793, hs794, hs795, hs796, hs797, hs798, hs799, hs800, hs801, hs802, hs803, hs804, hs805, hs806, hs807, hs808, hs809, hs810, hs811, hs812, hs813, hs814, hs815, hs816, hs817, hs818, hs819, hs820, hs821, hs822, hs823, hs824, hs825, hs826, hs827, hs828, hs829, hs830, hs831]

end AllDiagrams.NumericCompact30
