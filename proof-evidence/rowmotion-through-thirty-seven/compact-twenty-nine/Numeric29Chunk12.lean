import SingletonReturn

namespace AllDiagrams.NumericCompact29

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b768 : Bucket := ([1011, 198, 433], [[5, 5, 3, 3, 3, 2, 2, 2, 2, 2]])

private theorem hs768 : b768.2.all (fun w => decide (numericShortKey w = b768.1)) = true := by decide +kernel

private theorem baseline768 : (mixedCheck b768 || distinguishes numericPairs b768) = true := by
  rw [show mixedCheck b768 = true from (numericMixedCheck_eq b768).symm.trans (by decide +kernel : numericMixedCheck b768 = true), Bool.true_or]

private theorem pass768 : (mixedCheck b768 || distinguishes numericPairs b768 || distinguishes (singletonReturnKey 10) b768) = true := by
  rw [baseline768, Bool.true_or]

def b769 : Bucket := ([1012, 210, 481], [[6, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs769 : b769.2.all (fun w => decide (numericShortKey w = b769.1)) = true := by decide +kernel

private theorem baseline769 : (mixedCheck b769 || distinguishes numericPairs b769) = true := by
  rw [show mixedCheck b769 = true from (numericMixedCheck_eq b769).symm.trans (by decide +kernel : numericMixedCheck b769 = true), Bool.true_or]

private theorem pass769 : (mixedCheck b769 || distinguishes numericPairs b769 || distinguishes (singletonReturnKey 10) b769) = true := by
  rw [baseline769, Bool.true_or]

def b770 : Bucket := ([1014, 187, 410], [[6, 4, 3, 3, 3, 3, 3, 3, 1]])

private theorem hs770 : b770.2.all (fun w => decide (numericShortKey w = b770.1)) = true := by decide +kernel

private theorem baseline770 : (mixedCheck b770 || distinguishes numericPairs b770) = true := by
  rw [show mixedCheck b770 = true from (numericMixedCheck_eq b770).symm.trans (by decide +kernel : numericMixedCheck b770 = true), Bool.true_or]

private theorem pass770 : (mixedCheck b770 || distinguishes numericPairs b770 || distinguishes (singletonReturnKey 10) b770) = true := by
  rw [baseline770, Bool.true_or]

def b771 : Bucket := ([1014, 199, 444], [[5, 4, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs771 : b771.2.all (fun w => decide (numericShortKey w = b771.1)) = true := by decide +kernel

private theorem baseline771 : (mixedCheck b771 || distinguishes numericPairs b771) = true := by
  rw [show mixedCheck b771 = true from (numericMixedCheck_eq b771).symm.trans (by decide +kernel : numericMixedCheck b771 = true), Bool.true_or]

private theorem pass771 : (mixedCheck b771 || distinguishes numericPairs b771 || distinguishes (singletonReturnKey 10) b771) = true := by
  rw [baseline771, Bool.true_or]

def b772 : Bucket := ([1014, 228, 518], [[10, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs772 : b772.2.all (fun w => decide (numericShortKey w = b772.1)) = true := by decide +kernel

private theorem baseline772 : (mixedCheck b772 || distinguishes numericPairs b772) = true := by
  rw [show mixedCheck b772 = true from (numericMixedCheck_eq b772).symm.trans (by decide +kernel : numericMixedCheck b772 = true), Bool.true_or]

private theorem pass772 : (mixedCheck b772 || distinguishes numericPairs b772 || distinguishes (singletonReturnKey 10) b772) = true := by
  rw [baseline772, Bool.true_or]

def b773 : Bucket := ([1015, 210, 445], [[5, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs773 : b773.2.all (fun w => decide (numericShortKey w = b773.1)) = true := by decide +kernel

private theorem baseline773 : (mixedCheck b773 || distinguishes numericPairs b773) = true := by
  rw [show mixedCheck b773 = true from (numericMixedCheck_eq b773).symm.trans (by decide +kernel : numericMixedCheck b773 = true), Bool.true_or]

private theorem pass773 : (mixedCheck b773 || distinguishes numericPairs b773 || distinguishes (singletonReturnKey 10) b773) = true := by
  rw [baseline773, Bool.true_or]

def b774 : Bucket := ([1015, 211, 489], [[6, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs774 : b774.2.all (fun w => decide (numericShortKey w = b774.1)) = true := by decide +kernel

private theorem baseline774 : (mixedCheck b774 || distinguishes numericPairs b774) = true := by
  rw [show mixedCheck b774 = true from (numericMixedCheck_eq b774).symm.trans (by decide +kernel : numericMixedCheck b774 = true), Bool.true_or]

private theorem pass774 : (mixedCheck b774 || distinguishes numericPairs b774 || distinguishes (singletonReturnKey 10) b774) = true := by
  rw [baseline774, Bool.true_or]

def b775 : Bucket := ([1016, 201, 425], [[7, 7, 3, 3, 3, 3, 3], [7, 7, 7, 2, 2, 2, 2]])

private theorem hs775 : b775.2.all (fun w => decide (numericShortKey w = b775.1)) = true := by decide +kernel

private theorem baseline775 : (mixedCheck b775 || distinguishes numericPairs b775) = true := by
  rw [show mixedCheck b775 = true from (numericMixedCheck_eq b775).symm.trans (by decide +kernel : numericMixedCheck b775 = true), Bool.true_or]

private theorem pass775 : (mixedCheck b775 || distinguishes numericPairs b775 || distinguishes (singletonReturnKey 10) b775) = true := by
  rw [baseline775, Bool.true_or]

def b776 : Bucket := ([1016, 202, 466], [[6, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs776 : b776.2.all (fun w => decide (numericShortKey w = b776.1)) = true := by decide +kernel

private theorem baseline776 : (mixedCheck b776 || distinguishes numericPairs b776) = true := by
  rw [show mixedCheck b776 = true from (numericMixedCheck_eq b776).symm.trans (by decide +kernel : numericMixedCheck b776 = true), Bool.true_or]

private theorem pass776 : (mixedCheck b776 || distinguishes numericPairs b776 || distinguishes (singletonReturnKey 10) b776) = true := by
  rw [baseline776, Bool.true_or]

def b777 : Bucket := ([1016, 210, 457], [[5, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs777 : b777.2.all (fun w => decide (numericShortKey w = b777.1)) = true := by decide +kernel

private theorem baseline777 : (mixedCheck b777 || distinguishes numericPairs b777) = true := by
  rw [show mixedCheck b777 = true from (numericMixedCheck_eq b777).symm.trans (by decide +kernel : numericMixedCheck b777 = true), Bool.true_or]

private theorem pass777 : (mixedCheck b777 || distinguishes numericPairs b777 || distinguishes (singletonReturnKey 10) b777) = true := by
  rw [baseline777, Bool.true_or]

def b778 : Bucket := ([1016, 211, 453], [[5, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs778 : b778.2.all (fun w => decide (numericShortKey w = b778.1)) = true := by decide +kernel

private theorem baseline778 : (mixedCheck b778 || distinguishes numericPairs b778) = true := by
  rw [show mixedCheck b778 = true from (numericMixedCheck_eq b778).symm.trans (by decide +kernel : numericMixedCheck b778 = true), Bool.true_or]

private theorem pass778 : (mixedCheck b778 || distinguishes numericPairs b778 || distinguishes (singletonReturnKey 10) b778) = true := by
  rw [baseline778, Bool.true_or]

def b779 : Bucket := ([1016, 230, 514], [[10, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs779 : b779.2.all (fun w => decide (numericShortKey w = b779.1)) = true := by decide +kernel

private theorem baseline779 : (mixedCheck b779 || distinguishes numericPairs b779) = true := by
  rw [show mixedCheck b779 = true from (numericMixedCheck_eq b779).symm.trans (by decide +kernel : numericMixedCheck b779 = true), Bool.true_or]

private theorem pass779 : (mixedCheck b779 || distinguishes numericPairs b779 || distinguishes (singletonReturnKey 10) b779) = true := by
  rw [baseline779, Bool.true_or]

def b780 : Bucket := ([1018, 213, 481], [[9, 3, 3, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs780 : b780.2.all (fun w => decide (numericShortKey w = b780.1)) = true := by decide +kernel

private theorem baseline780 : (mixedCheck b780 || distinguishes numericPairs b780) = true := by
  rw [show mixedCheck b780 = true from (numericMixedCheck_eq b780).symm.trans (by decide +kernel : numericMixedCheck b780 = true), Bool.true_or]

private theorem pass780 : (mixedCheck b780 || distinguishes numericPairs b780 || distinguishes (singletonReturnKey 10) b780) = true := by
  rw [baseline780, Bool.true_or]

def b781 : Bucket := ([1018, 220, 518], [[8, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs781 : b781.2.all (fun w => decide (numericShortKey w = b781.1)) = true := by decide +kernel

private theorem baseline781 : (mixedCheck b781 || distinguishes numericPairs b781) = true := by
  rw [show mixedCheck b781 = true from (numericMixedCheck_eq b781).symm.trans (by decide +kernel : numericMixedCheck b781 = true), Bool.true_or]

private theorem pass781 : (mixedCheck b781 || distinguishes numericPairs b781 || distinguishes (singletonReturnKey 10) b781) = true := by
  rw [baseline781, Bool.true_or]

def b782 : Bucket := ([1019, 198, 431], [[6, 6, 3, 3, 3, 3, 3, 2]])

private theorem hs782 : b782.2.all (fun w => decide (numericShortKey w = b782.1)) = true := by decide +kernel

private theorem baseline782 : (mixedCheck b782 || distinguishes numericPairs b782) = true := by
  rw [show mixedCheck b782 = true from (numericMixedCheck_eq b782).symm.trans (by decide +kernel : numericMixedCheck b782 = true), Bool.true_or]

private theorem pass782 : (mixedCheck b782 || distinguishes numericPairs b782 || distinguishes (singletonReturnKey 10) b782) = true := by
  rw [baseline782, Bool.true_or]

def b783 : Bucket := ([1021, 207, 481], [[6, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs783 : b783.2.all (fun w => decide (numericShortKey w = b783.1)) = true := by decide +kernel

private theorem baseline783 : (mixedCheck b783 || distinguishes numericPairs b783) = true := by
  rw [show mixedCheck b783 = true from (numericMixedCheck_eq b783).symm.trans (by decide +kernel : numericMixedCheck b783 = true), Bool.true_or]

private theorem pass783 : (mixedCheck b783 || distinguishes numericPairs b783 || distinguishes (singletonReturnKey 10) b783) = true := by
  rw [baseline783, Bool.true_or]

def b784 : Bucket := ([1022, 192, 425], [[7, 6, 6, 6, 1, 1, 1, 1]])

private theorem hs784 : b784.2.all (fun w => decide (numericShortKey w = b784.1)) = true := by decide +kernel

private theorem baseline784 : (mixedCheck b784 || distinguishes numericPairs b784) = true := by
  rw [show mixedCheck b784 = true from (numericMixedCheck_eq b784).symm.trans (by decide +kernel : numericMixedCheck b784 = true), Bool.true_or]

private theorem pass784 : (mixedCheck b784 || distinguishes numericPairs b784 || distinguishes (singletonReturnKey 10) b784) = true := by
  rw [baseline784, Bool.true_or]

def b785 : Bucket := ([1022, 211, 454], [[6, 5, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs785 : b785.2.all (fun w => decide (numericShortKey w = b785.1)) = true := by decide +kernel

private theorem baseline785 : (mixedCheck b785 || distinguishes numericPairs b785) = true := by
  rw [show mixedCheck b785 = true from (numericMixedCheck_eq b785).symm.trans (by decide +kernel : numericMixedCheck b785 = true), Bool.true_or]

private theorem pass785 : (mixedCheck b785 || distinguishes numericPairs b785 || distinguishes (singletonReturnKey 10) b785) = true := by
  rw [baseline785, Bool.true_or]

def b786 : Bucket := ([1022, 222, 500], [[8, 6, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs786 : b786.2.all (fun w => decide (numericShortKey w = b786.1)) = true := by decide +kernel

private theorem baseline786 : (mixedCheck b786 || distinguishes numericPairs b786) = true := by
  rw [show mixedCheck b786 = true from (numericMixedCheck_eq b786).symm.trans (by decide +kernel : numericMixedCheck b786 = true), Bool.true_or]

private theorem pass786 : (mixedCheck b786 || distinguishes numericPairs b786 || distinguishes (singletonReturnKey 10) b786) = true := by
  rw [baseline786, Bool.true_or]

def b787 : Bucket := ([1023, 195, 414], [[6, 6, 5, 3, 3, 3, 3]])

private theorem hs787 : b787.2.all (fun w => decide (numericShortKey w = b787.1)) = true := by decide +kernel

private theorem baseline787 : (mixedCheck b787 || distinguishes numericPairs b787) = true := by
  rw [show mixedCheck b787 = true from (numericMixedCheck_eq b787).symm.trans (by decide +kernel : numericMixedCheck b787 = true), Bool.true_or]

private theorem pass787 : (mixedCheck b787 || distinguishes numericPairs b787 || distinguishes (singletonReturnKey 10) b787) = true := by
  rw [baseline787, Bool.true_or]

def b788 : Bucket := ([1023, 219, 519], [[8, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs788 : b788.2.all (fun w => decide (numericShortKey w = b788.1)) = true := by decide +kernel

private theorem baseline788 : (mixedCheck b788 || distinguishes numericPairs b788) = true := by
  rw [show mixedCheck b788 = true from (numericMixedCheck_eq b788).symm.trans (by decide +kernel : numericMixedCheck b788 = true), Bool.true_or]

private theorem pass788 : (mixedCheck b788 || distinguishes numericPairs b788 || distinguishes (singletonReturnKey 10) b788) = true := by
  rw [baseline788, Bool.true_or]

def b789 : Bucket := ([1024, 199, 435], [[5, 4, 4, 4, 4, 3, 1, 1, 1, 1, 1]])

private theorem hs789 : b789.2.all (fun w => decide (numericShortKey w = b789.1)) = true := by decide +kernel

private theorem baseline789 : (mixedCheck b789 || distinguishes numericPairs b789) = true := by
  rw [show mixedCheck b789 = true from (numericMixedCheck_eq b789).symm.trans (by decide +kernel : numericMixedCheck b789 = true), Bool.true_or]

private theorem pass789 : (mixedCheck b789 || distinguishes numericPairs b789 || distinguishes (singletonReturnKey 10) b789) = true := by
  rw [baseline789, Bool.true_or]

def b790 : Bucket := ([1024, 218, 506], [[6, 6, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs790 : b790.2.all (fun w => decide (numericShortKey w = b790.1)) = true := by decide +kernel

private theorem baseline790 : (mixedCheck b790 || distinguishes numericPairs b790) = true := by
  rw [show mixedCheck b790 = true from (numericMixedCheck_eq b790).symm.trans (by decide +kernel : numericMixedCheck b790 = true), Bool.true_or]

private theorem pass790 : (mixedCheck b790 || distinguishes numericPairs b790 || distinguishes (singletonReturnKey 10) b790) = true := by
  rw [baseline790, Bool.true_or]

def b791 : Bucket := ([1025, 231, 547], [[10, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs791 : b791.2.all (fun w => decide (numericShortKey w = b791.1)) = true := by decide +kernel

private theorem baseline791 : (mixedCheck b791 || distinguishes numericPairs b791) = true := by
  rw [show mixedCheck b791 = true from (numericMixedCheck_eq b791).symm.trans (by decide +kernel : numericMixedCheck b791 = true), Bool.true_or]

private theorem pass791 : (mixedCheck b791 || distinguishes numericPairs b791 || distinguishes (singletonReturnKey 10) b791) = true := by
  rw [baseline791, Bool.true_or]

def b792 : Bucket := ([1026, 196, 428], [[5, 5, 5, 3, 3, 3, 3, 1, 1]])

private theorem hs792 : b792.2.all (fun w => decide (numericShortKey w = b792.1)) = true := by decide +kernel

private theorem baseline792 : (mixedCheck b792 || distinguishes numericPairs b792) = true := by
  rw [show mixedCheck b792 = true from (numericMixedCheck_eq b792).symm.trans (by decide +kernel : numericMixedCheck b792 = true), Bool.true_or]

private theorem pass792 : (mixedCheck b792 || distinguishes numericPairs b792 || distinguishes (singletonReturnKey 10) b792) = true := by
  rw [baseline792, Bool.true_or]

def b793 : Bucket := ([1026, 212, 484], [[6, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs793 : b793.2.all (fun w => decide (numericShortKey w = b793.1)) = true := by decide +kernel

private theorem baseline793 : (mixedCheck b793 || distinguishes numericPairs b793) = true := by
  rw [show mixedCheck b793 = true from (numericMixedCheck_eq b793).symm.trans (by decide +kernel : numericMixedCheck b793 = true), Bool.true_or]

private theorem pass793 : (mixedCheck b793 || distinguishes numericPairs b793 || distinguishes (singletonReturnKey 10) b793) = true := by
  rw [baseline793, Bool.true_or]

def b794 : Bucket := ([1027, 217, 500], [[7, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs794 : b794.2.all (fun w => decide (numericShortKey w = b794.1)) = true := by decide +kernel

private theorem baseline794 : (mixedCheck b794 || distinguishes numericPairs b794) = true := by
  rw [show mixedCheck b794 = true from (numericMixedCheck_eq b794).symm.trans (by decide +kernel : numericMixedCheck b794 = true), Bool.true_or]

private theorem pass794 : (mixedCheck b794 || distinguishes numericPairs b794 || distinguishes (singletonReturnKey 10) b794) = true := by
  rw [baseline794, Bool.true_or]

def b795 : Bucket := ([1027, 223, 499], [[9, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs795 : b795.2.all (fun w => decide (numericShortKey w = b795.1)) = true := by decide +kernel

private theorem baseline795 : (mixedCheck b795 || distinguishes numericPairs b795) = true := by
  rw [show mixedCheck b795 = true from (numericMixedCheck_eq b795).symm.trans (by decide +kernel : numericMixedCheck b795 = true), Bool.true_or]

private theorem pass795 : (mixedCheck b795 || distinguishes numericPairs b795 || distinguishes (singletonReturnKey 10) b795) = true := by
  rw [baseline795, Bool.true_or]

def b796 : Bucket := ([1027, 225, 508], [[8, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs796 : b796.2.all (fun w => decide (numericShortKey w = b796.1)) = true := by decide +kernel

private theorem baseline796 : (mixedCheck b796 || distinguishes numericPairs b796) = true := by
  rw [show mixedCheck b796 = true from (numericMixedCheck_eq b796).symm.trans (by decide +kernel : numericMixedCheck b796 = true), Bool.true_or]

private theorem pass796 : (mixedCheck b796 || distinguishes numericPairs b796 || distinguishes (singletonReturnKey 10) b796) = true := by
  rw [baseline796, Bool.true_or]

def b797 : Bucket := ([1028, 226, 497], [[8, 7, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs797 : b797.2.all (fun w => decide (numericShortKey w = b797.1)) = true := by decide +kernel

private theorem baseline797 : (mixedCheck b797 || distinguishes numericPairs b797) = true := by
  rw [show mixedCheck b797 = true from (numericMixedCheck_eq b797).symm.trans (by decide +kernel : numericMixedCheck b797 = true), Bool.true_or]

private theorem pass797 : (mixedCheck b797 || distinguishes numericPairs b797 || distinguishes (singletonReturnKey 10) b797) = true := by
  rw [baseline797, Bool.true_or]

def b798 : Bucket := ([1028, 230, 518], [[10, 7, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs798 : b798.2.all (fun w => decide (numericShortKey w = b798.1)) = true := by decide +kernel

private theorem baseline798 : (mixedCheck b798 || distinguishes numericPairs b798) = true := by
  rw [show mixedCheck b798 = true from (numericMixedCheck_eq b798).symm.trans (by decide +kernel : numericMixedCheck b798 = true), Bool.true_or]

private theorem pass798 : (mixedCheck b798 || distinguishes numericPairs b798 || distinguishes (singletonReturnKey 10) b798) = true := by
  rw [baseline798, Bool.true_or]

def b799 : Bucket := ([1029, 225, 489], [[8, 8, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs799 : b799.2.all (fun w => decide (numericShortKey w = b799.1)) = true := by decide +kernel

private theorem baseline799 : (mixedCheck b799 || distinguishes numericPairs b799) = true := by
  rw [show mixedCheck b799 = true from (numericMixedCheck_eq b799).symm.trans (by decide +kernel : numericMixedCheck b799 = true), Bool.true_or]

private theorem pass799 : (mixedCheck b799 || distinguishes numericPairs b799 || distinguishes (singletonReturnKey 10) b799) = true := by
  rw [baseline799, Bool.true_or]

def b800 : Bucket := ([1029, 231, 528], [[11, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs800 : b800.2.all (fun w => decide (numericShortKey w = b800.1)) = true := by decide +kernel

private theorem baseline800 : (mixedCheck b800 || distinguishes numericPairs b800) = true := by
  rw [show mixedCheck b800 = true from (numericMixedCheck_eq b800).symm.trans (by decide +kernel : numericMixedCheck b800 = true), Bool.true_or]

private theorem pass800 : (mixedCheck b800 || distinguishes numericPairs b800 || distinguishes (singletonReturnKey 10) b800) = true := by
  rw [baseline800, Bool.true_or]

def b801 : Bucket := ([1030, 208, 484], [[7, 4, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs801 : b801.2.all (fun w => decide (numericShortKey w = b801.1)) = true := by decide +kernel

private theorem baseline801 : (mixedCheck b801 || distinguishes numericPairs b801) = true := by
  rw [show mixedCheck b801 = true from (numericMixedCheck_eq b801).symm.trans (by decide +kernel : numericMixedCheck b801 = true), Bool.true_or]

private theorem pass801 : (mixedCheck b801 || distinguishes numericPairs b801 || distinguishes (singletonReturnKey 10) b801) = true := by
  rw [baseline801, Bool.true_or]

def b802 : Bucket := ([1030, 220, 510], [[6, 6, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs802 : b802.2.all (fun w => decide (numericShortKey w = b802.1)) = true := by decide +kernel

private theorem baseline802 : (mixedCheck b802 || distinguishes numericPairs b802) = true := by
  rw [show mixedCheck b802 = true from (numericMixedCheck_eq b802).symm.trans (by decide +kernel : numericMixedCheck b802 = true), Bool.true_or]

private theorem pass802 : (mixedCheck b802 || distinguishes numericPairs b802 || distinguishes (singletonReturnKey 10) b802) = true := by
  rw [baseline802, Bool.true_or]

def b803 : Bucket := ([1030, 225, 499], [[8, 6, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs803 : b803.2.all (fun w => decide (numericShortKey w = b803.1)) = true := by decide +kernel

private theorem baseline803 : (mixedCheck b803 || distinguishes numericPairs b803) = true := by
  rw [show mixedCheck b803 = true from (numericMixedCheck_eq b803).symm.trans (by decide +kernel : numericMixedCheck b803 = true), Bool.true_or]

private theorem pass803 : (mixedCheck b803 || distinguishes numericPairs b803 || distinguishes (singletonReturnKey 10) b803) = true := by
  rw [baseline803, Bool.true_or]

def b804 : Bucket := ([1031, 190, 407], [[6, 5, 5, 5, 4, 2, 2]])

private theorem hs804 : b804.2.all (fun w => decide (numericShortKey w = b804.1)) = true := by decide +kernel

private theorem baseline804 : (mixedCheck b804 || distinguishes numericPairs b804) = true := by
  rw [show mixedCheck b804 = true from (numericMixedCheck_eq b804).symm.trans (by decide +kernel : numericMixedCheck b804 = true), Bool.true_or]

private theorem pass804 : (mixedCheck b804 || distinguishes numericPairs b804 || distinguishes (singletonReturnKey 10) b804) = true := by
  rw [baseline804, Bool.true_or]

def b805 : Bucket := ([1031, 212, 470], [[5, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs805 : b805.2.all (fun w => decide (numericShortKey w = b805.1)) = true := by decide +kernel

private theorem baseline805 : (mixedCheck b805 || distinguishes numericPairs b805) = true := by
  rw [show mixedCheck b805 = true from (numericMixedCheck_eq b805).symm.trans (by decide +kernel : numericMixedCheck b805 = true), Bool.true_or]

private theorem pass805 : (mixedCheck b805 || distinguishes numericPairs b805 || distinguishes (singletonReturnKey 10) b805) = true := by
  rw [baseline805, Bool.true_or]

def b806 : Bucket := ([1031, 212, 495], [[6, 5, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs806 : b806.2.all (fun w => decide (numericShortKey w = b806.1)) = true := by decide +kernel

private theorem baseline806 : (mixedCheck b806 || distinguishes numericPairs b806) = true := by
  rw [show mixedCheck b806 = true from (numericMixedCheck_eq b806).symm.trans (by decide +kernel : numericMixedCheck b806 = true), Bool.true_or]

private theorem pass806 : (mixedCheck b806 || distinguishes numericPairs b806 || distinguishes (singletonReturnKey 10) b806) = true := by
  rw [baseline806, Bool.true_or]

def b807 : Bucket := ([1031, 213, 488], [[6, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs807 : b807.2.all (fun w => decide (numericShortKey w = b807.1)) = true := by decide +kernel

private theorem baseline807 : (mixedCheck b807 || distinguishes numericPairs b807) = true := by
  rw [show mixedCheck b807 = true from (numericMixedCheck_eq b807).symm.trans (by decide +kernel : numericMixedCheck b807 = true), Bool.true_or]

private theorem pass807 : (mixedCheck b807 || distinguishes numericPairs b807 || distinguishes (singletonReturnKey 10) b807) = true := by
  rw [baseline807, Bool.true_or]

def b808 : Bucket := ([1031, 233, 528], [[12, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs808 : b808.2.all (fun w => decide (numericShortKey w = b808.1)) = true := by decide +kernel

private theorem baseline808 : (mixedCheck b808 || distinguishes numericPairs b808) = true := by
  rw [show mixedCheck b808 = true from (numericMixedCheck_eq b808).symm.trans (by decide +kernel : numericMixedCheck b808 = true), Bool.true_or]

private theorem pass808 : (mixedCheck b808 || distinguishes numericPairs b808 || distinguishes (singletonReturnKey 10) b808) = true := by
  rw [baseline808, Bool.true_or]

def b809 : Bucket := ([1032, 211, 491], [[9, 3, 3, 3, 3, 3, 3, 1, 1], [9, 7, 7, 1, 1, 1, 1, 1, 1]])

private theorem hs809 : b809.2.all (fun w => decide (numericShortKey w = b809.1)) = true := by decide +kernel

private theorem baseline809 : (mixedCheck b809 || distinguishes numericPairs b809) = true := by
  rw [show mixedCheck b809 = true from (numericMixedCheck_eq b809).symm.trans (by decide +kernel : numericMixedCheck b809 = true), Bool.true_or]

private theorem pass809 : (mixedCheck b809 || distinguishes numericPairs b809 || distinguishes (singletonReturnKey 10) b809) = true := by
  rw [baseline809, Bool.true_or]

def b810 : Bucket := ([1034, 220, 504], [[8, 7, 6, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs810 : b810.2.all (fun w => decide (numericShortKey w = b810.1)) = true := by decide +kernel

private theorem baseline810 : (mixedCheck b810 || distinguishes numericPairs b810) = true := by
  rw [show mixedCheck b810 = true from (numericMixedCheck_eq b810).symm.trans (by decide +kernel : numericMixedCheck b810 = true), Bool.true_or]

private theorem pass810 : (mixedCheck b810 || distinguishes numericPairs b810 || distinguishes (singletonReturnKey 10) b810) = true := by
  rw [baseline810, Bool.true_or]

def b811 : Bucket := ([1034, 232, 530], [[11, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs811 : b811.2.all (fun w => decide (numericShortKey w = b811.1)) = true := by decide +kernel

private theorem baseline811 : (mixedCheck b811 || distinguishes numericPairs b811) = true := by
  rw [show mixedCheck b811 = true from (numericMixedCheck_eq b811).symm.trans (by decide +kernel : numericMixedCheck b811 = true), Bool.true_or]

private theorem pass811 : (mixedCheck b811 || distinguishes numericPairs b811 || distinguishes (singletonReturnKey 10) b811) = true := by
  rw [baseline811, Bool.true_or]

def b812 : Bucket := ([1035, 205, 480], [[7, 3, 3, 3, 3, 3, 2, 2, 2, 1]])

private theorem hs812 : b812.2.all (fun w => decide (numericShortKey w = b812.1)) = true := by decide +kernel

private theorem baseline812 : (mixedCheck b812 || distinguishes numericPairs b812) = true := by
  rw [show mixedCheck b812 = true from (numericMixedCheck_eq b812).symm.trans (by decide +kernel : numericMixedCheck b812 = true), Bool.true_or]

private theorem pass812 : (mixedCheck b812 || distinguishes numericPairs b812 || distinguishes (singletonReturnKey 10) b812) = true := by
  rw [baseline812, Bool.true_or]

def b813 : Bucket := ([1035, 222, 511], [[8, 8, 5, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs813 : b813.2.all (fun w => decide (numericShortKey w = b813.1)) = true := by decide +kernel

private theorem baseline813 : (mixedCheck b813 || distinguishes numericPairs b813) = true := by
  rw [show mixedCheck b813 = true from (numericMixedCheck_eq b813).symm.trans (by decide +kernel : numericMixedCheck b813 = true), Bool.true_or]

private theorem pass813 : (mixedCheck b813 || distinguishes numericPairs b813 || distinguishes (singletonReturnKey 10) b813) = true := by
  rw [baseline813, Bool.true_or]

def b814 : Bucket := ([1036, 184, 404], [[7, 5, 5, 5, 5, 1, 1]])

private theorem hs814 : b814.2.all (fun w => decide (numericShortKey w = b814.1)) = true := by decide +kernel

private theorem baseline814 : (mixedCheck b814 || distinguishes numericPairs b814) = true := by
  rw [show mixedCheck b814 = true from (numericMixedCheck_eq b814).symm.trans (by decide +kernel : numericMixedCheck b814 = true), Bool.true_or]

private theorem pass814 : (mixedCheck b814 || distinguishes numericPairs b814 || distinguishes (singletonReturnKey 10) b814) = true := by
  rw [baseline814, Bool.true_or]

def b815 : Bucket := ([1036, 210, 490], [[6, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs815 : b815.2.all (fun w => decide (numericShortKey w = b815.1)) = true := by decide +kernel

private theorem baseline815 : (mixedCheck b815 || distinguishes numericPairs b815) = true := by
  rw [show mixedCheck b815 = true from (numericMixedCheck_eq b815).symm.trans (by decide +kernel : numericMixedCheck b815 = true), Bool.true_or]

private theorem pass815 : (mixedCheck b815 || distinguishes numericPairs b815 || distinguishes (singletonReturnKey 10) b815) = true := by
  rw [baseline815, Bool.true_or]

def b816 : Bucket := ([1036, 214, 484], [[9, 4, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs816 : b816.2.all (fun w => decide (numericShortKey w = b816.1)) = true := by decide +kernel

private theorem baseline816 : (mixedCheck b816 || distinguishes numericPairs b816) = true := by
  rw [show mixedCheck b816 = true from (numericMixedCheck_eq b816).symm.trans (by decide +kernel : numericMixedCheck b816 = true), Bool.true_or]

private theorem pass816 : (mixedCheck b816 || distinguishes numericPairs b816 || distinguishes (singletonReturnKey 10) b816) = true := by
  rw [baseline816, Bool.true_or]

def b817 : Bucket := ([1036, 222, 496], [[9, 9, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs817 : b817.2.all (fun w => decide (numericShortKey w = b817.1)) = true := by decide +kernel

private theorem baseline817 : (mixedCheck b817 || distinguishes numericPairs b817) = true := by
  rw [show mixedCheck b817 = true from (numericMixedCheck_eq b817).symm.trans (by decide +kernel : numericMixedCheck b817 = true), Bool.true_or]

private theorem pass817 : (mixedCheck b817 || distinguishes numericPairs b817 || distinguishes (singletonReturnKey 10) b817) = true := by
  rw [baseline817, Bool.true_or]

def b818 : Bucket := ([1036, 225, 529], [[9, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs818 : b818.2.all (fun w => decide (numericShortKey w = b818.1)) = true := by decide +kernel

private theorem baseline818 : (mixedCheck b818 || distinguishes numericPairs b818) = true := by
  rw [show mixedCheck b818 = true from (numericMixedCheck_eq b818).symm.trans (by decide +kernel : numericMixedCheck b818 = true), Bool.true_or]

private theorem pass818 : (mixedCheck b818 || distinguishes numericPairs b818 || distinguishes (singletonReturnKey 10) b818) = true := by
  rw [baseline818, Bool.true_or]

def b819 : Bucket := ([1037, 191, 407], [[6, 5, 5, 4, 3, 3, 3]])

private theorem hs819 : b819.2.all (fun w => decide (numericShortKey w = b819.1)) = true := by decide +kernel

private theorem baseline819 : (mixedCheck b819 || distinguishes numericPairs b819) = true := by
  rw [show mixedCheck b819 = true from (numericMixedCheck_eq b819).symm.trans (by decide +kernel : numericMixedCheck b819 = true), Bool.true_or]

private theorem pass819 : (mixedCheck b819 || distinguishes numericPairs b819 || distinguishes (singletonReturnKey 10) b819) = true := by
  rw [baseline819, Bool.true_or]

def b820 : Bucket := ([1037, 192, 422], [[6, 4, 4, 4, 3, 3, 3, 2]])

private theorem hs820 : b820.2.all (fun w => decide (numericShortKey w = b820.1)) = true := by decide +kernel

private theorem baseline820 : (mixedCheck b820 || distinguishes numericPairs b820) = true := by
  rw [show mixedCheck b820 = true from (numericMixedCheck_eq b820).symm.trans (by decide +kernel : numericMixedCheck b820 = true), Bool.true_or]

private theorem pass820 : (mixedCheck b820 || distinguishes numericPairs b820 || distinguishes (singletonReturnKey 10) b820) = true := by
  rw [baseline820, Bool.true_or]

def b821 : Bucket := ([1037, 217, 457], [[6, 5, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs821 : b821.2.all (fun w => decide (numericShortKey w = b821.1)) = true := by decide +kernel

private theorem baseline821 : (mixedCheck b821 || distinguishes numericPairs b821) = true := by
  rw [show mixedCheck b821 = true from (numericMixedCheck_eq b821).symm.trans (by decide +kernel : numericMixedCheck b821 = true), Bool.true_or]

private theorem pass821 : (mixedCheck b821 || distinguishes numericPairs b821 || distinguishes (singletonReturnKey 10) b821) = true := by
  rw [baseline821, Bool.true_or]

def b822 : Bucket := ([1038, 194, 418], [[6, 6, 4, 4, 3, 3, 3]])

private theorem hs822 : b822.2.all (fun w => decide (numericShortKey w = b822.1)) = true := by decide +kernel

private theorem baseline822 : (mixedCheck b822 || distinguishes numericPairs b822) = true := by
  rw [show mixedCheck b822 = true from (numericMixedCheck_eq b822).symm.trans (by decide +kernel : numericMixedCheck b822 = true), Bool.true_or]

private theorem pass822 : (mixedCheck b822 || distinguishes numericPairs b822 || distinguishes (singletonReturnKey 10) b822) = true := by
  rw [baseline822, Bool.true_or]

def b823 : Bucket := ([1038, 198, 423], [[6, 6, 6, 3, 3, 3, 2]])

private theorem hs823 : b823.2.all (fun w => decide (numericShortKey w = b823.1)) = true := by decide +kernel

private theorem baseline823 : (mixedCheck b823 || distinguishes numericPairs b823) = true := by
  rw [show mixedCheck b823 = true from (numericMixedCheck_eq b823).symm.trans (by decide +kernel : numericMixedCheck b823 = true), Bool.true_or]

private theorem pass823 : (mixedCheck b823 || distinguishes numericPairs b823 || distinguishes (singletonReturnKey 10) b823) = true := by
  rw [baseline823, Bool.true_or]

def b824 : Bucket := ([1038, 207, 485], [[7, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs824 : b824.2.all (fun w => decide (numericShortKey w = b824.1)) = true := by decide +kernel

private theorem baseline824 : (mixedCheck b824 || distinguishes numericPairs b824) = true := by
  rw [show mixedCheck b824 = true from (numericMixedCheck_eq b824).symm.trans (by decide +kernel : numericMixedCheck b824 = true), Bool.true_or]

private theorem pass824 : (mixedCheck b824 || distinguishes numericPairs b824 || distinguishes (singletonReturnKey 10) b824) = true := by
  rw [baseline824, Bool.true_or]

def b825 : Bucket := ([1039, 233, 533], [[12, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs825 : b825.2.all (fun w => decide (numericShortKey w = b825.1)) = true := by decide +kernel

private theorem baseline825 : (mixedCheck b825 || distinguishes numericPairs b825) = true := by
  rw [show mixedCheck b825 = true from (numericMixedCheck_eq b825).symm.trans (by decide +kernel : numericMixedCheck b825 = true), Bool.true_or]

private theorem pass825 : (mixedCheck b825 || distinguishes numericPairs b825 || distinguishes (singletonReturnKey 10) b825) = true := by
  rw [baseline825, Bool.true_or]

def b826 : Bucket := ([1040, 234, 556], [[11, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs826 : b826.2.all (fun w => decide (numericShortKey w = b826.1)) = true := by decide +kernel

private theorem baseline826 : (mixedCheck b826 || distinguishes numericPairs b826) = true := by
  rw [show mixedCheck b826 = true from (numericMixedCheck_eq b826).symm.trans (by decide +kernel : numericMixedCheck b826 = true), Bool.true_or]

private theorem pass826 : (mixedCheck b826 || distinguishes numericPairs b826 || distinguishes (singletonReturnKey 10) b826) = true := by
  rw [baseline826, Bool.true_or]

def b827 : Bucket := ([1041, 197, 443], [[5, 5, 3, 3, 3, 3, 3, 2, 1, 1]])

private theorem hs827 : b827.2.all (fun w => decide (numericShortKey w = b827.1)) = true := by decide +kernel

private theorem baseline827 : (mixedCheck b827 || distinguishes numericPairs b827) = true := by
  rw [show mixedCheck b827 = true from (numericMixedCheck_eq b827).symm.trans (by decide +kernel : numericMixedCheck b827 = true), Bool.true_or]

private theorem pass827 : (mixedCheck b827 || distinguishes numericPairs b827 || distinguishes (singletonReturnKey 10) b827) = true := by
  rw [baseline827, Bool.true_or]

def b828 : Bucket := ([1041, 216, 478], [[5, 5, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs828 : b828.2.all (fun w => decide (numericShortKey w = b828.1)) = true := by decide +kernel

private theorem baseline828 : (mixedCheck b828 || distinguishes numericPairs b828) = true := by
  rw [show mixedCheck b828 = true from (numericMixedCheck_eq b828).symm.trans (by decide +kernel : numericMixedCheck b828 = true), Bool.true_or]

private theorem pass828 : (mixedCheck b828 || distinguishes numericPairs b828 || distinguishes (singletonReturnKey 10) b828) = true := by
  rw [baseline828, Bool.true_or]

def b829 : Bucket := ([1042, 196, 436], [[6, 4, 3, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs829 : b829.2.all (fun w => decide (numericShortKey w = b829.1)) = true := by decide +kernel

private theorem baseline829 : (mixedCheck b829 || distinguishes numericPairs b829) = true := by
  rw [show mixedCheck b829 = true from (numericMixedCheck_eq b829).symm.trans (by decide +kernel : numericMixedCheck b829 = true), Bool.true_or]

private theorem pass829 : (mixedCheck b829 || distinguishes numericPairs b829 || distinguishes (singletonReturnKey 10) b829) = true := by
  rw [baseline829, Bool.true_or]

def b830 : Bucket := ([1043, 211, 472], [[6, 6, 5, 5, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs830 : b830.2.all (fun w => decide (numericShortKey w = b830.1)) = true := by decide +kernel

private theorem baseline830 : (mixedCheck b830 || distinguishes numericPairs b830) = true := by
  rw [show mixedCheck b830 = true from (numericMixedCheck_eq b830).symm.trans (by decide +kernel : numericMixedCheck b830 = true), Bool.true_or]

private theorem pass830 : (mixedCheck b830 || distinguishes numericPairs b830 || distinguishes (singletonReturnKey 10) b830) = true := by
  rw [baseline830, Bool.true_or]

def b831 : Bucket := ([1045, 216, 475], [[6, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs831 : b831.2.all (fun w => decide (numericShortKey w = b831.1)) = true := by decide +kernel

private theorem baseline831 : (mixedCheck b831 || distinguishes numericPairs b831) = true := by
  rw [show mixedCheck b831 = true from (numericMixedCheck_eq b831).symm.trans (by decide +kernel : numericMixedCheck b831 = true), Bool.true_or]

private theorem pass831 : (mixedCheck b831 || distinguishes numericPairs b831 || distinguishes (singletonReturnKey 10) b831) = true := by
  rw [baseline831, Bool.true_or]

def chunk12 : List Bucket := [b768, b769, b770, b771, b772, b773, b774, b775, b776, b777, b778, b779, b780, b781, b782, b783, b784, b785, b786, b787, b788, b789, b790, b791, b792, b793, b794, b795, b796, b797, b798, b799, b800, b801, b802, b803, b804, b805, b806, b807, b808, b809, b810, b811, b812, b813, b814, b815, b816, b817, b818, b819, b820, b821, b822, b823, b824, b825, b826, b827, b828, b829, b830, b831]

theorem chunk12_checks : chunk12.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnKey 10) g) = true := by
  simp only [chunk12, List.all_cons, List.all_nil, Bool.true_and, pass768, pass769, pass770, pass771, pass772, pass773, pass774, pass775, pass776, pass777, pass778, pass779, pass780, pass781, pass782, pass783, pass784, pass785, pass786, pass787, pass788, pass789, pass790, pass791, pass792, pass793, pass794, pass795, pass796, pass797, pass798, pass799, pass800, pass801, pass802, pass803, pass804, pass805, pass806, pass807, pass808, pass809, pass810, pass811, pass812, pass813, pass814, pass815, pass816, pass817, pass818, pass819, pass820, pass821, pass822, pass823, pass824, pass825, pass826, pass827, pass828, pass829, pass830, pass831]

theorem chunk12_keys : chunk12.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk12, List.all_cons, List.all_nil, Bool.true_and, hs768, hs769, hs770, hs771, hs772, hs773, hs774, hs775, hs776, hs777, hs778, hs779, hs780, hs781, hs782, hs783, hs784, hs785, hs786, hs787, hs788, hs789, hs790, hs791, hs792, hs793, hs794, hs795, hs796, hs797, hs798, hs799, hs800, hs801, hs802, hs803, hs804, hs805, hs806, hs807, hs808, hs809, hs810, hs811, hs812, hs813, hs814, hs815, hs816, hs817, hs818, hs819, hs820, hs821, hs822, hs823, hs824, hs825, hs826, hs827, hs828, hs829, hs830, hs831]

end AllDiagrams.NumericCompact29
