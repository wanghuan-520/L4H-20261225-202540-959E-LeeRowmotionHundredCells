import PeriodComparison

namespace AllDiagrams.NumericCompact27

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b640 : Bucket := ([818, 175, 361], [[5, 4, 4, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs640 : b640.2.all (fun w => decide (numericShortKey w = b640.1)) = true := by decide +kernel

private theorem pass640 : (mixedCheck b640 || distinguishes numericPairs b640) = true :=
  by rw [show mixedCheck b640 = true from (numericMixedCheck_eq b640).symm.trans (by decide +kernel : numericMixedCheck b640 = true), Bool.true_or]

def b641 : Bucket := ([818, 185, 376], [[6, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs641 : b641.2.all (fun w => decide (numericShortKey w = b641.1)) = true := by decide +kernel

private theorem pass641 : (mixedCheck b641 || distinguishes numericPairs b641) = true :=
  by rw [show mixedCheck b641 = true from (numericMixedCheck_eq b641).symm.trans (by decide +kernel : numericMixedCheck b641 = true), Bool.true_or]

def b642 : Bucket := ([818, 186, 388], [[9, 3, 3, 2, 2, 2, 2, 2, 2], [9, 9, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs642 : b642.2.all (fun w => decide (numericShortKey w = b642.1)) = true := by decide +kernel

private theorem pass642 : (mixedCheck b642 || distinguishes numericPairs b642) = true :=
  by rw [show mixedCheck b642 = true from (numericMixedCheck_eq b642).symm.trans (by decide +kernel : numericMixedCheck b642 = true), Bool.true_or]

def b643 : Bucket := ([819, 192, 389], [[7, 6, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs643 : b643.2.all (fun w => decide (numericShortKey w = b643.1)) = true := by decide +kernel

private theorem pass643 : (mixedCheck b643 || distinguishes numericPairs b643) = true :=
  by rw [show mixedCheck b643 = true from (numericMixedCheck_eq b643).symm.trans (by decide +kernel : numericMixedCheck b643 = true), Bool.true_or]

def b644 : Bucket := ([820, 168, 344], [[7, 4, 4, 3, 3, 3, 3], [7, 7, 7, 3, 1, 1, 1]])

private theorem hs644 : b644.2.all (fun w => decide (numericShortKey w = b644.1)) = true := by decide +kernel

private theorem pass644 : (mixedCheck b644 || distinguishes numericPairs b644) = true :=
  by rw [show mixedCheck b644 = true from (numericMixedCheck_eq b644).symm.trans (by decide +kernel : numericMixedCheck b644 = true), Bool.true_or]

def b645 : Bucket := ([820, 172, 350], [[7, 7, 7, 2, 1, 1, 1, 1]])

private theorem hs645 : b645.2.all (fun w => decide (numericShortKey w = b645.1)) = true := by decide +kernel

private theorem pass645 : (mixedCheck b645 || distinguishes numericPairs b645) = true :=
  by rw [show mixedCheck b645 = true from (numericMixedCheck_eq b645).symm.trans (by decide +kernel : numericMixedCheck b645 = true), Bool.true_or]

def b646 : Bucket := ([821, 181, 363], [[5, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs646 : b646.2.all (fun w => decide (numericShortKey w = b646.1)) = true := by decide +kernel

private theorem pass646 : (mixedCheck b646 || distinguishes numericPairs b646) = true :=
  by rw [show mixedCheck b646 = true from (numericMixedCheck_eq b646).symm.trans (by decide +kernel : numericMixedCheck b646 = true), Bool.true_or]

def b647 : Bucket := ([821, 187, 381], [[8, 7, 2, 2, 2, 2, 2, 2], [8, 8, 2, 2, 2, 2, 2, 1]])

private theorem hs647 : b647.2.all (fun w => decide (numericShortKey w = b647.1)) = true := by decide +kernel

private theorem pass647 : (mixedCheck b647 || distinguishes numericPairs b647) = true :=
  by rw [show mixedCheck b647 = true from (numericMixedCheck_eq b647).symm.trans (by decide +kernel : numericMixedCheck b647 = true), Bool.true_or]

def b648 : Bucket := ([821, 199, 414], [[10, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs648 : b648.2.all (fun w => decide (numericShortKey w = b648.1)) = true := by decide +kernel

private theorem pass648 : (mixedCheck b648 || distinguishes numericPairs b648) = true :=
  by rw [show mixedCheck b648 = true from (numericMixedCheck_eq b648).symm.trans (by decide +kernel : numericMixedCheck b648 = true), Bool.true_or]

def b649 : Bucket := ([823, 191, 397], [[8, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs649 : b649.2.all (fun w => decide (numericShortKey w = b649.1)) = true := by decide +kernel

private theorem pass649 : (mixedCheck b649 || distinguishes numericPairs b649) = true :=
  by rw [show mixedCheck b649 = true from (numericMixedCheck_eq b649).symm.trans (by decide +kernel : numericMixedCheck b649 = true), Bool.true_or]

def b650 : Bucket := ([825, 182, 361], [[5, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs650 : b650.2.all (fun w => decide (numericShortKey w = b650.1)) = true := by decide +kernel

private theorem pass650 : (mixedCheck b650 || distinguishes numericPairs b650) = true :=
  by rw [show mixedCheck b650 = true from (numericMixedCheck_eq b650).symm.trans (by decide +kernel : numericMixedCheck b650 = true), Bool.true_or]

def b651 : Bucket := ([825, 189, 413], [[8, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs651 : b651.2.all (fun w => decide (numericShortKey w = b651.1)) = true := by decide +kernel

private theorem pass651 : (mixedCheck b651 || distinguishes numericPairs b651) = true :=
  by rw [show mixedCheck b651 = true from (numericMixedCheck_eq b651).symm.trans (by decide +kernel : numericMixedCheck b651 = true), Bool.true_or]

def b652 : Bucket := ([826, 188, 400], [[8, 6, 6, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs652 : b652.2.all (fun w => decide (numericShortKey w = b652.1)) = true := by decide +kernel

private theorem pass652 : (mixedCheck b652 || distinguishes numericPairs b652) = true :=
  by rw [show mixedCheck b652 = true from (numericMixedCheck_eq b652).symm.trans (by decide +kernel : numericMixedCheck b652 = true), Bool.true_or]

def b653 : Bucket := ([827, 165, 330], [[6, 5, 4, 3, 3, 3, 3]])

private theorem hs653 : b653.2.all (fun w => decide (numericShortKey w = b653.1)) = true := by decide +kernel

private theorem pass653 : (mixedCheck b653 || distinguishes numericPairs b653) = true :=
  by rw [show mixedCheck b653 = true from (numericMixedCheck_eq b653).symm.trans (by decide +kernel : numericMixedCheck b653 = true), Bool.true_or]

def b654 : Bucket := ([827, 168, 334], [[6, 5, 5, 5, 2, 2, 2]])

private theorem hs654 : b654.2.all (fun w => decide (numericShortKey w = b654.1)) = true := by decide +kernel

private theorem pass654 : (mixedCheck b654 || distinguishes numericPairs b654) = true :=
  by rw [show mixedCheck b654 = true from (numericMixedCheck_eq b654).symm.trans (by decide +kernel : numericMixedCheck b654 = true), Bool.true_or]

def b655 : Bucket := ([827, 168, 342], [[5, 5, 4, 4, 3, 3, 2, 1]])

private theorem hs655 : b655.2.all (fun w => decide (numericShortKey w = b655.1)) = true := by decide +kernel

private theorem pass655 : (mixedCheck b655 || distinguishes numericPairs b655) = true :=
  by rw [show mixedCheck b655 = true from (numericMixedCheck_eq b655).symm.trans (by decide +kernel : numericMixedCheck b655 = true), Bool.true_or]

def b656 : Bucket := ([827, 178, 370], [[5, 5, 5, 4, 3, 1, 1, 1, 1, 1]])

private theorem hs656 : b656.2.all (fun w => decide (numericShortKey w = b656.1)) = true := by decide +kernel

private theorem pass656 : (mixedCheck b656 || distinguishes numericPairs b656) = true :=
  by rw [show mixedCheck b656 = true from (numericMixedCheck_eq b656).symm.trans (by decide +kernel : numericMixedCheck b656 = true), Bool.true_or]

def b657 : Bucket := ([828, 177, 369], [[5, 5, 3, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs657 : b657.2.all (fun w => decide (numericShortKey w = b657.1)) = true := by decide +kernel

private theorem pass657 : (mixedCheck b657 || distinguishes numericPairs b657) = true :=
  by rw [show mixedCheck b657 = true from (numericMixedCheck_eq b657).symm.trans (by decide +kernel : numericMixedCheck b657 = true), Bool.true_or]

def b658 : Bucket := ([828, 186, 378], [[5, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs658 : b658.2.all (fun w => decide (numericShortKey w = b658.1)) = true := by decide +kernel

private theorem pass658 : (mixedCheck b658 || distinguishes numericPairs b658) = true :=
  by rw [show mixedCheck b658 = true from (numericMixedCheck_eq b658).symm.trans (by decide +kernel : numericMixedCheck b658 = true), Bool.true_or]

def b659 : Bucket := ([828, 192, 418], [[8, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs659 : b659.2.all (fun w => decide (numericShortKey w = b659.1)) = true := by decide +kernel

private theorem pass659 : (mixedCheck b659 || distinguishes numericPairs b659) = true :=
  by rw [show mixedCheck b659 = true from (numericMixedCheck_eq b659).symm.trans (by decide +kernel : numericMixedCheck b659 = true), Bool.true_or]

def b660 : Bucket := ([828, 196, 418], [[9, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs660 : b660.2.all (fun w => decide (numericShortKey w = b660.1)) = true := by decide +kernel

private theorem pass660 : (mixedCheck b660 || distinguishes numericPairs b660) = true :=
  by rw [show mixedCheck b660 = true from (numericMixedCheck_eq b660).symm.trans (by decide +kernel : numericMixedCheck b660 = true), Bool.true_or]

def b661 : Bucket := ([829, 191, 406], [[6, 6, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs661 : b661.2.all (fun w => decide (numericShortKey w = b661.1)) = true := by decide +kernel

private theorem pass661 : (mixedCheck b661 || distinguishes numericPairs b661) = true :=
  by rw [show mixedCheck b661 = true from (numericMixedCheck_eq b661).symm.trans (by decide +kernel : numericMixedCheck b661 = true), Bool.true_or]

def b662 : Bucket := ([830, 198, 436], [[9, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs662 : b662.2.all (fun w => decide (numericShortKey w = b662.1)) = true := by decide +kernel

private theorem pass662 : (mixedCheck b662 || distinguishes numericPairs b662) = true :=
  by rw [show mixedCheck b662 = true from (numericMixedCheck_eq b662).symm.trans (by decide +kernel : numericMixedCheck b662 = true), Bool.true_or]

def b663 : Bucket := ([831, 171, 348], [[5, 4, 4, 4, 4, 2, 1, 1, 1, 1]])

private theorem hs663 : b663.2.all (fun w => decide (numericShortKey w = b663.1)) = true := by decide +kernel

private theorem pass663 : (mixedCheck b663 || distinguishes numericPairs b663) = true :=
  by rw [show mixedCheck b663 = true from (numericMixedCheck_eq b663).symm.trans (by decide +kernel : numericMixedCheck b663 = true), Bool.true_or]

def b664 : Bucket := ([832, 167, 347], [[7, 4, 4, 4, 4, 3, 1], [7, 6, 6, 5, 1, 1, 1]])

private theorem hs664 : b664.2.all (fun w => decide (numericShortKey w = b664.1)) = true := by decide +kernel

private theorem pass664 : (mixedCheck b664 || distinguishes numericPairs b664) = true :=
  by rw [show mixedCheck b664 = true from (numericMixedCheck_eq b664).symm.trans (by decide +kernel : numericMixedCheck b664 = true), Bool.true_or]

def b665 : Bucket := ([832, 178, 386], [[6, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs665 : b665.2.all (fun w => decide (numericShortKey w = b665.1)) = true := by decide +kernel

private theorem pass665 : (mixedCheck b665 || distinguishes numericPairs b665) = true :=
  by rw [show mixedCheck b665 = true from (numericMixedCheck_eq b665).symm.trans (by decide +kernel : numericMixedCheck b665 = true), Bool.true_or]

def b666 : Bucket := ([833, 171, 348], [[5, 5, 5, 4, 3, 2, 2, 1]])

private theorem hs666 : b666.2.all (fun w => decide (numericShortKey w = b666.1)) = true := by decide +kernel

private theorem pass666 : (mixedCheck b666 || distinguishes numericPairs b666) = true :=
  by rw [show mixedCheck b666 = true from (numericMixedCheck_eq b666).symm.trans (by decide +kernel : numericMixedCheck b666 = true), Bool.true_or]

def b667 : Bucket := ([834, 185, 385], [[5, 5, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs667 : b667.2.all (fun w => decide (numericShortKey w = b667.1)) = true := by decide +kernel

private theorem pass667 : (mixedCheck b667 || distinguishes numericPairs b667) = true :=
  by rw [show mixedCheck b667 = true from (numericMixedCheck_eq b667).symm.trans (by decide +kernel : numericMixedCheck b667 = true), Bool.true_or]

def b668 : Bucket := ([835, 177, 384], [[6, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs668 : b668.2.all (fun w => decide (numericShortKey w = b668.1)) = true := by decide +kernel

private theorem pass668 : (mixedCheck b668 || distinguishes numericPairs b668) = true :=
  by rw [show mixedCheck b668 = true from (numericMixedCheck_eq b668).symm.trans (by decide +kernel : numericMixedCheck b668 = true), Bool.true_or]

def b669 : Bucket := ([835, 183, 394], [[8, 3, 3, 3, 2, 2, 2, 2, 2]])

private theorem hs669 : b669.2.all (fun w => decide (numericShortKey w = b669.1)) = true := by decide +kernel

private theorem pass669 : (mixedCheck b669 || distinguishes numericPairs b669) = true :=
  by rw [show mixedCheck b669 = true from (numericMixedCheck_eq b669).symm.trans (by decide +kernel : numericMixedCheck b669 = true), Bool.true_or]

def b670 : Bucket := ([835, 183, 399], [[6, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs670 : b670.2.all (fun w => decide (numericShortKey w = b670.1)) = true := by decide +kernel

private theorem pass670 : (mixedCheck b670 || distinguishes numericPairs b670) = true :=
  by rw [show mixedCheck b670 = true from (numericMixedCheck_eq b670).symm.trans (by decide +kernel : numericMixedCheck b670 = true), Bool.true_or]

def b671 : Bucket := ([835, 192, 417], [[9, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs671 : b671.2.all (fun w => decide (numericShortKey w = b671.1)) = true := by decide +kernel

private theorem pass671 : (mixedCheck b671 || distinguishes numericPairs b671) = true :=
  by rw [show mixedCheck b671 = true from (numericMixedCheck_eq b671).symm.trans (by decide +kernel : numericMixedCheck b671 = true), Bool.true_or]

def b672 : Bucket := ([836, 188, 404], [[7, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs672 : b672.2.all (fun w => decide (numericShortKey w = b672.1)) = true := by decide +kernel

private theorem pass672 : (mixedCheck b672 || distinguishes numericPairs b672) = true :=
  by rw [show mixedCheck b672 = true from (numericMixedCheck_eq b672).symm.trans (by decide +kernel : numericMixedCheck b672 = true), Bool.true_or]

def b673 : Bucket := ([838, 187, 392], [[9, 4, 2, 2, 2, 2, 2, 2, 2], [9, 9, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs673 : b673.2.all (fun w => decide (numericShortKey w = b673.1)) = true := by decide +kernel

private theorem pass673 : (mixedCheck b673 || distinguishes numericPairs b673) = true :=
  by rw [show mixedCheck b673 = true from (numericMixedCheck_eq b673).symm.trans (by decide +kernel : numericMixedCheck b673 = true), Bool.true_or]

def b674 : Bucket := ([838, 190, 410], [[6, 6, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs674 : b674.2.all (fun w => decide (numericShortKey w = b674.1)) = true := by decide +kernel

private theorem pass674 : (mixedCheck b674 || distinguishes numericPairs b674) = true :=
  by rw [show mixedCheck b674 = true from (numericMixedCheck_eq b674).symm.trans (by decide +kernel : numericMixedCheck b674 = true), Bool.true_or]

def b675 : Bucket := ([839, 195, 418], [[8, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs675 : b675.2.all (fun w => decide (numericShortKey w = b675.1)) = true := by decide +kernel

private theorem pass675 : (mixedCheck b675 || distinguishes numericPairs b675) = true :=
  by rw [show mixedCheck b675 = true from (numericMixedCheck_eq b675).symm.trans (by decide +kernel : numericMixedCheck b675 = true), Bool.true_or]

def b676 : Bucket := ([841, 185, 403], [[6, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs676 : b676.2.all (fun w => decide (numericShortKey w = b676.1)) = true := by decide +kernel

private theorem pass676 : (mixedCheck b676 || distinguishes numericPairs b676) = true :=
  by rw [show mixedCheck b676 = true from (numericMixedCheck_eq b676).symm.trans (by decide +kernel : numericMixedCheck b676 = true), Bool.true_or]

def b677 : Bucket := ([843, 195, 411], [[8, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs677 : b677.2.all (fun w => decide (numericShortKey w = b677.1)) = true := by decide +kernel

private theorem pass677 : (mixedCheck b677 || distinguishes numericPairs b677) = true :=
  by rw [show mixedCheck b677 = true from (numericMixedCheck_eq b677).symm.trans (by decide +kernel : numericMixedCheck b677 = true), Bool.true_or]

def b678 : Bucket := ([844, 190, 418], [[7, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs678 : b678.2.all (fun w => decide (numericShortKey w = b678.1)) = true := by decide +kernel

private theorem pass678 : (mixedCheck b678 || distinguishes numericPairs b678) = true :=
  by rw [show mixedCheck b678 = true from (numericMixedCheck_eq b678).symm.trans (by decide +kernel : numericMixedCheck b678 = true), Bool.true_or]

def b679 : Bucket := ([845, 166, 346], [[6, 4, 4, 4, 4, 3, 1, 1]])

private theorem hs679 : b679.2.all (fun w => decide (numericShortKey w = b679.1)) = true := by decide +kernel

private theorem pass679 : (mixedCheck b679 || distinguishes numericPairs b679) = true :=
  by rw [show mixedCheck b679 = true from (numericMixedCheck_eq b679).symm.trans (by decide +kernel : numericMixedCheck b679 = true), Bool.true_or]

def b680 : Bucket := ([845, 191, 409], [[8, 8, 4, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs680 : b680.2.all (fun w => decide (numericShortKey w = b680.1)) = true := by decide +kernel

private theorem pass680 : (mixedCheck b680 || distinguishes numericPairs b680) = true :=
  by rw [show mixedCheck b680 = true from (numericMixedCheck_eq b680).symm.trans (by decide +kernel : numericMixedCheck b680 = true), Bool.true_or]

def b681 : Bucket := ([845, 193, 399], [[8, 8, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs681 : b681.2.all (fun w => decide (numericShortKey w = b681.1)) = true := by decide +kernel

private theorem pass681 : (mixedCheck b681 || distinguishes numericPairs b681) = true :=
  by rw [show mixedCheck b681 = true from (numericMixedCheck_eq b681).symm.trans (by decide +kernel : numericMixedCheck b681 = true), Bool.true_or]

def b682 : Bucket := ([845, 199, 429], [[10, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs682 : b682.2.all (fun w => decide (numericShortKey w = b682.1)) = true := by decide +kernel

private theorem pass682 : (mixedCheck b682 || distinguishes numericPairs b682) = true :=
  by rw [show mixedCheck b682 = true from (numericMixedCheck_eq b682).symm.trans (by decide +kernel : numericMixedCheck b682 = true), Bool.true_or]

def b683 : Bucket := ([845, 201, 445], [[10, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs683 : b683.2.all (fun w => decide (numericShortKey w = b683.1)) = true := by decide +kernel

private theorem pass683 : (mixedCheck b683 || distinguishes numericPairs b683) = true :=
  by rw [show mixedCheck b683 = true from (numericMixedCheck_eq b683).symm.trans (by decide +kernel : numericMixedCheck b683 = true), Bool.true_or]

def b684 : Bucket := ([846, 174, 362], [[5, 5, 5, 3, 3, 3, 1, 1, 1]])

private theorem hs684 : b684.2.all (fun w => decide (numericShortKey w = b684.1)) = true := by decide +kernel

private theorem pass684 : (mixedCheck b684 || distinguishes numericPairs b684) = true :=
  by rw [show mixedCheck b684 = true from (numericMixedCheck_eq b684).symm.trans (by decide +kernel : numericMixedCheck b684 = true), Bool.true_or]

def b685 : Bucket := ([846, 175, 370], [[5, 4, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs685 : b685.2.all (fun w => decide (numericShortKey w = b685.1)) = true := by decide +kernel

private theorem pass685 : (mixedCheck b685 || distinguishes numericPairs b685) = true :=
  by rw [show mixedCheck b685 = true from (numericMixedCheck_eq b685).symm.trans (by decide +kernel : numericMixedCheck b685 = true), Bool.true_or]

def b686 : Bucket := ([846, 181, 376], [[5, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs686 : b686.2.all (fun w => decide (numericShortKey w = b686.1)) = true := by decide +kernel

private theorem pass686 : (mixedCheck b686 || distinguishes numericPairs b686) = true :=
  by rw [show mixedCheck b686 = true from (numericMixedCheck_eq b686).symm.trans (by decide +kernel : numericMixedCheck b686 = true), Bool.true_or]

def b687 : Bucket := ([846, 182, 376], [[5, 5, 5, 4, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs687 : b687.2.all (fun w => decide (numericShortKey w = b687.1)) = true := by decide +kernel

private theorem pass687 : (mixedCheck b687 || distinguishes numericPairs b687) = true :=
  by rw [show mixedCheck b687 = true from (numericMixedCheck_eq b687).symm.trans (by decide +kernel : numericMixedCheck b687 = true), Bool.true_or]

def b688 : Bucket := ([846, 192, 426], [[8, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs688 : b688.2.all (fun w => decide (numericShortKey w = b688.1)) = true := by decide +kernel

private theorem pass688 : (mixedCheck b688 || distinguishes numericPairs b688) = true :=
  by rw [show mixedCheck b688 = true from (numericMixedCheck_eq b688).symm.trans (by decide +kernel : numericMixedCheck b688 = true), Bool.true_or]

def b689 : Bucket := ([847, 174, 355], [[5, 5, 4, 3, 2, 2, 2, 2, 2]])

private theorem hs689 : b689.2.all (fun w => decide (numericShortKey w = b689.1)) = true := by decide +kernel

private theorem pass689 : (mixedCheck b689 || distinguishes numericPairs b689) = true :=
  by rw [show mixedCheck b689 = true from (numericMixedCheck_eq b689).symm.trans (by decide +kernel : numericMixedCheck b689 = true), Bool.true_or]

def b690 : Bucket := ([847, 201, 429], [[11, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs690 : b690.2.all (fun w => decide (numericShortKey w = b690.1)) = true := by decide +kernel

private theorem pass690 : (mixedCheck b690 || distinguishes numericPairs b690) = true :=
  by rw [show mixedCheck b690 = true from (numericMixedCheck_eq b690).symm.trans (by decide +kernel : numericMixedCheck b690 = true), Bool.true_or]

def b691 : Bucket := ([848, 167, 344], [[6, 6, 5, 4, 4, 1, 1]])

private theorem hs691 : b691.2.all (fun w => decide (numericShortKey w = b691.1)) = true := by decide +kernel

private theorem pass691 : (mixedCheck b691 || distinguishes numericPairs b691) = true :=
  by rw [show mixedCheck b691 = true from (numericMixedCheck_eq b691).symm.trans (by decide +kernel : numericMixedCheck b691 = true), Bool.true_or]

def b692 : Bucket := ([848, 170, 350], [[7, 5, 3, 3, 3, 3, 3], [7, 7, 7, 2, 2, 1, 1]])

private theorem hs692 : b692.2.all (fun w => decide (numericShortKey w = b692.1)) = true := by decide +kernel

private theorem pass692 : (mixedCheck b692 || distinguishes numericPairs b692) = true :=
  by rw [show mixedCheck b692 = true from (numericMixedCheck_eq b692).symm.trans (by decide +kernel : numericMixedCheck b692 = true), Bool.true_or]

def b693 : Bucket := ([848, 200, 430], [[10, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs693 : b693.2.all (fun w => decide (numericShortKey w = b693.1)) = true := by decide +kernel

private theorem pass693 : (mixedCheck b693 || distinguishes numericPairs b693) = true :=
  by rw [show mixedCheck b693 = true from (numericMixedCheck_eq b693).symm.trans (by decide +kernel : numericMixedCheck b693 = true), Bool.true_or]

def b694 : Bucket := ([850, 182, 400], [[6, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs694 : b694.2.all (fun w => decide (numericShortKey w = b694.1)) = true := by decide +kernel

private theorem pass694 : (mixedCheck b694 || distinguishes numericPairs b694) = true :=
  by rw [show mixedCheck b694 = true from (numericMixedCheck_eq b694).symm.trans (by decide +kernel : numericMixedCheck b694 = true), Bool.true_or]

def b695 : Bucket := ([850, 183, 377], [[5, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs695 : b695.2.all (fun w => decide (numericShortKey w = b695.1)) = true := by decide +kernel

private theorem pass695 : (mixedCheck b695 || distinguishes numericPairs b695) = true :=
  by rw [show mixedCheck b695 = true from (numericMixedCheck_eq b695).symm.trans (by decide +kernel : numericMixedCheck b695 = true), Bool.true_or]

def b696 : Bucket := ([851, 167, 345], [[6, 6, 5, 5, 3, 1, 1]])

private theorem hs696 : b696.2.all (fun w => decide (numericShortKey w = b696.1)) = true := by decide +kernel

private theorem pass696 : (mixedCheck b696 || distinguishes numericPairs b696) = true :=
  by rw [show mixedCheck b696 = true from (numericMixedCheck_eq b696).symm.trans (by decide +kernel : numericMixedCheck b696 = true), Bool.true_or]

def b697 : Bucket := ([851, 169, 349], [[5, 4, 4, 3, 3, 3, 2, 2, 1], [5, 4, 4, 4, 3, 3, 2, 1, 1]])

private theorem hs697 : b697.2.all (fun w => decide (numericShortKey w = b697.1)) = true := by decide +kernel

private theorem pass697 : (mixedCheck b697 || distinguishes numericPairs b697) = true := by
  have different : numericEmptyRows [5, 4, 4, 3, 3, 3, 2, 2, 1] ≠ numericEmptyRows [5, 4, 4, 4, 3, 3, 2, 1, 1] :=
    numericEmptyRows_ne_of_return _ _ 54 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have pass : numericMixedCheck b697 = true :=
    numericMixedCheck_of_doubleton (a := [5, 4, 4, 3, 3, 3, 2, 2, 1]) (b := [5, 4, 4, 4, 3, 3, 2, 1, 1]) rfl different
  rw [← numericMixedCheck_eq b697, pass, Bool.true_or]

def b698 : Bucket := ([851, 186, 388], [[5, 5, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs698 : b698.2.all (fun w => decide (numericShortKey w = b698.1)) = true := by decide +kernel

private theorem pass698 : (mixedCheck b698 || distinguishes numericPairs b698) = true :=
  by rw [show mixedCheck b698 = true from (numericMixedCheck_eq b698).symm.trans (by decide +kernel : numericMixedCheck b698 = true), Bool.true_or]

def b699 : Bucket := ([852, 184, 403], [[6, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs699 : b699.2.all (fun w => decide (numericShortKey w = b699.1)) = true := by decide +kernel

private theorem pass699 : (mixedCheck b699 || distinguishes numericPairs b699) = true :=
  by rw [show mixedCheck b699 = true from (numericMixedCheck_eq b699).symm.trans (by decide +kernel : numericMixedCheck b699 = true), Bool.true_or]

def b700 : Bucket := ([852, 198, 426], [[10, 7, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs700 : b700.2.all (fun w => decide (numericShortKey w = b700.1)) = true := by decide +kernel

private theorem pass700 : (mixedCheck b700 || distinguishes numericPairs b700) = true :=
  by rw [show mixedCheck b700 = true from (numericMixedCheck_eq b700).symm.trans (by decide +kernel : numericMixedCheck b700 = true), Bool.true_or]

def b701 : Bucket := ([853, 169, 347], [[6, 6, 6, 4, 3, 1, 1]])

private theorem hs701 : b701.2.all (fun w => decide (numericShortKey w = b701.1)) = true := by decide +kernel

private theorem pass701 : (mixedCheck b701 || distinguishes numericPairs b701) = true :=
  by rw [show mixedCheck b701 = true from (numericMixedCheck_eq b701).symm.trans (by decide +kernel : numericMixedCheck b701 = true), Bool.true_or]

def b702 : Bucket := ([853, 172, 359], [[6, 4, 3, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs702 : b702.2.all (fun w => decide (numericShortKey w = b702.1)) = true := by decide +kernel

private theorem pass702 : (mixedCheck b702 || distinguishes numericPairs b702) = true :=
  by rw [show mixedCheck b702 = true from (numericMixedCheck_eq b702).symm.trans (by decide +kernel : numericMixedCheck b702 = true), Bool.true_or]

def b703 : Bucket := ([854, 173, 361], [[5, 4, 4, 4, 3, 3, 1, 1, 1, 1]])

private theorem hs703 : b703.2.all (fun w => decide (numericShortKey w = b703.1)) = true := by decide +kernel

private theorem pass703 : (mixedCheck b703 || distinguishes numericPairs b703) = true :=
  by rw [show mixedCheck b703 = true from (numericMixedCheck_eq b703).symm.trans (by decide +kernel : numericMixedCheck b703 = true), Bool.true_or]

def chunk10 : List Bucket := [b640, b641, b642, b643, b644, b645, b646, b647, b648, b649, b650, b651, b652, b653, b654, b655, b656, b657, b658, b659, b660, b661, b662, b663, b664, b665, b666, b667, b668, b669, b670, b671, b672, b673, b674, b675, b676, b677, b678, b679, b680, b681, b682, b683, b684, b685, b686, b687, b688, b689, b690, b691, b692, b693, b694, b695, b696, b697, b698, b699, b700, b701, b702, b703]

theorem chunk10_checks : chunk10.all (fun g => mixedCheck g || distinguishes numericPairs g) = true := by
  simp only [chunk10, List.all_cons, List.all_nil, Bool.true_and, pass640, pass641, pass642, pass643, pass644, pass645, pass646, pass647, pass648, pass649, pass650, pass651, pass652, pass653, pass654, pass655, pass656, pass657, pass658, pass659, pass660, pass661, pass662, pass663, pass664, pass665, pass666, pass667, pass668, pass669, pass670, pass671, pass672, pass673, pass674, pass675, pass676, pass677, pass678, pass679, pass680, pass681, pass682, pass683, pass684, pass685, pass686, pass687, pass688, pass689, pass690, pass691, pass692, pass693, pass694, pass695, pass696, pass697, pass698, pass699, pass700, pass701, pass702, pass703]

theorem chunk10_keys : chunk10.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk10, List.all_cons, List.all_nil, Bool.true_and, hs640, hs641, hs642, hs643, hs644, hs645, hs646, hs647, hs648, hs649, hs650, hs651, hs652, hs653, hs654, hs655, hs656, hs657, hs658, hs659, hs660, hs661, hs662, hs663, hs664, hs665, hs666, hs667, hs668, hs669, hs670, hs671, hs672, hs673, hs674, hs675, hs676, hs677, hs678, hs679, hs680, hs681, hs682, hs683, hs684, hs685, hs686, hs687, hs688, hs689, hs690, hs691, hs692, hs693, hs694, hs695, hs696, hs697, hs698, hs699, hs700, hs701, hs702, hs703]

end AllDiagrams.NumericCompact27
