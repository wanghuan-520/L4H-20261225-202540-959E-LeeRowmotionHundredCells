import PeriodPrefix

namespace AllDiagrams.NumericCompact28

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b576 : Bucket := ([823, 188, 390], [[6, 5, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs576 : b576.2.all (fun w => decide (numericShortKey w = b576.1)) = true := by decide +kernel

private theorem pass576 : (mixedCheck b576 || distinguishes numericPairs b576) = true := by
  rw [show mixedCheck b576 = true from (numericMixedCheck_eq b576).symm.trans (by decide +kernel : numericMixedCheck b576 = true), Bool.true_or]

def b577 : Bucket := ([824, 183, 388], [[7, 3, 3, 3, 3, 3, 3, 2, 1]])

private theorem hs577 : b577.2.all (fun w => decide (numericShortKey w = b577.1)) = true := by decide +kernel

private theorem pass577 : (mixedCheck b577 || distinguishes numericPairs b577) = true := by
  rw [show mixedCheck b577 = true from (numericMixedCheck_eq b577).symm.trans (by decide +kernel : numericMixedCheck b577 = true), Bool.true_or]

def b578 : Bucket := ([825, 184, 367], [[5, 5, 4, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs578 : b578.2.all (fun w => decide (numericShortKey w = b578.1)) = true := by decide +kernel

private theorem pass578 : (mixedCheck b578 || distinguishes numericPairs b578) = true := by
  rw [show mixedCheck b578 = true from (numericMixedCheck_eq b578).symm.trans (by decide +kernel : numericMixedCheck b578 = true), Bool.true_or]

def b579 : Bucket := ([825, 184, 382], [[5, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs579 : b579.2.all (fun w => decide (numericShortKey w = b579.1)) = true := by decide +kernel

private theorem pass579 : (mixedCheck b579 || distinguishes numericPairs b579) = true := by
  rw [show mixedCheck b579 = true from (numericMixedCheck_eq b579).symm.trans (by decide +kernel : numericMixedCheck b579 = true), Bool.true_or]

def b580 : Bucket := ([828, 191, 398], [[8, 7, 7, 1, 1, 1, 1, 1, 1]])

private theorem hs580 : b580.2.all (fun w => decide (numericShortKey w = b580.1)) = true := by decide +kernel

private theorem pass580 : (mixedCheck b580 || distinguishes numericPairs b580) = true := by
  rw [show mixedCheck b580 = true from (numericMixedCheck_eq b580).symm.trans (by decide +kernel : numericMixedCheck b580 = true), Bool.true_or]

def b581 : Bucket := ([828, 197, 418], [[7, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs581 : b581.2.all (fun w => decide (numericShortKey w = b581.1)) = true := by decide +kernel

private theorem pass581 : (mixedCheck b581 || distinguishes numericPairs b581) = true := by
  rw [show mixedCheck b581 = true from (numericMixedCheck_eq b581).symm.trans (by decide +kernel : numericMixedCheck b581 = true), Bool.true_or]

def b582 : Bucket := ([828, 204, 403], [[7, 6, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs582 : b582.2.all (fun w => decide (numericShortKey w = b582.1)) = true := by decide +kernel

private theorem pass582 : (mixedCheck b582 || distinguishes numericPairs b582) = true := by
  rw [show mixedCheck b582 = true from (numericMixedCheck_eq b582).symm.trans (by decide +kernel : numericMixedCheck b582 = true), Bool.true_or]

def b583 : Bucket := ([829, 186, 394], [[6, 4, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs583 : b583.2.all (fun w => decide (numericShortKey w = b583.1)) = true := by decide +kernel

private theorem pass583 : (mixedCheck b583 || distinguishes numericPairs b583) = true := by
  rw [show mixedCheck b583 = true from (numericMixedCheck_eq b583).symm.trans (by decide +kernel : numericMixedCheck b583 = true), Bool.true_or]

def b584 : Bucket := ([830, 186, 395], [[7, 3, 3, 3, 3, 3, 2, 2, 2]])

private theorem hs584 : b584.2.all (fun w => decide (numericShortKey w = b584.1)) = true := by decide +kernel

private theorem pass584 : (mixedCheck b584 || distinguishes numericPairs b584) = true := by
  rw [show mixedCheck b584 = true from (numericMixedCheck_eq b584).symm.trans (by decide +kernel : numericMixedCheck b584 = true), Bool.true_or]

def b585 : Bucket := ([830, 212, 424], [[11, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs585 : b585.2.all (fun w => decide (numericShortKey w = b585.1)) = true := by decide +kernel

private theorem pass585 : (mixedCheck b585 || distinguishes numericPairs b585) = true := by
  rw [show mixedCheck b585 = true from (numericMixedCheck_eq b585).symm.trans (by decide +kernel : numericMixedCheck b585 = true), Bool.true_or]

def b586 : Bucket := ([831, 201, 421], [[8, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs586 : b586.2.all (fun w => decide (numericShortKey w = b586.1)) = true := by decide +kernel

private theorem pass586 : (mixedCheck b586 || distinguishes numericPairs b586) = true := by
  rw [show mixedCheck b586 = true from (numericMixedCheck_eq b586).symm.trans (by decide +kernel : numericMixedCheck b586 = true), Bool.true_or]

def b587 : Bucket := ([833, 188, 370], [[5, 4, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs587 : b587.2.all (fun w => decide (numericShortKey w = b587.1)) = true := by decide +kernel

private theorem pass587 : (mixedCheck b587 || distinguishes numericPairs b587) = true := by
  rw [show mixedCheck b587 = true from (numericMixedCheck_eq b587).symm.trans (by decide +kernel : numericMixedCheck b587 = true), Bool.true_or]

def b588 : Bucket := ([834, 185, 380], [[6, 6, 6, 5, 1, 1, 1, 1, 1]])

private theorem hs588 : b588.2.all (fun w => decide (numericShortKey w = b588.1)) = true := by decide +kernel

private theorem pass588 : (mixedCheck b588 || distinguishes numericPairs b588) = true := by
  rw [show mixedCheck b588 = true from (numericMixedCheck_eq b588).symm.trans (by decide +kernel : numericMixedCheck b588 = true), Bool.true_or]

def b589 : Bucket := ([835, 184, 386], [[5, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs589 : b589.2.all (fun w => decide (numericShortKey w = b589.1)) = true := by decide +kernel

private theorem pass589 : (mixedCheck b589 || distinguishes numericPairs b589) = true := by
  rw [show mixedCheck b589 = true from (numericMixedCheck_eq b589).symm.trans (by decide +kernel : numericMixedCheck b589 = true), Bool.true_or]

def b590 : Bucket := ([836, 205, 422], [[7, 7, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs590 : b590.2.all (fun w => decide (numericShortKey w = b590.1)) = true := by decide +kernel

private theorem pass590 : (mixedCheck b590 || distinguishes numericPairs b590) = true := by
  rw [show mixedCheck b590 = true from (numericMixedCheck_eq b590).symm.trans (by decide +kernel : numericMixedCheck b590 = true), Bool.true_or]

def b591 : Bucket := ([837, 202, 421], [[8, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs591 : b591.2.all (fun w => decide (numericShortKey w = b591.1)) = true := by decide +kernel

private theorem pass591 : (mixedCheck b591 || distinguishes numericPairs b591) = true := by
  rw [show mixedCheck b591 = true from (numericMixedCheck_eq b591).symm.trans (by decide +kernel : numericMixedCheck b591 = true), Bool.true_or]

def b592 : Bucket := ([838, 208, 421], [[9, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs592 : b592.2.all (fun w => decide (numericShortKey w = b592.1)) = true := by decide +kernel

private theorem pass592 : (mixedCheck b592 || distinguishes numericPairs b592) = true := by
  rw [show mixedCheck b592 = true from (numericMixedCheck_eq b592).symm.trans (by decide +kernel : numericMixedCheck b592 = true), Bool.true_or]

def b593 : Bucket := ([839, 195, 405], [[6, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs593 : b593.2.all (fun w => decide (numericShortKey w = b593.1)) = true := by decide +kernel

private theorem pass593 : (mixedCheck b593 || distinguishes numericPairs b593) = true := by
  rw [show mixedCheck b593 = true from (numericMixedCheck_eq b593).symm.trans (by decide +kernel : numericMixedCheck b593 = true), Bool.true_or]

def b594 : Bucket := ([839, 204, 414], [[7, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs594 : b594.2.all (fun w => decide (numericShortKey w = b594.1)) = true := by decide +kernel

private theorem pass594 : (mixedCheck b594 || distinguishes numericPairs b594) = true := by
  rw [show mixedCheck b594 = true from (numericMixedCheck_eq b594).symm.trans (by decide +kernel : numericMixedCheck b594 = true), Bool.true_or]

def b595 : Bucket := ([839, 212, 430], [[11, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs595 : b595.2.all (fun w => decide (numericShortKey w = b595.1)) = true := by decide +kernel

private theorem pass595 : (mixedCheck b595 || distinguishes numericPairs b595) = true := by
  rw [show mixedCheck b595 = true from (numericMixedCheck_eq b595).symm.trans (by decide +kernel : numericMixedCheck b595 = true), Bool.true_or]

def b596 : Bucket := ([840, 171, 350], [[7, 4, 4, 4, 4, 4, 1], [7, 6, 6, 6, 1, 1, 1]])

private theorem hs596 : b596.2.all (fun w => decide (numericShortKey w = b596.1)) = true := by decide +kernel

private theorem pass596 : (mixedCheck b596 || distinguishes numericPairs b596) = true := by
  rw [show mixedCheck b596 = true from (numericMixedCheck_eq b596).symm.trans (by decide +kernel : numericMixedCheck b596 = true), Bool.true_or]

def b597 : Bucket := ([840, 178, 355], [[5, 5, 4, 4, 4, 2, 2, 2]])

private theorem hs597 : b597.2.all (fun w => decide (numericShortKey w = b597.1)) = true := by decide +kernel

private theorem pass597 : (mixedCheck b597 || distinguishes numericPairs b597) = true := by
  rw [show mixedCheck b597 = true from (numericMixedCheck_eq b597).symm.trans (by decide +kernel : numericMixedCheck b597 = true), Bool.true_or]

def b598 : Bucket := ([840, 193, 380], [[5, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs598 : b598.2.all (fun w => decide (numericShortKey w = b598.1)) = true := by decide +kernel

private theorem pass598 : (mixedCheck b598 || distinguishes numericPairs b598) = true := by
  rw [show mixedCheck b598 = true from (numericMixedCheck_eq b598).symm.trans (by decide +kernel : numericMixedCheck b598 = true), Bool.true_or]

def b599 : Bucket := ([840, 194, 421], [[7, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs599 : b599.2.all (fun w => decide (numericShortKey w = b599.1)) = true := by decide +kernel

private theorem pass599 : (mixedCheck b599 || distinguishes numericPairs b599) = true := by
  rw [show mixedCheck b599 = true from (numericMixedCheck_eq b599).symm.trans (by decide +kernel : numericMixedCheck b599 = true), Bool.true_or]

def b600 : Bucket := ([841, 181, 362], [[5, 5, 5, 3, 3, 3, 2, 2]])

private theorem hs600 : b600.2.all (fun w => decide (numericShortKey w = b600.1)) = true := by decide +kernel

private theorem pass600 : (mixedCheck b600 || distinguishes numericPairs b600) = true := by
  rw [show mixedCheck b600 = true from (numericMixedCheck_eq b600).symm.trans (by decide +kernel : numericMixedCheck b600 = true), Bool.true_or]

def b601 : Bucket := ([841, 183, 389], [[6, 3, 3, 3, 3, 3, 2, 2, 2, 1]])

private theorem hs601 : b601.2.all (fun w => decide (numericShortKey w = b601.1)) = true := by decide +kernel

private theorem pass601 : (mixedCheck b601 || distinguishes numericPairs b601) = true := by
  rw [show mixedCheck b601 = true from (numericMixedCheck_eq b601).symm.trans (by decide +kernel : numericMixedCheck b601 = true), Bool.true_or]

def b602 : Bucket := ([841, 189, 379], [[5, 5, 5, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs602 : b602.2.all (fun w => decide (numericShortKey w = b602.1)) = true := by decide +kernel

private theorem pass602 : (mixedCheck b602 || distinguishes numericPairs b602) = true := by
  rw [show mixedCheck b602 = true from (numericMixedCheck_eq b602).symm.trans (by decide +kernel : numericMixedCheck b602 = true), Bool.true_or]

def b603 : Bucket := ([841, 202, 412], [[6, 6, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs603 : b603.2.all (fun w => decide (numericShortKey w = b603.1)) = true := by decide +kernel

private theorem pass603 : (mixedCheck b603 || distinguishes numericPairs b603) = true := by
  rw [show mixedCheck b603 = true from (numericMixedCheck_eq b603).symm.trans (by decide +kernel : numericMixedCheck b603 = true), Bool.true_or]

def b604 : Bucket := ([844, 208, 418], [[9, 8, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs604 : b604.2.all (fun w => decide (numericShortKey w = b604.1)) = true := by decide +kernel

private theorem pass604 : (mixedCheck b604 || distinguishes numericPairs b604) = true := by
  rw [show mixedCheck b604 = true from (numericMixedCheck_eq b604).symm.trans (by decide +kernel : numericMixedCheck b604 = true), Bool.true_or]

def b605 : Bucket := ([845, 186, 394], [[5, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs605 : b605.2.all (fun w => decide (numericShortKey w = b605.1)) = true := by decide +kernel

private theorem pass605 : (mixedCheck b605 || distinguishes numericPairs b605) = true := by
  rw [show mixedCheck b605 = true from (numericMixedCheck_eq b605).symm.trans (by decide +kernel : numericMixedCheck b605 = true), Bool.true_or]

def b606 : Bucket := ([846, 178, 366], [[5, 5, 3, 3, 3, 3, 3, 2, 1]])

private theorem hs606 : b606.2.all (fun w => decide (numericShortKey w = b606.1)) = true := by decide +kernel

private theorem pass606 : (mixedCheck b606 || distinguishes numericPairs b606) = true := by
  rw [show mixedCheck b606 = true from (numericMixedCheck_eq b606).symm.trans (by decide +kernel : numericMixedCheck b606 = true), Bool.true_or]

def b607 : Bucket := ([846, 186, 380], [[5, 5, 5, 5, 3, 1, 1, 1, 1, 1]])

private theorem hs607 : b607.2.all (fun w => decide (numericShortKey w = b607.1)) = true := by decide +kernel

private theorem pass607 : (mixedCheck b607 || distinguishes numericPairs b607) = true := by
  rw [show mixedCheck b607 = true from (numericMixedCheck_eq b607).symm.trans (by decide +kernel : numericMixedCheck b607 = true), Bool.true_or]

def b608 : Bucket := ([846, 192, 382], [[6, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs608 : b608.2.all (fun w => decide (numericShortKey w = b608.1)) = true := by decide +kernel

private theorem pass608 : (mixedCheck b608 || distinguishes numericPairs b608) = true := by
  rw [show mixedCheck b608 = true from (numericMixedCheck_eq b608).symm.trans (by decide +kernel : numericMixedCheck b608 = true), Bool.true_or]

def b609 : Bucket := ([847, 196, 412], [[6, 6, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs609 : b609.2.all (fun w => decide (numericShortKey w = b609.1)) = true := by decide +kernel

private theorem pass609 : (mixedCheck b609 || distinguishes numericPairs b609) = true := by
  rw [show mixedCheck b609 = true from (numericMixedCheck_eq b609).symm.trans (by decide +kernel : numericMixedCheck b609 = true), Bool.true_or]

def b610 : Bucket := ([847, 214, 434], [[12, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs610 : b610.2.all (fun w => decide (numericShortKey w = b610.1)) = true := by decide +kernel

private theorem pass610 : (mixedCheck b610 || distinguishes numericPairs b610) = true := by
  rw [show mixedCheck b610 = true from (numericMixedCheck_eq b610).symm.trans (by decide +kernel : numericMixedCheck b610 = true), Bool.true_or]

def b611 : Bucket := ([848, 185, 397], [[6, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs611 : b611.2.all (fun w => decide (numericShortKey w = b611.1)) = true := by decide +kernel

private theorem pass611 : (mixedCheck b611 || distinguishes numericPairs b611) = true := by
  rw [show mixedCheck b611 = true from (numericMixedCheck_eq b611).symm.trans (by decide +kernel : numericMixedCheck b611 = true), Bool.true_or]

def b612 : Bucket := ([849, 199, 396], [[8, 8, 2, 2, 2, 2, 2, 2]])

private theorem hs612 : b612.2.all (fun w => decide (numericShortKey w = b612.1)) = true := by decide +kernel

private theorem pass612 : (mixedCheck b612 || distinguishes numericPairs b612) = true := by
  rw [show mixedCheck b612 = true from (numericMixedCheck_eq b612).symm.trans (by decide +kernel : numericMixedCheck b612 = true), Bool.true_or]

def b613 : Bucket := ([849, 203, 421], [[10, 3, 2, 2, 2, 2, 2, 2, 2, 1], [10, 9, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs613 : b613.2.all (fun w => decide (numericShortKey w = b613.1)) = true := by decide +kernel

private theorem pass613 : (mixedCheck b613 || distinguishes numericPairs b613) = true := by
  rw [show mixedCheck b613 = true from (numericMixedCheck_eq b613).symm.trans (by decide +kernel : numericMixedCheck b613 = true), Bool.true_or]

def b614 : Bucket := ([850, 181, 371], [[5, 5, 3, 3, 3, 3, 2, 2, 2]])

private theorem hs614 : b614.2.all (fun w => decide (numericShortKey w = b614.1)) = true := by decide +kernel

private theorem pass614 : (mixedCheck b614 || distinguishes numericPairs b614) = true := by
  rw [show mixedCheck b614 = true from (numericMixedCheck_eq b614).symm.trans (by decide +kernel : numericMixedCheck b614 = true), Bool.true_or]

def b615 : Bucket := ([850, 183, 375], [[5, 4, 4, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs615 : b615.2.all (fun w => decide (numericShortKey w = b615.1)) = true := by decide +kernel

private theorem pass615 : (mixedCheck b615 || distinguishes numericPairs b615) = true := by
  rw [show mixedCheck b615 = true from (numericMixedCheck_eq b615).symm.trans (by decide +kernel : numericMixedCheck b615 = true), Bool.true_or]

def b616 : Bucket := ([850, 191, 400], [[5, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs616 : b616.2.all (fun w => decide (numericShortKey w = b616.1)) = true := by decide +kernel

private theorem pass616 : (mixedCheck b616 || distinguishes numericPairs b616) = true := by
  rw [show mixedCheck b616 = true from (numericMixedCheck_eq b616).symm.trans (by decide +kernel : numericMixedCheck b616 = true), Bool.true_or]

def b617 : Bucket := ([850, 206, 445], [[8, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs617 : b617.2.all (fun w => decide (numericShortKey w = b617.1)) = true := by decide +kernel

private theorem pass617 : (mixedCheck b617 || distinguishes numericPairs b617) = true := by
  rw [show mixedCheck b617 = true from (numericMixedCheck_eq b617).symm.trans (by decide +kernel : numericMixedCheck b617 = true), Bool.true_or]

def b618 : Bucket := ([850, 207, 424], [[7, 7, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs618 : b618.2.all (fun w => decide (numericShortKey w = b618.1)) = true := by decide +kernel

private theorem pass618 : (mixedCheck b618 || distinguishes numericPairs b618) = true := by
  rw [show mixedCheck b618 = true from (numericMixedCheck_eq b618).symm.trans (by decide +kernel : numericMixedCheck b618 = true), Bool.true_or]

def b619 : Bucket := ([850, 214, 436], [[12, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs619 : b619.2.all (fun w => decide (numericShortKey w = b619.1)) = true := by decide +kernel

private theorem pass619 : (mixedCheck b619 || distinguishes numericPairs b619) = true := by
  rw [show mixedCheck b619 = true from (numericMixedCheck_eq b619).symm.trans (by decide +kernel : numericMixedCheck b619 = true), Bool.true_or]

def b620 : Bucket := ([851, 175, 353], [[5, 5, 4, 4, 3, 3, 3, 1]])

private theorem hs620 : b620.2.all (fun w => decide (numericShortKey w = b620.1)) = true := by decide +kernel

private theorem pass620 : (mixedCheck b620 || distinguishes numericPairs b620) = true := by
  rw [show mixedCheck b620 = true from (numericMixedCheck_eq b620).symm.trans (by decide +kernel : numericMixedCheck b620 = true), Bool.true_or]

def b621 : Bucket := ([851, 186, 385], [[5, 5, 5, 4, 4, 1, 1, 1, 1, 1]])

private theorem hs621 : b621.2.all (fun w => decide (numericShortKey w = b621.1)) = true := by decide +kernel

private theorem pass621 : (mixedCheck b621 || distinguishes numericPairs b621) = true := by
  rw [show mixedCheck b621 = true from (numericMixedCheck_eq b621).symm.trans (by decide +kernel : numericMixedCheck b621 = true), Bool.true_or]

def b622 : Bucket := ([852, 185, 398], [[6, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs622 : b622.2.all (fun w => decide (numericShortKey w = b622.1)) = true := by decide +kernel

private theorem pass622 : (mixedCheck b622 || distinguishes numericPairs b622) = true := by
  rw [show mixedCheck b622 = true from (numericMixedCheck_eq b622).symm.trans (by decide +kernel : numericMixedCheck b622 = true), Bool.true_or]

def b623 : Bucket := ([853, 198, 410], [[6, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs623 : b623.2.all (fun w => decide (numericShortKey w = b623.1)) = true := by decide +kernel

private theorem pass623 : (mixedCheck b623 || distinguishes numericPairs b623) = true := by
  rw [show mixedCheck b623 = true from (numericMixedCheck_eq b623).symm.trans (by decide +kernel : numericMixedCheck b623 = true), Bool.true_or]

def b624 : Bucket := ([854, 170, 350], [[6, 4, 4, 4, 4, 4, 1, 1]])

private theorem hs624 : b624.2.all (fun w => decide (numericShortKey w = b624.1)) = true := by decide +kernel

private theorem pass624 : (mixedCheck b624 || distinguishes numericPairs b624) = true := by
  rw [show mixedCheck b624 = true from (numericMixedCheck_eq b624).symm.trans (by decide +kernel : numericMixedCheck b624 = true), Bool.true_or]

def b625 : Bucket := ([855, 195, 393], [[5, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs625 : b625.2.all (fun w => decide (numericShortKey w = b625.1)) = true := by decide +kernel

private theorem pass625 : (mixedCheck b625 || distinguishes numericPairs b625) = true := by
  rw [show mixedCheck b625 = true from (numericMixedCheck_eq b625).symm.trans (by decide +kernel : numericMixedCheck b625 = true), Bool.true_or]

def b626 : Bucket := ([855, 206, 410], [[7, 7, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs626 : b626.2.all (fun w => decide (numericShortKey w = b626.1)) = true := by decide +kernel

private theorem pass626 : (mixedCheck b626 || distinguishes numericPairs b626) = true := by
  rw [show mixedCheck b626 = true from (numericMixedCheck_eq b626).symm.trans (by decide +kernel : numericMixedCheck b626 = true), Bool.true_or]

def b627 : Bucket := ([856, 179, 359], [[5, 5, 5, 5, 3, 2, 2, 1]])

private theorem hs627 : b627.2.all (fun w => decide (numericShortKey w = b627.1)) = true := by decide +kernel

private theorem pass627 : (mixedCheck b627 || distinguishes numericPairs b627) = true := by
  rw [show mixedCheck b627 = true from (numericMixedCheck_eq b627).symm.trans (by decide +kernel : numericMixedCheck b627 = true), Bool.true_or]

def b628 : Bucket := ([857, 191, 401], [[5, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs628 : b628.2.all (fun w => decide (numericShortKey w = b628.1)) = true := by decide +kernel

private theorem pass628 : (mixedCheck b628 || distinguishes numericPairs b628) = true := by
  rw [show mixedCheck b628 = true from (numericMixedCheck_eq b628).symm.trans (by decide +kernel : numericMixedCheck b628 = true), Bool.true_or]

def b629 : Bucket := ([857, 196, 422], [[8, 8, 6, 1, 1, 1, 1, 1, 1]])

private theorem hs629 : b629.2.all (fun w => decide (numericShortKey w = b629.1)) = true := by decide +kernel

private theorem pass629 : (mixedCheck b629 || distinguishes numericPairs b629) = true := by
  rw [show mixedCheck b629 = true from (numericMixedCheck_eq b629).symm.trans (by decide +kernel : numericMixedCheck b629 = true), Bool.true_or]

def b630 : Bucket := ([860, 185, 383], [[5, 5, 3, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs630 : b630.2.all (fun w => decide (numericShortKey w = b630.1)) = true := by decide +kernel

private theorem pass630 : (mixedCheck b630 || distinguishes numericPairs b630) = true := by
  rw [show mixedCheck b630 = true from (numericMixedCheck_eq b630).symm.trans (by decide +kernel : numericMixedCheck b630 = true), Bool.true_or]

def b631 : Bucket := ([860, 206, 425], [[7, 6, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs631 : b631.2.all (fun w => decide (numericShortKey w = b631.1)) = true := by decide +kernel

private theorem pass631 : (mixedCheck b631 || distinguishes numericPairs b631) = true := by
  rw [show mixedCheck b631 = true from (numericMixedCheck_eq b631).symm.trans (by decide +kernel : numericMixedCheck b631 = true), Bool.true_or]

def b632 : Bucket := ([861, 190, 382], [[5, 5, 5, 5, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs632 : b632.2.all (fun w => decide (numericShortKey w = b632.1)) = true := by decide +kernel

private theorem pass632 : (mixedCheck b632 || distinguishes numericPairs b632) = true := by
  rw [show mixedCheck b632 = true from (numericMixedCheck_eq b632).symm.trans (by decide +kernel : numericMixedCheck b632 = true), Bool.true_or]

def b633 : Bucket := ([861, 199, 397], [[5, 5, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs633 : b633.2.all (fun w => decide (numericShortKey w = b633.1)) = true := by decide +kernel

private theorem pass633 : (mixedCheck b633 || distinguishes numericPairs b633) = true := by
  rw [show mixedCheck b633 = true from (numericMixedCheck_eq b633).symm.trans (by decide +kernel : numericMixedCheck b633 = true), Bool.true_or]

def b634 : Bucket := ([865, 199, 437], [[7, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs634 : b634.2.all (fun w => decide (numericShortKey w = b634.1)) = true := by decide +kernel

private theorem pass634 : (mixedCheck b634 || distinguishes numericPairs b634) = true := by
  rw [show mixedCheck b634 = true from (numericMixedCheck_eq b634).symm.trans (by decide +kernel : numericMixedCheck b634 = true), Bool.true_or]

def b635 : Bucket := ([867, 190, 406], [[5, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs635 : b635.2.all (fun w => decide (numericShortKey w = b635.1)) = true := by decide +kernel

private theorem pass635 : (mixedCheck b635 || distinguishes numericPairs b635) = true := by
  rw [show mixedCheck b635 = true from (numericMixedCheck_eq b635).symm.trans (by decide +kernel : numericMixedCheck b635 = true), Bool.true_or]

def b636 : Bucket := ([868, 168, 340], [[6, 5, 4, 4, 4, 4, 1]])

private theorem hs636 : b636.2.all (fun w => decide (numericShortKey w = b636.1)) = true := by decide +kernel

private theorem pass636 : (mixedCheck b636 || distinguishes numericPairs b636) = true := by
  rw [show mixedCheck b636 = true from (numericMixedCheck_eq b636).symm.trans (by decide +kernel : numericMixedCheck b636 = true), Bool.true_or]

def b637 : Bucket := ([869, 176, 360], [[5, 5, 4, 4, 4, 3, 2, 1]])

private theorem hs637 : b637.2.all (fun w => decide (numericShortKey w = b637.1)) = true := by decide +kernel

private theorem pass637 : (mixedCheck b637 || distinguishes numericPairs b637) = true := by
  rw [show mixedCheck b637 = true from (numericMixedCheck_eq b637).symm.trans (by decide +kernel : numericMixedCheck b637 = true), Bool.true_or]

def b638 : Bucket := ([869, 179, 366], [[5, 5, 5, 4, 4, 2, 2, 1]])

private theorem hs638 : b638.2.all (fun w => decide (numericShortKey w = b638.1)) = true := by decide +kernel

private theorem pass638 : (mixedCheck b638 || distinguishes numericPairs b638) = true := by
  rw [show mixedCheck b638 = true from (numericMixedCheck_eq b638).symm.trans (by decide +kernel : numericMixedCheck b638 = true), Bool.true_or]

def b639 : Bucket := ([869, 185, 400], [[6, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs639 : b639.2.all (fun w => decide (numericShortKey w = b639.1)) = true := by decide +kernel

private theorem pass639 : (mixedCheck b639 || distinguishes numericPairs b639) = true := by
  rw [show mixedCheck b639 = true from (numericMixedCheck_eq b639).symm.trans (by decide +kernel : numericMixedCheck b639 = true), Bool.true_or]

def chunk09 : List Bucket := [b576, b577, b578, b579, b580, b581, b582, b583, b584, b585, b586, b587, b588, b589, b590, b591, b592, b593, b594, b595, b596, b597, b598, b599, b600, b601, b602, b603, b604, b605, b606, b607, b608, b609, b610, b611, b612, b613, b614, b615, b616, b617, b618, b619, b620, b621, b622, b623, b624, b625, b626, b627, b628, b629, b630, b631, b632, b633, b634, b635, b636, b637, b638, b639]

theorem chunk09_checks : chunk09.all (fun g => mixedCheck g || distinguishes numericPairs g) = true := by
  simp only [chunk09, List.all_cons, List.all_nil, Bool.true_and, pass576, pass577, pass578, pass579, pass580, pass581, pass582, pass583, pass584, pass585, pass586, pass587, pass588, pass589, pass590, pass591, pass592, pass593, pass594, pass595, pass596, pass597, pass598, pass599, pass600, pass601, pass602, pass603, pass604, pass605, pass606, pass607, pass608, pass609, pass610, pass611, pass612, pass613, pass614, pass615, pass616, pass617, pass618, pass619, pass620, pass621, pass622, pass623, pass624, pass625, pass626, pass627, pass628, pass629, pass630, pass631, pass632, pass633, pass634, pass635, pass636, pass637, pass638, pass639]

theorem chunk09_keys : chunk09.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk09, List.all_cons, List.all_nil, Bool.true_and, hs576, hs577, hs578, hs579, hs580, hs581, hs582, hs583, hs584, hs585, hs586, hs587, hs588, hs589, hs590, hs591, hs592, hs593, hs594, hs595, hs596, hs597, hs598, hs599, hs600, hs601, hs602, hs603, hs604, hs605, hs606, hs607, hs608, hs609, hs610, hs611, hs612, hs613, hs614, hs615, hs616, hs617, hs618, hs619, hs620, hs621, hs622, hs623, hs624, hs625, hs626, hs627, hs628, hs629, hs630, hs631, hs632, hs633, hs634, hs635, hs636, hs637, hs638, hs639]

end AllDiagrams.NumericCompact28
