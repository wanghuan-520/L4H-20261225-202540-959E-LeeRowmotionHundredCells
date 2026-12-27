import SingletonReturn

namespace AllDiagrams.NumericCompact29

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b704 : Bucket := ([971, 193, 412], [[5, 5, 5, 5, 4, 2, 1, 1, 1]])

private theorem hs704 : b704.2.all (fun w => decide (numericShortKey w = b704.1)) = true := by decide +kernel

private theorem baseline704 : (mixedCheck b704 || distinguishes numericPairs b704) = true := by
  rw [show mixedCheck b704 = true from (numericMixedCheck_eq b704).symm.trans (by decide +kernel : numericMixedCheck b704 = true), Bool.true_or]

private theorem pass704 : (mixedCheck b704 || distinguishes numericPairs b704 || distinguishes (singletonReturnKey 10) b704) = true := by
  rw [baseline704, Bool.true_or]

def b705 : Bucket := ([971, 209, 452], [[7, 6, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs705 : b705.2.all (fun w => decide (numericShortKey w = b705.1)) = true := by decide +kernel

private theorem baseline705 : (mixedCheck b705 || distinguishes numericPairs b705) = true := by
  rw [show mixedCheck b705 = true from (numericMixedCheck_eq b705).symm.trans (by decide +kernel : numericMixedCheck b705 = true), Bool.true_or]

private theorem pass705 : (mixedCheck b705 || distinguishes numericPairs b705 || distinguishes (singletonReturnKey 10) b705) = true := by
  rw [baseline705, Bool.true_or]

def b706 : Bucket := ([972, 189, 404], [[5, 4, 3, 3, 3, 3, 3, 2, 2, 1]])

private theorem hs706 : b706.2.all (fun w => decide (numericShortKey w = b706.1)) = true := by decide +kernel

private theorem baseline706 : (mixedCheck b706 || distinguishes numericPairs b706) = true := by
  rw [show mixedCheck b706 = true from (numericMixedCheck_eq b706).symm.trans (by decide +kernel : numericMixedCheck b706 = true), Bool.true_or]

private theorem pass706 : (mixedCheck b706 || distinguishes numericPairs b706 || distinguishes (singletonReturnKey 10) b706) = true := by
  rw [baseline706, Bool.true_or]

def b707 : Bucket := ([972, 202, 455], [[6, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs707 : b707.2.all (fun w => decide (numericShortKey w = b707.1)) = true := by decide +kernel

private theorem baseline707 : (mixedCheck b707 || distinguishes numericPairs b707) = true := by
  rw [show mixedCheck b707 = true from (numericMixedCheck_eq b707).symm.trans (by decide +kernel : numericMixedCheck b707 = true), Bool.true_or]

private theorem pass707 : (mixedCheck b707 || distinguishes numericPairs b707 || distinguishes (singletonReturnKey 10) b707) = true := by
  rw [baseline707, Bool.true_or]

def b708 : Bucket := ([972, 204, 442], [[5, 5, 5, 4, 4, 1, 1, 1, 1, 1, 1]])

private theorem hs708 : b708.2.all (fun w => decide (numericShortKey w = b708.1)) = true := by decide +kernel

private theorem baseline708 : (mixedCheck b708 || distinguishes numericPairs b708) = true := by
  rw [show mixedCheck b708 = true from (numericMixedCheck_eq b708).symm.trans (by decide +kernel : numericMixedCheck b708 = true), Bool.true_or]

private theorem pass708 : (mixedCheck b708 || distinguishes numericPairs b708 || distinguishes (singletonReturnKey 10) b708) = true := by
  rw [baseline708, Bool.true_or]

def b709 : Bucket := ([972, 212, 446], [[5, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs709 : b709.2.all (fun w => decide (numericShortKey w = b709.1)) = true := by decide +kernel

private theorem baseline709 : (mixedCheck b709 || distinguishes numericPairs b709) = true := by
  rw [show mixedCheck b709 = true from (numericMixedCheck_eq b709).symm.trans (by decide +kernel : numericMixedCheck b709 = true), Bool.true_or]

private theorem pass709 : (mixedCheck b709 || distinguishes numericPairs b709 || distinguishes (singletonReturnKey 10) b709) = true := by
  rw [baseline709, Bool.true_or]

def b710 : Bucket := ([973, 185, 388], [[6, 6, 4, 4, 4, 4, 1]])

private theorem hs710 : b710.2.all (fun w => decide (numericShortKey w = b710.1)) = true := by decide +kernel

private theorem baseline710 : (mixedCheck b710 || distinguishes numericPairs b710) = true := by
  rw [show mixedCheck b710 = true from (numericMixedCheck_eq b710).symm.trans (by decide +kernel : numericMixedCheck b710 = true), Bool.true_or]

private theorem pass710 : (mixedCheck b710 || distinguishes numericPairs b710 || distinguishes (singletonReturnKey 10) b710) = true := by
  rw [baseline710, Bool.true_or]

def b711 : Bucket := ([973, 213, 478], [[6, 6, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs711 : b711.2.all (fun w => decide (numericShortKey w = b711.1)) = true := by decide +kernel

private theorem baseline711 : (mixedCheck b711 || distinguishes numericPairs b711) = true := by
  rw [show mixedCheck b711 = true from (numericMixedCheck_eq b711).symm.trans (by decide +kernel : numericMixedCheck b711 = true), Bool.true_or]

private theorem pass711 : (mixedCheck b711 || distinguishes numericPairs b711 || distinguishes (singletonReturnKey 10) b711) = true := by
  rw [baseline711, Bool.true_or]

def b712 : Bucket := ([973, 215, 483], [[8, 8, 6, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs712 : b712.2.all (fun w => decide (numericShortKey w = b712.1)) = true := by decide +kernel

private theorem baseline712 : (mixedCheck b712 || distinguishes numericPairs b712) = true := by
  rw [show mixedCheck b712 = true from (numericMixedCheck_eq b712).symm.trans (by decide +kernel : numericMixedCheck b712 = true), Bool.true_or]

private theorem pass712 : (mixedCheck b712 || distinguishes numericPairs b712 || distinguishes (singletonReturnKey 10) b712) = true := by
  rw [baseline712, Bool.true_or]

def b713 : Bucket := ([974, 218, 496], [[8, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs713 : b713.2.all (fun w => decide (numericShortKey w = b713.1)) = true := by decide +kernel

private theorem baseline713 : (mixedCheck b713 || distinguishes numericPairs b713) = true := by
  rw [show mixedCheck b713 = true from (numericMixedCheck_eq b713).symm.trans (by decide +kernel : numericMixedCheck b713 = true), Bool.true_or]

private theorem pass713 : (mixedCheck b713 || distinguishes numericPairs b713 || distinguishes (singletonReturnKey 10) b713) = true := by
  rw [baseline713, Bool.true_or]

def b714 : Bucket := ([977, 186, 389], [[6, 5, 4, 4, 4, 3, 3]])

private theorem hs714 : b714.2.all (fun w => decide (numericShortKey w = b714.1)) = true := by decide +kernel

private theorem baseline714 : (mixedCheck b714 || distinguishes numericPairs b714) = true := by
  rw [show mixedCheck b714 = true from (numericMixedCheck_eq b714).symm.trans (by decide +kernel : numericMixedCheck b714 = true), Bool.true_or]

private theorem pass714 : (mixedCheck b714 || distinguishes numericPairs b714 || distinguishes (singletonReturnKey 10) b714) = true := by
  rw [baseline714, Bool.true_or]

def b715 : Bucket := ([977, 199, 448], [[6, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs715 : b715.2.all (fun w => decide (numericShortKey w = b715.1)) = true := by decide +kernel

private theorem baseline715 : (mixedCheck b715 || distinguishes numericPairs b715) = true := by
  rw [show mixedCheck b715 = true from (numericMixedCheck_eq b715).symm.trans (by decide +kernel : numericMixedCheck b715 = true), Bool.true_or]

private theorem pass715 : (mixedCheck b715 || distinguishes numericPairs b715 || distinguishes (singletonReturnKey 10) b715) = true := by
  rw [baseline715, Bool.true_or]

def b716 : Bucket := ([977, 221, 479], [[8, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs716 : b716.2.all (fun w => decide (numericShortKey w = b716.1)) = true := by decide +kernel

private theorem baseline716 : (mixedCheck b716 || distinguishes numericPairs b716) = true := by
  rw [show mixedCheck b716 = true from (numericMixedCheck_eq b716).symm.trans (by decide +kernel : numericMixedCheck b716 = true), Bool.true_or]

private theorem pass716 : (mixedCheck b716 || distinguishes numericPairs b716 || distinguishes (singletonReturnKey 10) b716) = true := by
  rw [baseline716, Bool.true_or]

def b717 : Bucket := ([978, 182, 380], [[6, 5, 5, 4, 4, 4, 1]])

private theorem hs717 : b717.2.all (fun w => decide (numericShortKey w = b717.1)) = true := by decide +kernel

private theorem baseline717 : (mixedCheck b717 || distinguishes numericPairs b717) = true := by
  rw [show mixedCheck b717 = true from (numericMixedCheck_eq b717).symm.trans (by decide +kernel : numericMixedCheck b717 = true), Bool.true_or]

private theorem pass717 : (mixedCheck b717 || distinguishes numericPairs b717 || distinguishes (singletonReturnKey 10) b717) = true := by
  rw [baseline717, Bool.true_or]

def b718 : Bucket := ([978, 204, 464], [[8, 3, 3, 3, 3, 3, 3, 2, 1]])

private theorem hs718 : b718.2.all (fun w => decide (numericShortKey w = b718.1)) = true := by decide +kernel

private theorem baseline718 : (mixedCheck b718 || distinguishes numericPairs b718) = true := by
  rw [show mixedCheck b718 = true from (numericMixedCheck_eq b718).symm.trans (by decide +kernel : numericMixedCheck b718 = true), Bool.true_or]

private theorem pass718 : (mixedCheck b718 || distinguishes numericPairs b718 || distinguishes (singletonReturnKey 10) b718) = true := by
  rw [baseline718, Bool.true_or]

def b719 : Bucket := ([980, 192, 404], [[5, 4, 4, 4, 3, 3, 2, 2, 2]])

private theorem hs719 : b719.2.all (fun w => decide (numericShortKey w = b719.1)) = true := by decide +kernel

private theorem baseline719 : (mixedCheck b719 || distinguishes numericPairs b719) = true := by
  rw [show mixedCheck b719 = true from (numericMixedCheck_eq b719).symm.trans (by decide +kernel : numericMixedCheck b719 = true), Bool.true_or]

private theorem pass719 : (mixedCheck b719 || distinguishes numericPairs b719 || distinguishes (singletonReturnKey 10) b719) = true := by
  rw [baseline719, Bool.true_or]

def b720 : Bucket := ([980, 200, 420], [[5, 5, 5, 4, 2, 2, 2, 2, 2]])

private theorem hs720 : b720.2.all (fun w => decide (numericShortKey w = b720.1)) = true := by decide +kernel

private theorem baseline720 : (mixedCheck b720 || distinguishes numericPairs b720) = true := by
  rw [show mixedCheck b720 = true from (numericMixedCheck_eq b720).symm.trans (by decide +kernel : numericMixedCheck b720 = true), Bool.true_or]

private theorem pass720 : (mixedCheck b720 || distinguishes numericPairs b720 || distinguishes (singletonReturnKey 10) b720) = true := by
  rw [baseline720, Bool.true_or]

def b721 : Bucket := ([980, 210, 470], [[6, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs721 : b721.2.all (fun w => decide (numericShortKey w = b721.1)) = true := by decide +kernel

private theorem baseline721 : (mixedCheck b721 || distinguishes numericPairs b721) = true := by
  rw [show mixedCheck b721 = true from (numericMixedCheck_eq b721).symm.trans (by decide +kernel : numericMixedCheck b721 = true), Bool.true_or]

private theorem pass721 : (mixedCheck b721 || distinguishes numericPairs b721 || distinguishes (singletonReturnKey 10) b721) = true := by
  rw [baseline721, Bool.true_or]

def b722 : Bucket := ([980, 224, 476], [[8, 8, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs722 : b722.2.all (fun w => decide (numericShortKey w = b722.1)) = true := by decide +kernel

private theorem baseline722 : (mixedCheck b722 || distinguishes numericPairs b722) = true := by
  rw [show mixedCheck b722 = true from (numericMixedCheck_eq b722).symm.trans (by decide +kernel : numericMixedCheck b722 = true), Bool.true_or]

private theorem pass722 : (mixedCheck b722 || distinguishes numericPairs b722 || distinguishes (singletonReturnKey 10) b722) = true := by
  rw [baseline722, Bool.true_or]

def b723 : Bucket := ([980, 226, 520], [[9, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs723 : b723.2.all (fun w => decide (numericShortKey w = b723.1)) = true := by decide +kernel

private theorem baseline723 : (mixedCheck b723 || distinguishes numericPairs b723) = true := by
  rw [show mixedCheck b723 = true from (numericMixedCheck_eq b723).symm.trans (by decide +kernel : numericMixedCheck b723 = true), Bool.true_or]

private theorem pass723 : (mixedCheck b723 || distinguishes numericPairs b723 || distinguishes (singletonReturnKey 10) b723) = true := by
  rw [baseline723, Bool.true_or]

def b724 : Bucket := ([981, 189, 407], [[7, 4, 3, 3, 3, 3, 3, 3]])

private theorem hs724 : b724.2.all (fun w => decide (numericShortKey w = b724.1)) = true := by decide +kernel

private theorem baseline724 : (mixedCheck b724 || distinguishes numericPairs b724) = true := by
  rw [show mixedCheck b724 = true from (numericMixedCheck_eq b724).symm.trans (by decide +kernel : numericMixedCheck b724 = true), Bool.true_or]

private theorem pass724 : (mixedCheck b724 || distinguishes numericPairs b724 || distinguishes (singletonReturnKey 10) b724) = true := by
  rw [baseline724, Bool.true_or]

def b725 : Bucket := ([982, 189, 401], [[5, 4, 4, 4, 3, 3, 3, 2, 1]])

private theorem hs725 : b725.2.all (fun w => decide (numericShortKey w = b725.1)) = true := by decide +kernel

private theorem baseline725 : (mixedCheck b725 || distinguishes numericPairs b725) = true := by
  rw [show mixedCheck b725 = true from (numericMixedCheck_eq b725).symm.trans (by decide +kernel : numericMixedCheck b725 = true), Bool.true_or]

private theorem pass725 : (mixedCheck b725 || distinguishes numericPairs b725 || distinguishes (singletonReturnKey 10) b725) = true := by
  rw [baseline725, Bool.true_or]

def b726 : Bucket := ([983, 190, 401], [[5, 4, 4, 4, 4, 3, 2, 2, 1]])

private theorem hs726 : b726.2.all (fun w => decide (numericShortKey w = b726.1)) = true := by decide +kernel

private theorem baseline726 : (mixedCheck b726 || distinguishes numericPairs b726) = true := by
  rw [show mixedCheck b726 = true from (numericMixedCheck_eq b726).symm.trans (by decide +kernel : numericMixedCheck b726 = true), Bool.true_or]

private theorem pass726 : (mixedCheck b726 || distinguishes numericPairs b726 || distinguishes (singletonReturnKey 10) b726) = true := by
  rw [baseline726, Bool.true_or]

def b727 : Bucket := ([985, 207, 473], [[8, 3, 3, 3, 3, 3, 2, 2, 2]])

private theorem hs727 : b727.2.all (fun w => decide (numericShortKey w = b727.1)) = true := by decide +kernel

private theorem baseline727 : (mixedCheck b727 || distinguishes numericPairs b727) = true := by
  rw [show mixedCheck b727 = true from (numericMixedCheck_eq b727).symm.trans (by decide +kernel : numericMixedCheck b727 = true), Bool.true_or]

private theorem pass727 : (mixedCheck b727 || distinguishes numericPairs b727 || distinguishes (singletonReturnKey 10) b727) = true := by
  rw [baseline727, Bool.true_or]

def b728 : Bucket := ([985, 210, 433], [[5, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs728 : b728.2.all (fun w => decide (numericShortKey w = b728.1)) = true := by decide +kernel

private theorem baseline728 : (mixedCheck b728 || distinguishes numericPairs b728) = true := by
  rw [show mixedCheck b728 = true from (numericMixedCheck_eq b728).symm.trans (by decide +kernel : numericMixedCheck b728 = true), Bool.true_or]

private theorem pass728 : (mixedCheck b728 || distinguishes numericPairs b728 || distinguishes (singletonReturnKey 10) b728) = true := by
  rw [baseline728, Bool.true_or]

def b729 : Bucket := ([986, 195, 419], [[5, 5, 5, 5, 3, 3, 1, 1, 1]])

private theorem hs729 : b729.2.all (fun w => decide (numericShortKey w = b729.1)) = true := by decide +kernel

private theorem baseline729 : (mixedCheck b729 || distinguishes numericPairs b729) = true := by
  rw [show mixedCheck b729 = true from (numericMixedCheck_eq b729).symm.trans (by decide +kernel : numericMixedCheck b729 = true), Bool.true_or]

private theorem pass729 : (mixedCheck b729 || distinguishes numericPairs b729 || distinguishes (singletonReturnKey 10) b729) = true := by
  rw [baseline729, Bool.true_or]

def b730 : Bucket := ([986, 205, 440], [[5, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs730 : b730.2.all (fun w => decide (numericShortKey w = b730.1)) = true := by decide +kernel

private theorem baseline730 : (mixedCheck b730 || distinguishes numericPairs b730) = true := by
  rw [show mixedCheck b730 = true from (numericMixedCheck_eq b730).symm.trans (by decide +kernel : numericMixedCheck b730 = true), Bool.true_or]

private theorem pass730 : (mixedCheck b730 || distinguishes numericPairs b730 || distinguishes (singletonReturnKey 10) b730) = true := by
  rw [baseline730, Bool.true_or]

def b731 : Bucket := ([989, 215, 499], [[8, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs731 : b731.2.all (fun w => decide (numericShortKey w = b731.1)) = true := by decide +kernel

private theorem baseline731 : (mixedCheck b731 || distinguishes numericPairs b731) = true := by
  rw [show mixedCheck b731 = true from (numericMixedCheck_eq b731).symm.trans (by decide +kernel : numericMixedCheck b731 = true), Bool.true_or]

private theorem pass731 : (mixedCheck b731 || distinguishes numericPairs b731 || distinguishes (singletonReturnKey 10) b731) = true := by
  rw [baseline731, Bool.true_or]

def b732 : Bucket := ([990, 213, 474], [[7, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs732 : b732.2.all (fun w => decide (numericShortKey w = b732.1)) = true := by decide +kernel

private theorem baseline732 : (mixedCheck b732 || distinguishes numericPairs b732) = true := by
  rw [show mixedCheck b732 = true from (numericMixedCheck_eq b732).symm.trans (by decide +kernel : numericMixedCheck b732 = true), Bool.true_or]

private theorem pass732 : (mixedCheck b732 || distinguishes numericPairs b732 || distinguishes (singletonReturnKey 10) b732) = true := by
  rw [baseline732, Bool.true_or]

def b733 : Bucket := ([991, 203, 462], [[7, 3, 3, 3, 3, 2, 2, 2, 2, 2]])

private theorem hs733 : b733.2.all (fun w => decide (numericShortKey w = b733.1)) = true := by decide +kernel

private theorem baseline733 : (mixedCheck b733 || distinguishes numericPairs b733) = true := by
  rw [show mixedCheck b733 = true from (numericMixedCheck_eq b733).symm.trans (by decide +kernel : numericMixedCheck b733 = true), Bool.true_or]

private theorem pass733 : (mixedCheck b733 || distinguishes numericPairs b733 || distinguishes (singletonReturnKey 10) b733) = true := by
  rw [baseline733, Bool.true_or]

def b734 : Bucket := ([991, 219, 490], [[6, 6, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs734 : b734.2.all (fun w => decide (numericShortKey w = b734.1)) = true := by decide +kernel

private theorem baseline734 : (mixedCheck b734 || distinguishes numericPairs b734) = true := by
  rw [show mixedCheck b734 = true from (numericMixedCheck_eq b734).symm.trans (by decide +kernel : numericMixedCheck b734 = true), Bool.true_or]

private theorem pass734 : (mixedCheck b734 || distinguishes numericPairs b734 || distinguishes (singletonReturnKey 10) b734) = true := by
  rw [baseline734, Bool.true_or]

def b735 : Bucket := ([992, 200, 439], [[5, 4, 4, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs735 : b735.2.all (fun w => decide (numericShortKey w = b735.1)) = true := by decide +kernel

private theorem baseline735 : (mixedCheck b735 || distinguishes numericPairs b735) = true := by
  rw [show mixedCheck b735 = true from (numericMixedCheck_eq b735).symm.trans (by decide +kernel : numericMixedCheck b735 = true), Bool.true_or]

private theorem pass735 : (mixedCheck b735 || distinguishes numericPairs b735 || distinguishes (singletonReturnKey 10) b735) = true := by
  rw [baseline735, Bool.true_or]

def b736 : Bucket := ([992, 202, 441], [[5, 5, 4, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs736 : b736.2.all (fun w => decide (numericShortKey w = b736.1)) = true := by decide +kernel

private theorem baseline736 : (mixedCheck b736 || distinguishes numericPairs b736) = true := by
  rw [show mixedCheck b736 = true from (numericMixedCheck_eq b736).symm.trans (by decide +kernel : numericMixedCheck b736 = true), Bool.true_or]

private theorem pass736 : (mixedCheck b736 || distinguishes numericPairs b736 || distinguishes (singletonReturnKey 10) b736) = true := by
  rw [baseline736, Bool.true_or]

def b737 : Bucket := ([994, 185, 399], [[6, 4, 4, 4, 4, 4, 2, 1]])

private theorem hs737 : b737.2.all (fun w => decide (numericShortKey w = b737.1)) = true := by decide +kernel

private theorem baseline737 : (mixedCheck b737 || distinguishes numericPairs b737) = true := by
  rw [show mixedCheck b737 = true from (numericMixedCheck_eq b737).symm.trans (by decide +kernel : numericMixedCheck b737 = true), Bool.true_or]

private theorem pass737 : (mixedCheck b737 || distinguishes numericPairs b737 || distinguishes (singletonReturnKey 10) b737) = true := by
  rw [baseline737, Bool.true_or]

def b738 : Bucket := ([994, 189, 404], [[6, 6, 6, 6, 2, 1, 1, 1]])

private theorem hs738 : b738.2.all (fun w => decide (numericShortKey w = b738.1)) = true := by decide +kernel

private theorem baseline738 : (mixedCheck b738 || distinguishes numericPairs b738) = true := by
  rw [show mixedCheck b738 = true from (numericMixedCheck_eq b738).symm.trans (by decide +kernel : numericMixedCheck b738 = true), Bool.true_or]

private theorem pass738 : (mixedCheck b738 || distinguishes numericPairs b738 || distinguishes (singletonReturnKey 10) b738) = true := by
  rw [baseline738, Bool.true_or]

def b739 : Bucket := ([994, 211, 442], [[6, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs739 : b739.2.all (fun w => decide (numericShortKey w = b739.1)) = true := by decide +kernel

private theorem baseline739 : (mixedCheck b739 || distinguishes numericPairs b739) = true := by
  rw [show mixedCheck b739 = true from (numericMixedCheck_eq b739).symm.trans (by decide +kernel : numericMixedCheck b739 = true), Bool.true_or]

private theorem pass739 : (mixedCheck b739 || distinguishes numericPairs b739 || distinguishes (singletonReturnKey 10) b739) = true := by
  rw [baseline739, Bool.true_or]

def b740 : Bucket := ([994, 216, 446], [[6, 6, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs740 : b740.2.all (fun w => decide (numericShortKey w = b740.1)) = true := by decide +kernel

private theorem baseline740 : (mixedCheck b740 || distinguishes numericPairs b740) = true := by
  rw [show mixedCheck b740 = true from (numericMixedCheck_eq b740).symm.trans (by decide +kernel : numericMixedCheck b740 = true), Bool.true_or]

private theorem pass740 : (mixedCheck b740 || distinguishes numericPairs b740 || distinguishes (singletonReturnKey 10) b740) = true := by
  rw [baseline740, Bool.true_or]

def b741 : Bucket := ([994, 228, 508], [[10, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs741 : b741.2.all (fun w => decide (numericShortKey w = b741.1)) = true := by decide +kernel

private theorem baseline741 : (mixedCheck b741 || distinguishes numericPairs b741) = true := by
  rw [show mixedCheck b741 = true from (numericMixedCheck_eq b741).symm.trans (by decide +kernel : numericMixedCheck b741 = true), Bool.true_or]

private theorem pass741 : (mixedCheck b741 || distinguishes numericPairs b741 || distinguishes (singletonReturnKey 10) b741) = true := by
  rw [baseline741, Bool.true_or]

def b742 : Bucket := ([995, 210, 445], [[5, 4, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs742 : b742.2.all (fun w => decide (numericShortKey w = b742.1)) = true := by decide +kernel

private theorem baseline742 : (mixedCheck b742 || distinguishes numericPairs b742) = true := by
  rw [show mixedCheck b742 = true from (numericMixedCheck_eq b742).symm.trans (by decide +kernel : numericMixedCheck b742 = true), Bool.true_or]

private theorem pass742 : (mixedCheck b742 || distinguishes numericPairs b742 || distinguishes (singletonReturnKey 10) b742) = true := by
  rw [baseline742, Bool.true_or]

def b743 : Bucket := ([995, 215, 470], [[7, 7, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs743 : b743.2.all (fun w => decide (numericShortKey w = b743.1)) = true := by decide +kernel

private theorem baseline743 : (mixedCheck b743 || distinguishes numericPairs b743) = true := by
  rw [show mixedCheck b743 = true from (numericMixedCheck_eq b743).symm.trans (by decide +kernel : numericMixedCheck b743 = true), Bool.true_or]

private theorem pass743 : (mixedCheck b743 || distinguishes numericPairs b743 || distinguishes (singletonReturnKey 10) b743) = true := by
  rw [baseline743, Bool.true_or]

def b744 : Bucket := ([995, 221, 499], [[10, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs744 : b744.2.all (fun w => decide (numericShortKey w = b744.1)) = true := by decide +kernel

private theorem baseline744 : (mixedCheck b744 || distinguishes numericPairs b744) = true := by
  rw [show mixedCheck b744 = true from (numericMixedCheck_eq b744).symm.trans (by decide +kernel : numericMixedCheck b744 = true), Bool.true_or]

private theorem pass744 : (mixedCheck b744 || distinguishes numericPairs b744 || distinguishes (singletonReturnKey 10) b744) = true := by
  rw [baseline744, Bool.true_or]

def b745 : Bucket := ([996, 207, 451], [[5, 5, 5, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs745 : b745.2.all (fun w => decide (numericShortKey w = b745.1)) = true := by decide +kernel

private theorem baseline745 : (mixedCheck b745 || distinguishes numericPairs b745) = true := by
  rw [show mixedCheck b745 = true from (numericMixedCheck_eq b745).symm.trans (by decide +kernel : numericMixedCheck b745 = true), Bool.true_or]

private theorem pass745 : (mixedCheck b745 || distinguishes numericPairs b745 || distinguishes (singletonReturnKey 10) b745) = true := by
  rw [baseline745, Bool.true_or]

def b746 : Bucket := ([996, 213, 463], [[5, 5, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs746 : b746.2.all (fun w => decide (numericShortKey w = b746.1)) = true := by decide +kernel

private theorem baseline746 : (mixedCheck b746 || distinguishes numericPairs b746) = true := by
  rw [show mixedCheck b746 = true from (numericMixedCheck_eq b746).symm.trans (by decide +kernel : numericMixedCheck b746 = true), Bool.true_or]

private theorem pass746 : (mixedCheck b746 || distinguishes numericPairs b746 || distinguishes (singletonReturnKey 10) b746) = true := by
  rw [baseline746, Bool.true_or]

def b747 : Bucket := ([997, 208, 479], [[6, 4, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs747 : b747.2.all (fun w => decide (numericShortKey w = b747.1)) = true := by decide +kernel

private theorem baseline747 : (mixedCheck b747 || distinguishes numericPairs b747) = true := by
  rw [show mixedCheck b747 = true from (numericMixedCheck_eq b747).symm.trans (by decide +kernel : numericMixedCheck b747 = true), Bool.true_or]

private theorem pass747 : (mixedCheck b747 || distinguishes numericPairs b747 || distinguishes (singletonReturnKey 10) b747) = true := by
  rw [baseline747, Bool.true_or]

def b748 : Bucket := ([997, 211, 481], [[6, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs748 : b748.2.all (fun w => decide (numericShortKey w = b748.1)) = true := by decide +kernel

private theorem baseline748 : (mixedCheck b748 || distinguishes numericPairs b748) = true := by
  rw [show mixedCheck b748 = true from (numericMixedCheck_eq b748).symm.trans (by decide +kernel : numericMixedCheck b748 = true), Bool.true_or]

private theorem pass748 : (mixedCheck b748 || distinguishes numericPairs b748 || distinguishes (singletonReturnKey 10) b748) = true := by
  rw [baseline748, Bool.true_or]

def b749 : Bucket := ([997, 216, 451], [[6, 6, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs749 : b749.2.all (fun w => decide (numericShortKey w = b749.1)) = true := by decide +kernel

private theorem baseline749 : (mixedCheck b749 || distinguishes numericPairs b749) = true := by
  rw [show mixedCheck b749 = true from (numericMixedCheck_eq b749).symm.trans (by decide +kernel : numericMixedCheck b749 = true), Bool.true_or]

private theorem pass749 : (mixedCheck b749 || distinguishes numericPairs b749 || distinguishes (singletonReturnKey 10) b749) = true := by
  rw [baseline749, Bool.true_or]

def b750 : Bucket := ([998, 195, 413], [[6, 6, 6, 5, 2, 2, 2]])

private theorem hs750 : b750.2.all (fun w => decide (numericShortKey w = b750.1)) = true := by decide +kernel

private theorem baseline750 : (mixedCheck b750 || distinguishes numericPairs b750) = true := by
  rw [show mixedCheck b750 = true from (numericMixedCheck_eq b750).symm.trans (by decide +kernel : numericMixedCheck b750 = true), Bool.true_or]

private theorem pass750 : (mixedCheck b750 || distinguishes numericPairs b750 || distinguishes (singletonReturnKey 10) b750) = true := by
  rw [baseline750, Bool.true_or]

def b751 : Bucket := ([999, 225, 502], [[8, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs751 : b751.2.all (fun w => decide (numericShortKey w = b751.1)) = true := by decide +kernel

private theorem baseline751 : (mixedCheck b751 || distinguishes numericPairs b751) = true := by
  rw [show mixedCheck b751 = true from (numericMixedCheck_eq b751).symm.trans (by decide +kernel : numericMixedCheck b751 = true), Bool.true_or]

private theorem pass751 : (mixedCheck b751 || distinguishes numericPairs b751 || distinguishes (singletonReturnKey 10) b751) = true := by
  rw [baseline751, Bool.true_or]

def b752 : Bucket := ([1001, 214, 460], [[6, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs752 : b752.2.all (fun w => decide (numericShortKey w = b752.1)) = true := by decide +kernel

private theorem baseline752 : (mixedCheck b752 || distinguishes numericPairs b752) = true := by
  rw [show mixedCheck b752 = true from (numericMixedCheck_eq b752).symm.trans (by decide +kernel : numericMixedCheck b752 = true), Bool.true_or]

private theorem pass752 : (mixedCheck b752 || distinguishes numericPairs b752 || distinguishes (singletonReturnKey 10) b752) = true := by
  rw [baseline752, Bool.true_or]

def b753 : Bucket := ([1001, 227, 513], [[10, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs753 : b753.2.all (fun w => decide (numericShortKey w = b753.1)) = true := by decide +kernel

private theorem baseline753 : (mixedCheck b753 || distinguishes numericPairs b753) = true := by
  rw [show mixedCheck b753 = true from (numericMixedCheck_eq b753).symm.trans (by decide +kernel : numericMixedCheck b753 = true), Bool.true_or]

private theorem pass753 : (mixedCheck b753 || distinguishes numericPairs b753 || distinguishes (singletonReturnKey 10) b753) = true := by
  rw [baseline753, Bool.true_or]

def b754 : Bucket := ([1003, 202, 448], [[5, 5, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs754 : b754.2.all (fun w => decide (numericShortKey w = b754.1)) = true := by decide +kernel

private theorem baseline754 : (mixedCheck b754 || distinguishes numericPairs b754) = true := by
  rw [show mixedCheck b754 = true from (numericMixedCheck_eq b754).symm.trans (by decide +kernel : numericMixedCheck b754 = true), Bool.true_or]

private theorem pass754 : (mixedCheck b754 || distinguishes numericPairs b754 || distinguishes (singletonReturnKey 10) b754) = true := by
  rw [baseline754, Bool.true_or]

def b755 : Bucket := ([1003, 227, 503], [[10, 8, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs755 : b755.2.all (fun w => decide (numericShortKey w = b755.1)) = true := by decide +kernel

private theorem baseline755 : (mixedCheck b755 || distinguishes numericPairs b755) = true := by
  rw [show mixedCheck b755 = true from (numericMixedCheck_eq b755).symm.trans (by decide +kernel : numericMixedCheck b755 = true), Bool.true_or]

private theorem pass755 : (mixedCheck b755 || distinguishes numericPairs b755 || distinguishes (singletonReturnKey 10) b755) = true := by
  rw [baseline755, Bool.true_or]

def b756 : Bucket := ([1005, 212, 457], [[5, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs756 : b756.2.all (fun w => decide (numericShortKey w = b756.1)) = true := by decide +kernel

private theorem baseline756 : (mixedCheck b756 || distinguishes numericPairs b756) = true := by
  rw [show mixedCheck b756 = true from (numericMixedCheck_eq b756).symm.trans (by decide +kernel : numericMixedCheck b756 = true), Bool.true_or]

private theorem pass756 : (mixedCheck b756 || distinguishes numericPairs b756 || distinguishes (singletonReturnKey 10) b756) = true := by
  rw [baseline756, Bool.true_or]

def b757 : Bucket := ([1005, 231, 513], [[11, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs757 : b757.2.all (fun w => decide (numericShortKey w = b757.1)) = true := by decide +kernel

private theorem baseline757 : (mixedCheck b757 || distinguishes numericPairs b757) = true := by
  rw [show mixedCheck b757 = true from (numericMixedCheck_eq b757).symm.trans (by decide +kernel : numericMixedCheck b757 = true), Bool.true_or]

private theorem pass757 : (mixedCheck b757 || distinguishes numericPairs b757 || distinguishes (singletonReturnKey 10) b757) = true := by
  rw [baseline757, Bool.true_or]

def b758 : Bucket := ([1005, 231, 535], [[10, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs758 : b758.2.all (fun w => decide (numericShortKey w = b758.1)) = true := by decide +kernel

private theorem baseline758 : (mixedCheck b758 || distinguishes numericPairs b758) = true := by
  rw [show mixedCheck b758 = true from (numericMixedCheck_eq b758).symm.trans (by decide +kernel : numericMixedCheck b758 = true), Bool.true_or]

private theorem pass758 : (mixedCheck b758 || distinguishes numericPairs b758 || distinguishes (singletonReturnKey 10) b758) = true := by
  rw [baseline758, Bool.true_or]

def b759 : Bucket := ([1006, 218, 502], [[7, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs759 : b759.2.all (fun w => decide (numericShortKey w = b759.1)) = true := by decide +kernel

private theorem baseline759 : (mixedCheck b759 || distinguishes numericPairs b759) = true := by
  rw [show mixedCheck b759 = true from (numericMixedCheck_eq b759).symm.trans (by decide +kernel : numericMixedCheck b759 = true), Bool.true_or]

private theorem pass759 : (mixedCheck b759 || distinguishes numericPairs b759 || distinguishes (singletonReturnKey 10) b759) = true := by
  rw [baseline759, Bool.true_or]

def b760 : Bucket := ([1007, 201, 461], [[6, 3, 3, 3, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs760 : b760.2.all (fun w => decide (numericShortKey w = b760.1)) = true := by decide +kernel

private theorem baseline760 : (mixedCheck b760 || distinguishes numericPairs b760) = true := by
  rw [show mixedCheck b760 = true from (numericMixedCheck_eq b760).symm.trans (by decide +kernel : numericMixedCheck b760 = true), Bool.true_or]

private theorem pass760 : (mixedCheck b760 || distinguishes numericPairs b760 || distinguishes (singletonReturnKey 10) b760) = true := by
  rw [baseline760, Bool.true_or]

def b761 : Bucket := ([1007, 215, 486], [[6, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs761 : b761.2.all (fun w => decide (numericShortKey w = b761.1)) = true := by decide +kernel

private theorem baseline761 : (mixedCheck b761 || distinguishes numericPairs b761) = true := by
  rw [show mixedCheck b761 = true from (numericMixedCheck_eq b761).symm.trans (by decide +kernel : numericMixedCheck b761 = true), Bool.true_or]

private theorem pass761 : (mixedCheck b761 || distinguishes numericPairs b761 || distinguishes (singletonReturnKey 10) b761) = true := by
  rw [baseline761, Bool.true_or]

def b762 : Bucket := ([1008, 202, 468], [[7, 3, 3, 3, 3, 3, 3, 2, 1, 1]])

private theorem hs762 : b762.2.all (fun w => decide (numericShortKey w = b762.1)) = true := by decide +kernel

private theorem baseline762 : (mixedCheck b762 || distinguishes numericPairs b762) = true := by
  rw [show mixedCheck b762 = true from (numericMixedCheck_eq b762).symm.trans (by decide +kernel : numericMixedCheck b762 = true), Bool.true_or]

private theorem pass762 : (mixedCheck b762 || distinguishes numericPairs b762 || distinguishes (singletonReturnKey 10) b762) = true := by
  rw [baseline762, Bool.true_or]

def b763 : Bucket := ([1008, 207, 451], [[5, 5, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs763 : b763.2.all (fun w => decide (numericShortKey w = b763.1)) = true := by decide +kernel

private theorem baseline763 : (mixedCheck b763 || distinguishes numericPairs b763) = true := by
  rw [show mixedCheck b763 = true from (numericMixedCheck_eq b763).symm.trans (by decide +kernel : numericMixedCheck b763 = true), Bool.true_or]

private theorem pass763 : (mixedCheck b763 || distinguishes numericPairs b763 || distinguishes (singletonReturnKey 10) b763) = true := by
  rw [baseline763, Bool.true_or]

def b764 : Bucket := ([1009, 219, 508], [[9, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs764 : b764.2.all (fun w => decide (numericShortKey w = b764.1)) = true := by decide +kernel

private theorem baseline764 : (mixedCheck b764 || distinguishes numericPairs b764) = true := by
  rw [show mixedCheck b764 = true from (numericMixedCheck_eq b764).symm.trans (by decide +kernel : numericMixedCheck b764 = true), Bool.true_or]

private theorem pass764 : (mixedCheck b764 || distinguishes numericPairs b764 || distinguishes (singletonReturnKey 10) b764) = true := by
  rw [baseline764, Bool.true_or]

def b765 : Bucket := ([1010, 186, 393], [[6, 5, 5, 5, 4, 3, 1]])

private theorem hs765 : b765.2.all (fun w => decide (numericShortKey w = b765.1)) = true := by decide +kernel

private theorem baseline765 : (mixedCheck b765 || distinguishes numericPairs b765) = true := by
  rw [show mixedCheck b765 = true from (numericMixedCheck_eq b765).symm.trans (by decide +kernel : numericMixedCheck b765 = true), Bool.true_or]

private theorem pass765 : (mixedCheck b765 || distinguishes numericPairs b765 || distinguishes (singletonReturnKey 10) b765) = true := by
  rw [baseline765, Bool.true_or]

def b766 : Bucket := ([1010, 195, 428], [[5, 5, 5, 4, 4, 3, 1, 1, 1]])

private theorem hs766 : b766.2.all (fun w => decide (numericShortKey w = b766.1)) = true := by decide +kernel

private theorem baseline766 : (mixedCheck b766 || distinguishes numericPairs b766) = true := by
  rw [show mixedCheck b766 = true from (numericMixedCheck_eq b766).symm.trans (by decide +kernel : numericMixedCheck b766 = true), Bool.true_or]

private theorem pass766 : (mixedCheck b766 || distinguishes numericPairs b766 || distinguishes (singletonReturnKey 10) b766) = true := by
  rw [baseline766, Bool.true_or]

def b767 : Bucket := ([1011, 188, 407], [[6, 4, 4, 4, 4, 3, 3, 1]])

private theorem hs767 : b767.2.all (fun w => decide (numericShortKey w = b767.1)) = true := by decide +kernel

private theorem baseline767 : (mixedCheck b767 || distinguishes numericPairs b767) = true := by
  rw [show mixedCheck b767 = true from (numericMixedCheck_eq b767).symm.trans (by decide +kernel : numericMixedCheck b767 = true), Bool.true_or]

private theorem pass767 : (mixedCheck b767 || distinguishes numericPairs b767 || distinguishes (singletonReturnKey 10) b767) = true := by
  rw [baseline767, Bool.true_or]

def chunk11 : List Bucket := [b704, b705, b706, b707, b708, b709, b710, b711, b712, b713, b714, b715, b716, b717, b718, b719, b720, b721, b722, b723, b724, b725, b726, b727, b728, b729, b730, b731, b732, b733, b734, b735, b736, b737, b738, b739, b740, b741, b742, b743, b744, b745, b746, b747, b748, b749, b750, b751, b752, b753, b754, b755, b756, b757, b758, b759, b760, b761, b762, b763, b764, b765, b766, b767]

theorem chunk11_checks : chunk11.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnKey 10) g) = true := by
  simp only [chunk11, List.all_cons, List.all_nil, Bool.true_and, pass704, pass705, pass706, pass707, pass708, pass709, pass710, pass711, pass712, pass713, pass714, pass715, pass716, pass717, pass718, pass719, pass720, pass721, pass722, pass723, pass724, pass725, pass726, pass727, pass728, pass729, pass730, pass731, pass732, pass733, pass734, pass735, pass736, pass737, pass738, pass739, pass740, pass741, pass742, pass743, pass744, pass745, pass746, pass747, pass748, pass749, pass750, pass751, pass752, pass753, pass754, pass755, pass756, pass757, pass758, pass759, pass760, pass761, pass762, pass763, pass764, pass765, pass766, pass767]

theorem chunk11_keys : chunk11.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk11, List.all_cons, List.all_nil, Bool.true_and, hs704, hs705, hs706, hs707, hs708, hs709, hs710, hs711, hs712, hs713, hs714, hs715, hs716, hs717, hs718, hs719, hs720, hs721, hs722, hs723, hs724, hs725, hs726, hs727, hs728, hs729, hs730, hs731, hs732, hs733, hs734, hs735, hs736, hs737, hs738, hs739, hs740, hs741, hs742, hs743, hs744, hs745, hs746, hs747, hs748, hs749, hs750, hs751, hs752, hs753, hs754, hs755, hs756, hs757, hs758, hs759, hs760, hs761, hs762, hs763, hs764, hs765, hs766, hs767]

end AllDiagrams.NumericCompact29
