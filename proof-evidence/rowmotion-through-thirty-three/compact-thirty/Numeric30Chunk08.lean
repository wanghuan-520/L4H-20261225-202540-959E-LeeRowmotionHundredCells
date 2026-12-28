import PeriodPrefix

namespace AllDiagrams.NumericCompact30

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b512 : Bucket := ([855, 208, 411], [[4, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs512 : b512.2.all (fun w => decide (numericShortKey w = b512.1)) = true := by decide +kernel

private theorem pass512 : (mixedCheck b512 || distinguishes numericPairs b512) = true := by
  rw [show mixedCheck b512 = true from (numericMixedCheck_eq b512).symm.trans (by decide +kernel : numericMixedCheck b512 = true), Bool.true_or]

def b513 : Bucket := ([856, 226, 434], [[9, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs513 : b513.2.all (fun w => decide (numericShortKey w = b513.1)) = true := by decide +kernel

private theorem pass513 : (mixedCheck b513 || distinguishes numericPairs b513) = true := by
  rw [show mixedCheck b513 = true from (numericMixedCheck_eq b513).symm.trans (by decide +kernel : numericMixedCheck b513 = true), Bool.true_or]

def b514 : Bucket := ([858, 193, 372], [[6, 6, 6, 5, 4, 3]])

private theorem hs514 : b514.2.all (fun w => decide (numericShortKey w = b514.1)) = true := by decide +kernel

private theorem pass514 : (mixedCheck b514 || distinguishes numericPairs b514) = true := by
  rw [show mixedCheck b514 = true from (numericMixedCheck_eq b514).symm.trans (by decide +kernel : numericMixedCheck b514 = true), Bool.true_or]

def b515 : Bucket := ([860, 214, 435], [[7, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs515 : b515.2.all (fun w => decide (numericShortKey w = b515.1)) = true := by decide +kernel

private theorem pass515 : (mixedCheck b515 || distinguishes numericPairs b515) = true := by
  rw [show mixedCheck b515 = true from (numericMixedCheck_eq b515).symm.trans (by decide +kernel : numericMixedCheck b515 = true), Bool.true_or]

def b516 : Bucket := ([860, 215, 430], [[7, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs516 : b516.2.all (fun w => decide (numericShortKey w = b516.1)) = true := by decide +kernel

private theorem pass516 : (mixedCheck b516 || distinguishes numericPairs b516) = true := by
  rw [show mixedCheck b516 = true from (numericMixedCheck_eq b516).symm.trans (by decide +kernel : numericMixedCheck b516 = true), Bool.true_or]

def b517 : Bucket := ([861, 189, 370], [[5, 5, 5, 5, 5, 3, 1, 1]])

private theorem hs517 : b517.2.all (fun w => decide (numericShortKey w = b517.1)) = true := by decide +kernel

private theorem pass517 : (mixedCheck b517 || distinguishes numericPairs b517) = true := by
  rw [show mixedCheck b517 = true from (numericMixedCheck_eq b517).symm.trans (by decide +kernel : numericMixedCheck b517 = true), Bool.true_or]

def b518 : Bucket := ([861, 216, 423], [[4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs518 : b518.2.all (fun w => decide (numericShortKey w = b518.1)) = true := by decide +kernel

private theorem pass518 : (mixedCheck b518 || distinguishes numericPairs b518) = true := by
  rw [show mixedCheck b518 = true from (numericMixedCheck_eq b518).symm.trans (by decide +kernel : numericMixedCheck b518 = true), Bool.true_or]

def b519 : Bucket := ([861, 216, 428], [[4, 4, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs519 : b519.2.all (fun w => decide (numericShortKey w = b519.1)) = true := by decide +kernel

private theorem pass519 : (mixedCheck b519 || distinguishes numericPairs b519) = true := by
  rw [show mixedCheck b519 = true from (numericMixedCheck_eq b519).symm.trans (by decide +kernel : numericMixedCheck b519 = true), Bool.true_or]

def b520 : Bucket := ([865, 199, 410], [[6, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs520 : b520.2.all (fun w => decide (numericShortKey w = b520.1)) = true := by decide +kernel

private theorem pass520 : (mixedCheck b520 || distinguishes numericPairs b520) = true := by
  rw [show mixedCheck b520 = true from (numericMixedCheck_eq b520).symm.trans (by decide +kernel : numericMixedCheck b520 = true), Bool.true_or]

def b521 : Bucket := ([865, 207, 422], [[4, 4, 4, 4, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs521 : b521.2.all (fun w => decide (numericShortKey w = b521.1)) = true := by decide +kernel

private theorem pass521 : (mixedCheck b521 || distinguishes numericPairs b521) = true := by
  rw [show mixedCheck b521 = true from (numericMixedCheck_eq b521).symm.trans (by decide +kernel : numericMixedCheck b521 = true), Bool.true_or]

def b522 : Bucket := ([866, 190, 374], [[5, 5, 5, 5, 4, 4, 1, 1]])

private theorem hs522 : b522.2.all (fun w => decide (numericShortKey w = b522.1)) = true := by decide +kernel

private theorem pass522 : (mixedCheck b522 || distinguishes numericPairs b522) = true := by
  rw [show mixedCheck b522 = true from (numericMixedCheck_eq b522).symm.trans (by decide +kernel : numericMixedCheck b522 = true), Bool.true_or]

def b523 : Bucket := ([867, 204, 412], [[4, 4, 4, 4, 4, 3, 2, 2, 1, 1, 1]])

private theorem hs523 : b523.2.all (fun w => decide (numericShortKey w = b523.1)) = true := by decide +kernel

private theorem pass523 : (mixedCheck b523 || distinguishes numericPairs b523) = true := by
  rw [show mixedCheck b523 = true from (numericMixedCheck_eq b523).symm.trans (by decide +kernel : numericMixedCheck b523 = true), Bool.true_or]

def b524 : Bucket := ([869, 208, 420], [[4, 4, 4, 4, 4, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs524 : b524.2.all (fun w => decide (numericShortKey w = b524.1)) = true := by decide +kernel

private theorem pass524 : (mixedCheck b524 || distinguishes numericPairs b524) = true := by
  rw [show mixedCheck b524 = true from (numericMixedCheck_eq b524).symm.trans (by decide +kernel : numericMixedCheck b524 = true), Bool.true_or]

def b525 : Bucket := ([871, 225, 435], [[8, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs525 : b525.2.all (fun w => decide (numericShortKey w = b525.1)) = true := by decide +kernel

private theorem pass525 : (mixedCheck b525 || distinguishes numericPairs b525) = true := by
  rw [show mixedCheck b525 = true from (numericMixedCheck_eq b525).symm.trans (by decide +kernel : numericMixedCheck b525 = true), Bool.true_or]

def b526 : Bucket := ([873, 198, 406], [[5, 3, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs526 : b526.2.all (fun w => decide (numericShortKey w = b526.1)) = true := by decide +kernel

private theorem pass526 : (mixedCheck b526 || distinguishes numericPairs b526) = true := by
  rw [show mixedCheck b526 = true from (numericMixedCheck_eq b526).symm.trans (by decide +kernel : numericMixedCheck b526 = true), Bool.true_or]

def b527 : Bucket := ([873, 202, 410], [[4, 4, 4, 3, 3, 3, 2, 2, 2, 2, 1]])

private theorem hs527 : b527.2.all (fun w => decide (numericShortKey w = b527.1)) = true := by decide +kernel

private theorem pass527 : (mixedCheck b527 || distinguishes numericPairs b527) = true := by
  rw [show mixedCheck b527 = true from (numericMixedCheck_eq b527).symm.trans (by decide +kernel : numericMixedCheck b527 = true), Bool.true_or]

def b528 : Bucket := ([874, 201, 410], [[4, 4, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs528 : b528.2.all (fun w => decide (numericShortKey w = b528.1)) = true := by decide +kernel

private theorem pass528 : (mixedCheck b528 || distinguishes numericPairs b528) = true := by
  rw [show mixedCheck b528 = true from (numericMixedCheck_eq b528).symm.trans (by decide +kernel : numericMixedCheck b528 = true), Bool.true_or]

def b529 : Bucket := ([874, 212, 436], [[5, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs529 : b529.2.all (fun w => decide (numericShortKey w = b529.1)) = true := by decide +kernel

private theorem pass529 : (mixedCheck b529 || distinguishes numericPairs b529) = true := by
  rw [show mixedCheck b529 = true from (numericMixedCheck_eq b529).symm.trans (by decide +kernel : numericMixedCheck b529 = true), Bool.true_or]

def b530 : Bucket := ([875, 200, 420], [[7, 3, 3, 3, 3, 3, 3, 3, 2]])

private theorem hs530 : b530.2.all (fun w => decide (numericShortKey w = b530.1)) = true := by decide +kernel

private theorem pass530 : (mixedCheck b530 || distinguishes numericPairs b530) = true := by
  rw [show mixedCheck b530 = true from (numericMixedCheck_eq b530).symm.trans (by decide +kernel : numericMixedCheck b530 = true), Bool.true_or]

def b531 : Bucket := ([875, 203, 416], [[4, 4, 4, 4, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs531 : b531.2.all (fun w => decide (numericShortKey w = b531.1)) = true := by decide +kernel

private theorem pass531 : (mixedCheck b531 || distinguishes numericPairs b531) = true := by
  rw [show mixedCheck b531 = true from (numericMixedCheck_eq b531).symm.trans (by decide +kernel : numericMixedCheck b531 = true), Bool.true_or]

def b532 : Bucket := ([875, 218, 431], [[4, 4, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs532 : b532.2.all (fun w => decide (numericShortKey w = b532.1)) = true := by decide +kernel

private theorem pass532 : (mixedCheck b532 || distinguishes numericPairs b532) = true := by
  rw [show mixedCheck b532 = true from (numericMixedCheck_eq b532).symm.trans (by decide +kernel : numericMixedCheck b532 = true), Bool.true_or]

def b533 : Bucket := ([876, 225, 440], [[7, 7, 7, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs533 : b533.2.all (fun w => decide (numericShortKey w = b533.1)) = true := by decide +kernel

private theorem pass533 : (mixedCheck b533 || distinguishes numericPairs b533) = true := by
  rw [show mixedCheck b533 = true from (numericMixedCheck_eq b533).symm.trans (by decide +kernel : numericMixedCheck b533 = true), Bool.true_or]

def b534 : Bucket := ([877, 201, 412], [[4, 4, 4, 3, 3, 3, 3, 2, 2, 1, 1]])

private theorem hs534 : b534.2.all (fun w => decide (numericShortKey w = b534.1)) = true := by decide +kernel

private theorem pass534 : (mixedCheck b534 || distinguishes numericPairs b534) = true := by
  rw [show mixedCheck b534 = true from (numericMixedCheck_eq b534).symm.trans (by decide +kernel : numericMixedCheck b534 = true), Bool.true_or]

def b535 : Bucket := ([877, 234, 432], [[8, 8, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs535 : b535.2.all (fun w => decide (numericShortKey w = b535.1)) = true := by decide +kernel

private theorem pass535 : (mixedCheck b535 || distinguishes numericPairs b535) = true := by
  rw [show mixedCheck b535 = true from (numericMixedCheck_eq b535).symm.trans (by decide +kernel : numericMixedCheck b535 = true), Bool.true_or]

def b536 : Bucket := ([878, 243, 496], [[12, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs536 : b536.2.all (fun w => decide (numericShortKey w = b536.1)) = true := by decide +kernel

private theorem pass536 : (mixedCheck b536 || distinguishes numericPairs b536) = true := by
  rw [show mixedCheck b536 = true from (numericMixedCheck_eq b536).symm.trans (by decide +kernel : numericMixedCheck b536 = true), Bool.true_or]

def b537 : Bucket := ([881, 195, 380], [[5, 5, 5, 3, 3, 3, 3, 3]])

private theorem hs537 : b537.2.all (fun w => decide (numericShortKey w = b537.1)) = true := by decide +kernel

private theorem pass537 : (mixedCheck b537 || distinguishes numericPairs b537) = true := by
  rw [show mixedCheck b537 = true from (numericMixedCheck_eq b537).symm.trans (by decide +kernel : numericMixedCheck b537 = true), Bool.true_or]

def b538 : Bucket := ([881, 214, 456], [[5, 5, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs538 : b538.2.all (fun w => decide (numericShortKey w = b538.1)) = true := by decide +kernel

private theorem pass538 : (mixedCheck b538 || distinguishes numericPairs b538) = true := by
  rw [show mixedCheck b538 = true from (numericMixedCheck_eq b538).symm.trans (by decide +kernel : numericMixedCheck b538 = true), Bool.true_or]

def b539 : Bucket := ([882, 200, 400], [[5, 5, 5, 5, 5, 1, 1, 1, 1, 1]])

private theorem hs539 : b539.2.all (fun w => decide (numericShortKey w = b539.1)) = true := by decide +kernel

private theorem pass539 : (mixedCheck b539 || distinguishes numericPairs b539) = true := by
  rw [show mixedCheck b539 = true from (numericMixedCheck_eq b539).symm.trans (by decide +kernel : numericMixedCheck b539 = true), Bool.true_or]

def b540 : Bucket := ([882, 201, 420], [[5, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs540 : b540.2.all (fun w => decide (numericShortKey w = b540.1)) = true := by decide +kernel

private theorem pass540 : (mixedCheck b540 || distinguishes numericPairs b540) = true := by
  rw [show mixedCheck b540 = true from (numericMixedCheck_eq b540).symm.trans (by decide +kernel : numericMixedCheck b540 = true), Bool.true_or]

def b541 : Bucket := ([883, 202, 414], [[4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs541 : b541.2.all (fun w => decide (numericShortKey w = b541.1)) = true := by decide +kernel

private theorem pass541 : (mixedCheck b541 || distinguishes numericPairs b541) = true := by
  rw [show mixedCheck b541 = true from (numericMixedCheck_eq b541).symm.trans (by decide +kernel : numericMixedCheck b541 = true), Bool.true_or]

def b542 : Bucket := ([883, 226, 452], [[9, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs542 : b542.2.all (fun w => decide (numericShortKey w = b542.1)) = true := by decide +kernel

private theorem pass542 : (mixedCheck b542 || distinguishes numericPairs b542) = true := by
  rw [show mixedCheck b542 = true from (numericMixedCheck_eq b542).symm.trans (by decide +kernel : numericMixedCheck b542 = true), Bool.true_or]

def b543 : Bucket := ([884, 225, 436], [[5, 5, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs543 : b543.2.all (fun w => decide (numericShortKey w = b543.1)) = true := by decide +kernel

private theorem pass543 : (mixedCheck b543 || distinguishes numericPairs b543) = true := by
  rw [show mixedCheck b543 = true from (numericMixedCheck_eq b543).symm.trans (by decide +kernel : numericMixedCheck b543 = true), Bool.true_or]

def b544 : Bucket := ([885, 210, 434], [[8, 8, 8, 1, 1, 1, 1, 1, 1]])

private theorem hs544 : b544.2.all (fun w => decide (numericShortKey w = b544.1)) = true := by decide +kernel

private theorem pass544 : (mixedCheck b544 || distinguishes numericPairs b544) = true := by
  rw [show mixedCheck b544 = true from (numericMixedCheck_eq b544).symm.trans (by decide +kernel : numericMixedCheck b544 = true), Bool.true_or]

def b545 : Bucket := ([885, 222, 460], [[7, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs545 : b545.2.all (fun w => decide (numericShortKey w = b545.1)) = true := by decide +kernel

private theorem pass545 : (mixedCheck b545 || distinguishes numericPairs b545) = true := by
  rw [show mixedCheck b545 = true from (numericMixedCheck_eq b545).symm.trans (by decide +kernel : numericMixedCheck b545 = true), Bool.true_or]

def b546 : Bucket := ([886, 209, 442], [[5, 4, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs546 : b546.2.all (fun w => decide (numericShortKey w = b546.1)) = true := by decide +kernel

private theorem pass546 : (mixedCheck b546 || distinguishes numericPairs b546) = true := by
  rw [show mixedCheck b546 = true from (numericMixedCheck_eq b546).symm.trans (by decide +kernel : numericMixedCheck b546 = true), Bool.true_or]

def b547 : Bucket := ([887, 198, 415], [[6, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs547 : b547.2.all (fun w => decide (numericShortKey w = b547.1)) = true := by decide +kernel

private theorem pass547 : (mixedCheck b547 || distinguishes numericPairs b547) = true := by
  rw [show mixedCheck b547 = true from (numericMixedCheck_eq b547).symm.trans (by decide +kernel : numericMixedCheck b547 = true), Bool.true_or]

def b548 : Bucket := ([889, 213, 430], [[4, 4, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs548 : b548.2.all (fun w => decide (numericShortKey w = b548.1)) = true := by decide +kernel

private theorem pass548 : (mixedCheck b548 || distinguishes numericPairs b548) = true := by
  rw [show mixedCheck b548 = true from (numericMixedCheck_eq b548).symm.trans (by decide +kernel : numericMixedCheck b548 = true), Bool.true_or]

def b549 : Bucket := ([890, 245, 504], [[13, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs549 : b549.2.all (fun w => decide (numericShortKey w = b549.1)) = true := by decide +kernel

private theorem pass549 : (mixedCheck b549 || distinguishes numericPairs b549) = true := by
  rw [show mixedCheck b549 = true from (numericMixedCheck_eq b549).symm.trans (by decide +kernel : numericMixedCheck b549 = true), Bool.true_or]

def b550 : Bucket := ([891, 218, 437], [[4, 4, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs550 : b550.2.all (fun w => decide (numericShortKey w = b550.1)) = true := by decide +kernel

private theorem pass550 : (mixedCheck b550 || distinguishes numericPairs b550) = true := by
  rw [show mixedCheck b550 = true from (numericMixedCheck_eq b550).symm.trans (by decide +kernel : numericMixedCheck b550 = true), Bool.true_or]

def b551 : Bucket := ([892, 213, 432], [[6, 6, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs551 : b551.2.all (fun w => decide (numericShortKey w = b551.1)) = true := by decide +kernel

private theorem pass551 : (mixedCheck b551 || distinguishes numericPairs b551) = true := by
  rw [show mixedCheck b551 = true from (numericMixedCheck_eq b551).symm.trans (by decide +kernel : numericMixedCheck b551 = true), Bool.true_or]

def b552 : Bucket := ([892, 214, 452], [[6, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs552 : b552.2.all (fun w => decide (numericShortKey w = b552.1)) = true := by decide +kernel

private theorem pass552 : (mixedCheck b552 || distinguishes numericPairs b552) = true := by
  rw [show mixedCheck b552 = true from (numericMixedCheck_eq b552).symm.trans (by decide +kernel : numericMixedCheck b552 = true), Bool.true_or]

def b553 : Bucket := ([895, 210, 434], [[4, 4, 4, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs553 : b553.2.all (fun w => decide (numericShortKey w = b553.1)) = true := by decide +kernel

private theorem pass553 : (mixedCheck b553 || distinguishes numericPairs b553) = true := by
  rw [show mixedCheck b553 = true from (numericMixedCheck_eq b553).symm.trans (by decide +kernel : numericMixedCheck b553 = true), Bool.true_or]

def b554 : Bucket := ([896, 206, 424], [[4, 4, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs554 : b554.2.all (fun w => decide (numericShortKey w = b554.1)) = true := by decide +kernel

private theorem pass554 : (mixedCheck b554 || distinguishes numericPairs b554) = true := by
  rw [show mixedCheck b554 = true from (numericMixedCheck_eq b554).symm.trans (by decide +kernel : numericMixedCheck b554 = true), Bool.true_or]

def b555 : Bucket := ([896, 210, 430], [[4, 4, 4, 4, 4, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs555 : b555.2.all (fun w => decide (numericShortKey w = b555.1)) = true := by decide +kernel

private theorem pass555 : (mixedCheck b555 || distinguishes numericPairs b555) = true := by
  rw [show mixedCheck b555 = true from (numericMixedCheck_eq b555).symm.trans (by decide +kernel : numericMixedCheck b555 = true), Bool.true_or]

def b556 : Bucket := ([896, 215, 430], [[5, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs556 : b556.2.all (fun w => decide (numericShortKey w = b556.1)) = true := by decide +kernel

private theorem pass556 : (mixedCheck b556 || distinguishes numericPairs b556) = true := by
  rw [show mixedCheck b556 = true from (numericMixedCheck_eq b556).symm.trans (by decide +kernel : numericMixedCheck b556 = true), Bool.true_or]

def b557 : Bucket := ([896, 220, 465], [[5, 5, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs557 : b557.2.all (fun w => decide (numericShortKey w = b557.1)) = true := by decide +kernel

private theorem pass557 : (mixedCheck b557 || distinguishes numericPairs b557) = true := by
  rw [show mixedCheck b557 = true from (numericMixedCheck_eq b557).symm.trans (by decide +kernel : numericMixedCheck b557 = true), Bool.true_or]

def b558 : Bucket := ([897, 197, 417], [[6, 3, 3, 3, 3, 3, 3, 3, 2, 1]])

private theorem hs558 : b558.2.all (fun w => decide (numericShortKey w = b558.1)) = true := by decide +kernel

private theorem pass558 : (mixedCheck b558 || distinguishes numericPairs b558) = true := by
  rw [show mixedCheck b558 = true from (numericMixedCheck_eq b558).symm.trans (by decide +kernel : numericMixedCheck b558 = true), Bool.true_or]

def b559 : Bucket := ([899, 216, 435], [[7, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs559 : b559.2.all (fun w => decide (numericShortKey w = b559.1)) = true := by decide +kernel

private theorem pass559 : (mixedCheck b559 || distinguishes numericPairs b559) = true := by
  rw [show mixedCheck b559 = true from (numericMixedCheck_eq b559).symm.trans (by decide +kernel : numericMixedCheck b559 = true), Bool.true_or]

def b560 : Bucket := ([900, 214, 437], [[4, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs560 : b560.2.all (fun w => decide (numericShortKey w = b560.1)) = true := by decide +kernel

private theorem pass560 : (mixedCheck b560 || distinguishes numericPairs b560) = true := by
  rw [show mixedCheck b560 = true from (numericMixedCheck_eq b560).symm.trans (by decide +kernel : numericMixedCheck b560 = true), Bool.true_or]

def b561 : Bucket := ([900, 224, 436], [[5, 5, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs561 : b561.2.all (fun w => decide (numericShortKey w = b561.1)) = true := by decide +kernel

private theorem pass561 : (mixedCheck b561 || distinguishes numericPairs b561) = true := by
  rw [show mixedCheck b561 = true from (numericMixedCheck_eq b561).symm.trans (by decide +kernel : numericMixedCheck b561 = true), Bool.true_or]

def b562 : Bucket := ([901, 211, 455], [[6, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs562 : b562.2.all (fun w => decide (numericShortKey w = b562.1)) = true := by decide +kernel

private theorem pass562 : (mixedCheck b562 || distinguishes numericPairs b562) = true := by
  rw [show mixedCheck b562 = true from (numericMixedCheck_eq b562).symm.trans (by decide +kernel : numericMixedCheck b562 = true), Bool.true_or]

def b563 : Bucket := ([901, 212, 436], [[6, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs563 : b563.2.all (fun w => decide (numericShortKey w = b563.1)) = true := by decide +kernel

private theorem pass563 : (mixedCheck b563 || distinguishes numericPairs b563) = true := by
  rw [show mixedCheck b563 = true from (numericMixedCheck_eq b563).symm.trans (by decide +kernel : numericMixedCheck b563 = true), Bool.true_or]

def b564 : Bucket := ([901, 225, 436], [[5, 5, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs564 : b564.2.all (fun w => decide (numericShortKey w = b564.1)) = true := by decide +kernel

private theorem pass564 : (mixedCheck b564 || distinguishes numericPairs b564) = true := by
  rw [show mixedCheck b564 = true from (numericMixedCheck_eq b564).symm.trans (by decide +kernel : numericMixedCheck b564 = true), Bool.true_or]

def b565 : Bucket := ([904, 195, 398], [[5, 5, 3, 3, 3, 3, 3, 3, 2]])

private theorem hs565 : b565.2.all (fun w => decide (numericShortKey w = b565.1)) = true := by decide +kernel

private theorem pass565 : (mixedCheck b565 || distinguishes numericPairs b565) = true := by
  rw [show mixedCheck b565 = true from (numericMixedCheck_eq b565).symm.trans (by decide +kernel : numericMixedCheck b565 = true), Bool.true_or]

def b566 : Bucket := ([905, 206, 427], [[4, 4, 4, 4, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs566 : b566.2.all (fun w => decide (numericShortKey w = b566.1)) = true := by decide +kernel

private theorem pass566 : (mixedCheck b566 || distinguishes numericPairs b566) = true := by
  rw [show mixedCheck b566 = true from (numericMixedCheck_eq b566).symm.trans (by decide +kernel : numericMixedCheck b566 = true), Bool.true_or]

def b567 : Bucket := ([905, 214, 453], [[5, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs567 : b567.2.all (fun w => decide (numericShortKey w = b567.1)) = true := by decide +kernel

private theorem pass567 : (mixedCheck b567 || distinguishes numericPairs b567) = true := by
  rw [show mixedCheck b567 = true from (numericMixedCheck_eq b567).symm.trans (by decide +kernel : numericMixedCheck b567 = true), Bool.true_or]

def b568 : Bucket := ([905, 219, 448], [[4, 4, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs568 : b568.2.all (fun w => decide (numericShortKey w = b568.1)) = true := by decide +kernel

private theorem pass568 : (mixedCheck b568 || distinguishes numericPairs b568) = true := by
  rw [show mixedCheck b568 = true from (numericMixedCheck_eq b568).symm.trans (by decide +kernel : numericMixedCheck b568 = true), Bool.true_or]

def b569 : Bucket := ([906, 201, 425], [[6, 3, 3, 3, 3, 3, 3, 2, 2, 2]])

private theorem hs569 : b569.2.all (fun w => decide (numericShortKey w = b569.1)) = true := by decide +kernel

private theorem pass569 : (mixedCheck b569 || distinguishes numericPairs b569) = true := by
  rw [show mixedCheck b569 = true from (numericMixedCheck_eq b569).symm.trans (by decide +kernel : numericMixedCheck b569 = true), Bool.true_or]

def b570 : Bucket := ([907, 213, 438], [[6, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs570 : b570.2.all (fun w => decide (numericShortKey w = b570.1)) = true := by decide +kernel

private theorem pass570 : (mixedCheck b570 || distinguishes numericPairs b570) = true := by
  rw [show mixedCheck b570 = true from (numericMixedCheck_eq b570).symm.trans (by decide +kernel : numericMixedCheck b570 = true), Bool.true_or]

def b571 : Bucket := ([909, 213, 455], [[5, 4, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs571 : b571.2.all (fun w => decide (numericShortKey w = b571.1)) = true := by decide +kernel

private theorem pass571 : (mixedCheck b571 || distinguishes numericPairs b571) = true := by
  rw [show mixedCheck b571 = true from (numericMixedCheck_eq b571).symm.trans (by decide +kernel : numericMixedCheck b571 = true), Bool.true_or]

def b572 : Bucket := ([910, 193, 385], [[5, 5, 5, 5, 5, 2, 2, 1]])

private theorem hs572 : b572.2.all (fun w => decide (numericShortKey w = b572.1)) = true := by decide +kernel

private theorem pass572 : (mixedCheck b572 || distinguishes numericPairs b572) = true := by
  rw [show mixedCheck b572 = true from (numericMixedCheck_eq b572).symm.trans (by decide +kernel : numericMixedCheck b572 = true), Bool.true_or]

def b573 : Bucket := ([910, 211, 438], [[5, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs573 : b573.2.all (fun w => decide (numericShortKey w = b573.1)) = true := by decide +kernel

private theorem pass573 : (mixedCheck b573 || distinguishes numericPairs b573) = true := by
  rw [show mixedCheck b573 = true from (numericMixedCheck_eq b573).symm.trans (by decide +kernel : numericMixedCheck b573 = true), Bool.true_or]

def b574 : Bucket := ([910, 214, 448], [[4, 4, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs574 : b574.2.all (fun w => decide (numericShortKey w = b574.1)) = true := by decide +kernel

private theorem pass574 : (mixedCheck b574 || distinguishes numericPairs b574) = true := by
  rw [show mixedCheck b574 = true from (numericMixedCheck_eq b574).symm.trans (by decide +kernel : numericMixedCheck b574 = true), Bool.true_or]

def b575 : Bucket := ([912, 231, 454], [[8, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs575 : b575.2.all (fun w => decide (numericShortKey w = b575.1)) = true := by decide +kernel

private theorem pass575 : (mixedCheck b575 || distinguishes numericPairs b575) = true := by
  rw [show mixedCheck b575 = true from (numericMixedCheck_eq b575).symm.trans (by decide +kernel : numericMixedCheck b575 = true), Bool.true_or]

def chunk08 : List Bucket := [b512, b513, b514, b515, b516, b517, b518, b519, b520, b521, b522, b523, b524, b525, b526, b527, b528, b529, b530, b531, b532, b533, b534, b535, b536, b537, b538, b539, b540, b541, b542, b543, b544, b545, b546, b547, b548, b549, b550, b551, b552, b553, b554, b555, b556, b557, b558, b559, b560, b561, b562, b563, b564, b565, b566, b567, b568, b569, b570, b571, b572, b573, b574, b575]

theorem chunk08_checks : chunk08.all (fun g => mixedCheck g || distinguishes numericPairs g) = true := by
  simp only [chunk08, List.all_cons, List.all_nil, Bool.true_and, pass512, pass513, pass514, pass515, pass516, pass517, pass518, pass519, pass520, pass521, pass522, pass523, pass524, pass525, pass526, pass527, pass528, pass529, pass530, pass531, pass532, pass533, pass534, pass535, pass536, pass537, pass538, pass539, pass540, pass541, pass542, pass543, pass544, pass545, pass546, pass547, pass548, pass549, pass550, pass551, pass552, pass553, pass554, pass555, pass556, pass557, pass558, pass559, pass560, pass561, pass562, pass563, pass564, pass565, pass566, pass567, pass568, pass569, pass570, pass571, pass572, pass573, pass574, pass575]

theorem chunk08_keys : chunk08.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk08, List.all_cons, List.all_nil, Bool.true_and, hs512, hs513, hs514, hs515, hs516, hs517, hs518, hs519, hs520, hs521, hs522, hs523, hs524, hs525, hs526, hs527, hs528, hs529, hs530, hs531, hs532, hs533, hs534, hs535, hs536, hs537, hs538, hs539, hs540, hs541, hs542, hs543, hs544, hs545, hs546, hs547, hs548, hs549, hs550, hs551, hs552, hs553, hs554, hs555, hs556, hs557, hs558, hs559, hs560, hs561, hs562, hs563, hs564, hs565, hs566, hs567, hs568, hs569, hs570, hs571, hs572, hs573, hs574, hs575]

end AllDiagrams.NumericCompact30
