import SingletonReturn

namespace AllDiagrams.NumericCompact29

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b512 : Bucket := ([821, 204, 401], [[4, 4, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs512 : b512.2.all (fun w => decide (numericShortKey w = b512.1)) = true := by decide +kernel

private theorem baseline512 : (mixedCheck b512 || distinguishes numericPairs b512) = true := by
  rw [show mixedCheck b512 = true from (numericMixedCheck_eq b512).symm.trans (by decide +kernel : numericMixedCheck b512 = true), Bool.true_or]

private theorem pass512 : (mixedCheck b512 || distinguishes numericPairs b512 || distinguishes (singletonReturnKey 10) b512) = true := by
  rw [baseline512, Bool.true_or]

def b513 : Bucket := ([825, 180, 350], [[5, 5, 4, 3, 3, 3, 3, 3]])

private theorem hs513 : b513.2.all (fun w => decide (numericShortKey w = b513.1)) = true := by decide +kernel

private theorem baseline513 : (mixedCheck b513 || distinguishes numericPairs b513) = true := by
  rw [show mixedCheck b513 = true from (numericMixedCheck_eq b513).symm.trans (by decide +kernel : numericMixedCheck b513 = true), Bool.true_or]

private theorem pass513 : (mixedCheck b513 || distinguishes numericPairs b513 || distinguishes (singletonReturnKey 10) b513) = true := by
  rw [baseline513, Bool.true_or]

def b514 : Bucket := ([825, 204, 406], [[4, 4, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs514 : b514.2.all (fun w => decide (numericShortKey w = b514.1)) = true := by decide +kernel

private theorem baseline514 : (mixedCheck b514 || distinguishes numericPairs b514) = true := by
  rw [show mixedCheck b514 = true from (numericMixedCheck_eq b514).symm.trans (by decide +kernel : numericMixedCheck b514 = true), Bool.true_or]

private theorem pass514 : (mixedCheck b514 || distinguishes numericPairs b514 || distinguishes (singletonReturnKey 10) b514) = true := by
  rw [baseline514, Bool.true_or]

def b515 : Bucket := ([826, 201, 395], [[5, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs515 : b515.2.all (fun w => decide (numericShortKey w = b515.1)) = true := by decide +kernel

private theorem baseline515 : (mixedCheck b515 || distinguishes numericPairs b515) = true := by
  rw [show mixedCheck b515 = true from (numericMixedCheck_eq b515).symm.trans (by decide +kernel : numericMixedCheck b515 = true), Bool.true_or]

private theorem pass515 : (mixedCheck b515 || distinguishes numericPairs b515 || distinguishes (singletonReturnKey 10) b515) = true := by
  rw [baseline515, Bool.true_or]

def b516 : Bucket := ([829, 192, 389], [[4, 4, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1], [4, 4, 4, 3, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs516 : b516.2.all (fun w => decide (numericShortKey w = b516.1)) = true := by decide +kernel

private theorem baseline516 : (mixedCheck b516 || distinguishes numericPairs b516) = true := by
  have hleft := numericPairs_eq_prefix [4, 4, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1] 60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hright := numericPairs_eq_prefix [4, 4, 4, 3, 3, 3, 2, 2, 2, 1, 1] 60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have different : numericPairs [4, 4, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1] ≠ numericPairs [4, 4, 4, 3, 3, 3, 2, 2, 2, 1, 1] := by
    rw [hleft, hright]
    decide +kernel
  have pass : distinguishes numericPairs b516 = true :=
    distinguishes_of_doubleton (a := [4, 4, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1]) (b := [4, 4, 4, 3, 3, 3, 2, 2, 2, 1, 1]) rfl different
  rw [pass, Bool.or_true]

private theorem pass516 : (mixedCheck b516 || distinguishes numericPairs b516 || distinguishes (singletonReturnKey 10) b516) = true := by
  rw [baseline516, Bool.true_or]

def b517 : Bucket := ([829, 214, 423], [[9, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs517 : b517.2.all (fun w => decide (numericShortKey w = b517.1)) = true := by decide +kernel

private theorem baseline517 : (mixedCheck b517 || distinguishes numericPairs b517) = true := by
  rw [show mixedCheck b517 = true from (numericMixedCheck_eq b517).symm.trans (by decide +kernel : numericMixedCheck b517 = true), Bool.true_or]

private theorem pass517 : (mixedCheck b517 || distinguishes numericPairs b517 || distinguishes (singletonReturnKey 10) b517) = true := by
  rw [baseline517, Bool.true_or]

def b518 : Bucket := ([830, 194, 393], [[4, 4, 4, 4, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs518 : b518.2.all (fun w => decide (numericShortKey w = b518.1)) = true := by decide +kernel

private theorem baseline518 : (mixedCheck b518 || distinguishes numericPairs b518) = true := by
  rw [show mixedCheck b518 = true from (numericMixedCheck_eq b518).symm.trans (by decide +kernel : numericMixedCheck b518 = true), Bool.true_or]

private theorem pass518 : (mixedCheck b518 || distinguishes numericPairs b518 || distinguishes (singletonReturnKey 10) b518) = true := by
  rw [baseline518, Bool.true_or]

def b519 : Bucket := ([830, 210, 430], [[7, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs519 : b519.2.all (fun w => decide (numericShortKey w = b519.1)) = true := by decide +kernel

private theorem baseline519 : (mixedCheck b519 || distinguishes numericPairs b519) = true := by
  rw [show mixedCheck b519 = true from (numericMixedCheck_eq b519).symm.trans (by decide +kernel : numericMixedCheck b519 = true), Bool.true_or]

private theorem pass519 : (mixedCheck b519 || distinguishes numericPairs b519 || distinguishes (singletonReturnKey 10) b519) = true := by
  rw [baseline519, Bool.true_or]

def b520 : Bucket := ([831, 180, 356], [[5, 5, 5, 4, 4, 4, 1, 1]])

private theorem hs520 : b520.2.all (fun w => decide (numericShortKey w = b520.1)) = true := by decide +kernel

private theorem baseline520 : (mixedCheck b520 || distinguishes numericPairs b520) = true := by
  rw [show mixedCheck b520 = true from (numericMixedCheck_eq b520).symm.trans (by decide +kernel : numericMixedCheck b520 = true), Bool.true_or]

private theorem pass520 : (mixedCheck b520 || distinguishes numericPairs b520 || distinguishes (singletonReturnKey 10) b520) = true := by
  rw [baseline520, Bool.true_or]

def b521 : Bucket := ([831, 185, 385], [[6, 3, 3, 3, 3, 3, 3, 3, 1, 1]])

private theorem hs521 : b521.2.all (fun w => decide (numericShortKey w = b521.1)) = true := by decide +kernel

private theorem baseline521 : (mixedCheck b521 || distinguishes numericPairs b521) = true := by
  rw [show mixedCheck b521 = true from (numericMixedCheck_eq b521).symm.trans (by decide +kernel : numericMixedCheck b521 = true), Bool.true_or]

private theorem pass521 : (mixedCheck b521 || distinguishes numericPairs b521 || distinguishes (singletonReturnKey 10) b521) = true := by
  rw [baseline521, Bool.true_or]

def b522 : Bucket := ([831, 199, 397], [[4, 4, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs522 : b522.2.all (fun w => decide (numericShortKey w = b522.1)) = true := by decide +kernel

private theorem baseline522 : (mixedCheck b522 || distinguishes numericPairs b522) = true := by
  rw [show mixedCheck b522 = true from (numericMixedCheck_eq b522).symm.trans (by decide +kernel : numericMixedCheck b522 = true), Bool.true_or]

private theorem pass522 : (mixedCheck b522 || distinguishes numericPairs b522 || distinguishes (singletonReturnKey 10) b522) = true := by
  rw [baseline522, Bool.true_or]

def b523 : Bucket := ([831, 204, 429], [[5, 5, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs523 : b523.2.all (fun w => decide (numericShortKey w = b523.1)) = true := by decide +kernel

private theorem baseline523 : (mixedCheck b523 || distinguishes numericPairs b523) = true := by
  rw [show mixedCheck b523 = true from (numericMixedCheck_eq b523).symm.trans (by decide +kernel : numericMixedCheck b523 = true), Bool.true_or]

private theorem pass523 : (mixedCheck b523 || distinguishes numericPairs b523 || distinguishes (singletonReturnKey 10) b523) = true := by
  rw [baseline523, Bool.true_or]

def b524 : Bucket := ([831, 207, 429], [[5, 5, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs524 : b524.2.all (fun w => decide (numericShortKey w = b524.1)) = true := by decide +kernel

private theorem baseline524 : (mixedCheck b524 || distinguishes numericPairs b524) = true := by
  rw [show mixedCheck b524 = true from (numericMixedCheck_eq b524).symm.trans (by decide +kernel : numericMixedCheck b524 = true), Bool.true_or]

private theorem pass524 : (mixedCheck b524 || distinguishes numericPairs b524 || distinguishes (singletonReturnKey 10) b524) = true := by
  rw [baseline524, Bool.true_or]

def b525 : Bucket := ([832, 199, 414], [[5, 4, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs525 : b525.2.all (fun w => decide (numericShortKey w = b525.1)) = true := by decide +kernel

private theorem baseline525 : (mixedCheck b525 || distinguishes numericPairs b525) = true := by
  rw [show mixedCheck b525 = true from (numericMixedCheck_eq b525).symm.trans (by decide +kernel : numericMixedCheck b525 = true), Bool.true_or]

private theorem pass525 : (mixedCheck b525 || distinguishes numericPairs b525 || distinguishes (singletonReturnKey 10) b525) = true := by
  rw [baseline525, Bool.true_or]

def b526 : Bucket := ([832, 202, 420], [[6, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs526 : b526.2.all (fun w => decide (numericShortKey w = b526.1)) = true := by decide +kernel

private theorem baseline526 : (mixedCheck b526 || distinguishes numericPairs b526) = true := by
  rw [show mixedCheck b526 = true from (numericMixedCheck_eq b526).symm.trans (by decide +kernel : numericMixedCheck b526 = true), Bool.true_or]

private theorem pass526 : (mixedCheck b526 || distinguishes numericPairs b526 || distinguishes (singletonReturnKey 10) b526) = true := by
  rw [baseline526, Bool.true_or]

def b527 : Bucket := ([833, 201, 403], [[4, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs527 : b527.2.all (fun w => decide (numericShortKey w = b527.1)) = true := by decide +kernel

private theorem baseline527 : (mixedCheck b527 || distinguishes numericPairs b527) = true := by
  rw [show mixedCheck b527 = true from (numericMixedCheck_eq b527).symm.trans (by decide +kernel : numericMixedCheck b527 = true), Bool.true_or]

private theorem pass527 : (mixedCheck b527 || distinguishes numericPairs b527 || distinguishes (singletonReturnKey 10) b527) = true := by
  rw [baseline527, Bool.true_or]

def b528 : Bucket := ([834, 188, 392], [[7, 3, 3, 3, 3, 3, 3, 3, 1]])

private theorem hs528 : b528.2.all (fun w => decide (numericShortKey w = b528.1)) = true := by decide +kernel

private theorem baseline528 : (mixedCheck b528 || distinguishes numericPairs b528) = true := by
  rw [show mixedCheck b528 = true from (numericMixedCheck_eq b528).symm.trans (by decide +kernel : numericMixedCheck b528 = true), Bool.true_or]

private theorem pass528 : (mixedCheck b528 || distinguishes numericPairs b528 || distinguishes (singletonReturnKey 10) b528) = true := by
  rw [baseline528, Bool.true_or]

def b529 : Bucket := ([835, 198, 402], [[4, 4, 4, 4, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs529 : b529.2.all (fun w => decide (numericShortKey w = b529.1)) = true := by decide +kernel

private theorem baseline529 : (mixedCheck b529 || distinguishes numericPairs b529) = true := by
  rw [show mixedCheck b529 = true from (numericMixedCheck_eq b529).symm.trans (by decide +kernel : numericMixedCheck b529 = true), Bool.true_or]

private theorem pass529 : (mixedCheck b529 || distinguishes numericPairs b529 || distinguishes (singletonReturnKey 10) b529) = true := by
  rw [baseline529, Bool.true_or]

def b530 : Bucket := ([835, 202, 410], [[4, 4, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs530 : b530.2.all (fun w => decide (numericShortKey w = b530.1)) = true := by decide +kernel

private theorem baseline530 : (mixedCheck b530 || distinguishes numericPairs b530) = true := by
  rw [show mixedCheck b530 = true from (numericMixedCheck_eq b530).symm.trans (by decide +kernel : numericMixedCheck b530 = true), Bool.true_or]

private theorem pass530 : (mixedCheck b530 || distinguishes numericPairs b530 || distinguishes (singletonReturnKey 10) b530) = true := by
  rw [baseline530, Bool.true_or]

def b531 : Bucket := ([835, 210, 403], [[5, 5, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs531 : b531.2.all (fun w => decide (numericShortKey w = b531.1)) = true := by decide +kernel

private theorem baseline531 : (mixedCheck b531 || distinguishes numericPairs b531) = true := by
  rw [show mixedCheck b531 = true from (numericMixedCheck_eq b531).symm.trans (by decide +kernel : numericMixedCheck b531 = true), Bool.true_or]

private theorem pass531 : (mixedCheck b531 || distinguishes numericPairs b531 || distinguishes (singletonReturnKey 10) b531) = true := by
  rw [baseline531, Bool.true_or]

def b532 : Bucket := ([836, 211, 403], [[5, 5, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs532 : b532.2.all (fun w => decide (numericShortKey w = b532.1)) = true := by decide +kernel

private theorem baseline532 : (mixedCheck b532 || distinguishes numericPairs b532) = true := by
  rw [show mixedCheck b532 = true from (numericMixedCheck_eq b532).symm.trans (by decide +kernel : numericMixedCheck b532 = true), Bool.true_or]

private theorem pass532 : (mixedCheck b532 || distinguishes numericPairs b532 || distinguishes (singletonReturnKey 10) b532) = true := by
  rw [baseline532, Bool.true_or]

def b533 : Bucket := ([837, 195, 396], [[6, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs533 : b533.2.all (fun w => decide (numericShortKey w = b533.1)) = true := by decide +kernel

private theorem baseline533 : (mixedCheck b533 || distinguishes numericPairs b533) = true := by
  rw [show mixedCheck b533 = true from (numericMixedCheck_eq b533).symm.trans (by decide +kernel : numericMixedCheck b533 = true), Bool.true_or]

private theorem pass533 : (mixedCheck b533 || distinguishes numericPairs b533 || distinguishes (singletonReturnKey 10) b533) = true := by
  rw [baseline533, Bool.true_or]

def b534 : Bucket := ([837, 201, 417], [[5, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs534 : b534.2.all (fun w => decide (numericShortKey w = b534.1)) = true := by decide +kernel

private theorem baseline534 : (mixedCheck b534 || distinguishes numericPairs b534) = true := by
  rw [show mixedCheck b534 = true from (numericMixedCheck_eq b534).symm.trans (by decide +kernel : numericMixedCheck b534 = true), Bool.true_or]

private theorem pass534 : (mixedCheck b534 || distinguishes numericPairs b534 || distinguishes (singletonReturnKey 10) b534) = true := by
  rw [baseline534, Bool.true_or]

def b535 : Bucket := ([840, 190, 380], [[6, 6, 6, 6, 1, 1, 1, 1, 1]])

private theorem hs535 : b535.2.all (fun w => decide (numericShortKey w = b535.1)) = true := by decide +kernel

private theorem baseline535 : (mixedCheck b535 || distinguishes numericPairs b535) = true := by
  rw [show mixedCheck b535 = true from (numericMixedCheck_eq b535).symm.trans (by decide +kernel : numericMixedCheck b535 = true), Bool.true_or]

private theorem pass535 : (mixedCheck b535 || distinguishes numericPairs b535 || distinguishes (singletonReturnKey 10) b535) = true := by
  rw [baseline535, Bool.true_or]

def b536 : Bucket := ([840, 195, 395], [[5, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs536 : b536.2.all (fun w => decide (numericShortKey w = b536.1)) = true := by decide +kernel

private theorem baseline536 : (mixedCheck b536 || distinguishes numericPairs b536) = true := by
  rw [show mixedCheck b536 = true from (numericMixedCheck_eq b536).symm.trans (by decide +kernel : numericMixedCheck b536 = true), Bool.true_or]

private theorem pass536 : (mixedCheck b536 || distinguishes numericPairs b536 || distinguishes (singletonReturnKey 10) b536) = true := by
  rw [baseline536, Bool.true_or]

def b537 : Bucket := ([842, 193, 401], [[5, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs537 : b537.2.all (fun w => decide (numericShortKey w = b537.1)) = true := by decide +kernel

private theorem baseline537 : (mixedCheck b537 || distinguishes numericPairs b537) = true := by
  rw [show mixedCheck b537 = true from (numericMixedCheck_eq b537).symm.trans (by decide +kernel : numericMixedCheck b537 = true), Bool.true_or]

private theorem pass537 : (mixedCheck b537 || distinguishes numericPairs b537 || distinguishes (singletonReturnKey 10) b537) = true := by
  rw [baseline537, Bool.true_or]

def b538 : Bucket := ([846, 207, 438], [[5, 5, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs538 : b538.2.all (fun w => decide (numericShortKey w = b538.1)) = true := by decide +kernel

private theorem baseline538 : (mixedCheck b538 || distinguishes numericPairs b538) = true := by
  rw [show mixedCheck b538 = true from (numericMixedCheck_eq b538).symm.trans (by decide +kernel : numericMixedCheck b538 = true), Bool.true_or]

private theorem pass538 : (mixedCheck b538 || distinguishes numericPairs b538 || distinguishes (singletonReturnKey 10) b538) = true := by
  rw [baseline538, Bool.true_or]

def b539 : Bucket := ([847, 201, 409], [[6, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs539 : b539.2.all (fun w => decide (numericShortKey w = b539.1)) = true := by decide +kernel

private theorem baseline539 : (mixedCheck b539 || distinguishes numericPairs b539) = true := by
  rw [show mixedCheck b539 = true from (numericMixedCheck_eq b539).symm.trans (by decide +kernel : numericMixedCheck b539 = true), Bool.true_or]

private theorem pass539 : (mixedCheck b539 || distinguishes numericPairs b539 || distinguishes (singletonReturnKey 10) b539) = true := by
  rw [baseline539, Bool.true_or]

def b540 : Bucket := ([847, 201, 427], [[6, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs540 : b540.2.all (fun w => decide (numericShortKey w = b540.1)) = true := by decide +kernel

private theorem baseline540 : (mixedCheck b540 || distinguishes numericPairs b540) = true := by
  rw [show mixedCheck b540 = true from (numericMixedCheck_eq b540).symm.trans (by decide +kernel : numericMixedCheck b540 = true), Bool.true_or]

private theorem pass540 : (mixedCheck b540 || distinguishes numericPairs b540 || distinguishes (singletonReturnKey 10) b540) = true := by
  rw [baseline540, Bool.true_or]

def b541 : Bucket := ([847, 205, 409], [[7, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs541 : b541.2.all (fun w => decide (numericShortKey w = b541.1)) = true := by decide +kernel

private theorem baseline541 : (mixedCheck b541 || distinguishes numericPairs b541) = true := by
  rw [show mixedCheck b541 = true from (numericMixedCheck_eq b541).symm.trans (by decide +kernel : numericMixedCheck b541 = true), Bool.true_or]

private theorem pass541 : (mixedCheck b541 || distinguishes numericPairs b541 || distinguishes (singletonReturnKey 10) b541) = true := by
  rw [baseline541, Bool.true_or]

def b542 : Bucket := ([848, 199, 407], [[5, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs542 : b542.2.all (fun w => decide (numericShortKey w = b542.1)) = true := by decide +kernel

private theorem baseline542 : (mixedCheck b542 || distinguishes numericPairs b542) = true := by
  rw [show mixedCheck b542 = true from (numericMixedCheck_eq b542).symm.trans (by decide +kernel : numericMixedCheck b542 = true), Bool.true_or]

private theorem pass542 : (mixedCheck b542 || distinguishes numericPairs b542 || distinguishes (singletonReturnKey 10) b542) = true := by
  rw [baseline542, Bool.true_or]

def b543 : Bucket := ([850, 220, 420], [[8, 7, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs543 : b543.2.all (fun w => decide (numericShortKey w = b543.1)) = true := by decide +kernel

private theorem baseline543 : (mixedCheck b543 || distinguishes numericPairs b543) = true := by
  rw [show mixedCheck b543 = true from (numericMixedCheck_eq b543).symm.trans (by decide +kernel : numericMixedCheck b543 = true), Bool.true_or]

private theorem pass543 : (mixedCheck b543 || distinguishes numericPairs b543 || distinguishes (singletonReturnKey 10) b543) = true := by
  rw [baseline543, Bool.true_or]

def b544 : Bucket := ([851, 184, 366], [[5, 5, 5, 5, 4, 3, 1, 1]])

private theorem hs544 : b544.2.all (fun w => decide (numericShortKey w = b544.1)) = true := by decide +kernel

private theorem baseline544 : (mixedCheck b544 || distinguishes numericPairs b544) = true := by
  rw [show mixedCheck b544 = true from (numericMixedCheck_eq b544).symm.trans (by decide +kernel : numericMixedCheck b544 = true), Bool.true_or]

private theorem pass544 : (mixedCheck b544 || distinguishes numericPairs b544 || distinguishes (singletonReturnKey 10) b544) = true := by
  rw [baseline544, Bool.true_or]

def b545 : Bucket := ([853, 193, 405], [[6, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs545 : b545.2.all (fun w => decide (numericShortKey w = b545.1)) = true := by decide +kernel

private theorem baseline545 : (mixedCheck b545 || distinguishes numericPairs b545) = true := by
  rw [show mixedCheck b545 = true from (numericMixedCheck_eq b545).symm.trans (by decide +kernel : numericMixedCheck b545 = true), Bool.true_or]

private theorem pass545 : (mixedCheck b545 || distinguishes numericPairs b545 || distinguishes (singletonReturnKey 10) b545) = true := by
  rw [baseline545, Bool.true_or]

def b546 : Bucket := ([853, 202, 411], [[6, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs546 : b546.2.all (fun w => decide (numericShortKey w = b546.1)) = true := by decide +kernel

private theorem baseline546 : (mixedCheck b546 || distinguishes numericPairs b546) = true := by
  rw [show mixedCheck b546 = true from (numericMixedCheck_eq b546).symm.trans (by decide +kernel : numericMixedCheck b546 = true), Bool.true_or]

private theorem pass546 : (mixedCheck b546 || distinguishes numericPairs b546 || distinguishes (singletonReturnKey 10) b546) = true := by
  rw [baseline546, Bool.true_or]

def b547 : Bucket := ([853, 203, 431], [[6, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs547 : b547.2.all (fun w => decide (numericShortKey w = b547.1)) = true := by decide +kernel

private theorem baseline547 : (mixedCheck b547 || distinguishes numericPairs b547) = true := by
  rw [show mixedCheck b547 = true from (numericMixedCheck_eq b547).symm.trans (by decide +kernel : numericMixedCheck b547 = true), Bool.true_or]

private theorem pass547 : (mixedCheck b547 || distinguishes numericPairs b547 || distinguishes (singletonReturnKey 10) b547) = true := by
  rw [baseline547, Bool.true_or]

def b548 : Bucket := ([854, 218, 424], [[8, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs548 : b548.2.all (fun w => decide (numericShortKey w = b548.1)) = true := by decide +kernel

private theorem baseline548 : (mixedCheck b548 || distinguishes numericPairs b548) = true := by
  rw [show mixedCheck b548 = true from (numericMixedCheck_eq b548).symm.trans (by decide +kernel : numericMixedCheck b548 = true), Bool.true_or]

private theorem pass548 : (mixedCheck b548 || distinguishes numericPairs b548 || distinguishes (singletonReturnKey 10) b548) = true := by
  rw [baseline548, Bool.true_or]

def b549 : Bucket := ([855, 198, 411], [[4, 4, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs549 : b549.2.all (fun w => decide (numericShortKey w = b549.1)) = true := by decide +kernel

private theorem baseline549 : (mixedCheck b549 || distinguishes numericPairs b549) = true := by
  rw [show mixedCheck b549 = true from (numericMixedCheck_eq b549).symm.trans (by decide +kernel : numericMixedCheck b549 = true), Bool.true_or]

private theorem pass549 : (mixedCheck b549 || distinguishes numericPairs b549 || distinguishes (singletonReturnKey 10) b549) = true := by
  rw [baseline549, Bool.true_or]

def b550 : Bucket := ([855, 201, 406], [[5, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs550 : b550.2.all (fun w => decide (numericShortKey w = b550.1)) = true := by decide +kernel

private theorem baseline550 : (mixedCheck b550 || distinguishes numericPairs b550) = true := by
  rw [show mixedCheck b550 = true from (numericMixedCheck_eq b550).symm.trans (by decide +kernel : numericMixedCheck b550 = true), Bool.true_or]

private theorem pass550 : (mixedCheck b550 || distinguishes numericPairs b550 || distinguishes (singletonReturnKey 10) b550) = true := by
  rw [baseline550, Bool.true_or]

def b551 : Bucket := ([856, 202, 410], [[4, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs551 : b551.2.all (fun w => decide (numericShortKey w = b551.1)) = true := by decide +kernel

private theorem baseline551 : (mixedCheck b551 || distinguishes numericPairs b551) = true := by
  rw [show mixedCheck b551 = true from (numericMixedCheck_eq b551).symm.trans (by decide +kernel : numericMixedCheck b551 = true), Bool.true_or]

private theorem pass551 : (mixedCheck b551 || distinguishes numericPairs b551 || distinguishes (singletonReturnKey 10) b551) = true := by
  rw [baseline551, Bool.true_or]

def b552 : Bucket := ([857, 197, 405], [[4, 4, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs552 : b552.2.all (fun w => decide (numericShortKey w = b552.1)) = true := by decide +kernel

private theorem baseline552 : (mixedCheck b552 || distinguishes numericPairs b552) = true := by
  rw [show mixedCheck b552 = true from (numericMixedCheck_eq b552).symm.trans (by decide +kernel : numericMixedCheck b552 = true), Bool.true_or]

private theorem pass552 : (mixedCheck b552 || distinguishes numericPairs b552 || distinguishes (singletonReturnKey 10) b552) = true := by
  rw [baseline552, Bool.true_or]

def b553 : Bucket := ([857, 221, 437], [[10, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs553 : b553.2.all (fun w => decide (numericShortKey w = b553.1)) = true := by decide +kernel

private theorem baseline553 : (mixedCheck b553 || distinguishes numericPairs b553) = true := by
  rw [show mixedCheck b553 = true from (numericMixedCheck_eq b553).symm.trans (by decide +kernel : numericMixedCheck b553 = true), Bool.true_or]

private theorem pass553 : (mixedCheck b553 || distinguishes numericPairs b553 || distinguishes (singletonReturnKey 10) b553) = true := by
  rw [baseline553, Bool.true_or]

def b554 : Bucket := ([858, 183, 371], [[5, 5, 3, 3, 3, 3, 3, 3, 1]])

private theorem hs554 : b554.2.all (fun w => decide (numericShortKey w = b554.1)) = true := by decide +kernel

private theorem baseline554 : (mixedCheck b554 || distinguishes numericPairs b554) = true := by
  rw [show mixedCheck b554 = true from (numericMixedCheck_eq b554).symm.trans (by decide +kernel : numericMixedCheck b554 = true), Bool.true_or]

private theorem pass554 : (mixedCheck b554 || distinguishes numericPairs b554 || distinguishes (singletonReturnKey 10) b554) = true := by
  rw [baseline554, Bool.true_or]

def b555 : Bucket := ([858, 192, 398], [[5, 3, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs555 : b555.2.all (fun w => decide (numericShortKey w = b555.1)) = true := by decide +kernel

private theorem baseline555 : (mixedCheck b555 || distinguishes numericPairs b555) = true := by
  rw [show mixedCheck b555 = true from (numericMixedCheck_eq b555).symm.trans (by decide +kernel : numericMixedCheck b555 = true), Bool.true_or]

private theorem pass555 : (mixedCheck b555 || distinguishes numericPairs b555 || distinguishes (singletonReturnKey 10) b555) = true := by
  rw [baseline555, Bool.true_or]

def b556 : Bucket := ([858, 212, 420], [[7, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs556 : b556.2.all (fun w => decide (numericShortKey w = b556.1)) = true := by decide +kernel

private theorem baseline556 : (mixedCheck b556 || distinguishes numericPairs b556) = true := by
  rw [show mixedCheck b556 = true from (numericMixedCheck_eq b556).symm.trans (by decide +kernel : numericMixedCheck b556 = true), Bool.true_or]

private theorem pass556 : (mixedCheck b556 || distinguishes numericPairs b556 || distinguishes (singletonReturnKey 10) b556) = true := by
  rw [baseline556, Bool.true_or]

def b557 : Bucket := ([860, 194, 412], [[7, 3, 3, 3, 3, 3, 3, 2, 2]])

private theorem hs557 : b557.2.all (fun w => decide (numericShortKey w = b557.1)) = true := by decide +kernel

private theorem baseline557 : (mixedCheck b557 || distinguishes numericPairs b557) = true := by
  rw [show mixedCheck b557 = true from (numericMixedCheck_eq b557).symm.trans (by decide +kernel : numericMixedCheck b557 = true), Bool.true_or]

private theorem pass557 : (mixedCheck b557 || distinguishes numericPairs b557 || distinguishes (singletonReturnKey 10) b557) = true := by
  rw [baseline557, Bool.true_or]

def b558 : Bucket := ([860, 214, 434], [[8, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs558 : b558.2.all (fun w => decide (numericShortKey w = b558.1)) = true := by decide +kernel

private theorem baseline558 : (mixedCheck b558 || distinguishes numericPairs b558) = true := by
  rw [show mixedCheck b558 = true from (numericMixedCheck_eq b558).symm.trans (by decide +kernel : numericMixedCheck b558 = true), Bool.true_or]

private theorem pass558 : (mixedCheck b558 || distinguishes numericPairs b558 || distinguishes (singletonReturnKey 10) b558) = true := by
  rw [baseline558, Bool.true_or]

def b559 : Bucket := ([861, 198, 388], [[5, 5, 5, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs559 : b559.2.all (fun w => decide (numericShortKey w = b559.1)) = true := by decide +kernel

private theorem baseline559 : (mixedCheck b559 || distinguishes numericPairs b559) = true := by
  rw [show mixedCheck b559 = true from (numericMixedCheck_eq b559).symm.trans (by decide +kernel : numericMixedCheck b559 = true), Bool.true_or]

private theorem pass559 : (mixedCheck b559 || distinguishes numericPairs b559 || distinguishes (singletonReturnKey 10) b559) = true := by
  rw [baseline559, Bool.true_or]

def b560 : Bucket := ([861, 210, 412], [[5, 5, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs560 : b560.2.all (fun w => decide (numericShortKey w = b560.1)) = true := by decide +kernel

private theorem baseline560 : (mixedCheck b560 || distinguishes numericPairs b560) = true := by
  rw [show mixedCheck b560 = true from (numericMixedCheck_eq b560).symm.trans (by decide +kernel : numericMixedCheck b560 = true), Bool.true_or]

private theorem pass560 : (mixedCheck b560 || distinguishes numericPairs b560 || distinguishes (singletonReturnKey 10) b560) = true := by
  rw [baseline560, Bool.true_or]

def b561 : Bucket := ([862, 201, 416], [[4, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs561 : b561.2.all (fun w => decide (numericShortKey w = b561.1)) = true := by decide +kernel

private theorem baseline561 : (mixedCheck b561 || distinguishes numericPairs b561) = true := by
  rw [show mixedCheck b561 = true from (numericMixedCheck_eq b561).symm.trans (by decide +kernel : numericMixedCheck b561 = true), Bool.true_or]

private theorem pass561 : (mixedCheck b561 || distinguishes numericPairs b561 || distinguishes (singletonReturnKey 10) b561) = true := by
  rw [baseline561, Bool.true_or]

def b562 : Bucket := ([863, 203, 410], [[5, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs562 : b562.2.all (fun w => decide (numericShortKey w = b562.1)) = true := by decide +kernel

private theorem baseline562 : (mixedCheck b562 || distinguishes numericPairs b562) = true := by
  rw [show mixedCheck b562 = true from (numericMixedCheck_eq b562).symm.trans (by decide +kernel : numericMixedCheck b562 = true), Bool.true_or]

private theorem pass562 : (mixedCheck b562 || distinguishes numericPairs b562 || distinguishes (singletonReturnKey 10) b562) = true := by
  rw [baseline562, Bool.true_or]

def b563 : Bucket := ([863, 205, 421], [[4, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs563 : b563.2.all (fun w => decide (numericShortKey w = b563.1)) = true := by decide +kernel

private theorem baseline563 : (mixedCheck b563 || distinguishes numericPairs b563) = true := by
  rw [show mixedCheck b563 = true from (numericMixedCheck_eq b563).symm.trans (by decide +kernel : numericMixedCheck b563 = true), Bool.true_or]

private theorem pass563 : (mixedCheck b563 || distinguishes numericPairs b563 || distinguishes (singletonReturnKey 10) b563) = true := by
  rw [baseline563, Bool.true_or]

def b564 : Bucket := ([865, 200, 418], [[4, 4, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs564 : b564.2.all (fun w => decide (numericShortKey w = b564.1)) = true := by decide +kernel

private theorem baseline564 : (mixedCheck b564 || distinguishes numericPairs b564) = true := by
  rw [show mixedCheck b564 = true from (numericMixedCheck_eq b564).symm.trans (by decide +kernel : numericMixedCheck b564 = true), Bool.true_or]

private theorem pass564 : (mixedCheck b564 || distinguishes numericPairs b564 || distinguishes (singletonReturnKey 10) b564) = true := by
  rw [baseline564, Bool.true_or]

def b565 : Bucket := ([865, 203, 417], [[4, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs565 : b565.2.all (fun w => decide (numericShortKey w = b565.1)) = true := by decide +kernel

private theorem baseline565 : (mixedCheck b565 || distinguishes numericPairs b565) = true := by
  rw [show mixedCheck b565 = true from (numericMixedCheck_eq b565).symm.trans (by decide +kernel : numericMixedCheck b565 = true), Bool.true_or]

private theorem pass565 : (mixedCheck b565 || distinguishes numericPairs b565 || distinguishes (singletonReturnKey 10) b565) = true := by
  rw [baseline565, Bool.true_or]

def b566 : Bucket := ([865, 219, 427], [[9, 9, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs566 : b566.2.all (fun w => decide (numericShortKey w = b566.1)) = true := by decide +kernel

private theorem baseline566 : (mixedCheck b566 || distinguishes numericPairs b566) = true := by
  rw [show mixedCheck b566 = true from (numericMixedCheck_eq b566).symm.trans (by decide +kernel : numericMixedCheck b566 = true), Bool.true_or]

private theorem pass566 : (mixedCheck b566 || distinguishes numericPairs b566 || distinguishes (singletonReturnKey 10) b566) = true := by
  rw [baseline566, Bool.true_or]

def b567 : Bucket := ([866, 190, 382], [[5, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs567 : b567.2.all (fun w => decide (numericShortKey w = b567.1)) = true := by decide +kernel

private theorem baseline567 : (mixedCheck b567 || distinguishes numericPairs b567) = true := by
  rw [show mixedCheck b567 = true from (numericMixedCheck_eq b567).symm.trans (by decide +kernel : numericMixedCheck b567 = true), Bool.true_or]

private theorem pass567 : (mixedCheck b567 || distinguishes numericPairs b567 || distinguishes (singletonReturnKey 10) b567) = true := by
  rw [baseline567, Bool.true_or]

def b568 : Bucket := ([866, 192, 404], [[6, 3, 3, 3, 3, 3, 2, 2, 2, 2]])

private theorem hs568 : b568.2.all (fun w => decide (numericShortKey w = b568.1)) = true := by decide +kernel

private theorem baseline568 : (mixedCheck b568 || distinguishes numericPairs b568) = true := by
  rw [show mixedCheck b568 = true from (numericMixedCheck_eq b568).symm.trans (by decide +kernel : numericMixedCheck b568 = true), Bool.true_or]

private theorem pass568 : (mixedCheck b568 || distinguishes numericPairs b568 || distinguishes (singletonReturnKey 10) b568) = true := by
  rw [baseline568, Bool.true_or]

def b569 : Bucket := ([866, 212, 428], [[10, 3, 2, 2, 2, 2, 2, 2, 2, 2], [10, 10, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs569 : b569.2.all (fun w => decide (numericShortKey w = b569.1)) = true := by decide +kernel

private theorem baseline569 : (mixedCheck b569 || distinguishes numericPairs b569) = true := by
  rw [show mixedCheck b569 = true from (numericMixedCheck_eq b569).symm.trans (by decide +kernel : numericMixedCheck b569 = true), Bool.true_or]

private theorem pass569 : (mixedCheck b569 || distinguishes numericPairs b569 || distinguishes (singletonReturnKey 10) b569) = true := by
  rw [baseline569, Bool.true_or]

def b570 : Bucket := ([866, 216, 440], [[7, 7, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs570 : b570.2.all (fun w => decide (numericShortKey w = b570.1)) = true := by decide +kernel

private theorem baseline570 : (mixedCheck b570 || distinguishes numericPairs b570) = true := by
  rw [show mixedCheck b570 = true from (numericMixedCheck_eq b570).symm.trans (by decide +kernel : numericMixedCheck b570 = true), Bool.true_or]

private theorem pass570 : (mixedCheck b570 || distinguishes numericPairs b570 || distinguishes (singletonReturnKey 10) b570) = true := by
  rw [baseline570, Bool.true_or]

def b571 : Bucket := ([867, 201, 416], [[4, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs571 : b571.2.all (fun w => decide (numericShortKey w = b571.1)) = true := by decide +kernel

private theorem baseline571 : (mixedCheck b571 || distinguishes numericPairs b571) = true := by
  rw [show mixedCheck b571 = true from (numericMixedCheck_eq b571).symm.trans (by decide +kernel : numericMixedCheck b571 = true), Bool.true_or]

private theorem pass571 : (mixedCheck b571 || distinguishes numericPairs b571 || distinguishes (singletonReturnKey 10) b571) = true := by
  rw [baseline571, Bool.true_or]

def b572 : Bucket := ([868, 219, 427], [[7, 7, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs572 : b572.2.all (fun w => decide (numericShortKey w = b572.1)) = true := by decide +kernel

private theorem baseline572 : (mixedCheck b572 || distinguishes numericPairs b572) = true := by
  rw [show mixedCheck b572 = true from (numericMixedCheck_eq b572).symm.trans (by decide +kernel : numericMixedCheck b572 = true), Bool.true_or]

private theorem pass572 : (mixedCheck b572 || distinguishes numericPairs b572 || distinguishes (singletonReturnKey 10) b572) = true := by
  rw [baseline572, Bool.true_or]

def b573 : Bucket := ([869, 197, 411], [[4, 4, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs573 : b573.2.all (fun w => decide (numericShortKey w = b573.1)) = true := by decide +kernel

private theorem baseline573 : (mixedCheck b573 || distinguishes numericPairs b573) = true := by
  rw [show mixedCheck b573 = true from (numericMixedCheck_eq b573).symm.trans (by decide +kernel : numericMixedCheck b573 = true), Bool.true_or]

private theorem pass573 : (mixedCheck b573 || distinguishes numericPairs b573 || distinguishes (singletonReturnKey 10) b573) = true := by
  rw [baseline573, Bool.true_or]

def b574 : Bucket := ([870, 200, 415], [[4, 4, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs574 : b574.2.all (fun w => decide (numericShortKey w = b574.1)) = true := by decide +kernel

private theorem baseline574 : (mixedCheck b574 || distinguishes numericPairs b574) = true := by
  rw [show mixedCheck b574 = true from (numericMixedCheck_eq b574).symm.trans (by decide +kernel : numericMixedCheck b574 = true), Bool.true_or]

private theorem pass574 : (mixedCheck b574 || distinguishes numericPairs b574 || distinguishes (singletonReturnKey 10) b574) = true := by
  rw [baseline574, Bool.true_or]

def b575 : Bucket := ([871, 189, 377], [[5, 5, 5, 3, 3, 3, 3, 2]])

private theorem hs575 : b575.2.all (fun w => decide (numericShortKey w = b575.1)) = true := by decide +kernel

private theorem baseline575 : (mixedCheck b575 || distinguishes numericPairs b575) = true := by
  rw [show mixedCheck b575 = true from (numericMixedCheck_eq b575).symm.trans (by decide +kernel : numericMixedCheck b575 = true), Bool.true_or]

private theorem pass575 : (mixedCheck b575 || distinguishes numericPairs b575 || distinguishes (singletonReturnKey 10) b575) = true := by
  rw [baseline575, Bool.true_or]

def chunk08 : List Bucket := [b512, b513, b514, b515, b516, b517, b518, b519, b520, b521, b522, b523, b524, b525, b526, b527, b528, b529, b530, b531, b532, b533, b534, b535, b536, b537, b538, b539, b540, b541, b542, b543, b544, b545, b546, b547, b548, b549, b550, b551, b552, b553, b554, b555, b556, b557, b558, b559, b560, b561, b562, b563, b564, b565, b566, b567, b568, b569, b570, b571, b572, b573, b574, b575]

theorem chunk08_checks : chunk08.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnKey 10) g) = true := by
  simp only [chunk08, List.all_cons, List.all_nil, Bool.true_and, pass512, pass513, pass514, pass515, pass516, pass517, pass518, pass519, pass520, pass521, pass522, pass523, pass524, pass525, pass526, pass527, pass528, pass529, pass530, pass531, pass532, pass533, pass534, pass535, pass536, pass537, pass538, pass539, pass540, pass541, pass542, pass543, pass544, pass545, pass546, pass547, pass548, pass549, pass550, pass551, pass552, pass553, pass554, pass555, pass556, pass557, pass558, pass559, pass560, pass561, pass562, pass563, pass564, pass565, pass566, pass567, pass568, pass569, pass570, pass571, pass572, pass573, pass574, pass575]

theorem chunk08_keys : chunk08.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk08, List.all_cons, List.all_nil, Bool.true_and, hs512, hs513, hs514, hs515, hs516, hs517, hs518, hs519, hs520, hs521, hs522, hs523, hs524, hs525, hs526, hs527, hs528, hs529, hs530, hs531, hs532, hs533, hs534, hs535, hs536, hs537, hs538, hs539, hs540, hs541, hs542, hs543, hs544, hs545, hs546, hs547, hs548, hs549, hs550, hs551, hs552, hs553, hs554, hs555, hs556, hs557, hs558, hs559, hs560, hs561, hs562, hs563, hs564, hs565, hs566, hs567, hs568, hs569, hs570, hs571, hs572, hs573, hs574, hs575]

end AllDiagrams.NumericCompact29
