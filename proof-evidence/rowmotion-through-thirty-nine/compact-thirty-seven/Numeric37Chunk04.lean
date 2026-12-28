import ReturnFeature

import ListCornerPeriodComparison

import MemoKey

namespace AllDiagrams.NumericCompact37

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b512 : Bucket := ([1211, 311, 577], [[5, 5, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs512 : b512.2.all (fun w => decide (numericShortKey w = b512.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline512 : (mixedCheck b512 || distinguishes numericPairs b512) = true := by
  rw [show mixedCheck b512 = true from (numericMixedCheck_eq b512).symm.trans (by decide +kernel : numericMixedCheck b512 = true), Bool.true_or]

private theorem pass512 : (mixedCheck b512 || distinguishes numericPairs b512 || distinguishes (singletonReturnSignature [32]) b512) = true := by
  rw [baseline512, Bool.true_or]

def b513 : Bucket := ([1211, 363, 810], [[13, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs513 : b513.2.all (fun w => decide (numericShortKey w = b513.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline513 : (mixedCheck b513 || distinguishes numericPairs b513) = true := by
  rw [show mixedCheck b513 = true from (numericMixedCheck_eq b513).symm.trans (by decide +kernel : numericMixedCheck b513 = true), Bool.true_or]

private theorem pass513 : (mixedCheck b513 || distinguishes numericPairs b513 || distinguishes (singletonReturnSignature [32]) b513) = true := by
  rw [baseline513, Bool.true_or]

def b514 : Bucket := ([1213, 295, 628], [[5, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs514 : b514.2.all (fun w => decide (numericShortKey w = b514.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline514 : (mixedCheck b514 || distinguishes numericPairs b514) = true := by
  rw [show mixedCheck b514 = true from (numericMixedCheck_eq b514).symm.trans (by decide +kernel : numericMixedCheck b514 = true), Bool.true_or]

private theorem pass514 : (mixedCheck b514 || distinguishes numericPairs b514 || distinguishes (singletonReturnSignature [32]) b514) = true := by
  rw [baseline514, Bool.true_or]

def b515 : Bucket := ([1213, 310, 623], [[9, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs515 : b515.2.all (fun w => decide (numericShortKey w = b515.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline515 : (mixedCheck b515 || distinguishes numericPairs b515) = true := by
  rw [show mixedCheck b515 = true from (numericMixedCheck_eq b515).symm.trans (by decide +kernel : numericMixedCheck b515 = true), Bool.true_or]

private theorem pass515 : (mixedCheck b515 || distinguishes numericPairs b515 || distinguishes (singletonReturnSignature [32]) b515) = true := by
  rw [baseline515, Bool.true_or]

def b516 : Bucket := ([1213, 365, 810], [[12, 10, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs516 : b516.2.all (fun w => decide (numericShortKey w = b516.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline516 : (mixedCheck b516 || distinguishes numericPairs b516) = true := by
  rw [show mixedCheck b516 = true from (numericMixedCheck_eq b516).symm.trans (by decide +kernel : numericMixedCheck b516 = true), Bool.true_or]

private theorem pass516 : (mixedCheck b516 || distinguishes numericPairs b516 || distinguishes (singletonReturnSignature [32]) b516) = true := by
  rw [baseline516, Bool.true_or]

def b517 : Bucket := ([1215, 275, 580], [[4, 4, 4, 4, 4, 4, 4, 4, 2, 2, 1]])

private theorem hs517 : b517.2.all (fun w => decide (numericShortKey w = b517.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline517 : (mixedCheck b517 || distinguishes numericPairs b517) = true := by
  rw [show mixedCheck b517 = true from (numericMixedCheck_eq b517).symm.trans (by decide +kernel : numericMixedCheck b517 = true), Bool.true_or]

private theorem pass517 : (mixedCheck b517 || distinguishes numericPairs b517 || distinguishes (singletonReturnSignature [32]) b517) = true := by
  rw [baseline517, Bool.true_or]

def b518 : Bucket := ([1216, 282, 596], [[4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs518 : b518.2.all (fun w => decide (numericShortKey w = b518.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline518 : (mixedCheck b518 || distinguishes numericPairs b518) = true := by
  rw [show mixedCheck b518 = true from (numericMixedCheck_eq b518).symm.trans (by decide +kernel : numericMixedCheck b518 = true), Bool.true_or]

private theorem pass518 : (mixedCheck b518 || distinguishes numericPairs b518 || distinguishes (singletonReturnSignature [32]) b518) = true := by
  rw [baseline518, Bool.true_or]

def b519 : Bucket := ([1216, 299, 580], [[5, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs519 : b519.2.all (fun w => decide (numericShortKey w = b519.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline519 : (mixedCheck b519 || distinguishes numericPairs b519) = true := by
  rw [show mixedCheck b519 = true from (numericMixedCheck_eq b519).symm.trans (by decide +kernel : numericMixedCheck b519 = true), Bool.true_or]

private theorem pass519 : (mixedCheck b519 || distinguishes numericPairs b519 || distinguishes (singletonReturnSignature [32]) b519) = true := by
  rw [baseline519, Bool.true_or]

def b520 : Bucket := ([1217, 291, 624], [[7, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs520 : b520.2.all (fun w => decide (numericShortKey w = b520.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline520 : (mixedCheck b520 || distinguishes numericPairs b520) = true := by
  rw [show mixedCheck b520 = true from (numericMixedCheck_eq b520).symm.trans (by decide +kernel : numericMixedCheck b520 = true), Bool.true_or]

private theorem pass520 : (mixedCheck b520 || distinguishes numericPairs b520 || distinguishes (singletonReturnSignature [32]) b520) = true := by
  rw [baseline520, Bool.true_or]

def b521 : Bucket := ([1218, 280, 616], [[4, 4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs521 : b521.2.all (fun w => decide (numericShortKey w = b521.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline521 : (mixedCheck b521 || distinguishes numericPairs b521) = true := by
  rw [show mixedCheck b521 = true from (numericMixedCheck_eq b521).symm.trans (by decide +kernel : numericMixedCheck b521 = true), Bool.true_or]

private theorem pass521 : (mixedCheck b521 || distinguishes numericPairs b521 || distinguishes (singletonReturnSignature [32]) b521) = true := by
  rw [baseline521, Bool.true_or]

def b522 : Bucket := ([1218, 301, 601], [[5, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs522 : b522.2.all (fun w => decide (numericShortKey w = b522.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline522 : (mixedCheck b522 || distinguishes numericPairs b522) = true := by
  rw [show mixedCheck b522 = true from (numericMixedCheck_eq b522).symm.trans (by decide +kernel : numericMixedCheck b522 = true), Bool.true_or]

private theorem pass522 : (mixedCheck b522 || distinguishes numericPairs b522 || distinguishes (singletonReturnSignature [32]) b522) = true := by
  rw [baseline522, Bool.true_or]

def b523 : Bucket := ([1218, 370, 810], [[17, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [17, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs523 : b523.2.all (fun w => decide (numericShortKey w = b523.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline523 : (mixedCheck b523 || distinguishes numericPairs b523) = true := by
  rw [show mixedCheck b523 = true from (numericMixedCheck_eq b523).symm.trans (by decide +kernel : numericMixedCheck b523 = true), Bool.true_or]

private theorem pass523 : (mixedCheck b523 || distinguishes numericPairs b523 || distinguishes (singletonReturnSignature [32]) b523) = true := by
  rw [baseline523, Bool.true_or]

def b524 : Bucket := ([1219, 334, 847], [[9, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs524 : b524.2.all (fun w => decide (numericShortKey w = b524.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline524 : (mixedCheck b524 || distinguishes numericPairs b524) = true := by
  rw [show mixedCheck b524 = true from (numericMixedCheck_eq b524).symm.trans (by decide +kernel : numericMixedCheck b524 = true), Bool.true_or]

private theorem pass524 : (mixedCheck b524 || distinguishes numericPairs b524 || distinguishes (singletonReturnSignature [32]) b524) = true := by
  rw [baseline524, Bool.true_or]

def b525 : Bucket := ([1219, 369, 812], [[16, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs525 : b525.2.all (fun w => decide (numericShortKey w = b525.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline525 : (mixedCheck b525 || distinguishes numericPairs b525) = true := by
  rw [show mixedCheck b525 = true from (numericMixedCheck_eq b525).symm.trans (by decide +kernel : numericMixedCheck b525 = true), Bool.true_or]

private theorem pass525 : (mixedCheck b525 || distinguishes numericPairs b525 || distinguishes (singletonReturnSignature [32]) b525) = true := by
  rw [baseline525, Bool.true_or]

def b526 : Bucket := ([1220, 342, 840], [[10, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs526 : b526.2.all (fun w => decide (numericShortKey w = b526.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline526 : (mixedCheck b526 || distinguishes numericPairs b526) = true := by
  rw [show mixedCheck b526 = true from (numericMixedCheck_eq b526).symm.trans (by decide +kernel : numericMixedCheck b526 = true), Bool.true_or]

private theorem pass526 : (mixedCheck b526 || distinguishes numericPairs b526 || distinguishes (singletonReturnSignature [32]) b526) = true := by
  rw [baseline526, Bool.true_or]

def b527 : Bucket := ([1221, 297, 615], [[4, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs527 : b527.2.all (fun w => decide (numericShortKey w = b527.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline527 : (mixedCheck b527 || distinguishes numericPairs b527) = true := by
  rw [show mixedCheck b527 = true from (numericMixedCheck_eq b527).symm.trans (by decide +kernel : numericMixedCheck b527 = true), Bool.true_or]

private theorem pass527 : (mixedCheck b527 || distinguishes numericPairs b527 || distinguishes (singletonReturnSignature [32]) b527) = true := by
  rw [baseline527, Bool.true_or]

def b528 : Bucket := ([1221, 301, 583], [[5, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs528 : b528.2.all (fun w => decide (numericShortKey w = b528.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline528 : (mixedCheck b528 || distinguishes numericPairs b528) = true := by
  rw [show mixedCheck b528 = true from (numericMixedCheck_eq b528).symm.trans (by decide +kernel : numericMixedCheck b528 = true), Bool.true_or]

private theorem pass528 : (mixedCheck b528 || distinguishes numericPairs b528 || distinguishes (singletonReturnSignature [32]) b528) = true := by
  rw [baseline528, Bool.true_or]

def b529 : Bucket := ([1226, 300, 642], [[5, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs529 : b529.2.all (fun w => decide (numericShortKey w = b529.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline529 : (mixedCheck b529 || distinguishes numericPairs b529) = true := by
  rw [show mixedCheck b529 = true from (numericMixedCheck_eq b529).symm.trans (by decide +kernel : numericMixedCheck b529 = true), Bool.true_or]

private theorem pass529 : (mixedCheck b529 || distinguishes numericPairs b529 || distinguishes (singletonReturnSignature [32]) b529) = true := by
  rw [baseline529, Bool.true_or]

def b530 : Bucket := ([1230, 344, 658], [[13, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs530 : b530.2.all (fun w => decide (numericShortKey w = b530.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline530 : (mixedCheck b530 || distinguishes numericPairs b530) = true := by
  rw [show mixedCheck b530 = true from (numericMixedCheck_eq b530).symm.trans (by decide +kernel : numericMixedCheck b530 = true), Bool.true_or]

private theorem pass530 : (mixedCheck b530 || distinguishes numericPairs b530 || distinguishes (singletonReturnSignature [32]) b530) = true := by
  rw [baseline530, Bool.true_or]

def b531 : Bucket := ([1232, 278, 591], [[4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 1]])

private theorem hs531 : b531.2.all (fun w => decide (numericShortKey w = b531.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline531 : (mixedCheck b531 || distinguishes numericPairs b531) = true := by
  rw [show mixedCheck b531 = true from (numericMixedCheck_eq b531).symm.trans (by decide +kernel : numericMixedCheck b531 = true), Bool.true_or]

private theorem pass531 : (mixedCheck b531 || distinguishes numericPairs b531 || distinguishes (singletonReturnSignature [32]) b531) = true := by
  rw [baseline531, Bool.true_or]

def b532 : Bucket := ([1232, 288, 606], [[4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs532 : b532.2.all (fun w => decide (numericShortKey w = b532.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline532 : (mixedCheck b532 || distinguishes numericPairs b532) = true := by
  rw [show mixedCheck b532 = true from (numericMixedCheck_eq b532).symm.trans (by decide +kernel : numericMixedCheck b532 = true), Bool.true_or]

private theorem pass532 : (mixedCheck b532 || distinguishes numericPairs b532 || distinguishes (singletonReturnSignature [32]) b532) = true := by
  rw [baseline532, Bool.true_or]

def b533 : Bucket := ([1233, 280, 600], [[4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 2]])

private theorem hs533 : b533.2.all (fun w => decide (numericShortKey w = b533.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline533 : (mixedCheck b533 || distinguishes numericPairs b533) = true := by
  rw [show mixedCheck b533 = true from (numericMixedCheck_eq b533).symm.trans (by decide +kernel : numericMixedCheck b533 = true), Bool.true_or]

private theorem pass533 : (mixedCheck b533 || distinguishes numericPairs b533 || distinguishes (singletonReturnSignature [32]) b533) = true := by
  rw [baseline533, Bool.true_or]

def b534 : Bucket := ([1235, 293, 640], [[5, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs534 : b534.2.all (fun w => decide (numericShortKey w = b534.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline534 : (mixedCheck b534 || distinguishes numericPairs b534) = true := by
  rw [show mixedCheck b534 = true from (numericMixedCheck_eq b534).symm.trans (by decide +kernel : numericMixedCheck b534 = true), Bool.true_or]

private theorem pass534 : (mixedCheck b534 || distinguishes numericPairs b534 || distinguishes (singletonReturnSignature [32]) b534) = true := by
  rw [baseline534, Bool.true_or]

def b535 : Bucket := ([1235, 305, 649], [[4, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs535 : b535.2.all (fun w => decide (numericShortKey w = b535.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline535 : (mixedCheck b535 || distinguishes numericPairs b535) = true := by
  rw [show mixedCheck b535 = true from (numericMixedCheck_eq b535).symm.trans (by decide +kernel : numericMixedCheck b535 = true), Bool.true_or]

private theorem pass535 : (mixedCheck b535 || distinguishes numericPairs b535 || distinguishes (singletonReturnSignature [32]) b535) = true := by
  rw [baseline535, Bool.true_or]

def b536 : Bucket := ([1235, 309, 624], [[8, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs536 : b536.2.all (fun w => decide (numericShortKey w = b536.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline536 : (mixedCheck b536 || distinguishes numericPairs b536) = true := by
  rw [show mixedCheck b536 = true from (numericMixedCheck_eq b536).symm.trans (by decide +kernel : numericMixedCheck b536 = true), Bool.true_or]

private theorem pass536 : (mixedCheck b536 || distinguishes numericPairs b536 || distinguishes (singletonReturnSignature [32]) b536) = true := by
  rw [baseline536, Bool.true_or]

def b537 : Bucket := ([1236, 268, 592], [[5, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs537 : b537.2.all (fun w => decide (numericShortKey w = b537.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline537 : (mixedCheck b537 || distinguishes numericPairs b537) = true := by
  rw [show mixedCheck b537 = true from (numericMixedCheck_eq b537).symm.trans (by decide +kernel : numericMixedCheck b537 = true), Bool.true_or]

private theorem pass537 : (mixedCheck b537 || distinguishes numericPairs b537 || distinguishes (singletonReturnSignature [32]) b537) = true := by
  rw [baseline537, Bool.true_or]

def b538 : Bucket := ([1237, 366, 833], [[12, 8, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs538 : b538.2.all (fun w => decide (numericShortKey w = b538.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline538 : (mixedCheck b538 || distinguishes numericPairs b538) = true := by
  rw [show mixedCheck b538 = true from (numericMixedCheck_eq b538).symm.trans (by decide +kernel : numericMixedCheck b538 = true), Bool.true_or]

private theorem pass538 : (mixedCheck b538 || distinguishes numericPairs b538 || distinguishes (singletonReturnSignature [32]) b538) = true := by
  rw [baseline538, Bool.true_or]

def b539 : Bucket := ([1237, 367, 832], [[12, 9, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs539 : b539.2.all (fun w => decide (numericShortKey w = b539.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline539 : (mixedCheck b539 || distinguishes numericPairs b539) = true := by
  rw [show mixedCheck b539 = true from (numericMixedCheck_eq b539).symm.trans (by decide +kernel : numericMixedCheck b539 = true), Bool.true_or]

private theorem pass539 : (mixedCheck b539 || distinguishes numericPairs b539 || distinguishes (singletonReturnSignature [32]) b539) = true := by
  rw [baseline539, Bool.true_or]

def b540 : Bucket := ([1239, 354, 847], [[13, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs540 : b540.2.all (fun w => decide (numericShortKey w = b540.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline540 : (mixedCheck b540 || distinguishes numericPairs b540) = true := by
  rw [show mixedCheck b540 = true from (numericMixedCheck_eq b540).symm.trans (by decide +kernel : numericMixedCheck b540 = true), Bool.true_or]

private theorem pass540 : (mixedCheck b540 || distinguishes numericPairs b540 || distinguishes (singletonReturnSignature [32]) b540) = true := by
  rw [baseline540, Bool.true_or]

def b541 : Bucket := ([1241, 285, 610], [[4, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs541 : b541.2.all (fun w => decide (numericShortKey w = b541.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline541 : (mixedCheck b541 || distinguishes numericPairs b541) = true := by
  rw [show mixedCheck b541 = true from (numericMixedCheck_eq b541).symm.trans (by decide +kernel : numericMixedCheck b541 = true), Bool.true_or]

private theorem pass541 : (mixedCheck b541 || distinguishes numericPairs b541 || distinguishes (singletonReturnSignature [32]) b541) = true := by
  rw [baseline541, Bool.true_or]

def b542 : Bucket := ([1242, 259, 539], [[5, 5, 5, 5, 5, 5, 5, 2]])

private theorem hs542 : b542.2.all (fun w => decide (numericShortKey w = b542.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline542 : (mixedCheck b542 || distinguishes numericPairs b542) = true := by
  rw [show mixedCheck b542 = true from (numericMixedCheck_eq b542).symm.trans (by decide +kernel : numericMixedCheck b542 = true), Bool.true_or]

private theorem pass542 : (mixedCheck b542 || distinguishes numericPairs b542 || distinguishes (singletonReturnSignature [32]) b542) = true := by
  rw [baseline542, Bool.true_or]

def b543 : Bucket := ([1243, 355, 850], [[12, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs543 : b543.2.all (fun w => decide (numericShortKey w = b543.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline543 : (mixedCheck b543 || distinguishes numericPairs b543) = true := by
  rw [show mixedCheck b543 = true from (numericMixedCheck_eq b543).symm.trans (by decide +kernel : numericMixedCheck b543 = true), Bool.true_or]

private theorem pass543 : (mixedCheck b543 || distinguishes numericPairs b543 || distinguishes (singletonReturnSignature [32]) b543) = true := by
  rw [baseline543, Bool.true_or]

def b544 : Bucket := ([1246, 280, 599], [[4, 4, 4, 4, 4, 4, 4, 3, 3, 2, 1]])

private theorem hs544 : b544.2.all (fun w => decide (numericShortKey w = b544.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline544 : (mixedCheck b544 || distinguishes numericPairs b544) = true := by
  rw [show mixedCheck b544 = true from (numericMixedCheck_eq b544).symm.trans (by decide +kernel : numericMixedCheck b544 = true), Bool.true_or]

private theorem pass544 : (mixedCheck b544 || distinguishes numericPairs b544 || distinguishes (singletonReturnSignature [32]) b544) = true := by
  rw [baseline544, Bool.true_or]

def b545 : Bucket := ([1246, 340, 868], [[9, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs545 : b545.2.all (fun w => decide (numericShortKey w = b545.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline545 : (mixedCheck b545 || distinguishes numericPairs b545) = true := by
  rw [show mixedCheck b545 = true from (numericMixedCheck_eq b545).symm.trans (by decide +kernel : numericMixedCheck b545 = true), Bool.true_or]

private theorem pass545 : (mixedCheck b545 || distinguishes numericPairs b545 || distinguishes (singletonReturnSignature [32]) b545) = true := by
  rw [baseline545, Bool.true_or]

def b546 : Bucket := ([1246, 363, 845], [[13, 11, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs546 : b546.2.all (fun w => decide (numericShortKey w = b546.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline546 : (mixedCheck b546 || distinguishes numericPairs b546) = true := by
  rw [show mixedCheck b546 = true from (numericMixedCheck_eq b546).symm.trans (by decide +kernel : numericMixedCheck b546 = true), Bool.true_or]

private theorem pass546 : (mixedCheck b546 || distinguishes numericPairs b546 || distinguishes (singletonReturnSignature [32]) b546) = true := by
  rw [baseline546, Bool.true_or]

def b547 : Bucket := ([1250, 285, 605], [[4, 4, 4, 4, 4, 4, 4, 3, 2, 2, 2]])

private theorem hs547 : b547.2.all (fun w => decide (numericShortKey w = b547.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline547 : (mixedCheck b547 || distinguishes numericPairs b547) = true := by
  rw [show mixedCheck b547 = true from (numericMixedCheck_eq b547).symm.trans (by decide +kernel : numericMixedCheck b547 = true), Bool.true_or]

private theorem pass547 : (mixedCheck b547 || distinguishes numericPairs b547 || distinguishes (singletonReturnSignature [32]) b547) = true := by
  rw [baseline547, Bool.true_or]

def b548 : Bucket := ([1250, 299, 649], [[5, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs548 : b548.2.all (fun w => decide (numericShortKey w = b548.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline548 : (mixedCheck b548 || distinguishes numericPairs b548) = true := by
  rw [show mixedCheck b548 = true from (numericMixedCheck_eq b548).symm.trans (by decide +kernel : numericMixedCheck b548 = true), Bool.true_or]

private theorem pass548 : (mixedCheck b548 || distinguishes numericPairs b548 || distinguishes (singletonReturnSignature [32]) b548) = true := by
  rw [baseline548, Bool.true_or]

def b549 : Bucket := ([1252, 339, 875], [[9, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs549 : b549.2.all (fun w => decide (numericShortKey w = b549.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline549 : (mixedCheck b549 || distinguishes numericPairs b549) = true := by
  rw [show mixedCheck b549 = true from (numericMixedCheck_eq b549).symm.trans (by decide +kernel : numericMixedCheck b549 = true), Bool.true_or]

private theorem pass549 : (mixedCheck b549 || distinguishes numericPairs b549 || distinguishes (singletonReturnSignature [32]) b549) = true := by
  rw [baseline549, Bool.true_or]

def b550 : Bucket := ([1257, 309, 623], [[4, 3, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs550 : b550.2.all (fun w => decide (numericShortKey w = b550.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline550 : (mixedCheck b550 || distinguishes numericPairs b550) = true := by
  rw [show mixedCheck b550 = true from (numericMixedCheck_eq b550).symm.trans (by decide +kernel : numericMixedCheck b550 = true), Bool.true_or]

private theorem pass550 : (mixedCheck b550 || distinguishes numericPairs b550 || distinguishes (singletonReturnSignature [32]) b550) = true := by
  rw [baseline550, Bool.true_or]

def b551 : Bucket := ([1257, 369, 850], [[14, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs551 : b551.2.all (fun w => decide (numericShortKey w = b551.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline551 : (mixedCheck b551 || distinguishes numericPairs b551) = true := by
  rw [show mixedCheck b551 = true from (numericMixedCheck_eq b551).symm.trans (by decide +kernel : numericMixedCheck b551 = true), Bool.true_or]

private theorem pass551 : (mixedCheck b551 || distinguishes numericPairs b551 || distinguishes (singletonReturnSignature [32]) b551) = true := by
  rw [baseline551, Bool.true_or]

def b552 : Bucket := ([1260, 288, 636], [[4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs552 : b552.2.all (fun w => decide (numericShortKey w = b552.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline552 : (mixedCheck b552 || distinguishes numericPairs b552) = true := by
  rw [show mixedCheck b552 = true from (numericMixedCheck_eq b552).symm.trans (by decide +kernel : numericMixedCheck b552 = true), Bool.true_or]

private theorem pass552 : (mixedCheck b552 || distinguishes numericPairs b552 || distinguishes (singletonReturnSignature [32]) b552) = true := by
  rw [baseline552, Bool.true_or]

def b553 : Bucket := ([1260, 337, 725], [[11, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs553 : b553.2.all (fun w => decide (numericShortKey w = b553.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline553 : (mixedCheck b553 || distinguishes numericPairs b553) = true := by
  rw [show mixedCheck b553 = true from (numericMixedCheck_eq b553).symm.trans (by decide +kernel : numericMixedCheck b553 = true), Bool.true_or]

private theorem pass553 : (mixedCheck b553 || distinguishes numericPairs b553 || distinguishes (singletonReturnSignature [32]) b553) = true := by
  rw [baseline553, Bool.true_or]

def b554 : Bucket := ([1260, 342, 880], [[10, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs554 : b554.2.all (fun w => decide (numericShortKey w = b554.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline554 : (mixedCheck b554 || distinguishes numericPairs b554) = true := by
  rw [show mixedCheck b554 = true from (numericMixedCheck_eq b554).symm.trans (by decide +kernel : numericMixedCheck b554 = true), Bool.true_or]

private theorem pass554 : (mixedCheck b554 || distinguishes numericPairs b554 || distinguishes (singletonReturnSignature [32]) b554) = true := by
  rw [baseline554, Bool.true_or]

def b555 : Bucket := ([1261, 298, 655], [[5, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs555 : b555.2.all (fun w => decide (numericShortKey w = b555.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline555 : (mixedCheck b555 || distinguishes numericPairs b555) = true := by
  rw [show mixedCheck b555 = true from (numericMixedCheck_eq b555).symm.trans (by decide +kernel : numericMixedCheck b555 = true), Bool.true_or]

private theorem pass555 : (mixedCheck b555 || distinguishes numericPairs b555 || distinguishes (singletonReturnSignature [32]) b555) = true := by
  rw [baseline555, Bool.true_or]

def b556 : Bucket := ([1261, 310, 655], [[9, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs556 : b556.2.all (fun w => decide (numericShortKey w = b556.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline556 : (mixedCheck b556 || distinguishes numericPairs b556) = true := by
  rw [show mixedCheck b556 = true from (numericMixedCheck_eq b556).symm.trans (by decide +kernel : numericMixedCheck b556 = true), Bool.true_or]

private theorem pass556 : (mixedCheck b556 || distinguishes numericPairs b556 || distinguishes (singletonReturnSignature [32]) b556) = true := by
  rw [baseline556, Bool.true_or]

def b557 : Bucket := ([1261, 341, 882], [[9, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs557 : b557.2.all (fun w => decide (numericShortKey w = b557.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline557 : (mixedCheck b557 || distinguishes numericPairs b557) = true := by
  rw [show mixedCheck b557 = true from (numericMixedCheck_eq b557).symm.trans (by decide +kernel : numericMixedCheck b557 = true), Bool.true_or]

private theorem pass557 : (mixedCheck b557 || distinguishes numericPairs b557 || distinguishes (singletonReturnSignature [32]) b557) = true := by
  rw [baseline557, Bool.true_or]

def b558 : Bucket := ([1263, 293, 617], [[7, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs558 : b558.2.all (fun w => decide (numericShortKey w = b558.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline558 : (mixedCheck b558 || distinguishes numericPairs b558) = true := by
  rw [show mixedCheck b558 = true from (numericMixedCheck_eq b558).symm.trans (by decide +kernel : numericMixedCheck b558 = true), Bool.true_or]

private theorem pass558 : (mixedCheck b558 || distinguishes numericPairs b558 || distinguishes (singletonReturnSignature [32]) b558) = true := by
  rw [baseline558, Bool.true_or]

def b559 : Bucket := ([1263, 310, 629], [[4, 4, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs559 : b559.2.all (fun w => decide (numericShortKey w = b559.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline559 : (mixedCheck b559 || distinguishes numericPairs b559) = true := by
  rw [show mixedCheck b559 = true from (numericMixedCheck_eq b559).symm.trans (by decide +kernel : numericMixedCheck b559 = true), Bool.true_or]

private theorem pass559 : (mixedCheck b559 || distinguishes numericPairs b559 || distinguishes (singletonReturnSignature [32]) b559) = true := by
  rw [baseline559, Bool.true_or]

def b560 : Bucket := ([1266, 268, 554], [[5, 5, 5, 5, 5, 4, 4, 4]])

private theorem hs560 : b560.2.all (fun w => decide (numericShortKey w = b560.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline560 : (mixedCheck b560 || distinguishes numericPairs b560) = true := by
  rw [show mixedCheck b560 = true from (numericMixedCheck_eq b560).symm.trans (by decide +kernel : numericMixedCheck b560 = true), Bool.true_or]

private theorem pass560 : (mixedCheck b560 || distinguishes numericPairs b560 || distinguishes (singletonReturnSignature [32]) b560) = true := by
  rw [baseline560, Bool.true_or]

def b561 : Bucket := ([1266, 300, 658], [[5, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs561 : b561.2.all (fun w => decide (numericShortKey w = b561.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline561 : (mixedCheck b561 || distinguishes numericPairs b561) = true := by
  rw [show mixedCheck b561 = true from (numericMixedCheck_eq b561).symm.trans (by decide +kernel : numericMixedCheck b561 = true), Bool.true_or]

private theorem pass561 : (mixedCheck b561 || distinguishes numericPairs b561 || distinguishes (singletonReturnSignature [32]) b561) = true := by
  rw [baseline561, Bool.true_or]

def b562 : Bucket := ([1267, 286, 618], [[4, 4, 4, 4, 4, 4, 3, 3, 3, 2, 2]])

private theorem hs562 : b562.2.all (fun w => decide (numericShortKey w = b562.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline562 : (mixedCheck b562 || distinguishes numericPairs b562) = true := by
  rw [show mixedCheck b562 = true from (numericMixedCheck_eq b562).symm.trans (by decide +kernel : numericMixedCheck b562 = true), Bool.true_or]

private theorem pass562 : (mixedCheck b562 || distinguishes numericPairs b562 || distinguishes (singletonReturnSignature [32]) b562) = true := by
  rw [baseline562, Bool.true_or]

def b563 : Bucket := ([1268, 270, 594], [[4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1, 1]])

private theorem hs563 : b563.2.all (fun w => decide (numericShortKey w = b563.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline563 : (mixedCheck b563 || distinguishes numericPairs b563) = true := by
  rw [show mixedCheck b563 = true from (numericMixedCheck_eq b563).symm.trans (by decide +kernel : numericMixedCheck b563 = true), Bool.true_or]

private theorem pass563 : (mixedCheck b563 || distinguishes numericPairs b563 || distinguishes (singletonReturnSignature [32]) b563) = true := by
  rw [baseline563, Bool.true_or]

def b564 : Bucket := ([1270, 288, 624], [[4, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs564 : b564.2.all (fun w => decide (numericShortKey w = b564.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline564 : (mixedCheck b564 || distinguishes numericPairs b564) = true := by
  rw [show mixedCheck b564 = true from (numericMixedCheck_eq b564).symm.trans (by decide +kernel : numericMixedCheck b564 = true), Bool.true_or]

private theorem pass564 : (mixedCheck b564 || distinguishes numericPairs b564 || distinguishes (singletonReturnSignature [32]) b564) = true := by
  rw [baseline564, Bool.true_or]

def b565 : Bucket := ([1270, 304, 626], [[4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs565 : b565.2.all (fun w => decide (numericShortKey w = b565.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline565 : (mixedCheck b565 || distinguishes numericPairs b565) = true := by
  rw [show mixedCheck b565 = true from (numericMixedCheck_eq b565).symm.trans (by decide +kernel : numericMixedCheck b565 = true), Bool.true_or]

private theorem pass565 : (mixedCheck b565 || distinguishes numericPairs b565 || distinguishes (singletonReturnSignature [32]) b565) = true := by
  rw [baseline565, Bool.true_or]

def b566 : Bucket := ([1270, 306, 670], [[7, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs566 : b566.2.all (fun w => decide (numericShortKey w = b566.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline566 : (mixedCheck b566 || distinguishes numericPairs b566) = true := by
  rw [show mixedCheck b566 = true from (numericMixedCheck_eq b566).symm.trans (by decide +kernel : numericMixedCheck b566 = true), Bool.true_or]

private theorem pass566 : (mixedCheck b566 || distinguishes numericPairs b566 || distinguishes (singletonReturnSignature [32]) b566) = true := by
  rw [baseline566, Bool.true_or]

def b567 : Bucket := ([1270, 352, 682], [[14, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs567 : b567.2.all (fun w => decide (numericShortKey w = b567.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline567 : (mixedCheck b567 || distinguishes numericPairs b567) = true := by
  rw [show mixedCheck b567 = true from (numericMixedCheck_eq b567).symm.trans (by decide +kernel : numericMixedCheck b567 = true), Bool.true_or]

private theorem pass567 : (mixedCheck b567 || distinguishes numericPairs b567 || distinguishes (singletonReturnSignature [32]) b567) = true := by
  rw [baseline567, Bool.true_or]

def b568 : Bucket := ([1270, 352, 880], [[12, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs568 : b568.2.all (fun w => decide (numericShortKey w = b568.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline568 : (mixedCheck b568 || distinguishes numericPairs b568) = true := by
  rw [show mixedCheck b568 = true from (numericMixedCheck_eq b568).symm.trans (by decide +kernel : numericMixedCheck b568 = true), Bool.true_or]

private theorem pass568 : (mixedCheck b568 || distinguishes numericPairs b568 || distinguishes (singletonReturnSignature [32]) b568) = true := by
  rw [baseline568, Bool.true_or]

def b569 : Bucket := ([1271, 291, 669], [[5, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs569 : b569.2.all (fun w => decide (numericShortKey w = b569.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline569 : (mixedCheck b569 || distinguishes numericPairs b569) = true := by
  rw [show mixedCheck b569 = true from (numericMixedCheck_eq b569).symm.trans (by decide +kernel : numericMixedCheck b569 = true), Bool.true_or]

private theorem pass569 : (mixedCheck b569 || distinguishes numericPairs b569 || distinguishes (singletonReturnSignature [32]) b569) = true := by
  rw [baseline569, Bool.true_or]

def b570 : Bucket := ([1274, 270, 560], [[5, 5, 5, 5, 5, 5, 4, 3]])

private theorem hs570 : b570.2.all (fun w => decide (numericShortKey w = b570.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline570 : (mixedCheck b570 || distinguishes numericPairs b570) = true := by
  rw [show mixedCheck b570 = true from (numericMixedCheck_eq b570).symm.trans (by decide +kernel : numericMixedCheck b570 = true), Bool.true_or]

private theorem pass570 : (mixedCheck b570 || distinguishes numericPairs b570 || distinguishes (singletonReturnSignature [32]) b570) = true := by
  rw [baseline570, Bool.true_or]

def b571 : Bucket := ([1274, 369, 867], [[13, 7, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs571 : b571.2.all (fun w => decide (numericShortKey w = b571.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline571 : (mixedCheck b571 || distinguishes numericPairs b571) = true := by
  rw [show mixedCheck b571 = true from (numericMixedCheck_eq b571).symm.trans (by decide +kernel : numericMixedCheck b571 = true), Bool.true_or]

private theorem pass571 : (mixedCheck b571 || distinguishes numericPairs b571 || distinguishes (singletonReturnSignature [32]) b571) = true := by
  rw [baseline571, Bool.true_or]

def b572 : Bucket := ([1277, 289, 628], [[4, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs572 : b572.2.all (fun w => decide (numericShortKey w = b572.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline572 : (mixedCheck b572 || distinguishes numericPairs b572) = true := by
  rw [show mixedCheck b572 = true from (numericMixedCheck_eq b572).symm.trans (by decide +kernel : numericMixedCheck b572 = true), Bool.true_or]

private theorem pass572 : (mixedCheck b572 || distinguishes numericPairs b572 || distinguishes (singletonReturnSignature [32]) b572) = true := by
  rw [baseline572, Bool.true_or]

def b573 : Bucket := ([1277, 348, 891], [[11, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs573 : b573.2.all (fun w => decide (numericShortKey w = b573.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline573 : (mixedCheck b573 || distinguishes numericPairs b573) = true := by
  rw [show mixedCheck b573 = true from (numericMixedCheck_eq b573).symm.trans (by decide +kernel : numericMixedCheck b573 = true), Bool.true_or]

private theorem pass573 : (mixedCheck b573 || distinguishes numericPairs b573 || distinguishes (singletonReturnSignature [32]) b573) = true := by
  rw [baseline573, Bool.true_or]

def b574 : Bucket := ([1279, 271, 601], [[4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 1]])

private theorem hs574 : b574.2.all (fun w => decide (numericShortKey w = b574.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline574 : (mixedCheck b574 || distinguishes numericPairs b574) = true := by
  rw [show mixedCheck b574 = true from (numericMixedCheck_eq b574).symm.trans (by decide +kernel : numericMixedCheck b574 = true), Bool.true_or]

private theorem pass574 : (mixedCheck b574 || distinguishes numericPairs b574 || distinguishes (singletonReturnSignature [32]) b574) = true := by
  rw [baseline574, Bool.true_or]

def b575 : Bucket := ([1279, 289, 625], [[6, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs575 : b575.2.all (fun w => decide (numericShortKey w = b575.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline575 : (mixedCheck b575 || distinguishes numericPairs b575) = true := by
  rw [show mixedCheck b575 = true from (numericMixedCheck_eq b575).symm.trans (by decide +kernel : numericMixedCheck b575 = true), Bool.true_or]

private theorem pass575 : (mixedCheck b575 || distinguishes numericPairs b575 || distinguishes (singletonReturnSignature [32]) b575) = true := by
  rw [baseline575, Bool.true_or]

def b576 : Bucket := ([1281, 363, 880], [[13, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs576 : b576.2.all (fun w => decide (numericShortKey w = b576.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline576 : (mixedCheck b576 || distinguishes numericPairs b576) = true := by
  rw [show mixedCheck b576 = true from (numericMixedCheck_eq b576).symm.trans (by decide +kernel : numericMixedCheck b576 = true), Bool.true_or]

private theorem pass576 : (mixedCheck b576 || distinguishes numericPairs b576 || distinguishes (singletonReturnSignature [32]) b576) = true := by
  rw [baseline576, Bool.true_or]

def b577 : Bucket := ([1282, 348, 896], [[10, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs577 : b577.2.all (fun w => decide (numericShortKey w = b577.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline577 : (mixedCheck b577 || distinguishes numericPairs b577) = true := by
  rw [show mixedCheck b577 = true from (numericMixedCheck_eq b577).symm.trans (by decide +kernel : numericMixedCheck b577 = true), Bool.true_or]

private theorem pass577 : (mixedCheck b577 || distinguishes numericPairs b577 || distinguishes (singletonReturnSignature [32]) b577) = true := by
  rw [baseline577, Bool.true_or]

def b578 : Bucket := ([1282, 353, 891], [[11, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs578 : b578.2.all (fun w => decide (numericShortKey w = b578.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline578 : (mixedCheck b578 || distinguishes numericPairs b578) = true := by
  rw [show mixedCheck b578 = true from (numericMixedCheck_eq b578).symm.trans (by decide +kernel : numericMixedCheck b578 = true), Bool.true_or]

private theorem pass578 : (mixedCheck b578 || distinguishes numericPairs b578 || distinguishes (singletonReturnSignature [32]) b578) = true := by
  rw [baseline578, Bool.true_or]

def b579 : Bucket := ([1283, 284, 649], [[5, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs579 : b579.2.all (fun w => decide (numericShortKey w = b579.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline579 : (mixedCheck b579 || distinguishes numericPairs b579) = true := by
  rw [show mixedCheck b579 = true from (numericMixedCheck_eq b579).symm.trans (by decide +kernel : numericMixedCheck b579 = true), Bool.true_or]

private theorem pass579 : (mixedCheck b579 || distinguishes numericPairs b579 || distinguishes (singletonReturnSignature [32]) b579) = true := by
  rw [baseline579, Bool.true_or]

def b580 : Bucket := ([1285, 290, 627], [[6, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs580 : b580.2.all (fun w => decide (numericShortKey w = b580.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline580 : (mixedCheck b580 || distinguishes numericPairs b580) = true := by
  rw [show mixedCheck b580 = true from (numericMixedCheck_eq b580).symm.trans (by decide +kernel : numericMixedCheck b580 = true), Bool.true_or]

private theorem pass580 : (mixedCheck b580 || distinguishes numericPairs b580 || distinguishes (singletonReturnSignature [32]) b580) = true := by
  rw [baseline580, Bool.true_or]

def b581 : Bucket := ([1285, 303, 636], [[4, 3, 3, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs581 : b581.2.all (fun w => decide (numericShortKey w = b581.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline581 : (mixedCheck b581 || distinguishes numericPairs b581) = true := by
  rw [show mixedCheck b581 = true from (numericMixedCheck_eq b581).symm.trans (by decide +kernel : numericMixedCheck b581 = true), Bool.true_or]

private theorem pass581 : (mixedCheck b581 || distinguishes numericPairs b581 || distinguishes (singletonReturnSignature [32]) b581) = true := by
  rw [baseline581, Bool.true_or]

def b582 : Bucket := ([1287, 296, 653], [[5, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs582 : b582.2.all (fun w => decide (numericShortKey w = b582.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline582 : (mixedCheck b582 || distinguishes numericPairs b582) = true := by
  rw [show mixedCheck b582 = true from (numericMixedCheck_eq b582).symm.trans (by decide +kernel : numericMixedCheck b582 = true), Bool.true_or]

private theorem pass582 : (mixedCheck b582 || distinguishes numericPairs b582 || distinguishes (singletonReturnSignature [32]) b582) = true := by
  rw [baseline582, Bool.true_or]

def b583 : Bucket := ([1288, 301, 658], [[4, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs583 : b583.2.all (fun w => decide (numericShortKey w = b583.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline583 : (mixedCheck b583 || distinguishes numericPairs b583) = true := by
  rw [show mixedCheck b583 = true from (numericMixedCheck_eq b583).symm.trans (by decide +kernel : numericMixedCheck b583 = true), Bool.true_or]

private theorem pass583 : (mixedCheck b583 || distinguishes numericPairs b583 || distinguishes (singletonReturnSignature [32]) b583) = true := by
  rw [baseline583, Bool.true_or]

def b584 : Bucket := ([1289, 369, 882], [[13, 10, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs584 : b584.2.all (fun w => decide (numericShortKey w = b584.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline584 : (mixedCheck b584 || distinguishes numericPairs b584) = true := by
  rw [show mixedCheck b584 = true from (numericMixedCheck_eq b584).symm.trans (by decide +kernel : numericMixedCheck b584 = true), Bool.true_or]

private theorem pass584 : (mixedCheck b584 || distinguishes numericPairs b584 || distinguishes (singletonReturnSignature [32]) b584) = true := by
  rw [baseline584, Bool.true_or]

def b585 : Bucket := ([1290, 315, 650], [[4, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs585 : b585.2.all (fun w => decide (numericShortKey w = b585.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline585 : (mixedCheck b585 || distinguishes numericPairs b585) = true := by
  rw [show mixedCheck b585 = true from (numericMixedCheck_eq b585).symm.trans (by decide +kernel : numericMixedCheck b585 = true), Bool.true_or]

private theorem pass585 : (mixedCheck b585 || distinguishes numericPairs b585 || distinguishes (singletonReturnSignature [32]) b585) = true := by
  rw [baseline585, Bool.true_or]

def b586 : Bucket := ([1291, 373, 880], [[15, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs586 : b586.2.all (fun w => decide (numericShortKey w = b586.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline586 : (mixedCheck b586 || distinguishes numericPairs b586) = true := by
  rw [show mixedCheck b586 = true from (numericMixedCheck_eq b586).symm.trans (by decide +kernel : numericMixedCheck b586 = true), Bool.true_or]

private theorem pass586 : (mixedCheck b586 || distinguishes numericPairs b586 || distinguishes (singletonReturnSignature [32]) b586) = true := by
  rw [baseline586, Bool.true_or]

def b587 : Bucket := ([1295, 303, 656], [[4, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs587 : b587.2.all (fun w => decide (numericShortKey w = b587.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline587 : (mixedCheck b587 || distinguishes numericPairs b587) = true := by
  rw [show mixedCheck b587 = true from (numericMixedCheck_eq b587).symm.trans (by decide +kernel : numericMixedCheck b587 = true), Bool.true_or]

private theorem pass587 : (mixedCheck b587 || distinguishes numericPairs b587 || distinguishes (singletonReturnSignature [32]) b587) = true := by
  rw [baseline587, Bool.true_or]

def b588 : Bucket := ([1295, 307, 647], [[4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs588 : b588.2.all (fun w => decide (numericShortKey w = b588.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline588 : (mixedCheck b588 || distinguishes numericPairs b588) = true := by
  rw [show mixedCheck b588 = true from (numericMixedCheck_eq b588).symm.trans (by decide +kernel : numericMixedCheck b588 = true), Bool.true_or]

private theorem pass588 : (mixedCheck b588 || distinguishes numericPairs b588 || distinguishes (singletonReturnSignature [32]) b588) = true := by
  rw [baseline588, Bool.true_or]

def b589 : Bucket := ([1298, 308, 644], [[7, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs589 : b589.2.all (fun w => decide (numericShortKey w = b589.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline589 : (mixedCheck b589 || distinguishes numericPairs b589) = true := by
  rw [show mixedCheck b589 = true from (numericMixedCheck_eq b589).symm.trans (by decide +kernel : numericMixedCheck b589 = true), Bool.true_or]

private theorem pass589 : (mixedCheck b589 || distinguishes numericPairs b589 || distinguishes (singletonReturnSignature [32]) b589) = true := by
  rw [baseline589, Bool.true_or]

def b590 : Bucket := ([1300, 286, 664], [[6, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs590 : b590.2.all (fun w => decide (numericShortKey w = b590.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline590 : (mixedCheck b590 || distinguishes numericPairs b590) = true := by
  rw [show mixedCheck b590 = true from (numericMixedCheck_eq b590).symm.trans (by decide +kernel : numericMixedCheck b590 = true), Bool.true_or]

private theorem pass590 : (mixedCheck b590 || distinguishes numericPairs b590 || distinguishes (singletonReturnSignature [32]) b590) = true := by
  rw [baseline590, Bool.true_or]

def b591 : Bucket := ([1300, 306, 652], [[4, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs591 : b591.2.all (fun w => decide (numericShortKey w = b591.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline591 : (mixedCheck b591 || distinguishes numericPairs b591) = true := by
  rw [show mixedCheck b591 = true from (numericMixedCheck_eq b591).symm.trans (by decide +kernel : numericMixedCheck b591 = true), Bool.true_or]

private theorem pass591 : (mixedCheck b591 || distinguishes numericPairs b591 || distinguishes (singletonReturnSignature [32]) b591) = true := by
  rw [baseline591, Bool.true_or]

def b592 : Bucket := ([1300, 310, 666], [[8, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs592 : b592.2.all (fun w => decide (numericShortKey w = b592.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline592 : (mixedCheck b592 || distinguishes numericPairs b592) = true := by
  rw [show mixedCheck b592 = true from (numericMixedCheck_eq b592).symm.trans (by decide +kernel : numericMixedCheck b592 = true), Bool.true_or]

private theorem pass592 : (mixedCheck b592 || distinguishes numericPairs b592 || distinguishes (singletonReturnSignature [32]) b592) = true := by
  rw [baseline592, Bool.true_or]

def b593 : Bucket := ([1300, 358, 700], [[15, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs593 : b593.2.all (fun w => decide (numericShortKey w = b593.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline593 : (mixedCheck b593 || distinguishes numericPairs b593) = true := by
  rw [show mixedCheck b593 = true from (numericMixedCheck_eq b593).symm.trans (by decide +kernel : numericMixedCheck b593 = true), Bool.true_or]

private theorem pass593 : (mixedCheck b593 || distinguishes numericPairs b593 || distinguishes (singletonReturnSignature [32]) b593) = true := by
  rw [baseline593, Bool.true_or]

def b594 : Bucket := ([1302, 324, 665], [[4, 4, 4, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs594 : b594.2.all (fun w => decide (numericShortKey w = b594.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline594 : (mixedCheck b594 || distinguishes numericPairs b594) = true := by
  rw [show mixedCheck b594 = true from (numericMixedCheck_eq b594).symm.trans (by decide +kernel : numericMixedCheck b594 = true), Bool.true_or]

private theorem pass594 : (mixedCheck b594 || distinguishes numericPairs b594 || distinguishes (singletonReturnSignature [32]) b594) = true := by
  rw [baseline594, Bool.true_or]

def b595 : Bucket := ([1302, 364, 900], [[14, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1], [14, 11, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs595 : b595.2.all (fun w => decide (numericShortKey w = b595.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline595 : (mixedCheck b595 || distinguishes numericPairs b595) = true := by
  rw [show mixedCheck b595 = true from (numericMixedCheck_eq b595).symm.trans (by decide +kernel : numericMixedCheck b595 = true), Bool.true_or]

private theorem pass595 : (mixedCheck b595 || distinguishes numericPairs b595 || distinguishes (singletonReturnSignature [32]) b595) = true := by
  rw [baseline595, Bool.true_or]

def b596 : Bucket := ([1305, 298, 691], [[4, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs596 : b596.2.all (fun w => decide (numericShortKey w = b596.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline596 : (mixedCheck b596 || distinguishes numericPairs b596) = true := by
  rw [show mixedCheck b596 = true from (numericMixedCheck_eq b596).symm.trans (by decide +kernel : numericMixedCheck b596 = true), Bool.true_or]

private theorem pass596 : (mixedCheck b596 || distinguishes numericPairs b596 || distinguishes (singletonReturnSignature [32]) b596) = true := by
  rw [baseline596, Bool.true_or]

def b597 : Bucket := ([1306, 290, 648], [[4, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs597 : b597.2.all (fun w => decide (numericShortKey w = b597.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline597 : (mixedCheck b597 || distinguishes numericPairs b597) = true := by
  rw [show mixedCheck b597 = true from (numericMixedCheck_eq b597).symm.trans (by decide +kernel : numericMixedCheck b597 = true), Bool.true_or]

private theorem pass597 : (mixedCheck b597 || distinguishes numericPairs b597 || distinguishes (singletonReturnSignature [32]) b597) = true := by
  rw [baseline597, Bool.true_or]

def b598 : Bucket := ([1306, 348, 920], [[10, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs598 : b598.2.all (fun w => decide (numericShortKey w = b598.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline598 : (mixedCheck b598 || distinguishes numericPairs b598) = true := by
  rw [show mixedCheck b598 = true from (numericMixedCheck_eq b598).symm.trans (by decide +kernel : numericMixedCheck b598 = true), Bool.true_or]

private theorem pass598 : (mixedCheck b598 || distinguishes numericPairs b598 || distinguishes (singletonReturnSignature [32]) b598) = true := by
  rw [baseline598, Bool.true_or]

def b599 : Bucket := ([1306, 372, 896], [[13, 8, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs599 : b599.2.all (fun w => decide (numericShortKey w = b599.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline599 : (mixedCheck b599 || distinguishes numericPairs b599) = true := by
  rw [show mixedCheck b599 = true from (numericMixedCheck_eq b599).symm.trans (by decide +kernel : numericMixedCheck b599 = true), Bool.true_or]

private theorem pass599 : (mixedCheck b599 || distinguishes numericPairs b599 || distinguishes (singletonReturnSignature [32]) b599) = true := by
  rw [baseline599, Bool.true_or]

def b600 : Bucket := ([1307, 369, 900], [[14, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs600 : b600.2.all (fun w => decide (numericShortKey w = b600.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline600 : (mixedCheck b600 || distinguishes numericPairs b600) = true := by
  rw [show mixedCheck b600 = true from (numericMixedCheck_eq b600).symm.trans (by decide +kernel : numericMixedCheck b600 = true), Bool.true_or]

private theorem pass600 : (mixedCheck b600 || distinguishes numericPairs b600 || distinguishes (singletonReturnSignature [32]) b600) = true := by
  rw [baseline600, Bool.true_or]

def b601 : Bucket := ([1309, 280, 622], [[4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 2, 2]])

private theorem hs601 : b601.2.all (fun w => decide (numericShortKey w = b601.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline601 : (mixedCheck b601 || distinguishes numericPairs b601) = true := by
  rw [show mixedCheck b601 = true from (numericMixedCheck_eq b601).symm.trans (by decide +kernel : numericMixedCheck b601 = true), Bool.true_or]

private theorem pass601 : (mixedCheck b601 || distinguishes numericPairs b601 || distinguishes (singletonReturnSignature [32]) b601) = true := by
  rw [baseline601, Bool.true_or]

def b602 : Bucket := ([1309, 292, 667], [[4, 4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs602 : b602.2.all (fun w => decide (numericShortKey w = b602.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline602 : (mixedCheck b602 || distinguishes numericPairs b602) = true := by
  rw [show mixedCheck b602 = true from (numericMixedCheck_eq b602).symm.trans (by decide +kernel : numericMixedCheck b602 = true), Bool.true_or]

private theorem pass602 : (mixedCheck b602 || distinguishes numericPairs b602 || distinguishes (singletonReturnSignature [32]) b602) = true := by
  rw [baseline602, Bool.true_or]

def b603 : Bucket := ([1310, 312, 652], [[4, 3, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs603 : b603.2.all (fun w => decide (numericShortKey w = b603.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline603 : (mixedCheck b603 || distinguishes numericPairs b603) = true := by
  rw [show mixedCheck b603 = true from (numericMixedCheck_eq b603).symm.trans (by decide +kernel : numericMixedCheck b603 = true), Bool.true_or]

private theorem pass603 : (mixedCheck b603 || distinguishes numericPairs b603 || distinguishes (singletonReturnSignature [32]) b603) = true := by
  rw [baseline603, Bool.true_or]

def b604 : Bucket := ([1310, 372, 900], [[13, 9, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs604 : b604.2.all (fun w => decide (numericShortKey w = b604.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline604 : (mixedCheck b604 || distinguishes numericPairs b604) = true := by
  rw [show mixedCheck b604 = true from (numericMixedCheck_eq b604).symm.trans (by decide +kernel : numericMixedCheck b604 = true), Bool.true_or]

private theorem pass604 : (mixedCheck b604 || distinguishes numericPairs b604 || distinguishes (singletonReturnSignature [32]) b604) = true := by
  rw [baseline604, Bool.true_or]

def b605 : Bucket := ([1312, 298, 676], [[6, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs605 : b605.2.all (fun w => decide (numericShortKey w = b605.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline605 : (mixedCheck b605 || distinguishes numericPairs b605) = true := by
  rw [show mixedCheck b605 = true from (numericMixedCheck_eq b605).symm.trans (by decide +kernel : numericMixedCheck b605 = true), Bool.true_or]

private theorem pass605 : (mixedCheck b605 || distinguishes numericPairs b605 || distinguishes (singletonReturnSignature [32]) b605) = true := by
  rw [baseline605, Bool.true_or]

def b606 : Bucket := ([1313, 375, 900], [[16, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs606 : b606.2.all (fun w => decide (numericShortKey w = b606.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline606 : (mixedCheck b606 || distinguishes numericPairs b606) = true := by
  rw [show mixedCheck b606 = true from (numericMixedCheck_eq b606).symm.trans (by decide +kernel : numericMixedCheck b606 = true), Bool.true_or]

private theorem pass606 : (mixedCheck b606 || distinguishes numericPairs b606 || distinguishes (singletonReturnSignature [32]) b606) = true := by
  rw [baseline606, Bool.true_or]

def b607 : Bucket := ([1315, 291, 658], [[4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs607 : b607.2.all (fun w => decide (numericShortKey w = b607.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline607 : (mixedCheck b607 || distinguishes numericPairs b607) = true := by
  rw [show mixedCheck b607 = true from (numericMixedCheck_eq b607).symm.trans (by decide +kernel : numericMixedCheck b607 = true), Bool.true_or]

private theorem pass607 : (mixedCheck b607 || distinguishes numericPairs b607 || distinguishes (singletonReturnSignature [32]) b607) = true := by
  rw [baseline607, Bool.true_or]

def b608 : Bucket := ([1316, 332, 652], [[5, 5, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs608 : b608.2.all (fun w => decide (numericShortKey w = b608.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline608 : (mixedCheck b608 || distinguishes numericPairs b608) = true := by
  rw [show mixedCheck b608 = true from (numericMixedCheck_eq b608).symm.trans (by decide +kernel : numericMixedCheck b608 = true), Bool.true_or]

private theorem pass608 : (mixedCheck b608 || distinguishes numericPairs b608 || distinguishes (singletonReturnSignature [32]) b608) = true := by
  rw [baseline608, Bool.true_or]

def b609 : Bucket := ([1317, 351, 928], [[10, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs609 : b609.2.all (fun w => decide (numericShortKey w = b609.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline609 : (mixedCheck b609 || distinguishes numericPairs b609) = true := by
  rw [show mixedCheck b609 = true from (numericMixedCheck_eq b609).symm.trans (by decide +kernel : numericMixedCheck b609 = true), Bool.true_or]

private theorem pass609 : (mixedCheck b609 || distinguishes numericPairs b609 || distinguishes (singletonReturnSignature [32]) b609) = true := by
  rw [baseline609, Bool.true_or]

def b610 : Bucket := ([1318, 322, 664], [[8, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs610 : b610.2.all (fun w => decide (numericShortKey w = b610.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline610 : (mixedCheck b610 || distinguishes numericPairs b610) = true := by
  rw [show mixedCheck b610 = true from (numericMixedCheck_eq b610).symm.trans (by decide +kernel : numericMixedCheck b610 = true), Bool.true_or]

private theorem pass610 : (mixedCheck b610 || distinguishes numericPairs b610 || distinguishes (singletonReturnSignature [32]) b610) = true := by
  rw [baseline610, Bool.true_or]

def b611 : Bucket := ([1319, 279, 619], [[4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 1]])

private theorem hs611 : b611.2.all (fun w => decide (numericShortKey w = b611.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline611 : (mixedCheck b611 || distinguishes numericPairs b611) = true := by
  rw [show mixedCheck b611 = true from (numericMixedCheck_eq b611).symm.trans (by decide +kernel : numericMixedCheck b611 = true), Bool.true_or]

private theorem pass611 : (mixedCheck b611 || distinguishes numericPairs b611 || distinguishes (singletonReturnSignature [32]) b611) = true := by
  rw [baseline611, Bool.true_or]

def b612 : Bucket := ([1319, 283, 621], [[4, 4, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2]])

private theorem hs612 : b612.2.all (fun w => decide (numericShortKey w = b612.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline612 : (mixedCheck b612 || distinguishes numericPairs b612) = true := by
  rw [show mixedCheck b612 = true from (numericMixedCheck_eq b612).symm.trans (by decide +kernel : numericMixedCheck b612 = true), Bool.true_or]

private theorem pass612 : (mixedCheck b612 || distinguishes numericPairs b612 || distinguishes (singletonReturnSignature [32]) b612) = true := by
  rw [baseline612, Bool.true_or]

def b613 : Bucket := ([1320, 288, 644], [[4, 4, 4, 4, 4, 4, 4, 4, 1, 1, 1, 1, 1]])

private theorem hs613 : b613.2.all (fun w => decide (numericShortKey w = b613.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline613 : (mixedCheck b613 || distinguishes numericPairs b613) = true := by
  rw [show mixedCheck b613 = true from (numericMixedCheck_eq b613).symm.trans (by decide +kernel : numericMixedCheck b613 = true), Bool.true_or]

private theorem pass613 : (mixedCheck b613 || distinguishes numericPairs b613 || distinguishes (singletonReturnSignature [32]) b613) = true := by
  rw [baseline613, Bool.true_or]

def b614 : Bucket := ([1320, 362, 712], [[16, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs614 : b614.2.all (fun w => decide (numericShortKey w = b614.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline614 : (mixedCheck b614 || distinguishes numericPairs b614) = true := by
  rw [show mixedCheck b614 = true from (numericMixedCheck_eq b614).symm.trans (by decide +kernel : numericMixedCheck b614 = true), Bool.true_or]

private theorem pass614 : (mixedCheck b614 || distinguishes numericPairs b614 || distinguishes (singletonReturnSignature [32]) b614) = true := by
  rw [baseline614, Bool.true_or]

def b615 : Bucket := ([1321, 297, 670], [[4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs615 : b615.2.all (fun w => decide (numericShortKey w = b615.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline615 : (mixedCheck b615 || distinguishes numericPairs b615) = true := by
  rw [show mixedCheck b615 = true from (numericMixedCheck_eq b615).symm.trans (by decide +kernel : numericMixedCheck b615 = true), Bool.true_or]

private theorem pass615 : (mixedCheck b615 || distinguishes numericPairs b615 || distinguishes (singletonReturnSignature [32]) b615) = true := by
  rw [baseline615, Bool.true_or]

def b616 : Bucket := ([1321, 325, 685], [[10, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs616 : b616.2.all (fun w => decide (numericShortKey w = b616.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline616 : (mixedCheck b616 || distinguishes numericPairs b616) = true := by
  rw [show mixedCheck b616 = true from (numericMixedCheck_eq b616).symm.trans (by decide +kernel : numericMixedCheck b616 = true), Bool.true_or]

private theorem pass616 : (mixedCheck b616 || distinguishes numericPairs b616 || distinguishes (singletonReturnSignature [32]) b616) = true := by
  rw [baseline616, Bool.true_or]

def b617 : Bucket := ([1321, 373, 910], [[15, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs617 : b617.2.all (fun w => decide (numericShortKey w = b617.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline617 : (mixedCheck b617 || distinguishes numericPairs b617) = true := by
  rw [show mixedCheck b617 = true from (numericMixedCheck_eq b617).symm.trans (by decide +kernel : numericMixedCheck b617 = true), Bool.true_or]

private theorem pass617 : (mixedCheck b617 || distinguishes numericPairs b617 || distinguishes (singletonReturnSignature [32]) b617) = true := by
  rw [baseline617, Bool.true_or]

def b618 : Bucket := ([1322, 287, 602], [[5, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs618 : b618.2.all (fun w => decide (numericShortKey w = b618.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline618 : (mixedCheck b618 || distinguishes numericPairs b618) = true := by
  rw [show mixedCheck b618 = true from (numericMixedCheck_eq b618).symm.trans (by decide +kernel : numericMixedCheck b618 = true), Bool.true_or]

private theorem pass618 : (mixedCheck b618 || distinguishes numericPairs b618 || distinguishes (singletonReturnSignature [32]) b618) = true := by
  rw [baseline618, Bool.true_or]

def b619 : Bucket := ([1323, 375, 910], [[16, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs619 : b619.2.all (fun w => decide (numericShortKey w = b619.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline619 : (mixedCheck b619 || distinguishes numericPairs b619) = true := by
  rw [show mixedCheck b619 = true from (numericMixedCheck_eq b619).symm.trans (by decide +kernel : numericMixedCheck b619 = true), Bool.true_or]

private theorem pass619 : (mixedCheck b619 || distinguishes numericPairs b619 || distinguishes (singletonReturnSignature [32]) b619) = true := by
  rw [baseline619, Bool.true_or]

def b620 : Bucket := ([1324, 374, 912], [[14, 7, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs620 : b620.2.all (fun w => decide (numericShortKey w = b620.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline620 : (mixedCheck b620 || distinguishes numericPairs b620) = true := by
  rw [show mixedCheck b620 = true from (numericMixedCheck_eq b620).symm.trans (by decide +kernel : numericMixedCheck b620 = true), Bool.true_or]

private theorem pass620 : (mixedCheck b620 || distinguishes numericPairs b620 || distinguishes (singletonReturnSignature [32]) b620) = true := by
  rw [baseline620, Bool.true_or]

def b621 : Bucket := ([1325, 339, 663], [[8, 8, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs621 : b621.2.all (fun w => decide (numericShortKey w = b621.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline621 : (mixedCheck b621 || distinguishes numericPairs b621) = true := by
  rw [show mixedCheck b621 = true from (numericMixedCheck_eq b621).symm.trans (by decide +kernel : numericMixedCheck b621 = true), Bool.true_or]

private theorem pass621 : (mixedCheck b621 || distinguishes numericPairs b621 || distinguishes (singletonReturnSignature [32]) b621) = true := by
  rw [baseline621, Bool.true_or]

def b622 : Bucket := ([1325, 351, 936], [[10, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs622 : b622.2.all (fun w => decide (numericShortKey w = b622.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline622 : (mixedCheck b622 || distinguishes numericPairs b622) = true := by
  rw [show mixedCheck b622 = true from (numericMixedCheck_eq b622).symm.trans (by decide +kernel : numericMixedCheck b622 = true), Bool.true_or]

private theorem pass622 : (mixedCheck b622 || distinguishes numericPairs b622 || distinguishes (singletonReturnSignature [32]) b622) = true := by
  rw [baseline622, Bool.true_or]

def b623 : Bucket := ([1326, 348, 769], [[12, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs623 : b623.2.all (fun w => decide (numericShortKey w = b623.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline623 : (mixedCheck b623 || distinguishes numericPairs b623) = true := by
  rw [show mixedCheck b623 = true from (numericMixedCheck_eq b623).symm.trans (by decide +kernel : numericMixedCheck b623 = true), Bool.true_or]

private theorem pass623 : (mixedCheck b623 || distinguishes numericPairs b623 || distinguishes (singletonReturnSignature [32]) b623) = true := by
  rw [baseline623, Bool.true_or]

def b624 : Bucket := ([1327, 311, 663], [[4, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs624 : b624.2.all (fun w => decide (numericShortKey w = b624.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline624 : (mixedCheck b624 || distinguishes numericPairs b624) = true := by
  rw [show mixedCheck b624 = true from (numericMixedCheck_eq b624).symm.trans (by decide +kernel : numericMixedCheck b624 = true), Bool.true_or]

private theorem pass624 : (mixedCheck b624 || distinguishes numericPairs b624 || distinguishes (singletonReturnSignature [32]) b624) = true := by
  rw [baseline624, Bool.true_or]

def b625 : Bucket := ([1330, 362, 930], [[12, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs625 : b625.2.all (fun w => decide (numericShortKey w = b625.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline625 : (mixedCheck b625 || distinguishes numericPairs b625) = true := by
  rw [show mixedCheck b625 = true from (numericMixedCheck_eq b625).symm.trans (by decide +kernel : numericMixedCheck b625 = true), Bool.true_or]

private theorem pass625 : (mixedCheck b625 || distinguishes numericPairs b625 || distinguishes (singletonReturnSignature [32]) b625) = true := by
  rw [baseline625, Bool.true_or]

def b626 : Bucket := ([1330, 364, 718], [[17, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs626 : b626.2.all (fun w => decide (numericShortKey w = b626.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline626 : (mixedCheck b626 || distinguishes numericPairs b626) = true := by
  rw [show mixedCheck b626 = true from (numericMixedCheck_eq b626).symm.trans (by decide +kernel : numericMixedCheck b626 = true), Bool.true_or]

private theorem pass626 : (mixedCheck b626 || distinguishes numericPairs b626 || distinguishes (singletonReturnSignature [32]) b626) = true := by
  rw [baseline626, Bool.true_or]

def b627 : Bucket := ([1332, 296, 658], [[4, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs627 : b627.2.all (fun w => decide (numericShortKey w = b627.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline627 : (mixedCheck b627 || distinguishes numericPairs b627) = true := by
  rw [show mixedCheck b627 = true from (numericMixedCheck_eq b627).symm.trans (by decide +kernel : numericMixedCheck b627 = true), Bool.true_or]

private theorem pass627 : (mixedCheck b627 || distinguishes numericPairs b627 || distinguishes (singletonReturnSignature [32]) b627) = true := by
  rw [baseline627, Bool.true_or]

def b628 : Bucket := ([1335, 283, 636], [[4, 4, 4, 4, 4, 4, 4, 4, 2, 1, 1, 1]])

private theorem hs628 : b628.2.all (fun w => decide (numericShortKey w = b628.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline628 : (mixedCheck b628 || distinguishes numericPairs b628) = true := by
  rw [show mixedCheck b628 = true from (numericMixedCheck_eq b628).symm.trans (by decide +kernel : numericMixedCheck b628 = true), Bool.true_or]

private theorem pass628 : (mixedCheck b628 || distinguishes numericPairs b628 || distinguishes (singletonReturnSignature [32]) b628) = true := by
  rw [baseline628, Bool.true_or]

def b629 : Bucket := ([1335, 313, 709], [[4, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs629 : b629.2.all (fun w => decide (numericShortKey w = b629.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline629 : (mixedCheck b629 || distinguishes numericPairs b629) = true := by
  rw [show mixedCheck b629 = true from (numericMixedCheck_eq b629).symm.trans (by decide +kernel : numericMixedCheck b629 = true), Bool.true_or]

private theorem pass629 : (mixedCheck b629 || distinguishes numericPairs b629 || distinguishes (singletonReturnSignature [32]) b629) = true := by
  rw [baseline629, Bool.true_or]

def b630 : Bucket := ([1336, 363, 935], [[13, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs630 : b630.2.all (fun w => decide (numericShortKey w = b630.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline630 : (mixedCheck b630 || distinguishes numericPairs b630) = true := by
  rw [show mixedCheck b630 = true from (numericMixedCheck_eq b630).symm.trans (by decide +kernel : numericMixedCheck b630 = true), Bool.true_or]

private theorem pass630 : (mixedCheck b630 || distinguishes numericPairs b630 || distinguishes (singletonReturnSignature [32]) b630) = true := by
  rw [baseline630, Bool.true_or]

def b631 : Bucket := ([1337, 301, 662], [[4, 3, 3, 3, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs631 : b631.2.all (fun w => decide (numericShortKey w = b631.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline631 : (mixedCheck b631 || distinguishes numericPairs b631) = true := by
  rw [show mixedCheck b631 = true from (numericMixedCheck_eq b631).symm.trans (by decide +kernel : numericMixedCheck b631 = true), Bool.true_or]

private theorem pass631 : (mixedCheck b631 || distinguishes numericPairs b631 || distinguishes (singletonReturnSignature [32]) b631) = true := by
  rw [baseline631, Bool.true_or]

def b632 : Bucket := ([1338, 355, 945], [[11, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs632 : b632.2.all (fun w => decide (numericShortKey w = b632.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline632 : (mixedCheck b632 || distinguishes numericPairs b632) = true := by
  rw [show mixedCheck b632 = true from (numericMixedCheck_eq b632).symm.trans (by decide +kernel : numericMixedCheck b632 = true), Bool.true_or]

private theorem pass632 : (mixedCheck b632 || distinguishes numericPairs b632 || distinguishes (singletonReturnSignature [32]) b632) = true := by
  rw [baseline632, Bool.true_or]

def b633 : Bucket := ([1341, 358, 945], [[11, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs633 : b633.2.all (fun w => decide (numericShortKey w = b633.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline633 : (mixedCheck b633 || distinguishes numericPairs b633) = true := by
  rw [show mixedCheck b633 = true from (numericMixedCheck_eq b633).symm.trans (by decide +kernel : numericMixedCheck b633 = true), Bool.true_or]

private theorem pass633 : (mixedCheck b633 || distinguishes numericPairs b633 || distinguishes (singletonReturnSignature [32]) b633) = true := by
  rw [baseline633, Bool.true_or]

def b634 : Bucket := ([1342, 306, 682], [[4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs634 : b634.2.all (fun w => decide (numericShortKey w = b634.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline634 : (mixedCheck b634 || distinguishes numericPairs b634) = true := by
  rw [show mixedCheck b634 = true from (numericMixedCheck_eq b634).symm.trans (by decide +kernel : numericMixedCheck b634 = true), Bool.true_or]

private theorem pass634 : (mixedCheck b634 || distinguishes numericPairs b634 || distinguishes (singletonReturnSignature [32]) b634) = true := by
  rw [baseline634, Bool.true_or]

def b635 : Bucket := ([1343, 297, 646], [[5, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs635 : b635.2.all (fun w => decide (numericShortKey w = b635.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline635 : (mixedCheck b635 || distinguishes numericPairs b635) = true := by
  rw [show mixedCheck b635 = true from (numericMixedCheck_eq b635).symm.trans (by decide +kernel : numericMixedCheck b635 = true), Bool.true_or]

private theorem pass635 : (mixedCheck b635 || distinguishes numericPairs b635 || distinguishes (singletonReturnSignature [32]) b635) = true := by
  rw [baseline635, Bool.true_or]

def b636 : Bucket := ([1344, 295, 655], [[5, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs636 : b636.2.all (fun w => decide (numericShortKey w = b636.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline636 : (mixedCheck b636 || distinguishes numericPairs b636) = true := by
  rw [show mixedCheck b636 = true from (numericMixedCheck_eq b636).symm.trans (by decide +kernel : numericMixedCheck b636 = true), Bool.true_or]

private theorem pass636 : (mixedCheck b636 || distinguishes numericPairs b636 || distinguishes (singletonReturnSignature [32]) b636) = true := by
  rw [baseline636, Bool.true_or]

def b637 : Bucket := ([1345, 371, 936], [[14, 10, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs637 : b637.2.all (fun w => decide (numericShortKey w = b637.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline637 : (mixedCheck b637 || distinguishes numericPairs b637) = true := by
  rw [show mixedCheck b637 = true from (numericMixedCheck_eq b637).symm.trans (by decide +kernel : numericMixedCheck b637 = true), Bool.true_or]

private theorem pass637 : (mixedCheck b637 || distinguishes numericPairs b637 || distinguishes (singletonReturnSignature [32]) b637) = true := by
  rw [baseline637, Bool.true_or]

def b638 : Bucket := ([1346, 332, 676], [[8, 7, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs638 : b638.2.all (fun w => decide (numericShortKey w = b638.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline638 : (mixedCheck b638 || distinguishes numericPairs b638) = true := by
  rw [show mixedCheck b638 = true from (numericMixedCheck_eq b638).symm.trans (by decide +kernel : numericMixedCheck b638 = true), Bool.true_or]

private theorem pass638 : (mixedCheck b638 || distinguishes numericPairs b638 || distinguishes (singletonReturnSignature [32]) b638) = true := by
  rw [baseline638, Bool.true_or]

def b639 : Bucket := ([1348, 360, 950], [[12, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs639 : b639.2.all (fun w => decide (numericShortKey w = b639.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline639 : (mixedCheck b639 || distinguishes numericPairs b639) = true := by
  rw [show mixedCheck b639 = true from (numericMixedCheck_eq b639).symm.trans (by decide +kernel : numericMixedCheck b639 = true), Bool.true_or]

private theorem pass639 : (mixedCheck b639 || distinguishes numericPairs b639 || distinguishes (singletonReturnSignature [32]) b639) = true := by
  rw [baseline639, Bool.true_or]

def chunk04 : List Bucket := [b512, b513, b514, b515, b516, b517, b518, b519, b520, b521, b522, b523, b524, b525, b526, b527, b528, b529, b530, b531, b532, b533, b534, b535, b536, b537, b538, b539, b540, b541, b542, b543, b544, b545, b546, b547, b548, b549, b550, b551, b552, b553, b554, b555, b556, b557, b558, b559, b560, b561, b562, b563, b564, b565, b566, b567, b568, b569, b570, b571, b572, b573, b574, b575, b576, b577, b578, b579, b580, b581, b582, b583, b584, b585, b586, b587, b588, b589, b590, b591, b592, b593, b594, b595, b596, b597, b598, b599, b600, b601, b602, b603, b604, b605, b606, b607, b608, b609, b610, b611, b612, b613, b614, b615, b616, b617, b618, b619, b620, b621, b622, b623, b624, b625, b626, b627, b628, b629, b630, b631, b632, b633, b634, b635, b636, b637, b638, b639]

theorem chunk04_checks : chunk04.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnSignature [32]) g) = true := by
  simp only [chunk04, List.all_cons, List.all_nil, Bool.true_and, pass512, pass513, pass514, pass515, pass516, pass517, pass518, pass519, pass520, pass521, pass522, pass523, pass524, pass525, pass526, pass527, pass528, pass529, pass530, pass531, pass532, pass533, pass534, pass535, pass536, pass537, pass538, pass539, pass540, pass541, pass542, pass543, pass544, pass545, pass546, pass547, pass548, pass549, pass550, pass551, pass552, pass553, pass554, pass555, pass556, pass557, pass558, pass559, pass560, pass561, pass562, pass563, pass564, pass565, pass566, pass567, pass568, pass569, pass570, pass571, pass572, pass573, pass574, pass575, pass576, pass577, pass578, pass579, pass580, pass581, pass582, pass583, pass584, pass585, pass586, pass587, pass588, pass589, pass590, pass591, pass592, pass593, pass594, pass595, pass596, pass597, pass598, pass599, pass600, pass601, pass602, pass603, pass604, pass605, pass606, pass607, pass608, pass609, pass610, pass611, pass612, pass613, pass614, pass615, pass616, pass617, pass618, pass619, pass620, pass621, pass622, pass623, pass624, pass625, pass626, pass627, pass628, pass629, pass630, pass631, pass632, pass633, pass634, pass635, pass636, pass637, pass638, pass639]

theorem chunk04_keys : chunk04.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk04, List.all_cons, List.all_nil, Bool.true_and, hs512, hs513, hs514, hs515, hs516, hs517, hs518, hs519, hs520, hs521, hs522, hs523, hs524, hs525, hs526, hs527, hs528, hs529, hs530, hs531, hs532, hs533, hs534, hs535, hs536, hs537, hs538, hs539, hs540, hs541, hs542, hs543, hs544, hs545, hs546, hs547, hs548, hs549, hs550, hs551, hs552, hs553, hs554, hs555, hs556, hs557, hs558, hs559, hs560, hs561, hs562, hs563, hs564, hs565, hs566, hs567, hs568, hs569, hs570, hs571, hs572, hs573, hs574, hs575, hs576, hs577, hs578, hs579, hs580, hs581, hs582, hs583, hs584, hs585, hs586, hs587, hs588, hs589, hs590, hs591, hs592, hs593, hs594, hs595, hs596, hs597, hs598, hs599, hs600, hs601, hs602, hs603, hs604, hs605, hs606, hs607, hs608, hs609, hs610, hs611, hs612, hs613, hs614, hs615, hs616, hs617, hs618, hs619, hs620, hs621, hs622, hs623, hs624, hs625, hs626, hs627, hs628, hs629, hs630, hs631, hs632, hs633, hs634, hs635, hs636, hs637, hs638, hs639]

end AllDiagrams.NumericCompact37
