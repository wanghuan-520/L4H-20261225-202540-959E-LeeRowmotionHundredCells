import PeriodPrefix

namespace AllDiagrams.NumericCompact30

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b384 : Bucket := ([750, 174, 320], [[6, 4, 4, 4, 4, 4, 4]])

private theorem hs384 : b384.2.all (fun w => decide (numericShortKey w = b384.1)) = true := by decide +kernel

private theorem pass384 : (mixedCheck b384 || distinguishes numericPairs b384) = true := by
  rw [show mixedCheck b384 = true from (numericMixedCheck_eq b384).symm.trans (by decide +kernel : numericMixedCheck b384 = true), Bool.true_or]

def b385 : Bucket := ([750, 190, 356], [[4, 4, 4, 4, 3, 3, 3, 3, 1, 1]])

private theorem hs385 : b385.2.all (fun w => decide (numericShortKey w = b385.1)) = true := by decide +kernel

private theorem pass385 : (mixedCheck b385 || distinguishes numericPairs b385) = true := by
  rw [show mixedCheck b385 = true from (numericMixedCheck_eq b385).symm.trans (by decide +kernel : numericMixedCheck b385 = true), Bool.true_or]

def b386 : Bucket := ([751, 192, 356], [[4, 4, 4, 3, 3, 3, 3, 2, 2, 2]])

private theorem hs386 : b386.2.all (fun w => decide (numericShortKey w = b386.1)) = true := by decide +kernel

private theorem pass386 : (mixedCheck b386 || distinguishes numericPairs b386) = true := by
  rw [show mixedCheck b386 = true from (numericMixedCheck_eq b386).symm.trans (by decide +kernel : numericMixedCheck b386 = true), Bool.true_or]

def b387 : Bucket := ([751, 201, 375], [[6, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs387 : b387.2.all (fun w => decide (numericShortKey w = b387.1)) = true := by decide +kernel

private theorem pass387 : (mixedCheck b387 || distinguishes numericPairs b387) = true := by
  rw [show mixedCheck b387 = true from (numericMixedCheck_eq b387).symm.trans (by decide +kernel : numericMixedCheck b387 = true), Bool.true_or]

def b388 : Bucket := ([752, 231, 490], [[9, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs388 : b388.2.all (fun w => decide (numericShortKey w = b388.1)) = true := by decide +kernel

private theorem pass388 : (mixedCheck b388 || distinguishes numericPairs b388) = true := by
  rw [show mixedCheck b388 = true from (numericMixedCheck_eq b388).symm.trans (by decide +kernel : numericMixedCheck b388 = true), Bool.true_or]

def b389 : Bucket := ([753, 196, 362], [[4, 3, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs389 : b389.2.all (fun w => decide (numericShortKey w = b389.1)) = true := by decide +kernel

private theorem pass389 : (mixedCheck b389 || distinguishes numericPairs b389) = true := by
  rw [show mixedCheck b389 = true from (numericMixedCheck_eq b389).symm.trans (by decide +kernel : numericMixedCheck b389 = true), Bool.true_or]

def b390 : Bucket := ([754, 243, 480], [[12, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs390 : b390.2.all (fun w => decide (numericShortKey w = b390.1)) = true := by decide +kernel

private theorem pass390 : (mixedCheck b390 || distinguishes numericPairs b390) = true := by
  rw [show mixedCheck b390 = true from (numericMixedCheck_eq b390).symm.trans (by decide +kernel : numericMixedCheck b390 = true), Bool.true_or]

def b391 : Bucket := ([755, 200, 382], [[4, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs391 : b391.2.all (fun w => decide (numericShortKey w = b391.1)) = true := by decide +kernel

private theorem pass391 : (mixedCheck b391 || distinguishes numericPairs b391) = true := by
  rw [show mixedCheck b391 = true from (numericMixedCheck_eq b391).symm.trans (by decide +kernel : numericMixedCheck b391 = true), Bool.true_or]

def b392 : Bucket := ([755, 210, 382], [[4, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs392 : b392.2.all (fun w => decide (numericShortKey w = b392.1)) = true := by decide +kernel

private theorem pass392 : (mixedCheck b392 || distinguishes numericPairs b392) = true := by
  rw [show mixedCheck b392 = true from (numericMixedCheck_eq b392).symm.trans (by decide +kernel : numericMixedCheck b392 = true), Bool.true_or]

def b393 : Bucket := ([756, 204, 370], [[4, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs393 : b393.2.all (fun w => decide (numericShortKey w = b393.1)) = true := by decide +kernel

private theorem pass393 : (mixedCheck b393 || distinguishes numericPairs b393) = true := by
  rw [show mixedCheck b393 = true from (numericMixedCheck_eq b393).symm.trans (by decide +kernel : numericMixedCheck b393 = true), Bool.true_or]

def b394 : Bucket := ([756, 209, 381], [[5, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs394 : b394.2.all (fun w => decide (numericShortKey w = b394.1)) = true := by decide +kernel

private theorem pass394 : (mixedCheck b394 || distinguishes numericPairs b394) = true := by
  rw [show mixedCheck b394 = true from (numericMixedCheck_eq b394).symm.trans (by decide +kernel : numericMixedCheck b394 = true), Bool.true_or]

def b395 : Bucket := ([756, 225, 380], [[6, 6, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs395 : b395.2.all (fun w => decide (numericShortKey w = b395.1)) = true := by decide +kernel

private theorem pass395 : (mixedCheck b395 || distinguishes numericPairs b395) = true := by
  rw [show mixedCheck b395 = true from (numericMixedCheck_eq b395).symm.trans (by decide +kernel : numericMixedCheck b395 = true), Bool.true_or]

def b396 : Bucket := ([757, 200, 365], [[4, 3, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs396 : b396.2.all (fun w => decide (numericShortKey w = b396.1)) = true := by decide +kernel

private theorem pass396 : (mixedCheck b396 || distinguishes numericPairs b396) = true := by
  rw [show mixedCheck b396 = true from (numericMixedCheck_eq b396).symm.trans (by decide +kernel : numericMixedCheck b396 = true), Bool.true_or]

def b397 : Bucket := ([758, 212, 371], [[6, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs397 : b397.2.all (fun w => decide (numericShortKey w = b397.1)) = true := by decide +kernel

private theorem pass397 : (mixedCheck b397 || distinguishes numericPairs b397) = true := by
  rw [show mixedCheck b397 = true from (numericMixedCheck_eq b397).symm.trans (by decide +kernel : numericMixedCheck b397 = true), Bool.true_or]

def b398 : Bucket := ([759, 192, 371], [[5, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs398 : b398.2.all (fun w => decide (numericShortKey w = b398.1)) = true := by decide +kernel

private theorem pass398 : (mixedCheck b398 || distinguishes numericPairs b398) = true := by
  rw [show mixedCheck b398 = true from (numericMixedCheck_eq b398).symm.trans (by decide +kernel : numericMixedCheck b398 = true), Bool.true_or]

def b399 : Bucket := ([760, 206, 368], [[4, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs399 : b399.2.all (fun w => decide (numericShortKey w = b399.1)) = true := by decide +kernel

private theorem pass399 : (mixedCheck b399 || distinguishes numericPairs b399) = true := by
  rw [show mixedCheck b399 = true from (numericMixedCheck_eq b399).symm.trans (by decide +kernel : numericMixedCheck b399 = true), Bool.true_or]

def b400 : Bucket := ([761, 240, 490], [[12, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1], [12, 8, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs400 : b400.2.all (fun w => decide (numericShortKey w = b400.1)) = true := by decide +kernel

private theorem pass400 : (mixedCheck b400 || distinguishes numericPairs b400) = true := by
  rw [show mixedCheck b400 = true from (numericMixedCheck_eq b400).symm.trans (by decide +kernel : numericMixedCheck b400 = true), Bool.true_or]

def b401 : Bucket := ([762, 200, 350], [[5, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs401 : b401.2.all (fun w => decide (numericShortKey w = b401.1)) = true := by decide +kernel

private theorem pass401 : (mixedCheck b401 || distinguishes numericPairs b401) = true := by
  rw [show mixedCheck b401 = true from (numericMixedCheck_eq b401).symm.trans (by decide +kernel : numericMixedCheck b401 = true), Bool.true_or]

def b402 : Bucket := ([764, 214, 375], [[7, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs402 : b402.2.all (fun w => decide (numericShortKey w = b402.1)) = true := by decide +kernel

private theorem pass402 : (mixedCheck b402 || distinguishes numericPairs b402) = true := by
  rw [show mixedCheck b402 = true from (numericMixedCheck_eq b402).symm.trans (by decide +kernel : numericMixedCheck b402 = true), Bool.true_or]

def b403 : Bucket := ([764, 219, 379], [[6, 6, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs403 : b403.2.all (fun w => decide (numericShortKey w = b403.1)) = true := by decide +kernel

private theorem pass403 : (mixedCheck b403 || distinguishes numericPairs b403) = true := by
  rw [show mixedCheck b403 = true from (numericMixedCheck_eq b403).symm.trans (by decide +kernel : numericMixedCheck b403 = true), Bool.true_or]

def b404 : Bucket := ([765, 192, 358], [[4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2]])

private theorem hs404 : b404.2.all (fun w => decide (numericShortKey w = b404.1)) = true := by decide +kernel

private theorem pass404 : (mixedCheck b404 || distinguishes numericPairs b404) = true := by
  rw [show mixedCheck b404 = true from (numericMixedCheck_eq b404).symm.trans (by decide +kernel : numericMixedCheck b404 = true), Bool.true_or]

def b405 : Bucket := ([766, 240, 495], [[11, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs405 : b405.2.all (fun w => decide (numericShortKey w = b405.1)) = true := by decide +kernel

private theorem pass405 : (mixedCheck b405 || distinguishes numericPairs b405) = true := by
  rw [show mixedCheck b405 = true from (numericMixedCheck_eq b405).symm.trans (by decide +kernel : numericMixedCheck b405 = true), Bool.true_or]

def b406 : Bucket := ([768, 189, 359], [[4, 4, 3, 3, 3, 3, 3, 3, 2, 1, 1]])

private theorem hs406 : b406.2.all (fun w => decide (numericShortKey w = b406.1)) = true := by decide +kernel

private theorem pass406 : (mixedCheck b406 || distinguishes numericPairs b406) = true := by
  rw [show mixedCheck b406 = true from (numericMixedCheck_eq b406).symm.trans (by decide +kernel : numericMixedCheck b406 = true), Bool.true_or]

def b407 : Bucket := ([769, 197, 371], [[4, 3, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs407 : b407.2.all (fun w => decide (numericShortKey w = b407.1)) = true := by decide +kernel

private theorem pass407 : (mixedCheck b407 || distinguishes numericPairs b407) = true := by
  rw [show mixedCheck b407 = true from (numericMixedCheck_eq b407).symm.trans (by decide +kernel : numericMixedCheck b407 = true), Bool.true_or]

def b408 : Bucket := ([769, 203, 370], [[6, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs408 : b408.2.all (fun w => decide (numericShortKey w = b408.1)) = true := by decide +kernel

private theorem pass408 : (mixedCheck b408 || distinguishes numericPairs b408) = true := by
  rw [show mixedCheck b408 = true from (numericMixedCheck_eq b408).symm.trans (by decide +kernel : numericMixedCheck b408 = true), Bool.true_or]

def b409 : Bucket := ([769, 243, 495], [[12, 7, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs409 : b409.2.all (fun w => decide (numericShortKey w = b409.1)) = true := by decide +kernel

private theorem pass409 : (mixedCheck b409 || distinguishes numericPairs b409) = true := by
  rw [show mixedCheck b409 = true from (numericMixedCheck_eq b409).symm.trans (by decide +kernel : numericMixedCheck b409 = true), Bool.true_or]

def b410 : Bucket := ([770, 196, 368], [[4, 4, 4, 4, 4, 4, 2, 1, 1, 1, 1]])

private theorem hs410 : b410.2.all (fun w => decide (numericShortKey w = b410.1)) = true := by decide +kernel

private theorem pass410 : (mixedCheck b410 || distinguishes numericPairs b410) = true := by
  rw [show mixedCheck b410 = true from (numericMixedCheck_eq b410).symm.trans (by decide +kernel : numericMixedCheck b410 = true), Bool.true_or]

def b411 : Bucket := ([770, 210, 391], [[6, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs411 : b411.2.all (fun w => decide (numericShortKey w = b411.1)) = true := by decide +kernel

private theorem pass411 : (mixedCheck b411 || distinguishes numericPairs b411) = true := by
  rw [show mixedCheck b411 = true from (numericMixedCheck_eq b411).symm.trans (by decide +kernel : numericMixedCheck b411 = true), Bool.true_or]

def b412 : Bucket := ([770, 225, 424], [[9, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs412 : b412.2.all (fun w => decide (numericShortKey w = b412.1)) = true := by decide +kernel

private theorem pass412 : (mixedCheck b412 || distinguishes numericPairs b412) = true := by
  rw [show mixedCheck b412 = true from (numericMixedCheck_eq b412).symm.trans (by decide +kernel : numericMixedCheck b412 = true), Bool.true_or]

def b413 : Bucket := ([770, 244, 495], [[13, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], [13, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs413 : b413.2.all (fun w => decide (numericShortKey w = b413.1)) = true := by decide +kernel

private theorem pass413 : (mixedCheck b413 || distinguishes numericPairs b413) = true := by
  rw [show mixedCheck b413 = true from (numericMixedCheck_eq b413).symm.trans (by decide +kernel : numericMixedCheck b413 = true), Bool.true_or]

def b414 : Bucket := ([771, 225, 375], [[7, 7, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs414 : b414.2.all (fun w => decide (numericShortKey w = b414.1)) = true := by decide +kernel

private theorem pass414 : (mixedCheck b414 || distinguishes numericPairs b414) = true := by
  rw [show mixedCheck b414 = true from (numericMixedCheck_eq b414).symm.trans (by decide +kernel : numericMixedCheck b414 = true), Bool.true_or]

def b415 : Bucket := ([771, 236, 504], [[10, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs415 : b415.2.all (fun w => decide (numericShortKey w = b415.1)) = true := by decide +kernel

private theorem pass415 : (mixedCheck b415 || distinguishes numericPairs b415) = true := by
  rw [show mixedCheck b415 = true from (numericMixedCheck_eq b415).symm.trans (by decide +kernel : numericMixedCheck b415 = true), Bool.true_or]

def b416 : Bucket := ([772, 194, 367], [[4, 4, 4, 4, 4, 3, 3, 2, 1, 1]])

private theorem hs416 : b416.2.all (fun w => decide (numericShortKey w = b416.1)) = true := by decide +kernel

private theorem pass416 : (mixedCheck b416 || distinguishes numericPairs b416) = true := by
  rw [show mixedCheck b416 = true from (numericMixedCheck_eq b416).symm.trans (by decide +kernel : numericMixedCheck b416 = true), Bool.true_or]

def b417 : Bucket := ([772, 194, 382], [[6, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs417 : b417.2.all (fun w => decide (numericShortKey w = b417.1)) = true := by decide +kernel

private theorem pass417 : (mixedCheck b417 || distinguishes numericPairs b417) = true := by
  rw [show mixedCheck b417 = true from (numericMixedCheck_eq b417).symm.trans (by decide +kernel : numericMixedCheck b417 = true), Bool.true_or]

def b418 : Bucket := ([772, 237, 504], [[10, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs418 : b418.2.all (fun w => decide (numericShortKey w = b418.1)) = true := by decide +kernel

private theorem pass418 : (mixedCheck b418 || distinguishes numericPairs b418) = true := by
  rw [show mixedCheck b418 = true from (numericMixedCheck_eq b418).symm.trans (by decide +kernel : numericMixedCheck b418 = true), Bool.true_or]

def b419 : Bucket := ([774, 201, 390], [[5, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs419 : b419.2.all (fun w => decide (numericShortKey w = b419.1)) = true := by decide +kernel

private theorem pass419 : (mixedCheck b419 || distinguishes numericPairs b419) = true := by
  rw [show mixedCheck b419 = true from (numericMixedCheck_eq b419).symm.trans (by decide +kernel : numericMixedCheck b419 = true), Bool.true_or]

def b420 : Bucket := ([774, 239, 504], [[11, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs420 : b420.2.all (fun w => decide (numericShortKey w = b420.1)) = true := by decide +kernel

private theorem pass420 : (mixedCheck b420 || distinguishes numericPairs b420) = true := by
  rw [show mixedCheck b420 = true from (numericMixedCheck_eq b420).symm.trans (by decide +kernel : numericMixedCheck b420 = true), Bool.true_or]

def b421 : Bucket := ([774, 243, 500], [[12, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs421 : b421.2.all (fun w => decide (numericShortKey w = b421.1)) = true := by decide +kernel

private theorem pass421 : (mixedCheck b421 || distinguishes numericPairs b421) = true := by
  rw [show mixedCheck b421 = true from (numericMixedCheck_eq b421).symm.trans (by decide +kernel : numericMixedCheck b421 = true), Bool.true_or]

def b422 : Bucket := ([775, 197, 368], [[4, 4, 4, 4, 3, 3, 2, 2, 2, 2]])

private theorem hs422 : b422.2.all (fun w => decide (numericShortKey w = b422.1)) = true := by decide +kernel

private theorem pass422 : (mixedCheck b422 || distinguishes numericPairs b422) = true := by
  rw [show mixedCheck b422 = true from (numericMixedCheck_eq b422).symm.trans (by decide +kernel : numericMixedCheck b422 = true), Bool.true_or]

def b423 : Bucket := ([776, 207, 378], [[4, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs423 : b423.2.all (fun w => decide (numericShortKey w = b423.1)) = true := by decide +kernel

private theorem pass423 : (mixedCheck b423 || distinguishes numericPairs b423) = true := by
  rw [show mixedCheck b423 = true from (numericMixedCheck_eq b423).symm.trans (by decide +kernel : numericMixedCheck b423 = true), Bool.true_or]

def b424 : Bucket := ([777, 204, 392], [[5, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs424 : b424.2.all (fun w => decide (numericShortKey w = b424.1)) = true := by decide +kernel

private theorem pass424 : (mixedCheck b424 || distinguishes numericPairs b424) = true := by
  rw [show mixedCheck b424 = true from (numericMixedCheck_eq b424).symm.trans (by decide +kernel : numericMixedCheck b424 = true), Bool.true_or]

def b425 : Bucket := ([777, 222, 384], [[6, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs425 : b425.2.all (fun w => decide (numericShortKey w = b425.1)) = true := by decide +kernel

private theorem pass425 : (mixedCheck b425 || distinguishes numericPairs b425) = true := by
  rw [show mixedCheck b425 = true from (numericMixedCheck_eq b425).symm.trans (by decide +kernel : numericMixedCheck b425 = true), Bool.true_or]

def b426 : Bucket := ([777, 231, 403], [[11, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs426 : b426.2.all (fun w => decide (numericShortKey w = b426.1)) = true := by decide +kernel

private theorem pass426 : (mixedCheck b426 || distinguishes numericPairs b426) = true := by
  rw [show mixedCheck b426 = true from (numericMixedCheck_eq b426).symm.trans (by decide +kernel : numericMixedCheck b426 = true), Bool.true_or]

def b427 : Bucket := ([783, 198, 387], [[4, 4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs427 : b427.2.all (fun w => decide (numericShortKey w = b427.1)) = true := by decide +kernel

private theorem pass427 : (mixedCheck b427 || distinguishes numericPairs b427) = true := by
  rw [show mixedCheck b427 = true from (numericMixedCheck_eq b427).symm.trans (by decide +kernel : numericMixedCheck b427 = true), Bool.true_or]

def b428 : Bucket := ([783, 216, 392], [[8, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs428 : b428.2.all (fun w => decide (numericShortKey w = b428.1)) = true := by decide +kernel

private theorem pass428 : (mixedCheck b428 || distinguishes numericPairs b428) = true := by
  rw [show mixedCheck b428 = true from (numericMixedCheck_eq b428).symm.trans (by decide +kernel : numericMixedCheck b428 = true), Bool.true_or]

def b429 : Bucket := ([784, 197, 371], [[4, 4, 4, 4, 4, 3, 2, 2, 2, 1]])

private theorem hs429 : b429.2.all (fun w => decide (numericShortKey w = b429.1)) = true := by decide +kernel

private theorem pass429 : (mixedCheck b429 || distinguishes numericPairs b429) = true := by
  rw [show mixedCheck b429 = true from (numericMixedCheck_eq b429).symm.trans (by decide +kernel : numericMixedCheck b429 = true), Bool.true_or]

def b430 : Bucket := ([784, 243, 510], [[12, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs430 : b430.2.all (fun w => decide (numericShortKey w = b430.1)) = true := by decide +kernel

private theorem pass430 : (mixedCheck b430 || distinguishes numericPairs b430) = true := by
  rw [show mixedCheck b430 = true from (numericMixedCheck_eq b430).symm.trans (by decide +kernel : numericMixedCheck b430 = true), Bool.true_or]

def b431 : Bucket := ([785, 241, 513], [[11, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs431 : b431.2.all (fun w => decide (numericShortKey w = b431.1)) = true := by decide +kernel

private theorem pass431 : (mixedCheck b431 || distinguishes numericPairs b431) = true := by
  rw [show mixedCheck b431 = true from (numericMixedCheck_eq b431).symm.trans (by decide +kernel : numericMixedCheck b431 = true), Bool.true_or]

def b432 : Bucket := ([786, 204, 397], [[5, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs432 : b432.2.all (fun w => decide (numericShortKey w = b432.1)) = true := by decide +kernel

private theorem pass432 : (mixedCheck b432 || distinguishes numericPairs b432) = true := by
  rw [show mixedCheck b432 = true from (numericMixedCheck_eq b432).symm.trans (by decide +kernel : numericMixedCheck b432 = true), Bool.true_or]

def b433 : Bucket := ([786, 208, 362], [[5, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs433 : b433.2.all (fun w => decide (numericShortKey w = b433.1)) = true := by decide +kernel

private theorem pass433 : (mixedCheck b433 || distinguishes numericPairs b433) = true := by
  rw [show mixedCheck b433 = true from (numericMixedCheck_eq b433).symm.trans (by decide +kernel : numericMixedCheck b433 = true), Bool.true_or]

def b434 : Bucket := ([787, 221, 385], [[7, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs434 : b434.2.all (fun w => decide (numericShortKey w = b434.1)) = true := by decide +kernel

private theorem pass434 : (mixedCheck b434 || distinguishes numericPairs b434) = true := by
  rw [show mixedCheck b434 = true from (numericMixedCheck_eq b434).symm.trans (by decide +kernel : numericMixedCheck b434 = true), Bool.true_or]

def b435 : Bucket := ([789, 193, 369], [[4, 4, 3, 3, 3, 3, 3, 2, 2, 2, 1]])

private theorem hs435 : b435.2.all (fun w => decide (numericShortKey w = b435.1)) = true := by decide +kernel

private theorem pass435 : (mixedCheck b435 || distinguishes numericPairs b435) = true := by
  rw [show mixedCheck b435 = true from (numericMixedCheck_eq b435).symm.trans (by decide +kernel : numericMixedCheck b435 = true), Bool.true_or]

def b436 : Bucket := ([789, 199, 384], [[4, 4, 4, 4, 4, 3, 3, 1, 1, 1, 1]])

private theorem hs436 : b436.2.all (fun w => decide (numericShortKey w = b436.1)) = true := by decide +kernel

private theorem pass436 : (mixedCheck b436 || distinguishes numericPairs b436) = true := by
  rw [show mixedCheck b436 = true from (numericMixedCheck_eq b436).symm.trans (by decide +kernel : numericMixedCheck b436 = true), Bool.true_or]

def b437 : Bucket := ([789, 201, 388], [[4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs437 : b437.2.all (fun w => decide (numericShortKey w = b437.1)) = true := by decide +kernel

private theorem pass437 : (mixedCheck b437 || distinguishes numericPairs b437) = true := by
  rw [show mixedCheck b437 = true from (numericMixedCheck_eq b437).symm.trans (by decide +kernel : numericMixedCheck b437 = true), Bool.true_or]

def b438 : Bucket := ([789, 210, 384], [[5, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs438 : b438.2.all (fun w => decide (numericShortKey w = b438.1)) = true := by decide +kernel

private theorem pass438 : (mixedCheck b438 || distinguishes numericPairs b438) = true := by
  rw [show mixedCheck b438 = true from (numericMixedCheck_eq b438).symm.trans (by decide +kernel : numericMixedCheck b438 = true), Bool.true_or]

def b439 : Bucket := ([790, 178, 336], [[5, 4, 3, 3, 3, 3, 3, 3, 3]])

private theorem hs439 : b439.2.all (fun w => decide (numericShortKey w = b439.1)) = true := by decide +kernel

private theorem pass439 : (mixedCheck b439 || distinguishes numericPairs b439) = true := by
  rw [show mixedCheck b439 = true from (numericMixedCheck_eq b439).symm.trans (by decide +kernel : numericMixedCheck b439 = true), Bool.true_or]

def b440 : Bucket := ([790, 209, 395], [[4, 4, 4, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs440 : b440.2.all (fun w => decide (numericShortKey w = b440.1)) = true := by decide +kernel

private theorem pass440 : (mixedCheck b440 || distinguishes numericPairs b440) = true := by
  rw [show mixedCheck b440 = true from (numericMixedCheck_eq b440).symm.trans (by decide +kernel : numericMixedCheck b440 = true), Bool.true_or]

def b441 : Bucket := ([794, 206, 391], [[4, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs441 : b441.2.all (fun w => decide (numericShortKey w = b441.1)) = true := by decide +kernel

private theorem pass441 : (mixedCheck b441 || distinguishes numericPairs b441) = true := by
  rw [show mixedCheck b441 = true from (numericMixedCheck_eq b441).symm.trans (by decide +kernel : numericMixedCheck b441 = true), Bool.true_or]

def b442 : Bucket := ([795, 184, 338], [[5, 4, 4, 4, 4, 3, 3, 3]])

private theorem hs442 : b442.2.all (fun w => decide (numericShortKey w = b442.1)) = true := by decide +kernel

private theorem pass442 : (mixedCheck b442 || distinguishes numericPairs b442) = true := by
  rw [show mixedCheck b442 = true from (numericMixedCheck_eq b442).symm.trans (by decide +kernel : numericMixedCheck b442 = true), Bool.true_or]

def b443 : Bucket := ([795, 196, 377], [[4, 4, 4, 4, 3, 3, 3, 2, 2, 1]])

private theorem hs443 : b443.2.all (fun w => decide (numericShortKey w = b443.1)) = true := by decide +kernel

private theorem pass443 : (mixedCheck b443 || distinguishes numericPairs b443) = true := by
  rw [show mixedCheck b443 = true from (numericMixedCheck_eq b443).symm.trans (by decide +kernel : numericMixedCheck b443 = true), Bool.true_or]

def b444 : Bucket := ([795, 206, 382], [[5, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs444 : b444.2.all (fun w => decide (numericShortKey w = b444.1)) = true := by decide +kernel

private theorem pass444 : (mixedCheck b444 || distinguishes numericPairs b444) = true := by
  rw [show mixedCheck b444 = true from (numericMixedCheck_eq b444).symm.trans (by decide +kernel : numericMixedCheck b444 = true), Bool.true_or]

def b445 : Bucket := ([795, 219, 395], [[6, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs445 : b445.2.all (fun w => decide (numericShortKey w = b445.1)) = true := by decide +kernel

private theorem pass445 : (mixedCheck b445 || distinguishes numericPairs b445) = true := by
  rw [show mixedCheck b445 = true from (numericMixedCheck_eq b445).symm.trans (by decide +kernel : numericMixedCheck b445 = true), Bool.true_or]

def b446 : Bucket := ([798, 227, 410], [[6, 6, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs446 : b446.2.all (fun w => decide (numericShortKey w = b446.1)) = true := by decide +kernel

private theorem pass446 : (mixedCheck b446 || distinguishes numericPairs b446) = true := by
  rw [show mixedCheck b446 = true from (numericMixedCheck_eq b446).symm.trans (by decide +kernel : numericMixedCheck b446 = true), Bool.true_or]

def b447 : Bucket := ([800, 191, 378], [[5, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs447 : b447.2.all (fun w => decide (numericShortKey w = b447.1)) = true := by decide +kernel

private theorem pass447 : (mixedCheck b447 || distinguishes numericPairs b447) = true := by
  rw [show mixedCheck b447 = true from (numericMixedCheck_eq b447).symm.trans (by decide +kernel : numericMixedCheck b447 = true), Bool.true_or]

def chunk06 : List Bucket := [b384, b385, b386, b387, b388, b389, b390, b391, b392, b393, b394, b395, b396, b397, b398, b399, b400, b401, b402, b403, b404, b405, b406, b407, b408, b409, b410, b411, b412, b413, b414, b415, b416, b417, b418, b419, b420, b421, b422, b423, b424, b425, b426, b427, b428, b429, b430, b431, b432, b433, b434, b435, b436, b437, b438, b439, b440, b441, b442, b443, b444, b445, b446, b447]

theorem chunk06_checks : chunk06.all (fun g => mixedCheck g || distinguishes numericPairs g) = true := by
  simp only [chunk06, List.all_cons, List.all_nil, Bool.true_and, pass384, pass385, pass386, pass387, pass388, pass389, pass390, pass391, pass392, pass393, pass394, pass395, pass396, pass397, pass398, pass399, pass400, pass401, pass402, pass403, pass404, pass405, pass406, pass407, pass408, pass409, pass410, pass411, pass412, pass413, pass414, pass415, pass416, pass417, pass418, pass419, pass420, pass421, pass422, pass423, pass424, pass425, pass426, pass427, pass428, pass429, pass430, pass431, pass432, pass433, pass434, pass435, pass436, pass437, pass438, pass439, pass440, pass441, pass442, pass443, pass444, pass445, pass446, pass447]

theorem chunk06_keys : chunk06.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk06, List.all_cons, List.all_nil, Bool.true_and, hs384, hs385, hs386, hs387, hs388, hs389, hs390, hs391, hs392, hs393, hs394, hs395, hs396, hs397, hs398, hs399, hs400, hs401, hs402, hs403, hs404, hs405, hs406, hs407, hs408, hs409, hs410, hs411, hs412, hs413, hs414, hs415, hs416, hs417, hs418, hs419, hs420, hs421, hs422, hs423, hs424, hs425, hs426, hs427, hs428, hs429, hs430, hs431, hs432, hs433, hs434, hs435, hs436, hs437, hs438, hs439, hs440, hs441, hs442, hs443, hs444, hs445, hs446, hs447]

end AllDiagrams.NumericCompact30
