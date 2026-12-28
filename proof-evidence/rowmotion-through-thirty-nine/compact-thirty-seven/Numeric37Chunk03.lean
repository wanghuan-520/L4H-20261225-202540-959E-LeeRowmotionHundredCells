import ReturnFeature

import ListCornerPeriodComparison

import MemoKey

namespace AllDiagrams.NumericCompact37

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b384 : Bucket := ([1054, 314, 702], [[8, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs384 : b384.2.all (fun w => decide (numericShortKey w = b384.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline384 : (mixedCheck b384 || distinguishes numericPairs b384) = true := by
  rw [show mixedCheck b384 = true from (numericMixedCheck_eq b384).symm.trans (by decide +kernel : numericMixedCheck b384 = true), Bool.true_or]

private theorem pass384 : (mixedCheck b384 || distinguishes numericPairs b384 || distinguishes (singletonReturnSignature [32]) b384) = true := by
  rw [baseline384, Bool.true_or]

def b385 : Bucket := ([1056, 270, 490], [[5, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs385 : b385.2.all (fun w => decide (numericShortKey w = b385.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline385 : (mixedCheck b385 || distinguishes numericPairs b385) = true := by
  rw [show mixedCheck b385 = true from (numericMixedCheck_eq b385).symm.trans (by decide +kernel : numericMixedCheck b385 = true), Bool.true_or]

private theorem pass385 : (mixedCheck b385 || distinguishes numericPairs b385 || distinguishes (singletonReturnSignature [32]) b385) = true := by
  rw [baseline385, Bool.true_or]

def b386 : Bucket := ([1057, 261, 523], [[4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs386 : b386.2.all (fun w => decide (numericShortKey w = b386.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline386 : (mixedCheck b386 || distinguishes numericPairs b386) = true := by
  rw [show mixedCheck b386 = true from (numericMixedCheck_eq b386).symm.trans (by decide +kernel : numericMixedCheck b386 = true), Bool.true_or]

private theorem pass386 : (mixedCheck b386 || distinguishes numericPairs b386 || distinguishes (singletonReturnSignature [32]) b386) = true := by
  rw [baseline386, Bool.true_or]

def b387 : Bucket := ([1057, 319, 700], [[9, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs387 : b387.2.all (fun w => decide (numericShortKey w = b387.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline387 : (mixedCheck b387 || distinguishes numericPairs b387) = true := by
  rw [show mixedCheck b387 = true from (numericMixedCheck_eq b387).symm.trans (by decide +kernel : numericMixedCheck b387 = true), Bool.true_or]

private theorem pass387 : (mixedCheck b387 || distinguishes numericPairs b387 || distinguishes (singletonReturnSignature [32]) b387) = true := by
  rw [baseline387, Bool.true_or]

def b388 : Bucket := ([1057, 356, 663], [[15, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs388 : b388.2.all (fun w => decide (numericShortKey w = b388.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline388 : (mixedCheck b388 || distinguishes numericPairs b388) = true := by
  rw [show mixedCheck b388 = true from (numericMixedCheck_eq b388).symm.trans (by decide +kernel : numericMixedCheck b388 = true), Bool.true_or]

private theorem pass388 : (mixedCheck b388 || distinguishes numericPairs b388 || distinguishes (singletonReturnSignature [32]) b388) = true := by
  rw [baseline388, Bool.true_or]

def b389 : Bucket := ([1059, 289, 525], [[6, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs389 : b389.2.all (fun w => decide (numericShortKey w = b389.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline389 : (mixedCheck b389 || distinguishes numericPairs b389) = true := by
  rw [show mixedCheck b389 = true from (numericMixedCheck_eq b389).symm.trans (by decide +kernel : numericMixedCheck b389 = true), Bool.true_or]

private theorem pass389 : (mixedCheck b389 || distinguishes numericPairs b389 || distinguishes (singletonReturnSignature [32]) b389) = true := by
  rw [baseline389, Bool.true_or]

def b390 : Bucket := ([1061, 360, 663], [[16, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs390 : b390.2.all (fun w => decide (numericShortKey w = b390.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline390 : (mixedCheck b390 || distinguishes numericPairs b390) = true := by
  rw [show mixedCheck b390 = true from (numericMixedCheck_eq b390).symm.trans (by decide +kernel : numericMixedCheck b390 = true), Bool.true_or]

private theorem pass390 : (mixedCheck b390 || distinguishes numericPairs b390 || distinguishes (singletonReturnSignature [32]) b390) = true := by
  rw [baseline390, Bool.true_or]

def b391 : Bucket := ([1063, 273, 517], [[6, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs391 : b391.2.all (fun w => decide (numericShortKey w = b391.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline391 : (mixedCheck b391 || distinguishes numericPairs b391) = true := by
  rw [show mixedCheck b391 = true from (numericMixedCheck_eq b391).symm.trans (by decide +kernel : numericMixedCheck b391 = true), Bool.true_or]

private theorem pass391 : (mixedCheck b391 || distinguishes numericPairs b391 || distinguishes (singletonReturnSignature [32]) b391) = true := by
  rw [baseline391, Bool.true_or]

def b392 : Bucket := ([1063, 345, 680], [[12, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs392 : b392.2.all (fun w => decide (numericShortKey w = b392.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline392 : (mixedCheck b392 || distinguishes numericPairs b392) = true := by
  rw [show mixedCheck b392 = true from (numericMixedCheck_eq b392).symm.trans (by decide +kernel : numericMixedCheck b392 = true), Bool.true_or]

private theorem pass392 : (mixedCheck b392 || distinguishes numericPairs b392 || distinguishes (singletonReturnSignature [32]) b392) = true := by
  rw [baseline392, Bool.true_or]

def b393 : Bucket := ([1065, 280, 535], [[4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs393 : b393.2.all (fun w => decide (numericShortKey w = b393.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline393 : (mixedCheck b393 || distinguishes numericPairs b393) = true := by
  rw [show mixedCheck b393 = true from (numericMixedCheck_eq b393).symm.trans (by decide +kernel : numericMixedCheck b393 = true), Bool.true_or]

private theorem pass393 : (mixedCheck b393 || distinguishes numericPairs b393 || distinguishes (singletonReturnSignature [32]) b393) = true := by
  rw [baseline393, Bool.true_or]

def b394 : Bucket := ([1065, 291, 529], [[7, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs394 : b394.2.all (fun w => decide (numericShortKey w = b394.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline394 : (mixedCheck b394 || distinguishes numericPairs b394) = true := by
  rw [show mixedCheck b394 = true from (numericMixedCheck_eq b394).symm.trans (by decide +kernel : numericMixedCheck b394 = true), Bool.true_or]

private theorem pass394 : (mixedCheck b394 || distinguishes numericPairs b394 || distinguishes (singletonReturnSignature [32]) b394) = true := by
  rw [baseline394, Bool.true_or]

def b395 : Bucket := ([1065, 296, 599], [[4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs395 : b395.2.all (fun w => decide (numericShortKey w = b395.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline395 : (mixedCheck b395 || distinguishes numericPairs b395) = true := by
  rw [show mixedCheck b395 = true from (numericMixedCheck_eq b395).symm.trans (by decide +kernel : numericMixedCheck b395 = true), Bool.true_or]

private theorem pass395 : (mixedCheck b395 || distinguishes numericPairs b395 || distinguishes (singletonReturnSignature [32]) b395) = true := by
  rw [baseline395, Bool.true_or]

def b396 : Bucket := ([1065, 312, 715], [[7, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs396 : b396.2.all (fun w => decide (numericShortKey w = b396.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline396 : (mixedCheck b396 || distinguishes numericPairs b396) = true := by
  rw [show mixedCheck b396 = true from (numericMixedCheck_eq b396).symm.trans (by decide +kernel : numericMixedCheck b396 = true), Bool.true_or]

private theorem pass396 : (mixedCheck b396 || distinguishes numericPairs b396 || distinguishes (singletonReturnSignature [32]) b396) = true := by
  rw [baseline396, Bool.true_or]

def b397 : Bucket := ([1065, 325, 702], [[11, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs397 : b397.2.all (fun w => decide (numericShortKey w = b397.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline397 : (mixedCheck b397 || distinguishes numericPairs b397) = true := by
  rw [show mixedCheck b397 = true from (numericMixedCheck_eq b397).symm.trans (by decide +kernel : numericMixedCheck b397 = true), Bool.true_or]

private theorem pass397 : (mixedCheck b397 || distinguishes numericPairs b397 || distinguishes (singletonReturnSignature [32]) b397) = true := by
  rw [baseline397, Bool.true_or]

def b398 : Bucket := ([1068, 270, 541], [[4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs398 : b398.2.all (fun w => decide (numericShortKey w = b398.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline398 : (mixedCheck b398 || distinguishes numericPairs b398) = true := by
  rw [show mixedCheck b398 = true from (numericMixedCheck_eq b398).symm.trans (by decide +kernel : numericMixedCheck b398 = true), Bool.true_or]

private theorem pass398 : (mixedCheck b398 || distinguishes numericPairs b398 || distinguishes (singletonReturnSignature [32]) b398) = true := by
  rw [baseline398, Bool.true_or]

def b399 : Bucket := ([1068, 355, 675], [[11, 11, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs399 : b399.2.all (fun w => decide (numericShortKey w = b399.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline399 : (mixedCheck b399 || distinguishes numericPairs b399) = true := by
  rw [show mixedCheck b399 = true from (numericMixedCheck_eq b399).symm.trans (by decide +kernel : numericMixedCheck b399 = true), Bool.true_or]

private theorem pass399 : (mixedCheck b399 || distinguishes numericPairs b399 || distinguishes (singletonReturnSignature [32]) b399) = true := by
  rw [baseline399, Bool.true_or]

def b400 : Bucket := ([1070, 303, 534], [[4, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs400 : b400.2.all (fun w => decide (numericShortKey w = b400.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline400 : (mixedCheck b400 || distinguishes numericPairs b400) = true := by
  rw [show mixedCheck b400 = true from (numericMixedCheck_eq b400).symm.trans (by decide +kernel : numericMixedCheck b400 = true), Bool.true_or]

private theorem pass400 : (mixedCheck b400 || distinguishes numericPairs b400 || distinguishes (singletonReturnSignature [32]) b400) = true := by
  rw [baseline400, Bool.true_or]

def b401 : Bucket := ([1070, 360, 672], [[16, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs401 : b401.2.all (fun w => decide (numericShortKey w = b401.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline401 : (mixedCheck b401 || distinguishes numericPairs b401) = true := by
  rw [show mixedCheck b401 = true from (numericMixedCheck_eq b401).symm.trans (by decide +kernel : numericMixedCheck b401 = true), Bool.true_or]

private theorem pass401 : (mixedCheck b401 || distinguishes numericPairs b401 || distinguishes (singletonReturnSignature [32]) b401) = true := by
  rw [baseline401, Bool.true_or]

def b402 : Bucket := ([1071, 286, 549], [[5, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs402 : b402.2.all (fun w => decide (numericShortKey w = b402.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline402 : (mixedCheck b402 || distinguishes numericPairs b402) = true := by
  rw [show mixedCheck b402 = true from (numericMixedCheck_eq b402).symm.trans (by decide +kernel : numericMixedCheck b402 = true), Bool.true_or]

private theorem pass402 : (mixedCheck b402 || distinguishes numericPairs b402 || distinguishes (singletonReturnSignature [32]) b402) = true := by
  rw [baseline402, Bool.true_or]

def b403 : Bucket := ([1072, 362, 672], [[17, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs403 : b403.2.all (fun w => decide (numericShortKey w = b403.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline403 : (mixedCheck b403 || distinguishes numericPairs b403) = true := by
  rw [show mixedCheck b403 = true from (numericMixedCheck_eq b403).symm.trans (by decide +kernel : numericMixedCheck b403 = true), Bool.true_or]

private theorem pass403 : (mixedCheck b403 || distinguishes numericPairs b403 || distinguishes (singletonReturnSignature [32]) b403) = true := by
  rw [baseline403, Bool.true_or]

def b404 : Bucket := ([1073, 315, 720], [[7, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs404 : b404.2.all (fun w => decide (numericShortKey w = b404.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline404 : (mixedCheck b404 || distinguishes numericPairs b404) = true := by
  rw [show mixedCheck b404 = true from (numericMixedCheck_eq b404).symm.trans (by decide +kernel : numericMixedCheck b404 = true), Bool.true_or]

private theorem pass404 : (mixedCheck b404 || distinguishes numericPairs b404 || distinguishes (singletonReturnSignature [32]) b404) = true := by
  rw [baseline404, Bool.true_or]

def b405 : Bucket := ([1074, 334, 702], [[11, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs405 : b405.2.all (fun w => decide (numericShortKey w = b405.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline405 : (mixedCheck b405 || distinguishes numericPairs b405) = true := by
  rw [show mixedCheck b405 = true from (numericMixedCheck_eq b405).symm.trans (by decide +kernel : numericMixedCheck b405 = true), Bool.true_or]

private theorem pass405 : (mixedCheck b405 || distinguishes numericPairs b405 || distinguishes (singletonReturnSignature [32]) b405) = true := by
  rw [baseline405, Bool.true_or]

def b406 : Bucket := ([1075, 295, 607], [[4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs406 : b406.2.all (fun w => decide (numericShortKey w = b406.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline406 : (mixedCheck b406 || distinguishes numericPairs b406) = true := by
  rw [show mixedCheck b406 = true from (numericMixedCheck_eq b406).symm.trans (by decide +kernel : numericMixedCheck b406 = true), Bool.true_or]

private theorem pass406 : (mixedCheck b406 || distinguishes numericPairs b406 || distinguishes (singletonReturnSignature [32]) b406) = true := by
  rw [baseline406, Bool.true_or]

def b407 : Bucket := ([1075, 362, 675], [[17, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs407 : b407.2.all (fun w => decide (numericShortKey w = b407.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline407 : (mixedCheck b407 || distinguishes numericPairs b407) = true := by
  rw [show mixedCheck b407 = true from (numericMixedCheck_eq b407).symm.trans (by decide +kernel : numericMixedCheck b407 = true), Bool.true_or]

private theorem pass407 : (mixedCheck b407 || distinguishes numericPairs b407 || distinguishes (singletonReturnSignature [32]) b407) = true := by
  rw [baseline407, Bool.true_or]

def b408 : Bucket := ([1076, 278, 550], [[5, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs408 : b408.2.all (fun w => decide (numericShortKey w = b408.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline408 : (mixedCheck b408 || distinguishes numericPairs b408) = true := by
  rw [show mixedCheck b408 = true from (numericMixedCheck_eq b408).symm.trans (by decide +kernel : numericMixedCheck b408 = true), Bool.true_or]

private theorem pass408 : (mixedCheck b408 || distinguishes numericPairs b408 || distinguishes (singletonReturnSignature [32]) b408) = true := by
  rw [baseline408, Bool.true_or]

def b409 : Bucket := ([1077, 294, 540], [[4, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs409 : b409.2.all (fun w => decide (numericShortKey w = b409.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline409 : (mixedCheck b409 || distinguishes numericPairs b409) = true := by
  rw [show mixedCheck b409 = true from (numericMixedCheck_eq b409).symm.trans (by decide +kernel : numericMixedCheck b409 = true), Bool.true_or]

private theorem pass409 : (mixedCheck b409 || distinguishes numericPairs b409 || distinguishes (singletonReturnSignature [32]) b409) = true := by
  rw [baseline409, Bool.true_or]

def b410 : Bucket := ([1078, 315, 550], [[4, 4, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs410 : b410.2.all (fun w => decide (numericShortKey w = b410.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline410 : (mixedCheck b410 || distinguishes numericPairs b410) = true := by
  rw [show mixedCheck b410 = true from (numericMixedCheck_eq b410).symm.trans (by decide +kernel : numericMixedCheck b410 = true), Bool.true_or]

private theorem pass410 : (mixedCheck b410 || distinguishes numericPairs b410 || distinguishes (singletonReturnSignature [32]) b410) = true := by
  rw [baseline410, Bool.true_or]

def b411 : Bucket := ([1078, 315, 725], [[7, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs411 : b411.2.all (fun w => decide (numericShortKey w = b411.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline411 : (mixedCheck b411 || distinguishes numericPairs b411) = true := by
  rw [show mixedCheck b411 = true from (numericMixedCheck_eq b411).symm.trans (by decide +kernel : numericMixedCheck b411 = true), Bool.true_or]

private theorem pass411 : (mixedCheck b411 || distinguishes numericPairs b411 || distinguishes (singletonReturnSignature [32]) b411) = true := by
  rw [baseline411, Bool.true_or]

def b412 : Bucket := ([1079, 297, 609], [[4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs412 : b412.2.all (fun w => decide (numericShortKey w = b412.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline412 : (mixedCheck b412 || distinguishes numericPairs b412) = true := by
  rw [show mixedCheck b412 = true from (numericMixedCheck_eq b412).symm.trans (by decide +kernel : numericMixedCheck b412 = true), Bool.true_or]

private theorem pass412 : (mixedCheck b412 || distinguishes numericPairs b412 || distinguishes (singletonReturnSignature [32]) b412) = true := by
  rw [baseline412, Bool.true_or]

def b413 : Bucket := ([1081, 315, 728], [[9, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs413 : b413.2.all (fun w => decide (numericShortKey w = b413.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline413 : (mixedCheck b413 || distinguishes numericPairs b413) = true := by
  rw [show mixedCheck b413 = true from (numericMixedCheck_eq b413).symm.trans (by decide +kernel : numericMixedCheck b413 = true), Bool.true_or]

private theorem pass413 : (mixedCheck b413 || distinguishes numericPairs b413 || distinguishes (singletonReturnSignature [32]) b413) = true := by
  rw [baseline413, Bool.true_or]

def b414 : Bucket := ([1082, 264, 525], [[4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1, 1, 1]])

private theorem hs414 : b414.2.all (fun w => decide (numericShortKey w = b414.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline414 : (mixedCheck b414 || distinguishes numericPairs b414) = true := by
  rw [show mixedCheck b414 = true from (numericMixedCheck_eq b414).symm.trans (by decide +kernel : numericMixedCheck b414 = true), Bool.true_or]

private theorem pass414 : (mixedCheck b414 || distinguishes numericPairs b414 || distinguishes (singletonReturnSignature [32]) b414) = true := by
  rw [baseline414, Bool.true_or]

def b415 : Bucket := ([1082, 284, 548], [[4, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs415 : b415.2.all (fun w => decide (numericShortKey w = b415.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline415 : (mixedCheck b415 || distinguishes numericPairs b415) = true := by
  rw [show mixedCheck b415 = true from (numericMixedCheck_eq b415).symm.trans (by decide +kernel : numericMixedCheck b415 = true), Bool.true_or]

private theorem pass415 : (mixedCheck b415 || distinguishes numericPairs b415 || distinguishes (singletonReturnSignature [32]) b415) = true := by
  rw [baseline415, Bool.true_or]

def b416 : Bucket := ([1083, 345, 700], [[11, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs416 : b416.2.all (fun w => decide (numericShortKey w = b416.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline416 : (mixedCheck b416 || distinguishes numericPairs b416) = true := by
  rw [show mixedCheck b416 = true from (numericMixedCheck_eq b416).symm.trans (by decide +kernel : numericMixedCheck b416 = true), Bool.true_or]

private theorem pass416 : (mixedCheck b416 || distinguishes numericPairs b416 || distinguishes (singletonReturnSignature [32]) b416) = true := by
  rw [baseline416, Bool.true_or]

def b417 : Bucket := ([1085, 287, 559], [[6, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs417 : b417.2.all (fun w => decide (numericShortKey w = b417.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline417 : (mixedCheck b417 || distinguishes numericPairs b417) = true := by
  rw [show mixedCheck b417 = true from (numericMixedCheck_eq b417).symm.trans (by decide +kernel : numericMixedCheck b417 = true), Bool.true_or]

private theorem pass417 : (mixedCheck b417 || distinguishes numericPairs b417 || distinguishes (singletonReturnSignature [32]) b417) = true := by
  rw [baseline417, Bool.true_or]

def b418 : Bucket := ([1086, 303, 547], [[6, 6, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs418 : b418.2.all (fun w => decide (numericShortKey w = b418.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline418 : (mixedCheck b418 || distinguishes numericPairs b418) = true := by
  rw [show mixedCheck b418 = true from (numericMixedCheck_eq b418).symm.trans (by decide +kernel : numericMixedCheck b418 = true), Bool.true_or]

private theorem pass418 : (mixedCheck b418 || distinguishes numericPairs b418 || distinguishes (singletonReturnSignature [32]) b418) = true := by
  rw [baseline418, Bool.true_or]

def b419 : Bucket := ([1087, 321, 728], [[10, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs419 : b419.2.all (fun w => decide (numericShortKey w = b419.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline419 : (mixedCheck b419 || distinguishes numericPairs b419) = true := by
  rw [show mixedCheck b419 = true from (numericMixedCheck_eq b419).symm.trans (by decide +kernel : numericMixedCheck b419 = true), Bool.true_or]

private theorem pass419 : (mixedCheck b419 || distinguishes numericPairs b419 || distinguishes (singletonReturnSignature [32]) b419) = true := by
  rw [baseline419, Bool.true_or]

def b420 : Bucket := ([1091, 293, 553], [[8, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs420 : b420.2.all (fun w => decide (numericShortKey w = b420.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline420 : (mixedCheck b420 || distinguishes numericPairs b420) = true := by
  rw [show mixedCheck b420 = true from (numericMixedCheck_eq b420).symm.trans (by decide +kernel : numericMixedCheck b420 = true), Bool.true_or]

private theorem pass420 : (mixedCheck b420 || distinguishes numericPairs b420 || distinguishes (singletonReturnSignature [32]) b420) = true := by
  rw [baseline420, Bool.true_or]

def b421 : Bucket := ([1092, 309, 613], [[9, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs421 : b421.2.all (fun w => decide (numericShortKey w = b421.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline421 : (mixedCheck b421 || distinguishes numericPairs b421) = true := by
  rw [show mixedCheck b421 = true from (numericMixedCheck_eq b421).symm.trans (by decide +kernel : numericMixedCheck b421 = true), Bool.true_or]

private theorem pass421 : (mixedCheck b421 || distinguishes numericPairs b421 || distinguishes (singletonReturnSignature [32]) b421) = true := by
  rw [baseline421, Bool.true_or]

def b422 : Bucket := ([1100, 265, 550], [[4, 4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs422 : b422.2.all (fun w => decide (numericShortKey w = b422.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline422 : (mixedCheck b422 || distinguishes numericPairs b422) = true := by
  rw [show mixedCheck b422 = true from (numericMixedCheck_eq b422).symm.trans (by decide +kernel : numericMixedCheck b422 = true), Bool.true_or]

private theorem pass422 : (mixedCheck b422 || distinguishes numericPairs b422 || distinguishes (singletonReturnSignature [32]) b422) = true := by
  rw [baseline422, Bool.true_or]

def b423 : Bucket := ([1102, 259, 520], [[4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2]])

private theorem hs423 : b423.2.all (fun w => decide (numericShortKey w = b423.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline423 : (mixedCheck b423 || distinguishes numericPairs b423) = true := by
  rw [show mixedCheck b423 = true from (numericMixedCheck_eq b423).symm.trans (by decide +kernel : numericMixedCheck b423 = true), Bool.true_or]

private theorem pass423 : (mixedCheck b423 || distinguishes numericPairs b423 || distinguishes (singletonReturnSignature [32]) b423) = true := by
  rw [baseline423, Bool.true_or]

def b424 : Bucket := ([1105, 294, 571], [[4, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs424 : b424.2.all (fun w => decide (numericShortKey w = b424.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline424 : (mixedCheck b424 || distinguishes numericPairs b424) = true := by
  rw [show mixedCheck b424 = true from (numericMixedCheck_eq b424).symm.trans (by decide +kernel : numericMixedCheck b424 = true), Bool.true_or]

private theorem pass424 : (mixedCheck b424 || distinguishes numericPairs b424 || distinguishes (singletonReturnSignature [32]) b424) = true := by
  rw [baseline424, Bool.true_or]

def b425 : Bucket := ([1105, 352, 715], [[12, 12, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs425 : b425.2.all (fun w => decide (numericShortKey w = b425.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline425 : (mixedCheck b425 || distinguishes numericPairs b425) = true := by
  rw [show mixedCheck b425 = true from (numericMixedCheck_eq b425).symm.trans (by decide +kernel : numericMixedCheck b425 = true), Bool.true_or]

private theorem pass425 : (mixedCheck b425 || distinguishes numericPairs b425 || distinguishes (singletonReturnSignature [32]) b425) = true := by
  rw [baseline425, Bool.true_or]

def b426 : Bucket := ([1106, 342, 726], [[13, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [13, 13, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs426 : b426.2.all (fun w => decide (numericShortKey w = b426.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline426 : (mixedCheck b426 || distinguishes numericPairs b426) = true := by
  rw [show mixedCheck b426 = true from (numericMixedCheck_eq b426).symm.trans (by decide +kernel : numericMixedCheck b426 = true), Bool.true_or]

private theorem pass426 : (mixedCheck b426 || distinguishes numericPairs b426 || distinguishes (singletonReturnSignature [32]) b426) = true := by
  rw [baseline426, Bool.true_or]

def b427 : Bucket := ([1108, 285, 516], [[5, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs427 : b427.2.all (fun w => decide (numericShortKey w = b427.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline427 : (mixedCheck b427 || distinguishes numericPairs b427) = true := by
  rw [show mixedCheck b427 = true from (numericMixedCheck_eq b427).symm.trans (by decide +kernel : numericMixedCheck b427 = true), Bool.true_or]

private theorem pass427 : (mixedCheck b427 || distinguishes numericPairs b427 || distinguishes (singletonReturnSignature [32]) b427) = true := by
  rw [baseline427, Bool.true_or]

def b428 : Bucket := ([1109, 304, 572], [[4, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs428 : b428.2.all (fun w => decide (numericShortKey w = b428.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline428 : (mixedCheck b428 || distinguishes numericPairs b428) = true := by
  rw [show mixedCheck b428 = true from (numericMixedCheck_eq b428).symm.trans (by decide +kernel : numericMixedCheck b428 = true), Bool.true_or]

private theorem pass428 : (mixedCheck b428 || distinguishes numericPairs b428 || distinguishes (singletonReturnSignature [32]) b428) = true := by
  rw [baseline428, Bool.true_or]

def b429 : Bucket := ([1111, 317, 756], [[8, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs429 : b429.2.all (fun w => decide (numericShortKey w = b429.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline429 : (mixedCheck b429 || distinguishes numericPairs b429) = true := by
  rw [show mixedCheck b429 = true from (numericMixedCheck_eq b429).symm.trans (by decide +kernel : numericMixedCheck b429 = true), Bool.true_or]

private theorem pass429 : (mixedCheck b429 || distinguishes numericPairs b429 || distinguishes (singletonReturnSignature [32]) b429) = true := by
  rw [baseline429, Bool.true_or]

def b430 : Bucket := ([1114, 316, 550], [[7, 7, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs430 : b430.2.all (fun w => decide (numericShortKey w = b430.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline430 : (mixedCheck b430 || distinguishes numericPairs b430) = true := by
  rw [show mixedCheck b430 = true from (numericMixedCheck_eq b430).symm.trans (by decide +kernel : numericMixedCheck b430 = true), Bool.true_or]

private theorem pass430 : (mixedCheck b430 || distinguishes numericPairs b430 || distinguishes (singletonReturnSignature [32]) b430) = true := by
  rw [baseline430, Bool.true_or]

def b431 : Bucket := ([1114, 354, 722], [[13, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs431 : b431.2.all (fun w => decide (numericShortKey w = b431.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline431 : (mixedCheck b431 || distinguishes numericPairs b431) = true := by
  rw [show mixedCheck b431 = true from (numericMixedCheck_eq b431).symm.trans (by decide +kernel : numericMixedCheck b431 = true), Bool.true_or]

private theorem pass431 : (mixedCheck b431 || distinguishes numericPairs b431 || distinguishes (singletonReturnSignature [32]) b431) = true := by
  rw [baseline431, Bool.true_or]

def b432 : Bucket := ([1115, 312, 580], [[4, 4, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs432 : b432.2.all (fun w => decide (numericShortKey w = b432.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline432 : (mixedCheck b432 || distinguishes numericPairs b432) = true := by
  rw [show mixedCheck b432 = true from (numericMixedCheck_eq b432).symm.trans (by decide +kernel : numericMixedCheck b432 = true), Bool.true_or]

private theorem pass432 : (mixedCheck b432 || distinguishes numericPairs b432 || distinguishes (singletonReturnSignature [32]) b432) = true := by
  rw [baseline432, Bool.true_or]

def b433 : Bucket := ([1116, 305, 553], [[7, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs433 : b433.2.all (fun w => decide (numericShortKey w = b433.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline433 : (mixedCheck b433 || distinguishes numericPairs b433) = true := by
  rw [show mixedCheck b433 = true from (numericMixedCheck_eq b433).symm.trans (by decide +kernel : numericMixedCheck b433 = true), Bool.true_or]

private theorem pass433 : (mixedCheck b433 || distinguishes numericPairs b433 || distinguishes (singletonReturnSignature [32]) b433) = true := by
  rw [baseline433, Bool.true_or]

def b434 : Bucket := ([1116, 322, 756], [[8, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs434 : b434.2.all (fun w => decide (numericShortKey w = b434.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline434 : (mixedCheck b434 || distinguishes numericPairs b434) = true := by
  rw [show mixedCheck b434 = true from (numericMixedCheck_eq b434).symm.trans (by decide +kernel : numericMixedCheck b434 = true), Bool.true_or]

private theorem pass434 : (mixedCheck b434 || distinguishes numericPairs b434 || distinguishes (singletonReturnSignature [32]) b434) = true := by
  rw [baseline434, Bool.true_or]

def b435 : Bucket := ([1117, 359, 720], [[11, 10, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs435 : b435.2.all (fun w => decide (numericShortKey w = b435.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline435 : (mixedCheck b435 || distinguishes numericPairs b435) = true := by
  rw [show mixedCheck b435 = true from (numericMixedCheck_eq b435).symm.trans (by decide +kernel : numericMixedCheck b435 = true), Bool.true_or]

private theorem pass435 : (mixedCheck b435 || distinguishes numericPairs b435 || distinguishes (singletonReturnSignature [32]) b435) = true := by
  rw [baseline435, Bool.true_or]

def b436 : Bucket := ([1120, 274, 574], [[5, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs436 : b436.2.all (fun w => decide (numericShortKey w = b436.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline436 : (mixedCheck b436 || distinguishes numericPairs b436) = true := by
  rw [show mixedCheck b436 = true from (numericMixedCheck_eq b436).symm.trans (by decide +kernel : numericMixedCheck b436 = true), Bool.true_or]

private theorem pass436 : (mixedCheck b436 || distinguishes numericPairs b436 || distinguishes (singletonReturnSignature [32]) b436) = true := by
  rw [baseline436, Bool.true_or]

def b437 : Bucket := ([1120, 288, 559], [[4, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs437 : b437.2.all (fun w => decide (numericShortKey w = b437.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline437 : (mixedCheck b437 || distinguishes numericPairs b437) = true := by
  rw [show mixedCheck b437 = true from (numericMixedCheck_eq b437).symm.trans (by decide +kernel : numericMixedCheck b437 = true), Bool.true_or]

private theorem pass437 : (mixedCheck b437 || distinguishes numericPairs b437 || distinguishes (singletonReturnSignature [32]) b437) = true := by
  rw [baseline437, Bool.true_or]

def b438 : Bucket := ([1120, 322, 592], [[11, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs438 : b438.2.all (fun w => decide (numericShortKey w = b438.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline438 : (mixedCheck b438 || distinguishes numericPairs b438) = true := by
  rw [show mixedCheck b438 = true from (numericMixedCheck_eq b438).symm.trans (by decide +kernel : numericMixedCheck b438 = true), Bool.true_or]

private theorem pass438 : (mixedCheck b438 || distinguishes numericPairs b438 || distinguishes (singletonReturnSignature [32]) b438) = true := by
  rw [baseline438, Bool.true_or]

def b439 : Bucket := ([1123, 345, 740], [[12, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs439 : b439.2.all (fun w => decide (numericShortKey w = b439.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline439 : (mixedCheck b439 || distinguishes numericPairs b439) = true := by
  rw [show mixedCheck b439 = true from (numericMixedCheck_eq b439).symm.trans (by decide +kernel : numericMixedCheck b439 = true), Bool.true_or]

private theorem pass439 : (mixedCheck b439 || distinguishes numericPairs b439 || distinguishes (singletonReturnSignature [32]) b439) = true := by
  rw [baseline439, Bool.true_or]

def b440 : Bucket := ([1127, 313, 566], [[6, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs440 : b440.2.all (fun w => decide (numericShortKey w = b440.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline440 : (mixedCheck b440 || distinguishes numericPairs b440) = true := by
  rw [show mixedCheck b440 = true from (numericMixedCheck_eq b440).symm.trans (by decide +kernel : numericMixedCheck b440 = true), Bool.true_or]

private theorem pass440 : (mixedCheck b440 || distinguishes numericPairs b440 || distinguishes (singletonReturnSignature [32]) b440) = true := by
  rw [baseline440, Bool.true_or]

def b441 : Bucket := ([1128, 276, 548], [[4, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2]])

private theorem hs441 : b441.2.all (fun w => decide (numericShortKey w = b441.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline441 : (mixedCheck b441 || distinguishes numericPairs b441) = true := by
  rw [show mixedCheck b441 = true from (numericMixedCheck_eq b441).symm.trans (by decide +kernel : numericMixedCheck b441 = true), Bool.true_or]

private theorem pass441 : (mixedCheck b441 || distinguishes numericPairs b441 || distinguishes (singletonReturnSignature [32]) b441) = true := by
  rw [baseline441, Bool.true_or]

def b442 : Bucket := ([1129, 285, 537], [[5, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs442 : b442.2.all (fun w => decide (numericShortKey w = b442.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline442 : (mixedCheck b442 || distinguishes numericPairs b442) = true := by
  rw [show mixedCheck b442 = true from (numericMixedCheck_eq b442).symm.trans (by decide +kernel : numericMixedCheck b442 = true), Bool.true_or]

private theorem pass442 : (mixedCheck b442 || distinguishes numericPairs b442 || distinguishes (singletonReturnSignature [32]) b442) = true := by
  rw [baseline442, Bool.true_or]

def b443 : Bucket := ([1131, 283, 550], [[5, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs443 : b443.2.all (fun w => decide (numericShortKey w = b443.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline443 : (mixedCheck b443 || distinguishes numericPairs b443) = true := by
  rw [show mixedCheck b443 = true from (numericMixedCheck_eq b443).symm.trans (by decide +kernel : numericMixedCheck b443 = true), Bool.true_or]

private theorem pass443 : (mixedCheck b443 || distinguishes numericPairs b443 || distinguishes (singletonReturnSignature [32]) b443) = true := by
  rw [baseline443, Bool.true_or]

def b444 : Bucket := ([1131, 303, 570], [[6, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs444 : b444.2.all (fun w => decide (numericShortKey w = b444.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline444 : (mixedCheck b444 || distinguishes numericPairs b444) = true := by
  rw [show mixedCheck b444 = true from (numericMixedCheck_eq b444).symm.trans (by decide +kernel : numericMixedCheck b444 = true), Bool.true_or]

private theorem pass444 : (mixedCheck b444 || distinguishes numericPairs b444 || distinguishes (singletonReturnSignature [32]) b444) = true := by
  rw [baseline444, Bool.true_or]

def b445 : Bucket := ([1131, 333, 760], [[10, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs445 : b445.2.all (fun w => decide (numericShortKey w = b445.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline445 : (mixedCheck b445 || distinguishes numericPairs b445) = true := by
  rw [show mixedCheck b445 = true from (numericMixedCheck_eq b445).symm.trans (by decide +kernel : numericMixedCheck b445 = true), Bool.true_or]

private theorem pass445 : (mixedCheck b445 || distinguishes numericPairs b445 || distinguishes (singletonReturnSignature [32]) b445) = true := by
  rw [baseline445, Bool.true_or]

def b446 : Bucket := ([1132, 353, 741], [[11, 7, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs446 : b446.2.all (fun w => decide (numericShortKey w = b446.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline446 : (mixedCheck b446 || distinguishes numericPairs b446) = true := by
  rw [show mixedCheck b446 = true from (numericMixedCheck_eq b446).symm.trans (by decide +kernel : numericMixedCheck b446 = true), Bool.true_or]

private theorem pass446 : (mixedCheck b446 || distinguishes numericPairs b446 || distinguishes (singletonReturnSignature [32]) b446) = true := by
  rw [baseline446, Bool.true_or]

def b447 : Bucket := ([1133, 281, 578], [[4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs447 : b447.2.all (fun w => decide (numericShortKey w = b447.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline447 : (mixedCheck b447 || distinguishes numericPairs b447) = true := by
  rw [show mixedCheck b447 = true from (numericMixedCheck_eq b447).symm.trans (by decide +kernel : numericMixedCheck b447 = true), Bool.true_or]

private theorem pass447 : (mixedCheck b447 || distinguishes numericPairs b447 || distinguishes (singletonReturnSignature [32]) b447) = true := by
  rw [baseline447, Bool.true_or]

def b448 : Bucket := ([1133, 287, 539], [[5, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs448 : b448.2.all (fun w => decide (numericShortKey w = b448.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline448 : (mixedCheck b448 || distinguishes numericPairs b448) = true := by
  rw [show mixedCheck b448 = true from (numericMixedCheck_eq b448).symm.trans (by decide +kernel : numericMixedCheck b448 = true), Bool.true_or]

private theorem pass448 : (mixedCheck b448 || distinguishes numericPairs b448 || distinguishes (singletonReturnSignature [32]) b448) = true := by
  rw [baseline448, Bool.true_or]

def b449 : Bucket := ([1134, 292, 574], [[7, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs449 : b449.2.all (fun w => decide (numericShortKey w = b449.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline449 : (mixedCheck b449 || distinguishes numericPairs b449) = true := by
  rw [show mixedCheck b449 = true from (numericMixedCheck_eq b449).symm.trans (by decide +kernel : numericMixedCheck b449 = true), Bool.true_or]

private theorem pass449 : (mixedCheck b449 || distinguishes numericPairs b449 || distinguishes (singletonReturnSignature [32]) b449) = true := by
  rw [baseline449, Bool.true_or]

def b450 : Bucket := ([1137, 273, 553], [[4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 1, 1]])

private theorem hs450 : b450.2.all (fun w => decide (numericShortKey w = b450.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline450 : (mixedCheck b450 || distinguishes numericPairs b450) = true := by
  rw [show mixedCheck b450 = true from (numericMixedCheck_eq b450).symm.trans (by decide +kernel : numericMixedCheck b450 = true), Bool.true_or]

private theorem pass450 : (mixedCheck b450 || distinguishes numericPairs b450 || distinguishes (singletonReturnSignature [32]) b450) = true := by
  rw [baseline450, Bool.true_or]

def b451 : Bucket := ([1143, 291, 583], [[4, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs451 : b451.2.all (fun w => decide (numericShortKey w = b451.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline451 : (mixedCheck b451 || distinguishes numericPairs b451) = true := by
  rw [show mixedCheck b451 = true from (numericMixedCheck_eq b451).symm.trans (by decide +kernel : numericMixedCheck b451 = true), Bool.true_or]

private theorem pass451 : (mixedCheck b451 || distinguishes numericPairs b451 || distinguishes (singletonReturnSignature [32]) b451) = true := by
  rw [baseline451, Bool.true_or]

def b452 : Bucket := ([1144, 329, 777], [[9, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs452 : b452.2.all (fun w => decide (numericShortKey w = b452.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline452 : (mixedCheck b452 || distinguishes numericPairs b452) = true := by
  rw [show mixedCheck b452 = true from (numericMixedCheck_eq b452).symm.trans (by decide +kernel : numericMixedCheck b452 = true), Bool.true_or]

private theorem pass452 : (mixedCheck b452 || distinguishes numericPairs b452 || distinguishes (singletonReturnSignature [32]) b452) = true := by
  rw [baseline452, Bool.true_or]

def b453 : Bucket := ([1145, 293, 589], [[8, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs453 : b453.2.all (fun w => decide (numericShortKey w = b453.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline453 : (mixedCheck b453 || distinguishes numericPairs b453) = true := by
  rw [show mixedCheck b453 = true from (numericMixedCheck_eq b453).symm.trans (by decide +kernel : numericMixedCheck b453 = true), Bool.true_or]

private theorem pass453 : (mixedCheck b453 || distinguishes numericPairs b453 || distinguishes (singletonReturnSignature [32]) b453) = true := by
  rw [baseline453, Bool.true_or]

def b454 : Bucket := ([1146, 294, 566], [[5, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs454 : b454.2.all (fun w => decide (numericShortKey w = b454.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline454 : (mixedCheck b454 || distinguishes numericPairs b454) = true := by
  rw [show mixedCheck b454 = true from (numericMixedCheck_eq b454).symm.trans (by decide +kernel : numericMixedCheck b454 = true), Bool.true_or]

private theorem pass454 : (mixedCheck b454 || distinguishes numericPairs b454 || distinguishes (singletonReturnSignature [32]) b454) = true := by
  rw [baseline454, Bool.true_or]

def b455 : Bucket := ([1146, 360, 748], [[11, 9, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs455 : b455.2.all (fun w => decide (numericShortKey w = b455.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline455 : (mixedCheck b455 || distinguishes numericPairs b455) = true := by
  rw [show mixedCheck b455 = true from (numericMixedCheck_eq b455).symm.trans (by decide +kernel : numericMixedCheck b455 = true), Bool.true_or]

private theorem pass455 : (mixedCheck b455 || distinguishes numericPairs b455 || distinguishes (singletonReturnSignature [32]) b455) = true := by
  rw [baseline455, Bool.true_or]

def b456 : Bucket := ([1148, 330, 590], [[6, 6, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs456 : b456.2.all (fun w => decide (numericShortKey w = b456.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline456 : (mixedCheck b456 || distinguishes numericPairs b456) = true := by
  rw [show mixedCheck b456 = true from (numericMixedCheck_eq b456).symm.trans (by decide +kernel : numericMixedCheck b456 = true), Bool.true_or]

private theorem pass456 : (mixedCheck b456 || distinguishes numericPairs b456 || distinguishes (singletonReturnSignature [32]) b456) = true := by
  rw [baseline456, Bool.true_or]

def b457 : Bucket := ([1151, 277, 560], [[4, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 1]])

private theorem hs457 : b457.2.all (fun w => decide (numericShortKey w = b457.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline457 : (mixedCheck b457 || distinguishes numericPairs b457) = true := by
  rw [show mixedCheck b457 = true from (numericMixedCheck_eq b457).symm.trans (by decide +kernel : numericMixedCheck b457 = true), Bool.true_or]

private theorem pass457 : (mixedCheck b457 || distinguishes numericPairs b457 || distinguishes (singletonReturnSignature [32]) b457) = true := by
  rw [baseline457, Bool.true_or]

def b458 : Bucket := ([1152, 268, 552], [[4, 4, 4, 4, 4, 4, 4, 4, 3, 1, 1]])

private theorem hs458 : b458.2.all (fun w => decide (numericShortKey w = b458.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline458 : (mixedCheck b458 || distinguishes numericPairs b458) = true := by
  rw [show mixedCheck b458 = true from (numericMixedCheck_eq b458).symm.trans (by decide +kernel : numericMixedCheck b458 = true), Bool.true_or]

private theorem pass458 : (mixedCheck b458 || distinguishes numericPairs b458 || distinguishes (singletonReturnSignature [32]) b458) = true := by
  rw [baseline458, Bool.true_or]

def b459 : Bucket := ([1152, 358, 756], [[11, 8, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs459 : b459.2.all (fun w => decide (numericShortKey w = b459.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline459 : (mixedCheck b459 || distinguishes numericPairs b459) = true := by
  rw [show mixedCheck b459 = true from (numericMixedCheck_eq b459).symm.trans (by decide +kernel : numericMixedCheck b459 = true), Bool.true_or]

private theorem pass459 : (mixedCheck b459 || distinguishes numericPairs b459 || distinguishes (singletonReturnSignature [32]) b459) = true := by
  rw [baseline459, Bool.true_or]

def b460 : Bucket := ([1153, 355, 760], [[12, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs460 : b460.2.all (fun w => decide (numericShortKey w = b460.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline460 : (mixedCheck b460 || distinguishes numericPairs b460) = true := by
  rw [show mixedCheck b460 = true from (numericMixedCheck_eq b460).symm.trans (by decide +kernel : numericMixedCheck b460 = true), Bool.true_or]

private theorem pass460 : (mixedCheck b460 || distinguishes numericPairs b460 || distinguishes (singletonReturnSignature [32]) b460) = true := by
  rw [baseline460, Bool.true_or]

def b461 : Bucket := ([1154, 324, 792], [[8, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs461 : b461.2.all (fun w => decide (numericShortKey w = b461.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline461 : (mixedCheck b461 || distinguishes numericPairs b461) = true := by
  rw [show mixedCheck b461 = true from (numericMixedCheck_eq b461).symm.trans (by decide +kernel : numericMixedCheck b461 = true), Bool.true_or]

private theorem pass461 : (mixedCheck b461 || distinguishes numericPairs b461 || distinguishes (singletonReturnSignature [32]) b461) = true := by
  rw [baseline461, Bool.true_or]

def b462 : Bucket := ([1155, 267, 555], [[4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3]])

private theorem hs462 : b462.2.all (fun w => decide (numericShortKey w = b462.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline462 : (mixedCheck b462 || distinguishes numericPairs b462) = true := by
  rw [show mixedCheck b462 = true from (numericMixedCheck_eq b462).symm.trans (by decide +kernel : numericMixedCheck b462 = true), Bool.true_or]

private theorem pass462 : (mixedCheck b462 || distinguishes numericPairs b462 || distinguishes (singletonReturnSignature [32]) b462) = true := by
  rw [baseline462, Bool.true_or]

def b463 : Bucket := ([1155, 288, 595], [[5, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs463 : b463.2.all (fun w => decide (numericShortKey w = b463.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline463 : (mixedCheck b463 || distinguishes numericPairs b463) = true := by
  rw [show mixedCheck b463 = true from (numericMixedCheck_eq b463).symm.trans (by decide +kernel : numericMixedCheck b463 = true), Bool.true_or]

private theorem pass463 : (mixedCheck b463 || distinguishes numericPairs b463 || distinguishes (singletonReturnSignature [32]) b463) = true := by
  rw [baseline463, Bool.true_or]

def b464 : Bucket := ([1155, 361, 756], [[14, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs464 : b464.2.all (fun w => decide (numericShortKey w = b464.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline464 : (mixedCheck b464 || distinguishes numericPairs b464) = true := by
  rw [show mixedCheck b464 = true from (numericMixedCheck_eq b464).symm.trans (by decide +kernel : numericMixedCheck b464 = true), Bool.true_or]

private theorem pass464 : (mixedCheck b464 || distinguishes numericPairs b464 || distinguishes (singletonReturnSignature [32]) b464) = true := by
  rw [baseline464, Bool.true_or]

def b465 : Bucket := ([1157, 327, 792], [[8, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs465 : b465.2.all (fun w => decide (numericShortKey w = b465.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline465 : (mixedCheck b465 || distinguishes numericPairs b465) = true := by
  rw [show mixedCheck b465 = true from (numericMixedCheck_eq b465).symm.trans (by decide +kernel : numericMixedCheck b465 = true), Bool.true_or]

private theorem pass465 : (mixedCheck b465 || distinguishes numericPairs b465 || distinguishes (singletonReturnSignature [32]) b465) = true := by
  rw [baseline465, Bool.true_or]

def b466 : Bucket := ([1159, 341, 780], [[12, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs466 : b466.2.all (fun w => decide (numericShortKey w = b466.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline466 : (mixedCheck b466 || distinguishes numericPairs b466) = true := by
  rw [show mixedCheck b466 = true from (numericMixedCheck_eq b466).symm.trans (by decide +kernel : numericMixedCheck b466 = true), Bool.true_or]

private theorem pass466 : (mixedCheck b466 || distinguishes numericPairs b466 || distinguishes (singletonReturnSignature [32]) b466) = true := by
  rw [baseline466, Bool.true_or]

def b467 : Bucket := ([1161, 269, 581], [[5, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs467 : b467.2.all (fun w => decide (numericShortKey w = b467.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline467 : (mixedCheck b467 || distinguishes numericPairs b467) = true := by
  rw [show mixedCheck b467 = true from (numericMixedCheck_eq b467).symm.trans (by decide +kernel : numericMixedCheck b467 = true), Bool.true_or]

private theorem pass467 : (mixedCheck b467 || distinguishes numericPairs b467 || distinguishes (singletonReturnSignature [32]) b467) = true := by
  rw [baseline467, Bool.true_or]

def b468 : Bucket := ([1162, 326, 798], [[9, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs468 : b468.2.all (fun w => decide (numericShortKey w = b468.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline468 : (mixedCheck b468 || distinguishes numericPairs b468) = true := by
  rw [show mixedCheck b468 = true from (numericMixedCheck_eq b468).symm.trans (by decide +kernel : numericMixedCheck b468 = true), Bool.true_or]

private theorem pass468 : (mixedCheck b468 || distinguishes numericPairs b468 || distinguishes (singletonReturnSignature [32]) b468) = true := by
  rw [baseline468, Bool.true_or]

def b469 : Bucket := ([1162, 354, 770], [[13, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs469 : b469.2.all (fun w => decide (numericShortKey w = b469.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline469 : (mixedCheck b469 || distinguishes numericPairs b469) = true := by
  rw [show mixedCheck b469 = true from (numericMixedCheck_eq b469).symm.trans (by decide +kernel : numericMixedCheck b469 = true), Bool.true_or]

private theorem pass469 : (mixedCheck b469 || distinguishes numericPairs b469 || distinguishes (singletonReturnSignature [32]) b469) = true := by
  rw [baseline469, Bool.true_or]

def b470 : Bucket := ([1164, 306, 575], [[4, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs470 : b470.2.all (fun w => decide (numericShortKey w = b470.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline470 : (mixedCheck b470 || distinguishes numericPairs b470) = true := by
  rw [show mixedCheck b470 = true from (numericMixedCheck_eq b470).symm.trans (by decide +kernel : numericMixedCheck b470 = true), Bool.true_or]

private theorem pass470 : (mixedCheck b470 || distinguishes numericPairs b470 || distinguishes (singletonReturnSignature [32]) b470) = true := by
  rw [baseline470, Bool.true_or]

def b471 : Bucket := ([1165, 290, 567], [[6, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs471 : b471.2.all (fun w => decide (numericShortKey w = b471.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline471 : (mixedCheck b471 || distinguishes numericPairs b471) = true := by
  rw [show mixedCheck b471 = true from (numericMixedCheck_eq b471).symm.trans (by decide +kernel : numericMixedCheck b471 = true), Bool.true_or]

private theorem pass471 : (mixedCheck b471 || distinguishes numericPairs b471 || distinguishes (singletonReturnSignature [32]) b471) = true := by
  rw [baseline471, Bool.true_or]

def b472 : Bucket := ([1166, 276, 572], [[4, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs472 : b472.2.all (fun w => decide (numericShortKey w = b472.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline472 : (mixedCheck b472 || distinguishes numericPairs b472) = true := by
  rw [show mixedCheck b472 = true from (numericMixedCheck_eq b472).symm.trans (by decide +kernel : numericMixedCheck b472 = true), Bool.true_or]

private theorem pass472 : (mixedCheck b472 || distinguishes numericPairs b472 || distinguishes (singletonReturnSignature [32]) b472) = true := by
  rw [baseline472, Bool.true_or]

def b473 : Bucket := ([1166, 284, 586], [[5, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs473 : b473.2.all (fun w => decide (numericShortKey w = b473.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline473 : (mixedCheck b473 || distinguishes numericPairs b473) = true := by
  rw [show mixedCheck b473 = true from (numericMixedCheck_eq b473).symm.trans (by decide +kernel : numericMixedCheck b473 = true), Bool.true_or]

private theorem pass473 : (mixedCheck b473 || distinguishes numericPairs b473 || distinguishes (singletonReturnSignature [32]) b473) = true := by
  rw [baseline473, Bool.true_or]

def b474 : Bucket := ([1168, 360, 770], [[12, 11, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs474 : b474.2.all (fun w => decide (numericShortKey w = b474.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline474 : (mixedCheck b474 || distinguishes numericPairs b474) = true := by
  rw [show mixedCheck b474 = true from (numericMixedCheck_eq b474).symm.trans (by decide +kernel : numericMixedCheck b474 = true), Bool.true_or]

private theorem pass474 : (mixedCheck b474 || distinguishes numericPairs b474 || distinguishes (singletonReturnSignature [32]) b474) = true := by
  rw [baseline474, Bool.true_or]

def b475 : Bucket := ([1172, 276, 587], [[4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs475 : b475.2.all (fun w => decide (numericShortKey w = b475.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline475 : (mixedCheck b475 || distinguishes numericPairs b475) = true := by
  rw [show mixedCheck b475 = true from (numericMixedCheck_eq b475).symm.trans (by decide +kernel : numericMixedCheck b475 = true), Bool.true_or]

private theorem pass475 : (mixedCheck b475 || distinguishes numericPairs b475 || distinguishes (singletonReturnSignature [32]) b475) = true := by
  rw [baseline475, Bool.true_or]

def b476 : Bucket := ([1172, 316, 608], [[6, 6, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs476 : b476.2.all (fun w => decide (numericShortKey w = b476.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline476 : (mixedCheck b476 || distinguishes numericPairs b476) = true := by
  rw [show mixedCheck b476 = true from (numericMixedCheck_eq b476).symm.trans (by decide +kernel : numericMixedCheck b476 = true), Bool.true_or]

private theorem pass476 : (mixedCheck b476 || distinguishes numericPairs b476 || distinguishes (singletonReturnSignature [32]) b476) = true := by
  rw [baseline476, Bool.true_or]

def b477 : Bucket := ([1176, 328, 810], [[8, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs477 : b477.2.all (fun w => decide (numericShortKey w = b477.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline477 : (mixedCheck b477 || distinguishes numericPairs b477) = true := by
  rw [show mixedCheck b477 = true from (numericMixedCheck_eq b477).symm.trans (by decide +kernel : numericMixedCheck b477 = true), Bool.true_or]

private theorem pass477 : (mixedCheck b477 || distinguishes numericPairs b477 || distinguishes (singletonReturnSignature [32]) b477) = true := by
  rw [baseline477, Bool.true_or]

def b478 : Bucket := ([1177, 271, 595], [[6, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs478 : b478.2.all (fun w => decide (numericShortKey w = b478.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline478 : (mixedCheck b478 || distinguishes numericPairs b478) = true := by
  rw [show mixedCheck b478 = true from (numericMixedCheck_eq b478).symm.trans (by decide +kernel : numericMixedCheck b478 = true), Bool.true_or]

private theorem pass478 : (mixedCheck b478 || distinguishes numericPairs b478 || distinguishes (singletonReturnSignature [32]) b478) = true := by
  rw [baseline478, Bool.true_or]

def b479 : Bucket := ([1177, 289, 603], [[4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs479 : b479.2.all (fun w => decide (numericShortKey w = b479.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline479 : (mixedCheck b479 || distinguishes numericPairs b479) = true := by
  rw [show mixedCheck b479 = true from (numericMixedCheck_eq b479).symm.trans (by decide +kernel : numericMixedCheck b479 = true), Bool.true_or]

private theorem pass479 : (mixedCheck b479 || distinguishes numericPairs b479 || distinguishes (singletonReturnSignature [32]) b479) = true := by
  rw [baseline479, Bool.true_or]

def b480 : Bucket := ([1177, 329, 810], [[8, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs480 : b480.2.all (fun w => decide (numericShortKey w = b480.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline480 : (mixedCheck b480 || distinguishes numericPairs b480) = true := by
  rw [show mixedCheck b480 = true from (numericMixedCheck_eq b480).symm.trans (by decide +kernel : numericMixedCheck b480 = true), Bool.true_or]

private theorem pass480 : (mixedCheck b480 || distinguishes numericPairs b480 || distinguishes (singletonReturnSignature [32]) b480) = true := by
  rw [baseline480, Bool.true_or]

def b481 : Bucket := ([1180, 262, 550], [[5, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2]])

private theorem hs481 : b481.2.all (fun w => decide (numericShortKey w = b481.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline481 : (mixedCheck b481 || distinguishes numericPairs b481) = true := by
  rw [show mixedCheck b481 = true from (numericMixedCheck_eq b481).symm.trans (by decide +kernel : numericMixedCheck b481 = true), Bool.true_or]

private theorem pass481 : (mixedCheck b481 || distinguishes numericPairs b481 || distinguishes (singletonReturnSignature [32]) b481) = true := by
  rw [baseline481, Bool.true_or]

def b482 : Bucket := ([1180, 306, 616], [[7, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs482 : b482.2.all (fun w => decide (numericShortKey w = b482.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline482 : (mixedCheck b482 || distinguishes numericPairs b482) = true := by
  rw [show mixedCheck b482 = true from (numericMixedCheck_eq b482).symm.trans (by decide +kernel : numericMixedCheck b482 = true), Bool.true_or]

private theorem pass482 : (mixedCheck b482 || distinguishes numericPairs b482 || distinguishes (singletonReturnSignature [32]) b482) = true := by
  rw [baseline482, Bool.true_or]

def b483 : Bucket := ([1180, 334, 628], [[12, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs483 : b483.2.all (fun w => decide (numericShortKey w = b483.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline483 : (mixedCheck b483 || distinguishes numericPairs b483) = true := by
  rw [show mixedCheck b483 = true from (numericMixedCheck_eq b483).symm.trans (by decide +kernel : numericMixedCheck b483 = true), Bool.true_or]

private theorem pass483 : (mixedCheck b483 || distinguishes numericPairs b483 || distinguishes (singletonReturnSignature [32]) b483) = true := by
  rw [baseline483, Bool.true_or]

def b484 : Bucket := ([1182, 298, 588], [[4, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs484 : b484.2.all (fun w => decide (numericShortKey w = b484.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline484 : (mixedCheck b484 || distinguishes numericPairs b484) = true := by
  rw [show mixedCheck b484 = true from (numericMixedCheck_eq b484).symm.trans (by decide +kernel : numericMixedCheck b484 = true), Bool.true_or]

private theorem pass484 : (mixedCheck b484 || distinguishes numericPairs b484 || distinguishes (singletonReturnSignature [32]) b484) = true := by
  rw [baseline484, Bool.true_or]

def b485 : Bucket := ([1182, 324, 673], [[10, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs485 : b485.2.all (fun w => decide (numericShortKey w = b485.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline485 : (mixedCheck b485 || distinguishes numericPairs b485) = true := by
  rw [show mixedCheck b485 = true from (numericMixedCheck_eq b485).symm.trans (by decide +kernel : numericMixedCheck b485 = true), Bool.true_or]

private theorem pass485 : (mixedCheck b485 || distinguishes numericPairs b485 || distinguishes (singletonReturnSignature [32]) b485) = true := by
  rw [baseline485, Bool.true_or]

def b486 : Bucket := ([1183, 295, 606], [[4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs486 : b486.2.all (fun w => decide (numericShortKey w = b486.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline486 : (mixedCheck b486 || distinguishes numericPairs b486) = true := by
  rw [show mixedCheck b486 = true from (numericMixedCheck_eq b486).symm.trans (by decide +kernel : numericMixedCheck b486 = true), Bool.true_or]

private theorem pass486 : (mixedCheck b486 || distinguishes numericPairs b486 || distinguishes (singletonReturnSignature [32]) b486) = true := by
  rw [baseline486, Bool.true_or]

def b487 : Bucket := ([1183, 325, 620], [[6, 6, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs487 : b487.2.all (fun w => decide (numericShortKey w = b487.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline487 : (mixedCheck b487 || distinguishes numericPairs b487) = true := by
  rw [show mixedCheck b487 = true from (numericMixedCheck_eq b487).symm.trans (by decide +kernel : numericMixedCheck b487 = true), Bool.true_or]

private theorem pass487 : (mixedCheck b487 || distinguishes numericPairs b487 || distinguishes (singletonReturnSignature [32]) b487) = true := by
  rw [baseline487, Bool.true_or]

def b488 : Bucket := ([1184, 354, 792], [[13, 12, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs488 : b488.2.all (fun w => decide (numericShortKey w = b488.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline488 : (mixedCheck b488 || distinguishes numericPairs b488) = true := by
  rw [show mixedCheck b488 = true from (numericMixedCheck_eq b488).symm.trans (by decide +kernel : numericMixedCheck b488 = true), Bool.true_or]

private theorem pass488 : (mixedCheck b488 || distinguishes numericPairs b488 || distinguishes (singletonReturnSignature [32]) b488) = true := by
  rw [baseline488, Bool.true_or]

def b489 : Bucket := ([1186, 304, 586], [[6, 6, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs489 : b489.2.all (fun w => decide (numericShortKey w = b489.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline489 : (mixedCheck b489 || distinguishes numericPairs b489) = true := by
  rw [show mixedCheck b489 = true from (numericMixedCheck_eq b489).symm.trans (by decide +kernel : numericMixedCheck b489 = true), Bool.true_or]

private theorem pass489 : (mixedCheck b489 || distinguishes numericPairs b489 || distinguishes (singletonReturnSignature [32]) b489) = true := by
  rw [baseline489, Bool.true_or]

def b490 : Bucket := ([1186, 338, 810], [[11, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs490 : b490.2.all (fun w => decide (numericShortKey w = b490.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline490 : (mixedCheck b490 || distinguishes numericPairs b490) = true := by
  rw [show mixedCheck b490 = true from (numericMixedCheck_eq b490).symm.trans (by decide +kernel : numericMixedCheck b490 = true), Bool.true_or]

private theorem pass490 : (mixedCheck b490 || distinguishes numericPairs b490 || distinguishes (singletonReturnSignature [32]) b490) = true := by
  rw [baseline490, Bool.true_or]

def b491 : Bucket := ([1186, 366, 782], [[15, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs491 : b491.2.all (fun w => decide (numericShortKey w = b491.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline491 : (mixedCheck b491 || distinguishes numericPairs b491) = true := by
  rw [show mixedCheck b491 = true from (numericMixedCheck_eq b491).symm.trans (by decide +kernel : numericMixedCheck b491 = true), Bool.true_or]

private theorem pass491 : (mixedCheck b491 || distinguishes numericPairs b491 || distinguishes (singletonReturnSignature [32]) b491) = true := by
  rw [baseline491, Bool.true_or]

def b492 : Bucket := ([1187, 333, 816], [[10, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs492 : b492.2.all (fun w => decide (numericShortKey w = b492.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline492 : (mixedCheck b492 || distinguishes numericPairs b492) = true := by
  rw [show mixedCheck b492 = true from (numericMixedCheck_eq b492).symm.trans (by decide +kernel : numericMixedCheck b492 = true), Bool.true_or]

private theorem pass492 : (mixedCheck b492 || distinguishes numericPairs b492 || distinguishes (singletonReturnSignature [32]) b492) = true := by
  rw [baseline492, Bool.true_or]

def b493 : Bucket := ([1188, 285, 613], [[5, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs493 : b493.2.all (fun w => decide (numericShortKey w = b493.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline493 : (mixedCheck b493 || distinguishes numericPairs b493) = true := by
  rw [show mixedCheck b493 = true from (numericMixedCheck_eq b493).symm.trans (by decide +kernel : numericMixedCheck b493 = true), Bool.true_or]

private theorem pass493 : (mixedCheck b493 || distinguishes numericPairs b493 || distinguishes (singletonReturnSignature [32]) b493) = true := by
  rw [baseline493, Bool.true_or]

def b494 : Bucket := ([1190, 292, 604], [[4, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs494 : b494.2.all (fun w => decide (numericShortKey w = b494.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline494 : (mixedCheck b494 || distinguishes numericPairs b494) = true := by
  rw [show mixedCheck b494 = true from (numericMixedCheck_eq b494).symm.trans (by decide +kernel : numericMixedCheck b494 = true), Bool.true_or]

private theorem pass494 : (mixedCheck b494 || distinguishes numericPairs b494 || distinguishes (singletonReturnSignature [32]) b494) = true := by
  rw [baseline494, Bool.true_or]

def b495 : Bucket := ([1191, 361, 792], [[14, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs495 : b495.2.all (fun w => decide (numericShortKey w = b495.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline495 : (mixedCheck b495 || distinguishes numericPairs b495) = true := by
  rw [show mixedCheck b495 = true from (numericMixedCheck_eq b495).symm.trans (by decide +kernel : numericMixedCheck b495 = true), Bool.true_or]

private theorem pass495 : (mixedCheck b495 || distinguishes numericPairs b495 || distinguishes (singletonReturnSignature [32]) b495) = true := by
  rw [baseline495, Bool.true_or]

def b496 : Bucket := ([1192, 286, 610], [[6, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs496 : b496.2.all (fun w => decide (numericShortKey w = b496.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline496 : (mixedCheck b496 || distinguishes numericPairs b496) = true := by
  rw [show mixedCheck b496 = true from (numericMixedCheck_eq b496).symm.trans (by decide +kernel : numericMixedCheck b496 = true), Bool.true_or]

private theorem pass496 : (mixedCheck b496 || distinguishes numericPairs b496 || distinguishes (singletonReturnSignature [32]) b496) = true := by
  rw [baseline496, Bool.true_or]

def b497 : Bucket := ([1193, 345, 810], [[11, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs497 : b497.2.all (fun w => decide (numericShortKey w = b497.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline497 : (mixedCheck b497 || distinguishes numericPairs b497) = true := by
  rw [show mixedCheck b497 = true from (numericMixedCheck_eq b497).symm.trans (by decide +kernel : numericMixedCheck b497 = true), Bool.true_or]

private theorem pass497 : (mixedCheck b497 || distinguishes numericPairs b497 || distinguishes (singletonReturnSignature [32]) b497) = true := by
  rw [baseline497, Bool.true_or]

def b498 : Bucket := ([1194, 304, 592], [[4, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs498 : b498.2.all (fun w => decide (numericShortKey w = b498.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline498 : (mixedCheck b498 || distinguishes numericPairs b498) = true := by
  rw [show mixedCheck b498 = true from (numericMixedCheck_eq b498).symm.trans (by decide +kernel : numericMixedCheck b498 = true), Bool.true_or]

private theorem pass498 : (mixedCheck b498 || distinguishes numericPairs b498 || distinguishes (singletonReturnSignature [32]) b498) = true := by
  rw [baseline498, Bool.true_or]

def b499 : Bucket := ([1195, 285, 625], [[4, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs499 : b499.2.all (fun w => decide (numericShortKey w = b499.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline499 : (mixedCheck b499 || distinguishes numericPairs b499) = true := by
  rw [show mixedCheck b499 = true from (numericMixedCheck_eq b499).symm.trans (by decide +kernel : numericMixedCheck b499 = true), Bool.true_or]

private theorem pass499 : (mixedCheck b499 || distinguishes numericPairs b499 || distinguishes (singletonReturnSignature [32]) b499) = true := by
  rw [baseline499, Bool.true_or]

def b500 : Bucket := ([1200, 294, 616], [[4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs500 : b500.2.all (fun w => decide (numericShortKey w = b500.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline500 : (mixedCheck b500 || distinguishes numericPairs b500) = true := by
  rw [show mixedCheck b500 = true from (numericMixedCheck_eq b500).symm.trans (by decide +kernel : numericMixedCheck b500 = true), Bool.true_or]

private theorem pass500 : (mixedCheck b500 || distinguishes numericPairs b500 || distinguishes (singletonReturnSignature [32]) b500) = true := by
  rw [baseline500, Bool.true_or]

def b501 : Bucket := ([1202, 278, 596], [[4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs501 : b501.2.all (fun w => decide (numericShortKey w = b501.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline501 : (mixedCheck b501 || distinguishes numericPairs b501) = true := by
  rw [show mixedCheck b501 = true from (numericMixedCheck_eq b501).symm.trans (by decide +kernel : numericMixedCheck b501 = true), Bool.true_or]

private theorem pass501 : (mixedCheck b501 || distinguishes numericPairs b501 || distinguishes (singletonReturnSignature [32]) b501) = true := by
  rw [baseline501, Bool.true_or]

def b502 : Bucket := ([1202, 296, 617], [[4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs502 : b502.2.all (fun w => decide (numericShortKey w = b502.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline502 : (mixedCheck b502 || distinguishes numericPairs b502) = true := by
  rw [show mixedCheck b502 = true from (numericMixedCheck_eq b502).symm.trans (by decide +kernel : numericMixedCheck b502 = true), Bool.true_or]

private theorem pass502 : (mixedCheck b502 || distinguishes numericPairs b502 || distinguishes (singletonReturnSignature [32]) b502) = true := by
  rw [baseline502, Bool.true_or]

def b503 : Bucket := ([1205, 308, 574], [[5, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs503 : b503.2.all (fun w => decide (numericShortKey w = b503.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline503 : (mixedCheck b503 || distinguishes numericPairs b503) = true := by
  rw [show mixedCheck b503 = true from (numericMixedCheck_eq b503).symm.trans (by decide +kernel : numericMixedCheck b503 = true), Bool.true_or]

private theorem pass503 : (mixedCheck b503 || distinguishes numericPairs b503 || distinguishes (singletonReturnSignature [32]) b503) = true := by
  rw [baseline503, Bool.true_or]

def b504 : Bucket := ([1206, 283, 587], [[5, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs504 : b504.2.all (fun w => decide (numericShortKey w = b504.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline504 : (mixedCheck b504 || distinguishes numericPairs b504) = true := by
  rw [show mixedCheck b504 = true from (numericMixedCheck_eq b504).symm.trans (by decide +kernel : numericMixedCheck b504 = true), Bool.true_or]

private theorem pass504 : (mixedCheck b504 || distinguishes numericPairs b504 || distinguishes (singletonReturnSignature [32]) b504) = true := by
  rw [baseline504, Bool.true_or]

def b505 : Bucket := ([1207, 336, 833], [[9, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs505 : b505.2.all (fun w => decide (numericShortKey w = b505.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline505 : (mixedCheck b505 || distinguishes numericPairs b505) = true := by
  rw [show mixedCheck b505 = true from (numericMixedCheck_eq b505).symm.trans (by decide +kernel : numericMixedCheck b505 = true), Bool.true_or]

private theorem pass505 : (mixedCheck b505 || distinguishes numericPairs b505 || distinguishes (singletonReturnSignature [32]) b505) = true := by
  rw [baseline505, Bool.true_or]

def b506 : Bucket := ([1207, 369, 800], [[16, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs506 : b506.2.all (fun w => decide (numericShortKey w = b506.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline506 : (mixedCheck b506 || distinguishes numericPairs b506) = true := by
  rw [show mixedCheck b506 = true from (numericMixedCheck_eq b506).symm.trans (by decide +kernel : numericMixedCheck b506 = true), Bool.true_or]

private theorem pass506 : (mixedCheck b506 || distinguishes numericPairs b506 || distinguishes (singletonReturnSignature [32]) b506) = true := by
  rw [baseline506, Bool.true_or]

def b507 : Bucket := ([1208, 294, 596], [[4, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs507 : b507.2.all (fun w => decide (numericShortKey w = b507.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline507 : (mixedCheck b507 || distinguishes numericPairs b507) = true := by
  rw [show mixedCheck b507 = true from (numericMixedCheck_eq b507).symm.trans (by decide +kernel : numericMixedCheck b507 = true), Bool.true_or]

private theorem pass507 : (mixedCheck b507 || distinguishes numericPairs b507 || distinguishes (singletonReturnSignature [32]) b507) = true := by
  rw [baseline507, Bool.true_or]

def b508 : Bucket := ([1210, 248, 504], [[5, 4, 4, 4, 4, 4, 4, 4, 4]])

private theorem hs508 : b508.2.all (fun w => decide (numericShortKey w = b508.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline508 : (mixedCheck b508 || distinguishes numericPairs b508) = true := by
  rw [show mixedCheck b508 = true from (numericMixedCheck_eq b508).symm.trans (by decide +kernel : numericMixedCheck b508 = true), Bool.true_or]

private theorem pass508 : (mixedCheck b508 || distinguishes numericPairs b508 || distinguishes (singletonReturnSignature [32]) b508) = true := by
  rw [baseline508, Bool.true_or]

def b509 : Bucket := ([1210, 292, 612], [[7, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs509 : b509.2.all (fun w => decide (numericShortKey w = b509.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline509 : (mixedCheck b509 || distinguishes numericPairs b509) = true := by
  rw [show mixedCheck b509 = true from (numericMixedCheck_eq b509).symm.trans (by decide +kernel : numericMixedCheck b509 = true), Bool.true_or]

private theorem pass509 : (mixedCheck b509 || distinguishes numericPairs b509 || distinguishes (singletonReturnSignature [32]) b509) = true := by
  rw [baseline509, Bool.true_or]

def b510 : Bucket := ([1210, 362, 810], [[12, 7, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs510 : b510.2.all (fun w => decide (numericShortKey w = b510.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline510 : (mixedCheck b510 || distinguishes numericPairs b510) = true := by
  rw [show mixedCheck b510 = true from (numericMixedCheck_eq b510).symm.trans (by decide +kernel : numericMixedCheck b510 = true), Bool.true_or]

private theorem pass510 : (mixedCheck b510 || distinguishes numericPairs b510 || distinguishes (singletonReturnSignature [32]) b510) = true := by
  rw [baseline510, Bool.true_or]

def b511 : Bucket := ([1210, 366, 806], [[15, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs511 : b511.2.all (fun w => decide (numericShortKey w = b511.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem baseline511 : (mixedCheck b511 || distinguishes numericPairs b511) = true := by
  rw [show mixedCheck b511 = true from (numericMixedCheck_eq b511).symm.trans (by decide +kernel : numericMixedCheck b511 = true), Bool.true_or]

private theorem pass511 : (mixedCheck b511 || distinguishes numericPairs b511 || distinguishes (singletonReturnSignature [32]) b511) = true := by
  rw [baseline511, Bool.true_or]

def chunk03 : List Bucket := [b384, b385, b386, b387, b388, b389, b390, b391, b392, b393, b394, b395, b396, b397, b398, b399, b400, b401, b402, b403, b404, b405, b406, b407, b408, b409, b410, b411, b412, b413, b414, b415, b416, b417, b418, b419, b420, b421, b422, b423, b424, b425, b426, b427, b428, b429, b430, b431, b432, b433, b434, b435, b436, b437, b438, b439, b440, b441, b442, b443, b444, b445, b446, b447, b448, b449, b450, b451, b452, b453, b454, b455, b456, b457, b458, b459, b460, b461, b462, b463, b464, b465, b466, b467, b468, b469, b470, b471, b472, b473, b474, b475, b476, b477, b478, b479, b480, b481, b482, b483, b484, b485, b486, b487, b488, b489, b490, b491, b492, b493, b494, b495, b496, b497, b498, b499, b500, b501, b502, b503, b504, b505, b506, b507, b508, b509, b510, b511]

theorem chunk03_checks : chunk03.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnSignature [32]) g) = true := by
  simp only [chunk03, List.all_cons, List.all_nil, Bool.true_and, pass384, pass385, pass386, pass387, pass388, pass389, pass390, pass391, pass392, pass393, pass394, pass395, pass396, pass397, pass398, pass399, pass400, pass401, pass402, pass403, pass404, pass405, pass406, pass407, pass408, pass409, pass410, pass411, pass412, pass413, pass414, pass415, pass416, pass417, pass418, pass419, pass420, pass421, pass422, pass423, pass424, pass425, pass426, pass427, pass428, pass429, pass430, pass431, pass432, pass433, pass434, pass435, pass436, pass437, pass438, pass439, pass440, pass441, pass442, pass443, pass444, pass445, pass446, pass447, pass448, pass449, pass450, pass451, pass452, pass453, pass454, pass455, pass456, pass457, pass458, pass459, pass460, pass461, pass462, pass463, pass464, pass465, pass466, pass467, pass468, pass469, pass470, pass471, pass472, pass473, pass474, pass475, pass476, pass477, pass478, pass479, pass480, pass481, pass482, pass483, pass484, pass485, pass486, pass487, pass488, pass489, pass490, pass491, pass492, pass493, pass494, pass495, pass496, pass497, pass498, pass499, pass500, pass501, pass502, pass503, pass504, pass505, pass506, pass507, pass508, pass509, pass510, pass511]

theorem chunk03_keys : chunk03.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk03, List.all_cons, List.all_nil, Bool.true_and, hs384, hs385, hs386, hs387, hs388, hs389, hs390, hs391, hs392, hs393, hs394, hs395, hs396, hs397, hs398, hs399, hs400, hs401, hs402, hs403, hs404, hs405, hs406, hs407, hs408, hs409, hs410, hs411, hs412, hs413, hs414, hs415, hs416, hs417, hs418, hs419, hs420, hs421, hs422, hs423, hs424, hs425, hs426, hs427, hs428, hs429, hs430, hs431, hs432, hs433, hs434, hs435, hs436, hs437, hs438, hs439, hs440, hs441, hs442, hs443, hs444, hs445, hs446, hs447, hs448, hs449, hs450, hs451, hs452, hs453, hs454, hs455, hs456, hs457, hs458, hs459, hs460, hs461, hs462, hs463, hs464, hs465, hs466, hs467, hs468, hs469, hs470, hs471, hs472, hs473, hs474, hs475, hs476, hs477, hs478, hs479, hs480, hs481, hs482, hs483, hs484, hs485, hs486, hs487, hs488, hs489, hs490, hs491, hs492, hs493, hs494, hs495, hs496, hs497, hs498, hs499, hs500, hs501, hs502, hs503, hs504, hs505, hs506, hs507, hs508, hs509, hs510, hs511]

end AllDiagrams.NumericCompact37
