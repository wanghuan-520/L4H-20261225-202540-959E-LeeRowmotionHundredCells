import ListCornerPeriodComparison

import MemoKey

namespace AllDiagrams.NumericCompact36

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b7424 : Bucket := ([4939, 385, 1509], [[12, 5, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7424 : b7424.2.all (fun w => decide (numericShortKey w = b7424.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7424 : (mixedCheck b7424 || distinguishes numericPairs b7424) = true := by
  rw [show mixedCheck b7424 = true from (numericMixedCheck_eq b7424).symm.trans (by decide +kernel : numericMixedCheck b7424 = true), Bool.true_or]

def b7425 : Bucket := ([4940, 355, 1302], [[9, 7, 4, 4, 4, 2, 2, 2, 2], [9, 9, 5, 5, 2, 2, 2, 1, 1]])

private theorem hs7425 : b7425.2.all (fun w => decide (numericShortKey w = b7425.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7425 : (mixedCheck b7425 || distinguishes numericPairs b7425) = true := by
  rw [show mixedCheck b7425 = true from (numericMixedCheck_eq b7425).symm.trans (by decide +kernel : numericMixedCheck b7425 = true), Bool.true_or]

def b7426 : Bucket := ([4941, 352, 1282], [[7, 7, 6, 5, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs7426 : b7426.2.all (fun w => decide (numericShortKey w = b7426.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7426 : (mixedCheck b7426 || distinguishes numericPairs b7426) = true := by
  rw [show mixedCheck b7426 = true from (numericMixedCheck_eq b7426).symm.trans (by decide +kernel : numericMixedCheck b7426 = true), Bool.true_or]

def b7427 : Bucket := ([4941, 353, 1291], [[7, 6, 4, 4, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs7427 : b7427.2.all (fun w => decide (numericShortKey w = b7427.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7427 : (mixedCheck b7427 || distinguishes numericPairs b7427) = true := by
  rw [show mixedCheck b7427 = true from (numericMixedCheck_eq b7427).symm.trans (by decide +kernel : numericMixedCheck b7427 = true), Bool.true_or]

def b7428 : Bucket := ([4941, 368, 1401], [[10, 6, 6, 5, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7428 : b7428.2.all (fun w => decide (numericShortKey w = b7428.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7428 : (mixedCheck b7428 || distinguishes numericPairs b7428) = true := by
  rw [show mixedCheck b7428 = true from (numericMixedCheck_eq b7428).symm.trans (by decide +kernel : numericMixedCheck b7428 = true), Bool.true_or]

def b7429 : Bucket := ([4943, 348, 1257], [[7, 6, 6, 5, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs7429 : b7429.2.all (fun w => decide (numericShortKey w = b7429.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7429 : (mixedCheck b7429 || distinguishes numericPairs b7429) = true := by
  rw [show mixedCheck b7429 = true from (numericMixedCheck_eq b7429).symm.trans (by decide +kernel : numericMixedCheck b7429 = true), Bool.true_or]

def b7430 : Bucket := ([4943, 364, 1372], [[9, 5, 5, 3, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs7430 : b7430.2.all (fun w => decide (numericShortKey w = b7430.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7430 : (mixedCheck b7430 || distinguishes numericPairs b7430) = true := by
  rw [show mixedCheck b7430 = true from (numericMixedCheck_eq b7430).symm.trans (by decide +kernel : numericMixedCheck b7430 = true), Bool.true_or]

def b7431 : Bucket := ([4943, 368, 1379], [[8, 5, 5, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7431 : b7431.2.all (fun w => decide (numericShortKey w = b7431.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7431 : (mixedCheck b7431 || distinguishes numericPairs b7431) = true := by
  rw [show mixedCheck b7431 = true from (numericMixedCheck_eq b7431).symm.trans (by decide +kernel : numericMixedCheck b7431 = true), Bool.true_or]

def b7432 : Bucket := ([4944, 359, 1309], [[8, 7, 5, 3, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs7432 : b7432.2.all (fun w => decide (numericShortKey w = b7432.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7432 : (mixedCheck b7432 || distinguishes numericPairs b7432) = true := by
  rw [show mixedCheck b7432 = true from (numericMixedCheck_eq b7432).symm.trans (by decide +kernel : numericMixedCheck b7432 = true), Bool.true_or]

def b7433 : Bucket := ([4944, 369, 1401], [[9, 5, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7433 : b7433.2.all (fun w => decide (numericShortKey w = b7433.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7433 : (mixedCheck b7433 || distinguishes numericPairs b7433) = true := by
  rw [show mixedCheck b7433 = true from (numericMixedCheck_eq b7433).symm.trans (by decide +kernel : numericMixedCheck b7433 = true), Bool.true_or]

def b7434 : Bucket := ([4945, 347, 1241], [[8, 6, 6, 4, 3, 3, 2, 2, 2]])

private theorem hs7434 : b7434.2.all (fun w => decide (numericShortKey w = b7434.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7434 : (mixedCheck b7434 || distinguishes numericPairs b7434) = true := by
  rw [show mixedCheck b7434 = true from (numericMixedCheck_eq b7434).symm.trans (by decide +kernel : numericMixedCheck b7434 = true), Bool.true_or]

def b7435 : Bucket := ([4945, 366, 1357], [[8, 8, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs7435 : b7435.2.all (fun w => decide (numericShortKey w = b7435.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7435 : (mixedCheck b7435 || distinguishes numericPairs b7435) = true := by
  rw [show mixedCheck b7435 = true from (numericMixedCheck_eq b7435).symm.trans (by decide +kernel : numericMixedCheck b7435 = true), Bool.true_or]

def b7436 : Bucket := ([4946, 349, 1277], [[8, 7, 4, 4, 4, 3, 3, 1, 1, 1]])

private theorem hs7436 : b7436.2.all (fun w => decide (numericShortKey w = b7436.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7436 : (mixedCheck b7436 || distinguishes numericPairs b7436) = true := by
  rw [show mixedCheck b7436 = true from (numericMixedCheck_eq b7436).symm.trans (by decide +kernel : numericMixedCheck b7436 = true), Bool.true_or]

def b7437 : Bucket := ([4947, 349, 1255], [[7, 7, 5, 4, 3, 3, 2, 2, 2, 1]])

private theorem hs7437 : b7437.2.all (fun w => decide (numericShortKey w = b7437.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7437 : (mixedCheck b7437 || distinguishes numericPairs b7437) = true := by
  rw [show mixedCheck b7437 = true from (numericMixedCheck_eq b7437).symm.trans (by decide +kernel : numericMixedCheck b7437 = true), Bool.true_or]

def b7438 : Bucket := ([4947, 363, 1355], [[7, 7, 5, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs7438 : b7438.2.all (fun w => decide (numericShortKey w = b7438.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7438 : (mixedCheck b7438 || distinguishes numericPairs b7438) = true := by
  rw [show mixedCheck b7438 = true from (numericMixedCheck_eq b7438).symm.trans (by decide +kernel : numericMixedCheck b7438 = true), Bool.true_or]

def b7439 : Bucket := ([4947, 366, 1368], [[7, 7, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7439 : b7439.2.all (fun w => decide (numericShortKey w = b7439.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7439 : (mixedCheck b7439 || distinguishes numericPairs b7439) = true := by
  rw [show mixedCheck b7439 = true from (numericMixedCheck_eq b7439).symm.trans (by decide +kernel : numericMixedCheck b7439 = true), Bool.true_or]

def b7440 : Bucket := ([4949, 349, 1250], [[8, 7, 5, 5, 3, 2, 2, 2, 2]])

private theorem hs7440 : b7440.2.all (fun w => decide (numericShortKey w = b7440.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7440 : (mixedCheck b7440 || distinguishes numericPairs b7440) = true := by
  rw [show mixedCheck b7440 = true from (numericMixedCheck_eq b7440).symm.trans (by decide +kernel : numericMixedCheck b7440 = true), Bool.true_or]

def b7441 : Bucket := ([4949, 373, 1443], [[9, 7, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs7441 : b7441.2.all (fun w => decide (numericShortKey w = b7441.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7441 : (mixedCheck b7441 || distinguishes numericPairs b7441) = true := by
  rw [show mixedCheck b7441 = true from (numericMixedCheck_eq b7441).symm.trans (by decide +kernel : numericMixedCheck b7441 = true), Bool.true_or]

def b7442 : Bucket := ([4951, 355, 1283], [[8, 7, 5, 3, 3, 2, 2, 2, 2, 2]])

private theorem hs7442 : b7442.2.all (fun w => decide (numericShortKey w = b7442.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7442 : (mixedCheck b7442 || distinguishes numericPairs b7442) = true := by
  rw [show mixedCheck b7442 = true from (numericMixedCheck_eq b7442).symm.trans (by decide +kernel : numericMixedCheck b7442 = true), Bool.true_or]

def b7443 : Bucket := ([4952, 344, 1252], [[8, 5, 5, 4, 4, 3, 3, 2, 1, 1]])

private theorem hs7443 : b7443.2.all (fun w => decide (numericShortKey w = b7443.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7443 : (mixedCheck b7443 || distinguishes numericPairs b7443) = true := by
  rw [show mixedCheck b7443 = true from (numericMixedCheck_eq b7443).symm.trans (by decide +kernel : numericMixedCheck b7443 = true), Bool.true_or]

def b7444 : Bucket := ([4953, 348, 1286], [[9, 5, 5, 4, 4, 4, 2, 1, 1, 1]])

private theorem hs7444 : b7444.2.all (fun w => decide (numericShortKey w = b7444.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7444 : (mixedCheck b7444 || distinguishes numericPairs b7444) = true := by
  rw [show mixedCheck b7444 = true from (numericMixedCheck_eq b7444).symm.trans (by decide +kernel : numericMixedCheck b7444 = true), Bool.true_or]

def b7445 : Bucket := ([4953, 368, 1395], [[8, 5, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7445 : b7445.2.all (fun w => decide (numericShortKey w = b7445.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7445 : (mixedCheck b7445 || distinguishes numericPairs b7445) = true := by
  rw [show mixedCheck b7445 = true from (numericMixedCheck_eq b7445).symm.trans (by decide +kernel : numericMixedCheck b7445 = true), Bool.true_or]

def b7446 : Bucket := ([4953, 372, 1423], [[10, 7, 5, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs7446 : b7446.2.all (fun w => decide (numericShortKey w = b7446.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7446 : (mixedCheck b7446 || distinguishes numericPairs b7446) = true := by
  rw [show mixedCheck b7446 = true from (numericMixedCheck_eq b7446).symm.trans (by decide +kernel : numericMixedCheck b7446 = true), Bool.true_or]

def b7447 : Bucket := ([4954, 345, 1249], [[7, 6, 5, 4, 4, 3, 3, 1, 1, 1, 1]])

private theorem hs7447 : b7447.2.all (fun w => decide (numericShortKey w = b7447.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7447 : (mixedCheck b7447 || distinguishes numericPairs b7447) = true := by
  rw [show mixedCheck b7447 = true from (numericMixedCheck_eq b7447).symm.trans (by decide +kernel : numericMixedCheck b7447 = true), Bool.true_or]

def b7448 : Bucket := ([4954, 356, 1316], [[7, 6, 4, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs7448 : b7448.2.all (fun w => decide (numericShortKey w = b7448.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7448 : (mixedCheck b7448 || distinguishes numericPairs b7448) = true := by
  rw [show mixedCheck b7448 = true from (numericMixedCheck_eq b7448).symm.trans (by decide +kernel : numericMixedCheck b7448 = true), Bool.true_or]

def b7449 : Bucket := ([4955, 365, 1370], [[8, 6, 6, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7449 : b7449.2.all (fun w => decide (numericShortKey w = b7449.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7449 : (mixedCheck b7449 || distinguishes numericPairs b7449) = true := by
  rw [show mixedCheck b7449 = true from (numericMixedCheck_eq b7449).symm.trans (by decide +kernel : numericMixedCheck b7449 = true), Bool.true_or]

def b7450 : Bucket := ([4955, 375, 1435], [[9, 7, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7450 : b7450.2.all (fun w => decide (numericShortKey w = b7450.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7450 : (mixedCheck b7450 || distinguishes numericPairs b7450) = true := by
  rw [show mixedCheck b7450 = true from (numericMixedCheck_eq b7450).symm.trans (by decide +kernel : numericMixedCheck b7450 = true), Bool.true_or]

def b7451 : Bucket := ([4956, 345, 1256], [[8, 6, 6, 5, 4, 3, 1, 1, 1, 1]])

private theorem hs7451 : b7451.2.all (fun w => decide (numericShortKey w = b7451.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7451 : (mixedCheck b7451 || distinguishes numericPairs b7451) = true := by
  rw [show mixedCheck b7451 = true from (numericMixedCheck_eq b7451).symm.trans (by decide +kernel : numericMixedCheck b7451 = true), Bool.true_or]

def b7452 : Bucket := ([4956, 355, 1328], [[10, 6, 4, 4, 4, 4, 1, 1, 1, 1], [10, 6, 6, 6, 2, 2, 1, 1, 1, 1]])

private theorem hs7452 : b7452.2.all (fun w => decide (numericShortKey w = b7452.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7452 : (mixedCheck b7452 || distinguishes numericPairs b7452) = true := by
  rw [show mixedCheck b7452 = true from (numericMixedCheck_eq b7452).symm.trans (by decide +kernel : numericMixedCheck b7452 = true), Bool.true_or]

def b7453 : Bucket := ([4956, 366, 1366], [[10, 10, 5, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs7453 : b7453.2.all (fun w => decide (numericShortKey w = b7453.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7453 : (mixedCheck b7453 || distinguishes numericPairs b7453) = true := by
  rw [show mixedCheck b7453 = true from (numericMixedCheck_eq b7453).symm.trans (by decide +kernel : numericMixedCheck b7453 = true), Bool.true_or]

def b7454 : Bucket := ([4956, 377, 1454], [[9, 7, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7454 : b7454.2.all (fun w => decide (numericShortKey w = b7454.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7454 : (mixedCheck b7454 || distinguishes numericPairs b7454) = true := by
  rw [show mixedCheck b7454 = true from (numericMixedCheck_eq b7454).symm.trans (by decide +kernel : numericMixedCheck b7454 = true), Bool.true_or]

def b7455 : Bucket := ([4957, 340, 1212], [[7, 6, 5, 4, 4, 3, 3, 2, 1, 1]])

private theorem hs7455 : b7455.2.all (fun w => decide (numericShortKey w = b7455.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7455 : (mixedCheck b7455 || distinguishes numericPairs b7455) = true := by
  rw [show mixedCheck b7455 = true from (numericMixedCheck_eq b7455).symm.trans (by decide +kernel : numericMixedCheck b7455 = true), Bool.true_or]

def b7456 : Bucket := ([4957, 359, 1328], [[7, 5, 5, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7456 : b7456.2.all (fun w => decide (numericShortKey w = b7456.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7456 : (mixedCheck b7456 || distinguishes numericPairs b7456) = true := by
  rw [show mixedCheck b7456 = true from (numericMixedCheck_eq b7456).symm.trans (by decide +kernel : numericMixedCheck b7456 = true), Bool.true_or]

def b7457 : Bucket := ([4957, 372, 1432], [[9, 5, 5, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7457 : b7457.2.all (fun w => decide (numericShortKey w = b7457.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7457 : (mixedCheck b7457 || distinguishes numericPairs b7457) = true := by
  rw [show mixedCheck b7457 = true from (numericMixedCheck_eq b7457).symm.trans (by decide +kernel : numericMixedCheck b7457 = true), Bool.true_or]

def b7458 : Bucket := ([4958, 379, 1490], [[11, 7, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs7458 : b7458.2.all (fun w => decide (numericShortKey w = b7458.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7458 : (mixedCheck b7458 || distinguishes numericPairs b7458) = true := by
  rw [show mixedCheck b7458 = true from (numericMixedCheck_eq b7458).symm.trans (by decide +kernel : numericMixedCheck b7458 = true), Bool.true_or]

def b7459 : Bucket := ([4959, 354, 1300], [[8, 8, 4, 4, 4, 3, 2, 1, 1, 1]])

private theorem hs7459 : b7459.2.all (fun w => decide (numericShortKey w = b7459.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7459 : (mixedCheck b7459 || distinguishes numericPairs b7459) = true := by
  rw [show mixedCheck b7459 = true from (numericMixedCheck_eq b7459).symm.trans (by decide +kernel : numericMixedCheck b7459 = true), Bool.true_or]

def b7460 : Bucket := ([4961, 349, 1290], [[8, 5, 5, 4, 4, 3, 3, 1, 1, 1, 1]])

private theorem hs7460 : b7460.2.all (fun w => decide (numericShortKey w = b7460.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7460 : (mixedCheck b7460 || distinguishes numericPairs b7460) = true := by
  rw [show mixedCheck b7460 = true from (numericMixedCheck_eq b7460).symm.trans (by decide +kernel : numericMixedCheck b7460 = true), Bool.true_or]

def b7461 : Bucket := ([4961, 352, 1308], [[9, 7, 6, 5, 4, 1, 1, 1, 1, 1]])

private theorem hs7461 : b7461.2.all (fun w => decide (numericShortKey w = b7461.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7461 : (mixedCheck b7461 || distinguishes numericPairs b7461) = true := by
  rw [show mixedCheck b7461 = true from (numericMixedCheck_eq b7461).symm.trans (by decide +kernel : numericMixedCheck b7461 = true), Bool.true_or]

def b7462 : Bucket := ([4961, 372, 1422], [[10, 9, 5, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs7462 : b7462.2.all (fun w => decide (numericShortKey w = b7462.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7462 : (mixedCheck b7462 || distinguishes numericPairs b7462) = true := by
  rw [show mixedCheck b7462 = true from (numericMixedCheck_eq b7462).symm.trans (by decide +kernel : numericMixedCheck b7462 = true), Bool.true_or]

def b7463 : Bucket := ([4962, 361, 1330], [[8, 7, 7, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs7463 : b7463.2.all (fun w => decide (numericShortKey w = b7463.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7463 : (mixedCheck b7463 || distinguishes numericPairs b7463) = true := by
  rw [show mixedCheck b7463 = true from (numericMixedCheck_eq b7463).symm.trans (by decide +kernel : numericMixedCheck b7463 = true), Bool.true_or]

def b7464 : Bucket := ([4963, 339, 1210], [[8, 6, 5, 4, 4, 4, 2, 2, 1]])

private theorem hs7464 : b7464.2.all (fun w => decide (numericShortKey w = b7464.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7464 : (mixedCheck b7464 || distinguishes numericPairs b7464) = true := by
  rw [show mixedCheck b7464 = true from (numericMixedCheck_eq b7464).symm.trans (by decide +kernel : numericMixedCheck b7464 = true), Bool.true_or]

def b7465 : Bucket := ([4963, 349, 1278], [[7, 5, 5, 4, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs7465 : b7465.2.all (fun w => decide (numericShortKey w = b7465.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7465 : (mixedCheck b7465 || distinguishes numericPairs b7465) = true := by
  rw [show mixedCheck b7465 = true from (numericMixedCheck_eq b7465).symm.trans (by decide +kernel : numericMixedCheck b7465 = true), Bool.true_or]

def b7466 : Bucket := ([4963, 356, 1325], [[7, 5, 4, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs7466 : b7466.2.all (fun w => decide (numericShortKey w = b7466.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7466 : (mixedCheck b7466 || distinguishes numericPairs b7466) = true := by
  rw [show mixedCheck b7466 = true from (numericMixedCheck_eq b7466).symm.trans (by decide +kernel : numericMixedCheck b7466 = true), Bool.true_or]

def b7467 : Bucket := ([4965, 351, 1286], [[9, 6, 4, 4, 4, 3, 2, 2, 2], [9, 9, 6, 5, 2, 2, 1, 1, 1]])

private theorem hs7467 : b7467.2.all (fun w => decide (numericShortKey w = b7467.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7467 : (mixedCheck b7467 || distinguishes numericPairs b7467) = true := by
  rw [show mixedCheck b7467 = true from (numericMixedCheck_eq b7467).symm.trans (by decide +kernel : numericMixedCheck b7467 = true), Bool.true_or]

def b7468 : Bucket := ([4965, 362, 1352], [[7, 7, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs7468 : b7468.2.all (fun w => decide (numericShortKey w = b7468.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7468 : (mixedCheck b7468 || distinguishes numericPairs b7468) = true := by
  rw [show mixedCheck b7468 = true from (numericMixedCheck_eq b7468).symm.trans (by decide +kernel : numericMixedCheck b7468 = true), Bool.true_or]

def b7469 : Bucket := ([4965, 363, 1382], [[9, 5, 5, 5, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs7469 : b7469.2.all (fun w => decide (numericShortKey w = b7469.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7469 : (mixedCheck b7469 || distinguishes numericPairs b7469) = true := by
  rw [show mixedCheck b7469 = true from (numericMixedCheck_eq b7469).symm.trans (by decide +kernel : numericMixedCheck b7469 = true), Bool.true_or]

def b7470 : Bucket := ([4965, 372, 1389], [[8, 8, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7470 : b7470.2.all (fun w => decide (numericShortKey w = b7470.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7470 : (mixedCheck b7470 || distinguishes numericPairs b7470) = true := by
  rw [show mixedCheck b7470 = true from (numericMixedCheck_eq b7470).symm.trans (by decide +kernel : numericMixedCheck b7470 = true), Bool.true_or]

def b7471 : Bucket := ([4969, 343, 1224], [[7, 6, 5, 4, 4, 3, 2, 2, 2, 1]])

private theorem hs7471 : b7471.2.all (fun w => decide (numericShortKey w = b7471.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7471 : (mixedCheck b7471 || distinguishes numericPairs b7471) = true := by
  rw [show mixedCheck b7471 = true from (numericMixedCheck_eq b7471).symm.trans (by decide +kernel : numericMixedCheck b7471 = true), Bool.true_or]

def b7472 : Bucket := ([4969, 362, 1352], [[7, 7, 4, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs7472 : b7472.2.all (fun w => decide (numericShortKey w = b7472.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7472 : (mixedCheck b7472 || distinguishes numericPairs b7472) = true := by
  rw [show mixedCheck b7472 = true from (numericMixedCheck_eq b7472).symm.trans (by decide +kernel : numericMixedCheck b7472 = true), Bool.true_or]

def b7473 : Bucket := ([4969, 366, 1372], [[7, 7, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs7473 : b7473.2.all (fun w => decide (numericShortKey w = b7473.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7473 : (mixedCheck b7473 || distinguishes numericPairs b7473) = true := by
  rw [show mixedCheck b7473 = true from (numericMixedCheck_eq b7473).symm.trans (by decide +kernel : numericMixedCheck b7473 = true), Bool.true_or]

def b7474 : Bucket := ([4969, 377, 1457], [[10, 7, 6, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7474 : b7474.2.all (fun w => decide (numericShortKey w = b7474.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7474 : (mixedCheck b7474 || distinguishes numericPairs b7474) = true := by
  rw [show mixedCheck b7474 = true from (numericMixedCheck_eq b7474).symm.trans (by decide +kernel : numericMixedCheck b7474 = true), Bool.true_or]

def b7475 : Bucket := ([4970, 349, 1255], [[8, 7, 5, 4, 4, 2, 2, 2, 2]])

private theorem hs7475 : b7475.2.all (fun w => decide (numericShortKey w = b7475.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7475 : (mixedCheck b7475 || distinguishes numericPairs b7475) = true := by
  rw [show mixedCheck b7475 = true from (numericMixedCheck_eq b7475).symm.trans (by decide +kernel : numericMixedCheck b7475 = true), Bool.true_or]

def b7476 : Bucket := ([4970, 358, 1308], [[8, 8, 4, 4, 3, 2, 2, 2, 2, 1]])

private theorem hs7476 : b7476.2.all (fun w => decide (numericShortKey w = b7476.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7476 : (mixedCheck b7476 || distinguishes numericPairs b7476) = true := by
  rw [show mixedCheck b7476 = true from (numericMixedCheck_eq b7476).symm.trans (by decide +kernel : numericMixedCheck b7476 = true), Bool.true_or]

def b7477 : Bucket := ([4970, 359, 1352], [[9, 7, 5, 5, 4, 1, 1, 1, 1, 1, 1]])

private theorem hs7477 : b7477.2.all (fun w => decide (numericShortKey w = b7477.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7477 : (mixedCheck b7477 || distinguishes numericPairs b7477) = true := by
  rw [show mixedCheck b7477 = true from (numericMixedCheck_eq b7477).symm.trans (by decide +kernel : numericMixedCheck b7477 = true), Bool.true_or]

def b7478 : Bucket := ([4970, 364, 1350], [[9, 9, 4, 4, 2, 2, 2, 2, 1, 1]])

private theorem hs7478 : b7478.2.all (fun w => decide (numericShortKey w = b7478.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7478 : (mixedCheck b7478 || distinguishes numericPairs b7478) = true := by
  rw [show mixedCheck b7478 = true from (numericMixedCheck_eq b7478).symm.trans (by decide +kernel : numericMixedCheck b7478 = true), Bool.true_or]

def b7479 : Bucket := ([4970, 366, 1367], [[9, 9, 4, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs7479 : b7479.2.all (fun w => decide (numericShortKey w = b7479.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7479 : (mixedCheck b7479 || distinguishes numericPairs b7479) = true := by
  rw [show mixedCheck b7479 = true from (numericMixedCheck_eq b7479).symm.trans (by decide +kernel : numericMixedCheck b7479 = true), Bool.true_or]

def b7480 : Bucket := ([4970, 368, 1395], [[9, 6, 5, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7480 : b7480.2.all (fun w => decide (numericShortKey w = b7480.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7480 : (mixedCheck b7480 || distinguishes numericPairs b7480) = true := by
  rw [show mixedCheck b7480 = true from (numericMixedCheck_eq b7480).symm.trans (by decide +kernel : numericMixedCheck b7480 = true), Bool.true_or]

def b7481 : Bucket := ([4971, 342, 1222], [[8, 6, 5, 5, 3, 3, 3, 2, 1]])

private theorem hs7481 : b7481.2.all (fun w => decide (numericShortKey w = b7481.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7481 : (mixedCheck b7481 || distinguishes numericPairs b7481) = true := by
  rw [show mixedCheck b7481 = true from (numericMixedCheck_eq b7481).symm.trans (by decide +kernel : numericMixedCheck b7481 = true), Bool.true_or]

def b7482 : Bucket := ([4971, 347, 1265], [[9, 7, 4, 4, 4, 4, 2, 1, 1], [9, 7, 6, 6, 2, 2, 2, 1, 1]])

private theorem hs7482 : b7482.2.all (fun w => decide (numericShortKey w = b7482.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7482 : (mixedCheck b7482 || distinguishes numericPairs b7482) = true := by
  rw [show mixedCheck b7482 = true from (numericMixedCheck_eq b7482).symm.trans (by decide +kernel : numericMixedCheck b7482 = true), Bool.true_or]

def b7483 : Bucket := ([4971, 372, 1432], [[10, 8, 3, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs7483 : b7483.2.all (fun w => decide (numericShortKey w = b7483.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7483 : (mixedCheck b7483 || distinguishes numericPairs b7483) = true := by
  rw [show mixedCheck b7483 = true from (numericMixedCheck_eq b7483).symm.trans (by decide +kernel : numericMixedCheck b7483 = true), Bool.true_or]

def b7484 : Bucket := ([4972, 347, 1265], [[8, 5, 5, 4, 4, 3, 2, 2, 2, 1]])

private theorem hs7484 : b7484.2.all (fun w => decide (numericShortKey w = b7484.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7484 : (mixedCheck b7484 || distinguishes numericPairs b7484) = true := by
  rw [show mixedCheck b7484 = true from (numericMixedCheck_eq b7484).symm.trans (by decide +kernel : numericMixedCheck b7484 = true), Bool.true_or]

def b7485 : Bucket := ([4972, 350, 1270], [[7, 6, 6, 4, 4, 2, 2, 2, 1, 1, 1]])

private theorem hs7485 : b7485.2.all (fun w => decide (numericShortKey w = b7485.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7485 : (mixedCheck b7485 || distinguishes numericPairs b7485) = true := by
  rw [show mixedCheck b7485 = true from (numericMixedCheck_eq b7485).symm.trans (by decide +kernel : numericMixedCheck b7485 = true), Bool.true_or]

def b7486 : Bucket := ([4973, 352, 1303], [[8, 5, 5, 5, 4, 2, 2, 2, 1, 1, 1]])

private theorem hs7486 : b7486.2.all (fun w => decide (numericShortKey w = b7486.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7486 : (mixedCheck b7486 || distinguishes numericPairs b7486) = true := by
  rw [show mixedCheck b7486 = true from (numericMixedCheck_eq b7486).symm.trans (by decide +kernel : numericMixedCheck b7486 = true), Bool.true_or]

def b7487 : Bucket := ([4973, 379, 1489], [[11, 6, 6, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs7487 : b7487.2.all (fun w => decide (numericShortKey w = b7487.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7487 : (mixedCheck b7487 || distinguishes numericPairs b7487) = true := by
  rw [show mixedCheck b7487 = true from (numericMixedCheck_eq b7487).symm.trans (by decide +kernel : numericMixedCheck b7487 = true), Bool.true_or]

def b7488 : Bucket := ([4974, 344, 1230], [[8, 7, 7, 4, 4, 2, 2, 1, 1]])

private theorem hs7488 : b7488.2.all (fun w => decide (numericShortKey w = b7488.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7488 : (mixedCheck b7488 || distinguishes numericPairs b7488) = true := by
  rw [show mixedCheck b7488 = true from (numericMixedCheck_eq b7488).symm.trans (by decide +kernel : numericMixedCheck b7488 = true), Bool.true_or]

def b7489 : Bucket := ([4974, 350, 1272], [[8, 6, 4, 4, 3, 3, 2, 2, 2, 2]])

private theorem hs7489 : b7489.2.all (fun w => decide (numericShortKey w = b7489.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7489 : (mixedCheck b7489 || distinguishes numericPairs b7489) = true := by
  rw [show mixedCheck b7489 = true from (numericMixedCheck_eq b7489).symm.trans (by decide +kernel : numericMixedCheck b7489 = true), Bool.true_or]

def b7490 : Bucket := ([4974, 352, 1284], [[8, 7, 6, 3, 3, 3, 3, 1, 1, 1]])

private theorem hs7490 : b7490.2.all (fun w => decide (numericShortKey w = b7490.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7490 : (mixedCheck b7490 || distinguishes numericPairs b7490) = true := by
  rw [show mixedCheck b7490 = true from (numericMixedCheck_eq b7490).symm.trans (by decide +kernel : numericMixedCheck b7490 = true), Bool.true_or]

def b7491 : Bucket := ([4974, 362, 1332], [[8, 7, 7, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs7491 : b7491.2.all (fun w => decide (numericShortKey w = b7491.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7491 : (mixedCheck b7491 || distinguishes numericPairs b7491) = true := by
  rw [show mixedCheck b7491 = true from (numericMixedCheck_eq b7491).symm.trans (by decide +kernel : numericMixedCheck b7491 = true), Bool.true_or]

def b7492 : Bucket := ([4975, 376, 1462], [[10, 6, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs7492 : b7492.2.all (fun w => decide (numericShortKey w = b7492.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7492 : (mixedCheck b7492 || distinguishes numericPairs b7492) = true := by
  rw [show mixedCheck b7492 = true from (numericMixedCheck_eq b7492).symm.trans (by decide +kernel : numericMixedCheck b7492 = true), Bool.true_or]

def b7493 : Bucket := ([4976, 348, 1261], [[8, 7, 7, 4, 4, 2, 1, 1, 1, 1]])

private theorem hs7493 : b7493.2.all (fun w => decide (numericShortKey w = b7493.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7493 : (mixedCheck b7493 || distinguishes numericPairs b7493) = true := by
  rw [show mixedCheck b7493 = true from (numericMixedCheck_eq b7493).symm.trans (by decide +kernel : numericMixedCheck b7493 = true), Bool.true_or]

def b7494 : Bucket := ([4977, 350, 1281], [[9, 6, 4, 3, 3, 3, 3, 3, 1, 1]])

private theorem hs7494 : b7494.2.all (fun w => decide (numericShortKey w = b7494.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7494 : (mixedCheck b7494 || distinguishes numericPairs b7494) = true := by
  rw [show mixedCheck b7494 = true from (numericMixedCheck_eq b7494).symm.trans (by decide +kernel : numericMixedCheck b7494 = true), Bool.true_or]

def b7495 : Bucket := ([4977, 361, 1344], [[7, 5, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7495 : b7495.2.all (fun w => decide (numericShortKey w = b7495.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7495 : (mixedCheck b7495 || distinguishes numericPairs b7495) = true := by
  rw [show mixedCheck b7495 = true from (numericMixedCheck_eq b7495).symm.trans (by decide +kernel : numericMixedCheck b7495 = true), Bool.true_or]

def b7496 : Bucket := ([4977, 366, 1389], [[8, 5, 5, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs7496 : b7496.2.all (fun w => decide (numericShortKey w = b7496.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7496 : (mixedCheck b7496 || distinguishes numericPairs b7496) = true := by
  rw [show mixedCheck b7496 = true from (numericMixedCheck_eq b7496).symm.trans (by decide +kernel : numericMixedCheck b7496 = true), Bool.true_or]

def b7497 : Bucket := ([4977, 368, 1401], [[8, 5, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7497 : b7497.2.all (fun w => decide (numericShortKey w = b7497.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7497 : (mixedCheck b7497 || distinguishes numericPairs b7497) = true := by
  rw [show mixedCheck b7497 = true from (numericMixedCheck_eq b7497).symm.trans (by decide +kernel : numericMixedCheck b7497 = true), Bool.true_or]

def b7498 : Bucket := ([4978, 361, 1344], [[10, 5, 4, 4, 3, 2, 2, 2, 2, 2], [10, 10, 5, 4, 2, 1, 1, 1, 1, 1]])

private theorem hs7498 : b7498.2.all (fun w => decide (numericShortKey w = b7498.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7498 : (mixedCheck b7498 || distinguishes numericPairs b7498) = true := by
  rw [show mixedCheck b7498 = true from (numericMixedCheck_eq b7498).symm.trans (by decide +kernel : numericMixedCheck b7498 = true), Bool.true_or]

def b7499 : Bucket := ([4979, 362, 1363], [[8, 6, 4, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7499 : b7499.2.all (fun w => decide (numericShortKey w = b7499.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7499 : (mixedCheck b7499 || distinguishes numericPairs b7499) = true := by
  rw [show mixedCheck b7499 = true from (numericMixedCheck_eq b7499).symm.trans (by decide +kernel : numericMixedCheck b7499 = true), Bool.true_or]

def b7500 : Bucket := ([4979, 369, 1403], [[8, 5, 5, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7500 : b7500.2.all (fun w => decide (numericShortKey w = b7500.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7500 : (mixedCheck b7500 || distinguishes numericPairs b7500) = true := by
  rw [show mixedCheck b7500 = true from (numericMixedCheck_eq b7500).symm.trans (by decide +kernel : numericMixedCheck b7500 = true), Bool.true_or]

def b7501 : Bucket := ([4980, 365, 1388], [[8, 5, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs7501 : b7501.2.all (fun w => decide (numericShortKey w = b7501.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7501 : (mixedCheck b7501 || distinguishes numericPairs b7501) = true := by
  rw [show mixedCheck b7501 = true from (numericMixedCheck_eq b7501).symm.trans (by decide +kernel : numericMixedCheck b7501 = true), Bool.true_or]

def b7502 : Bucket := ([4980, 373, 1420], [[10, 9, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7502 : b7502.2.all (fun w => decide (numericShortKey w = b7502.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7502 : (mixedCheck b7502 || distinguishes numericPairs b7502) = true := by
  rw [show mixedCheck b7502 = true from (numericMixedCheck_eq b7502).symm.trans (by decide +kernel : numericMixedCheck b7502 = true), Bool.true_or]

def b7503 : Bucket := ([4981, 380, 1468], [[10, 6, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7503 : b7503.2.all (fun w => decide (numericShortKey w = b7503.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7503 : (mixedCheck b7503 || distinguishes numericPairs b7503) = true := by
  rw [show mixedCheck b7503 = true from (numericMixedCheck_eq b7503).symm.trans (by decide +kernel : numericMixedCheck b7503 = true), Bool.true_or]

def b7504 : Bucket := ([4982, 361, 1334], [[7, 6, 6, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs7504 : b7504.2.all (fun w => decide (numericShortKey w = b7504.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7504 : (mixedCheck b7504 || distinguishes numericPairs b7504) = true := by
  rw [show mixedCheck b7504 = true from (numericMixedCheck_eq b7504).symm.trans (by decide +kernel : numericMixedCheck b7504 = true), Bool.true_or]

def b7505 : Bucket := ([4983, 381, 1494], [[11, 5, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs7505 : b7505.2.all (fun w => decide (numericShortKey w = b7505.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7505 : (mixedCheck b7505 || distinguishes numericPairs b7505) = true := by
  rw [show mixedCheck b7505 = true from (numericMixedCheck_eq b7505).symm.trans (by decide +kernel : numericMixedCheck b7505 = true), Bool.true_or]

def b7506 : Bucket := ([4984, 350, 1265], [[7, 6, 6, 5, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs7506 : b7506.2.all (fun w => decide (numericShortKey w = b7506.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7506 : (mixedCheck b7506 || distinguishes numericPairs b7506) = true := by
  rw [show mixedCheck b7506 = true from (numericMixedCheck_eq b7506).symm.trans (by decide +kernel : numericMixedCheck b7506 = true), Bool.true_or]

def b7507 : Bucket := ([4984, 361, 1358], [[8, 7, 4, 4, 4, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs7507 : b7507.2.all (fun w => decide (numericShortKey w = b7507.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7507 : (mixedCheck b7507 || distinguishes numericPairs b7507) = true := by
  rw [show mixedCheck b7507 = true from (numericMixedCheck_eq b7507).symm.trans (by decide +kernel : numericMixedCheck b7507 = true), Bool.true_or]

def b7508 : Bucket := ([4985, 353, 1301], [[7, 6, 5, 3, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs7508 : b7508.2.all (fun w => decide (numericShortKey w = b7508.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7508 : (mixedCheck b7508 || distinguishes numericPairs b7508) = true := by
  rw [show mixedCheck b7508 = true from (numericMixedCheck_eq b7508).symm.trans (by decide +kernel : numericMixedCheck b7508 = true), Bool.true_or]

def b7509 : Bucket := ([4985, 359, 1331], [[7, 7, 4, 4, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs7509 : b7509.2.all (fun w => decide (numericShortKey w = b7509.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7509 : (mixedCheck b7509 || distinguishes numericPairs b7509) = true := by
  rw [show mixedCheck b7509 = true from (numericMixedCheck_eq b7509).symm.trans (by decide +kernel : numericMixedCheck b7509 = true), Bool.true_or]

def b7510 : Bucket := ([4985, 364, 1359], [[7, 6, 5, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs7510 : b7510.2.all (fun w => decide (numericShortKey w = b7510.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7510 : (mixedCheck b7510 || distinguishes numericPairs b7510) = true := by
  rw [show mixedCheck b7510 = true from (numericMixedCheck_eq b7510).symm.trans (by decide +kernel : numericMixedCheck b7510 = true), Bool.true_or]

def b7511 : Bucket := ([4986, 372, 1432], [[10, 7, 6, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs7511 : b7511.2.all (fun w => decide (numericShortKey w = b7511.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7511 : (mixedCheck b7511 || distinguishes numericPairs b7511) = true := by
  rw [show mixedCheck b7511 = true from (numericMixedCheck_eq b7511).symm.trans (by decide +kernel : numericMixedCheck b7511 = true), Bool.true_or]

def b7512 : Bucket := ([4986, 381, 1488], [[10, 6, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7512 : b7512.2.all (fun w => decide (numericShortKey w = b7512.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7512 : (mixedCheck b7512 || distinguishes numericPairs b7512) = true := by
  rw [show mixedCheck b7512 = true from (numericMixedCheck_eq b7512).symm.trans (by decide +kernel : numericMixedCheck b7512 = true), Bool.true_or]

def b7513 : Bucket := ([4987, 348, 1247], [[8, 8, 5, 4, 3, 3, 3, 1, 1]])

private theorem hs7513 : b7513.2.all (fun w => decide (numericShortKey w = b7513.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7513 : (mixedCheck b7513 || distinguishes numericPairs b7513) = true := by
  rw [show mixedCheck b7513 = true from (numericMixedCheck_eq b7513).symm.trans (by decide +kernel : numericMixedCheck b7513 = true), Bool.true_or]

def b7514 : Bucket := ([4987, 354, 1295], [[7, 6, 6, 4, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs7514 : b7514.2.all (fun w => decide (numericShortKey w = b7514.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7514 : (mixedCheck b7514 || distinguishes numericPairs b7514) = true := by
  rw [show mixedCheck b7514 = true from (numericMixedCheck_eq b7514).symm.trans (by decide +kernel : numericMixedCheck b7514 = true), Bool.true_or]

def b7515 : Bucket := ([4987, 367, 1373], [[7, 7, 5, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7515 : b7515.2.all (fun w => decide (numericShortKey w = b7515.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7515 : (mixedCheck b7515 || distinguishes numericPairs b7515) = true := by
  rw [show mixedCheck b7515 = true from (numericMixedCheck_eq b7515).symm.trans (by decide +kernel : numericMixedCheck b7515 = true), Bool.true_or]

def b7516 : Bucket := ([4987, 376, 1454], [[9, 7, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs7516 : b7516.2.all (fun w => decide (numericShortKey w = b7516.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7516 : (mixedCheck b7516 || distinguishes numericPairs b7516) = true := by
  rw [show mixedCheck b7516 = true from (numericMixedCheck_eq b7516).symm.trans (by decide +kernel : numericMixedCheck b7516 = true), Bool.true_or]

def b7517 : Bucket := ([4989, 366, 1406], [[9, 6, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs7517 : b7517.2.all (fun w => decide (numericShortKey w = b7517.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7517 : (mixedCheck b7517 || distinguishes numericPairs b7517) = true := by
  rw [show mixedCheck b7517 = true from (numericMixedCheck_eq b7517).symm.trans (by decide +kernel : numericMixedCheck b7517 = true), Bool.true_or]

def b7518 : Bucket := ([4990, 341, 1217], [[7, 6, 5, 5, 4, 3, 2, 2, 1, 1]])

private theorem hs7518 : b7518.2.all (fun w => decide (numericShortKey w = b7518.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7518 : (mixedCheck b7518 || distinguishes numericPairs b7518) = true := by
  rw [show mixedCheck b7518 = true from (numericMixedCheck_eq b7518).symm.trans (by decide +kernel : numericMixedCheck b7518 = true), Bool.true_or]

def b7519 : Bucket := ([4990, 349, 1259], [[7, 7, 6, 4, 3, 3, 2, 2, 1, 1]])

private theorem hs7519 : b7519.2.all (fun w => decide (numericShortKey w = b7519.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7519 : (mixedCheck b7519 || distinguishes numericPairs b7519) = true := by
  rw [show mixedCheck b7519 = true from (numericMixedCheck_eq b7519).symm.trans (by decide +kernel : numericMixedCheck b7519 = true), Bool.true_or]

def b7520 : Bucket := ([4991, 351, 1287], [[8, 8, 5, 5, 4, 2, 1, 1, 1, 1]])

private theorem hs7520 : b7520.2.all (fun w => decide (numericShortKey w = b7520.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7520 : (mixedCheck b7520 || distinguishes numericPairs b7520) = true := by
  rw [show mixedCheck b7520 = true from (numericMixedCheck_eq b7520).symm.trans (by decide +kernel : numericMixedCheck b7520 = true), Bool.true_or]

def b7521 : Bucket := ([4991, 356, 1328], [[8, 5, 5, 5, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs7521 : b7521.2.all (fun w => decide (numericShortKey w = b7521.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7521 : (mixedCheck b7521 || distinguishes numericPairs b7521) = true := by
  rw [show mixedCheck b7521 = true from (numericMixedCheck_eq b7521).symm.trans (by decide +kernel : numericMixedCheck b7521 = true), Bool.true_or]

def b7522 : Bucket := ([4991, 358, 1334], [[10, 5, 4, 3, 3, 3, 3, 2, 2, 1], [10, 9, 7, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs7522 : b7522.2.all (fun w => decide (numericShortKey w = b7522.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7522 : (mixedCheck b7522 || distinguishes numericPairs b7522) = true := by
  rw [show mixedCheck b7522 = true from (numericMixedCheck_eq b7522).symm.trans (by decide +kernel : numericMixedCheck b7522 = true), Bool.true_or]

def b7523 : Bucket := ([4991, 363, 1386], [[10, 6, 5, 5, 4, 1, 1, 1, 1, 1, 1]])

private theorem hs7523 : b7523.2.all (fun w => decide (numericShortKey w = b7523.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7523 : (mixedCheck b7523 || distinguishes numericPairs b7523) = true := by
  rw [show mixedCheck b7523 = true from (numericMixedCheck_eq b7523).symm.trans (by decide +kernel : numericMixedCheck b7523 = true), Bool.true_or]

def b7524 : Bucket := ([4991, 377, 1439], [[10, 6, 6, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7524 : b7524.2.all (fun w => decide (numericShortKey w = b7524.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7524 : (mixedCheck b7524 || distinguishes numericPairs b7524) = true := by
  rw [show mixedCheck b7524 = true from (numericMixedCheck_eq b7524).symm.trans (by decide +kernel : numericMixedCheck b7524 = true), Bool.true_or]

def b7525 : Bucket := ([4992, 342, 1237], [[8, 6, 5, 5, 5, 2, 2, 1, 1, 1]])

private theorem hs7525 : b7525.2.all (fun w => decide (numericShortKey w = b7525.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7525 : (mixedCheck b7525 || distinguishes numericPairs b7525) = true := by
  rw [show mixedCheck b7525 = true from (numericMixedCheck_eq b7525).symm.trans (by decide +kernel : numericMixedCheck b7525 = true), Bool.true_or]

def b7526 : Bucket := ([4993, 373, 1398], [[9, 7, 6, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7526 : b7526.2.all (fun w => decide (numericShortKey w = b7526.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7526 : (mixedCheck b7526 || distinguishes numericPairs b7526) = true := by
  rw [show mixedCheck b7526 = true from (numericMixedCheck_eq b7526).symm.trans (by decide +kernel : numericMixedCheck b7526 = true), Bool.true_or]

def b7527 : Bucket := ([4994, 350, 1260], [[7, 6, 5, 4, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs7527 : b7527.2.all (fun w => decide (numericShortKey w = b7527.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7527 : (mixedCheck b7527 || distinguishes numericPairs b7527) = true := by
  rw [show mixedCheck b7527 = true from (numericMixedCheck_eq b7527).symm.trans (by decide +kernel : numericMixedCheck b7527 = true), Bool.true_or]

def b7528 : Bucket := ([4994, 362, 1340], [[8, 7, 4, 3, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs7528 : b7528.2.all (fun w => decide (numericShortKey w = b7528.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7528 : (mixedCheck b7528 || distinguishes numericPairs b7528) = true := by
  rw [show mixedCheck b7528 = true from (numericMixedCheck_eq b7528).symm.trans (by decide +kernel : numericMixedCheck b7528 = true), Bool.true_or]

def b7529 : Bucket := ([4995, 354, 1299], [[8, 7, 4, 4, 4, 2, 2, 2, 2, 1]])

private theorem hs7529 : b7529.2.all (fun w => decide (numericShortKey w = b7529.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7529 : (mixedCheck b7529 || distinguishes numericPairs b7529) = true := by
  rw [show mixedCheck b7529 = true from (numericMixedCheck_eq b7529).symm.trans (by decide +kernel : numericMixedCheck b7529 = true), Bool.true_or]

def b7530 : Bucket := ([4995, 363, 1338], [[8, 8, 5, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs7530 : b7530.2.all (fun w => decide (numericShortKey w = b7530.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7530 : (mixedCheck b7530 || distinguishes numericPairs b7530) = true := by
  rw [show mixedCheck b7530 = true from (numericMixedCheck_eq b7530).symm.trans (by decide +kernel : numericMixedCheck b7530 = true), Bool.true_or]

def b7531 : Bucket := ([4996, 360, 1344], [[8, 6, 4, 4, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs7531 : b7531.2.all (fun w => decide (numericShortKey w = b7531.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7531 : (mixedCheck b7531 || distinguishes numericPairs b7531) = true := by
  rw [show mixedCheck b7531 = true from (numericMixedCheck_eq b7531).symm.trans (by decide +kernel : numericMixedCheck b7531 = true), Bool.true_or]

def b7532 : Bucket := ([4996, 364, 1360], [[10, 6, 4, 4, 2, 2, 2, 2, 2, 2], [10, 10, 4, 4, 2, 2, 1, 1, 1, 1]])

private theorem hs7532 : b7532.2.all (fun w => decide (numericShortKey w = b7532.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7532 : (mixedCheck b7532 || distinguishes numericPairs b7532) = true := by
  rw [show mixedCheck b7532 = true from (numericMixedCheck_eq b7532).symm.trans (by decide +kernel : numericMixedCheck b7532 = true), Bool.true_or]

def b7533 : Bucket := ([4996, 374, 1426], [[9, 5, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7533 : b7533.2.all (fun w => decide (numericShortKey w = b7533.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7533 : (mixedCheck b7533 || distinguishes numericPairs b7533) = true := by
  rw [show mixedCheck b7533 = true from (numericMixedCheck_eq b7533).symm.trans (by decide +kernel : numericMixedCheck b7533 = true), Bool.true_or]

def b7534 : Bucket := ([4997, 347, 1256], [[8, 8, 5, 5, 4, 2, 2, 1, 1]])

private theorem hs7534 : b7534.2.all (fun w => decide (numericShortKey w = b7534.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7534 : (mixedCheck b7534 || distinguishes numericPairs b7534) = true := by
  rw [show mixedCheck b7534 = true from (numericMixedCheck_eq b7534).symm.trans (by decide +kernel : numericMixedCheck b7534 = true), Bool.true_or]

def b7535 : Bucket := ([4997, 369, 1390], [[9, 7, 5, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7535 : b7535.2.all (fun w => decide (numericShortKey w = b7535.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7535 : (mixedCheck b7535 || distinguishes numericPairs b7535) = true := by
  rw [show mixedCheck b7535 = true from (numericMixedCheck_eq b7535).symm.trans (by decide +kernel : numericMixedCheck b7535 = true), Bool.true_or]

def b7536 : Bucket := ([4998, 370, 1400], [[8, 7, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7536 : b7536.2.all (fun w => decide (numericShortKey w = b7536.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7536 : (mixedCheck b7536 || distinguishes numericPairs b7536) = true := by
  rw [show mixedCheck b7536 = true from (numericMixedCheck_eq b7536).symm.trans (by decide +kernel : numericMixedCheck b7536 = true), Bool.true_or]

def b7537 : Bucket := ([4998, 375, 1461], [[11, 6, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7537 : b7537.2.all (fun w => decide (numericShortKey w = b7537.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7537 : (mixedCheck b7537 || distinguishes numericPairs b7537) = true := by
  rw [show mixedCheck b7537 = true from (numericMixedCheck_eq b7537).symm.trans (by decide +kernel : numericMixedCheck b7537 = true), Bool.true_or]

def b7538 : Bucket := ([4999, 368, 1414], [[10, 6, 3, 3, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs7538 : b7538.2.all (fun w => decide (numericShortKey w = b7538.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7538 : (mixedCheck b7538 || distinguishes numericPairs b7538) = true := by
  rw [show mixedCheck b7538 = true from (numericMixedCheck_eq b7538).symm.trans (by decide +kernel : numericMixedCheck b7538 = true), Bool.true_or]

def b7539 : Bucket := ([5000, 369, 1414], [[9, 5, 5, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs7539 : b7539.2.all (fun w => decide (numericShortKey w = b7539.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7539 : (mixedCheck b7539 || distinguishes numericPairs b7539) = true := by
  rw [show mixedCheck b7539 = true from (numericMixedCheck_eq b7539).symm.trans (by decide +kernel : numericMixedCheck b7539 = true), Bool.true_or]

def b7540 : Bucket := ([5000, 376, 1461], [[9, 6, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs7540 : b7540.2.all (fun w => decide (numericShortKey w = b7540.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7540 : (mixedCheck b7540 || distinguishes numericPairs b7540) = true := by
  rw [show mixedCheck b7540 = true from (numericMixedCheck_eq b7540).symm.trans (by decide +kernel : numericMixedCheck b7540 = true), Bool.true_or]

def b7541 : Bucket := ([5001, 356, 1297], [[8, 7, 6, 4, 2, 2, 2, 2, 2, 1]])

private theorem hs7541 : b7541.2.all (fun w => decide (numericShortKey w = b7541.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7541 : (mixedCheck b7541 || distinguishes numericPairs b7541) = true := by
  rw [show mixedCheck b7541 = true from (numericMixedCheck_eq b7541).symm.trans (by decide +kernel : numericMixedCheck b7541 = true), Bool.true_or]

def b7542 : Bucket := ([5002, 375, 1450], [[9, 7, 5, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs7542 : b7542.2.all (fun w => decide (numericShortKey w = b7542.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7542 : (mixedCheck b7542 || distinguishes numericPairs b7542) = true := by
  rw [show mixedCheck b7542 = true from (numericMixedCheck_eq b7542).symm.trans (by decide +kernel : numericMixedCheck b7542 = true), Bool.true_or]

def b7543 : Bucket := ([5003, 360, 1334], [[7, 7, 5, 3, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs7543 : b7543.2.all (fun w => decide (numericShortKey w = b7543.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7543 : (mixedCheck b7543 || distinguishes numericPairs b7543) = true := by
  rw [show mixedCheck b7543 = true from (numericMixedCheck_eq b7543).symm.trans (by decide +kernel : numericMixedCheck b7543 = true), Bool.true_or]

def b7544 : Bucket := ([5003, 373, 1455], [[10, 5, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs7544 : b7544.2.all (fun w => decide (numericShortKey w = b7544.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7544 : (mixedCheck b7544 || distinguishes numericPairs b7544) = true := by
  rw [show mixedCheck b7544 = true from (numericMixedCheck_eq b7544).symm.trans (by decide +kernel : numericMixedCheck b7544 = true), Bool.true_or]

def b7545 : Bucket := ([5003, 374, 1442], [[10, 8, 6, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs7545 : b7545.2.all (fun w => decide (numericShortKey w = b7545.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7545 : (mixedCheck b7545 || distinguishes numericPairs b7545) = true := by
  rw [show mixedCheck b7545 = true from (numericMixedCheck_eq b7545).symm.trans (by decide +kernel : numericMixedCheck b7545 = true), Bool.true_or]

def b7546 : Bucket := ([5004, 344, 1230], [[8, 6, 6, 4, 3, 3, 3, 2, 1]])

private theorem hs7546 : b7546.2.all (fun w => decide (numericShortKey w = b7546.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7546 : (mixedCheck b7546 || distinguishes numericPairs b7546) = true := by
  rw [show mixedCheck b7546 = true from (numericMixedCheck_eq b7546).symm.trans (by decide +kernel : numericMixedCheck b7546 = true), Bool.true_or]

def b7547 : Bucket := ([5005, 341, 1225], [[8, 7, 6, 5, 4, 3, 1, 1, 1]])

private theorem hs7547 : b7547.2.all (fun w => decide (numericShortKey w = b7547.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7547 : (mixedCheck b7547 || distinguishes numericPairs b7547) = true := by
  rw [show mixedCheck b7547 = true from (numericMixedCheck_eq b7547).symm.trans (by decide +kernel : numericMixedCheck b7547 = true), Bool.true_or]

def b7548 : Bucket := ([5005, 356, 1334], [[10, 5, 4, 4, 4, 3, 3, 1, 1, 1], [10, 7, 7, 5, 2, 1, 1, 1, 1, 1]])

private theorem hs7548 : b7548.2.all (fun w => decide (numericShortKey w = b7548.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7548 : (mixedCheck b7548 || distinguishes numericPairs b7548) = true := by
  rw [show mixedCheck b7548 = true from (numericMixedCheck_eq b7548).symm.trans (by decide +kernel : numericMixedCheck b7548 = true), Bool.true_or]

def b7549 : Bucket := ([5005, 358, 1334], [[9, 9, 6, 4, 3, 1, 1, 1, 1, 1]])

private theorem hs7549 : b7549.2.all (fun w => decide (numericShortKey w = b7549.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7549 : (mixedCheck b7549 || distinguishes numericPairs b7549) = true := by
  rw [show mixedCheck b7549 = true from (numericMixedCheck_eq b7549).symm.trans (by decide +kernel : numericMixedCheck b7549 = true), Bool.true_or]

def b7550 : Bucket := ([5005, 361, 1342], [[9, 9, 4, 4, 3, 3, 1, 1, 1, 1]])

private theorem hs7550 : b7550.2.all (fun w => decide (numericShortKey w = b7550.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7550 : (mixedCheck b7550 || distinguishes numericPairs b7550) = true := by
  rw [show mixedCheck b7550 = true from (numericMixedCheck_eq b7550).symm.trans (by decide +kernel : numericMixedCheck b7550 = true), Bool.true_or]

def b7551 : Bucket := ([5005, 375, 1456], [[11, 5, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs7551 : b7551.2.all (fun w => decide (numericShortKey w = b7551.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass7551 : (mixedCheck b7551 || distinguishes numericPairs b7551) = true := by
  rw [show mixedCheck b7551 = true from (numericMixedCheck_eq b7551).symm.trans (by decide +kernel : numericMixedCheck b7551 = true), Bool.true_or]

def chunk58 : List Bucket := [b7424, b7425, b7426, b7427, b7428, b7429, b7430, b7431, b7432, b7433, b7434, b7435, b7436, b7437, b7438, b7439, b7440, b7441, b7442, b7443, b7444, b7445, b7446, b7447, b7448, b7449, b7450, b7451, b7452, b7453, b7454, b7455, b7456, b7457, b7458, b7459, b7460, b7461, b7462, b7463, b7464, b7465, b7466, b7467, b7468, b7469, b7470, b7471, b7472, b7473, b7474, b7475, b7476, b7477, b7478, b7479, b7480, b7481, b7482, b7483, b7484, b7485, b7486, b7487, b7488, b7489, b7490, b7491, b7492, b7493, b7494, b7495, b7496, b7497, b7498, b7499, b7500, b7501, b7502, b7503, b7504, b7505, b7506, b7507, b7508, b7509, b7510, b7511, b7512, b7513, b7514, b7515, b7516, b7517, b7518, b7519, b7520, b7521, b7522, b7523, b7524, b7525, b7526, b7527, b7528, b7529, b7530, b7531, b7532, b7533, b7534, b7535, b7536, b7537, b7538, b7539, b7540, b7541, b7542, b7543, b7544, b7545, b7546, b7547, b7548, b7549, b7550, b7551]

theorem chunk58_checks : chunk58.all (fun g => mixedCheck g || distinguishes numericPairs g) = true := by
  simp only [chunk58, List.all_cons, List.all_nil, Bool.true_and, pass7424, pass7425, pass7426, pass7427, pass7428, pass7429, pass7430, pass7431, pass7432, pass7433, pass7434, pass7435, pass7436, pass7437, pass7438, pass7439, pass7440, pass7441, pass7442, pass7443, pass7444, pass7445, pass7446, pass7447, pass7448, pass7449, pass7450, pass7451, pass7452, pass7453, pass7454, pass7455, pass7456, pass7457, pass7458, pass7459, pass7460, pass7461, pass7462, pass7463, pass7464, pass7465, pass7466, pass7467, pass7468, pass7469, pass7470, pass7471, pass7472, pass7473, pass7474, pass7475, pass7476, pass7477, pass7478, pass7479, pass7480, pass7481, pass7482, pass7483, pass7484, pass7485, pass7486, pass7487, pass7488, pass7489, pass7490, pass7491, pass7492, pass7493, pass7494, pass7495, pass7496, pass7497, pass7498, pass7499, pass7500, pass7501, pass7502, pass7503, pass7504, pass7505, pass7506, pass7507, pass7508, pass7509, pass7510, pass7511, pass7512, pass7513, pass7514, pass7515, pass7516, pass7517, pass7518, pass7519, pass7520, pass7521, pass7522, pass7523, pass7524, pass7525, pass7526, pass7527, pass7528, pass7529, pass7530, pass7531, pass7532, pass7533, pass7534, pass7535, pass7536, pass7537, pass7538, pass7539, pass7540, pass7541, pass7542, pass7543, pass7544, pass7545, pass7546, pass7547, pass7548, pass7549, pass7550, pass7551]

theorem chunk58_keys : chunk58.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk58, List.all_cons, List.all_nil, Bool.true_and, hs7424, hs7425, hs7426, hs7427, hs7428, hs7429, hs7430, hs7431, hs7432, hs7433, hs7434, hs7435, hs7436, hs7437, hs7438, hs7439, hs7440, hs7441, hs7442, hs7443, hs7444, hs7445, hs7446, hs7447, hs7448, hs7449, hs7450, hs7451, hs7452, hs7453, hs7454, hs7455, hs7456, hs7457, hs7458, hs7459, hs7460, hs7461, hs7462, hs7463, hs7464, hs7465, hs7466, hs7467, hs7468, hs7469, hs7470, hs7471, hs7472, hs7473, hs7474, hs7475, hs7476, hs7477, hs7478, hs7479, hs7480, hs7481, hs7482, hs7483, hs7484, hs7485, hs7486, hs7487, hs7488, hs7489, hs7490, hs7491, hs7492, hs7493, hs7494, hs7495, hs7496, hs7497, hs7498, hs7499, hs7500, hs7501, hs7502, hs7503, hs7504, hs7505, hs7506, hs7507, hs7508, hs7509, hs7510, hs7511, hs7512, hs7513, hs7514, hs7515, hs7516, hs7517, hs7518, hs7519, hs7520, hs7521, hs7522, hs7523, hs7524, hs7525, hs7526, hs7527, hs7528, hs7529, hs7530, hs7531, hs7532, hs7533, hs7534, hs7535, hs7536, hs7537, hs7538, hs7539, hs7540, hs7541, hs7542, hs7543, hs7544, hs7545, hs7546, hs7547, hs7548, hs7549, hs7550, hs7551]

end AllDiagrams.NumericCompact36
