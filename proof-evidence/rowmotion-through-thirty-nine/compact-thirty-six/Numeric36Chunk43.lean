import ListCornerPeriodComparison

import MemoKey

namespace AllDiagrams.NumericCompact36

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b5504 : Bucket := ([4012, 332, 1107], [[7, 6, 5, 5, 3, 3, 3, 2, 2]])

private theorem hs5504 : b5504.2.all (fun w => decide (numericShortKey w = b5504.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5504 : (mixedCheck b5504 || distinguishes numericPairs b5504) = true := by
  rw [show mixedCheck b5504 = true from (numericMixedCheck_eq b5504).symm.trans (by decide +kernel : numericMixedCheck b5504 = true), Bool.true_or]

def b5505 : Bucket := ([4012, 344, 1184], [[6, 5, 5, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs5505 : b5505.2.all (fun w => decide (numericShortKey w = b5505.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5505 : (mixedCheck b5505 || distinguishes numericPairs b5505) = true := by
  rw [show mixedCheck b5505 = true from (numericMixedCheck_eq b5505).symm.trans (by decide +kernel : numericMixedCheck b5505 = true), Bool.true_or]

def b5506 : Bucket := ([4012, 356, 1233], [[7, 7, 7, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5506 : b5506.2.all (fun w => decide (numericShortKey w = b5506.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5506 : (mixedCheck b5506 || distinguishes numericPairs b5506) = true := by
  rw [show mixedCheck b5506 = true from (numericMixedCheck_eq b5506).symm.trans (by decide +kernel : numericMixedCheck b5506 = true), Bool.true_or]

def b5507 : Bucket := ([4012, 376, 1366], [[11, 8, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5507 : b5507.2.all (fun w => decide (numericShortKey w = b5507.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5507 : (mixedCheck b5507 || distinguishes numericPairs b5507) = true := by
  rw [show mixedCheck b5507 = true from (numericMixedCheck_eq b5507).symm.trans (by decide +kernel : numericMixedCheck b5507 = true), Bool.true_or]

def b5508 : Bucket := ([4013, 356, 1253], [[6, 6, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5508 : b5508.2.all (fun w => decide (numericShortKey w = b5508.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5508 : (mixedCheck b5508 || distinguishes numericPairs b5508) = true := by
  rw [show mixedCheck b5508 = true from (numericMixedCheck_eq b5508).symm.trans (by decide +kernel : numericMixedCheck b5508 = true), Bool.true_or]

def b5509 : Bucket := ([4013, 380, 1394], [[12, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5509 : b5509.2.all (fun w => decide (numericShortKey w = b5509.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5509 : (mixedCheck b5509 || distinguishes numericPairs b5509) = true := by
  rw [show mixedCheck b5509 = true from (numericMixedCheck_eq b5509).symm.trans (by decide +kernel : numericMixedCheck b5509 = true), Bool.true_or]

def b5510 : Bucket := ([4014, 339, 1165], [[7, 7, 5, 5, 5, 2, 1, 1, 1, 1, 1]])

private theorem hs5510 : b5510.2.all (fun w => decide (numericShortKey w = b5510.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5510 : (mixedCheck b5510 || distinguishes numericPairs b5510) = true := by
  rw [show mixedCheck b5510 = true from (numericMixedCheck_eq b5510).symm.trans (by decide +kernel : numericMixedCheck b5510 = true), Bool.true_or]

def b5511 : Bucket := ([4014, 370, 1345], [[9, 6, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5511 : b5511.2.all (fun w => decide (numericShortKey w = b5511.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5511 : (mixedCheck b5511 || distinguishes numericPairs b5511) = true := by
  rw [show mixedCheck b5511 = true from (numericMixedCheck_eq b5511).symm.trans (by decide +kernel : numericMixedCheck b5511 = true), Bool.true_or]

def b5512 : Bucket := ([4015, 369, 1351], [[10, 7, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5512 : b5512.2.all (fun w => decide (numericShortKey w = b5512.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5512 : (mixedCheck b5512 || distinguishes numericPairs b5512) = true := by
  rw [show mixedCheck b5512 = true from (numericMixedCheck_eq b5512).symm.trans (by decide +kernel : numericMixedCheck b5512 = true), Bool.true_or]

def b5513 : Bucket := ([4016, 334, 1112], [[7, 6, 6, 4, 3, 3, 3, 2, 2]])

private theorem hs5513 : b5513.2.all (fun w => decide (numericShortKey w = b5513.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5513 : (mixedCheck b5513 || distinguishes numericPairs b5513) = true := by
  rw [show mixedCheck b5513 = true from (numericMixedCheck_eq b5513).symm.trans (by decide +kernel : numericMixedCheck b5513 = true), Bool.true_or]

def b5514 : Bucket := ([4016, 359, 1268], [[10, 6, 4, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs5514 : b5514.2.all (fun w => decide (numericShortKey w = b5514.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5514 : (mixedCheck b5514 || distinguishes numericPairs b5514) = true := by
  rw [show mixedCheck b5514 = true from (numericMixedCheck_eq b5514).symm.trans (by decide +kernel : numericMixedCheck b5514 = true), Bool.true_or]

def b5515 : Bucket := ([4017, 330, 1120], [[8, 5, 5, 5, 5, 3, 2, 2, 1]])

private theorem hs5515 : b5515.2.all (fun w => decide (numericShortKey w = b5515.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5515 : (mixedCheck b5515 || distinguishes numericPairs b5515) = true := by
  rw [show mixedCheck b5515 = true from (numericMixedCheck_eq b5515).symm.trans (by decide +kernel : numericMixedCheck b5515 = true), Bool.true_or]

def b5516 : Bucket := ([4017, 348, 1240], [[8, 6, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs5516 : b5516.2.all (fun w => decide (numericShortKey w = b5516.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5516 : (mixedCheck b5516 || distinguishes numericPairs b5516) = true := by
  rw [show mixedCheck b5516 = true from (numericMixedCheck_eq b5516).symm.trans (by decide +kernel : numericMixedCheck b5516 = true), Bool.true_or]

def b5517 : Bucket := ([4017, 350, 1217], [[6, 5, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5517 : b5517.2.all (fun w => decide (numericShortKey w = b5517.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5517 : (mixedCheck b5517 || distinguishes numericPairs b5517) = true := by
  rw [show mixedCheck b5517 = true from (numericMixedCheck_eq b5517).symm.trans (by decide +kernel : numericMixedCheck b5517 = true), Bool.true_or]

def b5518 : Bucket := ([4017, 351, 1224], [[6, 5, 5, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5518 : b5518.2.all (fun w => decide (numericShortKey w = b5518.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5518 : (mixedCheck b5518 || distinguishes numericPairs b5518) = true := by
  rw [show mixedCheck b5518 = true from (numericMixedCheck_eq b5518).symm.trans (by decide +kernel : numericMixedCheck b5518 = true), Bool.true_or]

def b5519 : Bucket := ([4018, 338, 1160], [[7, 6, 6, 4, 4, 4, 1, 1, 1, 1, 1]])

private theorem hs5519 : b5519.2.all (fun w => decide (numericShortKey w = b5519.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5519 : (mixedCheck b5519 || distinguishes numericPairs b5519) = true := by
  rw [show mixedCheck b5519 = true from (numericMixedCheck_eq b5519).symm.trans (by decide +kernel : numericMixedCheck b5519 = true), Bool.true_or]

def b5520 : Bucket := ([4018, 370, 1313], [[9, 7, 6, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5520 : b5520.2.all (fun w => decide (numericShortKey w = b5520.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5520 : (mixedCheck b5520 || distinguishes numericPairs b5520) = true := by
  rw [show mixedCheck b5520 = true from (numericMixedCheck_eq b5520).symm.trans (by decide +kernel : numericMixedCheck b5520 = true), Bool.true_or]

def b5521 : Bucket := ([4019, 342, 1186], [[6, 5, 4, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs5521 : b5521.2.all (fun w => decide (numericShortKey w = b5521.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5521 : (mixedCheck b5521 || distinguishes numericPairs b5521) = true := by
  rw [show mixedCheck b5521 = true from (numericMixedCheck_eq b5521).symm.trans (by decide +kernel : numericMixedCheck b5521 = true), Bool.true_or]

def b5522 : Bucket := ([4019, 351, 1226], [[6, 5, 5, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs5522 : b5522.2.all (fun w => decide (numericShortKey w = b5522.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5522 : (mixedCheck b5522 || distinguishes numericPairs b5522) = true := by
  rw [show mixedCheck b5522 = true from (numericMixedCheck_eq b5522).symm.trans (by decide +kernel : numericMixedCheck b5522 = true), Bool.true_or]

def b5523 : Bucket := ([4020, 378, 1368], [[11, 8, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5523 : b5523.2.all (fun w => decide (numericShortKey w = b5523.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5523 : (mixedCheck b5523 || distinguishes numericPairs b5523) = true := by
  rw [show mixedCheck b5523 = true from (numericMixedCheck_eq b5523).symm.trans (by decide +kernel : numericMixedCheck b5523 = true), Bool.true_or]

def b5524 : Bucket := ([4021, 357, 1259], [[8, 8, 7, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5524 : b5524.2.all (fun w => decide (numericShortKey w = b5524.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5524 : (mixedCheck b5524 || distinguishes numericPairs b5524) = true := by
  rw [show mixedCheck b5524 = true from (numericMixedCheck_eq b5524).symm.trans (by decide +kernel : numericMixedCheck b5524 = true), Bool.true_or]

def b5525 : Bucket := ([4023, 327, 1093], [[8, 6, 5, 5, 5, 3, 2, 2], [8, 8, 6, 5, 5, 2, 1, 1]])

private theorem hs5525 : b5525.2.all (fun w => decide (numericShortKey w = b5525.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5525 : (mixedCheck b5525 || distinguishes numericPairs b5525) = true := by
  rw [show mixedCheck b5525 = true from (numericMixedCheck_eq b5525).symm.trans (by decide +kernel : numericMixedCheck b5525 = true), Bool.true_or]

def b5526 : Bucket := ([4023, 347, 1194], [[6, 6, 6, 4, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs5526 : b5526.2.all (fun w => decide (numericShortKey w = b5526.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5526 : (mixedCheck b5526 || distinguishes numericPairs b5526) = true := by
  rw [show mixedCheck b5526 = true from (numericMixedCheck_eq b5526).symm.trans (by decide +kernel : numericMixedCheck b5526 = true), Bool.true_or]

def b5527 : Bucket := ([4023, 357, 1264], [[8, 8, 3, 3, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs5527 : b5527.2.all (fun w => decide (numericShortKey w = b5527.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5527 : (mixedCheck b5527 || distinguishes numericPairs b5527) = true := by
  rw [show mixedCheck b5527 = true from (numericMixedCheck_eq b5527).symm.trans (by decide +kernel : numericMixedCheck b5527 = true), Bool.true_or]

def b5528 : Bucket := ([4024, 329, 1112], [[7, 5, 5, 5, 4, 4, 2, 2, 1, 1]])

private theorem hs5528 : b5528.2.all (fun w => decide (numericShortKey w = b5528.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5528 : (mixedCheck b5528 || distinguishes numericPairs b5528) = true := by
  rw [show mixedCheck b5528 = true from (numericMixedCheck_eq b5528).symm.trans (by decide +kernel : numericMixedCheck b5528 = true), Bool.true_or]

def b5529 : Bucket := ([4024, 349, 1243], [[9, 5, 3, 3, 3, 3, 3, 2, 2, 2, 1]])

private theorem hs5529 : b5529.2.all (fun w => decide (numericShortKey w = b5529.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5529 : (mixedCheck b5529 || distinguishes numericPairs b5529) = true := by
  rw [show mixedCheck b5529 = true from (numericMixedCheck_eq b5529).symm.trans (by decide +kernel : numericMixedCheck b5529 = true), Bool.true_or]

def b5530 : Bucket := ([4024, 350, 1215], [[6, 6, 6, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs5530 : b5530.2.all (fun w => decide (numericShortKey w = b5530.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5530 : (mixedCheck b5530 || distinguishes numericPairs b5530) = true := by
  rw [show mixedCheck b5530 = true from (numericMixedCheck_eq b5530).symm.trans (by decide +kernel : numericMixedCheck b5530 = true), Bool.true_or]

def b5531 : Bucket := ([4024, 350, 1247], [[7, 6, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs5531 : b5531.2.all (fun w => decide (numericShortKey w = b5531.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5531 : (mixedCheck b5531 || distinguishes numericPairs b5531) = true := by
  rw [show mixedCheck b5531 = true from (numericMixedCheck_eq b5531).symm.trans (by decide +kernel : numericMixedCheck b5531 = true), Bool.true_or]

def b5532 : Bucket := ([4024, 376, 1386], [[12, 7, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5532 : b5532.2.all (fun w => decide (numericShortKey w = b5532.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5532 : (mixedCheck b5532 || distinguishes numericPairs b5532) = true := by
  rw [show mixedCheck b5532 = true from (numericMixedCheck_eq b5532).symm.trans (by decide +kernel : numericMixedCheck b5532 = true), Bool.true_or]

def b5533 : Bucket := ([4025, 328, 1101], [[7, 7, 5, 5, 5, 3, 2, 1, 1]])

private theorem hs5533 : b5533.2.all (fun w => decide (numericShortKey w = b5533.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5533 : (mixedCheck b5533 || distinguishes numericPairs b5533) = true := by
  rw [show mixedCheck b5533 = true from (numericMixedCheck_eq b5533).symm.trans (by decide +kernel : numericMixedCheck b5533 = true), Bool.true_or]

def b5534 : Bucket := ([4025, 351, 1228], [[9, 5, 5, 5, 2, 2, 2, 2, 2, 2]])

private theorem hs5534 : b5534.2.all (fun w => decide (numericShortKey w = b5534.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5534 : (mixedCheck b5534 || distinguishes numericPairs b5534) = true := by
  rw [show mixedCheck b5534 = true from (numericMixedCheck_eq b5534).symm.trans (by decide +kernel : numericMixedCheck b5534 = true), Bool.true_or]

def b5535 : Bucket := ([4025, 359, 1313], [[9, 4, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs5535 : b5535.2.all (fun w => decide (numericShortKey w = b5535.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5535 : (mixedCheck b5535 || distinguishes numericPairs b5535) = true := by
  rw [show mixedCheck b5535 = true from (numericMixedCheck_eq b5535).symm.trans (by decide +kernel : numericMixedCheck b5535 = true), Bool.true_or]

def b5536 : Bucket := ([4025, 360, 1313], [[8, 4, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5536 : b5536.2.all (fun w => decide (numericShortKey w = b5536.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5536 : (mixedCheck b5536 || distinguishes numericPairs b5536) = true := by
  rw [show mixedCheck b5536 = true from (numericMixedCheck_eq b5536).symm.trans (by decide +kernel : numericMixedCheck b5536 = true), Bool.true_or]

def b5537 : Bucket := ([4025, 365, 1306], [[8, 8, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs5537 : b5537.2.all (fun w => decide (numericShortKey w = b5537.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5537 : (mixedCheck b5537 || distinguishes numericPairs b5537) = true := by
  rw [show mixedCheck b5537 = true from (numericMixedCheck_eq b5537).symm.trans (by decide +kernel : numericMixedCheck b5537 = true), Bool.true_or]

def b5538 : Bucket := ([4025, 373, 1392], [[12, 4, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1], [12, 6, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5538 : b5538.2.all (fun w => decide (numericShortKey w = b5538.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5538 : (mixedCheck b5538 || distinguishes numericPairs b5538) = true := by
  rw [show mixedCheck b5538 = true from (numericMixedCheck_eq b5538).symm.trans (by decide +kernel : numericMixedCheck b5538 = true), Bool.true_or]

def b5539 : Bucket := ([4025, 374, 1359], [[10, 6, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5539 : b5539.2.all (fun w => decide (numericShortKey w = b5539.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5539 : (mixedCheck b5539 || distinguishes numericPairs b5539) = true := by
  rw [show mixedCheck b5539 = true from (numericMixedCheck_eq b5539).symm.trans (by decide +kernel : numericMixedCheck b5539 = true), Bool.true_or]

def b5540 : Bucket := ([4025, 378, 1414], [[11, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5540 : b5540.2.all (fun w => decide (numericShortKey w = b5540.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5540 : (mixedCheck b5540 || distinguishes numericPairs b5540) = true := by
  rw [show mixedCheck b5540 = true from (numericMixedCheck_eq b5540).symm.trans (by decide +kernel : numericMixedCheck b5540 = true), Bool.true_or]

def b5541 : Bucket := ([4025, 379, 1386], [[12, 8, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5541 : b5541.2.all (fun w => decide (numericShortKey w = b5541.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5541 : (mixedCheck b5541 || distinguishes numericPairs b5541) = true := by
  rw [show mixedCheck b5541 = true from (numericMixedCheck_eq b5541).symm.trans (by decide +kernel : numericMixedCheck b5541 = true), Bool.true_or]

def b5542 : Bucket := ([4025, 381, 1426], [[12, 6, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5542 : b5542.2.all (fun w => decide (numericShortKey w = b5542.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5542 : (mixedCheck b5542 || distinguishes numericPairs b5542) = true := by
  rw [show mixedCheck b5542 = true from (numericMixedCheck_eq b5542).symm.trans (by decide +kernel : numericMixedCheck b5542 = true), Bool.true_or]

def b5543 : Bucket := ([4027, 376, 1387], [[10, 6, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5543 : b5543.2.all (fun w => decide (numericShortKey w = b5543.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5543 : (mixedCheck b5543 || distinguishes numericPairs b5543) = true := by
  rw [show mixedCheck b5543 = true from (numericMixedCheck_eq b5543).symm.trans (by decide +kernel : numericMixedCheck b5543 = true), Bool.true_or]

def b5544 : Bucket := ([4028, 335, 1150], [[7, 5, 5, 3, 3, 3, 3, 3, 2, 1, 1]])

private theorem hs5544 : b5544.2.all (fun w => decide (numericShortKey w = b5544.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5544 : (mixedCheck b5544 || distinguishes numericPairs b5544) = true := by
  rw [show mixedCheck b5544 = true from (numericMixedCheck_eq b5544).symm.trans (by decide +kernel : numericMixedCheck b5544 = true), Bool.true_or]

def b5545 : Bucket := ([4028, 336, 1130], [[8, 6, 6, 3, 3, 3, 3, 3, 1]])

private theorem hs5545 : b5545.2.all (fun w => decide (numericShortKey w = b5545.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5545 : (mixedCheck b5545 || distinguishes numericPairs b5545) = true := by
  rw [show mixedCheck b5545 = true from (numericMixedCheck_eq b5545).symm.trans (by decide +kernel : numericMixedCheck b5545 = true), Bool.true_or]

def b5546 : Bucket := ([4028, 357, 1246], [[7, 5, 5, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5546 : b5546.2.all (fun w => decide (numericShortKey w = b5546.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5546 : (mixedCheck b5546 || distinguishes numericPairs b5546) = true := by
  rw [show mixedCheck b5546 = true from (numericMixedCheck_eq b5546).symm.trans (by decide +kernel : numericMixedCheck b5546 = true), Bool.true_or]

def b5547 : Bucket := ([4029, 347, 1209], [[6, 6, 5, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs5547 : b5547.2.all (fun w => decide (numericShortKey w = b5547.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5547 : (mixedCheck b5547 || distinguishes numericPairs b5547) = true := by
  rw [show mixedCheck b5547 = true from (numericMixedCheck_eq b5547).symm.trans (by decide +kernel : numericMixedCheck b5547 = true), Bool.true_or]

def b5548 : Bucket := ([4029, 383, 1429], [[13, 5, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5548 : b5548.2.all (fun w => decide (numericShortKey w = b5548.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5548 : (mixedCheck b5548 || distinguishes numericPairs b5548) = true := by
  rw [show mixedCheck b5548 = true from (numericMixedCheck_eq b5548).symm.trans (by decide +kernel : numericMixedCheck b5548 = true), Bool.true_or]

def b5549 : Bucket := ([4030, 338, 1163], [[9, 5, 4, 4, 3, 3, 3, 3, 2], [9, 9, 8, 4, 2, 1, 1, 1, 1]])

private theorem hs5549 : b5549.2.all (fun w => decide (numericShortKey w = b5549.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5549 : (mixedCheck b5549 || distinguishes numericPairs b5549) = true := by
  rw [show mixedCheck b5549 = true from (numericMixedCheck_eq b5549).symm.trans (by decide +kernel : numericMixedCheck b5549 = true), Bool.true_or]

def b5550 : Bucket := ([4030, 351, 1212], [[6, 5, 5, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5550 : b5550.2.all (fun w => decide (numericShortKey w = b5550.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5550 : (mixedCheck b5550 || distinguishes numericPairs b5550) = true := by
  rw [show mixedCheck b5550 = true from (numericMixedCheck_eq b5550).symm.trans (by decide +kernel : numericMixedCheck b5550 = true), Bool.true_or]

def b5551 : Bucket := ([4030, 363, 1276], [[9, 9, 4, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs5551 : b5551.2.all (fun w => decide (numericShortKey w = b5551.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5551 : (mixedCheck b5551 || distinguishes numericPairs b5551) = true := by
  rw [show mixedCheck b5551 = true from (numericMixedCheck_eq b5551).symm.trans (by decide +kernel : numericMixedCheck b5551 = true), Bool.true_or]

def b5552 : Bucket := ([4030, 363, 1327], [[9, 5, 5, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs5552 : b5552.2.all (fun w => decide (numericShortKey w = b5552.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5552 : (mixedCheck b5552 || distinguishes numericPairs b5552) = true := by
  rw [show mixedCheck b5552 = true from (numericMixedCheck_eq b5552).symm.trans (by decide +kernel : numericMixedCheck b5552 = true), Bool.true_or]

def b5553 : Bucket := ([4031, 334, 1130], [[7, 6, 5, 3, 3, 3, 3, 3, 2, 1]])

private theorem hs5553 : b5553.2.all (fun w => decide (numericShortKey w = b5553.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5553 : (mixedCheck b5553 || distinguishes numericPairs b5553) = true := by
  rw [show mixedCheck b5553 = true from (numericMixedCheck_eq b5553).symm.trans (by decide +kernel : numericMixedCheck b5553 = true), Bool.true_or]

def b5554 : Bucket := ([4031, 363, 1297], [[8, 8, 5, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs5554 : b5554.2.all (fun w => decide (numericShortKey w = b5554.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5554 : (mixedCheck b5554 || distinguishes numericPairs b5554) = true := by
  rw [show mixedCheck b5554 = true from (numericMixedCheck_eq b5554).symm.trans (by decide +kernel : numericMixedCheck b5554 = true), Bool.true_or]

def b5555 : Bucket := ([4031, 374, 1344], [[10, 9, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5555 : b5555.2.all (fun w => decide (numericShortKey w = b5555.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5555 : (mixedCheck b5555 || distinguishes numericPairs b5555) = true := by
  rw [show mixedCheck b5555 = true from (numericMixedCheck_eq b5555).symm.trans (by decide +kernel : numericMixedCheck b5555 = true), Bool.true_or]

def b5556 : Bucket := ([4032, 336, 1146], [[6, 5, 5, 4, 4, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs5556 : b5556.2.all (fun w => decide (numericShortKey w = b5556.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5556 : (mixedCheck b5556 || distinguishes numericPairs b5556) = true := by
  rw [show mixedCheck b5556 = true from (numericMixedCheck_eq b5556).symm.trans (by decide +kernel : numericMixedCheck b5556 = true), Bool.true_or]

def b5557 : Bucket := ([4032, 348, 1203], [[6, 5, 5, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs5557 : b5557.2.all (fun w => decide (numericShortKey w = b5557.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5557 : (mixedCheck b5557 || distinguishes numericPairs b5557) = true := by
  rw [show mixedCheck b5557 = true from (numericMixedCheck_eq b5557).symm.trans (by decide +kernel : numericMixedCheck b5557 = true), Bool.true_or]

def b5558 : Bucket := ([4032, 369, 1347], [[11, 5, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs5558 : b5558.2.all (fun w => decide (numericShortKey w = b5558.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5558 : (mixedCheck b5558 || distinguishes numericPairs b5558) = true := by
  rw [show mixedCheck b5558 = true from (numericMixedCheck_eq b5558).symm.trans (by decide +kernel : numericMixedCheck b5558 = true), Bool.true_or]

def b5559 : Bucket := ([4032, 372, 1389], [[11, 4, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5559 : b5559.2.all (fun w => decide (numericShortKey w = b5559.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5559 : (mixedCheck b5559 || distinguishes numericPairs b5559) = true := by
  rw [show mixedCheck b5559 = true from (numericMixedCheck_eq b5559).symm.trans (by decide +kernel : numericMixedCheck b5559 = true), Bool.true_or]

def b5560 : Bucket := ([4033, 325, 1080], [[7, 6, 6, 5, 4, 4, 2, 1, 1]])

private theorem hs5560 : b5560.2.all (fun w => decide (numericShortKey w = b5560.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5560 : (mixedCheck b5560 || distinguishes numericPairs b5560) = true := by
  rw [show mixedCheck b5560 = true from (numericMixedCheck_eq b5560).symm.trans (by decide +kernel : numericMixedCheck b5560 = true), Bool.true_or]

def b5561 : Bucket := ([4033, 328, 1106], [[7, 5, 5, 4, 4, 3, 3, 3, 1, 1]])

private theorem hs5561 : b5561.2.all (fun w => decide (numericShortKey w = b5561.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5561 : (mixedCheck b5561 || distinguishes numericPairs b5561) = true := by
  rw [show mixedCheck b5561 = true from (numericMixedCheck_eq b5561).symm.trans (by decide +kernel : numericMixedCheck b5561 = true), Bool.true_or]

def b5562 : Bucket := ([4033, 330, 1113], [[7, 5, 5, 4, 3, 3, 3, 3, 2, 1]])

private theorem hs5562 : b5562.2.all (fun w => decide (numericShortKey w = b5562.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5562 : (mixedCheck b5562 || distinguishes numericPairs b5562) = true := by
  rw [show mixedCheck b5562 = true from (numericMixedCheck_eq b5562).symm.trans (by decide +kernel : numericMixedCheck b5562 = true), Bool.true_or]

def b5563 : Bucket := ([4033, 344, 1170], [[7, 7, 7, 3, 3, 3, 2, 2, 1, 1]])

private theorem hs5563 : b5563.2.all (fun w => decide (numericShortKey w = b5563.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5563 : (mixedCheck b5563 || distinguishes numericPairs b5563) = true := by
  rw [show mixedCheck b5563 = true from (numericMixedCheck_eq b5563).symm.trans (by decide +kernel : numericMixedCheck b5563 = true), Bool.true_or]

def b5564 : Bucket := ([4033, 346, 1232], [[8, 5, 3, 3, 3, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs5564 : b5564.2.all (fun w => decide (numericShortKey w = b5564.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5564 : (mixedCheck b5564 || distinguishes numericPairs b5564) = true := by
  rw [show mixedCheck b5564 = true from (numericMixedCheck_eq b5564).symm.trans (by decide +kernel : numericMixedCheck b5564 = true), Bool.true_or]

def b5565 : Bucket := ([4033, 370, 1328], [[8, 8, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5565 : b5565.2.all (fun w => decide (numericShortKey w = b5565.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5565 : (mixedCheck b5565 || distinguishes numericPairs b5565) = true := by
  rw [show mixedCheck b5565 = true from (numericMixedCheck_eq b5565).symm.trans (by decide +kernel : numericMixedCheck b5565 = true), Bool.true_or]

def b5566 : Bucket := ([4034, 333, 1105], [[8, 7, 5, 4, 3, 3, 3, 3], [8, 8, 8, 4, 3, 2, 2, 1]])

private theorem hs5566 : b5566.2.all (fun w => decide (numericShortKey w = b5566.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5566 : (mixedCheck b5566 || distinguishes numericPairs b5566) = true := by
  rw [show mixedCheck b5566 = true from (numericMixedCheck_eq b5566).symm.trans (by decide +kernel : numericMixedCheck b5566 = true), Bool.true_or]

def b5567 : Bucket := ([4034, 340, 1193], [[8, 5, 5, 5, 4, 4, 1, 1, 1, 1, 1]])

private theorem hs5567 : b5567.2.all (fun w => decide (numericShortKey w = b5567.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5567 : (mixedCheck b5567 || distinguishes numericPairs b5567) = true := by
  rw [show mixedCheck b5567 = true from (numericMixedCheck_eq b5567).symm.trans (by decide +kernel : numericMixedCheck b5567 = true), Bool.true_or]

def b5568 : Bucket := ([4034, 349, 1207], [[8, 7, 6, 6, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5568 : b5568.2.all (fun w => decide (numericShortKey w = b5568.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5568 : (mixedCheck b5568 || distinguishes numericPairs b5568) = true := by
  rw [show mixedCheck b5568 = true from (numericMixedCheck_eq b5568).symm.trans (by decide +kernel : numericMixedCheck b5568 = true), Bool.true_or]

def b5569 : Bucket := ([4034, 359, 1274], [[8, 7, 5, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs5569 : b5569.2.all (fun w => decide (numericShortKey w = b5569.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5569 : (mixedCheck b5569 || distinguishes numericPairs b5569) = true := by
  rw [show mixedCheck b5569 = true from (numericMixedCheck_eq b5569).symm.trans (by decide +kernel : numericMixedCheck b5569 = true), Bool.true_or]

def b5570 : Bucket := ([4034, 369, 1314], [[8, 7, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5570 : b5570.2.all (fun w => decide (numericShortKey w = b5570.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5570 : (mixedCheck b5570 || distinguishes numericPairs b5570) = true := by
  rw [show mixedCheck b5570 = true from (numericMixedCheck_eq b5570).symm.trans (by decide +kernel : numericMixedCheck b5570 = true), Bool.true_or]

def b5571 : Bucket := ([4034, 374, 1393], [[11, 6, 6, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5571 : b5571.2.all (fun w => decide (numericShortKey w = b5571.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5571 : (mixedCheck b5571 || distinguishes numericPairs b5571) = true := by
  rw [show mixedCheck b5571 = true from (numericMixedCheck_eq b5571).symm.trans (by decide +kernel : numericMixedCheck b5571 = true), Bool.true_or]

def b5572 : Bucket := ([4035, 339, 1148], [[8, 8, 8, 4, 2, 2, 2, 1, 1]])

private theorem hs5572 : b5572.2.all (fun w => decide (numericShortKey w = b5572.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5572 : (mixedCheck b5572 || distinguishes numericPairs b5572) = true := by
  rw [show mixedCheck b5572 = true from (numericMixedCheck_eq b5572).symm.trans (by decide +kernel : numericMixedCheck b5572 = true), Bool.true_or]

def b5573 : Bucket := ([4035, 345, 1176], [[7, 6, 5, 5, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs5573 : b5573.2.all (fun w => decide (numericShortKey w = b5573.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5573 : (mixedCheck b5573 || distinguishes numericPairs b5573) = true := by
  rw [show mixedCheck b5573 = true from (numericMixedCheck_eq b5573).symm.trans (by decide +kernel : numericMixedCheck b5573 = true), Bool.true_or]

def b5574 : Bucket := ([4035, 346, 1195], [[7, 6, 4, 4, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs5574 : b5574.2.all (fun w => decide (numericShortKey w = b5574.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5574 : (mixedCheck b5574 || distinguishes numericPairs b5574) = true := by
  rw [show mixedCheck b5574 = true from (numericMixedCheck_eq b5574).symm.trans (by decide +kernel : numericMixedCheck b5574 = true), Bool.true_or]

def b5575 : Bucket := ([4035, 347, 1201], [[8, 5, 5, 4, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs5575 : b5575.2.all (fun w => decide (numericShortKey w = b5575.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5575 : (mixedCheck b5575 || distinguishes numericPairs b5575) = true := by
  rw [show mixedCheck b5575 = true from (numericMixedCheck_eq b5575).symm.trans (by decide +kernel : numericMixedCheck b5575 = true), Bool.true_or]

def b5576 : Bucket := ([4035, 353, 1260], [[7, 4, 4, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5576 : b5576.2.all (fun w => decide (numericShortKey w = b5576.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5576 : (mixedCheck b5576 || distinguishes numericPairs b5576) = true := by
  rw [show mixedCheck b5576 = true from (numericMixedCheck_eq b5576).symm.trans (by decide +kernel : numericMixedCheck b5576 = true), Bool.true_or]

def b5577 : Bucket := ([4035, 383, 1432], [[13, 5, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5577 : b5577.2.all (fun w => decide (numericShortKey w = b5577.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5577 : (mixedCheck b5577 || distinguishes numericPairs b5577) = true := by
  rw [show mixedCheck b5577 = true from (numericMixedCheck_eq b5577).symm.trans (by decide +kernel : numericMixedCheck b5577 = true), Bool.true_or]

def b5578 : Bucket := ([4036, 356, 1256], [[9, 8, 7, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs5578 : b5578.2.all (fun w => decide (numericShortKey w = b5578.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5578 : (mixedCheck b5578 || distinguishes numericPairs b5578) = true := by
  rw [show mixedCheck b5578 = true from (numericMixedCheck_eq b5578).symm.trans (by decide +kernel : numericMixedCheck b5578 = true), Bool.true_or]

def b5579 : Bucket := ([4036, 373, 1348], [[9, 8, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5579 : b5579.2.all (fun w => decide (numericShortKey w = b5579.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5579 : (mixedCheck b5579 || distinguishes numericPairs b5579) = true := by
  rw [show mixedCheck b5579 = true from (numericMixedCheck_eq b5579).symm.trans (by decide +kernel : numericMixedCheck b5579 = true), Bool.true_or]

def b5580 : Bucket := ([4037, 334, 1121], [[7, 7, 7, 5, 3, 3, 2, 1, 1]])

private theorem hs5580 : b5580.2.all (fun w => decide (numericShortKey w = b5580.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5580 : (mixedCheck b5580 || distinguishes numericPairs b5580) = true := by
  rw [show mixedCheck b5580 = true from (numericMixedCheck_eq b5580).symm.trans (by decide +kernel : numericMixedCheck b5580 = true), Bool.true_or]

def b5581 : Bucket := ([4037, 371, 1374], [[10, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5581 : b5581.2.all (fun w => decide (numericShortKey w = b5581.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5581 : (mixedCheck b5581 || distinguishes numericPairs b5581) = true := by
  rw [show mixedCheck b5581 = true from (numericMixedCheck_eq b5581).symm.trans (by decide +kernel : numericMixedCheck b5581 = true), Bool.true_or]

def b5582 : Bucket := ([4039, 330, 1118], [[8, 5, 5, 4, 4, 3, 3, 3, 1]])

private theorem hs5582 : b5582.2.all (fun w => decide (numericShortKey w = b5582.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5582 : (mixedCheck b5582 || distinguishes numericPairs b5582) = true := by
  rw [show mixedCheck b5582 = true from (numericMixedCheck_eq b5582).symm.trans (by decide +kernel : numericMixedCheck b5582 = true), Bool.true_or]

def b5583 : Bucket := ([4039, 361, 1308], [[8, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5583 : b5583.2.all (fun w => decide (numericShortKey w = b5583.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5583 : (mixedCheck b5583 || distinguishes numericPairs b5583) = true := by
  rw [show mixedCheck b5583 = true from (numericMixedCheck_eq b5583).symm.trans (by decide +kernel : numericMixedCheck b5583 = true), Bool.true_or]

def b5584 : Bucket := ([4039, 365, 1265], [[8, 6, 6, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5584 : b5584.2.all (fun w => decide (numericShortKey w = b5584.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5584 : (mixedCheck b5584 || distinguishes numericPairs b5584) = true := by
  rw [show mixedCheck b5584 = true from (numericMixedCheck_eq b5584).symm.trans (by decide +kernel : numericMixedCheck b5584 = true), Bool.true_or]

def b5585 : Bucket := ([4040, 326, 1080], [[7, 6, 5, 4, 4, 3, 3, 3, 1]])

private theorem hs5585 : b5585.2.all (fun w => decide (numericShortKey w = b5585.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5585 : (mixedCheck b5585 || distinguishes numericPairs b5585) = true := by
  rw [show mixedCheck b5585 = true from (numericMixedCheck_eq b5585).symm.trans (by decide +kernel : numericMixedCheck b5585 = true), Bool.true_or]

def b5586 : Bucket := ([4040, 368, 1349], [[9, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5586 : b5586.2.all (fun w => decide (numericShortKey w = b5586.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5586 : (mixedCheck b5586 || distinguishes numericPairs b5586) = true := by
  rw [show mixedCheck b5586 = true from (numericMixedCheck_eq b5586).symm.trans (by decide +kernel : numericMixedCheck b5586 = true), Bool.true_or]

def b5587 : Bucket := ([4040, 369, 1328], [[9, 5, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5587 : b5587.2.all (fun w => decide (numericShortKey w = b5587.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5587 : (mixedCheck b5587 || distinguishes numericPairs b5587) = true := by
  rw [show mixedCheck b5587 = true from (numericMixedCheck_eq b5587).symm.trans (by decide +kernel : numericMixedCheck b5587 = true), Bool.true_or]

def b5588 : Bucket := ([4041, 334, 1130], [[7, 5, 5, 4, 3, 3, 3, 2, 2, 2]])

private theorem hs5588 : b5588.2.all (fun w => decide (numericShortKey w = b5588.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5588 : (mixedCheck b5588 || distinguishes numericPairs b5588) = true := by
  rw [show mixedCheck b5588 = true from (numericMixedCheck_eq b5588).symm.trans (by decide +kernel : numericMixedCheck b5588 = true), Bool.true_or]

def b5589 : Bucket := ([4041, 340, 1179], [[8, 7, 7, 5, 4, 1, 1, 1, 1, 1]])

private theorem hs5589 : b5589.2.all (fun w => decide (numericShortKey w = b5589.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5589 : (mixedCheck b5589 || distinguishes numericPairs b5589) = true := by
  rw [show mixedCheck b5589 = true from (numericMixedCheck_eq b5589).symm.trans (by decide +kernel : numericMixedCheck b5589 = true), Bool.true_or]

def b5590 : Bucket := ([4041, 360, 1288], [[10, 10, 6, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs5590 : b5590.2.all (fun w => decide (numericShortKey w = b5590.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5590 : (mixedCheck b5590 || distinguishes numericPairs b5590) = true := by
  rw [show mixedCheck b5590 = true from (numericMixedCheck_eq b5590).symm.trans (by decide +kernel : numericMixedCheck b5590 = true), Bool.true_or]

def b5591 : Bucket := ([4041, 363, 1308], [[10, 8, 7, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5591 : b5591.2.all (fun w => decide (numericShortKey w = b5591.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5591 : (mixedCheck b5591 || distinguishes numericPairs b5591) = true := by
  rw [show mixedCheck b5591 = true from (numericMixedCheck_eq b5591).symm.trans (by decide +kernel : numericMixedCheck b5591 = true), Bool.true_or]

def b5592 : Bucket := ([4041, 366, 1318], [[8, 8, 6, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs5592 : b5592.2.all (fun w => decide (numericShortKey w = b5592.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5592 : (mixedCheck b5592 || distinguishes numericPairs b5592) = true := by
  rw [show mixedCheck b5592 = true from (numericMixedCheck_eq b5592).symm.trans (by decide +kernel : numericMixedCheck b5592 = true), Bool.true_or]

def b5593 : Bucket := ([4041, 369, 1312], [[8, 8, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5593 : b5593.2.all (fun w => decide (numericShortKey w = b5593.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5593 : (mixedCheck b5593 || distinguishes numericPairs b5593) = true := by
  rw [show mixedCheck b5593 = true from (numericMixedCheck_eq b5593).symm.trans (by decide +kernel : numericMixedCheck b5593 = true), Bool.true_or]

def b5594 : Bucket := ([4043, 345, 1187], [[6, 6, 5, 5, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs5594 : b5594.2.all (fun w => decide (numericShortKey w = b5594.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5594 : (mixedCheck b5594 || distinguishes numericPairs b5594) = true := by
  rw [show mixedCheck b5594 = true from (numericMixedCheck_eq b5594).symm.trans (by decide +kernel : numericMixedCheck b5594 = true), Bool.true_or]

def b5595 : Bucket := ([4043, 352, 1226], [[6, 6, 5, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5595 : b5595.2.all (fun w => decide (numericShortKey w = b5595.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5595 : (mixedCheck b5595 || distinguishes numericPairs b5595) = true := by
  rw [show mixedCheck b5595 = true from (numericMixedCheck_eq b5595).symm.trans (by decide +kernel : numericMixedCheck b5595 = true), Bool.true_or]

def b5596 : Bucket := ([4043, 353, 1234], [[7, 5, 5, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5596 : b5596.2.all (fun w => decide (numericShortKey w = b5596.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5596 : (mixedCheck b5596 || distinguishes numericPairs b5596) = true := by
  rw [show mixedCheck b5596 = true from (numericMixedCheck_eq b5596).symm.trans (by decide +kernel : numericMixedCheck b5596 = true), Bool.true_or]

def b5597 : Bucket := ([4044, 336, 1140], [[8, 6, 5, 3, 3, 3, 3, 3, 2]])

private theorem hs5597 : b5597.2.all (fun w => decide (numericShortKey w = b5597.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5597 : (mixedCheck b5597 || distinguishes numericPairs b5597) = true := by
  rw [show mixedCheck b5597 = true from (numericMixedCheck_eq b5597).symm.trans (by decide +kernel : numericMixedCheck b5597 = true), Bool.true_or]

def b5598 : Bucket := ([4044, 351, 1256], [[7, 4, 4, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs5598 : b5598.2.all (fun w => decide (numericShortKey w = b5598.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5598 : (mixedCheck b5598 || distinguishes numericPairs b5598) = true := by
  rw [show mixedCheck b5598 = true from (numericMixedCheck_eq b5598).symm.trans (by decide +kernel : numericMixedCheck b5598 = true), Bool.true_or]

def b5599 : Bucket := ([4045, 350, 1225], [[6, 5, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5599 : b5599.2.all (fun w => decide (numericShortKey w = b5599.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5599 : (mixedCheck b5599 || distinguishes numericPairs b5599) = true := by
  rw [show mixedCheck b5599 = true from (numericMixedCheck_eq b5599).symm.trans (by decide +kernel : numericMixedCheck b5599 = true), Bool.true_or]

def b5600 : Bucket := ([4045, 359, 1274], [[9, 9, 6, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs5600 : b5600.2.all (fun w => decide (numericShortKey w = b5600.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5600 : (mixedCheck b5600 || distinguishes numericPairs b5600) = true := by
  rw [show mixedCheck b5600 = true from (numericMixedCheck_eq b5600).symm.trans (by decide +kernel : numericMixedCheck b5600 = true), Bool.true_or]

def b5601 : Bucket := ([4045, 362, 1300], [[8, 6, 6, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs5601 : b5601.2.all (fun w => decide (numericShortKey w = b5601.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5601 : (mixedCheck b5601 || distinguishes numericPairs b5601) = true := by
  rw [show mixedCheck b5601 = true from (numericMixedCheck_eq b5601).symm.trans (by decide +kernel : numericMixedCheck b5601 = true), Bool.true_or]

def b5602 : Bucket := ([4046, 344, 1196], [[8, 8, 4, 4, 4, 4, 1, 1, 1, 1]])

private theorem hs5602 : b5602.2.all (fun w => decide (numericShortKey w = b5602.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5602 : (mixedCheck b5602 || distinguishes numericPairs b5602) = true := by
  rw [show mixedCheck b5602 = true from (numericMixedCheck_eq b5602).symm.trans (by decide +kernel : numericMixedCheck b5602 = true), Bool.true_or]

def b5603 : Bucket := ([4046, 349, 1260], [[9, 4, 4, 4, 4, 3, 3, 2, 1, 1, 1]])

private theorem hs5603 : b5603.2.all (fun w => decide (numericShortKey w = b5603.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5603 : (mixedCheck b5603 || distinguishes numericPairs b5603) = true := by
  rw [show mixedCheck b5603 = true from (numericMixedCheck_eq b5603).symm.trans (by decide +kernel : numericMixedCheck b5603 = true), Bool.true_or]

def b5604 : Bucket := ([4046, 367, 1318], [[8, 6, 6, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5604 : b5604.2.all (fun w => decide (numericShortKey w = b5604.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5604 : (mixedCheck b5604 || distinguishes numericPairs b5604) = true := by
  rw [show mixedCheck b5604 = true from (numericMixedCheck_eq b5604).symm.trans (by decide +kernel : numericMixedCheck b5604 = true), Bool.true_or]

def b5605 : Bucket := ([4046, 372, 1378], [[10, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5605 : b5605.2.all (fun w => decide (numericShortKey w = b5605.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5605 : (mixedCheck b5605 || distinguishes numericPairs b5605) = true := by
  rw [show mixedCheck b5605 = true from (numericMixedCheck_eq b5605).symm.trans (by decide +kernel : numericMixedCheck b5605 = true), Bool.true_or]

def b5606 : Bucket := ([4047, 333, 1135], [[7, 5, 5, 5, 5, 3, 2, 1, 1, 1, 1]])

private theorem hs5606 : b5606.2.all (fun w => decide (numericShortKey w = b5606.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5606 : (mixedCheck b5606 || distinguishes numericPairs b5606) = true := by
  rw [show mixedCheck b5606 = true from (numericMixedCheck_eq b5606).symm.trans (by decide +kernel : numericMixedCheck b5606 = true), Bool.true_or]

def b5607 : Bucket := ([4047, 334, 1120], [[7, 7, 7, 4, 4, 3, 2, 1, 1]])

private theorem hs5607 : b5607.2.all (fun w => decide (numericShortKey w = b5607.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5607 : (mixedCheck b5607 || distinguishes numericPairs b5607) = true := by
  rw [show mixedCheck b5607 = true from (numericMixedCheck_eq b5607).symm.trans (by decide +kernel : numericMixedCheck b5607 = true), Bool.true_or]

def b5608 : Bucket := ([4047, 366, 1296], [[8, 6, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5608 : b5608.2.all (fun w => decide (numericShortKey w = b5608.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5608 : (mixedCheck b5608 || distinguishes numericPairs b5608) = true := by
  rw [show mixedCheck b5608 = true from (numericMixedCheck_eq b5608).symm.trans (by decide +kernel : numericMixedCheck b5608 = true), Bool.true_or]

def b5609 : Bucket := ([4047, 369, 1315], [[9, 8, 6, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5609 : b5609.2.all (fun w => decide (numericShortKey w = b5609.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5609 : (mixedCheck b5609 || distinguishes numericPairs b5609) = true := by
  rw [show mixedCheck b5609 = true from (numericMixedCheck_eq b5609).symm.trans (by decide +kernel : numericMixedCheck b5609 = true), Bool.true_or]

def b5610 : Bucket := ([4049, 355, 1276], [[7, 5, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5610 : b5610.2.all (fun w => decide (numericShortKey w = b5610.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5610 : (mixedCheck b5610 || distinguishes numericPairs b5610) = true := by
  rw [show mixedCheck b5610 = true from (numericMixedCheck_eq b5610).symm.trans (by decide +kernel : numericMixedCheck b5610 = true), Bool.true_or]

def b5611 : Bucket := ([4049, 356, 1231], [[7, 6, 6, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5611 : b5611.2.all (fun w => decide (numericShortKey w = b5611.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5611 : (mixedCheck b5611 || distinguishes numericPairs b5611) = true := by
  rw [show mixedCheck b5611 = true from (numericMixedCheck_eq b5611).symm.trans (by decide +kernel : numericMixedCheck b5611 = true), Bool.true_or]

def b5612 : Bucket := ([4049, 357, 1250], [[7, 5, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5612 : b5612.2.all (fun w => decide (numericShortKey w = b5612.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5612 : (mixedCheck b5612 || distinguishes numericPairs b5612) = true := by
  rw [show mixedCheck b5612 = true from (numericMixedCheck_eq b5612).symm.trans (by decide +kernel : numericMixedCheck b5612 = true), Bool.true_or]

def b5613 : Bucket := ([4049, 364, 1332], [[10, 7, 6, 5, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5613 : b5613.2.all (fun w => decide (numericShortKey w = b5613.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5613 : (mixedCheck b5613 || distinguishes numericPairs b5613) = true := by
  rw [show mixedCheck b5613 = true from (numericMixedCheck_eq b5613).symm.trans (by decide +kernel : numericMixedCheck b5613 = true), Bool.true_or]

def b5614 : Bucket := ([4049, 367, 1280], [[8, 7, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5614 : b5614.2.all (fun w => decide (numericShortKey w = b5614.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5614 : (mixedCheck b5614 || distinguishes numericPairs b5614) = true := by
  rw [show mixedCheck b5614 = true from (numericMixedCheck_eq b5614).symm.trans (by decide +kernel : numericMixedCheck b5614 = true), Bool.true_or]

def b5615 : Bucket := ([4049, 374, 1346], [[10, 6, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5615 : b5615.2.all (fun w => decide (numericShortKey w = b5615.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5615 : (mixedCheck b5615 || distinguishes numericPairs b5615) = true := by
  rw [show mixedCheck b5615 = true from (numericMixedCheck_eq b5615).symm.trans (by decide +kernel : numericMixedCheck b5615 = true), Bool.true_or]

def b5616 : Bucket := ([4050, 342, 1182], [[6, 6, 4, 4, 3, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs5616 : b5616.2.all (fun w => decide (numericShortKey w = b5616.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5616 : (mixedCheck b5616 || distinguishes numericPairs b5616) = true := by
  rw [show mixedCheck b5616 = true from (numericMixedCheck_eq b5616).symm.trans (by decide +kernel : numericMixedCheck b5616 = true), Bool.true_or]

def b5617 : Bucket := ([4050, 353, 1255], [[8, 6, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs5617 : b5617.2.all (fun w => decide (numericShortKey w = b5617.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5617 : (mixedCheck b5617 || distinguishes numericPairs b5617) = true := by
  rw [show mixedCheck b5617 = true from (numericMixedCheck_eq b5617).symm.trans (by decide +kernel : numericMixedCheck b5617 = true), Bool.true_or]

def b5618 : Bucket := ([4050, 356, 1267], [[10, 5, 3, 3, 3, 2, 2, 2, 2, 2, 2]])

private theorem hs5618 : b5618.2.all (fun w => decide (numericShortKey w = b5618.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5618 : (mixedCheck b5618 || distinguishes numericPairs b5618) = true := by
  rw [show mixedCheck b5618 = true from (numericMixedCheck_eq b5618).symm.trans (by decide +kernel : numericMixedCheck b5618 = true), Bool.true_or]

def b5619 : Bucket := ([4051, 338, 1149], [[7, 6, 5, 3, 3, 3, 3, 2, 2, 2]])

private theorem hs5619 : b5619.2.all (fun w => decide (numericShortKey w = b5619.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5619 : (mixedCheck b5619 || distinguishes numericPairs b5619) = true := by
  rw [show mixedCheck b5619 = true from (numericMixedCheck_eq b5619).symm.trans (by decide +kernel : numericMixedCheck b5619 = true), Bool.true_or]

def b5620 : Bucket := ([4052, 344, 1181], [[6, 5, 5, 5, 3, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs5620 : b5620.2.all (fun w => decide (numericShortKey w = b5620.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5620 : (mixedCheck b5620 || distinguishes numericPairs b5620) = true := by
  rw [show mixedCheck b5620 = true from (numericMixedCheck_eq b5620).symm.trans (by decide +kernel : numericMixedCheck b5620 = true), Bool.true_or]

def b5621 : Bucket := ([4052, 348, 1208], [[6, 6, 5, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs5621 : b5621.2.all (fun w => decide (numericShortKey w = b5621.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5621 : (mixedCheck b5621 || distinguishes numericPairs b5621) = true := by
  rw [show mixedCheck b5621 = true from (numericMixedCheck_eq b5621).symm.trans (by decide +kernel : numericMixedCheck b5621 = true), Bool.true_or]

def b5622 : Bucket := ([4052, 363, 1265], [[7, 7, 6, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5622 : b5622.2.all (fun w => decide (numericShortKey w = b5622.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5622 : (mixedCheck b5622 || distinguishes numericPairs b5622) = true := by
  rw [show mixedCheck b5622 = true from (numericMixedCheck_eq b5622).symm.trans (by decide +kernel : numericMixedCheck b5622 = true), Bool.true_or]

def b5623 : Bucket := ([4052, 382, 1411], [[13, 7, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5623 : b5623.2.all (fun w => decide (numericShortKey w = b5623.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5623 : (mixedCheck b5623 || distinguishes numericPairs b5623) = true := by
  rw [show mixedCheck b5623 = true from (numericMixedCheck_eq b5623).symm.trans (by decide +kernel : numericMixedCheck b5623 = true), Bool.true_or]

def b5624 : Bucket := ([4053, 333, 1118], [[8, 6, 6, 5, 3, 3, 3, 2], [8, 8, 7, 4, 4, 3, 1, 1]])

private theorem hs5624 : b5624.2.all (fun w => decide (numericShortKey w = b5624.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5624 : (mixedCheck b5624 || distinguishes numericPairs b5624) = true := by
  rw [show mixedCheck b5624 = true from (numericMixedCheck_eq b5624).symm.trans (by decide +kernel : numericMixedCheck b5624 = true), Bool.true_or]

def b5625 : Bucket := ([4053, 337, 1148], [[7, 7, 4, 4, 3, 3, 3, 3, 1, 1]])

private theorem hs5625 : b5625.2.all (fun w => decide (numericShortKey w = b5625.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5625 : (mixedCheck b5625 || distinguishes numericPairs b5625) = true := by
  rw [show mixedCheck b5625 = true from (numericMixedCheck_eq b5625).symm.trans (by decide +kernel : numericMixedCheck b5625 = true), Bool.true_or]

def b5626 : Bucket := ([4053, 357, 1252], [[7, 5, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs5626 : b5626.2.all (fun w => decide (numericShortKey w = b5626.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5626 : (mixedCheck b5626 || distinguishes numericPairs b5626) = true := by
  rw [show mixedCheck b5626 = true from (numericMixedCheck_eq b5626).symm.trans (by decide +kernel : numericMixedCheck b5626 = true), Bool.true_or]

def b5627 : Bucket := ([4053, 364, 1327], [[9, 6, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs5627 : b5627.2.all (fun w => decide (numericShortKey w = b5627.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5627 : (mixedCheck b5627 || distinguishes numericPairs b5627) = true := by
  rw [show mixedCheck b5627 = true from (numericMixedCheck_eq b5627).symm.trans (by decide +kernel : numericMixedCheck b5627 = true), Bool.true_or]

def b5628 : Bucket := ([4054, 335, 1147], [[7, 6, 5, 5, 5, 3, 1, 1, 1, 1, 1]])

private theorem hs5628 : b5628.2.all (fun w => decide (numericShortKey w = b5628.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5628 : (mixedCheck b5628 || distinguishes numericPairs b5628) = true := by
  rw [show mixedCheck b5628 = true from (numericMixedCheck_eq b5628).symm.trans (by decide +kernel : numericMixedCheck b5628 = true), Bool.true_or]

def b5629 : Bucket := ([4054, 357, 1238], [[7, 7, 7, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs5629 : b5629.2.all (fun w => decide (numericShortKey w = b5629.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5629 : (mixedCheck b5629 || distinguishes numericPairs b5629) = true := by
  rw [show mixedCheck b5629 = true from (numericMixedCheck_eq b5629).symm.trans (by decide +kernel : numericMixedCheck b5629 = true), Bool.true_or]

def b5630 : Bucket := ([4055, 339, 1173], [[9, 5, 4, 4, 4, 4, 2, 2, 2], [9, 9, 6, 6, 2, 1, 1, 1, 1]])

private theorem hs5630 : b5630.2.all (fun w => decide (numericShortKey w = b5630.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5630 : (mixedCheck b5630 || distinguishes numericPairs b5630) = true := by
  rw [show mixedCheck b5630 = true from (numericMixedCheck_eq b5630).symm.trans (by decide +kernel : numericMixedCheck b5630 = true), Bool.true_or]

def b5631 : Bucket := ([4055, 347, 1211], [[6, 6, 4, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs5631 : b5631.2.all (fun w => decide (numericShortKey w = b5631.1)) = true := by simp only [← memoShortKey_eq]; decide +kernel

private theorem pass5631 : (mixedCheck b5631 || distinguishes numericPairs b5631) = true := by
  rw [show mixedCheck b5631 = true from (numericMixedCheck_eq b5631).symm.trans (by decide +kernel : numericMixedCheck b5631 = true), Bool.true_or]

def chunk43 : List Bucket := [b5504, b5505, b5506, b5507, b5508, b5509, b5510, b5511, b5512, b5513, b5514, b5515, b5516, b5517, b5518, b5519, b5520, b5521, b5522, b5523, b5524, b5525, b5526, b5527, b5528, b5529, b5530, b5531, b5532, b5533, b5534, b5535, b5536, b5537, b5538, b5539, b5540, b5541, b5542, b5543, b5544, b5545, b5546, b5547, b5548, b5549, b5550, b5551, b5552, b5553, b5554, b5555, b5556, b5557, b5558, b5559, b5560, b5561, b5562, b5563, b5564, b5565, b5566, b5567, b5568, b5569, b5570, b5571, b5572, b5573, b5574, b5575, b5576, b5577, b5578, b5579, b5580, b5581, b5582, b5583, b5584, b5585, b5586, b5587, b5588, b5589, b5590, b5591, b5592, b5593, b5594, b5595, b5596, b5597, b5598, b5599, b5600, b5601, b5602, b5603, b5604, b5605, b5606, b5607, b5608, b5609, b5610, b5611, b5612, b5613, b5614, b5615, b5616, b5617, b5618, b5619, b5620, b5621, b5622, b5623, b5624, b5625, b5626, b5627, b5628, b5629, b5630, b5631]

theorem chunk43_checks : chunk43.all (fun g => mixedCheck g || distinguishes numericPairs g) = true := by
  simp only [chunk43, List.all_cons, List.all_nil, Bool.true_and, pass5504, pass5505, pass5506, pass5507, pass5508, pass5509, pass5510, pass5511, pass5512, pass5513, pass5514, pass5515, pass5516, pass5517, pass5518, pass5519, pass5520, pass5521, pass5522, pass5523, pass5524, pass5525, pass5526, pass5527, pass5528, pass5529, pass5530, pass5531, pass5532, pass5533, pass5534, pass5535, pass5536, pass5537, pass5538, pass5539, pass5540, pass5541, pass5542, pass5543, pass5544, pass5545, pass5546, pass5547, pass5548, pass5549, pass5550, pass5551, pass5552, pass5553, pass5554, pass5555, pass5556, pass5557, pass5558, pass5559, pass5560, pass5561, pass5562, pass5563, pass5564, pass5565, pass5566, pass5567, pass5568, pass5569, pass5570, pass5571, pass5572, pass5573, pass5574, pass5575, pass5576, pass5577, pass5578, pass5579, pass5580, pass5581, pass5582, pass5583, pass5584, pass5585, pass5586, pass5587, pass5588, pass5589, pass5590, pass5591, pass5592, pass5593, pass5594, pass5595, pass5596, pass5597, pass5598, pass5599, pass5600, pass5601, pass5602, pass5603, pass5604, pass5605, pass5606, pass5607, pass5608, pass5609, pass5610, pass5611, pass5612, pass5613, pass5614, pass5615, pass5616, pass5617, pass5618, pass5619, pass5620, pass5621, pass5622, pass5623, pass5624, pass5625, pass5626, pass5627, pass5628, pass5629, pass5630, pass5631]

theorem chunk43_keys : chunk43.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk43, List.all_cons, List.all_nil, Bool.true_and, hs5504, hs5505, hs5506, hs5507, hs5508, hs5509, hs5510, hs5511, hs5512, hs5513, hs5514, hs5515, hs5516, hs5517, hs5518, hs5519, hs5520, hs5521, hs5522, hs5523, hs5524, hs5525, hs5526, hs5527, hs5528, hs5529, hs5530, hs5531, hs5532, hs5533, hs5534, hs5535, hs5536, hs5537, hs5538, hs5539, hs5540, hs5541, hs5542, hs5543, hs5544, hs5545, hs5546, hs5547, hs5548, hs5549, hs5550, hs5551, hs5552, hs5553, hs5554, hs5555, hs5556, hs5557, hs5558, hs5559, hs5560, hs5561, hs5562, hs5563, hs5564, hs5565, hs5566, hs5567, hs5568, hs5569, hs5570, hs5571, hs5572, hs5573, hs5574, hs5575, hs5576, hs5577, hs5578, hs5579, hs5580, hs5581, hs5582, hs5583, hs5584, hs5585, hs5586, hs5587, hs5588, hs5589, hs5590, hs5591, hs5592, hs5593, hs5594, hs5595, hs5596, hs5597, hs5598, hs5599, hs5600, hs5601, hs5602, hs5603, hs5604, hs5605, hs5606, hs5607, hs5608, hs5609, hs5610, hs5611, hs5612, hs5613, hs5614, hs5615, hs5616, hs5617, hs5618, hs5619, hs5620, hs5621, hs5622, hs5623, hs5624, hs5625, hs5626, hs5627, hs5628, hs5629, hs5630, hs5631]

end AllDiagrams.NumericCompact36
