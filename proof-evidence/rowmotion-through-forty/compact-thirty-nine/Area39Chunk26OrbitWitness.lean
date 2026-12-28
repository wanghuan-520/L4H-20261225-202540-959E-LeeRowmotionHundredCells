import Area39OrbitCounts

namespace AllDiagrams

open RowMotion Finset

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

private def left : List Nat := [7, 6, 5, 5, 4, 4, 3, 2, 2, 1]

private theorem leftStep032 :
    orbitSegment left 1 32 ∅ = (2, {(1, 4), (4, 1), (8, 0)}) := by
  decide +kernel

private theorem leftStep064 :
    orbitSegment left 1 32 {(1, 4), (4, 1), (8, 0)} = (0, {(0, 6), (1, 3), (2, 1), (6, 0)}) := by
  decide +kernel

private theorem leftPrefix064 :
    orbitSegment left 1 64 ∅ = (2, {(0, 6), (1, 3), (2, 1), (6, 0)}) := by
  change orbitSegment left 1 (32+32) ∅ = _
  simp only [orbitSegment_add, leftStep032, leftStep064]

private theorem leftStep096 :
    orbitSegment left 1 32 {(0, 6), (1, 3), (2, 1), (6, 0)} = (0, {(0, 4), (2, 3), (4, 2), (6, 1), (8, 0)}) := by
  decide +kernel

private theorem leftPrefix096 :
    orbitSegment left 1 96 ∅ = (2, {(0, 4), (2, 3), (4, 2), (6, 1), (8, 0)}) := by
  change orbitSegment left 1 (64+32) ∅ = _
  simp only [orbitSegment_add, leftPrefix064, leftStep096]

private theorem leftStep128 :
    orbitSegment left 1 32 {(0, 4), (2, 3), (4, 2), (6, 1), (8, 0)} = (0, {(0, 6), (2, 4), (4, 3), (6, 2), (8, 1), (9, 0)}) := by
  decide +kernel

private theorem leftPrefix128 :
    orbitSegment left 1 128 ∅ = (2, {(0, 6), (2, 4), (4, 3), (6, 2), (8, 1), (9, 0)}) := by
  change orbitSegment left 1 (96+32) ∅ = _
  simp only [orbitSegment_add, leftPrefix096, leftStep128]

private theorem leftStep160 :
    orbitSegment left 1 32 {(0, 6), (2, 4), (4, 3), (6, 2), (8, 1), (9, 0)} = (0, {(0, 6), (3, 4), (6, 2), (9, 0)}) := by
  decide +kernel

private theorem leftPrefix160 :
    orbitSegment left 1 160 ∅ = (2, {(0, 6), (3, 4), (6, 2), (9, 0)}) := by
  change orbitSegment left 1 (128+32) ∅ = _
  simp only [orbitSegment_add, leftPrefix128, leftStep160]

private theorem leftStep192 :
    orbitSegment left 1 32 {(0, 6), (3, 4), (6, 2), (9, 0)} = (1, {(0, 2), (5, 0)}) := by
  decide +kernel

private theorem leftPrefix192 :
    orbitSegment left 1 192 ∅ = (3, {(0, 2), (5, 0)}) := by
  change orbitSegment left 1 (160+32) ∅ = _
  simp only [orbitSegment_add, leftPrefix160, leftStep192]

private theorem leftStep224 :
    orbitSegment left 1 32 {(0, 2), (5, 0)} = (1, {(0, 5), (1, 2), (3, 1), (7, 0)}) := by
  decide +kernel

private theorem leftPrefix224 :
    orbitSegment left 1 224 ∅ = (4, {(0, 5), (1, 2), (3, 1), (7, 0)}) := by
  change orbitSegment left 1 (192+32) ∅ = _
  simp only [orbitSegment_add, leftPrefix192, leftStep224]

private theorem leftStep256 :
    orbitSegment left 1 32 {(0, 5), (1, 2), (3, 1), (7, 0)} = (0, {(1, 5), (2, 3), (3, 2), (6, 1), (7, 0)}) := by
  decide +kernel

private theorem leftPrefix256 :
    orbitSegment left 1 256 ∅ = (4, {(1, 5), (2, 3), (3, 2), (6, 1), (7, 0)}) := by
  change orbitSegment left 1 (224+32) ∅ = _
  simp only [orbitSegment_add, leftPrefix224, leftStep256]

private theorem leftStep288 :
    orbitSegment left 1 32 {(1, 5), (2, 3), (3, 2), (6, 1), (7, 0)} = (0, {(0, 5), (1, 4), (4, 3), (5, 2), (8, 1)}) := by
  decide +kernel

private theorem leftPrefix288 :
    orbitSegment left 1 288 ∅ = (4, {(0, 5), (1, 4), (4, 3), (5, 2), (8, 1)}) := by
  change orbitSegment left 1 (256+32) ∅ = _
  simp only [orbitSegment_add, leftPrefix256, leftStep288]

private theorem leftStep320 :
    orbitSegment left 1 32 {(0, 5), (1, 4), (4, 3), (5, 2), (8, 1)} = (1, ∅) := by
  decide +kernel

private theorem leftPrefix320 :
    orbitSegment left 1 320 ∅ = (5, ∅) := by
  change orbitSegment left 1 (288+32) ∅ = _
  simp only [orbitSegment_add, leftPrefix288, leftStep320]

private theorem leftReturn064 :
    (orbitSegment left 1 64 ∅).2 ≠ ∅ := by
  rw [leftPrefix064]
  decide

private theorem leftReturn160 :
    (orbitSegment left 1 160 ∅).2 ≠ ∅ := by
  rw [leftPrefix160]
  decide

private theorem leftReturn320 :
    (orbitSegment left 1 320 ∅).2 = ∅ := by
  rw [leftPrefix320]

private theorem left_count : numericEmptyOnes left = 5 := by
  have h := orbitSegment_count320 left (by decide +kernel) (by decide +kernel)
    leftReturn320 leftReturn064 leftReturn160
  simpa only [leftPrefix320] using h

private def right : List Nat := [7, 6, 6, 5, 4, 4, 3, 2, 1, 1]

private theorem rightStep032 :
    orbitSegment right 1 32 ∅ = (2, {(2, 3), (4, 1), (8, 0)}) := by
  decide +kernel

private theorem rightStep064 :
    orbitSegment right 1 32 {(2, 3), (4, 1), (8, 0)} = (0, {(0, 6), (1, 3), (2, 1), (6, 0)}) := by
  decide +kernel

private theorem rightPrefix064 :
    orbitSegment right 1 64 ∅ = (2, {(0, 6), (1, 3), (2, 1), (6, 0)}) := by
  change orbitSegment right 1 (32+32) ∅ = _
  simp only [orbitSegment_add, rightStep032, rightStep064]

private theorem rightStep096 :
    orbitSegment right 1 32 {(0, 6), (1, 3), (2, 1), (6, 0)} = (0, {(0, 6), (2, 4), (4, 3), (5, 1), (6, 0)}) := by
  decide +kernel

private theorem rightPrefix096 :
    orbitSegment right 1 96 ∅ = (2, {(0, 6), (2, 4), (4, 3), (5, 1), (6, 0)}) := by
  change orbitSegment right 1 (64+32) ∅ = _
  simp only [orbitSegment_add, rightPrefix064, rightStep096]

private theorem rightStep128 :
    orbitSegment right 1 32 {(0, 6), (2, 4), (4, 3), (5, 1), (6, 0)} = (0, {(0, 6), (2, 4), (4, 3), (6, 2), (9, 0)}) := by
  decide +kernel

private theorem rightPrefix128 :
    orbitSegment right 1 128 ∅ = (2, {(0, 6), (2, 4), (4, 3), (6, 2), (9, 0)}) := by
  change orbitSegment right 1 (96+32) ∅ = _
  simp only [orbitSegment_add, rightPrefix096, rightStep128]

private theorem rightStep160 :
    orbitSegment right 1 32 {(0, 6), (2, 4), (4, 3), (6, 2), (9, 0)} = (0, {(0, 6), (3, 4), (6, 2), (9, 0)}) := by
  decide +kernel

private theorem rightPrefix160 :
    orbitSegment right 1 160 ∅ = (2, {(0, 6), (3, 4), (6, 2), (9, 0)}) := by
  change orbitSegment right 1 (128+32) ∅ = _
  simp only [orbitSegment_add, rightPrefix128, rightStep160]

private theorem rightStep192 :
    orbitSegment right 1 32 {(0, 6), (3, 4), (6, 2), (9, 0)} = (0, {(0, 6), (2, 2), (3, 1), (9, 0)}) := by
  decide +kernel

private theorem rightPrefix192 :
    orbitSegment right 1 192 ∅ = (2, {(0, 6), (2, 2), (3, 1), (9, 0)}) := by
  change orbitSegment right 1 (160+32) ∅ = _
  simp only [orbitSegment_add, rightPrefix160, rightStep192]

private theorem rightStep224 :
    orbitSegment right 1 32 {(0, 6), (2, 2), (3, 1), (9, 0)} = (0, {(0, 5), (1, 2), (3, 1), (7, 0)}) := by
  decide +kernel

private theorem rightPrefix224 :
    orbitSegment right 1 224 ∅ = (2, {(0, 5), (1, 2), (3, 1), (7, 0)}) := by
  change orbitSegment right 1 (192+32) ∅ = _
  simp only [orbitSegment_add, rightPrefix192, rightStep224]

private theorem rightStep256 :
    orbitSegment right 1 32 {(0, 5), (1, 2), (3, 1), (7, 0)} = (1, {(0, 5), (1, 4), (2, 3), (3, 2), (5, 1), (7, 0)}) := by
  decide +kernel

private theorem rightPrefix256 :
    orbitSegment right 1 256 ∅ = (3, {(0, 5), (1, 4), (2, 3), (3, 2), (5, 1), (7, 0)}) := by
  change orbitSegment right 1 (224+32) ∅ = _
  simp only [orbitSegment_add, rightPrefix224, rightStep256]

private theorem rightStep288 :
    orbitSegment right 1 32 {(0, 5), (1, 4), (2, 3), (3, 2), (5, 1), (7, 0)} = (0, {(0, 5), (1, 4), (4, 3), (5, 2)}) := by
  decide +kernel

private theorem rightPrefix288 :
    orbitSegment right 1 288 ∅ = (3, {(0, 5), (1, 4), (4, 3), (5, 2)}) := by
  change orbitSegment right 1 (256+32) ∅ = _
  simp only [orbitSegment_add, rightPrefix256, rightStep288]

private theorem rightStep320 :
    orbitSegment right 1 32 {(0, 5), (1, 4), (4, 3), (5, 2)} = (1, ∅) := by
  decide +kernel

private theorem rightPrefix320 :
    orbitSegment right 1 320 ∅ = (4, ∅) := by
  change orbitSegment right 1 (288+32) ∅ = _
  simp only [orbitSegment_add, rightPrefix288, rightStep320]

private theorem rightReturn064 :
    (orbitSegment right 1 64 ∅).2 ≠ ∅ := by
  rw [rightPrefix064]
  decide

private theorem rightReturn160 :
    (orbitSegment right 1 160 ∅).2 ≠ ∅ := by
  rw [rightPrefix160]
  decide

private theorem rightReturn320 :
    (orbitSegment right 1 320 ∅).2 = ∅ := by
  rw [rightPrefix320]

private theorem right_count : numericEmptyOnes right = 4 := by
  have h := orbitSegment_count320 right (by decide +kernel) (by decide +kernel)
    rightReturn320 rightReturn064 rightReturn160
  simpa only [rightPrefix320] using h

theorem area39_empty_singletons_ne :
    numericEmptyOnes [7, 6, 5, 5, 4, 4, 3, 2, 2, 1] ≠ numericEmptyOnes [7, 6, 6, 5, 4, 4, 3, 2, 1, 1] := by
  change numericEmptyOnes left ≠ numericEmptyOnes right
  rw [left_count, right_count]
  decide

end AllDiagrams
