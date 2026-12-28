import OrbitSegmentCoverage

namespace AllDiagrams

open RowMotion Finset

set_option maxRecDepth 10000

set_option maxHeartbeats 5000000

private def rows : List Nat := [6, 5, 5, 4, 4, 4, 3, 3, 2, 2, 1, 1]

private theorem step21 :
    orbitSegment rows 2 21 ∅ = (1, {(0, 4), (9, 0)}) := by
  decide +kernel

private theorem notReturn21 :
    (orbitSegment rows 2 21 ∅).2 ≠ ∅ := by
  rw [step21]
  decide

private theorem step24 :
    orbitSegment rows 2 3 {(0, 4), (9, 0)} = (1, {(0, 3), (2, 2), (3, 1)}) := by
  decide +kernel

private theorem prefix24 :
    orbitSegment rows 2 24 ∅ = (2, {(0, 3), (2, 2), (3, 1)}) := by
  change orbitSegment rows 2 (21 + 3) ∅ = _
  simp only [orbitSegment_add, step21, step24]

private theorem step48 :
    orbitSegment rows 2 24 {(0, 3), (2, 2), (3, 1)} = (4, {(0, 5), (2, 3), (3, 2), (4, 1), (7, 0)}) := by
  decide +kernel

private theorem prefix48 :
    orbitSegment rows 2 48 ∅ = (6, {(0, 5), (2, 3), (3, 2), (4, 1), (7, 0)}) := by
  change orbitSegment rows 2 (24 + 24) ∅ = _
  simp only [orbitSegment_add, prefix24, step48]

private theorem step49 :
    orbitSegment rows 2 1 {(0, 5), (2, 3), (3, 2), (4, 1), (7, 0)} = (0, {(1, 4), (3, 3), (4, 2), (5, 1), (8, 0)}) := by
  decide +kernel

private theorem prefix49 :
    orbitSegment rows 2 49 ∅ = (6, {(1, 4), (3, 3), (4, 2), (5, 1), (8, 0)}) := by
  change orbitSegment rows 2 (48 + 1) ∅ = _
  simp only [orbitSegment_add, prefix48, step49]

private theorem notReturn49 :
    (orbitSegment rows 2 49 ∅).2 ≠ ∅ := by
  rw [prefix49]
  decide

private theorem step72 :
    orbitSegment rows 2 23 {(1, 4), (3, 3), (4, 2), (5, 1), (8, 0)} = (3, {(0, 4), (5, 3), (6, 2), (8, 1), (11, 0)}) := by
  decide +kernel

private theorem prefix72 :
    orbitSegment rows 2 72 ∅ = (9, {(0, 4), (5, 3), (6, 2), (8, 1), (11, 0)}) := by
  change orbitSegment rows 2 (49 + 23) ∅ = _
  simp only [orbitSegment_add, prefix49, step72]

private theorem step96 :
    orbitSegment rows 2 24 {(0, 4), (5, 3), (6, 2), (8, 1), (11, 0)} = (3, {(1, 4), (4, 2)}) := by
  decide +kernel

private theorem prefix96 :
    orbitSegment rows 2 96 ∅ = (12, {(1, 4), (4, 2)}) := by
  change orbitSegment rows 2 (72 + 24) ∅ = _
  simp only [orbitSegment_add, prefix72, step96]

private theorem step120 :
    orbitSegment rows 2 24 {(1, 4), (4, 2)} = (4, {(0, 3), (2, 2), (3, 1), (5, 0)}) := by
  decide +kernel

private theorem prefix120 :
    orbitSegment rows 2 120 ∅ = (16, {(0, 3), (2, 2), (3, 1), (5, 0)}) := by
  change orbitSegment rows 2 (96 + 24) ∅ = _
  simp only [orbitSegment_add, prefix96, step120]

private theorem step144 :
    orbitSegment rows 2 24 {(0, 3), (2, 2), (3, 1), (5, 0)} = (1, {(0, 5), (3, 3), (5, 2), (7, 1), (9, 0)}) := by
  decide +kernel

private theorem prefix144 :
    orbitSegment rows 2 144 ∅ = (17, {(0, 5), (3, 3), (5, 2), (7, 1), (9, 0)}) := by
  change orbitSegment rows 2 (120 + 24) ∅ = _
  simp only [orbitSegment_add, prefix120, step144]

private theorem step147 :
    orbitSegment rows 2 3 {(0, 5), (3, 3), (5, 2), (7, 1), (9, 0)} = (0, ∅) := by
  decide +kernel

private theorem prefix147 :
    orbitSegment rows 2 147 ∅ = (17, ∅) := by
  change orbitSegment rows 2 (144 + 3) ∅ = _
  simp only [orbitSegment_add, prefix144, step147]

theorem Area40Witness7895Left : listCornerEmptySize 2 [6, 5, 5, 4, 4, 4, 3, 3, 2, 2, 1, 1] = 17 := by
  change listCornerEmptySize 2 rows = 17
  suffices h : listCornerEmptySize 2 rows = (orbitSegment rows 2 147 ∅).1 by
    simpa only [prefix147] using h
  apply orbitSegment_count_of_returns rows 2 147 [21, 49]
    (by decide +kernel) (by decide +kernel) (by decide)
    (by rw [prefix147]) ?_ (by decide +kernel)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl
  · exact notReturn21
  · exact notReturn49

end AllDiagrams
