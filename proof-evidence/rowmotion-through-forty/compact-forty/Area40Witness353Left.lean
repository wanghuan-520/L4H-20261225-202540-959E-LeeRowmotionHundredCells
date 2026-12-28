import OrbitSegmentCoverage

namespace AllDiagrams

open RowMotion Finset

set_option maxRecDepth 10000

set_option maxHeartbeats 5000000

private def rows : List Nat := [3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]

private theorem step24 :
    orbitSegment rows 1 24 ∅ = (2, {(0, 1), (14, 0)}) := by
  decide +kernel

private theorem step48 :
    orbitSegment rows 1 24 {(0, 1), (14, 0)} = (3, {(0, 2), (1, 1), (7, 0)}) := by
  decide +kernel

private theorem prefix48 :
    orbitSegment rows 1 48 ∅ = (5, {(0, 2), (1, 1), (7, 0)}) := by
  change orbitSegment rows 1 (24 + 24) ∅ = _
  simp only [orbitSegment_add, step24, step48]

private theorem notReturn48 :
    (orbitSegment rows 1 48 ∅).2 ≠ ∅ := by
  rw [prefix48]
  decide

private theorem step72 :
    orbitSegment rows 1 24 {(0, 2), (1, 1), (7, 0)} = (0, {(0, 2), (10, 1), (17, 0)}) := by
  decide +kernel

private theorem prefix72 :
    orbitSegment rows 1 72 ∅ = (5, {(0, 2), (10, 1), (17, 0)}) := by
  change orbitSegment rows 1 (48 + 24) ∅ = _
  simp only [orbitSegment_add, prefix48, step72]

private theorem step80 :
    orbitSegment rows 1 8 {(0, 2), (10, 1), (17, 0)} = (1, {(1, 2), (3, 1), (8, 0)}) := by
  decide +kernel

private theorem prefix80 :
    orbitSegment rows 1 80 ∅ = (6, {(1, 2), (3, 1), (8, 0)}) := by
  change orbitSegment rows 1 (72 + 8) ∅ = _
  simp only [orbitSegment_add, prefix72, step80]

private theorem notReturn80 :
    (orbitSegment rows 1 80 ∅).2 ≠ ∅ := by
  rw [prefix80]
  decide

private theorem step96 :
    orbitSegment rows 1 16 {(1, 2), (3, 1), (8, 0)} = (0, {(0, 2), (4, 1), (10, 0)}) := by
  decide +kernel

private theorem prefix96 :
    orbitSegment rows 1 96 ∅ = (6, {(0, 2), (4, 1), (10, 0)}) := by
  change orbitSegment rows 1 (80 + 16) ∅ = _
  simp only [orbitSegment_add, prefix80, step96]

private theorem step120 :
    orbitSegment rows 1 24 {(0, 2), (4, 1), (10, 0)} = (0, {(3, 2), (17, 0)}) := by
  decide +kernel

private theorem prefix120 :
    orbitSegment rows 1 120 ∅ = (6, {(3, 2), (17, 0)}) := by
  change orbitSegment rows 1 (96 + 24) ∅ = _
  simp only [orbitSegment_add, prefix96, step120]

private theorem notReturn120 :
    (orbitSegment rows 1 120 ∅).2 ≠ ∅ := by
  rw [prefix120]
  decide

private theorem step144 :
    orbitSegment rows 1 24 {(3, 2), (17, 0)} = (0, {(3, 2), (7, 1), (10, 0)}) := by
  decide +kernel

private theorem prefix144 :
    orbitSegment rows 1 144 ∅ = (6, {(3, 2), (7, 1), (10, 0)}) := by
  change orbitSegment rows 1 (120 + 24) ∅ = _
  simp only [orbitSegment_add, prefix120, step144]

private theorem step168 :
    orbitSegment rows 1 24 {(3, 2), (7, 1), (10, 0)} = (0, {(1, 2), (3, 1), (20, 0)}) := by
  decide +kernel

private theorem prefix168 :
    orbitSegment rows 1 168 ∅ = (6, {(1, 2), (3, 1), (20, 0)}) := by
  change orbitSegment rows 1 (144 + 24) ∅ = _
  simp only [orbitSegment_add, prefix144, step168]

private theorem step192 :
    orbitSegment rows 1 24 {(1, 2), (3, 1), (20, 0)} = (0, {(3, 2), (10, 1), (13, 0)}) := by
  decide +kernel

private theorem prefix192 :
    orbitSegment rows 1 192 ∅ = (6, {(3, 2), (10, 1), (13, 0)}) := by
  change orbitSegment rows 1 (168 + 24) ∅ = _
  simp only [orbitSegment_add, prefix168, step192]

private theorem step216 :
    orbitSegment rows 1 24 {(3, 2), (10, 1), (13, 0)} = (1, {(4, 2), (6, 1), (20, 0)}) := by
  decide +kernel

private theorem prefix216 :
    orbitSegment rows 1 216 ∅ = (7, {(4, 2), (6, 1), (20, 0)}) := by
  change orbitSegment rows 1 (192 + 24) ∅ = _
  simp only [orbitSegment_add, prefix192, step216]

private theorem step240 :
    orbitSegment rows 1 24 {(4, 2), (6, 1), (20, 0)} = (1, ∅) := by
  decide +kernel

private theorem prefix240 :
    orbitSegment rows 1 240 ∅ = (8, ∅) := by
  change orbitSegment rows 1 (216 + 24) ∅ = _
  simp only [orbitSegment_add, prefix216, step240]

theorem Area40Witness353Left : listCornerEmptySize 1 [3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1] = 8 := by
  change listCornerEmptySize 1 rows = 8
  suffices h : listCornerEmptySize 1 rows = (orbitSegment rows 1 240 ∅).1 by
    simpa only [prefix240] using h
  apply orbitSegment_count_of_returns rows 1 240 [48, 80, 120]
    (by decide +kernel) (by decide +kernel) (by decide)
    (by rw [prefix240]) ?_ (by decide +kernel)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl
  · exact notReturn48
  · exact notReturn80
  · exact notReturn120

end AllDiagrams
