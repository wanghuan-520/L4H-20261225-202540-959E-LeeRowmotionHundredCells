import OrbitSegmentCoverage

namespace AllDiagrams

open RowMotion Finset

set_option maxRecDepth 10000

set_option maxHeartbeats 5000000

private def rows : List Nat := [6, 6, 5, 4, 4, 3, 3, 3, 2, 2, 1, 1]

private theorem step12 :
    orbitSegment rows 2 12 ∅ = (1, {(0, 5), (2, 4), (3, 2), (11, 0)}) := by
  decide +kernel

private theorem notReturn12 :
    (orbitSegment rows 2 12 ∅).2 ≠ ∅ := by
  rw [step12]
  decide

private theorem step20 :
    orbitSegment rows 2 8 {(0, 5), (2, 4), (3, 2), (11, 0)} = (0, {(1, 5), (11, 0)}) := by
  decide +kernel

private theorem prefix20 :
    orbitSegment rows 2 20 ∅ = (1, {(1, 5), (11, 0)}) := by
  change orbitSegment rows 2 (12 + 8) ∅ = _
  simp only [orbitSegment_add, step12, step20]

private theorem notReturn20 :
    (orbitSegment rows 2 20 ∅).2 ≠ ∅ := by
  rw [prefix20]
  decide

private theorem step24 :
    orbitSegment rows 2 4 {(1, 5), (11, 0)} = (2, {(0, 4), (1, 2), (2, 1), (5, 0)}) := by
  decide +kernel

private theorem prefix24 :
    orbitSegment rows 2 24 ∅ = (3, {(0, 4), (1, 2), (2, 1), (5, 0)}) := by
  change orbitSegment rows 2 (20 + 4) ∅ = _
  simp only [orbitSegment_add, prefix20, step24]

private theorem step30 :
    orbitSegment rows 2 6 {(0, 4), (1, 2), (2, 1), (5, 0)} = (0, {(0, 5), (3, 3), (7, 2), (8, 1), (11, 0)}) := by
  decide +kernel

private theorem prefix30 :
    orbitSegment rows 2 30 ∅ = (3, {(0, 5), (3, 3), (7, 2), (8, 1), (11, 0)}) := by
  change orbitSegment rows 2 (24 + 6) ∅ = _
  simp only [orbitSegment_add, prefix24, step30]

private theorem notReturn30 :
    (orbitSegment rows 2 30 ∅).2 ≠ ∅ := by
  rw [prefix30]
  decide

private theorem step48 :
    orbitSegment rows 2 18 {(0, 5), (3, 3), (7, 2), (8, 1), (11, 0)} = (3, {(0, 5), (4, 3), (5, 2), (6, 1), (8, 0)}) := by
  decide +kernel

private theorem prefix48 :
    orbitSegment rows 2 48 ∅ = (6, {(0, 5), (4, 3), (5, 2), (6, 1), (8, 0)}) := by
  change orbitSegment rows 2 (30 + 18) ∅ = _
  simp only [orbitSegment_add, prefix30, step48]

private theorem step60 :
    orbitSegment rows 2 12 {(0, 5), (4, 3), (5, 2), (6, 1), (8, 0)} = (0, ∅) := by
  decide +kernel

private theorem prefix60 :
    orbitSegment rows 2 60 ∅ = (6, ∅) := by
  change orbitSegment rows 2 (48 + 12) ∅ = _
  simp only [orbitSegment_add, prefix48, step60]

theorem Area40Witness9640Left : listCornerEmptySize 2 [6, 6, 5, 4, 4, 3, 3, 3, 2, 2, 1, 1] = 6 := by
  change listCornerEmptySize 2 rows = 6
  suffices h : listCornerEmptySize 2 rows = (orbitSegment rows 2 60 ∅).1 by
    simpa only [prefix60] using h
  apply orbitSegment_count_of_returns rows 2 60 [12, 20, 30]
    (by decide +kernel) (by decide +kernel) (by decide)
    (by rw [prefix60]) ?_ (by decide +kernel)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl
  · exact notReturn12
  · exact notReturn20
  · exact notReturn30

end AllDiagrams
