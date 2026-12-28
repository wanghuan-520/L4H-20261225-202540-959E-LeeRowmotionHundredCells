import Coverage33Table

namespace AllDiagrams.NumericCompact33

/-- The same coverage partition, evaluated by a balanced comparison tree. -/
def coverageKeyFast (w : List Nat) : Nat :=
  let key := 64 * w.headD 0 + w[1]?.getD 0
  if key < 455 then
    if key < 389 then if key < 325 then 0 else 1
    else if key < 452 then 2 else 3
  else
    if key < 643 then if key < 518 then 4 else if key < 580 then 5 else 6
    else if key < 713 then 7 else 8

set_option maxHeartbeats 5000000 in
theorem coverageKeyFast_eq : coverageKeyFast = coverageKey := by
  funext w
  unfold coverageKeyFast coverageKey
  dsimp only
  generalize 64 * w.headD 0 + w[1]?.getD 0 = key
  split_ifs
  · have h0 : ¬ 325 ≤ key := by omega
    have h1 : ¬ 389 ≤ key := by omega
    have h2 : ¬ 452 ≤ key := by omega
    have h3 : ¬ 455 ≤ key := by omega
    have h4 : ¬ 518 ≤ key := by omega
    have h5 : ¬ 580 ≤ key := by omega
    have h6 : ¬ 643 ≤ key := by omega
    have h7 : ¬ 713 ≤ key := by omega
    simp [h0, h1, h2, h3, h4, h5, h6, h7]
  · have h0 : 325 ≤ key := by omega
    have h1 : ¬ 389 ≤ key := by omega
    have h2 : ¬ 452 ≤ key := by omega
    have h3 : ¬ 455 ≤ key := by omega
    have h4 : ¬ 518 ≤ key := by omega
    have h5 : ¬ 580 ≤ key := by omega
    have h6 : ¬ 643 ≤ key := by omega
    have h7 : ¬ 713 ≤ key := by omega
    simp [h0, h1, h2, h3, h4, h5, h6, h7]
  · have h0 : 325 ≤ key := by omega
    have h1 : 389 ≤ key := by omega
    have h2 : ¬ 452 ≤ key := by omega
    have h3 : ¬ 455 ≤ key := by omega
    have h4 : ¬ 518 ≤ key := by omega
    have h5 : ¬ 580 ≤ key := by omega
    have h6 : ¬ 643 ≤ key := by omega
    have h7 : ¬ 713 ≤ key := by omega
    simp [h0, h1, h2, h3, h4, h5, h6, h7]
  · have h0 : 325 ≤ key := by omega
    have h1 : 389 ≤ key := by omega
    have h2 : 452 ≤ key := by omega
    have h3 : ¬ 455 ≤ key := by omega
    have h4 : ¬ 518 ≤ key := by omega
    have h5 : ¬ 580 ≤ key := by omega
    have h6 : ¬ 643 ≤ key := by omega
    have h7 : ¬ 713 ≤ key := by omega
    simp [h0, h1, h2, h3, h4, h5, h6, h7]
  · have h0 : 325 ≤ key := by omega
    have h1 : 389 ≤ key := by omega
    have h2 : 452 ≤ key := by omega
    have h3 : 455 ≤ key := by omega
    have h4 : ¬ 518 ≤ key := by omega
    have h5 : ¬ 580 ≤ key := by omega
    have h6 : ¬ 643 ≤ key := by omega
    have h7 : ¬ 713 ≤ key := by omega
    simp [h0, h1, h2, h3, h4, h5, h6, h7]
  · have h0 : 325 ≤ key := by omega
    have h1 : 389 ≤ key := by omega
    have h2 : 452 ≤ key := by omega
    have h3 : 455 ≤ key := by omega
    have h4 : 518 ≤ key := by omega
    have h5 : ¬ 580 ≤ key := by omega
    have h6 : ¬ 643 ≤ key := by omega
    have h7 : ¬ 713 ≤ key := by omega
    simp [h0, h1, h2, h3, h4, h5, h6, h7]
  · have h0 : 325 ≤ key := by omega
    have h1 : 389 ≤ key := by omega
    have h2 : 452 ≤ key := by omega
    have h3 : 455 ≤ key := by omega
    have h4 : 518 ≤ key := by omega
    have h5 : 580 ≤ key := by omega
    have h6 : ¬ 643 ≤ key := by omega
    have h7 : ¬ 713 ≤ key := by omega
    simp [h0, h1, h2, h3, h4, h5, h6, h7]
  · have h0 : 325 ≤ key := by omega
    have h1 : 389 ≤ key := by omega
    have h2 : 452 ≤ key := by omega
    have h3 : 455 ≤ key := by omega
    have h4 : 518 ≤ key := by omega
    have h5 : 580 ≤ key := by omega
    have h6 : 643 ≤ key := by omega
    have h7 : ¬ 713 ≤ key := by omega
    simp [h0, h1, h2, h3, h4, h5, h6, h7]
  · have h0 : 325 ≤ key := by omega
    have h1 : 389 ≤ key := by omega
    have h2 : 452 ≤ key := by omega
    have h3 : 455 ≤ key := by omega
    have h4 : 518 ≤ key := by omega
    have h5 : 580 ≤ key := by omega
    have h6 : 643 ≤ key := by omega
    have h7 : 713 ≤ key := by omega
    simp [h0, h1, h2, h3, h4, h5, h6, h7]

end AllDiagrams.NumericCompact33
