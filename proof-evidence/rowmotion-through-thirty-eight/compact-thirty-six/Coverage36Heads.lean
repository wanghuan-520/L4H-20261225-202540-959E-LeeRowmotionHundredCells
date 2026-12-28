import Coverage36Table

import HeadBounds

namespace AllDiagrams.NumericCompact36

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def coverageHeads (k : Nat) : List Nat :=
  ([[1, 2, 3, 4, 5], [5, 6], [6], [6, 7], [7], [7], [7, 8], [8], [8], [8], [8, 9], [9], [9, 10], [10], [10, 11], [11, 12], [12, 13, 14, 15, 16, 17, 18]] : List (List Nat))[k]?.getD []

theorem coverageHeads_complete : ∀ w ∈ narrowRows 36,
    coverageKey w ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] ∧
    w.headD 0 ∈ coverageHeads (coverageKey w) := by
  have checked : (List.range 18).all (fun a =>
      (List.range (a+2)).all (fun b =>
        decide (coverageKey [a+1,b] ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] ∧
          a+1 ∈ coverageHeads (coverageKey [a+1,b])))) = true := by
    decide +kernel
  intro w hw
  obtain ⟨ha,ha',hb⟩ := narrowRows_head_bounds (by decide) hw
  have hA : w.headD 0 - 1 < 18 := by omega
  have hB : w[1]?.getD 0 < w.headD 0 - 1 + 2 := by omega
  have hr := List.all_eq_true.mp (List.all_eq_true.mp checked _ (List.mem_range.mpr hA)) _
    (List.mem_range.mpr hB)
  have hr' := of_decide_eq_true hr
  have he : w.headD 0 - 1 + 1 = w.headD 0 := by omega
  rw [he] at hr'
  exact hr'

end AllDiagrams.NumericCompact36
