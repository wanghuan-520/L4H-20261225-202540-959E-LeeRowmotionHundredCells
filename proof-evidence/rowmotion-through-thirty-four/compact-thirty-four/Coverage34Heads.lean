import Coverage34Table
import FastHeadRows

namespace AllDiagrams.NumericCompact34

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def coverageHeads (k : Nat) : List Nat :=
  ([[1,2,3,4,5], [5,6], [6,7], [7], [7,8], [8], [8,9], [9], [9,10],
     [10,11,12,13,14], [14,15,16,17]] : List (List Nat))[k]?.getD []

theorem coverageHeads_complete : ∀ w ∈ narrowRows 34,
    coverageKey w ∈ [0,1,2,3,4,5,6,7,8,9,10] ∧
    w.headD 0 ∈ coverageHeads (coverageKey w) := by
  have checked : (narrowRows 34).all
      (fun w => decide (coverageKey w ∈ [0,1,2,3,4,5,6,7,8,9,10] ∧
        w.headD 0 ∈ coverageHeads (coverageKey w))) = true := by
    decide +kernel
  intro w hw
  exact of_decide_eq_true (List.all_eq_true.mp checked w hw)

end AllDiagrams.NumericCompact34
