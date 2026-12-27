import BoundedRows
import FastScore

namespace AllDiagrams

open RowMotion

/-- This is the actual transpose cell set, compared with computable Finset equality. -/
def compatible (a b : List ℕ) : Bool :=
  decide (fastScore a ≠ fastScore b) ||
  decide ((byRows a).cells = (byRows b).cells) ||
  decide ((byRows a).cells = (byRows b).transpose.cells)

def allScores (n : ℕ) : Bool :=
  (boundedRows n n).all fun a =>
    (boundedRows n n).all fun b => compatible a b

theorem implies_no_collision (n : ℕ) (h : allScores n = true)
    {D E : YoungDiagram} (hd : D.card ≤ n) (he : E.card ≤ n)
    (hb : leeBag D = leeBag E) : D = E ∨ D = E.transpose := by
  have ha := List.all_eq_true.mp (List.all_eq_true.mp h D.rowLens (rowLens_mem D hd))
    E.rowLens (rowLens_mem E he)
  have eq : fastScore D.rowLens = fastScore E.rowLens := by
    simp only [fastScore_eq, score]
    rw [byRows_eq, byRows_eq]
    exact same_signature D E hb
  simp only [compatible, byRows_eq, eq, ne_self_iff_false, decide_false, Bool.false_or,
    Bool.or_eq_true, decide_eq_true_eq] at ha
  rcases ha with hh | hh
  · exact .inl (YoungDiagram.ext hh)
  · exact .inr (YoungDiagram.ext hh)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem checked_six : allScores 6 = true := by decide +kernel

theorem no_collision_six {D E : YoungDiagram} (hd : D.card ≤ 6) (he : E.card ≤ 6)
    (hb : leeBag D = leeBag E) : D = E ∨ D = E.transpose :=
  implies_no_collision 6 checked_six hd he hb

end AllDiagrams

#print axioms AllDiagrams.no_collision_six
