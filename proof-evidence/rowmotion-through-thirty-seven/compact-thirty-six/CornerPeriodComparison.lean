import RowCornerStep

namespace RowMotion

open Finset

def rowCornerIter (D : YoungDiagram) (A : Finset (ℕ × ℕ)) : ℕ → Finset (ℕ × ℕ)
  | 0 => A
  | n+1 => rowCornerStep D (rowCornerIter D A n)

theorem rowCornerIter_eq (D : YoungDiagram) (A : Finset (ℕ × ℕ)) (n : ℕ) :
    rowCornerIter D A n = stepIter D A n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rowCornerIter, stepIter, ih, rowCornerStep_eq, quickStep_eq]

end RowMotion

namespace AllDiagrams

open RowMotion Finset

theorem numericEmptyRows_ne_of_corner_return (a b : List ℕ) (n : ℕ)
    (ha : a.SortedGE) (hpa : ∀ x ∈ a, 0 < x)
    (hb : b.SortedGE) (hpb : ∀ x ∈ b, 0 < x)
    (hyes : rowCornerIter (byRows a) ∅ n = ∅)
    (hno : rowCornerIter (byRows b) ∅ n ≠ ∅) :
    numericEmptyRows a ≠ numericEmptyRows b := by
  rw [rowCornerIter_eq] at hyes hno
  exact numericEmptyRows_ne_of_return a b n ha hpa hb hpb hyes hno

end AllDiagrams
