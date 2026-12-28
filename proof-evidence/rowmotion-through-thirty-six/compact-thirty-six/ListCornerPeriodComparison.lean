import CornerPeriodComparison
import ListCornerStep

namespace AllDiagrams

open RowMotion Finset

def listCornerIter (w : List Nat) (A : Finset Cell) : Nat → Finset Cell
  | 0 => A
  | n+1 => sparseListCornerStep w (listCornerIter w A n)

theorem listCornerIter_eq (w : List Nat) (h : w.SortedGE) (hp : ∀ x ∈ w, 0 < x)
    (A : Finset Cell) (n : Nat) :
    listCornerIter w A n = rowCornerIter (byRows w) A n := by
  have he : (byRows w).rowLens = w := by
    rw [byRows, dite_eq_left h]
    exact YoungDiagram.rowLens_ofRowLens_eq_self hp
  have hstep (S : Finset Cell) : sparseListCornerStep w S = rowCornerStep (byRows w) S := by
    rw [sparseListCornerStep_eq]
    simpa only [he] using listCornerStep_eq (byRows w) S
  induction n with
  | zero => rfl
  | succ n ih => rw [listCornerIter, rowCornerIter, ih, hstep]

theorem numericEmptyRows_ne_of_list_corner_return (a b : List Nat) (n : Nat)
    (ha : a.SortedGE) (hpa : ∀ x ∈ a, 0 < x)
    (hb : b.SortedGE) (hpb : ∀ x ∈ b, 0 < x)
    (hyes : listCornerIter a ∅ n = ∅)
    (hno : listCornerIter b ∅ n ≠ ∅) :
    numericEmptyRows a ≠ numericEmptyRows b := by
  rw [listCornerIter_eq a ha hpa] at hyes
  rw [listCornerIter_eq b hb hpb] at hno
  exact numericEmptyRows_ne_of_corner_return a b n ha hpa hb hpb hyes hno

end AllDiagrams
