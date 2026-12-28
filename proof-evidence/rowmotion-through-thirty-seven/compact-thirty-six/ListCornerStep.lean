import RowCornerStep

namespace RowMotion

open Finset

/-- The row-interval lengths are already supplied in the row encoding. -/
def listCornerStep (w : List Nat) (A : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  ((range w.length).filter fun i =>
    rowBoundary A i < w[i]?.getD 0 ∧
      (i = 0 ∨ rowBoundary A i < rowBoundary A (i-1))).image
    (fun i => (i,rowBoundary A i))

theorem listCornerStep_eq (D : YoungDiagram) (A : Finset (ℕ × ℕ)) :
    listCornerStep D.rowLens A = rowCornerStep D A := by
  unfold listCornerStep rowCornerStep
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, YoungDiagram.length_rowLens]
  constructor
  · rintro ⟨hi,hrow,hup⟩
    have hi' : i < D.rowLens.length := D.length_rowLens.symm ▸ hi
    rw [List.getElem?_eq_getElem hi', Option.getD_some, YoungDiagram.get_rowLens] at hrow
    exact ⟨hi,hrow,hup⟩
  · rintro ⟨hi,hrow,hup⟩
    have hi' : i < D.rowLens.length := D.length_rowLens.symm ▸ hi
    rw [List.getElem?_eq_getElem hi', Option.getD_some, YoungDiagram.get_rowLens]
    exact ⟨hi,hrow,hup⟩

end RowMotion

namespace RowMotion

open Finset

/-- The candidate rows are the first row and those immediately below an
antichain cell. The row boundaries still select exactly the minimal cells. -/
def sparseListCornerStep (w : List Nat) (A : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  ((insert 0 (A.image fun x => x.1 + 1)).filter fun i =>
    rowBoundary A i < w[i]?.getD 0 ∧
      (i = 0 ∨ rowBoundary A i < rowBoundary A (i-1))).image
    (fun i => (i,rowBoundary A i))

private theorem boundary_lt_requires_row (A : Finset (ℕ × ℕ)) (i : ℕ)
    (_hi : i ≠ 0) (h : rowBoundary A i < rowBoundary A (i-1)) :
    ∃ x ∈ A, x.1 + 1 = i := by
  by_contra! hneg
  have he : rowBoundary A i = rowBoundary A (i-1) := by
    unfold rowBoundary
    apply Finset.sup_congr rfl
    intro x hx
    have hl : i ≤ x.1 ↔ i-1 ≤ x.1 := by
      have hn := hneg x hx
      omega
    simp only [hl]
  exact (ne_of_lt h) he

theorem sparseListCornerStep_eq (w : List Nat) (A : Finset (ℕ × ℕ)) :
    sparseListCornerStep w A = listCornerStep w A := by
  unfold sparseListCornerStep listCornerStep
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro ⟨_,hrow,hup⟩
    have hi : i < w.length := by
      by_contra! hn
      rw [List.getElem?_eq_none hn] at hrow
      simp at hrow
    exact ⟨hi,hrow,hup⟩
  · rintro ⟨_,hrow,hup⟩
    refine ⟨?_,hrow,hup⟩
    rcases hup with hi | hup
    · exact Or.inl hi
    · by_cases hi : i = 0
      · exact Or.inl hi
      · exact Or.inr (boundary_lt_requires_row A i hi hup)

end RowMotion
