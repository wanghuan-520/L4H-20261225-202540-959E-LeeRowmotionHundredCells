import QuickStep
import Mathlib.Data.Finset.Lattice.Fold

namespace RowMotion

open Finset

/-- First cell outside the generated ideal along row i. It may lie beyond
the diagram boundary. -/
def rowBoundary (A : Finset (ℕ × ℕ)) (i : ℕ) : ℕ :=
  A.sup (fun x => if i ≤ x.1 then x.2 + 1 else 0)

theorem rowBoundary_le (A : Finset (ℕ × ℕ)) (i j : ℕ) :
    rowBoundary A i ≤ j ↔ ¬ ∃ y ∈ A, (i,j) ≤ y := by
  rw [rowBoundary, Finset.sup_le_iff]
  constructor
  · intro h
    rintro ⟨⟨u,v⟩,hy,hle⟩
    obtain ⟨hi,hj⟩ := Prod.mk_le_mk.mp hle
    have hh := h (u,v) hy
    simp [ite_eq_left hi] at hh
    omega
  · intro h
    rintro ⟨u,v⟩ hy
    change (if i ≤ u then v + 1 else 0) ≤ j
    split
    · rename_i hi
      by_contra hn
      exact h ⟨(u,v), hy, ⟨hi, by omega⟩⟩
    · exact Nat.zero_le _

/-- Check one candidate at each row boundary. The upper neighbour must lie
inside the ideal whenever the row is not the first. -/
def rowCornerStep (D : YoungDiagram) (A : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  ((range (D.colLen 0)).filter fun i =>
    rowBoundary A i < D.rowLen i ∧
      (i = 0 ∨ rowBoundary A i < rowBoundary A (i-1))).image
    (fun i => (i,rowBoundary A i))

theorem rowCornerStep_eq (D : YoungDiagram) (A : Finset (ℕ × ℕ)) :
    rowCornerStep D A = quickStep D A := by
  classical
  ext x
  rcases x with ⟨i,j⟩
  simp only [rowCornerStep, Finset.mem_image, Finset.mem_filter,
    Finset.mem_range, Prod.mk.injEq, quickStep]
  have inIdeal (r c : ℕ) : (∃ y ∈ A, (r,c) ≤ y) ↔ c < rowBoundary A r := by
    rw [← Nat.not_le, rowBoundary_le]
    simp
  rw [← rowBoundary_le]
  simp only [inIdeal, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen]
  constructor
  · rintro ⟨r, ⟨hr,hrow,hup⟩, rfl, rfl⟩
    refine ⟨hrow, le_rfl, hup, ?_⟩
    by_cases hz : rowBoundary A r = 0
    · exact Or.inl hz
    · exact Or.inr (by omega)
  · rintro ⟨hcell, hj, hup, hleft⟩
    have he : rowBoundary A i = j := by
      rcases hleft with hz | hprev <;> omega
    have hmem : (i, j) ∈ D := YoungDiagram.mem_iff_lt_rowLen.mpr hcell
    have hzero : (i,0) ∈ D := D.up_left_mem le_rfl (Nat.zero_le _) hmem
    exact ⟨i, ⟨YoungDiagram.mem_iff_lt_colLen.mp hzero, he ▸ hcell, he ▸ hup⟩, rfl, he⟩

end RowMotion
