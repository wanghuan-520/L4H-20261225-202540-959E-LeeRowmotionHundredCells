import FastScore

namespace AllDiagrams

open Finset

/-- Run a length-k prefix of a trajectory by carrying the current state forward. -/
def visit {α : Type} (f : α → α) : ℕ → α → List α
  | 0, _ => []
  | k+1, a => a :: visit f k (f a)

theorem mem_visit {α : Type} (f : α → α) (k : ℕ) (a b : α) :
    b ∈ visit f k a ↔ ∃ j < k, f^[j] a = b := by
  induction k generalizing a with
  | zero => simp [visit]
  | succ k ih =>
    rw [visit, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨j,hj,h⟩)
      · exact ⟨0, Nat.zero_lt_succ _, rfl⟩
      · exact ⟨j+1, by omega, by rwa [Function.iterate_succ_apply]⟩
    · rintro ⟨j,hj,h⟩
      cases j with
      | zero => exact .inl h.symm
      | succ j =>
        exact .inr ⟨j, by omega, by simpa only [Function.iterate_succ_apply] using h⟩

def linOrbit (D : YoungDiagram) (A : Finset (ℕ × ℕ)) : Finset (Finset (ℕ × ℕ)) :=
  (visit (RowMotion.step D) (RowMotion.antiT D).card A).toFinset

theorem linOrbit_eq (D : YoungDiagram) (A : Finset (ℕ × ℕ)) :
    linOrbit D A = RowMotion.orbit D A := by
  ext B
  rw [linOrbit, List.mem_toFinset, mem_visit, RowMotion.orbit, Finset.mem_image]
  have eq (j : ℕ) : (RowMotion.step D)^[j] A = RowMotion.stepIter D A j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', ih, RowMotion.stepIter]
  simp only [eq,Finset.mem_range]

def linScore (w : List ℕ) : List (List ℕ) :=
  let D := RowMotion.byRows w
  insSort (((RowMotion.antiT D).image (linOrbit D)).val.map fun O =>
    insSort (O.val.map Finset.card))

theorem linScore_eq (w : List ℕ) : linScore w = fastScore w := by
  simp [linScore, linOrbit_eq, fastScore, RowMotion.bag, Multiset.map_map]

end AllDiagrams
