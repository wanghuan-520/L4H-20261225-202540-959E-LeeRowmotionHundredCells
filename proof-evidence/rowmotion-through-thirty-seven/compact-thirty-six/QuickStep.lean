import SingletonReturnCount

namespace RowMotion

open Finset

/-- A cell of the complement of the generated order ideal is minimal exactly
when its existing up and left neighbours lie in the ideal. -/
def quickStep (D : YoungDiagram) (A : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  D.cells.filter fun x =>
    (¬ ∃ y ∈ A, x ≤ y) ∧
      (x.1 = 0 ∨ ∃ y ∈ A, (x.1 - 1, x.2) ≤ y) ∧
      (x.2 = 0 ∨ ∃ y ∈ A, (x.1, x.2 - 1) ≤ y)

theorem quickStep_eq (D : YoungDiagram) (A : Finset (ℕ × ℕ)) :
    quickStep D A = step D A := by
  classical
  ext x
  rcases x with ⟨i,j⟩
  simp only [quickStep, step, Finset.mem_filter]
  constructor
  · rintro ⟨hx, hout, hi, hj⟩
    refine ⟨⟨hx, hout⟩, ?_⟩
    rintro ⟨u,v⟩ ⟨_, hn⟩ hle
    obtain ⟨hU,hV⟩ := Prod.mk_le_mk.mp hle
    by_cases he : u = i
    · subst u
      by_cases hv : v = j
      · subst v
        rfl
      · exfalso
        have hv' : v ≤ j - 1 := by omega
        rcases hj with hz | ⟨y, hy, hd⟩
        · omega
        · exact hn ⟨y, hy, (show (i,v) ≤ (i,j-1) from ⟨le_rfl,hv'⟩).trans hd⟩
    · exfalso
      have hu' : u ≤ i - 1 := by omega
      rcases hi with hz | ⟨y,hy,hd⟩
      · omega
      · exact hn ⟨y, hy, (show (u,v) ≤ (i-1,j) from ⟨hu',hV⟩).trans hd⟩
  · rintro ⟨⟨hx,hout⟩, hmin⟩
    refine ⟨hx,hout,?_,?_⟩
    · by_cases hz : i = 0
      · exact Or.inl hz
      · right
        by_contra hnot
        have hp : (i-1,j) ∈ D.cells := D.up_left_mem (by omega) le_rfl hx
        have he := hmin (i-1,j) ⟨hp,hnot⟩ (show (i-1,j) ≤ (i,j) from ⟨by omega,le_rfl⟩)
        have hn : i - 1 = i := congrArg Prod.fst he
        omega
    · by_cases hz : j = 0
      · exact Or.inl hz
      · right
        by_contra hnot
        have hp : (i,j-1) ∈ D.cells := D.up_left_mem le_rfl (by omega) hx
        have he := hmin (i,j-1) ⟨hp,hnot⟩ (show (i,j-1) ≤ (i,j) from ⟨le_rfl,by omega⟩)
        have hn : j - 1 = j := congrArg Prod.snd he
        omega

def quickStepIter (D : YoungDiagram) (A : Finset (ℕ × ℕ)) : ℕ → Finset (ℕ × ℕ)
  | 0 => A
  | n+1 => quickStep D (quickStepIter D A n)

theorem quickStepIter_eq (D : YoungDiagram) (A : Finset (ℕ × ℕ)) (n : ℕ) :
    quickStepIter D A n = stepIter D A n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [quickStepIter,stepIter, quickStep_eq, ih]

end RowMotion

namespace AllDiagrams

open RowMotion Finset

def quickSingletonReturnCount (n : ℕ) (w : List ℕ) : ℕ :=
  ((byRows w).cells.filter (fun c => quickStepIter (byRows w) {c} n = {c})).card

theorem quickSingletonReturnCount_eq (n : ℕ) (w : List ℕ) :
    quickSingletonReturnCount n w = singletonReturnCount n w := by
  simp [quickSingletonReturnCount, singletonReturnCount, quickStepIter_eq]

end AllDiagrams
