import Target
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Powerset
namespace RowMotion
open Finset

def antiT (D : YoungDiagram) : Finset (Finset (ℕ × ℕ)) :=
  D.cells.powerset.filter fun A => ∀ x ∈ A, ∀ y ∈ A, x ≤ y → x = y

theorem antiT_eq (D : YoungDiagram) : antiT D = leeAntichains D := by
  classical
  ext A
  simp only [antiT,leeAntichains,mem_filter]

def step (D : YoungDiagram) (A : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  let F := D.cells.filter fun x => ¬ ∃ y ∈ A, x ≤ y
  F.filter fun x => ∀ y ∈ F, y ≤ x → y = x

theorem step_eq (D : YoungDiagram) (A : Finset (ℕ × ℕ)) : step D A = leeNext D A := by
  classical
  ext x
  simp only [step,leeNext,mem_filter]

theorem next_mem (D : YoungDiagram) (A : Finset (ℕ × ℕ)) : step D A ∈ antiT D := by
  classical
  rw [step_eq,antiT_eq]
  unfold leeNext leeAntichains
  simp only [mem_filter,mem_powerset]
  constructor
  · exact fun _ hx => (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
  · intro x hx y hy hxy
    exact hy.2 x hx.1 hxy

def stepIter (D : YoungDiagram) (A : Finset (ℕ × ℕ)) : ℕ → Finset (ℕ × ℕ)
  | 0 => A
  | n+1 => step D (stepIter D A n)

theorem step_iter (D : YoungDiagram) (A : Finset (ℕ × ℕ)) (n : ℕ) :
    stepIter D A n = (leeNext D)^[n] A := by
  induction n with
  | zero => rfl
  | succ n ih => rw [stepIter,Function.iterate_succ_apply',ih,step_eq]

end RowMotion
