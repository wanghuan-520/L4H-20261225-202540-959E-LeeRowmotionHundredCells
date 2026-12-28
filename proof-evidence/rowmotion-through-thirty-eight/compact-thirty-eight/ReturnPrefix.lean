import RowCornerStep
import MemoKey

namespace AllDiagrams

open RowMotion Finset

/-- Traverse until the first positive return, with a separate fuel bound. -/
def visitUntil {α : Type} [DecidableEq α] (f : α → α) (start : α) :
    Nat → α → List α
  | 0, _ => []
  | fuel+1, a => a :: if f a = start then [] else visitUntil f start fuel (f a)

private theorem visitUntil_length_mem {α : Type} [DecidableEq α]
    (f : α → α) (a : α) (k p j : Nat)
    (hfst : ∀ i, 0 < i → i < p → f^[i] a ≠ a)
    (hperiod : f^[p] a = a) (hj : j ≤ p) (hk : p-j ≤ k) :
    visitUntil f a k (f^[j] a) = visit f (p-j) (f^[j] a) ∨ j = p := by
  induction k generalizing j with
  | zero =>
    exact Or.inr (by omega)
  | succ k ih =>
    by_cases hEq : j = p
    · exact Or.inr hEq
    left
    have hlt : j < p := by omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (show p-j ≠ 0 by omega)
    rw [visitUntil, hd, visit]
    have hs : f (f^[j] a) = f^[j+1] a := by rw [Function.iterate_succ_apply']
    rw [hs]
    split
    · rename_i hr
      have e : j+1 = p := by
        by_contra hne
        exact hfst (j+1) (by omega) (by omega) hr
      have hd' : d = 0 := by omega
      simp [hd', visit]
    · rename_i hr
      have hNext : j+1 < p := by
        by_contra h
        have e : j+1 = p := by omega
        exact hr (e.symm ▸ hperiod)
      rcases ih (j+1) (by omega) (by omega) with hn | h
      · rw [hn, show p-(j+1)=d by omega]
      · omega

private theorem visitUntil_minimalPeriod {α : Type} [DecidableEq α]
    (f : α → α) (a : α) (fuel : Nat)
    (hp0 : 0 < Function.minimalPeriod f a) (hf : Function.minimalPeriod f a ≤ fuel) :
    visitUntil f a fuel a = visit f (Function.minimalPeriod f a) a := by
  let p := Function.minimalPeriod f a
  have hne : ∀ i, 0 < i → i < p → f^[i] a ≠ a := by
    intro i hip hil he
    have hd := Function.isPeriodicPt_iff_minimalPeriod_dvd.mp he
    exact (not_le_of_gt hil) (Nat.le_of_dvd hip hd)
  have hperiod : f^[p] a = a := Function.isPeriodicPt_minimalPeriod f a
  rcases visitUntil_length_mem f a fuel p 0 hne hperiod (Nat.zero_le _) (by simpa using hf) with h | h
  · simpa using h
  · omega

def firstCornerOrbit (w : List Nat) (A : Finset Cell) : Finset (Finset Cell) :=
  (visitUntil (rowCornerStep (byRows w)) A ((memoShortKey w).headD 0) A).toFinset

theorem firstCornerOrbit_eq (D : YoungDiagram) (A : Finset Cell) (ha : A ∈ antiT D) :
    firstCornerOrbit D.rowLens A = leeOrbit D A := by
  classical
  let p := Function.minimalPeriod (leeNext D) A
  have hStep : rowCornerStep (byRows D.rowLens) = leeNext D := by
    funext S
    rw [byRows_eq, rowCornerStep_eq, quickStep_eq, step_eq]
  have ht : (memoShortKey D.rowLens).headD 0 = (antiT D).card := by
    rw [memoShortKey_eq, numericShortKey_eq, shortKey, List.headD_cons,
      fastAntiRows_byRows _ D.rowLens_sorted D.pos_of_mem_rowLens, byRows_eq]
    simp
  have he : (leeOrbit D A).card = p := orbitCard_minimalPeriod D A ha
  obtain ⟨k,hk,hk'⟩ := returns D A ha
  have hp : 0 < p := Function.IsPeriodicPt.minimalPeriod_pos hk hk'
  have hf : p ≤ (antiT D).card := by
    rw [← he, antiT_eq]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  rw [firstCornerOrbit, hStep, ht, visitUntil_minimalPeriod _ _ _ hp hf]
  ext B
  rw [List.mem_toFinset, mem_visit]
  simp only [leeOrbit, Finset.mem_filter]
  constructor
  · rintro ⟨j,_,rfl⟩
    refine ⟨?_,j,rfl⟩
    rw [← antiT_eq, ← step_iter]
    exact step_mem D ha j
  · rintro ⟨_,j,hj⟩
    exact ⟨j%p,Nat.mod_lt _ hp, Function.iterate_mod_minimalPeriod_eq.trans hj⟩

end AllDiagrams
