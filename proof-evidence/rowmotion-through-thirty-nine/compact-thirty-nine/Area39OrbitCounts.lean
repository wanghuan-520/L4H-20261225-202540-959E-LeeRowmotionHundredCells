import ListCornerEmptyFeature
import PeriodPrefix
import Mathlib.Data.List.FinRange

namespace AllDiagrams

open RowMotion Finset

/-- Count states by size while retaining only the current state and a running count. -/
def orbitSegment (w : List Nat) (s : Nat) : Nat → Finset Cell → Nat × Finset Cell
  | 0, A => (0, A)
  | k+1, A =>
    let tail := orbitSegment w s k (sparseListCornerStep w A)
    ((if A.card = s then 1 else 0) + tail.1, tail.2)

theorem orbitSegment_add (w : List Nat) (s k l : Nat) (A : Finset Cell) :
    orbitSegment w s (k+l) A =
      (let first := orbitSegment w s k A
       let second := orbitSegment w s l first.2
       (first.1 + second.1, second.2)) := by
  induction k generalizing A with
  | zero => simp [orbitSegment]
  | succ k ih =>
    simp only [Nat.succ_add, orbitSegment, ih, Nat.add_assoc]

private theorem orbitSegment_state (w : List Nat) (s k : Nat) (A : Finset Cell) :
    (orbitSegment w s k A).2 = (sparseListCornerStep w)^[k] A := by
  induction k generalizing A with
  | zero => rfl
  | succ k ih =>
    simp only [orbitSegment, Function.iterate_succ_apply, ih]

private theorem orbitSegment_count (w : List Nat) (s k : Nat) (A : Finset Cell) :
    (orbitSegment w s k A).1 =
      (visit (sparseListCornerStep w) k A).countP (fun B => B.card = s) := by
  induction k generalizing A with
  | zero => rfl
  | succ k ih =>
    by_cases h : A.card = s <;> simp [orbitSegment, visit, h, ih, Nat.add_comm]

private theorem visit_eq_ofFn {α : Type} (f : α → α) (k : Nat) (a : α) :
    visit f k a = List.ofFn (fun j : Fin k => f^[j.val] a) := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    simp only [visit, List.ofFn_succ, Fin.val_zero, Fin.val_succ, Function.iterate_zero,
      id_eq, Function.iterate_succ_apply]
    rw [ih]

private theorem visit_nodup_of_le_period {α : Type} (f : α → α) (k : Nat) (a : α)
    (h : k ≤ Function.minimalPeriod f a) : (visit f k a).Nodup := by
  rw [visit_eq_ofFn]
  apply List.nodup_ofFn_ofInjective
  intro i j e
  apply Fin.ext
  exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod
    (i.isLt.trans_le h) (j.isLt.trans_le h)).mp e

private theorem proper_divisor_320 (d : Fin 320) (hp : 0 < d.val) (hd : d.val ∣ 320) :
    d.val ∣ 64 ∨ d.val ∣ 160 := by
  have h : ∀ e : Fin 320, 0 < e.val → e.val ∣ 320 → e.val ∣ 64 ∨ e.val ∣ 160 := by
    decide +kernel
  exact h d hp hd

theorem orbitSegment_count320 (w : List Nat) (hw : w.SortedGE)
    (hp : ∀ x ∈ w, 0 < x)
    (h320 : (orbitSegment w 1 320 ∅).2 = ∅)
    (h64 : (orbitSegment w 1 64 ∅).2 ≠ ∅)
    (h160 : (orbitSegment w 1 160 ∅).2 ≠ ∅) :
    numericEmptyOnes w = (orbitSegment w 1 320 ∅).1 := by
  let f := sparseListCornerStep w
  let a : Finset Cell := ∅
  let p := Function.minimalPeriod f a
  have hperiod : Function.IsPeriodicPt f 320 a := by
    change f^[320] a = a
    simpa only [orbitSegment_state] using h320
  have hpos : 0 < p := hperiod.minimalPeriod_pos (by decide)
  have hd : p ∣ 320 := Function.isPeriodicPt_iff_minimalPeriod_dvd.mp hperiod
  have hmin : p = 320 := by
    by_contra hn
    have hlt : p < 320 := Nat.lt_of_le_of_ne (Nat.le_of_dvd (by decide) hd) hn
    rcases proper_divisor_320 ⟨p, hlt⟩ hpos hd with h | h
    · apply h64
      rw [orbitSegment_state]
      exact Function.isPeriodicPt_iff_minimalPeriod_dvd.mpr h
    · apply h160
      rw [orbitSegment_state]
      exact Function.isPeriodicPt_iff_minimalPeriod_dvd.mpr h
  have hnd : (visit f 320 a).Nodup := visit_nodup_of_le_period f 320 a (by rw [← hmin])
  have hrows : (byRows w).rowLens = w := by
    rw [byRows, dite_eq_left hw]
    exact YoungDiagram.rowLens_ofRowLens_eq_self hp
  have hf : f = step (byRows w) := by
    funext S
    change sparseListCornerStep w S = step (byRows w) S
    rw [sparseListCornerStep_eq, ← quickStep_eq]
    exact (congrArg (fun rows => listCornerStep rows S) hrows.symm).trans
      ((listCornerStep_eq (byRows w) S).trans (rowCornerStep_eq (byRows w) S))
  have hstep : step (byRows w) = leeNext (byRows w) := funext (step_eq _)
  have hr : stepIter (byRows w) a 320 = a := by
    rw [step_iter, ← hstep, ← hf]
    exact hperiod
  rw [numericEmptyOnes, numericEmptyOrbit_eq_prefix w 320 hw hp (by decide) hr,
    Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map, ← hf]
  change ((visit f 320 a).toFinset.filter (fun B => 1 = B.card)).card =
    (orbitSegment w 1 320 a).1
  have he : ((visit f 320 a).toFinset.filter (fun B => 1 = B.card)) =
      ((visit f 320 a).toFinset.filter (fun B => B.card = 1)) := by
    ext B
    simp only [Finset.mem_filter]
    exact and_congr_right (fun _ => eq_comm)
  rw [he, hnd.card_eq_countP, orbitSegment_count]

end AllDiagrams
