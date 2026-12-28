import Area39OrbitCounts

namespace AllDiagrams

open RowMotion Finset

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

theorem orbitSegment_count_of_returns (w : List Nat) (s n : Nat) (checks : List Nat)
    (hw : w.SortedGE) (hp : ∀ x ∈ w, 0 < x) (hn : 0 < n)
    (hret : (orbitSegment w s n ∅).2 = ∅)
    (hexclude : ∀ k ∈ checks, (orbitSegment w s k ∅).2 ≠ ∅)
    (hsieve : ∀ d ∈ List.range n, 0 < d → d ∣ n → ∃ k ∈ checks, d ∣ k) :
    listCornerEmptySize s w = (orbitSegment w s n ∅).1 := by
  let f := sparseListCornerStep w
  let a : Finset Cell := ∅
  let p := Function.minimalPeriod f a
  have hperiod : Function.IsPeriodicPt f n a := by
    change f^[n] a = a
    simpa only [orbitSegment_state] using hret
  have hpos : 0 < p := hperiod.minimalPeriod_pos hn
  have hd : p ∣ n := Function.isPeriodicPt_iff_minimalPeriod_dvd.mp hperiod
  have hmin : p = n := by
    by_contra hne
    have hlt : p < n := Nat.lt_of_le_of_ne (Nat.le_of_dvd hn hd) hne
    obtain ⟨k, hk, hpk⟩ := hsieve p (List.mem_range.mpr hlt) hpos hd
    apply hexclude k hk
    rw [orbitSegment_state]
    exact Function.isPeriodicPt_iff_minimalPeriod_dvd.mpr hpk
  have hnd : (visit f n a).Nodup := visit_nodup_of_le_period f n a (by rw [← hmin])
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
  have hr : stepIter (byRows w) a n = a := by
    rw [step_iter, ← hstep, ← hf]
    exact hperiod
  have he : listCornerFirstOrbit w a = (visit f n a).toFinset := by
    calc
      listCornerFirstOrbit w a = leeOrbit (byRows w) a := by
        conv_lhs => rw [← hrows]
        exact listCornerFirstOrbit_eq _ _ (empty_anti _)
      _ = numericEmptyOrbit w := by
        rw [numericEmptyOrbit_eq, fusedOrbit_eq w hw hp, linOrbit_eq, orbit_eq _ _ (empty_anti _)]
      _ = (visit f n a).toFinset := by
        rw [numericEmptyOrbit_eq_prefix w n hw hp hn hr, ← hf]
  rw [listCornerEmptySize, he, Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map]
  change ((visit f n a).toFinset.filter (fun B => s = B.card)).card =
    (orbitSegment w s n a).1
  have hfilter : ((visit f n a).toFinset.filter (fun B => s = B.card)) =
      ((visit f n a).toFinset.filter (fun B => B.card = s)) := by
    ext B
    simp only [Finset.mem_filter]
    exact and_congr_right (fun _ => eq_comm)
  rw [hfilter, hnd.card_eq_countP, orbitSegment_count]

end AllDiagrams
