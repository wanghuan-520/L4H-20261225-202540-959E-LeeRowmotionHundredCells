import NumericEmptyPairs
import Mathlib.Dynamics.PeriodicPts.Defs

namespace AllDiagrams

open RowMotion Finset

/-- The bag determines the least positive return time of the empty antichain. -/
theorem emptyLength_minimalPeriod (D : YoungDiagram) :
    emptyLength D = Function.minimalPeriod (leeNext D) ∅ := by
  classical
  obtain ⟨k, hk, hk'⟩ := returns D ∅ (empty_anti D)
  have hp : 0 < Function.minimalPeriod (leeNext D) (∅ : Finset Cell) :=
    Function.IsPeriodicPt.minimalPeriod_pos hk hk'
  let p := Function.minimalPeriod (leeNext D) (∅ : Finset Cell)
  have he : leeOrbit D ∅ = (Finset.range p).image (fun n => (leeNext D)^[n] ∅) := by
    ext A
    simp only [leeOrbit, Finset.mem_filter, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨_, n, hn⟩
      refine ⟨n % p, Nat.mod_lt _ hp, ?_⟩
      exact (Function.iterate_mod_minimalPeriod_eq (f := leeNext D) (x := ∅)).trans hn
    · rintro ⟨n, _, rfl⟩
      refine ⟨?_, n, rfl⟩
      rw [← antiT_eq, ← step_iter]
      exact step_mem D (empty_anti D) n
  unfold emptyLength
  rw [he, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj h
  exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod
    (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)).mp h

theorem numericEmptyRows_eq_emptyLength (w : List ℕ)
    (hs : w.SortedGE) (hp : ∀ x ∈ w, 0 < x) :
    numericEmptyRows w = emptyLength (byRows w) := by
  rw [numericEmptyRows, numericEmptyOrbit_eq, fusedOrbit_eq w hs hp,
    linOrbit_eq, orbit_eq _ _ (empty_anti _), emptyLength]

theorem numericEmptyRows_ne_of_return (a b : List ℕ) (n : ℕ)
    (ha : a.SortedGE) (hpa : ∀ x ∈ a, 0 < x)
    (hb : b.SortedGE) (hpb : ∀ x ∈ b, 0 < x)
    (hyes : stepIter (byRows a) ∅ n = ∅)
    (hno : stepIter (byRows b) ∅ n ≠ ∅) :
    numericEmptyRows a ≠ numericEmptyRows b := by
  intro h
  rw [numericEmptyRows_eq_emptyLength a ha hpa, numericEmptyRows_eq_emptyLength b hb hpb,
    emptyLength_minimalPeriod, emptyLength_minimalPeriod] at h
  rw [step_iter] at hyes
  apply hno
  rw [step_iter]
  change Function.IsPeriodicPt (leeNext (byRows b)) n ∅
  rw [Function.isPeriodicPt_iff_minimalPeriod_dvd, ← h]
  exact (Function.isPeriodicPt_iff_minimalPeriod_dvd).mp hyes

theorem numericMixedCheck_of_doubleton {g : Bucket} {a b : List ℕ}
    (hrows : g.2 = [a, b]) (hne : numericEmptyRows a ≠ numericEmptyRows b) :
    numericMixedCheck g = true := by
  simp [numericMixedCheck, hrows, hne, Ne.symm hne]

end AllDiagrams
