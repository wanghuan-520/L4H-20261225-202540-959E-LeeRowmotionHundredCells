import PeriodComparison

namespace AllDiagrams

open RowMotion Finset

/-- Any positive return to the empty antichain certifies an exhaustive orbit prefix. -/
theorem numericEmptyOrbit_eq_prefix (w : List ℕ) (k : ℕ)
    (hs : w.SortedGE) (hp : ∀ x ∈ w, 0 < x)
    (hk : 0 < k) (hr : stepIter (byRows w) ∅ k = ∅) :
    numericEmptyOrbit w = (visit (step (byRows w)) k ∅).toFinset := by
  classical
  let D := byRows w
  have hstep : step D = leeNext D := funext (step_eq D)
  rw [step_iter] at hr
  have hperiod : Function.IsPeriodicPt (leeNext D) k ∅ := hr
  rw [numericEmptyOrbit_eq, fusedOrbit_eq w hs hp, linOrbit_eq, orbit_eq _ _ (empty_anti _)]
  change leeOrbit D ∅ = (visit (step D) k ∅).toFinset
  rw [hstep]
  ext B
  rw [List.mem_toFinset, mem_visit]
  simp only [leeOrbit, Finset.mem_filter]
  constructor
  · rintro ⟨_, j, hj⟩
    exact ⟨j % k, Nat.mod_lt _ hk, (hperiod.iterate_mod_apply j).trans hj⟩
  · rintro ⟨j, _, rfl⟩
    refine ⟨?_, j, rfl⟩
    rw [← antiT_eq, ← step_iter]
    exact step_mem _ (empty_anti _) j

-- The list can be computed by carrying the current state forward, and duplicate
-- antichains are removed before counting them.
def prefixCount (w : List ℕ) (k c : ℕ) : ℕ :=
  (((visit (step (byRows w)) k ∅).toFinset).val.map Finset.card).count c

theorem numericEmptyOnes_eq_prefix (w : List ℕ) (k : ℕ)
    (hs : w.SortedGE) (hp : ∀ x ∈ w, 0 < x)
    (hk : 0 < k) (hr : stepIter (byRows w) ∅ k = ∅) :
    numericEmptyOnes w = prefixCount w k 1 := by
  rw [numericEmptyOnes, numericEmptyOrbit_eq_prefix w k hs hp hk hr, prefixCount]

theorem numericPairs_eq_prefix (w : List ℕ) (k : ℕ)
    (hs : w.SortedGE) (hp : ∀ x ∈ w, 0 < x)
    (hk : 0 < k) (hr : stepIter (byRows w) ∅ k = ∅) :
    numericPairs w = prefixCount w k 2 := by
  rw [numericPairs, numericEmptyOrbit_eq_prefix w k hs hp hk hr, prefixCount]

theorem numericMixedCheck_singletons_of_doubleton {g : Bucket} {a b : List ℕ}
    (hrows : g.2 = [a, b]) (hne : numericEmptyOnes a ≠ numericEmptyOnes b) :
    numericMixedCheck g = true := by
  simp [numericMixedCheck, hrows, hne, Ne.symm hne]

theorem distinguishes_of_doubleton {g : Bucket} {a b : List ℕ} {key : List ℕ → ℕ}
    (hrows : g.2 = [a, b]) (hne : key a ≠ key b) :
    distinguishes key g = true := by
  simp [distinguishes, hrows, hne, Ne.symm hne]

theorem numericMixedCheck_of_triple {g : Bucket} {a b c : List ℕ}
    (hrows : g.2 = [a, b, c])
    (hAB : numericEmptyRows a ≠ numericEmptyRows b)
    (hAC : numericEmptyRows a ≠ numericEmptyRows c)
    (hBC : (byRows b).cells = (byRows c).transpose.cells)
    (hCB : (byRows c).cells = (byRows b).transpose.cells) :
    numericMixedCheck g = true := by
  simp [numericMixedCheck, hrows, hAB, Ne.symm hAB, hAC, Ne.symm hAC, hBC, hCB]

end AllDiagrams
