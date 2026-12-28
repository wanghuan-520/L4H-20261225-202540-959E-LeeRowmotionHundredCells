import PeriodPrefix

namespace AllDiagrams

open RowMotion Finset

/-- Every antichain orbit has cardinality equal to its least positive return time. -/
theorem orbitCard_minimalPeriod (D : YoungDiagram) (A : Finset Cell) (ha : A ∈ antiT D) :
    (leeOrbit D A).card = Function.minimalPeriod (leeNext D) A := by
  classical
  obtain ⟨k, hk, hk'⟩ := returns D A ha
  have hp : 0 < Function.minimalPeriod (leeNext D) A :=
    Function.IsPeriodicPt.minimalPeriod_pos hk hk'
  let p := Function.minimalPeriod (leeNext D) A
  have he : leeOrbit D A = (Finset.range p).image (fun n => (leeNext D)^[n] A) := by
    ext B
    simp only [leeOrbit, Finset.mem_filter, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨_, n, hn⟩
      exact ⟨n % p, Nat.mod_lt _ hp, Function.iterate_mod_minimalPeriod_eq.trans hn⟩
    · rintro ⟨n, _, rfl⟩
      refine ⟨?_, n, rfl⟩
      rw [← antiT_eq, ← step_iter]
      exact step_mem D ha n
  rw [he, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj h
  exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod
    (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)).mp h

theorem singleton_mem_antiT (D : YoungDiagram) (c : Cell) :
    ({c} : Finset Cell) ∈ antiT D ↔ c ∈ D.cells := by
  simp [antiT]

/-- A bag detects whether some singleton antichain returns after n iterations. -/
theorem singletonReturn_iff_bag (D : YoungDiagram) (n : ℕ) :
    (∃ c ∈ D.cells, stepIter D {c} n = {c}) ↔
      ∃ t ∈ leeBag D, 1 ∈ t ∧ t.card ∣ n := by
  classical
  constructor
  · rintro ⟨c, hc, hr⟩
    let A : Finset Cell := {c}
    have ha : A ∈ antiT D := (singleton_mem_antiT D c).mpr hc
    have hA : A ∈ leeAntichains D := (antiT_eq D) ▸ ha
    have hOrbit : leeOrbit D A ∈ (leeAntichains D).image (leeOrbit D) :=
      Finset.mem_image.mpr ⟨A, hA, rfl⟩
    refine ⟨(leeOrbit D A).val.map Finset.card, ?_, ?_, ?_⟩
    · exact Multiset.mem_map.mpr ⟨leeOrbit D A, hOrbit, rfl⟩
    · have hSelf : A ∈ leeOrbit D A := Finset.mem_filter.mpr ⟨hA, 0, rfl⟩
      exact Multiset.mem_map.mpr ⟨A, hSelf, by simp [A]⟩
    · rw [Multiset.card_map]
      change (leeOrbit D A).card ∣ n
      rw [orbitCard_minimalPeriod D A ha]
      rw [step_iter] at hr
      exact Function.isPeriodicPt_iff_minimalPeriod_dvd.mp hr
  · rintro ⟨t, ht, hmem, hperiod⟩
    obtain ⟨O, hO, rfl⟩ := Multiset.mem_map.mp ht
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hO
    obtain ⟨B, hB, hcard⟩ := Multiset.mem_map.mp hmem
    obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp hcard
    have ha : A ∈ antiT D := (antiT_eq D).symm ▸ hA
    have hb : ({c} : Finset Cell) ∈ antiT D :=
      (antiT_eq D).symm ▸ (Finset.mem_filter.mp hB).1
    refine ⟨c, (singleton_mem_antiT D c).mp hb, ?_⟩
    have hm : ({c} : Finset Cell) ∈ linOrbit D A := by
      rwa [linOrbit_eq, orbit_eq D A ha]
    have hsame := same_orbit D ha hm
    rw [linOrbit_eq, linOrbit_eq, orbit_eq _ _ hb, orbit_eq _ _ ha] at hsame
    rw [Multiset.card_map] at hperiod
    change (leeOrbit D A).card ∣ n at hperiod
    rw [← hsame, orbitCard_minimalPeriod D {c} hb] at hperiod
    rw [step_iter]
    exact Function.isPeriodicPt_iff_minimalPeriod_dvd.mpr hperiod

/-- Compute the singleton-return flag as a natural-number key. -/
def singletonReturnKey (n : ℕ) (w : List ℕ) : ℕ :=
  if ((byRows w).cells.filter (fun c => stepIter (byRows w) {c} n = {c})).Nonempty
    then 1 else 0

theorem singletonReturnKey_inv (D E : YoungDiagram) (h : leeBag D = leeBag E) (n : ℕ) :
    singletonReturnKey n D.rowLens = singletonReturnKey n E.rowLens := by
  unfold singletonReturnKey
  rw [byRows_eq, byRows_eq]
  have hret :
      (∃ c ∈ D.cells, stepIter D {c} n = {c}) ↔
      (∃ c ∈ E.cells, stepIter E {c} n = {c}) := by
    rw [singletonReturn_iff_bag, singletonReturn_iff_bag, h]
  have eq :
      (D.cells.filter (fun c => stepIter D {c} n = {c})).Nonempty ↔
      (E.cells.filter (fun c => stepIter E {c} n = {c})).Nonempty := by
    simpa [Finset.Nonempty, Finset.mem_filter] using hret
  simp only [eq]

end AllDiagrams

namespace AllDiagrams

open RowMotion Finset

theorem numericMixedCheck_of_three_lengths {g : Bucket} {a b c : List ℕ}
    (hrows : g.2 = [a, b, c])
    (hAB : numericEmptyRows a ≠ numericEmptyRows b)
    (hAC : numericEmptyRows a ≠ numericEmptyRows c)
    (hBC : numericEmptyRows b ≠ numericEmptyRows c) :
    numericMixedCheck g = true := by
  simp [numericMixedCheck, hrows, hAB, Ne.symm hAB, hAC, Ne.symm hAC, hBC, Ne.symm hBC]

theorem exact_bucket_return_sound (n k : ℕ) (data : List Bucket)
    (hcover : ∀ w ∈ narrowRows n, ∃ g ∈ data, w ∈ g.2)
    (hkeys : (data.map Prod.fst).Nodup)
    (hhist : ∀ g ∈ data, ∀ w ∈ g.2, shortKey w = g.1)
    (hcheck : ∀ g ∈ data, (mixedCheck g || distinguishes numericPairs g ||
      distinguishes (singletonReturnKey k) g) = true)
    {D E : YoungDiagram} (hd : D.card = n) (he : E.card = n)
    (hD : D.rowLen 0 ≤ D.colLen 0) (hE : E.rowLen 0 ≤ E.colLen 0)
    (hb : leeBag D = leeBag E) : D = E ∨ D = E.transpose := by
  obtain ⟨a, ha, hDa⟩ := hcover D.rowLens (narrowRows_mem D hd hD)
  obtain ⟨b, hb', hEb⟩ := hcover E.rowLens (narrowRows_mem E he hE)
  have hKey := shortKey_inv D E hb
  rw [hhist a ha _ hDa, hhist b hb' _ hEb] at hKey
  have e := same_hist_same_bucket data hkeys ha hb' hKey
  subst b
  have pass := hcheck a ha
  simp only [Bool.or_eq_true] at pass
  rcases pass with (pass | pass) | pass
  · rw [← numericMixedCheck_eq] at pass
    have h := List.all_eq_true.mp (List.all_eq_true.mp pass _ hDa) _ hEb
    simp only [Bool.or_eq_true, decide_eq_true_eq, byRows_eq] at h
    rcases h with ((same | transpose) | differentLength) | differentOnes
    · exact Or.inl (YoungDiagram.ext same)
    · exact Or.inr (YoungDiagram.ext transpose)
    · exact (differentLength ((numericEmptyRows_eq _).trans ((emptyRows_invariant hb).trans (numericEmptyRows_eq _).symm))).elim
    · exact (differentOnes ((numericEmptyOnes_eq _).trans ((emptyOnes_inv D E hb).trans (numericEmptyOnes_eq _).symm))).elim
  · have h := distinguishes_sound _ a pass hDa hEb (numericPairs_inv D E hb)
    exact Or.inl (YoungDiagram.equivListRowLens.injective (Subtype.ext h))
  · have h := distinguishes_sound _ a pass hDa hEb (singletonReturnKey_inv D E hb k)
    exact Or.inl (YoungDiagram.equivListRowLens.injective (Subtype.ext h))

end AllDiagrams
