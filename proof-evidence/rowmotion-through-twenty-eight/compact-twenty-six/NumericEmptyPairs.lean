import NumericPairChecks
import EmptyPairs

namespace AllDiagrams
open RowMotion Finset

/-- Count size-two antichains in the unique orbit containing the empty antichain. -/
def numericPairs (w : List ℕ) : ℕ :=
  ((numericEmptyOrbit w).val.map Finset.card).count 2

theorem numericPairs_eq (w : List ℕ) : numericPairs w = emptyPairs w := by
  rw [numericPairs, numericEmptyOrbit_eq, emptyPairs]

theorem numericPairs_inv (D E : YoungDiagram) (h : leeBag D = leeBag E) :
    numericPairs D.rowLens = numericPairs E.rowLens := by
  rw [numericPairs_eq, numericPairs_eq, emptyPairs_inv D E h]

theorem exact_bucket_numeric_pairs_sound (n : ℕ) (data : List Bucket)
    (hcover : ∀ w ∈ narrowRows n, ∃ g ∈ data, w ∈ g.2)
    (hkeys : (data.map Prod.fst).Nodup)
    (hhist : ∀ g ∈ data, ∀ w ∈ g.2, shortKey w = g.1)
    (hcheck : ∀ g ∈ data, (mixedCheck g || distinguishes numericPairs g) = true)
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
  rcases pass with pass | pass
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

end AllDiagrams

#print axioms AllDiagrams.exact_bucket_numeric_pairs_sound
