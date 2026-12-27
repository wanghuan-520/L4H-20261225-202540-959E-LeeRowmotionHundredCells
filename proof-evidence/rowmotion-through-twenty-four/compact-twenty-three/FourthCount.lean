import NumericPairChecks

namespace AllDiagrams
open RowMotion Finset

/-- The global fourth coefficient of the antichain-size histogram. -/
def numericFour (w : List ℕ) : ℕ :=
  weighted (fun i => w[i]?.getD 0) 0 w.length (w[0]?.getD 0)
    (fun x => if x = 4 then 1 else 0)

theorem numericFour_eq (D : YoungDiagram) :
    numericFour D.rowLens = ((leeBag D).bind id).count 4 := by
  rw [entire_hist, ← fastAnti_eq, ← fastAntiRows_eq]
  unfold numericFour
  rw [weighted_eq]
  let s := fastAntiRows D.rowLens
  change (∑ A ∈ s, if A.card = 4 then 1 else 0) = (s.val.map Finset.card).count 4
  rw [Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map]
  change _ = (s.filter (fun A => 4 = A.card)).card
  simpa only [eq_comm (a := 4)] using
    (Finset.card_filter (fun A : Finset Cell => 4 = A.card) s).symm

theorem numericFour_inv (D E : YoungDiagram) (h : leeBag D = leeBag E) :
    numericFour D.rowLens = numericFour E.rowLens := by
  rw [numericFour_eq, numericFour_eq, h]

theorem exact_bucket_four_sound (n : ℕ) (data : List Bucket)
    (hcover : ∀ w ∈ narrowRows n, ∃ g ∈ data, w ∈ g.2)
    (hkeys : (data.map Prod.fst).Nodup)
    (hhist : ∀ g ∈ data, ∀ w ∈ g.2, shortKey w = g.1)
    (hcheck : ∀ g ∈ data, (mixedCheck g || distinguishes numericFour g) = true)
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
  · have h := distinguishes_sound _ a pass hDa hEb (numericFour_inv D E hb)
    exact Or.inl (YoungDiagram.equivListRowLens.injective (Subtype.ext h))

end AllDiagrams

#print axioms AllDiagrams.exact_bucket_four_sound
