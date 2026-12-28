import SingletonReturn

namespace AllDiagrams

open RowMotion Finset

/-- Combine finitely many returning-singleton flags into one invariant key. -/
def singletonReturnSignature (steps : List Nat) (w : List Nat) : Nat :=
  steps.foldl (fun acc k => 2 * acc + singletonReturnKey k w) 0

theorem singletonReturnSignature_inv (steps : List Nat) (D E : YoungDiagram)
    (h : leeBag D = leeBag E) :
    singletonReturnSignature steps D.rowLens = singletonReturnSignature steps E.rowLens := by
  have he : (fun acc k => 2 * acc + singletonReturnKey k D.rowLens) =
      (fun acc k => 2 * acc + singletonReturnKey k E.rowLens) := by
    funext acc k
    rw [singletonReturnKey_inv D E h k]
  unfold singletonReturnSignature
  rw [he]

theorem exact_bucket_feature_sound (n : ℕ) (feature : List ℕ → ℕ) (data : List Bucket)
    (feature_inv : ∀ D E : YoungDiagram, leeBag D = leeBag E → feature D.rowLens = feature E.rowLens)
    (hcover : ∀ w ∈ narrowRows n, ∃ g ∈ data, w ∈ g.2)
    (hkeys : (data.map Prod.fst).Nodup)
    (hhist : ∀ g ∈ data, ∀ w ∈ g.2, shortKey w = g.1)
    (hcheck : ∀ g ∈ data, (mixedCheck g || distinguishes numericPairs g ||
      distinguishes feature g) = true)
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
  · have h := distinguishes_sound _ a pass hDa hEb (feature_inv D E hb)
    exact Or.inl (YoungDiagram.equivListRowLens.injective (Subtype.ext h))


end AllDiagrams
