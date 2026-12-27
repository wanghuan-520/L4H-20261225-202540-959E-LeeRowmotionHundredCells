import CompactRows

namespace AllDiagrams

open RowMotion

/-- Compare one pair using transpose equality or an invariant of the empty orbit. -/
private def pairCheck (a b : List ℕ) : Bool :=
  decide ((byRows a).cells = (byRows b).cells) ||
    decide ((byRows a).cells = (byRows b).transpose.cells) ||
    decide (emptyRows a ≠ emptyRows b) ||
    decide (emptyOnes a ≠ emptyOnes b)

def mixedCheck (g : Bucket) : Bool :=
  g.2.all fun a => g.2.all (pairCheck a)

theorem exact_bucket_mixed_sound (n : ℕ) (data : List Bucket)
    (hcover : ∀ w ∈ narrowRows n, ∃ g ∈ data, w ∈ g.2)
    (hkeys : (data.map Prod.fst).Nodup)
    (hhist : ∀ g ∈ data, ∀ w ∈ g.2, shortKey w = g.1)
    (hcheck : ∀ g ∈ data, mixedCheck g = true)
    {D E : YoungDiagram} (hd : D.card = n) (he : E.card = n)
    (hD : D.rowLen 0 ≤ D.colLen 0) (hE : E.rowLen 0 ≤ E.colLen 0)
    (hb : leeBag D = leeBag E) : D = E ∨ D = E.transpose := by
  obtain ⟨a, ha, hDa⟩ := hcover D.rowLens (narrowRows_mem D hd hD)
  obtain ⟨b, hb', hEb⟩ := hcover E.rowLens (narrowRows_mem E he hE)
  have hKey := shortKey_inv D E hb
  rw [hhist a ha _ hDa, hhist b hb' _ hEb] at hKey
  have e := same_hist_same_bucket data hkeys ha hb' hKey
  subst b
  have pass := List.all_eq_true.mp (List.all_eq_true.mp (hcheck a ha) _ hDa) _ hEb
  simp only [pairCheck, Bool.or_eq_true, decide_eq_true_eq, byRows_eq] at pass
  rcases pass with ((same | transpose) | differentLength) | differentOnes
  · exact Or.inl (YoungDiagram.ext same)
  · exact Or.inr (YoungDiagram.ext transpose)
  · exact (differentLength (emptyRows_invariant hb)).elim
  · exact (differentOnes (emptyOnes_inv D E hb)).elim

end AllDiagrams

#print axioms AllDiagrams.exact_bucket_mixed_sound
