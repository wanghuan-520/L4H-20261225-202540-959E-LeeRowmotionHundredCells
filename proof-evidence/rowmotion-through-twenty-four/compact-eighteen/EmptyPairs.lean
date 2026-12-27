import CompactRows

namespace AllDiagrams
open RowMotion

/-- Count the two-element antichains in the orbit that contains the empty antichain. -/
def emptyPairs (w : List ℕ) : ℕ :=
  ((fusedOrbit w ∅).val.map Finset.card).count 2

private noncomputable def bagEmptyPairs (bag : Multiset (Multiset ℕ)) : ℕ :=
  ((bag.filter (fun t => 0 ∈ t)).map (Multiset.count 2)).sum

private theorem bagEmptyPairs_read (D : YoungDiagram) :
    bagEmptyPairs (leeBag D) = ((leeOrbit D ∅).val.map Finset.card).count 2 := by
  classical
  rw [bagEmptyPairs,leeBag,← antiT_eq D,Multiset.filter_map]
  have h : ((antiT D).image (leeOrbit D)).val.filter
      (fun x => 0 ∈ x.val.map Finset.card) = ({leeOrbit D ∅} : Multiset _) := by
    have hf : ((antiT D).image (leeOrbit D)).filter
        (fun x => 0 ∈ x.val.map Finset.card) = {leeOrbit D ∅} := by
      ext O
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · exact fun ⟨ho,hz⟩ => (empty_unique D O ho).mp hz
      · rintro rfl
        have ho : leeOrbit D ∅ ∈ (antiT D).image (leeOrbit D) :=
          Finset.mem_image.mpr ⟨∅,empty_anti D,rfl⟩
        exact ⟨ho,(empty_unique D _ ho).mpr rfl⟩
    exact congrArg Finset.val hf
  simp only [Function.comp_def]
  rw [h,Multiset.map_map]
  simp

theorem emptyPairs_inv (D E : YoungDiagram) (h : leeBag D = leeBag E) :
    emptyPairs D.rowLens = emptyPairs E.rowLens := by
  have hr (A : YoungDiagram) : emptyPairs A.rowLens = bagEmptyPairs (leeBag A) := by
    rw [emptyPairs, fusedOrbit_eq _ A.rowLens_sorted A.pos_of_mem_rowLens, byRows_eq,
      linOrbit_eq, orbit_eq A ∅ (empty_anti A), bagEmptyPairs_read]
  rw [hr, hr, h]

private theorem rows_injective : Function.Injective YoungDiagram.rowLens :=
  fun _ _ h => YoungDiagram.equivListRowLens.injective (Subtype.ext h)

theorem exact_bucket_pairs_sound (n : ℕ) (data : List Bucket)
    (hcover : ∀ w ∈ narrowRows n, ∃ g ∈ data, w ∈ g.2)
    (hkeys : (data.map Prod.fst).Nodup)
    (hhist : ∀ g ∈ data, ∀ w ∈ g.2, shortKey w = g.1)
    (hcheck : ∀ g ∈ data,
      (preflight g || distinguishes emptyRows g || distinguishes emptyOnes g ||
        distinguishes emptyPairs g) = true)
    {D E : YoungDiagram} (hd : D.card = n) (he : E.card = n)
    (hD : D.rowLen 0 ≤ D.colLen 0) (hE : E.rowLen 0 ≤ E.colLen 0)
    (hb : leeBag D = leeBag E) : D = E ∨ D = E.transpose := by
  obtain ⟨a,ha,haD⟩ := hcover D.rowLens (narrowRows_mem D hd hD)
  obtain ⟨b,hb',hbE⟩ := hcover E.rowLens (narrowRows_mem E he hE)
  have hHist := shortKey_inv D E hb
  rw [hhist a ha _ haD, hhist b hb' _ hbE] at hHist
  have e := same_hist_same_bucket data hkeys ha hb' hHist
  subst b
  have h := hcheck a ha
  simp only [Bool.or_eq_true] at h
  rcases h with ((h | h) | h) | h
  · have h' := List.all_eq_true.mp (List.all_eq_true.mp h _ haD) _ hbE
    simp only [byRows_eq, Bool.or_eq_true, decide_eq_true_eq] at h'
    exact h'.imp YoungDiagram.ext YoungDiagram.ext
  · exact Or.inl (rows_injective
      (distinguishes_sound _ a h haD hbE (emptyRows_invariant hb)))
  · exact Or.inl (rows_injective
      (distinguishes_sound _ a h haD hbE (emptyOnes_inv D E hb)))
  · exact Or.inl (rows_injective
      (distinguishes_sound _ a h haD hbE (emptyPairs_inv D E hb)))

end AllDiagrams

#print axioms AllDiagrams.exact_bucket_pairs_sound
