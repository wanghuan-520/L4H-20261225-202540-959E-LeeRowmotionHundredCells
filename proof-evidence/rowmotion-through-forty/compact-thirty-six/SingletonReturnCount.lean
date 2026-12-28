import SingletonReturn

namespace AllDiagrams

open RowMotion Finset

/-- Each returning singleton contributes once, even if its orbit contains
other returning singletons. -/
def singletonReturnCount (n : ℕ) (w : List ℕ) : ℕ :=
  ((byRows w).cells.filter (fun c => stepIter (byRows w) {c} n = {c})).card

noncomputable def bagReturnCount (n : ℕ) (bag : Multiset (Multiset ℕ)) : ℕ :=
  ((bag.filter (fun t => t.card ∣ n)).bind id).count 1

private noncomputable def returningClasses (D : YoungDiagram) (n : ℕ) :
    Finset (Finset (Finset Cell)) :=
  (classes D).filter (fun O => O.card ∣ n)

private theorem returningClasses_union (D : YoungDiagram) (n : ℕ) :
    (returningClasses D n).biUnion id =
      (antiT D).filter (fun A => stepIter D A n = A) := by
  classical
  ext B
  constructor
  · intro h
    obtain ⟨O, hO, hB⟩ := Finset.mem_biUnion.mp h
    obtain ⟨hclass, hdvd⟩ := Finset.mem_filter.mp hO
    obtain ⟨A, ha, rfl⟩ := Finset.mem_image.mp hclass
    have hb := (antiT_eq D).symm ▸ (Finset.mem_filter.mp hB).1
    have hm : B ∈ linOrbit D A := by rwa [linOrbit_eq, orbit_eq D A ha]
    have hsame := same_orbit D ha hm
    rw [linOrbit_eq, linOrbit_eq, orbit_eq _ _ hb, orbit_eq _ _ ha] at hsame
    rw [← hsame, orbitCard_minimalPeriod D B hb] at hdvd
    apply Finset.mem_filter.mpr
    refine ⟨hb, ?_⟩
    rw [step_iter]
    exact Function.isPeriodicPt_iff_minimalPeriod_dvd.mpr hdvd
  · intro h
    obtain ⟨hb, hret⟩ := Finset.mem_filter.mp h
    have hB : B ∈ leeAntichains D := (antiT_eq D) ▸ hb
    refine Finset.mem_biUnion.mpr ⟨leeOrbit D B, ?_, Finset.mem_filter.mpr ⟨hB, 0, rfl⟩⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_image.mpr ⟨B, hb, rfl⟩, ?_⟩
    rw [orbitCard_minimalPeriod D B hb]
    rw [step_iter] at hret
    exact Function.isPeriodicPt_iff_minimalPeriod_dvd.mp hret

/-- Count the size-one elements of a disjoint collection of orbit sets. -/
private theorem count_union_singletons (S : Finset (Finset (Finset Cell)))
    (hd : (S : Set (Finset (Finset Cell))).PairwiseDisjoint id) :
    ((S.val.map (fun O : Finset (Finset Cell) => O.val.map Finset.card)).bind id).count 1 =
      ((S.biUnion id).filter fun A => A.card = 1).card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert U S hu ih =>
    have hS : (S : Set (Finset (Finset Cell))).PairwiseDisjoint id := by
      intro X hX Y hY hXY
      exact hd (mem_insert_of_mem hX) (mem_insert_of_mem hY) hXY
    have hz : Disjoint U (S.biUnion id) := by
      simp only [Finset.disjoint_biUnion_right]
      intro V hV
      exact hd (mem_insert_self _ _) (mem_insert_of_mem hV) (ne_of_mem_of_not_mem hV hu).symm
    rw [Finset.insert_val_of_notMem hu, Multiset.map_cons, Multiset.cons_bind,
      Multiset.count_add, ih hS, Finset.biUnion_insert, Finset.filter_union,
      Finset.card_union_of_disjoint]
    · simp only [id_eq, Multiset.count_map, Finset.card, eq_comm]
      rfl
    · exact hz.mono (filter_subset _ _) (filter_subset _ _)

private theorem returningClasses_disjoint (D : YoungDiagram) (n : ℕ) :
    (returningClasses D n : Set (Finset (Finset Cell))).PairwiseDisjoint id := by
  classical
  intro X hX Y hY hne
  exact classes_disjoint D (Finset.mem_filter.mp hX).1 (Finset.mem_filter.mp hY).1 hne

private theorem singleton_returning_count (D : YoungDiagram) (n : ℕ) :
    (((antiT D).filter (fun A => stepIter D A n = A)).filter (fun A => A.card = 1)).card =
      (D.cells.filter (fun c => stepIter D {c} n = {c})).card := by
  classical
  have eq : ((antiT D).filter (fun A => stepIter D A n = A)).filter (fun A => A.card = 1) =
      (D.cells.filter (fun c => stepIter D {c} n = {c})).image (fun c => {c}) := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨ha, hret⟩, hcard⟩
      obtain ⟨c, hc, rfl⟩ := (singleton_iff D A).mp ⟨ha, hcard⟩
      exact ⟨c, ⟨hc, hret⟩, rfl⟩
    · rintro ⟨c, ⟨hc, hret⟩, rfl⟩
      refine ⟨⟨(singleton_mem_antiT D c).mpr hc, hret⟩, by simp⟩
  rw [eq, Finset.card_image_of_injective]
  exact fun _ _ h => Finset.singleton_inj.mp h

/-- The bag recovers the exact number of singleton states fixed by n steps. -/
theorem bagReturnCount_read (D : YoungDiagram) (n : ℕ) :
    bagReturnCount n (leeBag D) = singletonReturnCount n D.rowLens := by
  classical
  unfold bagReturnCount singletonReturnCount
  rw [byRows_eq]
  change ((((classes D).val.map (fun O : Finset (Finset Cell) => O.val.map Finset.card)).filter
    (fun t => t.card ∣ n)).bind id).count 1 = _
  rw [Multiset.filter_map]
  simp only [Function.comp_def, Multiset.card_map]
  change (((returningClasses D n).val.map (fun O : Finset (Finset Cell) =>
    O.val.map Finset.card)).bind id).count 1 = _
  rw [count_union_singletons _ (returningClasses_disjoint D n), returningClasses_union,
    singleton_returning_count]

theorem singletonReturnCount_inv (D E : YoungDiagram) (h : leeBag D = leeBag E) (n : ℕ) :
    singletonReturnCount n D.rowLens = singletonReturnCount n E.rowLens := by
  rw [← bagReturnCount_read D, ← bagReturnCount_read E, h]

end AllDiagrams
