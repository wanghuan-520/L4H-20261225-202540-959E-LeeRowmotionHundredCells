import Period

namespace RowMotion
open Finset

noncomputable def classes (D : YoungDiagram) : Finset (Finset (Finset (ℕ × ℕ))) :=
  (antiT D).image (leeOrbit D)

theorem all_orbits (D : YoungDiagram) :
    (classes D).biUnion id = antiT D := by
  classical
  ext x
  constructor
  · intro hm
    obtain ⟨s,hs,hx⟩ := mem_biUnion.mp hm
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hs
    exact (antiT_eq D).symm ▸ (mem_filter.mp hx).1
  · intro hx
    exact mem_biUnion.mpr ⟨leeOrbit D x,mem_image.mpr ⟨x,hx,rfl⟩,
      mem_filter.mpr ⟨(antiT_eq D) ▸ hx,0,rfl⟩⟩

theorem trans_reach (D : YoungDiagram) (a b c : Finset (ℕ × ℕ))
    (hab : b ∈ leeOrbit D a) (hbc : c ∈ leeOrbit D b) : c ∈ leeOrbit D a := by
  classical
  obtain ⟨_,i,rfl⟩ := mem_filter.mp hab
  obtain ⟨hc,j,e⟩ := mem_filter.mp hbc
  exact mem_filter.mpr ⟨hc,j+i,by rw [Function.iterate_add_apply,e]⟩

theorem classes_disjoint (D : YoungDiagram) :
    (classes D : Set (Finset (Finset (ℕ × ℕ)))).PairwiseDisjoint id := by
  classical
  intro S hS T hT hne
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hS
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hT
  apply Finset.disjoint_left.mpr
  intro x hax hbx
  have hx : x ∈ antiT D := (antiT_eq D).symm ▸ (mem_filter.mp hax).1
  have hxa := reverse_reach D a x ha hax
  have hxb := reverse_reach D b x hb hbx
  have hab := trans_reach D a x b hax hxb
  have hba := trans_reach D b x a hbx hxa
  apply hne
  ext y
  exact ⟨trans_reach D b a y hba,trans_reach D a b y hab⟩

theorem singleton_iff (D : YoungDiagram) (A : Finset (ℕ × ℕ)) :
    A ∈ antiT D ∧ A.card = 1 ↔ ∃ x ∈ D.cells, A = {x} := by
  classical
  constructor
  · rintro ⟨h,sz⟩
    obtain ⟨x,rfl⟩ := card_eq_one.mp sz
    exact ⟨x,(mem_powerset.mp (mem_filter.mp h).1) (mem_singleton_self x),rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hx),
      fun y hy z hz _ => (mem_singleton.mp hy).trans (mem_singleton.mp hz).symm⟩,card_singleton _⟩

theorem singleton_count (D : YoungDiagram) :
    ((antiT D).filter fun A => A.card = 1).card = D.cells.card := by
  classical
  have e : (antiT D).filter (fun A => A.card = 1) = D.cells.image (fun x => {x}) := by
    ext A
    rw [mem_filter,singleton_iff,mem_image]
    exact ⟨fun ⟨x,hx,h⟩ => ⟨x,hx,h.symm⟩,fun ⟨x,hx,h⟩ => ⟨x,hx,h.symm⟩⟩
  rw [e,Finset.card_image_of_injective]
  exact fun _ _ h => Finset.singleton_inj.mp h

theorem areas (D : YoungDiagram) :
    ((leeBag D).bind id).count 1 = D.cells.card := by
  classical
  change ((Multiset.map (fun O : Finset (Finset (ℕ × ℕ)) => O.val.map Finset.card) (classes D).val).bind id).count 1 = _
  rw [← singleton_count D,← all_orbits D]
  have eq : ∀ S : Finset (Finset (Finset (ℕ × ℕ))),
      (S : Set (Finset (Finset (ℕ × ℕ)))).PairwiseDisjoint id →
        ((S.val.map (fun O : Finset (Finset (ℕ × ℕ)) => O.val.map Finset.card)).bind id).count 1 =
        ((S.biUnion id).filter fun A => A.card = 1).card := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert U S hu ih =>
      intro hd
      have hS : (S : Set (Finset (Finset (ℕ × ℕ)))).PairwiseDisjoint id := by
        intro X hX Y hY hXY
        exact hd (mem_insert_of_mem hX) (mem_insert_of_mem hY) hXY
      have hz : Disjoint U (S.biUnion id) := by
        simp only [Finset.disjoint_biUnion_right]
        intro V hV
        exact hd (mem_insert_self _ _) (mem_insert_of_mem hV) (ne_of_mem_of_not_mem hV hu).symm
      rw [Finset.insert_val_of_notMem hu,Multiset.map_cons,Multiset.cons_bind,Multiset.count_add,ih hS,
        Finset.biUnion_insert, Finset.filter_union,Finset.card_union_of_disjoint]
      · simp only [id_eq,Multiset.count_map,Finset.card,eq_comm]
        rfl

      · exact hz.mono (filter_subset _ _) (filter_subset _ _)
  exact eq _ (classes_disjoint D)

theorem area_invariant (D E : YoungDiagram) (h : leeBag D = leeBag E) : D.cells.card = E.cells.card := by
  rw [← areas D,← areas E,h]
end RowMotion
#print axioms RowMotion.area_invariant
