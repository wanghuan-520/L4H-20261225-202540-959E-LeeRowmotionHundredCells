import TransposeNext

namespace LeeTranspose
open Finset

theorem iterate_swap (D : YoungDiagram) (A : Finset Cell) (k : ℕ) :
    (leeNext D.transpose)^[k] (swapCells A) = swapCells ((leeNext D)^[k] A) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,next_swap]

theorem orbit_swap (D : YoungDiagram) (A : Finset Cell) :
    leeOrbit D.transpose (swapCells A) = (leeOrbit D A).map swapFinset.toEmbedding := by
  classical
  ext x
  obtain ⟨y,rfl⟩ := swapFinset.surjective x
  constructor
  · intro h
    have hy := mem_filter.mp h
    obtain ⟨k,hk⟩ := hy.2
    change (leeNext D.transpose)^[k] (swapCells A) = swapCells y at hk
    rw [iterate_swap] at hk
    exact mem_map.mpr ⟨y,mem_filter.mpr ⟨(antichain_swap D y).mp hy.1,
      k,swapFinset.injective hk⟩,rfl⟩
  · intro h
    obtain ⟨z,hz,he⟩ := mem_map.mp h
    have he' : z = y := swapFinset.injective he
    subst z
    obtain ⟨hz, k, he⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨(antichain_swap D y).mpr hz,k,
      (iterate_swap D A k).trans (congrArg swapCells he)⟩

def swapOrbits : Finset (Finset Cell) ≃ Finset (Finset Cell) where
  toFun O := O.map swapFinset.toEmbedding
  invFun O := O.map swapFinset.toEmbedding
  left_inv O := by
    ext x
    simp only [mem_map, Equiv.toEmbedding_apply]
    change (∃ y, (∃ z ∈ O, swapCells z = y) ∧ swapCells y = x) ↔ x ∈ O
    simp
  right_inv O := by
    ext x
    simp only [mem_map, Equiv.toEmbedding_apply]
    change (∃ y, (∃ z ∈ O, swapCells z = y) ∧ swapCells y = x) ↔ x ∈ O
    simp

theorem orbits_swap (D : YoungDiagram) :
    (leeAntichains D.transpose).image (leeOrbit D.transpose) =
      ((leeAntichains D).image (leeOrbit D)).map swapOrbits.toEmbedding := by
  classical
  ext O
  simp only [mem_image,mem_map]
  constructor
  · rintro ⟨A,hA,rfl⟩
    obtain ⟨B,rfl⟩ := swapFinset.surjective A
    exact ⟨leeOrbit D B,⟨B,(antichain_swap D B).mp hA,rfl⟩,(orbit_swap D B).symm⟩
  · rintro ⟨_,⟨A,hA,rfl⟩,rfl⟩
    exact ⟨swapCells A,(antichain_swap D A).mpr hA,orbit_swap D A⟩

theorem bag_transpose (D : YoungDiagram) : leeBag D.transpose = leeBag D := by
  unfold leeBag
  rw [orbits_swap]
  simp only [Finset.map_val, Multiset.map_map]
  congr 1
  funext O
  change (O.val.map swapCells).map Finset.card = O.val.map Finset.card
  simp only [Multiset.map_map, Function.comp_def, swapCells_card]

theorem small_transpose (D : YoungDiagram) : leeSmall D.transpose ↔ leeSmall D := by
  unfold leeSmall
  rw [show D.transpose.cells.card = D.cells.card from YoungDiagram.card_transpose D]

end LeeTranspose
