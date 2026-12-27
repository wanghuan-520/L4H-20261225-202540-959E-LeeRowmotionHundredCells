import BucketGen
import Period

namespace AllDiagrams
open Finset RowMotion

theorem empty_anti (D : YoungDiagram) : (∅ : Finset (ℕ × ℕ)) ∈ antiT D := by
  simp [antiT]

theorem empty_unique (D : YoungDiagram) (O : Finset (Finset (ℕ × ℕ)))
    (ho : O ∈ (antiT D).image (leeOrbit D)) :
    0 ∈ O.val.map Finset.card ↔ O = leeOrbit D ∅ := by
  classical
  obtain ⟨a,ha,rfl⟩ := mem_image.mp ho
  constructor
  · intro h
    obtain ⟨e,he,hc⟩ := Multiset.mem_map.mp h
    have ee : e = ∅ := Finset.card_eq_zero.mp hc
    subst e
    have hm : (∅ : Finset (ℕ × ℕ)) ∈ linOrbit D a := by rwa [linOrbit_eq,orbit_eq D a ha]
    have eq := same_orbit D ha hm
    rwa [linOrbit_eq, linOrbit_eq, orbit_eq D ∅ (empty_anti D), orbit_eq D a ha, eq_comm] at eq
  · intro h
    rw [h]
    exact Multiset.mem_map.mpr ⟨∅,
      mem_filter.mpr ⟨(antiT_eq D) ▸ empty_anti D,0,rfl⟩,rfl⟩

noncomputable def emptyLength (D : YoungDiagram) : ℕ := (leeOrbit D ∅).card

noncomputable def sumWithZero (M : Multiset (Multiset ℕ)) : ℕ :=
  ((M.filter fun t => 0 ∈ t).map Multiset.card).sum

theorem emptyLength_read (D : YoungDiagram) : sumWithZero (leeBag D) = emptyLength D := by
  classical
  rw [sumWithZero,leeBag,← antiT_eq D,Multiset.filter_map]
  have h : ((antiT D).image (leeOrbit D)).val.filter (fun x => 0 ∈ x.val.map card) =
      ({leeOrbit D ∅} : Multiset (Finset (Finset (ℕ × ℕ)))) := by
    have hf : ((antiT D).image (leeOrbit D)).filter
        (fun x => 0 ∈ x.val.map card) = {leeOrbit D ∅} := by
      apply Finset.ext
      intro O
      simp only [mem_filter, mem_singleton]
      exact ⟨fun ⟨ho,hz⟩ => (empty_unique D O ho).mp hz, fun e => by
        subst O
        have hmem : leeOrbit D ∅ ∈ (antiT D).image (leeOrbit D) := mem_image.mpr ⟨∅,empty_anti D,rfl⟩
        exact ⟨hmem,(empty_unique D _ hmem).mpr rfl⟩⟩
    exact congrArg Finset.val hf
  simp only [Function.comp_def]
  rw [h,Multiset.map_map]
  simp [emptyLength]

def emptyRows (w : List ℕ) : ℕ := (fusedOrbit w ∅).card

theorem emptyRows_read (D : YoungDiagram) : emptyRows D.rowLens = emptyLength D := by
  rw [emptyRows,fusedOrbit_eq _ D.rowLens_sorted D.pos_of_mem_rowLens,byRows_eq,
    linOrbit_eq,orbit_eq D ∅ (empty_anti D)]
  rfl

theorem emptyRows_invariant {D E : YoungDiagram} (h : leeBag D = leeBag E) :
    emptyRows D.rowLens = emptyRows E.rowLens := by
  rw [emptyRows_read,emptyRows_read,← emptyLength_read,← emptyLength_read,h]

end AllDiagrams
