import ListCornerPeriodComparison
import ReturnPrefix

namespace AllDiagrams

open RowMotion Finset

/-- The first-return trajectory on the verified explicit-row corner successor. -/
def listCornerFirstOrbit (w : List Nat) (A : Finset Cell) : Finset (Finset Cell) :=
  (visitUntil (sparseListCornerStep w) A ((memoShortKey w).headD 0) A).toFinset

theorem listCornerFirstOrbit_eq (D : YoungDiagram) (A : Finset Cell) (ha : A ∈ antiT D) :
    listCornerFirstOrbit D.rowLens A = leeOrbit D A := by
  have he : sparseListCornerStep D.rowLens = rowCornerStep (byRows D.rowLens) := by
    funext S
    rw [sparseListCornerStep_eq, listCornerStep_eq, byRows_eq]
  rw [listCornerFirstOrbit, he, ← firstCornerOrbit, firstCornerOrbit_eq D A ha]

private noncomputable def bagEmptySize (size : Nat) (bag : Multiset (Multiset Nat)) : Nat :=
  ((bag.filter (fun t => 0 ∈ t)).map (Multiset.count size)).sum

private theorem bagEmptySize_read (size : Nat) (D : YoungDiagram) :
    bagEmptySize size (leeBag D) = ((leeOrbit D ∅).val.map Finset.card).count size := by
  classical
  rw [bagEmptySize, leeBag, ← antiT_eq D, Multiset.filter_map]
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
  rw [h, Multiset.map_map]
  simp

/-- Count states of a given size in the empty orbit. -/
def listCornerEmptySize (s : Nat) (w : List Nat) : Nat :=
  ((listCornerFirstOrbit w ∅).val.map Finset.card).count s

theorem listCornerEmptySize_inv (s : Nat) (D E : YoungDiagram)
    (h : leeBag D = leeBag E) :
    listCornerEmptySize s D.rowLens = listCornerEmptySize s E.rowLens := by
  unfold listCornerEmptySize
  rw [listCornerFirstOrbit_eq D ∅ (empty_anti D), listCornerFirstOrbit_eq E ∅ (empty_anti E),
    ← bagEmptySize_read, ← bagEmptySize_read, h]

theorem listCornerEmptySize_eq_numericPairs (w : List Nat)
    (hs : w.SortedGE) (hp : ∀ x ∈ w, 0 < x) :
    listCornerEmptySize 2 w = numericPairs w := by
  let D := byRows w
  have he : D.rowLens = w := by
    change (byRows w).rowLens = w
    rw [byRows, dite_eq_left hs]
    exact YoungDiagram.rowLens_ofRowLens_eq_self hp
  rw [listCornerEmptySize, ← he, listCornerFirstOrbit_eq D ∅ (empty_anti D), he]
  rw [numericPairs, numericEmptyOrbit_eq, fusedOrbit_eq w hs hp, linOrbit_eq,
    orbit_eq D ∅ (empty_anti D)]

theorem listCornerEmptySize_eq_numericEmptyOnes (w : List Nat)
    (hs : w.SortedGE) (hp : ∀ x ∈ w, 0 < x) :
    listCornerEmptySize 1 w = numericEmptyOnes w := by
  let D := byRows w
  have he : D.rowLens = w := by
    change (byRows w).rowLens = w
    rw [byRows, dite_eq_left hs]
    exact YoungDiagram.rowLens_ofRowLens_eq_self hp
  rw [listCornerEmptySize, ← he, listCornerFirstOrbit_eq D ∅ (empty_anti D), he]
  rw [numericEmptyOnes, numericEmptyOrbit_eq, fusedOrbit_eq w hs hp, linOrbit_eq,
    orbit_eq D ∅ (empty_anti D)]

end AllDiagrams
