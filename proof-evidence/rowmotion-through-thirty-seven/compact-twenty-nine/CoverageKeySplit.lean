import CoverageHeadSplit

namespace AllDiagrams

/-- Restrict a row family to a particular computable key. -/
def withKey (key : List Nat → Nat) (k : Nat) (rows : List (List Nat)) : List (List Nat) :=
  rows.filter (fun row => decide (key row = k))

/-- Any partition by a common key gives independent coverage equalities. -/
theorem narrowCovers_from_keys {n : Nat} {table : List Bucket} (key : List Nat → Nat)
    (h : ∀ k ∈ (narrowRows n).map key,
      (withKey key k (table.flatMap Prod.snd)).mergeSort =
        (withKey key k (narrowRows n)).mergeSort) :
    ∀ w ∈ narrowRows n, ∃ g ∈ table, w ∈ g.2 := by
  intro w hw
  have keyMem : key w ∈ (narrowRows n).map key :=
    List.mem_map.mpr ⟨w, hw, rfl⟩
  have blockMem : w ∈ withKey key (key w) (narrowRows n) :=
    List.mem_filter.mpr ⟨hw, by simp⟩
  have sortedMem : w ∈ (withKey key (key w) (narrowRows n)).mergeSort :=
    (List.mergeSort_perm _ _).mem_iff.mpr blockMem
  rw [← h _ keyMem] at sortedMem
  have tableMem := (List.mergeSort_perm _ _).mem_iff.mp sortedMem
  exact List.mem_flatMap.mp (List.mem_filter.mp tableMem).1

end AllDiagrams
