import CompactRows

namespace AllDiagrams

/-- Restrict a row family to one value of its first row length. -/
def withHead (k : Nat) (rows : List (List Nat)) : List (List Nat) :=
  rows.filter (fun row => decide (row.headD 0 = k))

/-- Separate the permutation check into independent coverage equalities. -/
theorem narrowCovers_from_heads {n : Nat} {table : List Bucket}
    (h : ∀ k ∈ (narrowRows n).map (fun w => w.headD 0),
      (withHead k (table.flatMap Prod.snd)).mergeSort =
        (withHead k (narrowRows n)).mergeSort) :
    ∀ w ∈ narrowRows n, ∃ g ∈ table, w ∈ g.2 := by
  intro w hw
  have headMem : w.headD 0 ∈ (narrowRows n).map (fun v => v.headD 0) :=
    List.mem_map.mpr ⟨w, hw, rfl⟩
  have blockMem : w ∈ withHead (w.headD 0) (narrowRows n) :=
    List.mem_filter.mpr ⟨hw, by simp⟩
  have sortedMem : w ∈ (withHead (w.headD 0) (narrowRows n)).mergeSort :=
    (List.mergeSort_perm _ _).mem_iff.mpr blockMem
  rw [← h _ headMem] at sortedMem
  have tableMem := (List.mergeSort_perm _ _).mem_iff.mp sortedMem
  exact List.mem_flatMap.mp (List.mem_filter.mp tableMem).1

private def toy : List Bucket :=
  [([0], [[3, 1, 1, 1], [2, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1]]),
   ([1], [[3, 2, 1], [2, 2, 2], [2, 2, 1, 1]])]

set_option maxRecDepth 10000 in
theorem toySplit : ∀ w ∈ narrowRows 6, ∃ g ∈ toy, w ∈ g.2 := by
  apply narrowCovers_from_heads
  intro k hk
  have allowed : k ∈ [1, 2, 3] := by
    have check : ((narrowRows 6).map (fun w => w.headD 0)).all
        (fun v => decide (v ∈ [1, 2, 3])) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp check k hk)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at allowed
  rcases allowed with rfl | rfl | rfl <;>
    rw [List.mergeSort_eq_insertionSort, List.mergeSort_eq_insertionSort] <;>
    decide +kernel

end AllDiagrams

#print axioms AllDiagrams.toySplit
