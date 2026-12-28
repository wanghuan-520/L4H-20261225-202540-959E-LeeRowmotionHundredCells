import CountCoverage

namespace AllDiagrams

/-- Count exact rows of length at least m, without constructing the row lists. -/
def exactCount : Nat → Nat → Nat → Nat → Nat
  | 0, _, n, m => if n = 0 ∧ m = 0 then 1 else 0
  | f+1, k, n, m =>
    if n = 0 then (if m = 0 then 1 else 0) else
      ((List.range (min k n)).map
        (fun a => exactCount f (a+1) (n-(a+1)) (m-1))).sum

private theorem prepend_length_filter (m a : Nat) (rows : List (List Nat)) :
    ((rows.map (a :: ·)).filter (fun w => decide (m ≤ w.length))).length =
      (rows.filter (fun w => decide (m-1 ≤ w.length))).length := by
  rw [List.filter_map, List.length_map]
  have hp (w : List Nat) : m ≤ w.length + 1 ↔ m-1 ≤ w.length := by omega
  simp only [Function.comp_def, List.length_cons, hp]

theorem exactCount_eq (f k n m : Nat) :
    exactCount f k n m = ((exactRows f k n).filter (fun w => decide (m ≤ w.length))).length := by
  induction f generalizing k n m with
  | zero =>
    by_cases hn : n = 0 <;> by_cases hm : m = 0 <;> simp [exactRows, exactCount, hn, hm]
  | succ f ih =>
    by_cases hn : n = 0
    · by_cases hm : m = 0 <;> simp [exactRows, exactCount, hn, hm]
    rw [exactRows, ite_eq_right hn, exactCount, ite_eq_right hn,
      List.filter_flatMap, List.length_flatMap]
    simp only [prepend_length_filter, ih]

/-- Select the first row and count sufficiently long tails directly. -/
def narrowCount (n : Nat) : Nat :=
  if n = 0 then 1 else
    ((List.range n).map (fun a => exactCount (n-1) (a+1) (n-(a+1)) a)).sum

theorem narrowCount_eq (n : Nat) : narrowCount n = (narrowRows n).length := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [narrowCount, ite_eq_right (Nat.succ_ne_zero n), narrowRows, exactRows,
      ite_eq_right (Nat.succ_ne_zero n), List.filter_flatMap, List.length_flatMap,
      min_self, Nat.add_sub_cancel]
    simp only [List.filter_map, List.length_map, Function.comp_def,
      List.getElem?_cons_zero, Option.getD_some, List.length_cons, Nat.succ_le_succ_iff,
      exactCount_eq]

end AllDiagrams
