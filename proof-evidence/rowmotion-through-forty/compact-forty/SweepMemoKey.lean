import MemoKey

namespace AllDiagrams

private def zeroCounts : KeyCounts := ⟨0,0,0,0,0⟩

private theorem counts_add_assoc (a b c : KeyCounts) :
    (a.add b).add c = a.add (b.add c) := by
  cases a
  cases b
  cases c
  simp [KeyCounts.add, Nat.add_assoc]

private theorem counts_add_zero (a : KeyCounts) : a.add zeroCounts = a := by
  cases a
  simp [KeyCounts.add, zeroCounts]

private theorem counts_zero_add (a : KeyCounts) : zeroCounts.add a = a := by
  cases a
  simp [KeyCounts.add, zeroCounts]

/-- Sweep column caps while retaining the shifted sum of all previous
columns below the current row's width. -/
def sweepKeyRow (width : Nat) (carry : KeyCounts) :
    List KeyCounts → List KeyCounts
  | [] => []
  | entry :: tail =>
    entry.add carry :: sweepKeyRow (width-1)
      (if width = 0 then carry else carry.add entry.shift) tail

private theorem sweepKeyRow_length (width : Nat) (carry : KeyCounts)
    (tail : List KeyCounts) : (sweepKeyRow width carry tail).length = tail.length := by
  induction tail generalizing width carry with
  | nil => rfl
  | cons entry tail ih => simp [sweepKeyRow, ih]

private theorem sumCounts_succ_first (f : Nat → KeyCounts) (n : Nat) :
    sumCounts f (n+1) = (f 0).add (sumCounts (fun j => f (j+1)) n) := by
  induction n with
  | zero => simp [sumCounts, show (⟨0,0,0,0,0⟩ : KeyCounts) = zeroCounts from rfl,
      counts_zero_add, counts_add_zero]
  | succ n ih => rw [sumCounts, ih, sumCounts, counts_add_assoc]

private theorem sweepKeyRow_read (width cap : Nat) (carry : KeyCounts)
    (tail : List KeyCounts) (hc : cap < tail.length) :
    (sweepKeyRow width carry tail)[cap]?.getD default =
      (tail[cap]?.getD default).add
        (carry.add (sumCounts (fun j => (tail[j]?.getD default).shift) (min cap width))) := by
  induction tail generalizing width cap carry with
  | nil => simp at hc
  | cons entry tail ih =>
    cases cap with
    | zero =>
      simp [sweepKeyRow, sumCounts, show (⟨0,0,0,0,0⟩ : KeyCounts) = zeroCounts from rfl,
        counts_add_zero]
    | succ cap =>
      have hc' : cap < tail.length := by simpa using hc
      simp only [sweepKeyRow, List.getElem?_cons_succ]
      rw [ih _ _ _ hc']
      cases width with
      | zero => simp [sumCounts]
      | succ width =>
        simp only [Nat.add_sub_cancel, Nat.succ_ne_zero, ite_false, Nat.succ_min_succ]
        rw [sumCounts_succ_first, counts_add_assoc]
        rfl

/-- Compute the same dynamic-programming table with a single sweep per row. -/
def sweepMemoTable (width : Nat → Nat) (r maxCap : Nat) : Nat → List KeyCounts
  | 0 => List.replicate (maxCap+1) ⟨1,1,0,0,0⟩
  | k+1 => sweepKeyRow (width r) zeroCounts (sweepMemoTable width (r+1) maxCap k)

private theorem memoTable_length (width : Nat → Nat) (r maxCap k : Nat) :
    (memoTable width r maxCap k).length = maxCap+1 := by
  cases k <;> simp [memoTable]

theorem sweepMemoTable_eq (width : Nat → Nat) (r cap k : Nat) :
    sweepMemoTable width r cap k = memoTable width r cap k := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    simp only [sweepMemoTable, memoTable, ih]
    apply List.ext_getElem?
    intro i
    by_cases hi : i < cap+1
    · have hl : i < (memoTable width (r+1) cap k).length := by
        simpa [memoTable_length] using hi
      have lhs : i < (sweepKeyRow (width r) zeroCounts (memoTable width (r+1) cap k)).length := by
        rwa [sweepKeyRow_length]
      rw [List.getElem?_map, List.getElem?_range hi, Option.map_some,
        List.getElem?_eq_getElem lhs, Option.some.injEq]
      simpa only [List.getElem?_eq_getElem lhs, Option.getD_some, counts_zero_add] using
        sweepKeyRow_read (width r) i zeroCounts _ hl
    · have hle := Nat.le_of_not_gt hi
      rw [List.getElem?_eq_none (by simpa [sweepKeyRow_length, memoTable_length] using hle),
        List.getElem?_eq_none (by simpa using hle)]

def sweepMemoShortKey (w : List Nat) : List Nat :=
  let cap := w[0]?.getD 0
  let result := (sweepMemoTable (fun i => w[i]?.getD 0) 0 cap w.length)[cap]?.getD default
  [result.total,result.c2,result.c3]

theorem sweepMemoShortKey_eq (w : List Nat) : sweepMemoShortKey w = numericShortKey w := by
  rw [← memoShortKey_eq, sweepMemoShortKey, memoShortKey, sweepMemoTable_eq]

end AllDiagrams
