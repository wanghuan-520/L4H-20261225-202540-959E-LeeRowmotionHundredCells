import FastKey
import Mathlib.Tactic.IntervalCases

namespace AllDiagrams

/-- Store the total count and the coefficients through degree three. -/
structure KeyCounts where
  total : Nat
  c0 : Nat
  c1 : Nat
  c2 : Nat
  c3 : Nat
  deriving Inhabited

def KeyCounts.add (a b : KeyCounts) : KeyCounts :=
  ⟨a.total+b.total, a.c0+b.c0, a.c1+b.c1, a.c2+b.c2, a.c3+b.c3⟩

def KeyCounts.shift (a : KeyCounts) : KeyCounts :=
  ⟨a.total, 0, a.c0, a.c1, a.c2⟩

def keyProject (c : KeyCounts) : Nat → Nat
  | 0 => c.total
  | 1 => c.c0
  | 2 => c.c1
  | 3 => c.c2
  | 4 => c.c3
  | _ => 0

def keyWeight (i m : Nat) : Nat :=
  if i = 0 then 1 else if m + 1 = i then 1 else 0

def sumNat (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => sumNat f n + f n

def sumCounts (f : Nat → KeyCounts) : Nat → KeyCounts
  | 0 => ⟨0,0,0,0,0⟩
  | n+1 => (sumCounts f n).add (f n)

/-- The row index and the column cap determine every remaining count.
The table computes all caps together and reuses the tail row's counts. -/
def memoTable (width : Nat → Nat) (r maxCap : Nat) : Nat → List KeyCounts
  | 0 => List.replicate (maxCap+1) ⟨1,1,0,0,0⟩
  | k+1 =>
    let tail := memoTable width (r+1) maxCap k
    (List.range (maxCap+1)).map fun cap =>
      let rest := (tail[cap]?).getD default
      rest.add (sumCounts (fun j => ((tail[j]?).getD default).shift) (min cap (width r)))

private theorem keyProject_add (a b : KeyCounts) (i : Nat) (hi : i ≤ 4) :
    keyProject (a.add b) i = keyProject a i + keyProject b i := by
  interval_cases i <;> rfl

private theorem keyProject_shift (a : KeyCounts) (i : Nat) (hi : i ≤ 4) :
    keyProject a.shift i = if i = 1 then 0 else keyProject a (if i = 0 then 0 else i-1) := by
  interval_cases i <;> rfl

private theorem keyProject_initial (i : Nat) (hi : i ≤ 4) :
    keyProject ⟨1,1,0,0,0⟩ i = keyWeight i 0 := by
  interval_cases i <;> rfl

private theorem keyProject_sum (f : Nat → KeyCounts) (n i : Nat) (hi : i ≤ 4) :
    keyProject (sumCounts f n) i = sumNat (fun j => keyProject (f j) i) n := by
  induction n with
  | zero => interval_cases i <;> rfl
  | succ n ih => rw [sumCounts, keyProject_add _ _ _ hi, ih, sumNat]

private theorem sumNat_congr {f g : Nat → Nat} (n : Nat)
    (h : ∀ j < n, f j = g j) : sumNat f n = sumNat g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumNat, sumNat, ih (fun j hj => h j (by omega)), h n (by omega)]

private theorem weighted_succ_sumNat (width : Nat → Nat) (r k cap : Nat)
    (f : Nat → Nat) :
    weighted width r (k+1) cap f =
      weighted width (r+1) k cap f +
        sumNat (fun j => weighted width (r+1) k j (fun m => f (m+1))) (min cap (width r)) := by
  rw [weighted]
  congr 1
  generalize min cap (width r) = n
  induction n with
  | zero => rfl
  | succ n ih =>
    exact congrArg (fun total => total + weighted width (r+1) k n (fun m => f (m+1))) ih

private theorem weighted_zero_weight (width : Nat → Nat) (r k cap : Nat) :
    weighted width r k cap (fun _ => 0) = 0 := by
  rw [weighted_eq]
  simp

private theorem keyWeight_shift (i : Nat) (hi : i ≤ 4) :
    (fun m => keyWeight i (m+1)) =
      if i = 1 then (fun _ => 0) else keyWeight (if i = 0 then 0 else i-1) := by
  funext m
  interval_cases i <;> simp [keyWeight]

theorem memoTable_read (width : Nat → Nat) (r k maxCap cap i : Nat)
    (hc : cap ≤ maxCap) (hi : i ≤ 4) :
    keyProject ((memoTable width r maxCap k)[cap]?.getD default) i =
      weighted width r k cap (keyWeight i) := by
  induction k generalizing r cap i with
  | zero =>
    rw [memoTable, List.getElem?_replicate_of_lt (show cap < maxCap+1 by omega)]
    simp only [Option.getD_some, weighted]
    exact keyProject_initial i hi
  | succ k ih =>
    rw [memoTable, List.getElem?_map, List.getElem?_range (show cap < maxCap+1 by omega)]
    simp only [Option.map_some, Option.getD_some]
    rw [keyProject_add _ _ _ hi, keyProject_sum _ _ _ hi, ih (r+1) cap i hc hi,
      weighted_succ_sumNat]
    congr 1
    apply sumNat_congr
    intro j hj
    have hj' : j ≤ maxCap := by
      exact (Nat.lt_of_lt_of_le hj (min_le_left cap (width r))).le.trans hc
    rw [keyProject_shift _ i hi, keyWeight_shift i hi]
    split_ifs
    · rw [weighted_zero_weight]
    all_goals exact ih (r+1) j _ hj' (by omega)

def memoShortKey (w : List Nat) : List Nat :=
  let cap := w[0]?.getD 0
  let result := (memoTable (fun i => w[i]?.getD 0) 0 cap w.length)[cap]?.getD default
  [result.total, result.c2, result.c3]

theorem memoShortKey_eq (w : List Nat) : memoShortKey w = numericShortKey w := by
  unfold memoShortKey numericShortKey
  dsimp only
  have h0 := memoTable_read (fun i => w[i]?.getD 0) 0 w.length
    (w[0]?.getD 0) (w[0]?.getD 0) 0 le_rfl (by decide)
  have h3 := memoTable_read (fun i => w[i]?.getD 0) 0 w.length
    (w[0]?.getD 0) (w[0]?.getD 0) 3 le_rfl (by decide)
  have h4 := memoTable_read (fun i => w[i]?.getD 0) 0 w.length
    (w[0]?.getD 0) (w[0]?.getD 0) 4 le_rfl (by decide)
  have hpair : keyWeight 3 = fun m => if m = 2 then 1 else 0 := by
    funext m
    simp [keyWeight]
  have htriple : keyWeight 4 = fun m => if m = 3 then 1 else 0 := by
    funext m
    simp [keyWeight]
  rw [hpair] at h3
  rw [htriple] at h4
  rw [show keyWeight 0 = (fun _ => 1) from rfl] at h0
  rw [← h0, ← h3, ← h4]
  rfl

end AllDiagrams
