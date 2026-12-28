import CoverageKeySplit
import Mathlib.Data.List.Induction

namespace AllDiagrams

/-- A comparison-based merge with explicit structural fuel. Its output is always
a permutation, including when fuel is insufficient. -/
def mergeFuel {α : Type} (le : α → α → Bool) : Nat → List α → List α → List α
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | fuel + 1, x :: xs, y :: ys =>
      if le x y then x :: mergeFuel le fuel xs (y :: ys)
      else y :: mergeFuel le fuel (x :: xs) ys

theorem mergeFuel_perm {α : Type} (le : α → α → Bool) (fuel : Nat)
    (xs ys : List α) : (mergeFuel le fuel xs ys).Perm (xs ++ ys) := by
  induction fuel generalizing xs ys with
  | zero => rfl
  | succ fuel ih =>
    cases xs with
    | nil => simp [mergeFuel]
    | cons x xs =>
      cases ys with
      | nil => simp [mergeFuel]
      | cons y ys =>
        rw [mergeFuel]
        split
        · exact List.Perm.cons x (ih xs (y :: ys))
        · have h := List.Perm.cons y (ih (x :: xs) ys)
          exact h.trans (List.perm_middle.symm)

/-- Merge adjacent groups, leaving any last unpaired group as-is. -/
def mergePass {α : Type} (le : α → α → Bool) : List (List α) → List (List α)
  | xs :: ys :: rest =>
      mergeFuel le (xs.length + ys.length) xs ys :: mergePass le rest
  | xs => xs

theorem mergePass_perm {α : Type} (le : α → α → Bool) (groups : List (List α)) :
    (mergePass le groups).flatten.Perm groups.flatten := by
  induction groups using List.twoStepInduction with
  | nil => simp [mergePass]
  | singleton xs => simp [mergePass]
  | cons_cons xs ys rest ih _ =>
    simpa [mergePass, List.flatten_cons, List.append_assoc] using
      (mergeFuel_perm le (xs.length + ys.length) xs ys).append ih

/-- Merge singleton lists bottom-up; each pass halves the group count. -/
def collapse {α : Type} (le : α → α → Bool) : Nat → List (List α) → List α
  | 0, groups => groups.flatten
  | _ + 1, [] => []
  | _ + 1, [xs] => xs
  | fuel + 1, xs :: ys :: rest => collapse le fuel (mergePass le (xs :: ys :: rest))

theorem collapse_perm {α : Type} (le : α → α → Bool) (fuel : Nat) (groups : List (List α)) :
    (collapse le fuel groups).Perm groups.flatten := by
  induction fuel generalizing groups with
  | zero => rfl
  | succ fuel ih =>
    cases groups with
    | nil => simp [collapse]
    | cons xs rest =>
      cases rest with
      | nil => simp [collapse]
      | cons ys rest =>
        rw [collapse]
        exact (ih _).trans (mergePass_perm le _)

def kernelMerge (rows : List (List Nat)) : List (List Nat) :=
  collapse (fun a b => decide (a ≤ b)) rows.length (rows.map fun w => [w])

theorem kernelMerge_perm (rows : List (List Nat)) :
    (kernelMerge rows).Perm rows := by
  unfold kernelMerge
  have flattened : (rows.map (fun w => [w])).flatten = rows := by
    induction rows with
    | nil => rfl
    | cons x tail ih => simp [ih]
  have h := collapse_perm (fun a b : List Nat => decide (a ≤ b))
    rows.length (rows.map fun w => [w])
  rw [flattened] at h
  exact h

theorem narrowCovers_from_kernelMerge {n : Nat} {table : List Bucket}
    (h : kernelMerge (table.flatMap Prod.snd) = kernelMerge (narrowRows n)) :
    ∀ w ∈ narrowRows n, ∃ g ∈ table, w ∈ g.2 := by
  intro w hw
  have hmem := (kernelMerge_perm (narrowRows n)).mem_iff.mpr hw
  rw [← h] at hmem
  exact List.mem_flatMap.mp ((kernelMerge_perm _).mem_iff.mp hmem)

theorem narrowCovers_from_kernelMerge_keys {n : Nat} {table : List Bucket}
    (key : List Nat → Nat)
    (h : ∀ k ∈ (narrowRows n).map key,
      kernelMerge (withKey key k (table.flatMap Prod.snd)) =
        kernelMerge (withKey key k (narrowRows n))) :
    ∀ w ∈ narrowRows n, ∃ g ∈ table, w ∈ g.2 := by
  intro w hw
  have keyMem : key w ∈ (narrowRows n).map key :=
    List.mem_map.mpr ⟨w, hw, rfl⟩
  have blockMem : w ∈ withKey key (key w) (narrowRows n) :=
    List.mem_filter.mpr ⟨hw, by simp⟩
  have mergedMem := (kernelMerge_perm _).mem_iff.mpr blockMem
  rw [← h _ keyMem] at mergedMem
  exact List.mem_flatMap.mp (List.mem_filter.mp ((kernelMerge_perm _).mem_iff.mp mergedMem)).1

end AllDiagrams
