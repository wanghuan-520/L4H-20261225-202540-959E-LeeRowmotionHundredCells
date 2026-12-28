import CompactRows
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

open scoped BigOperators

namespace AllDiagrams
open RowMotion Finset

private def sumUntil (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumUntil f n + f n

private theorem sumUntil_eq (f : ℕ → ℕ) (n : ℕ) :
    sumUntil f n = ∑ j ∈ range n, f j := by
  induction n with
  | zero => simp [sumUntil]
  | succ n ih => rw [sumUntil, ih, Finset.sum_range_succ]

/-- Weighted antichain counts with natural-number arithmetic. -/
def weighted (width : ℕ → ℕ) (r : ℕ) : ℕ → ℕ → (ℕ → ℕ) → ℕ
  | 0, _, f => f 0
  | k + 1, cap, f =>
    weighted width (r + 1) k cap f +
      sumUntil (fun j => weighted width (r + 1) k j (fun s => f (s + 1))) (min cap (width r))

private theorem tail_excludes {width : ℕ → ℕ} {r k cap j : ℕ} {A : Finset Cell}
    (h : A ∈ rowAntis width (r+1) k cap) : (r,j) ∉ A := by
  intro hmem
  obtain ⟨hrow, _, _, _⟩ := ((mem_rowAntis ..).mp h).1 _ hmem
  omega

private theorem insert_inj_tail {width : ℕ → ℕ} {r k cap j : ℕ} :
    Set.InjOn (insert (r,j)) (rowAntis width (r+1) k cap : Set (Finset Cell)) := by
  intro x hx y hy eq
  have h := congrArg (fun A : Finset Cell => A.erase (r,j)) eq
  rwa [erase_insert (tail_excludes hx), erase_insert (tail_excludes hy)] at h

private theorem sets_disjoint (width : ℕ → ℕ) (r k cap : ℕ) :
    Disjoint (rowAntis width (r+1) k cap)
      ((range (min cap (width r))).biUnion
        (fun j => (rowAntis width (r+1) k j).image (insert (r,j)))) := by
  rw [Finset.disjoint_left]
  intro x hleft hright
  obtain ⟨j, _, hj⟩ := mem_biUnion.mp hright
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hj
  exact tail_excludes hleft (mem_insert_self _ _)

private theorem images_disjoint (width : ℕ → ℕ) (r k cap : ℕ) :
    (↑(range (min cap (width r))) : Set ℕ).PairwiseDisjoint
      (fun j => (rowAntis width (r+1) k j).image (insert (r,j))) := by
  intro j hj j' hj' hne
  change Disjoint ((rowAntis width (r+1) k j).image (insert (r,j)))
    ((rowAntis width (r+1) k j').image (insert (r,j')))
  rw [Finset.disjoint_left]
  intro x hleft hright
  obtain ⟨y, hy, hyx⟩ := mem_image.mp hleft
  obtain ⟨z, hz, hzx⟩ := mem_image.mp hright
  have hm : (r,j) ∈ insert (r,j') z := by
    rw [hzx, ← hyx]
    exact mem_insert_self _ _
  rcases mem_insert.mp hm with e | hm
  · exact hne (Prod.mk.inj e).2
  · exact tail_excludes hz hm

theorem weighted_eq (width : ℕ → ℕ) (r k cap : ℕ) (f : ℕ → ℕ) :
    weighted width r k cap f = ∑ A ∈ rowAntis width r k cap, f A.card := by
  induction k generalizing r cap f with
  | zero => simp [weighted, rowAntis]
  | succ k ih =>
    rw [weighted, rowAntis, sum_union (sets_disjoint width r k cap),
      sum_biUnion (images_disjoint width r k cap), sumUntil_eq, ih]
    congr 1
    apply sum_congr rfl
    intro j hj
    rw [ih, sum_image insert_inj_tail]
    apply sum_congr rfl
    intro A hA
    rw [card_insert_of_notMem (tail_excludes hA)]

def numericShortKey (w : List ℕ) : List ℕ :=
  let count := weighted (fun i => w[i]?.getD 0) 0 w.length (w[0]?.getD 0)
  [count (fun _ => 1), count (fun x => if x = 2 then 1 else 0),
    count (fun x => if x = 3 then 1 else 0)]

private theorem count_card_eq_sum (s : Finset (Finset Cell)) (n : ℕ) :
    (s.val.map Finset.card).count n = ∑ A ∈ s, if A.card = n then 1 else 0 := by
  rw [Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map]
  change (s.filter (fun A => n = A.card)).card =
    ∑ A ∈ s, if A.card = n then 1 else 0
  simpa only [eq_comm (a := n)] using
    (Finset.card_filter (fun A : Finset Cell => n = A.card) s)

theorem numericShortKey_eq (w : List ℕ) : numericShortKey w = shortKey w := by
  simp only [numericShortKey, weighted_eq, shortKey, fastAntiRows, Multiset.card_map,
    count_card_eq_sum, Finset.sum_const, nsmul_one, Nat.cast_id, Finset.card_def]

end AllDiagrams

#print axioms AllDiagrams.numericShortKey_eq
