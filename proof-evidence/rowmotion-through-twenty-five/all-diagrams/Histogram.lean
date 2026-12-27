import Area
import SmallCompare

namespace RowMotion
open Finset

theorem entire_hist (D : YoungDiagram) :
    (leeBag D).bind id = (antiT D).val.map Finset.card := by
  classical
  change ((Multiset.map (fun O : Finset (Finset (ℕ × ℕ)) => O.val.map Finset.card) (classes D).val).bind id) = _
  rw [← all_orbits D]
  have eq : ∀ S : Finset (Finset (Finset (ℕ × ℕ))),
      (S : Set (Finset (Finset (ℕ × ℕ)))).PairwiseDisjoint id →
        ((S.val.map (fun O : Finset (Finset (ℕ × ℕ)) => O.val.map Finset.card)).bind id) =
        (S.biUnion id).val.map Finset.card := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert U S hu ih =>
      intro hd
      have hS : (S : Set (Finset (Finset (ℕ × ℕ)))).PairwiseDisjoint id := by
        intro X hX Y hY hXY
        exact hd (mem_insert_of_mem hX) (mem_insert_of_mem hY) hXY
      have hz : Disjoint U (S.biUnion id) := by
        simp only [Finset.disjoint_biUnion_right]
        intro V hV
        exact hd (mem_insert_self _ _) (mem_insert_of_mem hV) (ne_of_mem_of_not_mem hV hu).symm
      have hz' : Disjoint U.val (S.biUnion id).val := by
        apply Multiset.disjoint_left.mpr
        exact fun hx hy => Finset.disjoint_left.mp hz hx hy
      have ep := Multiset.union_add_inter U.val (S.biUnion id).val
      rw [Multiset.inter_eq_zero_iff_disjoint.mpr hz',add_zero] at ep
      rw [Finset.insert_val_of_notMem hu,Multiset.map_cons,Multiset.cons_bind,ih hS,
        Finset.biUnion_insert, Finset.union_val]
      simp only [id_eq,ep,Multiset.map_add]
  exact eq _ (classes_disjoint D)


def histogram (w : List ℕ) : List ℕ :=
  AllDiagrams.insSort ((antiT (byRows w)).val.map Finset.card)

theorem histogram_congr (D E : YoungDiagram) (h : leeBag D = leeBag E) :
    histogram D.rowLens = histogram E.rowLens := by
  have e : (antiT D).val.map Finset.card = (antiT E).val.map Finset.card := by
    rw [← entire_hist D, ← entire_hist E, h]
  unfold histogram
  rw [byRows_eq, byRows_eq, e]

end RowMotion
