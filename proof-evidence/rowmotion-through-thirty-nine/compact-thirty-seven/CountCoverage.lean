import HeadBounds
import Mathlib.Data.List.Nodup

namespace AllDiagrams

open Finset

/-- The arithmetic definition of legal narrow rows is simple to check on
certificate rows before counting how many rows were supplied. -/
def validNarrowRow (n : Nat) (w : List Nat) : Prop :=
  admissible n n w ∧ w.sum = n ∧ w[0]?.getD 0 ≤ w.length

instance (n : Nat) (w : List Nat) : Decidable (validNarrowRow n w) := by
  unfold validNarrowRow admissible
  infer_instance

private theorem positive_length_le_sum (w : List Nat) (hp : ∀ x ∈ w, 0 < x) :
    w.length ≤ w.sum := by
  induction w with
  | nil => simp
  | cons a tail ih =>
    have ha := hp a List.mem_cons_self
    have ht := ih (fun x hx => hp x (List.mem_cons_of_mem _ hx))
    simp only [List.length_cons, List.sum_cons]
    omega

theorem validNarrowRow_mem {n : Nat} {w : List Nat} (h : validNarrowRow n w) :
    w ∈ narrowRows n := by
  obtain ⟨hvalid, hsum, hnarrow⟩ := h
  have hlen := positive_length_le_sum w (fun x hx => (hvalid.2.1 x hx).1)
  rw [hsum] at hlen
  exact List.mem_filter.mpr ⟨exactRows_complete _ _ _ _ hvalid hlen hsum,
    decide_eq_true hnarrow⟩

/-- The bucket keys ensure that the same row cannot occur in two buckets,
so the local row-list uniqueness checks suffice. -/
theorem bucketRows_nodup (table : List Bucket)
    (hkeys : (table.map Prod.fst).Nodup)
    (hlocal : ∀ g ∈ table, g.2.Nodup)
    (hhist : ∀ g ∈ table, ∀ w ∈ g.2, shortKey w = g.1) :
    (table.flatMap Prod.snd).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨hlocal, ?_⟩
  have hp : table.Pairwise (fun g h => g.1 ≠ h.1) := List.pairwise_map.mp hkeys
  apply hp.imp_of_mem
  intro g h hg hh hne w hgw hhw
  exact hne ((hhist g hg w hgw).symm.trans (hhist h hh w hhw))

/-- Inclusion, uniqueness and a cardinality comparison suffice to cover all
narrow rows. The enumeration itself need not be checked for uniqueness. -/
theorem narrowRows_count_cover (n : Nat) (table : List Bucket)
    (hvalid : ∀ g ∈ table, ∀ w ∈ g.2, validNarrowRow n w)
    (hkeys : (table.map Prod.fst).Nodup)
    (hlocal : ∀ g ∈ table, g.2.Nodup)
    (hhist : ∀ g ∈ table, ∀ w ∈ g.2, shortKey w = g.1)
    (hsize : (narrowRows n).length ≤ (table.flatMap Prod.snd).length) :
    ∀ w ∈ narrowRows n, ∃ g ∈ table, w ∈ g.2 := by
  have h : (table.flatMap Prod.snd).toFinset ⊆ (narrowRows n).toFinset := by
    intro w hw
    obtain ⟨g, hg, hgw⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hw)
    exact List.mem_toFinset.mpr (validNarrowRow_mem (hvalid g hg w hgw))
  have he : (table.flatMap Prod.snd).toFinset = (narrowRows n).toFinset := by
    apply Finset.eq_of_subset_of_card_le h
    rw [List.toFinset_card_of_nodup (bucketRows_nodup table hkeys hlocal hhist)]
    exact (List.toFinset_card_le (l := narrowRows n)).trans hsize
  intro w hw
  have hm : w ∈ (table.flatMap Prod.snd).toFinset := he.symm ▸ List.mem_toFinset.mpr hw
  exact List.mem_flatMap.mp (List.mem_toFinset.mp hm)

end AllDiagrams
