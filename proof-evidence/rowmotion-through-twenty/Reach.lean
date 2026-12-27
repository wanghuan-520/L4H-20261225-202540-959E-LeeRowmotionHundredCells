import Orbit
import Mathlib.Data.Finset.Card

namespace RowMotion
open Finset

theorem step_mem (D : YoungDiagram) {A : Finset (ℕ × ℕ)} (h : A ∈ antiT D) (n : ℕ) :
    stepIter D A n ∈ antiT D := by
  cases n
  · exact h
  · exact next_mem _ _

theorem early_of_reach {α : Type*} (S : Finset α) (f : α → α) (a : α)
    (hs : ∀ n : ℕ, f^[n] a ∈ S) (k : ℕ) :
    ∃ j < S.card, f^[j] a = f^[k] a := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h : k < S.card
    · exact ⟨k,h,rfl⟩
    obtain ⟨i,hi,j,hj,hn,e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := Finset.range (k+1)) (t := S) (by simp; omega)
      (f := fun n => f^[n] a) (fun n _ => hs n)
    have aux (i j : ℕ) (hh : i < j) (hj : j < k+1) (e : f^[i] a = f^[j] a) :
        ∃ m < S.card, f^[m] a = f^[k] a := by
      have hz : i + (k-j) < k := by omega
      obtain ⟨m,hm,he⟩ := ih _ hz
      refine ⟨m,hm,he.trans ?_⟩
      have eq := congrArg (fun z => f^[k-j] z) e
      rw [← Function.iterate_add_apply,← Function.iterate_add_apply] at eq
      simpa [Nat.add_comm,show k-j+j=k by omega] using eq
    simp only [Finset.mem_range] at hi hj
    rcases lt_or_gt_of_ne hn with z|z
    · exact aux i j z hj e
    · exact aux j i z hi e.symm

def orbit (D : YoungDiagram) (A : Finset (ℕ × ℕ)) : Finset (Finset (ℕ × ℕ)) :=
    (Finset.range (antiT D).card).image (stepIter D A)

theorem orbit_eq (D : YoungDiagram) (A : Finset (ℕ × ℕ)) (ha : A ∈ antiT D) :
    orbit D A = leeOrbit D A := by
  classical
  ext B
  rw [orbit,mem_image,leeOrbit,mem_filter,← antiT_eq]
  constructor
  · rintro ⟨k,_,rfl⟩
    exact ⟨step_mem D ha k,⟨k,(step_iter _ _ _).symm⟩⟩
  · rintro ⟨_, k, hk⟩
    have h (n : ℕ) : (leeNext D)^[n] A ∈ antiT D := by rw [← step_iter];exact step_mem D ha n
    obtain ⟨j,hj,h⟩ := early_of_reach (antiT D) (leeNext D) A h k
    exact ⟨j,mem_range.mpr hj,(step_iter _ _ _).trans (h.trans hk)⟩

def bag (D : YoungDiagram) : Multiset (Multiset ℕ) :=
  ((antiT D).image (orbit D)).val.map fun O => O.val.map Finset.card

theorem bag_eq (D : YoungDiagram) : bag D = leeBag D := by
  classical
  have h : (antiT D).image (orbit D) = (leeAntichains D).image (leeOrbit D) := by
    rw [← antiT_eq]
    exact Finset.image_congr fun a ha => orbit_eq D a ha
  change Multiset.map _ ((antiT D).image (orbit D)).val = Multiset.map _ ((leeAntichains D).image (leeOrbit D)).val
  rw [h]
end RowMotion
