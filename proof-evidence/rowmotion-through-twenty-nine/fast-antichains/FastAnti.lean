import Orbit
import Mathlib.Data.Finset.Union

namespace RowMotion
open Finset

abbrev Cell := ℕ × ℕ

def rowAntis (width : ℕ → ℕ) (r : ℕ) : ℕ → ℕ → Finset (Finset Cell)
  | 0, _ => {∅}
  | k+1, cap =>
    rowAntis width (r+1) k cap ∪
      (range (min cap (width r))).biUnion fun j =>
        (rowAntis width (r+1) k j).image (insert (r,j))

def RowAntiSpec (width : ℕ → ℕ) (r k cap : ℕ) (A : Finset Cell) : Prop :=
  (∀ x ∈ A, r ≤ x.1 ∧ x.1 < r+k ∧ x.2 < cap ∧ x.2 < width x.1) ∧
  (∀ x ∈ A, ∀ y ∈ A, x ≤ y → x = y)

theorem mem_rowAntis (width : ℕ → ℕ) (r k cap : ℕ) (A : Finset Cell) :
    A ∈ rowAntis width r k cap ↔ RowAntiSpec width r k cap A := by
  induction k generalizing r cap A with
  | zero =>
    rw [rowAntis,mem_singleton]
    constructor
    · rintro rfl
      simp [RowAntiSpec]
    · rintro ⟨hb,_⟩
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hl,hr,-⟩ := hb x hx
      omega
  | succ k ih =>
    simp only [rowAntis,mem_union,mem_biUnion,mem_range,mem_image,ih]
    constructor
    · rintro (⟨hb,ha⟩ | ⟨j,hj,B,⟨hb,ha⟩,rfl⟩)
      · refine ⟨?_,ha⟩
        intro x hx
        obtain ⟨hl,hr,hc,hw⟩ := hb x hx
        exact ⟨by omega,by omega,hc,hw⟩
      · have hj' := lt_min_iff.mp hj
        constructor
        · intro x hx
          rcases mem_insert.mp hx with rfl | hx
          · exact ⟨le_rfl,by omega,hj'.1,hj'.2⟩
          · obtain ⟨hl,hr,hc,hw⟩ := hb x hx
            exact ⟨by omega,by omega,hc.trans hj'.1,hw⟩
        · intro x hx y hy hxy
          rcases mem_insert.mp hx with rfl | hx <;> rcases mem_insert.mp hy with rfl | hy
          · rfl
          · exact ((not_le_of_gt (hb y hy).2.2.1) hxy.2).elim
          · exact ((not_le_of_gt (hb x hx).1) hxy.1).elim
          · exact ha x hx y hy hxy
    · rintro ⟨hb,ha⟩
      by_cases h : ∃ j, (r,j) ∈ A
      · obtain ⟨j,hj⟩ := h
        refine Or.inr ⟨j,lt_min (hb _ hj).2.2.1 (hb _ hj).2.2.2,
          A.erase (r,j),⟨?_,?_⟩,insert_erase hj⟩
        · intro x hx
          obtain ⟨hne,hm⟩ := mem_erase.mp hx
          obtain ⟨hl,hr,hc,hw⟩ := hb x hm
          have hl' : r < x.1 := by
            by_contra he
            have hfirst : x.1 = r := by omega
            cases le_total x.2 j with
            | inl hle => exact hne (ha x hm _ hj ⟨hfirst.le,hle⟩)
            | inr hle => exact hne ((ha _ hj x hm ⟨hfirst.ge,hle⟩).symm)
          have hc' : x.2 < j := by
            by_contra he
            exact hne ((ha _ hj x hm ⟨hl,le_of_not_gt he⟩).symm)
          exact ⟨hl',by omega,hc',hw⟩
        · intro x hx y hy hxy
          exact ha x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) hxy
      · refine Or.inl ⟨?_,ha⟩
        intro x hx
        obtain ⟨hl,hr,hc,hw⟩ := hb x hx
        have he : x.1 ≠ r := fun e => h ⟨x.2,by simpa [← e] using hx⟩
        exact ⟨by omega,by omega,hc,hw⟩

def fastAnti (D : YoungDiagram) : Finset (Finset Cell) :=
  rowAntis D.rowLen 0 (D.colLen 0) (D.rowLen 0)

theorem fastAnti_eq (D : YoungDiagram) : fastAnti D = antiT D := by
  ext A
  simp only [fastAnti,mem_rowAntis,antiT,mem_filter,mem_powerset,RowAntiSpec]
  refine and_congr_left (fun _ => ?_)
  constructor
  · intro h x hx
    exact YoungDiagram.mem_iff_lt_rowLen.mpr (h x hx).2.2.2
  · intro h x hx
    have hm : x ∈ D := h hx
    have hwidth : x.2 < D.rowLen x.1 := YoungDiagram.mem_iff_lt_rowLen.mp hm
    have hheight : x.1 < D.colLen 0 :=
      YoungDiagram.mem_iff_lt_colLen.mp (D.up_left_mem (le_refl _) (Nat.zero_le _) hm)
    exact ⟨Nat.zero_le _,by simpa using hheight,
      hwidth.trans_le (D.rowLen_anti 0 _ (Nat.zero_le _)),hwidth⟩

end RowMotion
