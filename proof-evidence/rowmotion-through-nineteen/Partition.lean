import Reach
import Mathlib.Data.Finset.Max
namespace RowMotion
open Finset

def down (D : YoungDiagram) (A : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  D.cells.filter fun x => ∃ y ∈ A, x ≤ y

theorem antichain_ext {A B : Finset (ℕ × ℕ)}
    (hA : ∀ x ∈ A, ∀ y ∈ A, x ≤ y → x = y)
    (hB : ∀ x ∈ B, ∀ y ∈ B, x ≤ y → x = y)
    (hAB : ∀ x ∈ A, ∃ y ∈ B, x ≤ y) (hBA : ∀ x ∈ B, ∃ y ∈ A, x ≤ y) :
    A = B := by
  ext x
  constructor
  · intro hx
    obtain ⟨y,hy,hxy⟩ := hAB x hx
    obtain ⟨z,hz,hyz⟩ := hBA y hy
    have he := hA x hx z hz (hxy.trans hyz)
    have e : x = y := le_antisymm hxy (by simpa [← he] using hyz)
    simpa [e] using hy
  · intro hx
    obtain ⟨y,hy,hxy⟩ := hBA x hx
    obtain ⟨z,hz,hyz⟩ := hAB y hy
    have he := hB x hx z hz (hxy.trans hyz)
    have e : x = y := le_antisymm hxy (by simpa [← he] using hyz)
    simpa [e] using hy

theorem down_injective (D : YoungDiagram) {A B : Finset (ℕ × ℕ)}
    (hA : A ∈ antiT D) (hB : B ∈ antiT D) (h : down D A = down D B) : A = B := by
  unfold antiT at hA hB
  obtain ⟨hAs,hAa⟩ := Finset.mem_filter.mp hA
  obtain ⟨hBs,hBa⟩ := Finset.mem_filter.mp hB
  apply antichain_ext hAa hBa
  · intro x hx
    have hx' : x ∈ down D A := Finset.mem_filter.mpr ⟨mem_powerset.mp hAs hx,x,hx,le_rfl⟩
    rw [h] at hx'
    exact (Finset.mem_filter.mp hx').2
  · intro x hx
    have hx' : x ∈ down D B := Finset.mem_filter.mpr ⟨mem_powerset.mp hBs hx,x,hx,le_rfl⟩
    rw [← h] at hx'
    exact (Finset.mem_filter.mp hx').2

theorem down_not_mem_iff (D : YoungDiagram) (A : Finset (ℕ × ℕ)) (x : ℕ × ℕ)
    (hx : x ∈ D.cells) :
    x ∉ down D A ↔ ∃ y ∈ step D A, y ≤ x := by
  classical
  let F := D.cells.filter (fun y => ¬ ∃ z ∈ A, y ≤ z)
  constructor
  · intro h
    have hf : x ∈ F := by simp only [F,mem_filter, hx, true_and]; simpa [down,hx] using h
    let T := F.filter (· ≤ x)
    have ht : T.Nonempty := ⟨x,mem_filter.mpr ⟨hf,le_rfl⟩⟩
    obtain ⟨y,hy,hmin⟩ := Finset.exists_minimal ht
    obtain ⟨hF,hle⟩ := Finset.mem_filter.mp hy
    refine ⟨y,?_,hle⟩
    change y ∈ F.filter (fun z => ∀ w ∈ F, w ≤ z → w = z)
    refine Finset.mem_filter.mpr ⟨hF,?_⟩
    intro z hz hz'
    exact le_antisymm hz' (hmin (Finset.mem_filter.mpr ⟨hz,hz'.trans hle⟩) hz')
  · rintro ⟨y,hy,hxy⟩ hxd
    have hyt : y ∈ F := (Finset.mem_filter.mp hy).1
    obtain ⟨z,hz,hxz⟩ := (Finset.mem_filter.mp hxd).2
    exact (Finset.mem_filter.mp hyt).2 ⟨z,hz,hxy.trans hxz⟩

theorem step_injective (D : YoungDiagram) {A B : Finset (ℕ × ℕ)}
    (hA : A ∈ antiT D) (hB : B ∈ antiT D) (h : step D A = step D B) : A = B := by
  apply down_injective D hA hB
  ext x
  by_cases hx : x ∈ D.cells
  · have he := (down_not_mem_iff D A x hx).trans (h ▸ (down_not_mem_iff D B x hx).symm)
    exact not_iff_not.mp he
  · simp [down,hx]
end RowMotion
