import Target

namespace LeeTranspose
open Finset

abbrev Cell := ℕ × ℕ

def swapE : Cell ≃ Cell := Equiv.prodComm _ _

def swapCells (A : Finset Cell) : Finset Cell := A.map swapE.toEmbedding

@[simp] theorem mem_swapCells (A : Finset Cell) (x : Cell) :
    x ∈ swapCells A ↔ x.swap ∈ A := by
  simp [swapCells,swapE]

@[simp] theorem swapCells_swapCells (A : Finset Cell) : swapCells (swapCells A) = A := by
  ext x
  simp

@[simp] theorem swapCells_card (A : Finset Cell) : (swapCells A).card = A.card := card_map _

def swapFinset : Finset Cell ≃ Finset Cell where
  toFun := swapCells
  invFun := swapCells
  left_inv := swapCells_swapCells
  right_inv := swapCells_swapCells

theorem swap_le (x y : Cell) : x.swap ≤ y.swap ↔ x ≤ y := by
  exact and_comm

theorem antichain_swap (D : YoungDiagram) (A : Finset Cell) :
    swapCells A ∈ leeAntichains D.transpose ↔ A ∈ leeAntichains D := by
  classical
  have aux (D : YoungDiagram) (A : Finset Cell) :
      A ∈ leeAntichains D → swapCells A ∈ leeAntichains D.transpose := by
    simp only [leeAntichains,mem_filter,mem_powerset]
    rintro ⟨hsub,hanti⟩
    constructor
    · intro x hx
      exact YoungDiagram.mem_transpose.mpr (hsub (mem_swapCells A x |>.mp hx))
    · intro x hx y hy hxy
      have he := hanti _ (mem_swapCells A x |>.mp hx) _ (mem_swapCells A y |>.mp hy)
        ((swap_le x y).mpr hxy)
      exact congrArg Prod.swap he
  exact ⟨fun h => by simpa using aux D.transpose (swapCells A) h,aux D A⟩

noncomputable def outside (D : YoungDiagram) (A : Finset Cell) : Finset Cell :=
  D.cells.filter fun x => ¬ ∃ y ∈ A, x ≤ y

theorem outside_swap (D : YoungDiagram) (A : Finset Cell) (x : Cell) :
    x ∈ outside D.transpose (swapCells A) ↔ x.swap ∈ outside D A := by
  simp only [outside,mem_filter,YoungDiagram.mem_cells,YoungDiagram.mem_transpose,mem_swapCells]
  refine and_congr_right (fun _ => not_congr ?_)
  constructor
  · rintro ⟨y,hy,hxy⟩
    exact ⟨y.swap,hy,(swap_le x y).mpr hxy⟩
  · rintro ⟨y,hy,hxy⟩
    exact ⟨y.swap,hy,(swap_le x y.swap).mp hxy⟩

theorem next_swap (D : YoungDiagram) (A : Finset Cell) :
    leeNext D.transpose (swapCells A) = swapCells (leeNext D A) := by
  ext x
  rw [mem_swapCells]
  change (x ∈ (outside D.transpose (swapCells A)).filter
    (fun z => ∀ y ∈ outside D.transpose (swapCells A), y ≤ z → y = z)) ↔
    (x.swap ∈ (outside D A).filter
    (fun z => ∀ y ∈ outside D A, y ≤ z → y = z))
  simp only [mem_filter,outside_swap]
  refine and_congr_right (fun _ => ?_)
  constructor
  · intro h y hy hyx
    exact congrArg Prod.swap (h y.swap hy ((swap_le y.swap x).mp hyx))
  · intro h y hy hyx
    exact congrArg Prod.swap (h y.swap hy ((swap_le y x).mpr hyx))

end LeeTranspose
