import ListCornerEmptyFeature
import ListCornerSingleton
import ReturnFeature

namespace AllDiagrams

open RowMotion

/-- The empty orbit's triple count and the 30-step singleton-return flag. -/
def area38Feature (w : List Nat) : Nat :=
  2 * listCornerEmptySize 3 w + listCornerSingletonReturnKey 30 w

theorem area38Feature_inv (D E : YoungDiagram) (h : leeBag D = leeBag E) :
    area38Feature D.rowLens = area38Feature E.rowLens := by
  unfold area38Feature
  rw [listCornerEmptySize_inv 3 D E h,
    listCornerSingletonReturnKey_eq 30 _ D.rowLens_sorted D.pos_of_mem_rowLens,
    listCornerSingletonReturnKey_eq 30 _ E.rowLens_sorted E.pos_of_mem_rowLens,
    singletonReturnKey_inv D E h 30]

end AllDiagrams
