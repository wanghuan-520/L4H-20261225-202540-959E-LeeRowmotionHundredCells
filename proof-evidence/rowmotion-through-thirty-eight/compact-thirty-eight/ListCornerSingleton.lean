import ListCornerPeriodComparison
import SingletonReturn

namespace AllDiagrams

open RowMotion Finset

def listCornerSingletonReturnKey (n : Nat) (w : List Nat) : Nat :=
  if ((byRows w).cells.filter (fun c => listCornerIter w {c} n = {c})).Nonempty
  then 1 else 0

theorem listCornerSingletonReturnKey_eq (n : Nat) (w : List Nat)
    (h : w.SortedGE) (hp : ∀ x ∈ w, 0 < x) :
    listCornerSingletonReturnKey n w = singletonReturnKey n w := by
  simp only [listCornerSingletonReturnKey, singletonReturnKey, listCornerIter_eq w h hp,
    rowCornerIter_eq]

end AllDiagrams
