import PartitionOrbit
import FastKernelScore

namespace AllDiagrams

open RowMotion Finset

def fastAntiList (w : List ℕ) : List (Finset Cell) :=
  (insSort ((fastAntiRows w).val.map code)).map decode

theorem fastAntiList_eq (w : List ℕ) (hs : w.SortedGE)
    (hp : ∀ x ∈ w, 0 < x) : fastAntiList w = antiList (byRows w) := by
  rw [fastAntiList, antiList,fastAntiRows_byRows w hs hp]

def fusedOrbit (w : List ℕ) (a : Finset Cell) : Finset (Finset Cell) :=
  (visit (step (byRows w)) (fastAntiRows w).card a).toFinset

theorem fusedOrbit_eq (w : List ℕ) (hs : w.SortedGE)
    (hp : ∀ x ∈ w, 0 < x) (a : Finset Cell) : fusedOrbit w a = linOrbit (byRows w) a := by
  rw [fusedOrbit,fastAntiRows_byRows w hs hp,linOrbit]

def fusedScore (w : List ℕ) : List (List ℕ) :=
  insSort ((collect (fusedOrbit w) (fastAntiList w)).val.map fun O =>
    insSort (O.val.map Finset.card))

theorem fusedScore_eq (w : List ℕ) (hs : w.SortedGE)
    (hp : ∀ x ∈ w, 0 < x) : fusedScore w = score w := by
  rw [fusedScore, fastAntiList_eq w hs hp, funext (fusedOrbit_eq w hs hp)]
  exact (partitionScore_eq w).trans (fastScore_eq w)

end AllDiagrams
