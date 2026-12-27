import Signature

namespace AllDiagrams

def insSort {α : Type} [LinearOrder α] (s : Multiset α) : List α :=
  Quot.liftOn s (List.insertionSort (· ≤ ·)) (fun a b h => by
    rw [← List.mergeSort_eq_insertionSort, ← List.mergeSort_eq_insertionSort]
    exact congrArg (fun t : Multiset α => t.sort (· ≤ ·)) (Quot.sound h))

theorem insSort_eq {α : Type} [LinearOrder α] (s : Multiset α) :
    insSort s = s.sort (· ≤ ·) := by
  induction s using Quot.ind with
  | _ l =>
    exact (List.mergeSort_eq_insertionSort _ l).symm

def fastScore (w : List ℕ) : List (List ℕ) :=
  insSort ((RowMotion.bag (RowMotion.byRows w)).map insSort)

theorem fastScore_eq (w : List ℕ) : fastScore w = RowMotion.score w := by
  simp only [fastScore, insSort_eq, RowMotion.score, RowMotion.signature,
    RowMotion.bag, Multiset.map_map, Function.comp_def]

end AllDiagrams
