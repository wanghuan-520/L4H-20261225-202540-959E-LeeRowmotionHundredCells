import Rows

namespace RowMotion

def fastInsSort {α : Type} [LinearOrder α] (s : Multiset α) : List α :=
  Quot.liftOn s (List.insertionSort (· ≤ ·)) (fun a b h => by
    rw [← List.mergeSort_eq_insertionSort, ← List.mergeSort_eq_insertionSort]
    exact congrArg (fun t : Multiset α => t.sort (· ≤ ·)) (Quot.sound h))

theorem fastInsSort_eq {α : Type} [LinearOrder α] (s : Multiset α) :
    fastInsSort s = s.sort (· ≤ ·) := by
  induction s using Quot.ind with
  | _ l => exact (List.mergeSort_eq_insertionSort _ l).symm

def fastKernelScore (w : List ℕ) : List (List ℕ) :=
  let os := (fastAntiRows w).image (fastOrbitRows w)
  fastInsSort (os.val.map (fun O => fastInsSort (O.val.map Finset.card)))

theorem fastKernelScore_eq (w : List ℕ) (hs : w.SortedGE)
    (hp : ∀ x ∈ w, 0 < x) : fastKernelScore w = score w := by
  rw [← fastScoreRows_eq w hs hp]
  simp only [fastKernelScore, fastScoreRows, fastInsSort_eq]

example : fastKernelScore [2,1] = [[0,1,2],[1,1]] := by decide +kernel
example : fastKernelScore [2,2] = [[0,1,1,2],[1,1]] := by decide +kernel

end RowMotion
