import Reach
import Mathlib.Data.Finset.Sort
namespace RowMotion
open Finset

def signature (D : YoungDiagram) : List (List ℕ) :=
  let os := (antiT D).image (orbit D)
  (os.val.map (fun O => (O.val.map Finset.card).sort (· ≤ ·))).sort (· ≤ ·)

theorem same_signature (D E : YoungDiagram) (h : leeBag D = leeBag E) :
    signature D = signature E := by
  have eq := (bag_eq D).trans (h.trans (bag_eq E).symm)
  apply congrArg (fun q : Multiset (Multiset ℕ) =>
    (q.map (fun t => t.sort (· ≤ ·))).sort (· ≤ ·)) at eq
  simpa only [bag,signature,Multiset.map_map,Function.comp_def] using eq

def byRows (w : List ℕ) : YoungDiagram :=
  if h : w.SortedGE then YoungDiagram.ofRowLens w h else ⊥

theorem byRows_eq (D : YoungDiagram) : byRows D.rowLens = D := by
  rw [byRows,dite_eq_left D.rowLens_sorted,YoungDiagram.ofRowLens_to_rowLens_eq_self]

def score (w : List ℕ) := signature (byRows w)
#eval score [2,1]
#eval score [2,2]
end RowMotion
