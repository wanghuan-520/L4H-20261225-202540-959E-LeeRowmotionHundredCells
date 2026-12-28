import FastAnti
import Signature

namespace RowMotion

def fastOrbit (D : YoungDiagram) (A : Finset Cell) : Finset (Finset Cell) :=
  (Finset.range (fastAnti D).card).image (stepIter D A)

theorem fastOrbit_eq (D : YoungDiagram) (A : Finset Cell) :
    fastOrbit D A = orbit D A := by
  unfold fastOrbit orbit
  rw [fastAnti_eq]

def fastSignature (D : YoungDiagram) : List (List ℕ) :=
  let os := (fastAnti D).image (fastOrbit D)
  (os.val.map (fun O => (O.val.map Finset.card).sort (· ≤ ·))).sort (· ≤ ·)

theorem fastSignature_eq (D : YoungDiagram) : fastSignature D = signature D := by
  unfold fastSignature signature
  rw [fastAnti_eq,show fastOrbit D = orbit D from funext (fastOrbit_eq D)]

def fastScore (w : List ℕ) := fastSignature (byRows w)

theorem fastScore_eq (w : List ℕ) : fastScore w = score w :=
  fastSignature_eq _

end RowMotion
