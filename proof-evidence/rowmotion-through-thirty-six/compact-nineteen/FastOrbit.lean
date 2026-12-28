import FastKey

namespace AllDiagrams

open RowMotion

/-- Use the arithmetic count for the same traversal fuel as `fusedOrbit`. -/
def numericEmptyOrbit (w : List ℕ) : Finset (Finset Cell) :=
  (visit (step (byRows w))
    (weighted (fun i => w[i]?.getD 0) 0 w.length (w[0]?.getD 0) (fun _ => 1))
    ∅).toFinset

theorem numericEmptyOrbit_eq (w : List ℕ) : numericEmptyOrbit w = fusedOrbit w ∅ := by
  have h : weighted (fun i => w[i]?.getD 0) 0 w.length (w[0]?.getD 0) (fun _ => 1) =
      (fastAntiRows w).card := by
    simp only [weighted_eq, fastAntiRows, Finset.sum_const, nsmul_one, Nat.cast_id]
  rw [numericEmptyOrbit, fusedOrbit, h]

def numericEmptyRows (w : List ℕ) : ℕ := (numericEmptyOrbit w).card

def numericEmptyOnes (w : List ℕ) : ℕ := ((numericEmptyOrbit w).val.map Finset.card).count 1

theorem numericEmptyRows_eq (w : List ℕ) : numericEmptyRows w = emptyRows w := by
  rw [numericEmptyRows, emptyRows, numericEmptyOrbit_eq]

theorem numericEmptyOnes_eq (w : List ℕ) : numericEmptyOnes w = emptyOnes w := by
  rw [numericEmptyOnes, emptyOnes, numericEmptyOrbit_eq]

theorem numeric_distinguishes_rows (g : Bucket) :
    distinguishes numericEmptyRows g = distinguishes emptyRows g := by
  rw [show numericEmptyRows = emptyRows from funext numericEmptyRows_eq]

theorem numeric_distinguishes_ones (g : Bucket) :
    distinguishes numericEmptyOnes g = distinguishes emptyOnes g := by
  rw [show numericEmptyOnes = emptyOnes from funext numericEmptyOnes_eq]

end AllDiagrams

#print axioms AllDiagrams.numericEmptyOrbit_eq
