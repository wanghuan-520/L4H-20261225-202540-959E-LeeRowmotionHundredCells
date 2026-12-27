import FastOrbit
import PairChecks

namespace AllDiagrams

open RowMotion

def numericMixedCheck (g : Bucket) : Bool :=
  g.2.all fun a => g.2.all fun b =>
    decide ((byRows a).cells = (byRows b).cells) ||
      decide ((byRows a).cells = (byRows b).transpose.cells) ||
      decide (numericEmptyRows a ≠ numericEmptyRows b) ||
      decide (numericEmptyOnes a ≠ numericEmptyOnes b)

theorem numericMixedCheck_eq (g : Bucket) : numericMixedCheck g = mixedCheck g := by
  unfold numericMixedCheck
  rw [show numericEmptyRows = emptyRows from funext numericEmptyRows_eq,
    show numericEmptyOnes = emptyOnes from funext numericEmptyOnes_eq]
  rfl

end AllDiagrams

#print axioms AllDiagrams.numericMixedCheck_eq
