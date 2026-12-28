import NumericThroughThirtySevenCount
import NumericCompact38CountCoverage

namespace AllDiagrams.Compact

open RowMotion

theorem no_collision_through_thirty_eight {D E : YoungDiagram}
    (hd : D.card ≤ 38) (hb : leeBag D = leeBag E) : D = E ∨ D = E.transpose := by
  by_cases h37 : D.card ≤ 37
  · exact no_collision_through_thirty_seven h37 hb
  · have h38 : D.card = 38 := by omega
    exact NumericCompact38.no_collision h38 ((area_invariant D E hb).symm.trans h38) hb

end AllDiagrams.Compact

#print axioms AllDiagrams.Compact.no_collision_through_thirty_eight
