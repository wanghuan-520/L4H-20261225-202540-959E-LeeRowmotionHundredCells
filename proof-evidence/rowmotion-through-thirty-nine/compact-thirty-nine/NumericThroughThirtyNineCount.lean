import NumericThroughThirtyEightCount
import NumericCompact39CountCoverage

namespace AllDiagrams.Compact

open RowMotion

theorem no_collision_through_thirty_nine {D E : YoungDiagram}
    (hd : D.card ≤ 39) (hb : leeBag D = leeBag E) : D = E ∨ D = E.transpose := by
  by_cases h38 : D.card ≤ 38
  · exact no_collision_through_thirty_eight h38 hb
  · have h39 : D.card = 39 := by omega
    exact NumericCompact39.no_collision h39 ((area_invariant D E hb).symm.trans h39) hb

end AllDiagrams.Compact

#print axioms AllDiagrams.Compact.no_collision_through_thirty_nine
