import NumericThroughThirtyThreeHead
import NumericCompact34HeadCoverage

namespace AllDiagrams.Compact

open RowMotion

theorem no_collision_through_thirty_four {D E : YoungDiagram}
    (hd : D.card ≤ 34) (hb : leeBag D = leeBag E) : D = E ∨ D = E.transpose := by
  by_cases h33 : D.card ≤ 33
  · exact no_collision_through_thirty_three h33 hb
  · have h34 : D.card = 34 := by omega
    exact NumericCompact34.no_collision h34 ((area_invariant D E hb).symm.trans h34) hb

end AllDiagrams.Compact

#print axioms AllDiagrams.Compact.no_collision_through_thirty_four
