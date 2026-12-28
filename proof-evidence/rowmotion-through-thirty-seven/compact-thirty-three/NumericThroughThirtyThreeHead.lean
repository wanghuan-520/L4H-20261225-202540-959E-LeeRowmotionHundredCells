import NumericThroughThirtyTwoHead
import NumericCompact33HeadCoverage

namespace AllDiagrams.Compact

open RowMotion

theorem no_collision_through_thirty_three {D E : YoungDiagram}
    (hd : D.card ≤ 33) (hb : leeBag D = leeBag E) : D = E ∨ D = E.transpose := by
  by_cases h32 : D.card ≤ 32
  · exact no_collision_through_thirty_two h32 hb
  · have h33 : D.card = 33 := by omega
    exact NumericCompact33.no_collision h33 ((area_invariant D E hb).symm.trans h33) hb

end AllDiagrams.Compact

#print axioms AllDiagrams.Compact.no_collision_through_thirty_three
