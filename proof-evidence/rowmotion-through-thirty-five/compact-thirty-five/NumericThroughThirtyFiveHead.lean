import NumericThroughThirtyFourHead
import NumericCompact35HeadCoverage

namespace AllDiagrams.Compact

open RowMotion

theorem no_collision_through_thirty_five {D E : YoungDiagram}
    (hd : D.card ≤ 35) (hb : leeBag D = leeBag E) : D = E ∨ D = E.transpose := by
  by_cases h34 : D.card ≤ 34
  · exact no_collision_through_thirty_four h34 hb
  · have h35 : D.card = 35 := by omega
    exact NumericCompact35.no_collision h35 ((area_invariant D E hb).symm.trans h35) hb

end AllDiagrams.Compact

#print axioms AllDiagrams.Compact.no_collision_through_thirty_five
