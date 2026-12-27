import NumericThroughTwentySevenHead
import NumericCompact28HeadCoverage

namespace AllDiagrams.Compact

open RowMotion

theorem no_collision_through_twenty_eight {D E : YoungDiagram}
    (hd : D.card ≤ 28) (hb : leeBag D = leeBag E) : D = E ∨ D = E.transpose := by
  by_cases h27 : D.card ≤ 27
  · exact no_collision_through_twenty_seven h27 hb
  · have h28 : D.card = 28 := by omega
    exact NumericCompact28.no_collision h28 ((area_invariant D E hb).symm.trans h28) hb

end AllDiagrams.Compact

#print axioms AllDiagrams.Compact.no_collision_through_twenty_eight
