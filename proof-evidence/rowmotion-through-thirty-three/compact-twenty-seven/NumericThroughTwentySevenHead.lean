import NumericThroughTwentySixHead
import NumericCompact27HeadCoverage

namespace AllDiagrams.Compact

open RowMotion

theorem no_collision_through_twenty_seven {D E : YoungDiagram}
    (hd : D.card ≤ 27) (hb : leeBag D = leeBag E) : D = E ∨ D = E.transpose := by
  by_cases h26 : D.card ≤ 26
  · exact no_collision_through_twenty_six h26 hb
  · have h27 : D.card = 27 := by omega
    exact NumericCompact27.no_collision h27 ((area_invariant D E hb).symm.trans h27) hb

end AllDiagrams.Compact

#print axioms AllDiagrams.Compact.no_collision_through_twenty_seven
