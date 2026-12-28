import NumericThroughTwentyFive
import NumericCompact26HeadCoverage

namespace AllDiagrams.Compact

open RowMotion

theorem no_collision_through_twenty_six {D E : YoungDiagram}
    (hd : D.card ≤ 26) (hb : leeBag D = leeBag E) : D = E ∨ D = E.transpose := by
  by_cases h25 : D.card ≤ 25
  · exact no_collision_through_twenty_five h25 hb
  · have h26 : D.card = 26 := by omega
    exact NumericCompact26.no_collision h26 ((area_invariant D E hb).symm.trans h26) hb

end AllDiagrams.Compact

#print axioms AllDiagrams.Compact.no_collision_through_twenty_six
