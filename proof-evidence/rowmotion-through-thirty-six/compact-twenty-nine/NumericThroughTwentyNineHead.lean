import NumericThroughTwentyEightHead
import NumericCompact29HeadCoverage

namespace AllDiagrams.Compact

open RowMotion

theorem no_collision_through_twenty_nine {D E : YoungDiagram}
    (hd : D.card ≤ 29) (hb : leeBag D = leeBag E) : D = E ∨ D = E.transpose := by
  by_cases h28 : D.card ≤ 28
  · exact no_collision_through_twenty_eight h28 hb
  · have h29 : D.card = 29 := by omega
    exact NumericCompact29.no_collision h29 ((area_invariant D E hb).symm.trans h29) hb

end AllDiagrams.Compact

#print axioms AllDiagrams.Compact.no_collision_through_twenty_nine
