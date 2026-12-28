import NumericThroughTwentyFour
import NumericCompact25

namespace AllDiagrams.Compact

open RowMotion

theorem no_collision_through_twenty_five {D E : YoungDiagram}
    (hd : D.card ≤ 25) (hb : leeBag D = leeBag E) : D = E ∨ D = E.transpose := by
  by_cases h24 : D.card ≤ 24
  · exact no_collision_through_twenty_four h24 hb
  · have h25 : D.card = 25 := by omega
    exact NumericCompact25.no_collision h25 ((area_invariant D E hb).symm.trans h25) hb

end AllDiagrams.Compact

#print axioms AllDiagrams.Compact.no_collision_through_twenty_five
