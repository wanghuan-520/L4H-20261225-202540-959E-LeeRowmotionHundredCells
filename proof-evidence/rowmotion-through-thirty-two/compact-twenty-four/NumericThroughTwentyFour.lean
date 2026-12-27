import NumericThroughTwentyThree
import NumericCompact24

namespace AllDiagrams.Compact

open RowMotion

theorem no_collision_through_twenty_four {D E : YoungDiagram}
    (hd : D.card ≤ 24) (hb : leeBag D = leeBag E) : D = E ∨ D = E.transpose := by
  by_cases h23 : D.card ≤ 23
  · exact no_collision_through_twenty_three h23 hb
  · have h24 : D.card = 24 := by omega
    exact NumericCompact24.no_collision h24 ((area_invariant D E hb).symm.trans h24) hb

end AllDiagrams.Compact

#print axioms AllDiagrams.Compact.no_collision_through_twenty_four
