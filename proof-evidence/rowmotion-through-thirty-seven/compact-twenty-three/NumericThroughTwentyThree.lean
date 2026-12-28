import NumericThroughTwentyTwo
import NumericCompact23

namespace AllDiagrams.Compact

open RowMotion

theorem no_collision_through_twenty_three {D E : YoungDiagram}
    (hd : D.card ≤ 23) (hb : leeBag D = leeBag E) : D = E ∨ D = E.transpose := by
  by_cases h22 : D.card ≤ 22
  · exact no_collision_through_twenty_two h22 hb
  · have h23 : D.card = 23 := by omega
    exact NumericCompact23.no_collision h23 ((area_invariant D E hb).symm.trans h23) hb

end AllDiagrams.Compact

#print axioms AllDiagrams.Compact.no_collision_through_twenty_three
