import NumericThroughTwentyOne
import NumericCompact22

namespace AllDiagrams.Compact

open RowMotion

theorem no_collision_through_twenty_two {D E : YoungDiagram}
    (hd : D.card ≤ 22) (hb : leeBag D = leeBag E) : D = E ∨ D = E.transpose := by
  by_cases h21 : D.card ≤ 21
  · exact no_collision_through_twenty_one h21 hb
  · have h22 : D.card = 22 := by omega
    exact NumericCompact22.no_collision h22 ((area_invariant D E hb).symm.trans h22) hb

end AllDiagrams.Compact

#print axioms AllDiagrams.Compact.no_collision_through_twenty_two
