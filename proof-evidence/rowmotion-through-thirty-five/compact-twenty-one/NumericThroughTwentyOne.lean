import NumericThroughTwenty
import NumericCompact21

namespace AllDiagrams.Compact

open RowMotion

theorem no_collision_through_twenty_one {D E : YoungDiagram}
    (hd : D.card ≤ 21) (hb : leeBag D = leeBag E) : D = E ∨ D = E.transpose := by
  by_cases h20 : D.card ≤ 20
  · exact no_collision_through_twenty h20 hb
  · have h21 : D.card = 21 := by omega
    exact NumericCompact21.no_collision h21 ((area_invariant D E hb).symm.trans h21) hb

end AllDiagrams.Compact

#print axioms AllDiagrams.Compact.no_collision_through_twenty_one
