import ThroughNineteen
import NumericCompact20

namespace AllDiagrams.Compact

open RowMotion

theorem no_collision_through_twenty {D E : YoungDiagram}
    (hd : D.card ≤ 20) (hb : leeBag D = leeBag E) : D = E ∨ D = E.transpose := by
  by_cases h19 : D.card ≤ 19
  · exact no_collision_through_nineteen h19 hb
  · have h20 : D.card = 20 := by omega
    exact NumericCompact20.no_collision h20 ((area_invariant D E hb).symm.trans h20) hb

end AllDiagrams.Compact

#print axioms AllDiagrams.Compact.no_collision_through_twenty
