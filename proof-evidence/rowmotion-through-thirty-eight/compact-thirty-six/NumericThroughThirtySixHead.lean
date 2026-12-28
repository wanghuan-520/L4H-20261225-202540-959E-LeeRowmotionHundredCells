import NumericThroughThirtyFiveHead
import NumericCompact36HeadCoverage

namespace AllDiagrams.Compact

open RowMotion

theorem no_collision_through_thirty_six {D E : YoungDiagram}
    (hd : D.card ≤ 36) (hb : leeBag D = leeBag E) : D = E ∨ D = E.transpose := by
  by_cases h35 : D.card ≤ 35
  · exact no_collision_through_thirty_five h35 hb
  · have h36 : D.card = 36 := by omega
    exact NumericCompact36.no_collision h36 ((area_invariant D E hb).symm.trans h36) hb

end AllDiagrams.Compact

#print axioms AllDiagrams.Compact.no_collision_through_thirty_six
