import NumericThroughThirtyHead
import NumericCompact31HeadCoverage

namespace AllDiagrams.Compact

open RowMotion

theorem no_collision_through_thirty_one {D E : YoungDiagram}
    (hd : D.card ≤ 31) (hb : leeBag D = leeBag E) : D = E ∨ D = E.transpose := by
  by_cases h30 : D.card ≤ 30
  · exact no_collision_through_thirty h30 hb
  · have h31 : D.card = 31 := by omega
    exact NumericCompact31.no_collision h31 ((area_invariant D E hb).symm.trans h31) hb

end AllDiagrams.Compact

#print axioms AllDiagrams.Compact.no_collision_through_thirty_one
