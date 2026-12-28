import NumericThroughThirtyOneHead
import NumericCompact32HeadCoverage

namespace AllDiagrams.Compact

open RowMotion

theorem no_collision_through_thirty_two {D E : YoungDiagram}
    (hd : D.card ≤ 32) (hb : leeBag D = leeBag E) : D = E ∨ D = E.transpose := by
  by_cases h31 : D.card ≤ 31
  · exact no_collision_through_thirty_one h31 hb
  · have h32 : D.card = 32 := by omega
    exact NumericCompact32.no_collision h32 ((area_invariant D E hb).symm.trans h32) hb

end AllDiagrams.Compact

#print axioms AllDiagrams.Compact.no_collision_through_thirty_two
