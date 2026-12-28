import NumericThroughTwentyNineHead
import NumericCompact30HeadCoverage

namespace AllDiagrams.Compact

open RowMotion

theorem no_collision_through_thirty {D E : YoungDiagram}
    (hd : D.card ≤ 30) (hb : leeBag D = leeBag E) : D = E ∨ D = E.transpose := by
  by_cases h29 : D.card ≤ 29
  · exact no_collision_through_twenty_nine h29 hb
  · have h30 : D.card = 30 := by omega
    exact NumericCompact30.no_collision h30 ((area_invariant D E hb).symm.trans h30) hb

end AllDiagrams.Compact

#print axioms AllDiagrams.Compact.no_collision_through_thirty
