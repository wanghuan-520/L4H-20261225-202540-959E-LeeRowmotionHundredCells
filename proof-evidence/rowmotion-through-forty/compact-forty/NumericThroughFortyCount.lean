import NumericThroughThirtyNineCount
import NumericCompact40CountCoverage

namespace AllDiagrams.Compact

open RowMotion

theorem no_collision_through_forty {D E : YoungDiagram}
    (hd : D.card ≤ 40) (hb : leeBag D = leeBag E) : D = E ∨ D = E.transpose := by
  by_cases h39 : D.card ≤ 39
  · exact no_collision_through_thirty_nine h39 hb
  · have h40 : D.card = 40 := by omega
    exact NumericCompact40.no_collision h40 ((area_invariant D E hb).symm.trans h40) hb

end AllDiagrams.Compact

#print axioms AllDiagrams.Compact.no_collision_through_forty
