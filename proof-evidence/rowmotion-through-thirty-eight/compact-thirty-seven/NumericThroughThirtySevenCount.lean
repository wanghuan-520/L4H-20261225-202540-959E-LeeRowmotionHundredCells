import NumericThroughThirtySixHead
import NumericCompact37CountCoverage

namespace AllDiagrams.Compact

open RowMotion

theorem no_collision_through_thirty_seven {D E : YoungDiagram}
    (hd : D.card ≤ 37) (hb : leeBag D = leeBag E) : D = E ∨ D = E.transpose := by
  by_cases h36 : D.card ≤ 36
  · exact no_collision_through_thirty_six h36 hb
  · have h37 : D.card = 37 := by omega
    exact NumericCompact37.no_collision h37 ((area_invariant D E hb).symm.trans h37) hb

end AllDiagrams.Compact

#print axioms AllDiagrams.Compact.no_collision_through_thirty_seven
