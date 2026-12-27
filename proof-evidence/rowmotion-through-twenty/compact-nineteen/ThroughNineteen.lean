import ThroughEighteen
import NumericCompact19

namespace AllDiagrams.Compact

open RowMotion

theorem no_collision_through_nineteen {D E : YoungDiagram}
    (hd : D.card ≤ 19) (hb : leeBag D = leeBag E) : D = E ∨ D = E.transpose := by
  have hEq : D.card = E.card := area_invariant D E hb
  by_cases h18 : D.card ≤ 18
  · exact no_collision_through_eighteen h18 hb
  · have h19 : D.card = 19 := by omega
    exact NumericCompact19.no_collision h19 (hEq.symm.trans h19) hb

end AllDiagrams.Compact

#print axioms AllDiagrams.Compact.no_collision_through_nineteen
