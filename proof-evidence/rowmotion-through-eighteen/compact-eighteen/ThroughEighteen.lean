import ThroughSixteen
import Compact17
import Compact18

namespace AllDiagrams.Compact

open RowMotion

theorem no_collision_through_eighteen {D E : YoungDiagram}
    (hd : D.card ≤ 18) (hb : leeBag D = leeBag E) : D = E ∨ D = E.transpose := by
  have hEq : D.card = E.card := area_invariant D E hb
  by_cases h16 : D.card ≤ 16
  · exact no_collision h16 (hEq ▸ h16) hb
  · have h : D.card = 17 ∨ D.card = 18 := by omega
    rcases h with h17 | h18
    · exact Compact17.no_collision h17 (hEq.symm.trans h17) hb
    · exact Compact18.no_collision h18 (hEq.symm.trans h18) hb

end AllDiagrams.Compact

#print axioms AllDiagrams.Compact.no_collision_through_eighteen
