import Compact15
import Compact16
import Augmented14

namespace AllDiagrams.Compact

open RowMotion

theorem extend_to_sixteen
    (check : ∀ n, (n = 15 ∨ n = 16) → ∀ D E : YoungDiagram, D.card = n → E.card = n →
      leeBag D = leeBag E → D = E ∨ D = E.transpose)
    {D E : YoungDiagram} (hd : D.card ≤ 16) (_he : E.card ≤ 16)
    (hb : leeBag D = leeBag E) : D = E ∨ D = E.transpose := by
  have hEq : D.card = E.card := area_invariant D E hb
  by_cases h14 : D.card ≤ 14
  · exact Augmented14.no_collision h14 (hEq ▸ h14) hb
  · exact check D.card (by omega) D E rfl hEq.symm hb

theorem no_collision {D E : YoungDiagram} (hd : D.card ≤ 16) (_he : E.card ≤ 16)
    (hb : leeBag D = leeBag E) : D = E ∨ D = E.transpose := by
  refine extend_to_sixteen ?_ hd _he hb
  intro n hn A B hA hB h
  rcases hn with rfl | rfl
  · exact Compact15.no_collision hA hB h
  · exact Compact16.no_collision hA hB h

end AllDiagrams.Compact

#print axioms AllDiagrams.Compact.no_collision
