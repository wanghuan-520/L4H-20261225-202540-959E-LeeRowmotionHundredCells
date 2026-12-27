import Coverage26Width01
import Coverage26Width02
import Coverage26Width03
import Coverage26Width04
import Coverage26Width05
import Coverage26Width06
import Coverage26Width07
import Coverage26Width08
import Coverage26Width09
import Coverage26Width10
import Coverage26Width11
import Coverage26Width12
import Coverage26Width13

namespace AllDiagrams.NumericCompact26

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

private theorem cover : ∀ w ∈ narrowRows 26, ∃ g ∈ table, w ∈ g.2 := by
  apply narrowCovers_from_heads
  intro k hk
  have allowed : k ∈ [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] := by
    have check : ((narrowRows 26).map (fun w => w.headD 0)).all
        (fun v => decide (v ∈ [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13])) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp check k hk)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at allowed
  rcases allowed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact width1
  · exact width2
  · exact width3
  · exact width4
  · exact width5
  · exact width6
  · exact width7
  · exact width8
  · exact width9
  · exact width10
  · exact width11
  · exact width12
  · exact width13

private theorem sorted : (table.map Prod.fst).IsChain (· < ·) := by decide +kernel

private theorem ok : table.all (fun g => mixedCheck g || distinguishes numericPairs g) = true := by
  simp only [table, List.all_append, chunk00_checks, chunk01_checks, chunk02_checks, chunk03_checks, chunk04_checks, chunk05_checks, chunk06_checks, chunk07_checks, chunk08_checks, chunk09_checks, chunk10_checks, chunk11_checks, chunk12_checks, chunk13_checks, chunk14_checks, chunk15_checks, chunk16_checks, chunk17_checks, chunk18_checks, Bool.true_and]

private theorem histograms : table.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [table, List.all_append, chunk00_keys, chunk01_keys, chunk02_keys, chunk03_keys, chunk04_keys, chunk05_keys, chunk06_keys, chunk07_keys, chunk08_keys, chunk09_keys, chunk10_keys, chunk11_keys, chunk12_keys, chunk13_keys, chunk14_keys, chunk15_keys, chunk16_keys, chunk17_keys, chunk18_keys, Bool.true_and]

theorem no_collision {D E : YoungDiagram} (hd : D.card = 26) (he : E.card = 26)
    (hb : leeBag D = leeBag E) : D = E ∨ D = E.transpose :=
  compare_at_area 26 (fun D E => exact_bucket_numeric_pairs_sound 26 table
    cover (keys_sorted sorted)
    (fun g hg w hw => (numericShortKey_eq w).symm.trans
      (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp histograms g hg) w hw)))
    (fun g hg => List.all_eq_true.mp ok g hg) (D := D) (E := E)) hd he hb

#print axioms no_collision

end AllDiagrams.NumericCompact26
