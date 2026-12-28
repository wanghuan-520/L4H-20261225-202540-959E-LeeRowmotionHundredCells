import Coverage36Group00
import Coverage36Group01
import Coverage36Group02
import Coverage36Group03
import Coverage36Group04
import Coverage36Group05
import Coverage36Group06
import Coverage36Group07
import Coverage36Group08
import Coverage36Group09
import Coverage36Group10
import Coverage36Group11
import Coverage36Group12
import Coverage36Group13
import Coverage36Group14
import Coverage36Group15
import Coverage36Group16

namespace AllDiagrams.NumericCompact36

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

private theorem cover : ∀ w ∈ narrowRows 36, ∃ g ∈ table, w ∈ g.2 := by
  apply narrowCovers_from_fastHeadGroups (by decide) coverageKey coverageHeads
    (fun w hw => (coverageHeads_complete w hw).2)
  intro k hk
  have allowed : k ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] := by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hk
    exact (coverageHeads_complete w hw).1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at allowed
  rcases allowed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact group0
  · exact group1
  · exact group2
  · exact group3
  · exact group4
  · exact group5
  · exact group6
  · exact group7
  · exact group8
  · exact group9
  · exact group10
  · exact group11
  · exact group12
  · exact group13
  · exact group14
  · exact group15
  · exact group16

private theorem sorted : (table.map Prod.fst).IsChain (· < ·) := by decide +kernel

private theorem ok : table.all (fun g => mixedCheck g || distinguishes numericPairs g) = true := by
  simp only [table, List.all_append, chunk00_checks, chunk01_checks, chunk02_checks, chunk03_checks, chunk04_checks, chunk05_checks, chunk06_checks, chunk07_checks, chunk08_checks, chunk09_checks, chunk10_checks, chunk11_checks, chunk12_checks, chunk13_checks, chunk14_checks, chunk15_checks, chunk16_checks, chunk17_checks, chunk18_checks, chunk19_checks, chunk20_checks, chunk21_checks, chunk22_checks, chunk23_checks, chunk24_checks, chunk25_checks, chunk26_checks, chunk27_checks, chunk28_checks, chunk29_checks, chunk30_checks, chunk31_checks, chunk32_checks, chunk33_checks, chunk34_checks, chunk35_checks, chunk36_checks, chunk37_checks, chunk38_checks, chunk39_checks, chunk40_checks, chunk41_checks, chunk42_checks, chunk43_checks, chunk44_checks, chunk45_checks, chunk46_checks, chunk47_checks, chunk48_checks, chunk49_checks, chunk50_checks, chunk51_checks, chunk52_checks, chunk53_checks, chunk54_checks, chunk55_checks, chunk56_checks, chunk57_checks, chunk58_checks, chunk59_checks, chunk60_checks, chunk61_checks, chunk62_checks, chunk63_checks, chunk64_checks, chunk65_checks, chunk66_checks, chunk67_checks, chunk68_checks, chunk69_checks, chunk70_checks, Bool.true_and]

private theorem histograms : table.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [table, List.all_append, chunk00_keys, chunk01_keys, chunk02_keys, chunk03_keys, chunk04_keys, chunk05_keys, chunk06_keys, chunk07_keys, chunk08_keys, chunk09_keys, chunk10_keys, chunk11_keys, chunk12_keys, chunk13_keys, chunk14_keys, chunk15_keys, chunk16_keys, chunk17_keys, chunk18_keys, chunk19_keys, chunk20_keys, chunk21_keys, chunk22_keys, chunk23_keys, chunk24_keys, chunk25_keys, chunk26_keys, chunk27_keys, chunk28_keys, chunk29_keys, chunk30_keys, chunk31_keys, chunk32_keys, chunk33_keys, chunk34_keys, chunk35_keys, chunk36_keys, chunk37_keys, chunk38_keys, chunk39_keys, chunk40_keys, chunk41_keys, chunk42_keys, chunk43_keys, chunk44_keys, chunk45_keys, chunk46_keys, chunk47_keys, chunk48_keys, chunk49_keys, chunk50_keys, chunk51_keys, chunk52_keys, chunk53_keys, chunk54_keys, chunk55_keys, chunk56_keys, chunk57_keys, chunk58_keys, chunk59_keys, chunk60_keys, chunk61_keys, chunk62_keys, chunk63_keys, chunk64_keys, chunk65_keys, chunk66_keys, chunk67_keys, chunk68_keys, chunk69_keys, chunk70_keys, Bool.true_and]

theorem no_collision {D E : YoungDiagram} (hd : D.card = 36) (he : E.card = 36)
    (hb : leeBag D = leeBag E) : D = E ∨ D = E.transpose :=
  compare_at_area 36 (fun D E => exact_bucket_numeric_pairs_sound 36 table
    cover (keys_sorted sorted)
    (fun g hg w hw => (numericShortKey_eq w).symm.trans
      (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp histograms g hg) w hw)))
    (fun g hg => List.all_eq_true.mp ok g hg) (D := D) (E := E)) hd he hb

#print axioms no_collision

end AllDiagrams.NumericCompact36
