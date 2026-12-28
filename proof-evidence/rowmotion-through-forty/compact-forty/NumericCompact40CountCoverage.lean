import Coverage40CountGroup00
import Coverage40CountGroup01
import Coverage40CountGroup02
import Coverage40CountGroup03
import Coverage40CountGroup04
import Coverage40CountGroup05
import Coverage40CountGroup06
import Coverage40CountGroup07
import Coverage40CountGroup08
import Coverage40DomainCount

namespace AllDiagrams.NumericCompact40

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

private theorem sorted : (table.map Prod.fst).IsChain (· < ·) := by decide +kernel

private theorem ok : table.all (fun g => mixedCheck g || distinguishes numericPairs g) = true := by
  simp only [table, List.all_append, Bool.true_and, chunk00_checks, chunk01_checks, chunk02_checks, chunk03_checks, chunk04_checks, chunk05_checks, chunk06_checks, chunk07_checks, chunk08_checks, chunk09_checks, chunk10_checks, chunk11_checks, chunk12_checks, chunk13_checks, chunk14_checks, chunk15_checks, chunk16_checks, chunk17_checks, chunk18_checks, chunk19_checks, chunk20_checks, chunk21_checks, chunk22_checks, chunk23_checks, chunk24_checks, chunk25_checks, chunk26_checks, chunk27_checks, chunk28_checks, chunk29_checks, chunk30_checks, chunk31_checks, chunk32_checks, chunk33_checks, chunk34_checks, chunk35_checks, chunk36_checks, chunk37_checks, chunk38_checks, chunk39_checks, chunk40_checks, chunk41_checks, chunk42_checks, chunk43_checks, chunk44_checks, chunk45_checks, chunk46_checks, chunk47_checks, chunk48_checks]

private theorem histograms : table.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [table, List.all_append, Bool.true_and, chunk00_keys, chunk01_keys, chunk02_keys, chunk03_keys, chunk04_keys, chunk05_keys, chunk06_keys, chunk07_keys, chunk08_keys, chunk09_keys, chunk10_keys, chunk11_keys, chunk12_keys, chunk13_keys, chunk14_keys, chunk15_keys, chunk16_keys, chunk17_keys, chunk18_keys, chunk19_keys, chunk20_keys, chunk21_keys, chunk22_keys, chunk23_keys, chunk24_keys, chunk25_keys, chunk26_keys, chunk27_keys, chunk28_keys, chunk29_keys, chunk30_keys, chunk31_keys, chunk32_keys, chunk33_keys, chunk34_keys, chunk35_keys, chunk36_keys, chunk37_keys, chunk38_keys, chunk39_keys, chunk40_keys, chunk41_keys, chunk42_keys, chunk43_keys, chunk44_keys, chunk45_keys, chunk46_keys, chunk47_keys, chunk48_keys]

private theorem reblock : table = countBlock00 ++ countBlock01 ++ countBlock02 ++ countBlock03 ++ countBlock04 ++ countBlock05 ++ countBlock06 ++ countBlock07 ++ countBlock08 := by
  simp only [table, countBlock00, countBlock01, countBlock02, countBlock03, countBlock04, countBlock05, countBlock06, countBlock07, countBlock08, List.append_assoc]

private theorem validTable : table.all (fun g => decide g.2.Nodup && g.2.all (fun w => decide (validNarrowRow 40 w))) = true := by
  rw [reblock]
  simp only [List.all_append, Bool.true_and, countBlock00_valid, countBlock01_valid, countBlock02_valid, countBlock03_valid, countBlock04_valid, countBlock05_valid, countBlock06_valid, countBlock07_valid, countBlock08_valid]

private theorem histogramFacts (g : Bucket) (hg : g ∈ table) (w : List Nat) (hw : w ∈ g.2) :
    shortKey w = g.1 :=
  (numericShortKey_eq w).symm.trans
    (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp histograms g hg) w hw))

private theorem cover : ∀ w ∈ narrowRows 40, ∃ g ∈ table, w ∈ g.2 := by
  refine narrowRows_count_cover 40 table ?valid (keys_sorted sorted) ?local_unique histogramFacts ?size
  · intro g hg w hw
    exact of_decide_eq_true (List.all_eq_true.mp
      (Bool.and_eq_true_iff.mp (List.all_eq_true.mp validTable g hg)).2 w hw)
  · intro g hg
    exact of_decide_eq_true
      (Bool.and_eq_true_iff.mp (List.all_eq_true.mp validTable g hg)).1
  · rw [← narrowCount_eq, direct_domain_count, reblock]
    simpa only [List.flatMap_append, List.length_append, countBlock00_size, countBlock01_size, countBlock02_size, countBlock03_size, countBlock04_size, countBlock05_size, countBlock06_size, countBlock07_size, countBlock08_size] using
      (show (19642 : Nat) ≤ 19642 from le_rfl)

theorem no_collision {D E : YoungDiagram} (hd : D.card = 40) (he : E.card = 40)
    (hb : leeBag D = leeBag E) : D = E ∨ D = E.transpose :=
  compare_at_area 40 (fun D E => exact_bucket_numeric_pairs_sound 40 table
    cover (keys_sorted sorted)
    (fun g hg w hw => (numericShortKey_eq w).symm.trans
      (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp histograms g hg) w hw)))
    (fun g hg => List.all_eq_true.mp ok g hg) (D := D) (E := E)) hd he hb

#print axioms no_collision

#print axioms no_collision

end AllDiagrams.NumericCompact40
