import Coverage39CountGroup00
import Coverage39CountGroup01
import Coverage39CountGroup02
import Coverage39CountGroup03
import Coverage39CountGroup04
import Coverage39CountGroup05
import Coverage39CountGroup06
import Coverage39DomainCount

namespace AllDiagrams.NumericCompact39

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

private theorem sorted : (table.map Prod.fst).IsChain (· < ·) := by decide +kernel

private theorem ok : table.all (fun g => mixedCheck g || distinguishes numericPairs g) = true := by
  simp only [table, List.all_append, Bool.true_and, chunk00_checks, chunk01_checks, chunk02_checks, chunk03_checks, chunk04_checks, chunk05_checks, chunk06_checks, chunk07_checks, chunk08_checks, chunk09_checks, chunk10_checks, chunk11_checks, chunk12_checks, chunk13_checks, chunk14_checks, chunk15_checks, chunk16_checks, chunk17_checks, chunk18_checks, chunk19_checks, chunk20_checks, chunk21_checks, chunk22_checks, chunk23_checks, chunk24_checks, chunk25_checks, chunk26_checks, chunk27_checks, chunk28_checks, chunk29_checks, chunk30_checks, chunk31_checks, chunk32_checks, chunk33_checks, chunk34_checks, chunk35_checks, chunk36_checks, chunk37_checks, chunk38_checks, chunk39_checks, chunk40_checks]

private theorem histograms : table.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [table, List.all_append, Bool.true_and, chunk00_keys, chunk01_keys, chunk02_keys, chunk03_keys, chunk04_keys, chunk05_keys, chunk06_keys, chunk07_keys, chunk08_keys, chunk09_keys, chunk10_keys, chunk11_keys, chunk12_keys, chunk13_keys, chunk14_keys, chunk15_keys, chunk16_keys, chunk17_keys, chunk18_keys, chunk19_keys, chunk20_keys, chunk21_keys, chunk22_keys, chunk23_keys, chunk24_keys, chunk25_keys, chunk26_keys, chunk27_keys, chunk28_keys, chunk29_keys, chunk30_keys, chunk31_keys, chunk32_keys, chunk33_keys, chunk34_keys, chunk35_keys, chunk36_keys, chunk37_keys, chunk38_keys, chunk39_keys, chunk40_keys]

private theorem reblock : table = countBlock00 ++ countBlock01 ++ countBlock02 ++ countBlock03 ++ countBlock04 ++ countBlock05 ++ countBlock06 := by
  simp only [table, countBlock00, countBlock01, countBlock02, countBlock03, countBlock04, countBlock05, countBlock06, List.append_assoc]

private theorem validTable : table.all (fun g => decide g.2.Nodup && g.2.all (fun w => decide (validNarrowRow 39 w))) = true := by
  rw [reblock]
  simp only [List.all_append, Bool.true_and, countBlock00_valid, countBlock01_valid, countBlock02_valid, countBlock03_valid, countBlock04_valid, countBlock05_valid, countBlock06_valid]

private theorem histogramFacts (g : Bucket) (hg : g ∈ table) (w : List Nat) (hw : w ∈ g.2) :
    shortKey w = g.1 :=
  (numericShortKey_eq w).symm.trans
    (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp histograms g hg) w hw))

private theorem cover : ∀ w ∈ narrowRows 39, ∃ g ∈ table, w ∈ g.2 := by
  refine narrowRows_count_cover 39 table ?valid (keys_sorted sorted) ?local_unique histogramFacts ?size
  · intro g hg w hw
    exact of_decide_eq_true (List.all_eq_true.mp
      (Bool.and_eq_true_iff.mp (List.all_eq_true.mp validTable g hg)).2 w hw)
  · intro g hg
    exact of_decide_eq_true
      (Bool.and_eq_true_iff.mp (List.all_eq_true.mp validTable g hg)).1
  · rw [← narrowCount_eq, direct_domain_count, reblock]
    simpa only [List.flatMap_append, List.length_append, countBlock00_size, countBlock01_size, countBlock02_size, countBlock03_size, countBlock04_size, countBlock05_size, countBlock06_size] using
      (show (16423 : Nat) ≤ 16423 from le_rfl)

theorem no_collision {D E : YoungDiagram} (hd : D.card = 39) (he : E.card = 39)
    (hb : leeBag D = leeBag E) : D = E ∨ D = E.transpose :=
  compare_at_area 39 (fun D E => exact_bucket_numeric_pairs_sound 39 table
    cover (keys_sorted sorted)
    (fun g hg w hw => (numericShortKey_eq w).symm.trans
      (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp histograms g hg) w hw)))
    (fun g hg => List.all_eq_true.mp ok g hg) (D := D) (E := E)) hd he hb

#print axioms no_collision

#print axioms no_collision

end AllDiagrams.NumericCompact39
