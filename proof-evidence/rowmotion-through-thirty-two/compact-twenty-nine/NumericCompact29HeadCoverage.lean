import Coverage29Key01Group00
import Coverage29Key02Group00
import Coverage29Key03Group00
import Coverage29Key04Group00
import Coverage29Key05Group00
import Coverage29Key06Group00
import Coverage29Key06Group01
import Coverage29Key06Group02
import Coverage29Key07Group00
import Coverage29Key07Group01
import Coverage29Key07Group02
import Coverage29Key07Group03
import Coverage29Key08Group00
import Coverage29Key09Group00
import Coverage29Key10Group00
import Coverage29Key11Group00
import Coverage29Key12Group00
import Coverage29Key13Group00
import Coverage29Key14Group00
import Coverage29Key15Group00

namespace AllDiagrams.NumericCompact29

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

private theorem cover : ∀ w ∈ narrowRows 29, ∃ g ∈ table, w ∈ g.2 := by
  apply narrowCovers_from_keys coverageKey
  intro k hk
  have allowed : k ∈ [16, 32, 48, 64, 80, 97, 98, 99, 100, 101, 102, 113, 114, 115, 116, 117, 118, 119, 128, 144, 160, 176, 192, 208, 224, 240] := by
    have check : ((narrowRows 29).map coverageKey).all
        (fun v => decide (v ∈ [16, 32, 48, 64, 80, 97, 98, 99, 100, 101, 102, 113, 114, 115, 116, 117, 118, 119, 128, 144, 160, 176, 192, 208, 224, 240])) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp check k hk)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at allowed
  rcases allowed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact key16
  · exact key32
  · exact key48
  · exact key64
  · exact key80
  · exact key97
  · exact key98
  · exact key99
  · exact key100
  · exact key101
  · exact key102
  · exact key113
  · exact key114
  · exact key115
  · exact key116
  · exact key117
  · exact key118
  · exact key119
  · exact key128
  · exact key144
  · exact key160
  · exact key176
  · exact key192
  · exact key208
  · exact key224
  · exact key240

private theorem sorted : (table.map Prod.fst).IsChain (· < ·) := by decide +kernel

private theorem ok : table.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnKey 10) g) = true := by
  simp only [table, List.all_append, chunk00_checks, chunk01_checks, chunk02_checks, chunk03_checks, chunk04_checks, chunk05_checks, chunk06_checks, chunk07_checks, chunk08_checks, chunk09_checks, chunk10_checks, chunk11_checks, chunk12_checks, chunk13_checks, chunk14_checks, chunk15_checks, chunk16_checks, chunk17_checks, chunk18_checks, chunk19_checks, chunk20_checks, chunk21_checks, chunk22_checks, chunk23_checks, chunk24_checks, chunk25_checks, chunk26_checks, chunk27_checks, chunk28_checks, chunk29_checks, chunk30_checks, chunk31_checks, chunk32_checks, chunk33_checks, chunk34_checks, chunk35_checks, Bool.true_and]

private theorem histograms : table.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [table, List.all_append, chunk00_keys, chunk01_keys, chunk02_keys, chunk03_keys, chunk04_keys, chunk05_keys, chunk06_keys, chunk07_keys, chunk08_keys, chunk09_keys, chunk10_keys, chunk11_keys, chunk12_keys, chunk13_keys, chunk14_keys, chunk15_keys, chunk16_keys, chunk17_keys, chunk18_keys, chunk19_keys, chunk20_keys, chunk21_keys, chunk22_keys, chunk23_keys, chunk24_keys, chunk25_keys, chunk26_keys, chunk27_keys, chunk28_keys, chunk29_keys, chunk30_keys, chunk31_keys, chunk32_keys, chunk33_keys, chunk34_keys, chunk35_keys, Bool.true_and]

theorem no_collision {D E : YoungDiagram} (hd : D.card = 29) (he : E.card = 29)
    (hb : leeBag D = leeBag E) : D = E ∨ D = E.transpose :=
  compare_at_area 29 (fun D E => exact_bucket_return_sound 29 10 table
    cover (keys_sorted sorted)
    (fun g hg w hw => (numericShortKey_eq w).symm.trans
      (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp histograms g hg) w hw)))
    (fun g hg => List.all_eq_true.mp ok g hg) (D := D) (E := E)) hd he hb

#print axioms no_collision

end AllDiagrams.NumericCompact29
