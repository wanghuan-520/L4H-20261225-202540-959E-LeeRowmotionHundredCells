import Coverage30Table

namespace AllDiagrams.NumericCompact30

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

theorem key135 :
    (withKey coverageKey 135 (table.flatMap Prod.snd)).mergeSort =
      (withKey coverageKey 135 (narrowRows 30)).mergeSort := by
  rw [List.mergeSort_eq_insertionSort, List.mergeSort_eq_insertionSort]
  decide +kernel

theorem key136 :
    (withKey coverageKey 136 (table.flatMap Prod.snd)).mergeSort =
      (withKey coverageKey 136 (narrowRows 30)).mergeSort := by
  rw [List.mergeSort_eq_insertionSort, List.mergeSort_eq_insertionSort]
  decide +kernel

end AllDiagrams.NumericCompact30
