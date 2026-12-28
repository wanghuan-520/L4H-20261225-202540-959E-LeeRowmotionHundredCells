import Coverage30Table

namespace AllDiagrams.NumericCompact30

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

theorem key129 :
    (withKey coverageKey 129 (table.flatMap Prod.snd)).mergeSort =
      (withKey coverageKey 129 (narrowRows 30)).mergeSort := by
  rw [List.mergeSort_eq_insertionSort, List.mergeSort_eq_insertionSort]
  decide +kernel

theorem key130 :
    (withKey coverageKey 130 (table.flatMap Prod.snd)).mergeSort =
      (withKey coverageKey 130 (narrowRows 30)).mergeSort := by
  rw [List.mergeSort_eq_insertionSort, List.mergeSort_eq_insertionSort]
  decide +kernel

end AllDiagrams.NumericCompact30
