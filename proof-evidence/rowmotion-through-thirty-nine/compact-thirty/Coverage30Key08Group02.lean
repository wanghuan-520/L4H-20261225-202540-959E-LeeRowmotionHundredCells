import Coverage30Table

namespace AllDiagrams.NumericCompact30

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

theorem key133 :
    (withKey coverageKey 133 (table.flatMap Prod.snd)).mergeSort =
      (withKey coverageKey 133 (narrowRows 30)).mergeSort := by
  rw [List.mergeSort_eq_insertionSort, List.mergeSort_eq_insertionSort]
  decide +kernel

theorem key134 :
    (withKey coverageKey 134 (table.flatMap Prod.snd)).mergeSort =
      (withKey coverageKey 134 (narrowRows 30)).mergeSort := by
  rw [List.mergeSort_eq_insertionSort, List.mergeSort_eq_insertionSort]
  decide +kernel

end AllDiagrams.NumericCompact30
