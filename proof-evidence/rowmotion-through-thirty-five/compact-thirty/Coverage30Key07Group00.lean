import Coverage30Table

namespace AllDiagrams.NumericCompact30

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

theorem key113 :
    (withKey coverageKey 113 (table.flatMap Prod.snd)).mergeSort =
      (withKey coverageKey 113 (narrowRows 30)).mergeSort := by
  rw [List.mergeSort_eq_insertionSort, List.mergeSort_eq_insertionSort]
  decide +kernel

theorem key114 :
    (withKey coverageKey 114 (table.flatMap Prod.snd)).mergeSort =
      (withKey coverageKey 114 (narrowRows 30)).mergeSort := by
  rw [List.mergeSort_eq_insertionSort, List.mergeSort_eq_insertionSort]
  decide +kernel

end AllDiagrams.NumericCompact30
