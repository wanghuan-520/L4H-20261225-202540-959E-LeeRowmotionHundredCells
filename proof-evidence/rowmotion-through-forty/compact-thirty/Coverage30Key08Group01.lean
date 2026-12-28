import Coverage30Table

namespace AllDiagrams.NumericCompact30

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

theorem key131 :
    (withKey coverageKey 131 (table.flatMap Prod.snd)).mergeSort =
      (withKey coverageKey 131 (narrowRows 30)).mergeSort := by
  rw [List.mergeSort_eq_insertionSort, List.mergeSort_eq_insertionSort]
  decide +kernel

theorem key132 :
    (withKey coverageKey 132 (table.flatMap Prod.snd)).mergeSort =
      (withKey coverageKey 132 (narrowRows 30)).mergeSort := by
  rw [List.mergeSort_eq_insertionSort, List.mergeSort_eq_insertionSort]
  decide +kernel

end AllDiagrams.NumericCompact30
