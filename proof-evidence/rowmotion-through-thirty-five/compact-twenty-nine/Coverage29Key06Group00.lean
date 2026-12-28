import Coverage29Table

namespace AllDiagrams.NumericCompact29

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

theorem key97 :
    (withKey coverageKey 97 (table.flatMap Prod.snd)).mergeSort =
      (withKey coverageKey 97 (narrowRows 29)).mergeSort := by
  rw [List.mergeSort_eq_insertionSort, List.mergeSort_eq_insertionSort]
  decide +kernel

theorem key98 :
    (withKey coverageKey 98 (table.flatMap Prod.snd)).mergeSort =
      (withKey coverageKey 98 (narrowRows 29)).mergeSort := by
  rw [List.mergeSort_eq_insertionSort, List.mergeSort_eq_insertionSort]
  decide +kernel

end AllDiagrams.NumericCompact29
