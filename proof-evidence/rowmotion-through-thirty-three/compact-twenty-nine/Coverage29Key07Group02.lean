import Coverage29Table

namespace AllDiagrams.NumericCompact29

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

theorem key117 :
    (withKey coverageKey 117 (table.flatMap Prod.snd)).mergeSort =
      (withKey coverageKey 117 (narrowRows 29)).mergeSort := by
  rw [List.mergeSort_eq_insertionSort, List.mergeSort_eq_insertionSort]
  decide +kernel

theorem key118 :
    (withKey coverageKey 118 (table.flatMap Prod.snd)).mergeSort =
      (withKey coverageKey 118 (narrowRows 29)).mergeSort := by
  rw [List.mergeSort_eq_insertionSort, List.mergeSort_eq_insertionSort]
  decide +kernel

end AllDiagrams.NumericCompact29
