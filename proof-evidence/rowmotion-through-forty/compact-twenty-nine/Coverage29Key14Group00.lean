import Coverage29Table

namespace AllDiagrams.NumericCompact29

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

theorem key224 :
    (withKey coverageKey 224 (table.flatMap Prod.snd)).mergeSort =
      (withKey coverageKey 224 (narrowRows 29)).mergeSort := by
  rw [List.mergeSort_eq_insertionSort, List.mergeSort_eq_insertionSort]
  decide +kernel

end AllDiagrams.NumericCompact29
