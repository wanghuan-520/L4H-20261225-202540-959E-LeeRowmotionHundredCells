import Coverage29Table

namespace AllDiagrams.NumericCompact29

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

theorem key16 :
    (withKey coverageKey 16 (table.flatMap Prod.snd)).mergeSort =
      (withKey coverageKey 16 (narrowRows 29)).mergeSort := by
  rw [List.mergeSort_eq_insertionSort, List.mergeSort_eq_insertionSort]
  decide +kernel

end AllDiagrams.NumericCompact29
