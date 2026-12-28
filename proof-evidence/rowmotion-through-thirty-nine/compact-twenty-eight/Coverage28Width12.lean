import Coverage28Table

namespace AllDiagrams.NumericCompact28

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

theorem width12 :
    (withHead 12 (table.flatMap Prod.snd)).mergeSort =
      (withHead 12 (narrowRows 28)).mergeSort := by
  rw [List.mergeSort_eq_insertionSort, List.mergeSort_eq_insertionSort]
  decide +kernel

end AllDiagrams.NumericCompact28
