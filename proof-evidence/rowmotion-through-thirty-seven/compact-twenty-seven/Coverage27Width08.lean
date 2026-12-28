import Coverage27Table

namespace AllDiagrams.NumericCompact27

set_option maxRecDepth 10000

theorem width8 :
    (withHead 8 (table.flatMap Prod.snd)).mergeSort =
      (withHead 8 (narrowRows 27)).mergeSort := by
  rw [List.mergeSort_eq_insertionSort, List.mergeSort_eq_insertionSort]
  decide +kernel

end AllDiagrams.NumericCompact27
