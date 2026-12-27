import Coverage27Table

namespace AllDiagrams.NumericCompact27

set_option maxRecDepth 10000

theorem width3 :
    (withHead 3 (table.flatMap Prod.snd)).mergeSort =
      (withHead 3 (narrowRows 27)).mergeSort := by
  rw [List.mergeSort_eq_insertionSort, List.mergeSort_eq_insertionSort]
  decide +kernel

end AllDiagrams.NumericCompact27
