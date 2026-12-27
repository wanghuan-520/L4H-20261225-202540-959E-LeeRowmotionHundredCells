import Coverage27Table

namespace AllDiagrams.NumericCompact27

set_option maxRecDepth 10000

theorem width2 :
    (withHead 2 (table.flatMap Prod.snd)).mergeSort =
      (withHead 2 (narrowRows 27)).mergeSort := by
  rw [List.mergeSort_eq_insertionSort, List.mergeSort_eq_insertionSort]
  decide +kernel

end AllDiagrams.NumericCompact27
