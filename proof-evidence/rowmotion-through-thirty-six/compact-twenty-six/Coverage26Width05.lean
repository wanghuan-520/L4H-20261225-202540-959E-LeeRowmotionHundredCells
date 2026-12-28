import Coverage26Table

namespace AllDiagrams.NumericCompact26

set_option maxRecDepth 10000

theorem width5 :
    (withHead 5 (table.flatMap Prod.snd)).mergeSort =
      (withHead 5 (narrowRows 26)).mergeSort := by
  rw [List.mergeSort_eq_insertionSort, List.mergeSort_eq_insertionSort]
  decide +kernel

end AllDiagrams.NumericCompact26
