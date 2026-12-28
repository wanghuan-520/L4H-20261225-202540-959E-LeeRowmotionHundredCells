import Coverage30Table

namespace AllDiagrams.NumericCompact30

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

theorem key144 :
    (withKey coverageKey 144 (table.flatMap Prod.snd)).mergeSort =
      (withKey coverageKey 144 (narrowRows 30)).mergeSort := by
  rw [List.mergeSort_eq_insertionSort, List.mergeSort_eq_insertionSort]
  decide +kernel

end AllDiagrams.NumericCompact30
