import Coverage33FastKey

namespace AllDiagrams.NumericCompact33

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

theorem group7 :
    kernelMerge (withKey coverageKey 7 (table.flatMap Prod.snd)) =
      kernelMerge (withKey coverageKey 7 (narrowRows 33)) := by
  rw [← coverageKeyFast_eq]
  decide +kernel

end AllDiagrams.NumericCompact33
