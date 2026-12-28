import Coverage33Table

namespace AllDiagrams.NumericCompact33

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

theorem group1 :
    kernelMerge (withKey coverageKey 1 (table.flatMap Prod.snd)) =
      kernelMerge (withKey coverageKey 1 (narrowRows 33)) := by
  decide +kernel

end AllDiagrams.NumericCompact33
