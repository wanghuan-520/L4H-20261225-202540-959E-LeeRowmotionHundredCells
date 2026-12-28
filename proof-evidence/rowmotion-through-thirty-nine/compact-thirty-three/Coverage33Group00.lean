import Coverage33Table

namespace AllDiagrams.NumericCompact33

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

theorem group0 :
    kernelMerge (withKey coverageKey 0 (table.flatMap Prod.snd)) =
      kernelMerge (withKey coverageKey 0 (narrowRows 33)) := by
  decide +kernel

end AllDiagrams.NumericCompact33
