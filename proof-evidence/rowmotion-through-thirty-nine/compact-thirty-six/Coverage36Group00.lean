import Coverage36Heads

namespace AllDiagrams.NumericCompact36

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

theorem group0 :
    kernelMerge (withKey coverageKey 0 (table.flatMap Prod.snd)) =
      kernelMerge (withKey coverageKey 0 (headRowsIn 36 (coverageHeads 0))) := by
  decide +kernel

end AllDiagrams.NumericCompact36
