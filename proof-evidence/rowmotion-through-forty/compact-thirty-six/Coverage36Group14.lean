import Coverage36Heads

namespace AllDiagrams.NumericCompact36

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

theorem group14 :
    kernelMerge (withKey coverageKey 14 (table.flatMap Prod.snd)) =
      kernelMerge (withKey coverageKey 14 (headRowsIn 36 (coverageHeads 14))) := by
  decide +kernel

end AllDiagrams.NumericCompact36
