import Coverage36Heads

namespace AllDiagrams.NumericCompact36

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

theorem group16 :
    kernelMerge (withKey coverageKey 16 (table.flatMap Prod.snd)) =
      kernelMerge (withKey coverageKey 16 (headRowsIn 36 (coverageHeads 16))) := by
  decide +kernel

end AllDiagrams.NumericCompact36
