import Coverage36Heads

namespace AllDiagrams.NumericCompact36

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

theorem group4 :
    kernelMerge (withKey coverageKey 4 (table.flatMap Prod.snd)) =
      kernelMerge (withKey coverageKey 4 (headRowsIn 36 (coverageHeads 4))) := by
  decide +kernel

end AllDiagrams.NumericCompact36
