import Coverage34Heads

namespace AllDiagrams.NumericCompact34

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

theorem group8 :
    kernelMerge (withKey coverageKey 8 (table.flatMap Prod.snd)) =
      kernelMerge (withKey coverageKey 8 (headRowsIn 34 (coverageHeads 8))) := by
  decide +kernel

end AllDiagrams.NumericCompact34
