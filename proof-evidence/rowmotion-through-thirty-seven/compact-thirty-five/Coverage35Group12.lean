import Coverage35Heads

namespace AllDiagrams.NumericCompact35

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

theorem group12 :
    kernelMerge (withKey coverageKey 12 (table.flatMap Prod.snd)) =
      kernelMerge (withKey coverageKey 12 (headRowsIn 35 (coverageHeads 12))) := by
  decide +kernel

end AllDiagrams.NumericCompact35
