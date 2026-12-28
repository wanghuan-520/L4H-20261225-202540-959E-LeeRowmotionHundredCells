import Coverage34Table

namespace AllDiagrams.NumericCompact34

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

theorem group1 :
    kernelMerge (withKey coverageKey 1 (table.flatMap Prod.snd)) =
      kernelMerge (withKey coverageKey 1 (narrowRows 34)) := by
  decide +kernel

end AllDiagrams.NumericCompact34
