import Coverage32Table

namespace AllDiagrams.NumericCompact32

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

theorem width11 :
    kernelMerge (withKey (fun w => w.headD 0) 11 (table.flatMap Prod.snd)) =
      kernelMerge (withKey (fun w => w.headD 0) 11 (narrowRows 32)) := by
  decide +kernel

end AllDiagrams.NumericCompact32
