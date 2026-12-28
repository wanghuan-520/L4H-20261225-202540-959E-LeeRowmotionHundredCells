import Coverage31Table

namespace AllDiagrams.NumericCompact31

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

theorem width16 :
    kernelMerge (withKey (fun w => w.headD 0) 16 (table.flatMap Prod.snd)) =
      kernelMerge (withKey (fun w => w.headD 0) 16 (narrowRows 31)) := by
  decide +kernel

end AllDiagrams.NumericCompact31
