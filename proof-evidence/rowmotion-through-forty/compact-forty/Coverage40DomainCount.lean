import NarrowCount

namespace AllDiagrams.NumericCompact40

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

theorem direct_domain_count : narrowCount 40 = 19642 := by
  decide +kernel

end AllDiagrams.NumericCompact40
