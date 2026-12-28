import NarrowCount

namespace AllDiagrams.NumericCompact38

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

theorem direct_domain_count : narrowCount 38 = 13702 := by
  decide +kernel

end AllDiagrams.NumericCompact38
