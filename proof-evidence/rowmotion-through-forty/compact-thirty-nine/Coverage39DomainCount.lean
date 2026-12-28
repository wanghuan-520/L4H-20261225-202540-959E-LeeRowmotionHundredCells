import NarrowCount

namespace AllDiagrams.NumericCompact39

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

theorem direct_domain_count : narrowCount 39 = 16423 := by
  decide +kernel

end AllDiagrams.NumericCompact39
