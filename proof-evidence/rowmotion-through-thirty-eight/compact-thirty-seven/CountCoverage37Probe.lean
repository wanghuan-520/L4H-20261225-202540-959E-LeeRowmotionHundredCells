import NarrowCount
import Coverage37Table

namespace AllDiagrams.NumericCompact37

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

theorem direct_domain_count : narrowCount 37 = 11412 := by
  decide +kernel

theorem chunk00_valid_probe : chunk00.all
    (fun g => decide g.2.Nodup && g.2.all (fun w => decide (validNarrowRow 37 w))) = true := by
  decide +kernel

end AllDiagrams.NumericCompact37
