import CountCoverage
import Coverage40Table

namespace AllDiagrams.NumericCompact40

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def countBlock05 : List Bucket := chunk30 ++ chunk31 ++ chunk32 ++ chunk33 ++ chunk34 ++ chunk35

theorem countBlock05_valid : countBlock05.all (fun g => decide g.2.Nodup && g.2.all (fun w => decide (validNarrowRow 40 w))) = true := by
  decide +kernel

theorem countBlock05_size : (countBlock05.flatMap Prod.snd).length = 2434 := by
  decide +kernel

end AllDiagrams.NumericCompact40
