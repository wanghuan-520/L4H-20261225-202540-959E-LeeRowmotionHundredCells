import CountCoverage
import Coverage40Table

namespace AllDiagrams.NumericCompact40

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def countBlock08 : List Bucket := chunk48

theorem countBlock08_valid : countBlock08.all (fun g => decide g.2.Nodup && g.2.all (fun w => decide (validNarrowRow 40 w))) = true := by
  decide +kernel

theorem countBlock08_size : (countBlock08.flatMap Prod.snd).length = 289 := by
  decide +kernel

end AllDiagrams.NumericCompact40
