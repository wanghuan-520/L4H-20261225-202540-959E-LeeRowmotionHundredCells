import CountCoverage
import Coverage40Table

namespace AllDiagrams.NumericCompact40

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def countBlock04 : List Bucket := chunk24 ++ chunk25 ++ chunk26 ++ chunk27 ++ chunk28 ++ chunk29

theorem countBlock04_valid : countBlock04.all (fun g => decide g.2.Nodup && g.2.all (fun w => decide (validNarrowRow 40 w))) = true := by
  decide +kernel

theorem countBlock04_size : (countBlock04.flatMap Prod.snd).length = 2425 := by
  decide +kernel

end AllDiagrams.NumericCompact40
