import CountCoverage
import Coverage40Table

namespace AllDiagrams.NumericCompact40

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def countBlock07 : List Bucket := chunk42 ++ chunk43 ++ chunk44 ++ chunk45 ++ chunk46 ++ chunk47

theorem countBlock07_valid : countBlock07.all (fun g => decide g.2.Nodup && g.2.all (fun w => decide (validNarrowRow 40 w))) = true := by
  decide +kernel

theorem countBlock07_size : (countBlock07.flatMap Prod.snd).length = 2529 := by
  decide +kernel

end AllDiagrams.NumericCompact40
