import CountCoverage
import Coverage40Table

namespace AllDiagrams.NumericCompact40

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def countBlock06 : List Bucket := chunk36 ++ chunk37 ++ chunk38 ++ chunk39 ++ chunk40 ++ chunk41

theorem countBlock06_valid : countBlock06.all (fun g => decide g.2.Nodup && g.2.all (fun w => decide (validNarrowRow 40 w))) = true := by
  decide +kernel

theorem countBlock06_size : (countBlock06.flatMap Prod.snd).length = 2510 := by
  decide +kernel

end AllDiagrams.NumericCompact40
