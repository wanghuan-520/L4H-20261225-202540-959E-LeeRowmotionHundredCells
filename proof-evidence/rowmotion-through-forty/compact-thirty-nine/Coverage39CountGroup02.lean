import CountCoverage
import Coverage39Table

namespace AllDiagrams.NumericCompact39

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def countBlock02 : List Bucket := chunk12 ++ chunk13 ++ chunk14 ++ chunk15 ++ chunk16 ++ chunk17

theorem countBlock02_valid : countBlock02.all (fun g => decide g.2.Nodup && g.2.all (fun w => decide (validNarrowRow 39 w))) = true := by
  decide +kernel

theorem countBlock02_size : (countBlock02.flatMap Prod.snd).length = 2387 := by
  decide +kernel

end AllDiagrams.NumericCompact39
