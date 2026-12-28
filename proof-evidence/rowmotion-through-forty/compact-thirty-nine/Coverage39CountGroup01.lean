import CountCoverage
import Coverage39Table

namespace AllDiagrams.NumericCompact39

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def countBlock01 : List Bucket := chunk06 ++ chunk07 ++ chunk08 ++ chunk09 ++ chunk10 ++ chunk11

theorem countBlock01_valid : countBlock01.all (fun g => decide g.2.Nodup && g.2.all (fun w => decide (validNarrowRow 39 w))) = true := by
  decide +kernel

theorem countBlock01_size : (countBlock01.flatMap Prod.snd).length = 2356 := by
  decide +kernel

end AllDiagrams.NumericCompact39
