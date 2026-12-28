import CountCoverage
import Coverage39Table

namespace AllDiagrams.NumericCompact39

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def countBlock03 : List Bucket := chunk18 ++ chunk19 ++ chunk20 ++ chunk21 ++ chunk22 ++ chunk23

theorem countBlock03_valid : countBlock03.all (fun g => decide g.2.Nodup && g.2.all (fun w => decide (validNarrowRow 39 w))) = true := by
  decide +kernel

theorem countBlock03_size : (countBlock03.flatMap Prod.snd).length = 2440 := by
  decide +kernel

end AllDiagrams.NumericCompact39
