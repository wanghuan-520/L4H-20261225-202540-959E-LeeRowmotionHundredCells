import CountCoverage
import Coverage39Table

namespace AllDiagrams.NumericCompact39

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def countBlock00 : List Bucket := chunk00 ++ chunk01 ++ chunk02 ++ chunk03 ++ chunk04 ++ chunk05

theorem countBlock00_valid : countBlock00.all (fun g => decide g.2.Nodup && g.2.all (fun w => decide (validNarrowRow 39 w))) = true := by
  decide +kernel

theorem countBlock00_size : (countBlock00.flatMap Prod.snd).length = 2333 := by
  decide +kernel

end AllDiagrams.NumericCompact39
