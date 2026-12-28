import CountCoverage
import Coverage37Table

namespace AllDiagrams.NumericCompact37

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def countBlock01 : List Bucket := chunk17 ++ chunk18 ++ chunk19 ++ chunk20 ++ chunk21 ++ chunk22 ++ chunk23 ++ chunk24 ++ chunk25 ++ chunk26 ++ chunk27 ++ chunk28 ++ chunk29 ++ chunk30 ++ chunk31 ++ chunk32 ++ chunk33

theorem countBlock01_valid : countBlock01.all
    (fun g => decide g.2.Nodup && g.2.all (fun w => decide (validNarrowRow 37 w))) = true := by
  decide +kernel

theorem countBlock01_size : (countBlock01.flatMap Prod.snd).length = 2241 := by
  decide +kernel

end AllDiagrams.NumericCompact37
