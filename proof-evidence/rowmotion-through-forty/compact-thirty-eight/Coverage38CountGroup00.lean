import CountCoverage
import Coverage38Table

namespace AllDiagrams.NumericCompact38

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def countBlock00 : List Bucket := chunk00 ++ chunk01 ++ chunk02 ++ chunk03 ++ chunk04 ++ chunk05 ++ chunk06 ++ chunk07 ++ chunk08 ++ chunk09 ++ chunk10 ++ chunk11 ++ chunk12 ++ chunk13 ++ chunk14 ++ chunk15 ++ chunk16

theorem countBlock00_valid : countBlock00.all
    (fun g => decide g.2.Nodup && g.2.all (fun w => decide (validNarrowRow 38 w))) = true := by
  decide +kernel

theorem countBlock00_size : (countBlock00.flatMap Prod.snd).length = 2209 := by
  decide +kernel

end AllDiagrams.NumericCompact38
