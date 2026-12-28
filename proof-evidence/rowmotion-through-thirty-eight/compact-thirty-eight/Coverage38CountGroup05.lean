import CountCoverage
import Coverage38Table

namespace AllDiagrams.NumericCompact38

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def countBlock05 : List Bucket := chunk85 ++ chunk86 ++ chunk87 ++ chunk88 ++ chunk89 ++ chunk90 ++ chunk91 ++ chunk92 ++ chunk93 ++ chunk94 ++ chunk95 ++ chunk96 ++ chunk97 ++ chunk98 ++ chunk99 ++ chunk100 ++ chunk101

theorem countBlock05_valid : countBlock05.all
    (fun g => decide g.2.Nodup && g.2.all (fun w => decide (validNarrowRow 38 w))) = true := by
  decide +kernel

theorem countBlock05_size : (countBlock05.flatMap Prod.snd).length = 2364 := by
  decide +kernel

end AllDiagrams.NumericCompact38
