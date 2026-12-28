import CountCoverage
import Coverage37Table

namespace AllDiagrams.NumericCompact37

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def countBlock04 : List Bucket := chunk68 ++ chunk69 ++ chunk70 ++ chunk71 ++ chunk72 ++ chunk73 ++ chunk74 ++ chunk75 ++ chunk76 ++ chunk77 ++ chunk78 ++ chunk79 ++ chunk80 ++ chunk81 ++ chunk82 ++ chunk83 ++ chunk84

theorem countBlock04_valid : countBlock04.all
    (fun g => decide g.2.Nodup && g.2.all (fun w => decide (validNarrowRow 37 w))) = true := by
  decide +kernel

theorem countBlock04_size : (countBlock04.flatMap Prod.snd).length = 2361 := by
  decide +kernel

end AllDiagrams.NumericCompact37
