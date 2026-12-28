import CountCoverage
import Coverage37Table

namespace AllDiagrams.NumericCompact37

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def countBlock02 : List Bucket := chunk34 ++ chunk35 ++ chunk36 ++ chunk37 ++ chunk38 ++ chunk39 ++ chunk40 ++ chunk41 ++ chunk42 ++ chunk43 ++ chunk44 ++ chunk45 ++ chunk46 ++ chunk47 ++ chunk48 ++ chunk49 ++ chunk50

theorem countBlock02_valid : countBlock02.all
    (fun g => decide g.2.Nodup && g.2.all (fun w => decide (validNarrowRow 37 w))) = true := by
  decide +kernel

theorem countBlock02_size : (countBlock02.flatMap Prod.snd).length = 2274 := by
  decide +kernel

end AllDiagrams.NumericCompact37
