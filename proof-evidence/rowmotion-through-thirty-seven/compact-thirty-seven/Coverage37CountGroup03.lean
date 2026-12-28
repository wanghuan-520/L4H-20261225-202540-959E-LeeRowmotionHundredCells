import CountCoverage
import Coverage37Table

namespace AllDiagrams.NumericCompact37

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def countBlock03 : List Bucket := chunk51 ++ chunk52 ++ chunk53 ++ chunk54 ++ chunk55 ++ chunk56 ++ chunk57 ++ chunk58 ++ chunk59 ++ chunk60 ++ chunk61 ++ chunk62 ++ chunk63 ++ chunk64 ++ chunk65 ++ chunk66 ++ chunk67

theorem countBlock03_valid : countBlock03.all
    (fun g => decide g.2.Nodup && g.2.all (fun w => decide (validNarrowRow 37 w))) = true := by
  decide +kernel

theorem countBlock03_size : (countBlock03.flatMap Prod.snd).length = 2326 := by
  decide +kernel

end AllDiagrams.NumericCompact37
