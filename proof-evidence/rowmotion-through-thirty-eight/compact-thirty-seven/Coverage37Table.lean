import Numeric37Chunk00

import Numeric37Chunk01

import Numeric37Chunk02

import Numeric37Chunk03

import Numeric37Chunk04

import Numeric37Chunk05

import Numeric37Chunk06

import Numeric37Chunk07

import Numeric37Chunk08

import Numeric37Chunk09

import Numeric37Chunk10

import Numeric37Chunk11

import Numeric37Chunk12

import Numeric37Chunk13

import Numeric37Chunk14

import Numeric37Chunk15

import Numeric37Chunk16

import Numeric37Chunk17

import Numeric37Chunk18

import Numeric37Chunk19

import Numeric37Chunk20

import Numeric37Chunk21

import Numeric37Chunk22

import Numeric37Chunk23

import Numeric37Chunk24

import Numeric37Chunk25

import Numeric37Chunk26

import Numeric37Chunk27

import Numeric37Chunk28

import Numeric37Chunk29

import Numeric37Chunk30

import Numeric37Chunk31

import Numeric37Chunk32

import Numeric37Chunk33

import Numeric37Chunk34

import Numeric37Chunk35

import Numeric37Chunk36

import Numeric37Chunk37

import Numeric37Chunk38

import Numeric37Chunk39

import Numeric37Chunk40

import Numeric37Chunk41

import Numeric37Chunk42

import Numeric37Chunk43

import Numeric37Chunk44

import Numeric37Chunk45

import Numeric37Chunk46

import Numeric37Chunk47

import Numeric37Chunk48

import Numeric37Chunk49

import Numeric37Chunk50

import Numeric37Chunk51

import Numeric37Chunk52

import Numeric37Chunk53

import Numeric37Chunk54

import Numeric37Chunk55

import Numeric37Chunk56

import Numeric37Chunk57

import Numeric37Chunk58

import Numeric37Chunk59

import Numeric37Chunk60

import Numeric37Chunk61

import Numeric37Chunk62

import Numeric37Chunk63

import Numeric37Chunk64

import Numeric37Chunk65

import Numeric37Chunk66

import Numeric37Chunk67

import Numeric37Chunk68

import Numeric37Chunk69

import Numeric37Chunk70

import Numeric37Chunk71

import Numeric37Chunk72

import Numeric37Chunk73

import Numeric37Chunk74

import Numeric37Chunk75

import Numeric37Chunk76

import Numeric37Chunk77

import Numeric37Chunk78

import Numeric37Chunk79

import Numeric37Chunk80

import Numeric37Chunk81

import Numeric37Chunk82

import Numeric37Chunk83

import Numeric37Chunk84

import KernelMerge

namespace AllDiagrams.NumericCompact37

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def table : List Bucket := chunk00 ++ chunk01 ++ chunk02 ++ chunk03 ++ chunk04 ++ chunk05 ++ chunk06 ++ chunk07 ++ chunk08 ++ chunk09 ++ chunk10 ++ chunk11 ++ chunk12 ++ chunk13 ++ chunk14 ++ chunk15 ++ chunk16 ++ chunk17 ++ chunk18 ++ chunk19 ++ chunk20 ++ chunk21 ++ chunk22 ++ chunk23 ++ chunk24 ++ chunk25 ++ chunk26 ++ chunk27 ++ chunk28 ++ chunk29 ++ chunk30 ++ chunk31 ++ chunk32 ++ chunk33 ++ chunk34 ++ chunk35 ++ chunk36 ++ chunk37 ++ chunk38 ++ chunk39 ++ chunk40 ++ chunk41 ++ chunk42 ++ chunk43 ++ chunk44 ++ chunk45 ++ chunk46 ++ chunk47 ++ chunk48 ++ chunk49 ++ chunk50 ++ chunk51 ++ chunk52 ++ chunk53 ++ chunk54 ++ chunk55 ++ chunk56 ++ chunk57 ++ chunk58 ++ chunk59 ++ chunk60 ++ chunk61 ++ chunk62 ++ chunk63 ++ chunk64 ++ chunk65 ++ chunk66 ++ chunk67 ++ chunk68 ++ chunk69 ++ chunk70 ++ chunk71 ++ chunk72 ++ chunk73 ++ chunk74 ++ chunk75 ++ chunk76 ++ chunk77 ++ chunk78 ++ chunk79 ++ chunk80 ++ chunk81 ++ chunk82 ++ chunk83 ++ chunk84

def coverageKey (w : List Nat) : Nat :=
  let key := 64 * w.headD 0 + w[1]?.getD 0
  (if key < 519 then (if key < 451 then (if key < 325 then (if key < 324 then 0 else 1) else (if key < 388 then 2 else (if key < 390 then 3 else 4))) else (if key < 455 then (if key < 454 then 5 else 6) else (if key < 516 then 7 else (if key < 518 then 8 else 9)))) else (if key < 644 then (if key < 580 then (if key < 520 then 10 else 11) else (if key < 582 then 12 else (if key < 584 then 13 else 14))) else (if key < 708 then (if key < 647 then 15 else 16) else (if key < 714 then 17 else (if key < 837 then 18 else 19)))))

end AllDiagrams.NumericCompact37
