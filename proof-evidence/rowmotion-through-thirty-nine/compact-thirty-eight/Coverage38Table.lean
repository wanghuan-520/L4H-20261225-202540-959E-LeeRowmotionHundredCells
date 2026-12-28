import Numeric38Chunk00

import Numeric38Chunk01

import Numeric38Chunk02

import Numeric38Chunk03

import Numeric38Chunk04

import Numeric38Chunk05

import Numeric38Chunk06

import Numeric38Chunk07

import Numeric38Chunk08

import Numeric38Chunk09

import Numeric38Chunk10

import Numeric38Chunk11

import Numeric38Chunk12

import Numeric38Chunk13

import Numeric38Chunk14

import Numeric38Chunk15

import Numeric38Chunk16

import Numeric38Chunk17

import Numeric38Chunk18

import Numeric38Chunk19

import Numeric38Chunk20

import Numeric38Chunk21

import Numeric38Chunk22

import Numeric38Chunk23

import Numeric38Chunk24

import Numeric38Chunk25

import Numeric38Chunk26

import Numeric38Chunk27

import Numeric38Chunk28

import Numeric38Chunk29

import Numeric38Chunk30

import Numeric38Chunk31

import Numeric38Chunk32

import Numeric38Chunk33

import Numeric38Chunk34

import Numeric38Chunk35

import Numeric38Chunk36

import Numeric38Chunk37

import Numeric38Chunk38

import Numeric38Chunk39

import Numeric38Chunk40

import Numeric38Chunk41

import Numeric38Chunk42

import Numeric38Chunk43

import Numeric38Chunk44

import Numeric38Chunk45

import Numeric38Chunk46

import Numeric38Chunk47

import Numeric38Chunk48

import Numeric38Chunk49

import Numeric38Chunk50

import Numeric38Chunk51

import Numeric38Chunk52

import Numeric38Chunk53

import Numeric38Chunk54

import Numeric38Chunk55

import Numeric38Chunk56

import Numeric38Chunk57

import Numeric38Chunk58

import Numeric38Chunk59

import Numeric38Chunk60

import Numeric38Chunk61

import Numeric38Chunk62

import Numeric38Chunk63

import Numeric38Chunk64

import Numeric38Chunk65

import Numeric38Chunk66

import Numeric38Chunk67

import Numeric38Chunk68

import Numeric38Chunk69

import Numeric38Chunk70

import Numeric38Chunk71

import Numeric38Chunk72

import Numeric38Chunk73

import Numeric38Chunk74

import Numeric38Chunk75

import Numeric38Chunk76

import Numeric38Chunk77

import Numeric38Chunk78

import Numeric38Chunk79

import Numeric38Chunk80

import Numeric38Chunk81

import Numeric38Chunk82

import Numeric38Chunk83

import Numeric38Chunk84

import Numeric38Chunk85

import Numeric38Chunk86

import Numeric38Chunk87

import Numeric38Chunk88

import Numeric38Chunk89

import Numeric38Chunk90

import Numeric38Chunk91

import Numeric38Chunk92

import Numeric38Chunk93

import Numeric38Chunk94

import Numeric38Chunk95

import Numeric38Chunk96

import Numeric38Chunk97

import Numeric38Chunk98

import Numeric38Chunk99

import Numeric38Chunk100

import Numeric38Chunk101

import KernelMerge

namespace AllDiagrams.NumericCompact38

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def table : List Bucket := chunk00 ++ chunk01 ++ chunk02 ++ chunk03 ++ chunk04 ++ chunk05 ++ chunk06 ++ chunk07 ++ chunk08 ++ chunk09 ++ chunk10 ++ chunk11 ++ chunk12 ++ chunk13 ++ chunk14 ++ chunk15 ++ chunk16 ++ chunk17 ++ chunk18 ++ chunk19 ++ chunk20 ++ chunk21 ++ chunk22 ++ chunk23 ++ chunk24 ++ chunk25 ++ chunk26 ++ chunk27 ++ chunk28 ++ chunk29 ++ chunk30 ++ chunk31 ++ chunk32 ++ chunk33 ++ chunk34 ++ chunk35 ++ chunk36 ++ chunk37 ++ chunk38 ++ chunk39 ++ chunk40 ++ chunk41 ++ chunk42 ++ chunk43 ++ chunk44 ++ chunk45 ++ chunk46 ++ chunk47 ++ chunk48 ++ chunk49 ++ chunk50 ++ chunk51 ++ chunk52 ++ chunk53 ++ chunk54 ++ chunk55 ++ chunk56 ++ chunk57 ++ chunk58 ++ chunk59 ++ chunk60 ++ chunk61 ++ chunk62 ++ chunk63 ++ chunk64 ++ chunk65 ++ chunk66 ++ chunk67 ++ chunk68 ++ chunk69 ++ chunk70 ++ chunk71 ++ chunk72 ++ chunk73 ++ chunk74 ++ chunk75 ++ chunk76 ++ chunk77 ++ chunk78 ++ chunk79 ++ chunk80 ++ chunk81 ++ chunk82 ++ chunk83 ++ chunk84 ++ chunk85 ++ chunk86 ++ chunk87 ++ chunk88 ++ chunk89 ++ chunk90 ++ chunk91 ++ chunk92 ++ chunk93 ++ chunk94 ++ chunk95 ++ chunk96 ++ chunk97 ++ chunk98 ++ chunk99 ++ chunk100 ++ chunk101

def coverageKey (w : List Nat) : Nat :=
  let key := 64 * w.headD 0 + w[1]?.getD 0
  (if key < 520 then (if key < 451 then (if key < 325 then (if key < 324 then 0 else 1) else (if key < 388 then 2 else (if key < 390 then 3 else 4))) else (if key < 515 then (if key < 454 then 5 else (if key < 455 then 6 else 7)) else (if key < 518 then 8 else (if key < 519 then 9 else 10)))) else (if key < 644 then (if key < 582 then (if key < 580 then 11 else 12) else (if key < 583 then 13 else (if key < 584 then 14 else 15))) else (if key < 711 then (if key < 647 then 16 else (if key < 650 then 17 else 18)) else (if key < 774 then 19 else (if key < 900 then 20 else 21)))))

end AllDiagrams.NumericCompact38
