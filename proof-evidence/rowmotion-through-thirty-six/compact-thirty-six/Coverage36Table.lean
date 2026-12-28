import Numeric36Chunk00

import Numeric36Chunk01

import Numeric36Chunk02

import Numeric36Chunk03

import Numeric36Chunk04

import Numeric36Chunk05

import Numeric36Chunk06

import Numeric36Chunk07

import Numeric36Chunk08

import Numeric36Chunk09

import Numeric36Chunk10

import Numeric36Chunk11

import Numeric36Chunk12

import Numeric36Chunk13

import Numeric36Chunk14

import Numeric36Chunk15

import Numeric36Chunk16

import Numeric36Chunk17

import Numeric36Chunk18

import Numeric36Chunk19

import Numeric36Chunk20

import Numeric36Chunk21

import Numeric36Chunk22

import Numeric36Chunk23

import Numeric36Chunk24

import Numeric36Chunk25

import Numeric36Chunk26

import Numeric36Chunk27

import Numeric36Chunk28

import Numeric36Chunk29

import Numeric36Chunk30

import Numeric36Chunk31

import Numeric36Chunk32

import Numeric36Chunk33

import Numeric36Chunk34

import Numeric36Chunk35

import Numeric36Chunk36

import Numeric36Chunk37

import Numeric36Chunk38

import Numeric36Chunk39

import Numeric36Chunk40

import Numeric36Chunk41

import Numeric36Chunk42

import Numeric36Chunk43

import Numeric36Chunk44

import Numeric36Chunk45

import Numeric36Chunk46

import Numeric36Chunk47

import Numeric36Chunk48

import Numeric36Chunk49

import Numeric36Chunk50

import Numeric36Chunk51

import Numeric36Chunk52

import Numeric36Chunk53

import Numeric36Chunk54

import Numeric36Chunk55

import Numeric36Chunk56

import Numeric36Chunk57

import Numeric36Chunk58

import Numeric36Chunk59

import Numeric36Chunk60

import Numeric36Chunk61

import Numeric36Chunk62

import Numeric36Chunk63

import Numeric36Chunk64

import Numeric36Chunk65

import Numeric36Chunk66

import Numeric36Chunk67

import Numeric36Chunk68

import Numeric36Chunk69

import Numeric36Chunk70

import KernelMerge

namespace AllDiagrams.NumericCompact36

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def table : List Bucket := chunk00 ++ chunk01 ++ chunk02 ++ chunk03 ++ chunk04 ++ chunk05 ++ chunk06 ++ chunk07 ++ chunk08 ++ chunk09 ++ chunk10 ++ chunk11 ++ chunk12 ++ chunk13 ++ chunk14 ++ chunk15 ++ chunk16 ++ chunk17 ++ chunk18 ++ chunk19 ++ chunk20 ++ chunk21 ++ chunk22 ++ chunk23 ++ chunk24 ++ chunk25 ++ chunk26 ++ chunk27 ++ chunk28 ++ chunk29 ++ chunk30 ++ chunk31 ++ chunk32 ++ chunk33 ++ chunk34 ++ chunk35 ++ chunk36 ++ chunk37 ++ chunk38 ++ chunk39 ++ chunk40 ++ chunk41 ++ chunk42 ++ chunk43 ++ chunk44 ++ chunk45 ++ chunk46 ++ chunk47 ++ chunk48 ++ chunk49 ++ chunk50 ++ chunk51 ++ chunk52 ++ chunk53 ++ chunk54 ++ chunk55 ++ chunk56 ++ chunk57 ++ chunk58 ++ chunk59 ++ chunk60 ++ chunk61 ++ chunk62 ++ chunk63 ++ chunk64 ++ chunk65 ++ chunk66 ++ chunk67 ++ chunk68 ++ chunk69 ++ chunk70

def coverageKey (w : List Nat) : Nat :=
  let key := 64 * w.headD 0 + w[1]?.getD 0
  (if key < 518 then (if key < 452 then (if key < 387 then (if key < 324 then 0 else 1) else (if key < 390 then 2 else 3)) else (if key < 455 then (if key < 454 then 4 else 5) else (if key < 516 then 6 else 7))) else (if key < 583 then (if key < 520 then (if key < 519 then 8 else 9) else (if key < 581 then 10 else 11)) else (if key < 647 then (if key < 643 then 12 else 13) else (if key < 709 then 14 else (if key < 774 then 15 else 16)))))

end AllDiagrams.NumericCompact36
