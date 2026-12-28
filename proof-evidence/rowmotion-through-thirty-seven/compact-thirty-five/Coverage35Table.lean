import Numeric35Chunk00

import Numeric35Chunk01

import Numeric35Chunk02

import Numeric35Chunk03

import Numeric35Chunk04

import Numeric35Chunk05

import Numeric35Chunk06

import Numeric35Chunk07

import Numeric35Chunk08

import Numeric35Chunk09

import Numeric35Chunk10

import Numeric35Chunk11

import Numeric35Chunk12

import Numeric35Chunk13

import Numeric35Chunk14

import Numeric35Chunk15

import Numeric35Chunk16

import Numeric35Chunk17

import Numeric35Chunk18

import Numeric35Chunk19

import Numeric35Chunk20

import Numeric35Chunk21

import Numeric35Chunk22

import Numeric35Chunk23

import Numeric35Chunk24

import Numeric35Chunk25

import Numeric35Chunk26

import Numeric35Chunk27

import Numeric35Chunk28

import Numeric35Chunk29

import Numeric35Chunk30

import Numeric35Chunk31

import Numeric35Chunk32

import Numeric35Chunk33

import Numeric35Chunk34

import Numeric35Chunk35

import Numeric35Chunk36

import Numeric35Chunk37

import Numeric35Chunk38

import Numeric35Chunk39

import Numeric35Chunk40

import Numeric35Chunk41

import Numeric35Chunk42

import Numeric35Chunk43

import Numeric35Chunk44

import Numeric35Chunk45

import Numeric35Chunk46

import Numeric35Chunk47

import Numeric35Chunk48

import Numeric35Chunk49

import Numeric35Chunk50

import Numeric35Chunk51

import Numeric35Chunk52

import Numeric35Chunk53

import Numeric35Chunk54

import Numeric35Chunk55

import Numeric35Chunk56

import Numeric35Chunk57

import Numeric35Chunk58

import KernelMerge

namespace AllDiagrams.NumericCompact35

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def table : List Bucket := chunk00 ++ chunk01 ++ chunk02 ++ chunk03 ++ chunk04 ++ chunk05 ++ chunk06 ++ chunk07 ++ chunk08 ++ chunk09 ++ chunk10 ++ chunk11 ++ chunk12 ++ chunk13 ++ chunk14 ++ chunk15 ++ chunk16 ++ chunk17 ++ chunk18 ++ chunk19 ++ chunk20 ++ chunk21 ++ chunk22 ++ chunk23 ++ chunk24 ++ chunk25 ++ chunk26 ++ chunk27 ++ chunk28 ++ chunk29 ++ chunk30 ++ chunk31 ++ chunk32 ++ chunk33 ++ chunk34 ++ chunk35 ++ chunk36 ++ chunk37 ++ chunk38 ++ chunk39 ++ chunk40 ++ chunk41 ++ chunk42 ++ chunk43 ++ chunk44 ++ chunk45 ++ chunk46 ++ chunk47 ++ chunk48 ++ chunk49 ++ chunk50 ++ chunk51 ++ chunk52 ++ chunk53 ++ chunk54 ++ chunk55 ++ chunk56 ++ chunk57 ++ chunk58

def coverageKey (w : List Nat) : Nat :=
  let key := 64 * w.headD 0 + w[1]?.getD 0
  (if key < 517 then (if key < 390 then (if key < 324 then 0 else (if key < 388 then 1 else 2)) else (if key < 454 then (if key < 452 then 3 else 4) else (if key < 455 then 5 else 6))) else (if key < 583 then (if key < 519 then 7 else (if key < 580 then 8 else 9)) else (if key < 708 then (if key < 645 then 10 else 11) else (if key < 834 then 12 else 13))))

end AllDiagrams.NumericCompact35
