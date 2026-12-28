import Numeric34Chunk00

import Numeric34Chunk01

import Numeric34Chunk02

import Numeric34Chunk03

import Numeric34Chunk04

import Numeric34Chunk05

import Numeric34Chunk06

import Numeric34Chunk07

import Numeric34Chunk08

import Numeric34Chunk09

import Numeric34Chunk10

import Numeric34Chunk11

import Numeric34Chunk12

import Numeric34Chunk13

import Numeric34Chunk14

import Numeric34Chunk15

import Numeric34Chunk16

import Numeric34Chunk17

import Numeric34Chunk18

import Numeric34Chunk19

import Numeric34Chunk20

import Numeric34Chunk21

import Numeric34Chunk22

import Numeric34Chunk23

import Numeric34Chunk24

import Numeric34Chunk25

import Numeric34Chunk26

import Numeric34Chunk27

import Numeric34Chunk28

import Numeric34Chunk29

import Numeric34Chunk30

import Numeric34Chunk31

import Numeric34Chunk32

import Numeric34Chunk33

import Numeric34Chunk34

import Numeric34Chunk35

import Numeric34Chunk36

import Numeric34Chunk37

import Numeric34Chunk38

import Numeric34Chunk39

import Numeric34Chunk40

import Numeric34Chunk41

import Numeric34Chunk42

import Numeric34Chunk43

import Numeric34Chunk44

import Numeric34Chunk45

import Numeric34Chunk46

import Numeric34Chunk47

import Numeric34Chunk48

import KernelMerge

namespace AllDiagrams.NumericCompact34

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def table : List Bucket := chunk00 ++ chunk01 ++ chunk02 ++ chunk03 ++ chunk04 ++ chunk05 ++ chunk06 ++ chunk07 ++ chunk08 ++ chunk09 ++ chunk10 ++ chunk11 ++ chunk12 ++ chunk13 ++ chunk14 ++ chunk15 ++ chunk16 ++ chunk17 ++ chunk18 ++ chunk19 ++ chunk20 ++ chunk21 ++ chunk22 ++ chunk23 ++ chunk24 ++ chunk25 ++ chunk26 ++ chunk27 ++ chunk28 ++ chunk29 ++ chunk30 ++ chunk31 ++ chunk32 ++ chunk33 ++ chunk34 ++ chunk35 ++ chunk36 ++ chunk37 ++ chunk38 ++ chunk39 ++ chunk40 ++ chunk41 ++ chunk42 ++ chunk43 ++ chunk44 ++ chunk45 ++ chunk46 ++ chunk47 ++ chunk48

def coverageKey (w : List Nat) : Nat :=
  let key := 64 * w.headD 0 + w[1]?.getD 0
  (if key < 515 then (if key < 389 then (if key < 325 then 0 else 1) else (if key < 451 then 2 else (if key < 454 then 3 else 4))) else (if key < 585 then (if key < 519 then 5 else (if key < 581 then 6 else 7)) else (if key < 650 then 8 else (if key < 899 then 9 else 10))))

end AllDiagrams.NumericCompact34
