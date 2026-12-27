import Numeric30Chunk00

import Numeric30Chunk01

import Numeric30Chunk02

import Numeric30Chunk03

import Numeric30Chunk04

import Numeric30Chunk05

import Numeric30Chunk06

import Numeric30Chunk07

import Numeric30Chunk08

import Numeric30Chunk09

import Numeric30Chunk10

import Numeric30Chunk11

import Numeric30Chunk12

import Numeric30Chunk13

import Numeric30Chunk14

import Numeric30Chunk15

import Numeric30Chunk16

import Numeric30Chunk17

import Numeric30Chunk18

import Numeric30Chunk19

import Numeric30Chunk20

import Numeric30Chunk21

import Numeric30Chunk22

import Numeric30Chunk23

import Numeric30Chunk24

import Numeric30Chunk25

import Numeric30Chunk26

import Numeric30Chunk27

import Numeric30Chunk28

import Numeric30Chunk29

import Numeric30Chunk30

import Numeric30Chunk31

import Numeric30Chunk32

import Numeric30Chunk33

import Numeric30Chunk34

import Numeric30Chunk35

import Numeric30Chunk36

import Numeric30Chunk37

import Numeric30Chunk38

import Numeric30Chunk39

import Numeric30Chunk40

import Numeric30Chunk41

import Numeric30Chunk42

import Numeric30Chunk43

import CoverageKeySplit

namespace AllDiagrams.NumericCompact30

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def table : List Bucket := chunk00 ++ chunk01 ++ chunk02 ++ chunk03 ++ chunk04 ++ chunk05 ++ chunk06 ++ chunk07 ++ chunk08 ++ chunk09 ++ chunk10 ++ chunk11 ++ chunk12 ++ chunk13 ++ chunk14 ++ chunk15 ++ chunk16 ++ chunk17 ++ chunk18 ++ chunk19 ++ chunk20 ++ chunk21 ++ chunk22 ++ chunk23 ++ chunk24 ++ chunk25 ++ chunk26 ++ chunk27 ++ chunk28 ++ chunk29 ++ chunk30 ++ chunk31 ++ chunk32 ++ chunk33 ++ chunk34 ++ chunk35 ++ chunk36 ++ chunk37 ++ chunk38 ++ chunk39 ++ chunk40 ++ chunk41 ++ chunk42 ++ chunk43

def coverageKey (w : List Nat) : Nat :=
  if w.headD 0 = 6 ∨ w.headD 0 = 7 ∨ w.headD 0 = 8
    then 16 * w.headD 0 + w[1]?.getD 0
    else 16 * w.headD 0

end AllDiagrams.NumericCompact30
