import Numeric29Chunk00

import Numeric29Chunk01

import Numeric29Chunk02

import Numeric29Chunk03

import Numeric29Chunk04

import Numeric29Chunk05

import Numeric29Chunk06

import Numeric29Chunk07

import Numeric29Chunk08

import Numeric29Chunk09

import Numeric29Chunk10

import Numeric29Chunk11

import Numeric29Chunk12

import Numeric29Chunk13

import Numeric29Chunk14

import Numeric29Chunk15

import Numeric29Chunk16

import Numeric29Chunk17

import Numeric29Chunk18

import Numeric29Chunk19

import Numeric29Chunk20

import Numeric29Chunk21

import Numeric29Chunk22

import Numeric29Chunk23

import Numeric29Chunk24

import Numeric29Chunk25

import Numeric29Chunk26

import Numeric29Chunk27

import Numeric29Chunk28

import Numeric29Chunk29

import Numeric29Chunk30

import Numeric29Chunk31

import Numeric29Chunk32

import Numeric29Chunk33

import Numeric29Chunk34

import Numeric29Chunk35

import CoverageKeySplit

namespace AllDiagrams.NumericCompact29

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def table : List Bucket := chunk00 ++ chunk01 ++ chunk02 ++ chunk03 ++ chunk04 ++ chunk05 ++ chunk06 ++ chunk07 ++ chunk08 ++ chunk09 ++ chunk10 ++ chunk11 ++ chunk12 ++ chunk13 ++ chunk14 ++ chunk15 ++ chunk16 ++ chunk17 ++ chunk18 ++ chunk19 ++ chunk20 ++ chunk21 ++ chunk22 ++ chunk23 ++ chunk24 ++ chunk25 ++ chunk26 ++ chunk27 ++ chunk28 ++ chunk29 ++ chunk30 ++ chunk31 ++ chunk32 ++ chunk33 ++ chunk34 ++ chunk35

def coverageKey (w : List Nat) : Nat :=
  if w.headD 0 = 6 ∨ w.headD 0 = 7
    then 16 * w.headD 0 + w[1]?.getD 0
    else 16 * w.headD 0

end AllDiagrams.NumericCompact29
