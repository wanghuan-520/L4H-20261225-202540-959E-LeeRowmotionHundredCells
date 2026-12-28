import Numeric33Chunk00

import Numeric33Chunk01

import Numeric33Chunk02

import Numeric33Chunk03

import Numeric33Chunk04

import Numeric33Chunk05

import Numeric33Chunk06

import Numeric33Chunk07

import Numeric33Chunk08

import Numeric33Chunk09

import Numeric33Chunk10

import Numeric33Chunk11

import Numeric33Chunk12

import Numeric33Chunk13

import Numeric33Chunk14

import Numeric33Chunk15

import Numeric33Chunk16

import Numeric33Chunk17

import Numeric33Chunk18

import Numeric33Chunk19

import Numeric33Chunk20

import Numeric33Chunk21

import Numeric33Chunk22

import Numeric33Chunk23

import Numeric33Chunk24

import Numeric33Chunk25

import Numeric33Chunk26

import Numeric33Chunk27

import Numeric33Chunk28

import Numeric33Chunk29

import Numeric33Chunk30

import Numeric33Chunk31

import Numeric33Chunk32

import Numeric33Chunk33

import Numeric33Chunk34

import Numeric33Chunk35

import Numeric33Chunk36

import Numeric33Chunk37

import Numeric33Chunk38

import Numeric33Chunk39

import KernelMerge

namespace AllDiagrams.NumericCompact33

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def table : List Bucket := chunk00 ++ chunk01 ++ chunk02 ++ chunk03 ++ chunk04 ++ chunk05 ++ chunk06 ++ chunk07 ++ chunk08 ++ chunk09 ++ chunk10 ++ chunk11 ++ chunk12 ++ chunk13 ++ chunk14 ++ chunk15 ++ chunk16 ++ chunk17 ++ chunk18 ++ chunk19 ++ chunk20 ++ chunk21 ++ chunk22 ++ chunk23 ++ chunk24 ++ chunk25 ++ chunk26 ++ chunk27 ++ chunk28 ++ chunk29 ++ chunk30 ++ chunk31 ++ chunk32 ++ chunk33 ++ chunk34 ++ chunk35 ++ chunk36 ++ chunk37 ++ chunk38 ++ chunk39

def coverageKey (w : List Nat) : Nat :=
  let key := 64 * w.headD 0 + w[1]?.getD 0
  (([325, 389, 452, 455, 518, 580, 643, 713] : List Nat).filter (fun t => decide (t ≤ key))).length

end AllDiagrams.NumericCompact33
