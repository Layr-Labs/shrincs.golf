import ShrincsGolfCandidate.M167_2832.PairDPLocalGrids
import ShrincsGolfCandidate.M167_2832.PairDPKSplitData

/-!
# `M167_2832` (`B_7884_E10`) Split-Leaf (`Vs sne`) Fast Pure-`Nat` Kernel Evaluator (`PairDPKSplitGridsBase.lean`)

Serialization barrier: imports `PairDPLocalGrids` (which sits behind `OccReplay4b` and
`PairDPLocalGridsL1a..f`) and `PairDPKSplitData`.

Provides:
1. Precomputed literal `blksIdxFlatLit` (`blksIdxFlatLit_ok`) and codeword tables `cws0Lit`, `cwsMLit`,
   `cws0ByE0Lit`, `cwsMByE0Lit` (`cws_lit_ok`).
2. Pure-`Nat` `max`-shared, `pfGrid`-collapsed evaluators `evalDs0Nat`, `evalDs1Nat`, `evalDs2Nat`,
   `evalDs3Nat`, and full cross-multiplied checker `checkFromT` / `checkV1V2Nat`.
-/

namespace ShrincsGolfCandidate.M167_2832.PairDPKSplitGrids

open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.PairDPLocalData
open ShrincsGolfCandidate.M167_2832.PairDPLocalGrids
open ShrincsGolfCandidate.M167_2832.PairDPKSplitData

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

abbrev Pf4 := List (List (List (List Nat)))

def blksIdxFlatLit : List (List (List Nat)) := [
  [[0,0,52,52,35,35,42,42,1,1,29,29,15,15,22,22,0,0,52,52,35,35,42,42,1,1,29,29,15,15,22,22,52,52,53,53,42,42,43,43,29,29,30,30,22,22,23,23,52,52,53,53,42,42,43,43,29,29,30,30,22,22,23,23,35,35,42,42,36,36,37,37,15,15,22,22,16,16,17,17,35,35,42,42,36,36,37,37,15,15,22,22,16,16,17,17,42,42,43,43,37,37,38,38,22,22,23,23,17,17,18,18,42,42,43,43,37,37,38,38,22,22,23,23,17,17,18,18,1,1,29,29,15,15,22,22,2,2,11,11,3,3,8,8,1,1,29,29,15,15,22,22,2,2,11,11,3,3,8,8,29,29,30,30,22,22,23,23,11,11,12,12,8,8,9,9,29,29,30,30,22,22,23,23,11,11,12,12,8,8,9,9,15,15,22,22,16,16,17,17,3,3,8,8,4,4,5,5,15,15,22,22,16,16,17,17,3,3,8,8,4,4,5,5,22,22,23,23,17,17,18,18,8,8,9,9,5,5,6,6,22,22,23,23,17,17,18,18,8,8,9,9,5,5,6,6],
   [0,0,35,35,1,1,15,15,0,0,35,35,1,1,15,15,35,35,36,36,15,15,16,16,35,35,36,36,15,15,16,16,1,1,15,15,2,2,3,3,1,1,15,15,2,2,3,3,15,15,16,16,3,3,4,4,15,15,16,16,3,3,4,4,58,58,47,47,34,34,26,26,58,58,47,47,34,34,26,26,47,47,39,39,26,26,19,19,47,47,39,39,26,26,19,19,34,34,26,26,14,14,10,10,34,34,26,26,14,14,10,10,26,26,19,19,10,10,7,7,26,26,19,19,10,10,7,7],
   [0,0,1,1,0,0,1,1,1,1,2,2,1,1,2,2,58,58,34,34,58,58,34,34,34,34,14,14,34,34,14,14,52,52,29,29,52,52,29,29,29,29,11,11,29,29,11,11,55,55,32,32,55,55,32,32,32,32,13,13,32,32,13,13],
   [0,0,0,0,58,58,58,58,52,52,52,52,55,55,55,55,35,35,35,35,47,47,47,47,42,42,42,42,45,45,45,45]],
  [[0,0,52,52,35,35,42,42,1,1,29,29,15,15,22,22,56,56,52,52,35,35,42,42,1,1,29,29,15,15,22,22,52,52,53,53,42,42,43,43,29,29,30,30,22,22,23,23,54,54,53,53,42,42,43,43,29,29,30,30,22,22,23,23,35,35,42,42,36,36,37,37,15,15,22,22,16,16,17,17,46,46,42,42,36,36,37,37,15,15,22,22,16,16,17,17,42,42,43,43,37,37,38,38,22,22,23,23,17,17,18,18,44,44,43,43,37,37,38,38,22,22,23,23,17,17,18,18,1,1,29,29,15,15,22,22,2,2,11,11,3,3,8,8,33,33,29,29,15,15,22,22,2,2,11,11,3,3,8,8,29,29,30,30,22,22,23,23,11,11,12,12,8,8,9,9,31,31,30,30,22,22,23,23,11,11,12,12,8,8,9,9,15,15,22,22,16,16,17,17,3,3,8,8,4,4,5,5,25,25,22,22,16,16,17,17,3,3,8,8,4,4,5,5,22,22,23,23,17,17,18,18,8,8,9,9,5,5,6,6,24,24,23,23,17,17,18,18,8,8,9,9,5,5,6,6],
   [0,0,35,35,1,1,15,15,48,48,35,35,1,1,15,15,35,35,36,36,15,15,16,16,40,40,36,36,15,15,16,16,1,1,15,15,2,2,3,3,27,27,15,15,2,2,3,3,15,15,16,16,3,3,4,4,20,20,16,16,3,3,4,4,58,58,47,47,34,34,26,26,51,51,47,47,34,34,26,26,47,47,39,39,26,26,19,19,41,41,39,39,26,26,19,19,34,34,26,26,14,14,10,10,28,28,26,26,14,14,10,10,26,26,19,19,10,10,7,7,21,21,19,19,10,10,7,7],
   [0,0,1,1,1,1,1,1,1,1,2,2,2,2,2,2,58,58,34,34,34,34,34,34,34,34,14,14,14,14,14,14,52,52,29,29,29,29,29,29,29,29,11,11,11,11,11,11,55,55,32,32,32,32,32,32,32,32,13,13,13,13,13,13],
   [0,0,59,59,58,58,59,59,52,52,59,59,55,55,59,59,35,35,59,59,47,47,59,59,42,42,59,59,45,45,59,59]],
  [[0,56,52,54,35,46,42,44,1,33,29,31,15,25,22,24,0,56,52,54,35,46,42,44,1,33,29,31,15,25,22,24,52,52,53,53,42,42,43,43,29,29,30,30,22,22,23,23,52,52,53,53,42,42,43,43,29,29,30,30,22,22,23,23,35,35,42,42,36,36,37,37,15,15,22,22,16,16,17,17,35,35,42,42,36,36,37,37,15,15,22,22,16,16,17,17,42,42,43,43,37,37,38,38,22,22,23,23,17,17,18,18,42,42,43,43,37,37,38,38,22,22,23,23,17,17,18,18,1,1,29,29,15,15,22,22,2,2,11,11,3,3,8,8,1,1,29,29,15,15,22,22,2,2,11,11,3,3,8,8,29,29,30,30,22,22,23,23,11,11,12,12,8,8,9,9,29,29,30,30,22,22,23,23,11,11,12,12,8,8,9,9,15,15,22,22,16,16,17,17,3,3,8,8,4,4,5,5,15,15,22,22,16,16,17,17,3,3,8,8,4,4,5,5,22,22,23,23,17,17,18,18,8,8,9,9,5,5,6,6,22,22,23,23,17,17,18,18,8,8,9,9,5,5,6,6],
   [0,48,35,40,1,27,15,20,0,48,35,40,1,27,15,20,35,35,36,36,15,15,16,16,35,35,36,36,15,15,16,16,1,1,15,15,2,2,3,3,1,1,15,15,2,2,3,3,15,15,16,16,3,3,4,4,15,15,16,16,3,3,4,4,58,51,47,41,34,28,26,21,58,51,47,41,34,28,26,21,47,47,39,39,26,26,19,19,47,47,39,39,26,26,19,19,34,34,26,26,14,14,10,10,34,34,26,26,14,14,10,10,26,26,19,19,10,10,7,7,26,26,19,19,10,10,7,7],
   [0,1,1,2,0,1,1,2,1,1,2,2,1,1,2,2,58,34,34,14,58,34,34,14,34,34,14,14,34,34,14,14,52,29,29,11,52,29,29,11,29,29,11,11,29,29,11,11,55,32,32,13,55,32,32,13,32,32,13,13,32,32,13,13],
   [0,59,0,59,58,59,58,59,52,59,52,59,55,59,55,59,35,59,35,59,47,59,47,59,42,59,42,59,45,59,45,59]],
  [[0,56,52,54,35,46,42,44,1,33,29,31,15,25,22,24,56,57,52,54,35,46,42,44,1,33,29,31,15,25,22,24,52,52,53,53,42,42,43,43,29,29,30,30,22,22,23,23,54,54,53,53,42,42,43,43,29,29,30,30,22,22,23,23,35,35,42,42,36,36,37,37,15,15,22,22,16,16,17,17,46,46,42,42,36,36,37,37,15,15,22,22,16,16,17,17,42,42,43,43,37,37,38,38,22,22,23,23,17,17,18,18,44,44,43,43,37,37,38,38,22,22,23,23,17,17,18,18,1,1,29,29,15,15,22,22,2,2,11,11,3,3,8,8,33,33,29,29,15,15,22,22,2,2,11,11,3,3,8,8,29,29,30,30,22,22,23,23,11,11,12,12,8,8,9,9,31,31,30,30,22,22,23,23,11,11,12,12,8,8,9,9,15,15,22,22,16,16,17,17,3,3,8,8,4,4,5,5,25,25,22,22,16,16,17,17,3,3,8,8,4,4,5,5,22,22,23,23,17,17,18,18,8,8,9,9,5,5,6,6,24,24,23,23,17,17,18,18,8,8,9,9,5,5,6,6],
   [0,48,35,40,1,27,15,20,48,49,35,40,1,27,15,20,35,35,36,36,15,15,16,16,40,40,36,36,15,15,16,16,1,1,15,15,2,2,3,3,27,27,15,15,2,2,3,3,15,15,16,16,3,3,4,4,20,20,16,16,3,3,4,4,58,51,47,41,34,28,26,21,51,50,47,41,34,28,26,21,47,47,39,39,26,26,19,19,41,41,39,39,26,26,19,19,34,34,26,26,14,14,10,10,28,28,26,26,14,14,10,10,26,26,19,19,10,10,7,7,21,21,19,19,10,10,7,7],
   [0,1,1,2,1,2,1,2,1,1,2,2,2,2,2,2,58,34,34,14,34,14,34,14,34,34,14,14,14,14,14,14,52,29,29,11,29,11,29,11,29,29,11,11,11,11,11,11,55,32,32,13,32,13,32,13,32,32,13,13,13,13,13,13],
   [0,59,59,59,58,59,59,59,52,59,59,59,55,59,59,59,35,59,59,59,47,59,59,59,42,59,59,59,45,59,59,59]]
]

def blksIdxFlatCheck : Bool :=
  [(0, false, false), (1, false, true), (2, true, false), (3, true, true)].all fun ⟨aIdx, a1z, a2z⟩ =>
    let biDs := PairDPKSplitData.listGet [] blksIdxFlatLit aIdx
    (List.range 4).all fun ds =>
      let flat := PairDPKSplitData.listGet [] biDs ds
      let nMu := 1 <<< ds
      let nHi := 1 <<< (4 - ds)
      let expected :=
        (List.range nMu).flatMap fun mu =>
          (List.range nHi).flatMap fun m1h =>
            (List.range nHi).map fun m2h =>
              blksIdx ds (mu ||| (m1h <<< ds)) (m2h <<< ds) a1z a2z
      flat == expected

theorem blksIdxFlatLit_ok : blksIdxFlatCheck = true := by decide +kernel

def cwTuples (c0 c1 c2 c3 E : Nat) : List (Nat × Nat × Nat × Nat) :=
  (List.range (min c0 E + 1)).flatMap fun d0 =>
    (List.range (min c1 (E - d0) + 1)).flatMap fun d1 =>
      (List.range (min c2 (E - d0 - d1) + 1)).flatMap fun d2 =>
        let d3 := E - d0 - d1 - d2
        if d3 ≤ c3 then [(d0, d1, d2, d3)] else []

def cws0Lit : List (Nat × Nat × Nat × Nat) := [(0,0,2,10),(0,0,3,9),(0,0,4,8),(0,0,5,7),(0,0,6,6),(0,0,7,5),(0,0,8,4),(0,0,9,3),(0,0,10,2),(0,1,1,10),(0,1,2,9),(0,1,3,8),(0,1,4,7),(0,1,5,6),(0,1,6,5),(0,1,7,4),(0,1,8,3),(0,1,9,2),(0,1,10,1),(0,2,0,10),(0,2,1,9),(0,2,2,8),(0,2,3,7),(0,2,4,6),(0,2,5,5),(0,2,6,4),(0,2,7,3),(0,2,8,2),(0,2,9,1),(0,2,10,0),(0,3,0,9),(0,3,1,8),(0,3,2,7),(0,3,3,6),(0,3,4,5),(0,3,5,4),(0,3,6,3),(0,3,7,2),(0,3,8,1),(0,3,9,0),(0,4,0,8),(0,4,1,7),(0,4,2,6),(0,4,3,5),(0,4,4,4),(0,4,5,3),(0,4,6,2),(0,4,7,1),(0,4,8,0),(0,5,0,7),(0,5,1,6),(0,5,2,5),(0,5,3,4),(0,5,4,3),(0,5,5,2),(0,5,6,1),(0,5,7,0),(0,6,0,6),(0,6,1,5),(0,6,2,4),(0,6,3,3),(0,6,4,2),(0,6,5,1),(0,6,6,0),(0,7,0,5),(0,7,1,4),(0,7,2,3),(0,7,3,2),(0,7,4,1),(0,7,5,0),(0,8,0,4),(0,8,1,3),(0,8,2,2),(0,8,3,1),(0,8,4,0),(0,9,0,3),(0,9,1,2),(0,9,2,1),(0,9,3,0),(1,0,1,10),(1,0,2,9),(1,0,3,8),(1,0,4,7),(1,0,5,6),(1,0,6,5),(1,0,7,4),(1,0,8,3),(1,0,9,2),(1,0,10,1),(1,1,0,10),(1,1,1,9),(1,1,2,8),(1,1,3,7),(1,1,4,6),(1,1,5,5),(1,1,6,4),(1,1,7,3),(1,1,8,2),(1,1,9,1),(1,1,10,0),(1,2,0,9),(1,2,1,8),(1,2,2,7),(1,2,3,6),(1,2,4,5),(1,2,5,4),(1,2,6,3),(1,2,7,2),(1,2,8,1),(1,2,9,0),(1,3,0,8),(1,3,1,7),(1,3,2,6),(1,3,3,5),(1,3,4,4),(1,3,5,3),(1,3,6,2),(1,3,7,1),(1,3,8,0),(1,4,0,7),(1,4,1,6),(1,4,2,5),(1,4,3,4),(1,4,4,3),(1,4,5,2),(1,4,6,1),(1,4,7,0),(1,5,0,6),(1,5,1,5),(1,5,2,4),(1,5,3,3),(1,5,4,2),(1,5,5,1),(1,5,6,0),(1,6,0,5),(1,6,1,4),(1,6,2,3),(1,6,3,2),(1,6,4,1),(1,6,5,0),(1,7,0,4),(1,7,1,3),(1,7,2,2),(1,7,3,1),(1,7,4,0),(1,8,0,3),(1,8,1,2),(1,8,2,1),(1,8,3,0),(1,9,0,2),(1,9,1,1),(1,9,2,0),(2,0,0,10),(2,0,1,9),(2,0,2,8),(2,0,3,7),(2,0,4,6),(2,0,5,5),(2,0,6,4),(2,0,7,3),(2,0,8,2),(2,0,9,1),(2,0,10,0),(2,1,0,9),(2,1,1,8),(2,1,2,7),(2,1,3,6),(2,1,4,5),(2,1,5,4),(2,1,6,3),(2,1,7,2),(2,1,8,1),(2,1,9,0),(2,2,0,8),(2,2,1,7),(2,2,2,6),(2,2,3,5),(2,2,4,4),(2,2,5,3),(2,2,6,2),(2,2,7,1),(2,2,8,0),(2,3,0,7),(2,3,1,6),(2,3,2,5),(2,3,3,4),(2,3,4,3),(2,3,5,2),(2,3,6,1),(2,3,7,0),(2,4,0,6),(2,4,1,5),(2,4,2,4),(2,4,3,3),(2,4,4,2),(2,4,5,1),(2,4,6,0),(2,5,0,5),(2,5,1,4),(2,5,2,3),(2,5,3,2),(2,5,4,1),(2,5,5,0),(2,6,0,4),(2,6,1,3),(2,6,2,2),(2,6,3,1),(2,6,4,0),(2,7,0,3),(2,7,1,2),(2,7,2,1),(2,7,3,0),(2,8,0,2),(2,8,1,1),(2,8,2,0),(2,9,0,1),(2,9,1,0),(3,0,0,9),(3,0,1,8),(3,0,2,7),(3,0,3,6),(3,0,4,5),(3,0,5,4),(3,0,6,3),(3,0,7,2),(3,0,8,1),(3,0,9,0),(3,1,0,8),(3,1,1,7),(3,1,2,6),(3,1,3,5),(3,1,4,4),(3,1,5,3),(3,1,6,2),(3,1,7,1),(3,1,8,0),(3,2,0,7),(3,2,1,6),(3,2,2,5),(3,2,3,4),(3,2,4,3),(3,2,5,2),(3,2,6,1),(3,2,7,0),(3,3,0,6),(3,3,1,5),(3,3,2,4),(3,3,3,3),(3,3,4,2),(3,3,5,1),(3,3,6,0),(3,4,0,5),(3,4,1,4),(3,4,2,3),(3,4,3,2),(3,4,4,1),(3,4,5,0),(3,5,0,4),(3,5,1,3),(3,5,2,2),(3,5,3,1),(3,5,4,0),(3,6,0,3),(3,6,1,2),(3,6,2,1),(3,6,3,0),(3,7,0,2),(3,7,1,1),(3,7,2,0),(3,8,0,1),(3,8,1,0),(3,9,0,0),(4,0,0,8),(4,0,1,7),(4,0,2,6),(4,0,3,5),(4,0,4,4),(4,0,5,3),(4,0,6,2),(4,0,7,1),(4,0,8,0),(4,1,0,7),(4,1,1,6),(4,1,2,5),(4,1,3,4),(4,1,4,3),(4,1,5,2),(4,1,6,1),(4,1,7,0),(4,2,0,6),(4,2,1,5),(4,2,2,4),(4,2,3,3),(4,2,4,2),(4,2,5,1),(4,2,6,0),(4,3,0,5),(4,3,1,4),(4,3,2,3),(4,3,3,2),(4,3,4,1),(4,3,5,0),(4,4,0,4),(4,4,1,3),(4,4,2,2),(4,4,3,1),(4,4,4,0),(4,5,0,3),(4,5,1,2),(4,5,2,1),(4,5,3,0),(4,6,0,2),(4,6,1,1),(4,6,2,0),(4,7,0,1),(4,7,1,0),(4,8,0,0),(5,0,0,7),(5,0,1,6),(5,0,2,5),(5,0,3,4),(5,0,4,3),(5,0,5,2),(5,0,6,1),(5,0,7,0),(5,1,0,6),(5,1,1,5),(5,1,2,4),(5,1,3,3),(5,1,4,2),(5,1,5,1),(5,1,6,0),(5,2,0,5),(5,2,1,4),(5,2,2,3),(5,2,3,2),(5,2,4,1),(5,2,5,0),(5,3,0,4),(5,3,1,3),(5,3,2,2),(5,3,3,1),(5,3,4,0),(5,4,0,3),(5,4,1,2),(5,4,2,1),(5,4,3,0),(5,5,0,2),(5,5,1,1),(5,5,2,0),(5,6,0,1),(5,6,1,0),(5,7,0,0),(6,0,0,6),(6,0,1,5),(6,0,2,4),(6,0,3,3),(6,0,4,2),(6,0,5,1),(6,0,6,0),(6,1,0,5),(6,1,1,4),(6,1,2,3),(6,1,3,2),(6,1,4,1),(6,1,5,0),(6,2,0,4),(6,2,1,3),(6,2,2,2),(6,2,3,1),(6,2,4,0),(6,3,0,3),(6,3,1,2),(6,3,2,1),(6,3,3,0),(6,4,0,2),(6,4,1,1),(6,4,2,0),(6,5,0,1),(6,5,1,0),(6,6,0,0),(7,0,0,5),(7,0,1,4),(7,0,2,3),(7,0,3,2),(7,0,4,1),(7,0,5,0),(7,1,0,4),(7,1,1,3),(7,1,2,2),(7,1,3,1),(7,1,4,0),(7,2,0,3),(7,2,1,2),(7,2,2,1),(7,2,3,0),(7,3,0,2),(7,3,1,1),(7,3,2,0),(7,4,0,1),(7,4,1,0),(7,5,0,0)]
def cwsMLit : List (Nat × Nat × Nat × Nat) := [(0,0,6,4),(0,0,7,3),(0,0,8,2),(0,1,5,4),(0,1,6,3),(0,1,7,2),(0,1,8,1),(0,2,4,4),(0,2,5,3),(0,2,6,2),(0,2,7,1),(0,2,8,0),(0,3,3,4),(0,3,4,3),(0,3,5,2),(0,3,6,1),(0,3,7,0),(0,4,2,4),(0,4,3,3),(0,4,4,2),(0,4,5,1),(0,4,6,0),(0,5,1,4),(0,5,2,3),(0,5,3,2),(0,5,4,1),(0,5,5,0),(0,6,0,4),(0,6,1,3),(0,6,2,2),(0,6,3,1),(0,6,4,0),(0,7,0,3),(0,7,1,2),(0,7,2,1),(0,7,3,0),(0,8,0,2),(0,8,1,1),(0,8,2,0),(1,0,5,4),(1,0,6,3),(1,0,7,2),(1,0,8,1),(1,1,4,4),(1,1,5,3),(1,1,6,2),(1,1,7,1),(1,1,8,0),(1,2,3,4),(1,2,4,3),(1,2,5,2),(1,2,6,1),(1,2,7,0),(1,3,2,4),(1,3,3,3),(1,3,4,2),(1,3,5,1),(1,3,6,0),(1,4,1,4),(1,4,2,3),(1,4,3,2),(1,4,4,1),(1,4,5,0),(1,5,0,4),(1,5,1,3),(1,5,2,2),(1,5,3,1),(1,5,4,0),(1,6,0,3),(1,6,1,2),(1,6,2,1),(1,6,3,0),(1,7,0,2),(1,7,1,1),(1,7,2,0),(1,8,0,1),(1,8,1,0),(2,0,4,4),(2,0,5,3),(2,0,6,2),(2,0,7,1),(2,0,8,0),(2,1,3,4),(2,1,4,3),(2,1,5,2),(2,1,6,1),(2,1,7,0),(2,2,2,4),(2,2,3,3),(2,2,4,2),(2,2,5,1),(2,2,6,0),(2,3,1,4),(2,3,2,3),(2,3,3,2),(2,3,4,1),(2,3,5,0),(2,4,0,4),(2,4,1,3),(2,4,2,2),(2,4,3,1),(2,4,4,0),(2,5,0,3),(2,5,1,2),(2,5,2,1),(2,5,3,0),(2,6,0,2),(2,6,1,1),(2,6,2,0),(2,7,0,1),(2,7,1,0),(2,8,0,0),(3,0,3,4),(3,0,4,3),(3,0,5,2),(3,0,6,1),(3,0,7,0),(3,1,2,4),(3,1,3,3),(3,1,4,2),(3,1,5,1),(3,1,6,0),(3,2,1,4),(3,2,2,3),(3,2,3,2),(3,2,4,1),(3,2,5,0),(3,3,0,4),(3,3,1,3),(3,3,2,2),(3,3,3,1),(3,3,4,0),(3,4,0,3),(3,4,1,2),(3,4,2,1),(3,4,3,0),(3,5,0,2),(3,5,1,1),(3,5,2,0),(3,6,0,1),(3,6,1,0),(3,7,0,0),(4,0,2,4),(4,0,3,3),(4,0,4,2),(4,0,5,1),(4,0,6,0),(4,1,1,4),(4,1,2,3),(4,1,3,2),(4,1,4,1),(4,1,5,0),(4,2,0,4),(4,2,1,3),(4,2,2,2),(4,2,3,1),(4,2,4,0),(4,3,0,3),(4,3,1,2),(4,3,2,1),(4,3,3,0),(4,4,0,2),(4,4,1,1),(4,4,2,0),(4,5,0,1),(4,5,1,0),(4,6,0,0),(5,0,1,4),(5,0,2,3),(5,0,3,2),(5,0,4,1),(5,0,5,0),(5,1,0,4),(5,1,1,3),(5,1,2,2),(5,1,3,1),(5,1,4,0),(5,2,0,3),(5,2,1,2),(5,2,2,1),(5,2,3,0),(5,3,0,2),(5,3,1,1),(5,3,2,0),(5,4,0,1),(5,4,1,0),(5,5,0,0),(6,0,0,4),(6,0,1,3),(6,0,2,2),(6,0,3,1),(6,0,4,0),(6,1,0,3),(6,1,1,2),(6,1,2,1),(6,1,3,0),(6,2,0,2),(6,2,1,1),(6,2,2,0),(6,3,0,1),(6,3,1,0),(6,4,0,0),(7,0,0,3),(7,0,1,2),(7,0,2,1),(7,0,3,0),(7,1,0,2),(7,1,1,1),(7,1,2,0),(7,2,0,1),(7,2,1,0),(7,3,0,0)]
def cws0ByE0Lit : List (List (Nat × Nat × Nat × Nat)) := [
  [(0,0,2,10),(0,0,3,9),(0,0,4,8),(0,0,5,7),(0,0,6,6),(0,0,7,5),(0,0,8,4),(0,0,9,3),(0,0,10,2),(0,1,1,10),(0,1,2,9),(0,1,3,8),(0,1,4,7),(0,1,5,6),(0,1,6,5),(0,1,7,4),(0,1,8,3),(0,1,9,2),(0,1,10,1),(0,2,0,10),(0,2,1,9),(0,2,2,8),(0,2,3,7),(0,2,4,6),(0,2,5,5),(0,2,6,4),(0,2,7,3),(0,2,8,2),(0,2,9,1),(0,2,10,0),(0,3,0,9),(0,3,1,8),(0,3,2,7),(0,3,3,6),(0,3,4,5),(0,3,5,4),(0,3,6,3),(0,3,7,2),(0,3,8,1),(0,3,9,0),(0,4,0,8),(0,4,1,7),(0,4,2,6),(0,4,3,5),(0,4,4,4),(0,4,5,3),(0,4,6,2),(0,4,7,1),(0,4,8,0),(0,5,0,7),(0,5,1,6),(0,5,2,5),(0,5,3,4),(0,5,4,3),(0,5,5,2),(0,5,6,1),(0,5,7,0),(0,6,0,6),(0,6,1,5),(0,6,2,4),(0,6,3,3),(0,6,4,2),(0,6,5,1),(0,6,6,0),(0,7,0,5),(0,7,1,4),(0,7,2,3),(0,7,3,2),(0,7,4,1),(0,7,5,0),(0,8,0,4),(0,8,1,3),(0,8,2,2),(0,8,3,1),(0,8,4,0),(0,9,0,3),(0,9,1,2),(0,9,2,1),(0,9,3,0)],
  [(1,0,1,10),(1,0,2,9),(1,0,3,8),(1,0,4,7),(1,0,5,6),(1,0,6,5),(1,0,7,4),(1,0,8,3),(1,0,9,2),(1,0,10,1),(1,1,0,10),(1,1,1,9),(1,1,2,8),(1,1,3,7),(1,1,4,6),(1,1,5,5),(1,1,6,4),(1,1,7,3),(1,1,8,2),(1,1,9,1),(1,1,10,0),(1,2,0,9),(1,2,1,8),(1,2,2,7),(1,2,3,6),(1,2,4,5),(1,2,5,4),(1,2,6,3),(1,2,7,2),(1,2,8,1),(1,2,9,0),(1,3,0,8),(1,3,1,7),(1,3,2,6),(1,3,3,5),(1,3,4,4),(1,3,5,3),(1,3,6,2),(1,3,7,1),(1,3,8,0),(1,4,0,7),(1,4,1,6),(1,4,2,5),(1,4,3,4),(1,4,4,3),(1,4,5,2),(1,4,6,1),(1,4,7,0),(1,5,0,6),(1,5,1,5),(1,5,2,4),(1,5,3,3),(1,5,4,2),(1,5,5,1),(1,5,6,0),(1,6,0,5),(1,6,1,4),(1,6,2,3),(1,6,3,2),(1,6,4,1),(1,6,5,0),(1,7,0,4),(1,7,1,3),(1,7,2,2),(1,7,3,1),(1,7,4,0),(1,8,0,3),(1,8,1,2),(1,8,2,1),(1,8,3,0),(1,9,0,2),(1,9,1,1),(1,9,2,0)],
  [(2,0,0,10),(2,0,1,9),(2,0,2,8),(2,0,3,7),(2,0,4,6),(2,0,5,5),(2,0,6,4),(2,0,7,3),(2,0,8,2),(2,0,9,1),(2,0,10,0),(2,1,0,9),(2,1,1,8),(2,1,2,7),(2,1,3,6),(2,1,4,5),(2,1,5,4),(2,1,6,3),(2,1,7,2),(2,1,8,1),(2,1,9,0),(2,2,0,8),(2,2,1,7),(2,2,2,6),(2,2,3,5),(2,2,4,4),(2,2,5,3),(2,2,6,2),(2,2,7,1),(2,2,8,0),(2,3,0,7),(2,3,1,6),(2,3,2,5),(2,3,3,4),(2,3,4,3),(2,3,5,2),(2,3,6,1),(2,3,7,0),(2,4,0,6),(2,4,1,5),(2,4,2,4),(2,4,3,3),(2,4,4,2),(2,4,5,1),(2,4,6,0),(2,5,0,5),(2,5,1,4),(2,5,2,3),(2,5,3,2),(2,5,4,1),(2,5,5,0),(2,6,0,4),(2,6,1,3),(2,6,2,2),(2,6,3,1),(2,6,4,0),(2,7,0,3),(2,7,1,2),(2,7,2,1),(2,7,3,0),(2,8,0,2),(2,8,1,1),(2,8,2,0),(2,9,0,1),(2,9,1,0)],
  [(3,0,0,9),(3,0,1,8),(3,0,2,7),(3,0,3,6),(3,0,4,5),(3,0,5,4),(3,0,6,3),(3,0,7,2),(3,0,8,1),(3,0,9,0),(3,1,0,8),(3,1,1,7),(3,1,2,6),(3,1,3,5),(3,1,4,4),(3,1,5,3),(3,1,6,2),(3,1,7,1),(3,1,8,0),(3,2,0,7),(3,2,1,6),(3,2,2,5),(3,2,3,4),(3,2,4,3),(3,2,5,2),(3,2,6,1),(3,2,7,0),(3,3,0,6),(3,3,1,5),(3,3,2,4),(3,3,3,3),(3,3,4,2),(3,3,5,1),(3,3,6,0),(3,4,0,5),(3,4,1,4),(3,4,2,3),(3,4,3,2),(3,4,4,1),(3,4,5,0),(3,5,0,4),(3,5,1,3),(3,5,2,2),(3,5,3,1),(3,5,4,0),(3,6,0,3),(3,6,1,2),(3,6,2,1),(3,6,3,0),(3,7,0,2),(3,7,1,1),(3,7,2,0),(3,8,0,1),(3,8,1,0),(3,9,0,0)],
  [(4,0,0,8),(4,0,1,7),(4,0,2,6),(4,0,3,5),(4,0,4,4),(4,0,5,3),(4,0,6,2),(4,0,7,1),(4,0,8,0),(4,1,0,7),(4,1,1,6),(4,1,2,5),(4,1,3,4),(4,1,4,3),(4,1,5,2),(4,1,6,1),(4,1,7,0),(4,2,0,6),(4,2,1,5),(4,2,2,4),(4,2,3,3),(4,2,4,2),(4,2,5,1),(4,2,6,0),(4,3,0,5),(4,3,1,4),(4,3,2,3),(4,3,3,2),(4,3,4,1),(4,3,5,0),(4,4,0,4),(4,4,1,3),(4,4,2,2),(4,4,3,1),(4,4,4,0),(4,5,0,3),(4,5,1,2),(4,5,2,1),(4,5,3,0),(4,6,0,2),(4,6,1,1),(4,6,2,0),(4,7,0,1),(4,7,1,0),(4,8,0,0)],
  [(5,0,0,7),(5,0,1,6),(5,0,2,5),(5,0,3,4),(5,0,4,3),(5,0,5,2),(5,0,6,1),(5,0,7,0),(5,1,0,6),(5,1,1,5),(5,1,2,4),(5,1,3,3),(5,1,4,2),(5,1,5,1),(5,1,6,0),(5,2,0,5),(5,2,1,4),(5,2,2,3),(5,2,3,2),(5,2,4,1),(5,2,5,0),(5,3,0,4),(5,3,1,3),(5,3,2,2),(5,3,3,1),(5,3,4,0),(5,4,0,3),(5,4,1,2),(5,4,2,1),(5,4,3,0),(5,5,0,2),(5,5,1,1),(5,5,2,0),(5,6,0,1),(5,6,1,0),(5,7,0,0)],
  [(6,0,0,6),(6,0,1,5),(6,0,2,4),(6,0,3,3),(6,0,4,2),(6,0,5,1),(6,0,6,0),(6,1,0,5),(6,1,1,4),(6,1,2,3),(6,1,3,2),(6,1,4,1),(6,1,5,0),(6,2,0,4),(6,2,1,3),(6,2,2,2),(6,2,3,1),(6,2,4,0),(6,3,0,3),(6,3,1,2),(6,3,2,1),(6,3,3,0),(6,4,0,2),(6,4,1,1),(6,4,2,0),(6,5,0,1),(6,5,1,0),(6,6,0,0)],
  [(7,0,0,5),(7,0,1,4),(7,0,2,3),(7,0,3,2),(7,0,4,1),(7,0,5,0),(7,1,0,4),(7,1,1,3),(7,1,2,2),(7,1,3,1),(7,1,4,0),(7,2,0,3),(7,2,1,2),(7,2,2,1),(7,2,3,0),(7,3,0,2),(7,3,1,1),(7,3,2,0),(7,4,0,1),(7,4,1,0),(7,5,0,0)]
]
def cwsMByE0Lit : List (List (Nat × Nat × Nat × Nat)) := [
  [(0,0,6,4),(0,0,7,3),(0,0,8,2),(0,1,5,4),(0,1,6,3),(0,1,7,2),(0,1,8,1),(0,2,4,4),(0,2,5,3),(0,2,6,2),(0,2,7,1),(0,2,8,0),(0,3,3,4),(0,3,4,3),(0,3,5,2),(0,3,6,1),(0,3,7,0),(0,4,2,4),(0,4,3,3),(0,4,4,2),(0,4,5,1),(0,4,6,0),(0,5,1,4),(0,5,2,3),(0,5,3,2),(0,5,4,1),(0,5,5,0),(0,6,0,4),(0,6,1,3),(0,6,2,2),(0,6,3,1),(0,6,4,0),(0,7,0,3),(0,7,1,2),(0,7,2,1),(0,7,3,0),(0,8,0,2),(0,8,1,1),(0,8,2,0)],
  [(1,0,5,4),(1,0,6,3),(1,0,7,2),(1,0,8,1),(1,1,4,4),(1,1,5,3),(1,1,6,2),(1,1,7,1),(1,1,8,0),(1,2,3,4),(1,2,4,3),(1,2,5,2),(1,2,6,1),(1,2,7,0),(1,3,2,4),(1,3,3,3),(1,3,4,2),(1,3,5,1),(1,3,6,0),(1,4,1,4),(1,4,2,3),(1,4,3,2),(1,4,4,1),(1,4,5,0),(1,5,0,4),(1,5,1,3),(1,5,2,2),(1,5,3,1),(1,5,4,0),(1,6,0,3),(1,6,1,2),(1,6,2,1),(1,6,3,0),(1,7,0,2),(1,7,1,1),(1,7,2,0),(1,8,0,1),(1,8,1,0)],
  [(2,0,4,4),(2,0,5,3),(2,0,6,2),(2,0,7,1),(2,0,8,0),(2,1,3,4),(2,1,4,3),(2,1,5,2),(2,1,6,1),(2,1,7,0),(2,2,2,4),(2,2,3,3),(2,2,4,2),(2,2,5,1),(2,2,6,0),(2,3,1,4),(2,3,2,3),(2,3,3,2),(2,3,4,1),(2,3,5,0),(2,4,0,4),(2,4,1,3),(2,4,2,2),(2,4,3,1),(2,4,4,0),(2,5,0,3),(2,5,1,2),(2,5,2,1),(2,5,3,0),(2,6,0,2),(2,6,1,1),(2,6,2,0),(2,7,0,1),(2,7,1,0),(2,8,0,0)],
  [(3,0,3,4),(3,0,4,3),(3,0,5,2),(3,0,6,1),(3,0,7,0),(3,1,2,4),(3,1,3,3),(3,1,4,2),(3,1,5,1),(3,1,6,0),(3,2,1,4),(3,2,2,3),(3,2,3,2),(3,2,4,1),(3,2,5,0),(3,3,0,4),(3,3,1,3),(3,3,2,2),(3,3,3,1),(3,3,4,0),(3,4,0,3),(3,4,1,2),(3,4,2,1),(3,4,3,0),(3,5,0,2),(3,5,1,1),(3,5,2,0),(3,6,0,1),(3,6,1,0),(3,7,0,0)],
  [(4,0,2,4),(4,0,3,3),(4,0,4,2),(4,0,5,1),(4,0,6,0),(4,1,1,4),(4,1,2,3),(4,1,3,2),(4,1,4,1),(4,1,5,0),(4,2,0,4),(4,2,1,3),(4,2,2,2),(4,2,3,1),(4,2,4,0),(4,3,0,3),(4,3,1,2),(4,3,2,1),(4,3,3,0),(4,4,0,2),(4,4,1,1),(4,4,2,0),(4,5,0,1),(4,5,1,0),(4,6,0,0)],
  [(5,0,1,4),(5,0,2,3),(5,0,3,2),(5,0,4,1),(5,0,5,0),(5,1,0,4),(5,1,1,3),(5,1,2,2),(5,1,3,1),(5,1,4,0),(5,2,0,3),(5,2,1,2),(5,2,2,1),(5,2,3,0),(5,3,0,2),(5,3,1,1),(5,3,2,0),(5,4,0,1),(5,4,1,0),(5,5,0,0)],
  [(6,0,0,4),(6,0,1,3),(6,0,2,2),(6,0,3,1),(6,0,4,0),(6,1,0,3),(6,1,1,2),(6,1,2,1),(6,1,3,0),(6,2,0,2),(6,2,1,1),(6,2,2,0),(6,3,0,1),(6,3,1,0),(6,4,0,0)],
  [(7,0,0,3),(7,0,1,2),(7,0,2,1),(7,0,3,0),(7,1,0,2),(7,1,1,1),(7,1,2,0),(7,2,0,1),(7,2,1,0),(7,3,0,0)]
]

theorem cws_lit_ok :
    ((cws0Lit == cwTuples 7 9 10 10 12) &&
     (cwsMLit == cwTuples 7 8 8 4 10) &&
     (cws0ByE0Lit == (List.range 8).map (fun e0 => cws0Lit.filter (fun w => w.1 == e0))) &&
     (cwsMByE0Lit == (List.range 8).map (fun e0 => cwsMLit.filter (fun w => w.1 == e0)))) = true := by
  decide +kernel

def addVecN : List Nat → List Nat → List Nat
  | a :: as, b :: bs => (a + b) :: addVecN as bs
  | _, _ => []

def subVecN : List Nat → List Nat → List Nat
  | a :: as, b :: bs => (a - b) :: subVecN as bs
  | _, _ => []

def scaleVecN (c : Nat) : List Nat → List Nat
  | [] => []
  | a :: as => (c * a) :: scaleVecN c as

def addScaledVecN (s : Nat) : List Nat → List Nat → List Nat
  | a :: as, b :: bs => (a + s * b) :: addScaledVecN s as bs
  | _, _ => []

def scalePows (wt base : Nat) : Nat → List Nat
  | 0 => [wt]
  | n + 1 => wt :: scalePows (wt * base) base n

def addScalePows (wt base : Nat) : List Nat → List Nat
  | [] => []
  | a :: as => (a + wt) :: addScalePows (wt * base) base as

def allZeroN : List Nat → Bool
  | [] => true
  | a :: as => a == 0 && allZeroN as

def binomConvFast : Nat → List Nat → List Nat → List Nat
  | 0, a0 :: _, b0 :: _ => [a0 * b0]
  | 1, a0 :: a1 :: _, b0 :: b1 :: _ => [a0 * b0, a0 * b1 + a1 * b0]
  | 2, a0 :: a1 :: a2 :: _, b0 :: b1 :: b2 :: _ =>
    [a0 * b0, a0 * b1 + a1 * b0, a0 * b2 + 2 * a1 * b1 + a2 * b0]
  | 3, a0 :: a1 :: a2 :: a3 :: _, b0 :: b1 :: b2 :: b3 :: _ =>
    [a0 * b0, a0 * b1 + a1 * b0, a0 * b2 + 2 * a1 * b1 + a2 * b0,
     a0 * b3 + 3 * a1 * b2 + 3 * a2 * b1 + a3 * b0]
  | 4, a0 :: a1 :: a2 :: a3 :: a4 :: _, b0 :: b1 :: b2 :: b3 :: b4 :: _ =>
    [a0 * b0, a0 * b1 + a1 * b0, a0 * b2 + 2 * a1 * b1 + a2 * b0,
     a0 * b3 + 3 * a1 * b2 + 3 * a2 * b1 + a3 * b0,
     a0 * b4 + 4 * a1 * b3 + 6 * a2 * b2 + 4 * a3 * b1 + a4 * b0]
  | 5, a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: _, b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: _ =>
    [a0 * b0, a0 * b1 + a1 * b0, a0 * b2 + 2 * a1 * b1 + a2 * b0,
     a0 * b3 + 3 * a1 * b2 + 3 * a2 * b1 + a3 * b0,
     a0 * b4 + 4 * a1 * b3 + 6 * a2 * b2 + 4 * a3 * b1 + a4 * b0,
     a0 * b5 + 5 * a1 * b4 + 10 * a2 * b3 + 10 * a3 * b2 + 5 * a4 * b1 + a5 * b0]
  | 6, a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: _, b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: _ =>
    [a0 * b0, a0 * b1 + a1 * b0, a0 * b2 + 2 * a1 * b1 + a2 * b0,
     a0 * b3 + 3 * a1 * b2 + 3 * a2 * b1 + a3 * b0,
     a0 * b4 + 4 * a1 * b3 + 6 * a2 * b2 + 4 * a3 * b1 + a4 * b0,
     a0 * b5 + 5 * a1 * b4 + 10 * a2 * b3 + 10 * a3 * b2 + 5 * a4 * b1 + a5 * b0,
     a0 * b6 + 6 * a1 * b5 + 15 * a2 * b4 + 20 * a3 * b3 + 15 * a4 * b2 + 6 * a5 * b1 + a6 * b0]
  | _, _, _ => []

def shiftC0FastN (oMax c0 : Nat) (vec : List Nat) : List Nat :=
  if c0 == 0 then vec
  else
    let c1 := c0; let c2 := c1 * c1; let c3 := c2 * c1
    let c4 := c3 * c1; let c5 := c4 * c1; let c6 := c5 * c1
    match oMax, vec with
    | 0, [v0] => [v0]
    | 1, [v0, v1] => [v0, v1 + c1 * v0]
    | 2, [v0, v1, v2] => [v0, v1 + c1 * v0, v2 + 2 * c1 * v1 + c2 * v0]
    | 3, [v0, v1, v2, v3] =>
      [v0, v1 + c1 * v0, v2 + 2 * c1 * v1 + c2 * v0,
       v3 + 3 * c1 * v2 + 3 * c2 * v1 + c3 * v0]
    | 4, [v0, v1, v2, v3, v4] =>
      [v0, v1 + c1 * v0, v2 + 2 * c1 * v1 + c2 * v0,
       v3 + 3 * c1 * v2 + 3 * c2 * v1 + c3 * v0,
       v4 + 4 * c1 * v3 + 6 * c2 * v2 + 4 * c3 * v1 + c4 * v0]
    | 5, [v0, v1, v2, v3, v4, v5] =>
      [v0, v1 + c1 * v0, v2 + 2 * c1 * v1 + c2 * v0,
       v3 + 3 * c1 * v2 + 3 * c2 * v1 + c3 * v0,
       v4 + 4 * c1 * v3 + 6 * c2 * v2 + 4 * c3 * v1 + c4 * v0,
       v5 + 5 * c1 * v4 + 10 * c2 * v3 + 10 * c3 * v2 + 5 * c4 * v1 + c5 * v0]
    | 6, [v0, v1, v2, v3, v4, v5, v6] =>
      [v0, v1 + c1 * v0, v2 + 2 * c1 * v1 + c2 * v0,
       v3 + 3 * c1 * v2 + 3 * c2 * v1 + c3 * v0,
       v4 + 4 * c1 * v3 + 6 * c2 * v2 + 4 * c3 * v1 + c4 * v0,
       v5 + 5 * c1 * v4 + 10 * c2 * v3 + 10 * c3 * v2 + 5 * c4 * v1 + c5 * v0,
       v6 + 6 * c1 * v5 + 15 * c2 * v4 + 20 * c3 * v3 + 15 * c4 * v2 + 6 * c5 * v1 + c6 * v0]
    | _, _ => vec

def cnt01 (r0 r1 rem : Nat) : Nat :=
  if r0 == 0 || r1 == 0 then 0
  else
    let lo := (rem + 1) - r1
    let hi := min rem (r0 - 1)
    if lo ≤ hi then hi + 1 - lo else 0

def combineSides (v1 v2 oMax : Nat) (p1 p2 : Nat × List Nat) (b1 b2 : Bool) : List Nat :=
  if (b2 && v1 > 0) || (b1 && v2 > 0) then List.replicate (oMax + 1) 0
  else if b2 && b1 then (p1.1 * p2.1) :: List.replicate oMax 0
  else if b2 then scaleVecN p1.1 p2.2
  else if b1 then scaleVecN p2.1 p1.2
  else binomConvFast oMax p1.2 p2.2

/-! ### `ds = 0` Pure-`Nat` Evaluator -/

def evalDs0SideN (pf : Pf4) (D0 D1 D2 D3 N : Nat) (cws : List (Nat × Nat × Nat × Nat))
    (v oMax mh : Nat) : List Nat :=
  let b0 := (mh &&& 1) != 0
  let b1 := (mh &&& 2) != 0
  let b2 := (mh &&& 4) != 0
  let b3 := (mh &&& 8) != 0
  if v == 0 && b1 && b2 && b3 then N :: List.replicate oMax 0
  else if b1 && b2 && b3 then
    let pfD0 := PairDPKSplitData.listGet [] pf D0
    let s := cws.foldl (fun acc w =>
      let p0 := if b0 then PairDPKSplitData.listGet [] pf w.1 else pfD0
      let cV := PairDPKSplitData.listGetN (PairDPKSplitData.listGet [] (PairDPKSplitData.listGet [] p0 w.2.1) w.2.2.1) w.2.2.2
      acc + cV ^ v) 0
    s :: List.replicate oMax 0
  else
    let z := List.replicate (oMax + 1) 0
    let pfD0 := PairDPKSplitData.listGet [] pf D0
    cws.foldl (fun acc w =>
      let p0 := if b0 then PairDPKSplitData.listGet [] pf w.1 else pfD0
      let p1 := PairDPKSplitData.listGet [] p0 (if b1 then w.2.1 else D1)
      let p2 := PairDPKSplitData.listGet [] p1 (if b2 then w.2.2.1 else D2)
      let wt := if v == 0 then 1 else (PairDPKSplitData.listGetN p2 (if b3 then w.2.2.2 else D3)) ^ v
      if wt == 0 then acc
      else
        let d1 := if b1 then 0 else 4 * PairDPKSplitData.listGetN (PairDPKSplitData.listGet [] (PairDPKSplitData.listGet [] p0 D1) D2) D3
        let d2 := if b2 then 0 else 2 * PairDPKSplitData.listGetN (PairDPKSplitData.listGet [] p1 D2) D3
        let d3 := if b3 then 0 else PairDPKSplitData.listGetN p2 D3
        addScalePows wt (d1 + d2 + d3) acc) z

def evalDs0Nat (pf : Pf4) (D0 D1 D2 D3 N : Nat) (cws : List (Nat × Nat × Nat × Nat))
    (v1 v2 oMax : Nat) : List (List Nat) :=
  let z0 := List.replicate (oMax + 1) 0
  let f1 := (List.range 16).map fun mh =>
    if ((mh &&& 1) != 0) && v2 > 0 then z0 else evalDs0SideN pf D0 D1 D2 D3 N cws v1 oMax mh
  let f2 :=
    if v1 == v2 then f1
    else (List.range 16).map fun mh =>
      if ((mh &&& 1) != 0) && v1 > 0 then z0 else evalDs0SideN pf D0 D1 D2 D3 N cws v2 oMax mh
  (List.range 16).flatMap fun m1h =>
    let b1 := (m1h &&& 1) != 0
    let h1 := PairDPKSplitData.listGet z0 f1 m1h
    (List.range 16).map fun m2h =>
      let b2 := (m2h &&& 1) != 0
      let h2 := PairDPKSplitData.listGet z0 f2 m2h
      combineSides v1 v2 oMax (N, h1) (N, h2) b1 b2

/-! ### `ds = 1` Pure-`Nat` Evaluator (`pfGrid`-Collapsed `mh ∈ {0,1,2,4}`) -/

def evalDs1SidePf (pf : Pf4) (D1 D2 D3 v oMax e0 r0 mh : Nat) : Nat × List Nat :=
  let z := List.replicate (oMax + 1) 0
  if r0 == 0 then (0, z)
  else
    let p0 := PairDPKSplitData.listGet [] pf e0
    let q0 := PairDPKSplitData.listGet [] pf r0
    let cnt := PairDPKSplitData.listGetN (PairDPKSplitData.listGet [] (PairDPKSplitData.listGet [] q0 D1) D2) D3
    if cnt == 0 then (0, z)
    else if mh == 0 then
      let cV := PairDPKSplitData.listGetN (PairDPKSplitData.listGet [] (PairDPKSplitData.listGet [] p0 D1) D2) D3
      let wt := cnt * (cV ^ v)
      (cnt, if wt == 0 then z else scalePows wt (3 * cV) oMax)
    else if mh == 1 then
      let rec goE1 (p0s q0s : List (List (List Nat))) (prevQ : Nat) (acc : List Nat) : List Nat :=
        match p0s, q0s with
        | p1 :: p0r, q1 :: q0r =>
          let curQ := PairDPKSplitData.listGetN (PairDPKSplitData.listGet [] q1 D2) D3
          let wt := curQ - prevQ
          let acc' :=
            if wt == 0 then acc
            else
              let cV := PairDPKSplitData.listGetN (PairDPKSplitData.listGet [] p1 D2) D3
              let wv := wt * (cV ^ v)
              if wv == 0 then acc else addScalePows wv (3 * cV) acc
          goE1 p0r q0r curQ acc'
        | _, _ => acc
      (cnt, goE1 p0 q0.tail 0 z)
    else if mh == 2 then
      let p1 := PairDPKSplitData.listGet [] p0 D1
      let q1 := PairDPKSplitData.listGet [] q0 D1
      let rec goE2 (p1s q1s : List (List Nat)) (prevQ : Nat) (acc : List Nat) : List Nat :=
        match p1s, q1s with
        | p2 :: p1r, q2 :: q1r =>
          let curQ := PairDPKSplitData.listGetN q2 D3
          let wt := curQ - prevQ
          let acc' :=
            if wt == 0 then acc
            else
              let cV := PairDPKSplitData.listGetN p2 D3
              let wv := wt * (cV ^ v)
              if wv == 0 then acc else addScalePows wv cV acc
          goE2 p1r q1r curQ acc'
        | _, _ => acc
      (cnt, goE2 p1 q1.tail 0 z)
    else
      let p1 := PairDPKSplitData.listGet [] p0 D1
      let p2 := PairDPKSplitData.listGet [] p1 D2
      let q2 := PairDPKSplitData.listGet [] (PairDPKSplitData.listGet [] q0 D1) D2
      let d2 := 2 * PairDPKSplitData.listGetN p2 D3
      let sumV : Nat :=
        if v == 0 then cnt
        else
          let rec goE3 (ps qs : List Nat) (prevQ acc : Nat) : Nat :=
            match ps, qs with
            | cV :: pr, curQ :: qr =>
              let wt := curQ - prevQ
              goE3 pr qr curQ (if wt == 0 then acc else acc + wt * (cV ^ v))
            | _, _ => acc
          goE3 p2 q2.tail 0 0
      (cnt, if sumV == 0 then z else scalePows sumV d2 oMax)

def evalDs1ForE0Fast (pf : Pf4) (D0 D1 D2 D3 : Nat) (byE0 : List (List (Nat × Nat × Nat × Nat)))
    (v oMax e0 mh : Nat) : (Nat × List Nat) × (Nat × List Nat) :=
  let z := List.replicate (oMax + 1) 0
  if mh == 0 || mh == 1 || mh == 2 || mh == 4 then
    let rHi := if e0 == D0 then D0 else e0 + 1
    let rLo := if e0 == D0 then 0 else e0
    (evalDs1SidePf pf D1 D2 D3 v oMax e0 rHi mh,
     evalDs1SidePf pf D1 D2 D3 v oMax e0 rLo mh)
  else
    let b1 := (mh &&& 1) != 0
    let b2 := (mh &&& 2) != 0
    let b3 := (mh &&& 4) != 0
    let p0 := PairDPKSplitData.listGet [] pf e0
    if v == 0 && b2 && b3 then
      let cHi := PairDPKSplitData.listGetN (PairDPKSplitData.listGet [] (PairDPKSplitData.listGet [] (PairDPKSplitData.listGet [] pf (if e0 == D0 then D0 else e0 + 1)) D1) D2) D3
      let cLo := if e0 == D0 || e0 == 0 then 0 else PairDPKSplitData.listGetN (PairDPKSplitData.listGet [] (PairDPKSplitData.listGet [] p0 D1) D2) D3
      ((cHi, cHi :: List.replicate oMax 0), (cLo, cLo :: List.replicate oMax 0))
    else if b2 && b3 then
      let p1D1 := PairDPKSplitData.listGet [] p0 D1
      let stepB (cnt s : Nat) (ws : List (Nat × Nat × Nat × Nat)) : Nat × Nat :=
        ws.foldl (fun ⟨c, a⟩ w =>
          let p1 := if b1 then PairDPKSplitData.listGet [] p0 w.2.1 else p1D1
          let cV := PairDPKSplitData.listGetN (PairDPKSplitData.listGet [] p1 w.2.2.1) w.2.2.2
          (c + 1, a + cV ^ v)) (cnt, s)
      if e0 == D0 then
        let ⟨c, s⟩ := byE0.foldl (fun ⟨c, a⟩ ws => stepB c a ws) (0, 0)
        ((c, s :: List.replicate oMax 0), (0, z))
      else
        let rec goD0 (w0 : Nat) (bks : List (List (Nat × Nat × Nat × Nat))) (prev : Nat × Nat) :=
          match bks with
          | [] => ((prev.1, prev.2 :: List.replicate oMax 0), (prev.1, prev.2 :: List.replicate oMax 0))
          | ws :: rest =>
            if w0 == e0 then
              let cur := stepB prev.1 prev.2 ws
              ((cur.1, cur.2 :: List.replicate oMax 0), (prev.1, prev.2 :: List.replicate oMax 0))
            else goD0 (w0 + 1) rest (stepB prev.1 prev.2 ws)
        goD0 0 byE0 (0, 0)
    else
      let stepBucket (cnt : Nat) (acc : List Nat) (ws : List (Nat × Nat × Nat × Nat)) : Nat × List Nat :=
        ws.foldl (fun ⟨c, a⟩ w =>
          let p1 := PairDPKSplitData.listGet [] p0 w.2.1
          let p2 := PairDPKSplitData.listGet [] p1 (if b2 then w.2.2.1 else D2)
          let wt := if v == 0 then 1 else (PairDPKSplitData.listGetN p2 (if b3 then w.2.2.2 else D3)) ^ v
          let a' :=
            if wt == 0 then a
            else
              let dv := if b2 then PairDPKSplitData.listGetN p2 D3 else 2 * PairDPKSplitData.listGetN p2 D3
              addScalePows wt dv a
          (c + 1, a')) (cnt, acc)
      if e0 == D0 then
        let res := byE0.foldl (fun ⟨c, a⟩ ws => stepBucket c a ws) (0, z)
        (res, (0, z))
      else
        let rec go (w0 : Nat) (bks : List (List (Nat × Nat × Nat × Nat))) (prev : Nat × List Nat) :=
          match bks with
          | [] => (prev, prev)
          | ws :: rest =>
            if w0 == e0 then (stepBucket prev.1 prev.2 ws, prev)
            else go (w0 + 1) rest (stepBucket prev.1 prev.2 ws)
        go 0 byE0 (0, z)

def evalDs1Nat (pf : Pf4) (D0 D1 D2 D3 N : Nat) (byE0 : List (List (Nat × Nat × Nat × Nat)))
    (v1 v2 oMax : Nat) : List (List Nat) :=
  let z0 := List.replicate (oMax + 1) 0
  let t0 : List (List Nat) :=
    let s1 := (List.range 8).map fun mh =>
      if ((mh &&& 1) != 0) && v2 > 0 then (0, z0) else (evalDs1ForE0Fast pf D0 D1 D2 D3 byE0 v1 oMax D0 mh).1
    let s2 :=
      if v1 == v2 then s1
      else (List.range 8).map fun mh =>
        if ((mh &&& 1) != 0) && v1 > 0 then (0, z0) else (evalDs1ForE0Fast pf D0 D1 D2 D3 byE0 v2 oMax D0 mh).1
    let c0 := 8 * N
    (List.range 8).flatMap fun m1h =>
      let b1 := (m1h &&& 1) != 0
      let p1 := PairDPKSplitData.listGet (0, z0) s1 m1h
      (List.range 8).map fun m2h =>
        let b2 := (m2h &&& 1) != 0
        let p2 := PairDPKSplitData.listGet (0, z0) s2 m2h
        shiftC0FastN oMax c0 (combineSides v1 v2 oMax p1 p2 b1 b2)
  let init1 : List (List Nat) := List.replicate 64 z0
  let t1 : List (List Nat) := (List.range D0).foldl (fun acc e0 =>
    let s1 := (List.range 8).map fun mh =>
      if ((mh &&& 1) != 0) && v2 > 0 then ((0, z0), (0, z0)) else evalDs1ForE0Fast pf D0 D1 D2 D3 byE0 v1 oMax e0 mh
    let s2 :=
      if v1 == v2 then s1
      else (List.range 8).map fun mh =>
        if ((mh &&& 1) != 0) && v1 > 0 then ((0, z0), (0, z0)) else evalDs1ForE0Fast pf D0 D1 D2 D3 byE0 v2 oMax e0 mh
    let step := (List.range 8).flatMap fun m1h =>
      let b1 := (m1h &&& 1) != 0
      let ⟨p1c, p1p⟩ := PairDPKSplitData.listGet ((0, z0), (0, z0)) s1 m1h
      (List.range 8).map fun m2h =>
        let b2 := (m2h &&& 1) != 0
        if (b2 && v1 > 0) || (b1 && v2 > 0) then z0
        else
          let ⟨p2c, p2p⟩ := PairDPKSplitData.listGet ((0, z0), (0, z0)) s2 m2h
          let addN := combineSides v1 v2 oMax p1c p2c b1 b2
          if e0 == 0 then addN else subVecN addN (combineSides v1 v2 oMax p1p p2p b1 b2)
    (List.zip acc step).map fun ⟨a, b⟩ => addVecN a b) init1
  t0 ++ t1

/-! ### `ds = 2` Pure-`Nat` Evaluator -/

def evalDs2SideN (D2 D3 E v oMax : Nat)
    (p1 : List (List Nat)) (q1 : List (List Nat)) (r0 r1 mh : Nat) : Nat × List Nat :=
  let cnt := PairDPKSplitData.listGetN (PairDPKSplitData.listGet [] q1 D2) D3
  if cnt == 0 then (0, List.replicate (oMax + 1) 0)
  else if mh == 0 then
    let cV := PairDPKSplitData.listGetN (PairDPKSplitData.listGet [] p1 D2) D3
    let wt := cnt * (cV ^ v)
    (cnt, if wt == 0 then List.replicate (oMax + 1) 0 else scalePows wt cV oMax)
  else if mh == 1 then
    let rec goM1 (p1s q1s : List (List Nat)) (prevQ : Nat) (acc : List Nat) : List Nat :=
      match p1s, q1s with
      | p2 :: p1r, q2 :: q1r =>
        let curQ := PairDPKSplitData.listGetN q2 D3
        let wt := curQ - prevQ
        let acc' :=
          if wt == 0 then acc
          else
            let cV := PairDPKSplitData.listGetN p2 D3
            let wv := wt * (cV ^ v)
            if wv == 0 then acc else addScalePows wv cV acc
        goM1 p1r q1r curQ acc'
      | _, _ => acc
    (cnt, goM1 p1 q1.tail 0 (List.replicate (oMax + 1) 0))
  else if mh == 2 then
    if v == 0 then (cnt, cnt :: List.replicate oMax 0)
    else
      let p2 := PairDPKSplitData.listGet [] p1 D2
      let q2 := PairDPKSplitData.listGet [] q1 D2
      let rec goM2 (ps qs : List Nat) (prevQ acc : Nat) : Nat :=
        match ps, qs with
        | cV :: pr, curQ :: qr =>
          let wt := curQ - prevQ
          goM2 pr qr curQ (if wt == 0 then acc else acc + wt * (cV ^ v))
        | _, _ => acc
      (cnt, goM2 p2 q2.tail 0 0 :: List.replicate oMax 0)
  else
    if v == 0 then (cnt, cnt :: List.replicate oMax 0)
    else
      let rec go2 (e2 : Nat) (p1s : List (List Nat)) (acc : Nat) : Nat :=
        if e2 == D2 || e2 > E then acc
        else match p1s with
        | [] => acc
        | p2 :: p1r =>
          let rem2 := E - e2
          let rec go3 (e3 : Nat) (ps : List Nat) (a3 : Nat) : Nat :=
            if e3 == D3 || e3 > rem2 then a3
            else match ps with
            | [] => a3
            | cV :: pr =>
              let wt := cnt01 r0 r1 (rem2 - e3)
              go3 (e3 + 1) pr (if wt == 0 then a3 else a3 + wt * (cV ^ v))
          go2 (e2 + 1) p1r (go3 0 p2 acc)
      (cnt, go2 0 p1 0 :: List.replicate oMax 0)

def evalDs2Nat (pf : Pf4) (D0 D1 D2 D3 E N : Nat) (v1 v2 oMax : Nat) : List (List Nat) :=
  let z0 := List.replicate (oMax + 1) 0
  (List.range 4).flatMap fun mu =>
    let b0 := (mu &&& 1) != 0
    let b1m := (mu &&& 2) != 0
    let e0s := if b0 then List.range D0 else [D0]
    let e1s := if b1m then List.range D1 else [D1]
    let init := List.replicate 16 z0
    e0s.foldl (fun acc0 e0 =>
      let p0 := PairDPKSplitData.listGet [] pf e0
      let c0_a := if b0 then 0 else 8 * N
      let c0_b := if b1m then 0 else 4 * PairDPKSplitData.listGetN (PairDPKSplitData.listGet [] (PairDPKSplitData.listGet [] p0 D1) D2) D3
      let c0 := c0_a + c0_b
      let q0Hi := PairDPKSplitData.listGet [] pf (if b0 then e0 + 1 else D0)
      e1s.foldl (fun acc1 e1 =>
        let p1 := PairDPKSplitData.listGet [] p0 e1
        let mkT (s : Nat) : Option (Bool × Nat × Nat × List (List Nat)) :=
          if (s &&& mu) != s then none
          else
            let s0 := s &&& 1; let s1 := (s >>> 1) &&& 1
            if (b0 && s0 == 1 && e0 == 0) || (b1m && s1 == 1 && e1 == 0) then none
            else
              let r0 := if b0 then e0 + 1 - s0 else D0
              let r1 := if b1m then e1 + 1 - s1 else D1
              let q0 := if s0 == 1 then p0 else q0Hi
              let q1 := PairDPKSplitData.listGet [] q0 r1
              some (((s0 + s1) % 2 == 0), r0, r1, q1)
        let evalOne (r0 r1 : Nat) (q1 : List (List Nat)) :=
          let h1 := (List.range 4).map fun mh =>
            if ((mh &&& 1) != 0) && v2 > 0 then (0, z0) else evalDs2SideN D2 D3 E v1 oMax p1 q1 r0 r1 mh
          let h2 :=
            if v1 == v2 then h1
            else (List.range 4).map fun mh =>
              if ((mh &&& 1) != 0) && v1 > 0 then (0, z0) else evalDs2SideN D2 D3 E v2 oMax p1 q1 r0 r1 mh
          (h1, h2)
        let ts := (List.range 4).filterMap mkT
        let evalP := ts.filterMap fun ⟨isP, r0, r1, q1⟩ => if isP then some (evalOne r0 r1 q1) else none
        let evalN := ts.filterMap fun ⟨isP, r0, r1, q1⟩ => if !isP then some (evalOne r0 r1 q1) else none
        let step := (List.range 4).flatMap fun m1h =>
          let b1 := (m1h &&& 1) != 0
          (List.range 4).map fun m2h =>
            let b2 := (m2h &&& 1) != 0
            if (b2 && v1 > 0) || (b1 && v2 > 0) then z0
            else
              let sumL (es : List (List (Nat × List Nat) × List (Nat × List Nat))) :=
                es.foldl (fun a ⟨h1, h2⟩ =>
                  addVecN a (combineSides v1 v2 oMax
                    (PairDPKSplitData.listGet (0, z0) h1 m1h)
                    (PairDPKSplitData.listGet (0, z0) h2 m2h) b1 b2)) z0
              shiftC0FastN oMax c0 (subVecN (sumL evalP) (sumL evalN))
        (List.zip acc1 step).map fun ⟨a, b⟩ => addVecN a b) acc0) init

/-! ### `ds = 3` Pure-`Nat` Evaluator -/

def addQ2RowN (ct : Nat) : List Nat → Nat → List Nat → List Nat
  | curQ :: qr, prevQ, w :: wr =>
    let d := curQ - prevQ
    (if d == 0 then w else w + ct * d) :: addQ2RowN ct qr curQ wr
  | _, _, _ => []

def sumPowWtN (v : Nat) : List Nat → List Nat → Nat → Nat
  | cv :: pr, w :: wr, acc =>
    sumPowWtN v pr wr (if w == 0 then acc else acc + w * (cv ^ v))
  | _, _, acc => acc

def evalDs3StepN (D3 v1 v2 : Nat) (c0Zero : Bool) (c0p : List Nat)
    (p2 : List Nat) (qPos qNeg : List (List Nat))
    (acc : List Nat × List Nat × List Nat × List Nat) :
    List Nat × List Nat × List Nat × List Nat :=
  let need10 := (v2 == 0)
  let need01 := (v1 == 0)
  let need11 := (v1 == 0 && v2 == 0)
  let needW3 := (need10 && v1 > 0) || (need01 && v2 > 0)
  let z3 := if needW3 then List.replicate D3 0 else []
  let accList (qs : List (List Nat)) : Nat × List Nat :=
    qs.foldl (fun ⟨csq, w3⟩ q2 =>
      let ct := PairDPKSplitData.listGetN q2 D3
      if ct == 0 then (csq, w3)
      else (csq + ct * ct, if needW3 then addQ2RowN ct q2.tail 0 w3 else w3)) (0, z3)
  let ⟨cPos, wPos⟩ := accList qPos
  let ⟨cNeg, wNeg⟩ := accList qNeg
  let cntSq := cPos - cNeg
  if cntSq == 0 && !needW3 then acc
  else
    let ⟨a00, a01, a10, a11⟩ := acc
    let addC (s : Nat) (a : List Nat) : List Nat :=
      if s == 0 then a
      else if c0Zero then match a with | h :: t => (h + s) :: t | [] => []
      else addScaledVecN s a c0p
    let cV0 := PairDPKSplitData.listGetN p2 D3
    let a00' := addC (cntSq * (cV0 ^ (v1 + v2))) a00
    let a11' := if !need11 then a11 else addC cntSq a11
    let wt3 := if needW3 then subVecN wPos wNeg else []
    let a10' := if !need10 then a10 else addC (if v1 == 0 then cntSq else sumPowWtN v1 p2 wt3 0) a10
    let a01' := if !need01 then a01 else addC (if v2 == 0 then cntSq else sumPowWtN v2 p2 wt3 0) a01
    (a00', a01', a10', a11')

def evalDs3Nat (pf : Pf4) (D0 D1 D2 D3 N : Nat) (v1 v2 oMax : Nat) : List (List Nat) :=
  let z0 := List.replicate (oMax + 1) 0
  let pfD0 := PairDPKSplitData.listGet [] pf D0
  let pfPairs0 := List.zip pf pf.tail
  (List.range 8).flatMap fun mu =>
    let b0 := (mu &&& 1) != 0
    let b1m := (mu &&& 2) != 0
    let b2m := (mu &&& 4) != 0
    let init := (z0, z0, z0, z0)
    let lvl0 : List (List (List (List Nat)) × List (List (List (List Nat))) × List (List (List (List Nat)))) :=
      if !b0 then [(pfD0, [pfD0], [])]
      else
        (List.zip (List.range D0) pfPairs0).map fun ⟨e0, (qLo, qHi)⟩ =>
          if e0 == 0 then (qLo, [qHi], []) else (qLo, [qHi], [qLo])
    let ⟨r00, r01, r10, r11⟩ :=
      lvl0.foldl (fun acc0 ⟨p0, q0P, q0N⟩ =>
        let c0_0 := if b0 then 0 else 8 * N
        let c0_1 := if b1m then 0 else 4 * PairDPKSplitData.listGetN (PairDPKSplitData.listGet [] (PairDPKSplitData.listGet [] p0 D1) D2) D3
        let runE2 (c0 : Nat) (p1 : List (List Nat))
            (q1P q1N : List (List (List Nat))) (a1 : List Nat × List Nat × List Nat × List Nat) :=
          let c0Z := c0 == 0
          let c0p := if c0Z then [] else scalePows 1 c0 oMax
          if !b2m then
            let p2 := PairDPKSplitData.listGet [] p1 D2
            evalDs3StepN D3 v1 v2 c0Z c0p p2 (q1P.map (fun q => PairDPKSplitData.listGet [] q D2))
              (q1N.map (fun q => PairDPKSplitData.listGet [] q D2)) a1
          else
            let rec loop2 (e2 : Nat) (p1r : List (List Nat))
                (pL pH nL nH : List (List (List Nat)))
                (a2 : List Nat × List Nat × List Nat × List Nat) :=
              match p1r with
              | [] => a2
              | p2 :: p1next =>
                if e2 == D2 then a2
                else
                  let hd : List (List (List Nat)) → List (List Nat) := fun xs => xs.map (fun q => match q with | x :: _ => x | [] => [])
                  let q2P := if e2 == 0 then hd pH else hd pH ++ hd nL
                  let q2N := if e2 == 0 then hd nH else hd nH ++ hd pL
                  let a2' := evalDs3StepN D3 v1 v2 c0Z c0p p2 q2P q2N a2
                  loop2 (e2 + 1) p1next (pL.map List.tail) (pH.map List.tail) (nL.map List.tail) (nH.map List.tail) a2'
            loop2 0 p1 q1P (q1P.map List.tail) q1N (q1N.map List.tail) a1
        if !b1m then
          let p1 := PairDPKSplitData.listGet [] p0 D1
          let q1P := q0P.map (fun q => PairDPKSplitData.listGet [] q D1)
          let q1N := q0N.map (fun q => PairDPKSplitData.listGet [] q D1)
          let c0_2 := if b2m then 0 else 2 * PairDPKSplitData.listGetN (PairDPKSplitData.listGet [] p1 D2) D3
          runE2 (c0_0 + c0_1 + c0_2) p1 q1P q1N acc0
        else
          let rec loop1 (e1 : Nat) (p0r : List (List (List Nat)))
              (pL pH nL nH : List (List (List (List Nat))))
              (a1 : List Nat × List Nat × List Nat × List Nat) :=
            match p0r with
            | [] => a1
            | p1 :: p0next =>
              if e1 == D1 then a1
              else
                let c0_2 := if b2m then 0 else 2 * PairDPKSplitData.listGetN (PairDPKSplitData.listGet [] p1 D2) D3
                let hd : List (List (List (List Nat))) → List (List (List Nat)) := fun xs => xs.map (fun q => match q with | x :: _ => x | [] => [])
                let q1P := if e1 == 0 then hd pH else hd pH ++ hd nL
                let q1N := if e1 == 0 then hd nH else hd nH ++ hd pL
                let a1' := runE2 (c0_0 + c0_1 + c0_2) p1 q1P q1N a1
                loop1 (e1 + 1) p0next (pL.map List.tail) (pH.map List.tail) (nL.map List.tail) (nH.map List.tail) a1'
          loop1 0 p0 q0P (q0P.map List.tail) q0N (q0N.map List.tail) acc0) init
    [r00, r01, r10, r11]

/-! ### `W`-Bucket Accumulation & Cross-Multiplied `2^256` Rounding Check -/

def pop4 (m : Nat) : Nat := (m &&& 1) + ((m >>> 1) &&& 1) + ((m >>> 2) &&& 1) + ((m >>> 3) &&& 1)

def parityFlat (ds : Nat) : List Bool :=
  let nMu := 1 <<< ds
  let nHi := 1 <<< (4 - ds)
  (List.range nMu).flatMap fun mu =>
    (List.range nHi).flatMap fun m1h =>
      (List.range nHi).map fun m2h =>
        (pop4 mu + pop4 m1h + pop4 m2h) % 2 == 0

def addAtN : List (List Nat) → Nat → Nat → List Nat → List (List Nat)
  | [], _, _, _ => []
  | x :: xs, 0, w, v => addScaledVecN w x v :: xs
  | x :: xs, n + 1, w, v => x :: addAtN xs n w v

def accumDsN (wDs : Nat) (bis : List Nat) (pars : List Bool) (vecs : List (List Nat))
    (acc : List (List Nat) × List (List Nat)) : List (List Nat) × List (List Nat) :=
  let rec go : List Nat → List Bool → List (List Nat) → List (List Nat) × List (List Nat) → List (List Nat) × List (List Nat)
    | bi :: br, isPos :: pr, v :: vr, (wp, wn) =>
      if bi == 59 || allZeroN v then go br pr vr (wp, wn)
      else if isPos then go br pr vr (addAtN wp bi wDs v, wn)
      else go br pr vr (wp, addAtN wn bi wDs v)
    | _, _, _, a => a
  go bis pars vecs acc

def checkFromT (is0 : Bool) (v1 v2 : Nat) (t0 t1 t2 t3 : List (List Nat)) : Bool :=
  let oMax := 6 - v1 - v2
  let N := if is0 then 402 else 212
  let p0 := parityFlat 0; let p1 := parityFlat 1; let p2 := parityFlat 2; let p3 := parityFlat 3
  let p14 := scalePows 1 14 Q_PAIR
  let aIdxs : List (Nat × Bool × Bool) :=
    if v1 == v2 then [(0, false, false), (1, false, true), (3, true, true)]
    else [(0, false, false), (1, false, true), (2, true, false), (3, true, true)]
  let zO := List.replicate (oMax + 1) 0
  let z59 := List.replicate 59 zO
  aIdxs.all fun ⟨aIdx, a1z, a2z⟩ =>
    let biDs := PairDPKSplitData.listGet [] blksIdxFlatLit aIdx
    let acc0 := accumDsN 8 (PairDPKSplitData.listGet [] biDs 0) p0 t0 (z59, z59)
    let acc1 := accumDsN 4 (PairDPKSplitData.listGet [] biDs 1) p1 t1 acc0
    let acc2 := accumDsN 2 (PairDPKSplitData.listGet [] biDs 2) p2 t2 acc1
    let ⟨wPos, wNeg⟩ := accumDsN 1 (PairDPKSplitData.listGet [] biDs 3) p3 t3 acc2
    (List.range (oMax + 1)).all fun o =>
      let rIdx := ksRowIdx v1 v2 o a1z a2z
      let refRow := PairDPKSplitData.listGet [] (if is0 then locSplitRows0 else locSplitRowsM) rIdx
      let baseDen := 15 * (N ^ (v1 + v2 + o + 2)) * (14 ^ o)
      (List.range (Q_PAIR + 1)).all fun u =>
        let dotW (ws : List (List Nat)) : Nat :=
          (List.zip ws pUFailTbl).foldl (fun acc ⟨wVec, pRow⟩ =>
            let wv := PairDPKSplitData.listGetN wVec o
            if wv == 0 then acc else acc + wv * PairDPKSplitData.listGetN pRow u) 0
        let pos := dotW wPos
        let neg := dotW wNeg
        let refVal := PairDPKSplitData.listGetN refRow u
        let den := baseDen * PairDPKSplitData.listGetN p14 u
        decide (pos * PUNIT ≤ neg * PUNIT + refVal * den)

def checkV1V2Nat (is0 : Bool) (v1 v2 : Nat) : Bool :=
  let oMax := 6 - v1 - v2
  let pf := if is0 then pfGrid0Lit else pfGridMLit
  let D0 := 8
  let D1 := if is0 then 10 else 9
  let D2 := if is0 then 11 else 9
  let D3 := if is0 then 11 else 5
  let E := if is0 then 12 else 10
  let N := if is0 then 402 else 212
  let cws := if is0 then cws0Lit else cwsMLit
  let byE0 := if is0 then cws0ByE0Lit else cwsMByE0Lit
  checkFromT is0 v1 v2
    (evalDs0Nat pf D0 D1 D2 D3 N cws v1 v2 oMax)
    (evalDs1Nat pf D0 D1 D2 D3 N byE0 v1 v2 oMax)
    (evalDs2Nat pf D0 D1 D2 D3 E N v1 v2 oMax)
    (evalDs3Nat pf D0 D1 D2 D3 N v1 v2 oMax)

end ShrincsGolfCandidate.M167_2832.PairDPKSplitGrids
