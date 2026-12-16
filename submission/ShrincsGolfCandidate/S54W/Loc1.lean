-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S54W.Project
import ShrincsGolfCandidate.S54W.Digits6
import ShrincsGolfCandidate.S54W.Head1
import ShrincsGolfCandidate.S2795.PairKTb
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
namespace Pair54.Wide
open Pair54.Local11.Fan
open P512G P512K
run_cmd do
  -- Only for generation. Select each packed cell once, then read the
  -- 64-bit digits at 29*x+z. The checks still compare the packed tables
  -- with the individual book values using the original rd.
  let packBooks := fun (books : List (ℕ × T2)) => tab 9 fun a => tab (29 - a) fun b =>
    let cells := books.map fun (w, t) => (w, get 0 (get [] t a) (if a < 8 then b else a+b))
    pk B7 ((ix (a+b)).map fun (x,z) =>
      let shift := 64 * (29*x+z)
      cells.foldl (fun s entry => s + entry.1 * ((entry.2 >>> shift) &&& (P64-1))) 0)
  let nt := Pair54.Head1.ranks
  let cp := [7,7,6,3]
  let B := Pair54.Head1.wide
  -- Head1 has already projected these ranks and checked the seven
  -- weight-specific tables. Reuse those exact digits in the packed rows.
  let R11 := Pair54.Head1.local1
  let DL1 := DLg 8 PRg R11
  let uJb := gnO 8 29 28 512 1 B P64 Q40 (wY 1382 1024) R11
  let uH4 := gnO 8 29 28 512 1 B P64 Q40 (wX 4 1229 3994) R11
  let uD4 := gnO 8 29 28 512 1 B P64 Q40 (wX 4 1229 1229) R11
  let uH2 := gnO 8 29 28 512 1 B P64 Q40 (wX 2 1229 3994) R11
  let uD2 := gnO 8 29 28 512 1 B P64 Q40 (wX 2 1229 1229) R11
  let uH1 := gnO 8 29 28 512 1 B P64 Q40 (wX 1 1229 3994) R11
  let uD1 := gnO 8 29 28 512 1 B P64 Q40 (wX 1 1229 1229) R11
  let uH12 := gnO 8 29 28 512 1 B P64 Q40 (wX 12 1229 3994) R11
  let uD12 := uD4
  let uH10 := gnO 8 29 28 512 1 B P64 Q40 (wX 10 1229 3994) R11
  let uD10 := uD2
  let uH9 := gnO 8 29 28 512 1 B P64 Q40 (wX 9 1229 3994) R11
  let uD9 := uD1
  let B10 := gTBComp nt cp 0
  let C10 := gTCComp nt cp 0
  let uS12 := gnSPairComp (wX 12 1229 1024) 12 0 DL1 []
  let uS10 := gnSPairComp (wX 10 1229 1024) 10 0 DL1 []
  let uS9 := gnSPairComp (wX 9 1229 1024) 9 0 DL1 []
  let uS8 := gnSPairComp (wY 1024 1058) 8 0 DL1 []
  let uT8 := gnTComp (wY 1024 1058) 8 0 B10 C10
  let uT12 := gnTComp (wX 12 1229 1024) 12 0 B10 C10
  let uT10 := gnTComp (wX 10 1229 1024) 10 0 B10 C10
  let uT9 := gnTComp (wX 9 1229 1024) 9 0 B10 C10
  let B11 := gTBComp nt cp 1
  let C11 := gTCComp nt cp 1
  let uS4 := gnSPairComp (wX 4 1229 1024) 4 1 DL1 []
  let uT4 := gnTComp (wX 4 1229 1024) 4 1 B11 C11
  let B12 := gTBComp nt cp 2
  let C12 := gTCComp nt cp 2
  let uS2 := gnSPairComp (wX 2 1229 1024) 2 2 DL1 []
  let uT2 := gnTComp (wX 2 1229 1024) 2 2 B12 C12
  let B13 := gTBComp nt cp 3
  let C13 := gTCComp nt cp 3
  let uS1 := gnSPairComp (wX 1 1229 1024) 1 3 DL1 []
  let uT1 := gnTComp (wX 1 1229 1024) 1 3 B13 C13
  let uJ := gnJ 8 29 28 512 B P64 Q40 (wY 1382 1024) PI R11
  addLit `KOr (r3 Pair54.Head1.uK2O)
  addLit `KVr (r3 Pair54.Head1.uK2V)
  addLit `KHr4 (r3 uH4)
  addLit `KDr4 (r3 uD4)
  addLit `KHr2 (r3 uH2)
  addLit `KDr2 (r3 uD2)
  addLit `KHr1 (r3 uH1)
  addLit `KDr1 (r3 uD1)
  addLit `KHr12 (r3 uH12)
  addLit `KDr12 (r3 uD12)
  addLit `KHr10 (r3 uH10)
  addLit `KDr10 (r3 uD10)
  addLit `KHr9 (r3 uH9)
  addLit `KDr9 (r3 uD9)
  addLit `Jr (rJ uJ uJb)
  Pair54.Digits6.emit64 `Kh0 (rH 3431 Pair54.Head1.uW0)
  Pair54.Digits6.emit64 `Kh1 (rH 4096 Pair54.Head1.uB0)
  Pair54.Digits6.emit64 `Kh2 (rH 4096 Pair54.Head1.uB1)
  Pair54.Digits6.emit64 `Kh3 (rH 4096 Pair54.Head1.uF0)
  Pair54.Digits6.emit64 `Kh4 (rH 4096 Pair54.Head1.uF1)
  addLit `T14r (packBooks [(4, uT4), (2, uT2), (1, uT1), (4, uT12), (2, uT10), (1, uT9)])
  addLit `T8r (packBooks [(1, uT8)])
  -- Store the same seven envelopes for the independent checks in WideEnd17.
  Pair54.Split.proofTable `squareBook8 uS8
  Pair54.Split.proofTable `squareBook4 uS4
  Pair54.Split.proofTable `squareBook2 uS2
  Pair54.Split.proofTable `squareBook1 uS1
  Pair54.Split.proofTable `squareBook12 uS12
  Pair54.Split.proofTable `squareBook10 uS10
  Pair54.Split.proofTable `squareBook9 uS9
  addLit `S14r (packBooks [(4, uS4), (2, uS2), (1, uS1), (4, uS12), (2, uS10), (1, uS9)])
  addLit `S8r (packBooks [(1, uS8)])
end Pair54.Wide
