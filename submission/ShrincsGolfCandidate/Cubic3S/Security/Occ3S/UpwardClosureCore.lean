import ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DPCore
import ShrincsGolfCandidate.Cubic3S.Security.Occ3S.Cert3D_5

/-!
# `Cubic3S` Pure-`Nat` `2^160`-Scaled Upward Closure Evaluator (`UpwardClosureCore.lean`, v8)

Bit-exact pure-`Nat` `2^160`-scaled implementation of the 100%-sound upward-closure upper bound
returning the triple `(0, t1, t_rest)` per load `q` (`r = 0` is never externally queried by
`CoverGT.ftsDigestCoveredGT`, so `t_r0 = 0` identically):
* `t1`: `E_k1` — unique closed block `(r, blk)` across `r ∈ {1..15}`, with `td[r-1] = b0 ∧ td[r] ≠ b1`
  (`7/64` factor) and independent `topS[nt] · botN2[nb]`.
* `t_rest`: `E_rest = E_close ∧ ¬ E_k1`, partitioned cleanly into:
  1. `E_sr3`: largest row `r**` with `≥ 3` closed blocks (`m ∈ {0, 1, 2}` closed blocks at `r** + 1`,
     exact witness-disjoint falling factorials),
  2. `E_sr2`: `¬ E_sr3` and largest row `r*` with `2` closed blocks (split cleanly into Case A `r*+1`
     unclosed, Case B `r*+1` closed, and a second `SameRow2` row `r*_2 < r*`, with exact `(4,4,2)`
     boosts and exact `gap ≤ 2` cluster minimums),
  3. `E_noSR2`: `¬ SameRow2` (`≤ 1` closed block per row) with `k ≥ 2` strictly decreasing closed rows
     `r_1 > r_2 > ... > r_k`, ordered witness factor `nextOrdNoSR2` (`q-6` / `q-12` strictly blocked
     only by adjacent rows `r_{j-1}` / `r_{j-2}`), and exact `gap ≤ 2` cluster minimums for `k = 2, 3, 4`
     plus `q / 2048` for `k ≥ 5`.

No `sorry`, no `native_decide`, no `bv_decide`.
-/

namespace ShrincsGolfCandidate.Cubic3S.Security.Occ3S.UpwardCore

open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.LocalMid (SCALE_160)
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DPCore

set_option maxRecDepth 65536
set_option maxHeartbeats 1500000

@[inline] def add160 (a b : Nat) : Nat := min SCALE_160 (a + b)
@[inline] def mulNat160 (c x : Nat) : Nat := min SCALE_160 (c * x)

/-- Falling-factorial bound `∏_{i=0}^{k-1} (q - i) / (2^sh)^k` in `2^160` ceiling scale (zero `Nat.div`). -/
def ubAllKHit160 (q k sh : Nat) : Nat :=
  if k == 0 then SCALE_160
  else if q < k then 0
  else
    let rec prodFall (i : Nat) (acc : Nat) : Nat :=
      match i with
      | 0 => acc
      | i' + 1 => prodFall i' (acc * (q - i'))
    let p := prodFall k 1
    let totSh := sh * k
    let v := if totSh ≤ 160 then p <<< (160 - totSh) else divCeilPow2 p (totSh - 160)
    min SCALE_160 v

/-- Top `kMid` mid rows (`0..kMid-1`) without leaf (`kMid = 0 => 1`, `kMid = 1 => Row 0`, `kMid ≥ 2 => 1D`). -/
def evalTop1D160 (ctx : Mat1D160) (bin8 : List (List Nat)) (kMid : Nat) : Nat :=
  if kMid == 0 then SCALE_160
  else
    let f1 : List Nat :=
      if kMid == 1 then List.replicate (ctx.q + 1) SCALE_160
      else
        let g2 := iterMat1D ctx (kMid - 2) (List.replicate (ctx.mc + 1) SCALE_160)
        (List.range (ctx.q + 1)).map fun v0 => evalRow01Local v0 (bin8.getD v0 []) g2
    let pQ := bin8.getD ctx.q []
    let rec goM0 (m0 : Nat) (ps : List Nat) (acc : Nat) : Nat :=
      match ps with
      | [] => div160 acc
      | pm0 :: ps' =>
        let val0 := evalRow01Local m0 (bin8.getD m0 []) f1
        goM0 (m0 + 1) ps' (acc + val0 * pm0)
    goM0 0 pQ 0

/-- Isolated-cluster 1D segment bound: `(56/64)·(0,0,1) + (7/64)·(0,1,0) + (1/64)·(1,0,0)`. -/
def evalSegIso160 (ctx : Mat1D160) (p512 : List Nat) (kMid : Nat) (hasLeaf : Bool) : Nat :=
  if kMid == 0 && !hasLeaf then SCALE_160
  else
    let s001 := evalSeg1D160 ctx p512 kMid hasLeaf 0 0 1
    let s010 := evalSeg1D160 ctx p512 kMid hasLeaf 0 1 0
    let s100 := evalSeg1D160 ctx p512 kMid hasLeaf 1 0 0
    min SCALE_160 (divCeilPow2 (56 * s001 + 7 * s010 + s100) 6)

/-- Ordered next-closed-row factor under `¬SameRow2` (`r_1 > r_2 > ... > r_k`):
    - `fFar`: `r_j ≤ r_{j-1} - 3` (`15 * 64` choices, `8` hits from `q`),
    - `fAdj1`: `r_j = r_{j-1} - 1` (`8` block choices, `7` hits from `q - 6`),
    - `fAdj2`: `r_j = r_{j-1} - 2` (`64` block choices, `7` hits from `q - 6`),
    - `fBoth`: `r_j = r_{j-1} - 1` and `r_{j-2} = r_{j-1} + 1` (`8` block choices, `6` hits from `q - 12`). -/
def nextOrdNoSR2 (q kPrev : Nat) : Nat :=
  let fFar  := mulNat160 (15 * 64) (ubAllKHit160 q 8 9)
  let fAdj1 := if kPrev ≥ 1 ∧ q ≥ 6 then mulNat160 8  (ubAllKHit160 (q - 6) 7 9) else 0
  let fAdj2 := if kPrev ≥ 1 ∧ q ≥ 6 then mulNat160 64 (ubAllKHit160 (q - 6) 7 9) else 0
  let fBoth := if kPrev ≥ 2 ∧ q ≥ 12 then mulNat160 8 (ubAllKHit160 (q - 12) 6 9) else 0
  add160 (add160 fFar fAdj1) (add160 fAdj2 fBoth)

/-- Complete pure-`Nat` `2^160` upward-closure upper bound at load `q`, returning `(0, t1, t_rest)`. -/
def evalUpwardQ160 (q : Nat) : Nat × Nat × Nat :=
  let ctx := mkMat1D160 q 20 16
  let bin8 := mkBinTable q 3
  let p512 := binomPtsPow2 q 9
  let topS   := (List.range 16).map fun l => evalTop1D160 ctx bin8 l
  let botN2  := (List.range 16).map fun l => evalSeg1D160 ctx p512 l true  0 0 1
  let midIso := (List.range 16).map fun l => evalSegIso160 ctx p512 l false
  let botIso := (List.range 16).map fun l => evalSegIso160 ctx p512 l true
  let midB2  := (List.range 16).map fun l => evalSeg1D160 ctx p512 l false 2 2 2
  let botB2  := (List.range 16).map fun l => evalSeg1D160 ctx p512 l true  2 2 2
  let midB3  := (List.range 16).map fun l => evalSeg1D160 ctx p512 l false 3 3 3
  let botB3  := (List.range 16).map fun l => evalSeg1D160 ctx p512 l true  3 3 3
  let midB4  := (List.range 16).map fun l => evalSeg1D160 ctx p512 l false 4 4 2
  let botB4  := (List.range 16).map fun l => evalSeg1D160 ctx p512 l true  4 4 2
  let qLf160 := min SCALE_160 (divCeilPow2 ((min q 2048) <<< 160) 11)

  -- (1) E_k1: unique closed block `(r, blk)` across `r ∈ {1..15}` (`7/64` only!)
  let p8 := ubAllKHit160 q 8 9
  let t1 := (List.range 15).foldl (fun acc idx =>
    let r := idx + 1
    let nt := if r ≥ 3 then r - 2 else 0
    let nb := 15 - r
    let term := min SCALE_160 (divCeilPow2 (7 * mul160 (topS.getD nt SCALE_160) (botN2.getD nb SCALE_160)) 6)
    add160 acc (mul160 (mulNat160 64 p8) term)) 0

  -- (2) E_sr3: largest row `r**` with `≥ 3` closed blocks
  let pSr3_0 := mulNat160 (15 * 41664) (ubAllKHit160 q 24 9)
  let pSr4_0 := mulNat160 (15 * 635376) (ubAllKHit160 q 32 9)
  let wcSr3_0 := (List.range 14).foldl (fun acc a =>
    max acc (mul160 (topS.getD a SCALE_160) (botB3.getD (13 - a) SCALE_160))) 0
  let fExtSr3 := add160 (mulNat160 (15 * 64) (ubAllKHit160 q 8 9))
                        (if q ≥ 24 then mulNat160 (3 * 64 * 56) (ubAllKHit160 (q - 24) 5 9) else 0)
  let tSr3_0 := add160 (mul160 pSr4_0 qLf160)
                       (add160 (mul160 pSr3_0 wcSr3_0) (mul160 (mul160 pSr3_0 fExtSr3) qLf160))
  let pSr3_1 :=
    if q ≥ 6 then
      let inner := add160
        (add160 (mulNat160 56    (ubAllKHit160 (q - 6) 21 9))
                (mulNat160 1568  (ubAllKHit160 (q - 6) 22 9)))
        (add160 (mulNat160 12320 (ubAllKHit160 (q - 6) 23 9))
                (mulNat160 27720 (ubAllKHit160 (q - 6) 24 9)))
      mul160 (mulNat160 (14 * 64 * 28) (ubAllKHit160 q 6 9)) inner
    else 0
  let pSr3_2 :=
    if q ≥ 12 then
      mul160 (mulNat160 (14 * 2016 * 784) (ubAllKHit160 q 12 9))
             (mulNat160 41664 (ubAllKHit160 (q - 12) 18 9))
    else 0
  let tSr3 := add160 tSr3_0 (mul160 (add160 pSr3_1 pSr3_2) qLf160)

  -- (3) E_sr2: `¬ E_sr3` and largest row `r*` with `2` closed blocks
  let pSrA := mulNat160 (15 * 2016) (ubAllKHit160 q 16 9)
  let u7 := ubAllKHit160 q 7 9
  let pSrB1 := if q ≥ 7 then mul160 (mulNat160 (14 * 64 * 8) u7) (mulNat160 28 (ubAllKHit160 (q - 7) 14 9)) else 0
  let pSrB2 := if q ≥ 7 then mul160 (mulNat160 (14 * 64 * 8) u7) (mulNat160 2016 (ubAllKHit160 (q - 7) 15 9)) else 0
  let pSrB := add160 pSrB1 pSrB2

  -- Second SameRow2 row `r*_2 < r*`
  let fR3B :=
    if q ≥ 14 then
      mul160 (mulNat160 (64 * 56) (ubAllKHit160 (q - 14) 5 9))
             (add160 (mulNat160 28  (ubAllKHit160 (q - 5) 14 9))
                     (mulNat160 448 (ubAllKHit160 (q - 5) 15 9)))
    else 0
  let fR3 := add160 (mulNat160 2016 (ubAllKHit160 q 16 9)) fR3B
  let fSr2Far := add160 (add160 pSrA pSrB) fR3
  let fSr2A := add160 fSr2Far (if q ≥ 16 then mulNat160 (2 * 2016 * 784)  (ubAllKHit160 (q - 16) 12 9) else 0)
  let fSr2B := add160 fSr2Far (if q ≥ 14 then mulNat160 (2 * 2016 * 3136) (ubAllKHit160 (q - 14) 10 9) else 0)
  let tSrTwo := mul160 (add160 (mul160 pSrA fSr2A) (mul160 pSrB fSr2B)) qLf160

  -- Single SameRow2 row `r*`: Case A (`r*+1` unclosed) and Case B (`r*+1` closed)
  let fExt1A := add160 (mulNat160 (15 * 64) (ubAllKHit160 q 8 9))
                       (if q ≥ 16 then mulNat160 (3 * 64 * 28) (ubAllKHit160 (q - 16) 6 9) else 0)
  let fExt2A := add160
    (add160 fExt1A (if q ≥ 21 then mulNat160 (3 * 64 * 56) (ubAllKHit160 (q - 21) 5 9) else 0))
    (add160 (if q ≥ 6 then mulNat160 72 (ubAllKHit160 (q - 6) 7 9) else 0)
            (if q ≥ 12 then mulNat160 8 (ubAllKHit160 (q - 12) 6 9) else 0))
  let fExtB := add160
    (add160 (mulNat160 (15 * 64) (ubAllKHit160 q 8 9))
            (if q ≥ 21 then mulNat160 (64 * 56) (ubAllKHit160 (q - 21) 5 9) else 0))
    (add160 (if q ≥ 14 then mulNat160 (64 * 28) (ubAllKHit160 (q - 14) 6 9) else 0)
            (add160 (if q ≥ 6 then mulNat160 72 (ubAllKHit160 (q - 6) 7 9) else 0)
                    (if q ≥ 12 then mulNat160 8 (ubAllKHit160 (q - 12) 6 9) else 0)))

  let wcSrA0 := (List.range 14).foldl (fun acc a =>
    max acc (mul160 (topS.getD a SCALE_160) (botB2.getD (13 - a) SCALE_160))) 0
  let wcSrA1a := (List.range 11).foldl (fun acc a =>
    (List.range (11 - a)).foldl (fun acc2 b =>
      max acc2 (mul160 (mul160 (topS.getD a SCALE_160) (midB4.getD b SCALE_160))
        (botB4.getD (10 - a - b) SCALE_160))) acc) 0
  let wcSrA1 := (List.range 12).foldl (fun acc a =>
    max acc (mul160 (topS.getD a SCALE_160) (botB4.getD (11 - a) SCALE_160))) wcSrA1a
  let wcSrA2a := (List.range 8).foldl (fun acc a =>
    (List.range (8 - a)).foldl (fun acc2 b =>
      (List.range (8 - a - b)).foldl (fun acc3 c =>
        max acc3 (mul160 (mul160 (mul160 (topS.getD a SCALE_160) (midB4.getD b SCALE_160))
          (midB4.getD c SCALE_160)) (botB4.getD (7 - a - b - c) SCALE_160))) acc2) acc) 0
  let wcSrA2b := (List.range 9).foldl (fun acc a =>
    (List.range (9 - a)).foldl (fun acc2 b =>
      max acc2 (mul160 (mul160 (topS.getD a SCALE_160) (midB4.getD b SCALE_160))
        (botB4.getD (8 - a - b) SCALE_160))) acc) wcSrA2a
  let wcSrA2 := (List.range 10).foldl (fun acc a =>
    max acc (mul160 (topS.getD a SCALE_160) (botB4.getD (9 - a) SCALE_160))) wcSrA2b

  let pSrA1 := mul160 pSrA fExt1A
  let pSrA2 := mul160 pSrA1 fExt2A
  let pSrA3 := mul160 pSrA2 fExt2A
  let tSrA := add160 (add160 (mul160 pSrA wcSrA0) (mul160 pSrA1 wcSrA1))
                     (add160 (mul160 pSrA2 wcSrA2) (mul160 pSrA3 qLf160))

  let wcSrB0 := (List.range 13).foldl (fun acc a =>
    max acc (mul160 (topS.getD a SCALE_160) (botB3.getD (12 - a) SCALE_160))) 0
  let pSrB1e := mul160 pSrB fExtB
  let pSrB2e := mul160 pSrB1e fExtB
  let tSrB := add160 (add160 (mul160 pSrB wcSrB0) (mul160 pSrB1e wcSrA2)) (mul160 pSrB2e qLf160)
  let tSr2 := add160 tSrTwo (add160 tSrA tSrB)

  -- (4) E_noSR2 (`k ≥ 2`, ordered `r_1 > ... > r_k`, exact `gap ≤ 2` minimums!)
  let c1 := nextOrdNoSR2 q 0
  let c2 := mul160 c1 (nextOrdNoSR2 q 1)
  let c3 := mul160 c2 (nextOrdNoSR2 q 2)
  let c4 := mul160 c3 (nextOrdNoSR2 q 3)
  let c5 := mul160 c4 (nextOrdNoSR2 q 4)

  let wc2a := (List.range 11).foldl (fun acc a =>
    (List.range (11 - a)).foldl (fun acc2 b =>
      max acc2 (mul160 (mul160 (topS.getD a SCALE_160) (midIso.getD b SCALE_160))
        (botIso.getD (10 - a - b) SCALE_160))) acc) 0
  let wc2 := (List.range 12).foldl (fun acc a =>
    max acc (mul160 (topS.getD a SCALE_160) (botB2.getD (11 - a) SCALE_160))) wc2a
  let t2 := mul160 c2 wc2

  let wc3a := (List.range 8).foldl (fun acc a =>
    (List.range (8 - a)).foldl (fun acc2 b =>
      (List.range (8 - a - b)).foldl (fun acc3 c =>
        max acc3 (mul160 (mul160 (mul160 (topS.getD a SCALE_160) (midIso.getD b SCALE_160))
          (midIso.getD c SCALE_160)) (botIso.getD (7 - a - b - c) SCALE_160))) acc2) acc) 0
  let wc3b := (List.range 9).foldl (fun acc a =>
    (List.range (9 - a)).foldl (fun acc2 b =>
      let v1 := mul160 (mul160 (topS.getD a SCALE_160) (midB2.getD b SCALE_160)) (botIso.getD (8 - a - b) SCALE_160)
      let v2 := mul160 (mul160 (topS.getD a SCALE_160) (midIso.getD b SCALE_160)) (botB2.getD (8 - a - b) SCALE_160)
      max acc2 (max v1 v2)) acc) wc3a
  let wc3 := (List.range 10).foldl (fun acc a =>
    max acc (mul160 (topS.getD a SCALE_160) (botB3.getD (9 - a) SCALE_160))) wc3b
  let t3 := mul160 c3 wc3

  let wc4a := (List.range 5).foldl (fun acc a =>
    (List.range (5 - a)).foldl (fun acc2 b =>
      (List.range (5 - a - b)).foldl (fun acc3 c =>
        (List.range (5 - a - b - c)).foldl (fun acc4 d =>
          max acc4 (mul160 (mul160 (mul160 (mul160 (topS.getD a SCALE_160) (midIso.getD b SCALE_160))
            (midIso.getD c SCALE_160)) (midIso.getD d SCALE_160))
            (botIso.getD (4 - a - b - c - d) SCALE_160))) acc3) acc2) acc) 0
  let wc4b := (List.range 6).foldl (fun acc a =>
    (List.range (6 - a)).foldl (fun acc2 b =>
      (List.range (6 - a - b)).foldl (fun acc3 c =>
        let d := 5 - a - b - c
        let v1 := mul160 (mul160 (mul160 (topS.getD a SCALE_160) (midB2.getD b SCALE_160)) (midIso.getD c SCALE_160)) (botIso.getD d SCALE_160)
        let v2 := mul160 (mul160 (mul160 (topS.getD a SCALE_160) (midIso.getD b SCALE_160)) (midB2.getD c SCALE_160)) (botIso.getD d SCALE_160)
        let v3 := mul160 (mul160 (mul160 (topS.getD a SCALE_160) (midIso.getD b SCALE_160)) (midIso.getD c SCALE_160)) (botB2.getD d SCALE_160)
        max acc3 (max v1 (max v2 v3))) acc2) acc) wc4a
  let wc4c := (List.range 7).foldl (fun acc a =>
    (List.range (7 - a)).foldl (fun acc2 b =>
      max acc2 (mul160 (mul160 (topS.getD a SCALE_160) (midB3.getD b SCALE_160))
        (botB3.getD (6 - a - b) SCALE_160))) acc) wc4b
  let wc4 := (List.range 8).foldl (fun acc a =>
    max acc (mul160 (topS.getD a SCALE_160) (botB3.getD (7 - a) SCALE_160))) wc4c
  let t4 := mul160 c4 wc4
  let t5 := mul160 c5 qLf160
  let tRest := add160 (add160 tSr3 tSr2) (add160 (add160 t2 t3) (add160 t4 t5))
  (0, t1, tRest)

end ShrincsGolfCandidate.Cubic3S.Security.Occ3S.UpwardCore
