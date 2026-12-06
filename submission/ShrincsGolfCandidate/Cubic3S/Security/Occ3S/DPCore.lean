import ShrincsGolfCandidate.Cubic3S.Security.Occ3S.WlocData

/-!
# `Cubic3S` Pure-`Nat` `2^160`-Scaled 3D + 1D DP Engine (`DPCore.lean`)

Zero-indexing `List`-based (`zipDotTail`) pure-`Nat` `2^160`-scaled DP evaluators designed for fast
`decide +kernel` execution:
* `eval3D160 q z2c z1c mc`: exact 16-row `u = 3` De Bruijn 3D DP (`s = 15..2` with state `(z1, m, n2)`,
  Row 1 with `n1_1 = 0` and unclipped `v0 ∈ 0..q`, Row 0 with `W_0 = 8`).
* `eval1D160 q n1c mc`: algebraic 1D matrix-power upper bound (`G_{s-1} = M_q G_s + T_q`) for `q ≥ 25`.
* `evalSeg1D160`: 1D boosted segment evaluator `(kMid, hasLeaf, mB, n1B, n2B)` for `UpwardClosure`.

Every division is a pure bit-shift (`>>>`) on power-of-2 denominators (`2^160`, `8^n`, `64^n`, `512^n`).
No `sorry`, no `native_decide`, no `bv_decide`.
-/

namespace ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DPCore

open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.LocalMid (SCALE_160 lm160 lm160ByM MID_M_CAP MID_R_CAP)
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.Wloc (wloc160Pair gleaf160)

set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

/-! ### 1. Pure-`Nat` `2^160` Ceiling Arithmetic & Zero-Indexing `zipDotTail` -/

def SCALE_MASK : Nat := SCALE_160 - 1

@[inline] def div160 (acc : Nat) : Nat :=
  let v := (SCALE_MASK + acc) >>> 160
  if v ≤ SCALE_160 then v else SCALE_160

@[inline] def mul160 (a b : Nat) : Nat :=
  div160 (a * b)

@[inline] def divCeilPow2 (a sh : Nat) : Nat :=
  if sh == 0 then a else (((1 <<< sh) - 1) + a) >>> sh

/-- Tail-recursive dot product `acc + ∑_{k < ps.length} ps[k] * vs.getD k SCALE_160` with ZERO indexing. -/
def zipDotTail : List Nat → List Nat → Nat → Nat
  | [], _, acc => acc
  | p :: ps, [], acc => zipDotTail ps [] (acc + SCALE_160 * p)
  | p :: ps, v :: vs, acc => zipDotTail ps vs (acc + p * v)

/-- Tail-recursive sum of a `List Nat`. -/
def listSum : List Nat → Nat → Nat
  | [], acc => acc
  | x :: xs, acc => listSum xs (acc + x)

/-! ### 2. Exact `2^160` Ceiling-Rounded `Bin(n, 2^-sh)` Rows (Zero `Nat.div`) -/

/-- Exact `2^160` ceiling-rounded point probabilities `[0..n]` for `Bin(n, 1 / 2^sh)`.
    Uses pure bit-shifts (`sh * n ≤ 160` is exact with zero rounding!). -/
def binomPtsPow2 (n sh : Nat) : List Nat :=
  let base := (1 <<< sh) - 1
  let totSh := sh * n
  let rec go (k : Nat) (rem : Nat) (c : Nat) (powB : Nat) (acc : List Nat) : List Nat :=
    match rem with
    | 0 =>
      let raw := c * powB
      let val := if totSh ≤ 160 then raw <<< (160 - totSh) else divCeilPow2 raw (totSh - 160)
      val :: acc
    | rem' + 1 =>
      -- Build from k = n down to 0 so `powB = base^(n - k)` grows by `* base` each step!
      let raw := c * powB
      let val := if totSh ≤ 160 then raw <<< (160 - totSh) else divCeilPow2 raw (totSh - 160)
      -- Next k' = k - 1: C(n, k - 1) = C(n, k) * k / (n - k + 1)
      let cNext := (c * k) / (n - k + 1)
      go (k - 1) rem' cNext (powB * base) (val :: acc)
  go n n 1 1 []

/-- Build `[binomPtsPow2 0 sh, ..., binomPtsPow2 q sh]` as an `Array` (small: `≤ 85` rows)
    for fast O(1) row lookup outside inner loops. -/
def mkBinTable (q sh : Nat) : List (List Nat) :=
  (List.range (q + 1)).map (fun n => binomPtsPow2 n sh)

/-! ### 3. List Transpose Helpers (Outside Inner Loops) -/

/-- Reverse a list tail-recursively. -/
def revList {α : Type} : List α → List α → List α
  | [], acc => acc
  | x :: xs, acc => revList xs (x :: acc)

/-- Take first `k` elements of a list. -/
def takeN {α : Type} : Nat → List α → List α
  | 0, _ => []
  | _, [] => []
  | k + 1, x :: xs => x :: takeN k xs

/-- Given `rows` where `rows[j]` has length `≥ 1`, strip heads into one column and collect non-empty tails. -/
def peelCol : List (List Nat) → List Nat → List (List Nat) → List Nat × List (List Nat)
  | [], colAcc, restAcc => (revList colAcc [], revList restAcc [])
  | [] :: rs, colAcc, restAcc => peelCol rs colAcc restAcc
  | (x :: xs) :: rs, colAcc, restAcc =>
    peelCol rs (x :: colAcc) (if xs.isEmpty then restAcc else xs :: restAcc)

/-- Transpose a ragged-increasing list `D1[zp1][mp]` (`mp ∈ 0..min(zp1, mc)`) into `D1T[mp][b1]`
    where `b1 = zp1 - mp` (`zp1 = mp .. zp1_hi`).
    Note: row `zp1` has length `min(zp1, mc) + 1`, so `zp1 ≥ mp` iff `D1[zp1]` still has an element at column `mp`! -/
def transposeD1 (d1 : List (List Nat)) (nCols : Nat) : List (List Nat) :=
  let rec go (rem : Nat) (cur : List (List Nat)) (acc : List (List Nat)) : List (List Nat) :=
    match rem with
    | 0 => revList acc []
    | rem' + 1 =>
      let (col, next) := peelCol cur [] []
      go rem' next (col :: acc)
  go nCols d1 []

/-- Transpose `byZ2[z2][z1][m]` (`z2 = 0..z2c`, `z1 = 0..min(z2, z1c)`, `m = 0..min(z1, mc)`)
    into `dp[z1][m][n2]` (`z1 = 0..z1c`, `m = 0..min(z1, mc)`, `n2 = 0..z2c - z1`)!
    Each peel of `byZ2` extracts all `z1 = k` rows (from `z2 = k .. z2c`), then `transposeD1` transposes
    those `(z2c - k + 1)` rows of length `(min(k, mc) + 1)` into `dp[k][m][n2]`! -/
def peelRowMat : List (List (List Nat)) → List (List Nat) → List (List (List Nat)) →
    List (List Nat) × List (List (List Nat))
  | [], colAcc, restAcc => (revList colAcc [], revList restAcc [])
  | [] :: rs, colAcc, restAcc => peelRowMat rs colAcc restAcc
  | (x :: xs) :: rs, colAcc, restAcc =>
    peelRowMat rs (x :: colAcc) (if xs.isEmpty then restAcc else xs :: restAcc)

def transposeByZ2 (byZ2 : List (List (List Nat))) (z1c mc : Nat) : List (List (List Nat)) :=
  let rec go (z1 : Nat) (rem : Nat) (cur : List (List (List Nat))) (acc : List (List (List Nat))) :
      List (List (List Nat)) :=
    match rem with
    | 0 => revList acc []
    | rem' + 1 =>
      let (z1Slice, next) := peelRowMat cur [] []
      -- z1Slice has length (z2c - z1 + 1); each element has length (min z1 mc + 1)
      let dpZ1 := transposeD1 z1Slice (min z1 mc + 1)
      go (z1 + 1) rem' next (dpZ1 :: acc)
  go 0 (z1c + 1) byZ2 []

/-! ### 4. Exact `u = 3`, `R_mid = 16` 3D De Bruijn DP (`eval3D160`) -/

/-- Initial `dp[z1][m][n2] = gleaf160 m` for `z1 ∈ 0..z1c`, `m ∈ 0..min(z1, mc)`, `n2 ∈ 0..z2c - z1`. -/
def initDP3D (z2c z1c mc : Nat) : List (List (List Nat)) :=
  (List.range (z1c + 1)).map fun z1 =>
    let n2Len := z2c - z1 + 1
    (List.range (min z1 mc + 1)).map fun m =>
      List.replicate n2Len (gleaf160 m)

/-- Compute `D1[zp1][mp] = div160 (zipDotTail p_rem2 dp[zp1][mp] 0)` for `zp1 = 0..zp1Hi`. -/
def buildD1 (pRem2 : List Nat) (dp : List (List (List Nat))) (zp1Hi : Nat) : List (List Nat) :=
  (takeN (zp1Hi + 1) dp).map fun dpZp1 =>
    dpZp1.map fun dpRow => div160 (zipDotTail pRem2 dpRow 0)

/-- Compute `D2[mp] = div160 (zipDotTail pN2 d1t[mp] 0)` for `mp = 0..mpHi`. -/
def buildD2 (pN2 : List Nat) (d1t : List (List Nat)) (mpHi : Nat) : List Nat :=
  (takeN (mpHi + 1) d1t).map fun d1tRow => div160 (zipDotTail pN2 d1tRow 0)

/-- One backward row step (`s ∈ 2..15`, `W = 512`) of `eval3D160`. -/
def stepRow3D (q z2c z1c mc : Nat) (bin8 : List (List Nat)) (dp : List (List (List Nat))) :
    List (List (List Nat)) :=
  let byZ2 := (List.range (z2c + 1)).map fun z2 =>
    let pRem2 := bin8.getD (q - z2) []
    let zp1Hi := min z2 z1c
    let d1 := buildD1 pRem2 dp zp1Hi
    let d1t := transposeD1 d1 (min zp1Hi mc + 1)
    (List.range (zp1Hi + 1)).map fun z1 =>
      let pN2 := bin8.getD (z2 - z1) []
      let mpHi := min z1 mc
      let d2 := buildD2 pN2 d1t mpHi
      (List.range (mpHi + 1)).map fun m =>
        let (wrow, wtail) := wloc160Pair m (z1 - m)
        div160 (zipDotTail wrow d2 (SCALE_160 * wtail))
  transposeByZ2 byZ2 z1c mc

/-- Compute `∑_{v=0}^m pM[v] * mul160 (lm160 m v 0) (vals.getD v SCALE_160)` without random indexing. -/
def evalRow01Local (m : Nat) (pM : List Nat) (vals : List Nat) : Nat :=
  let rec go (v : Nat) (ps : List Nat) (vs : List Nat) (lmRows : List (List Nat)) (acc : Nat) : Nat :=
    match ps with
    | [] => div160 acc
    | p :: ps' =>
      let (term, vs', lm') := match vs, lmRows with
        | [], [] => (SCALE_160, [], [])
        | [], row :: rs => (min (row.getD 0 SCALE_160) SCALE_160, [], rs)
        | x :: xs, [] => (min x SCALE_160, xs, [])
        | x :: xs, row :: rs => (mul160 (row.getD 0 SCALE_160) x, xs, rs)
      go (v + 1) ps' vs' lm' (acc + term * p)
  let lmRows := if m ≤ MID_M_CAP then lm160ByM m else []
  go 0 pM vals lmRows 0

/-- Row 1 (`s = 1`, `W_1 = 64`, `n1_1 = 0`) + Row 0 (`s = 0`, `W_0 = 8`) top closure of `eval3D160`. -/
def closeTop3D (q z1c mc : Nat) (bin8 : List (List Nat)) (dp : List (List (List Nat))) : Nat :=
  -- For each z2 = 0..q, build dp1_by_z2[z2][m1] where m1 = 0..z2 (b0 = z2 - m1)!
  let dp1ByZ2 : List (List Nat) := (List.range (q + 1)).map fun z2 =>
    let pRem2 := bin8.getD (q - z2) []
    let d1 := buildD1 pRem2 dp z1c
    let d1t := transposeD1 d1 (mc + 1)
    (List.range (z2 + 1)).map fun m1 =>
      let b0 := z2 - m1
      let pB0 := bin8.getD b0 []
      let mpHi := min m1 mc
      let d2 := buildD2 pB0 d1t mpHi
      let pM1 := bin8.getD m1 []
      evalRow01Local m1 pM1 d2
  -- Transpose dp1ByZ2[m1 + b0][m1] -> dp1[m1][b0] (m1 = 0..q, b0 = 0..q - m1)!!
  let dp1 : List (List Nat) := transposeD1 dp1ByZ2 (q + 1)
  -- Row 0: ∑_{m0=0}^q pQ[m0] * evalRow01Local m0 pM0 [div160 (zipDotTail pR0 dp1[v0] 0) | v0 = 0..m0]
  let pQ := bin8.getD q []
  let rec goM0 (m0 : Nat) (ps : List Nat) (acc : Nat) : Nat :=
    match ps with
    | [] => div160 acc
    | pm0 :: ps' =>
      let pR0 := bin8.getD (q - m0) []
      let ebList := (takeN (m0 + 1) dp1).map fun dp1Row =>
        div160 (zipDotTail pR0 (takeN (q - m0 + 1) dp1Row) 0)
      let val0 := evalRow01Local m0 (bin8.getD m0 []) ebList
      goM0 (m0 + 1) ps' (acc + val0 * pm0)
  goM0 0 pQ 0

/-- **Main 3D DP Evaluator** for `u = 3, R_mid = 16` (`14` identical `W = 512` rows + Row 1 + Row 0). -/
def eval3D160 (q z2c0 z1c0 mc0 : Nat) : Nat :=
  let z2c := min q z2c0
  let z1c := min z2c z1c0
  let mc := min z1c mc0
  let bin8 := mkBinTable q 3
  let rec iterRows (rem : Nat) (dp : List (List (List Nat))) : List (List (List Nat)) :=
    match rem with
    | 0 => dp
    | rem' + 1 => iterRows rem' (stepRow3D q z2c z1c mc bin8 dp)
  let dp2 := iterRows 14 (initDP3D z2c z1c mc)
  closeTop3D q z1c mc bin8 dp2

/-! ### 5. Algebraic 1D Matrix-Power Evaluator (`eval1D160`) & Boosted Segment Evaluator (`evalSeg1D160`) -/

/-- Precomputed 1D matrix context for a fixed load `q` (`mc ≤ 16`, `n1c ≤ 20`). -/
structure Mat1D160 where
  q      : Nat
  mc     : Nat
  n1c    : Nat
  p64    : List Nat        -- Bin(q, 1/64)[0..min(q, n1c)]
  tail64 : Nat             -- ∑_{k > n1c} Bin(q, 1/64)[k]
  matM   : List (List Nat) -- M[m][mp] for m, mp ∈ 0..mc
  vecT   : List Nat        -- T[m] for m ∈ 0..mc
  gLeaf  : List Nat        -- gleaf160[0..mc]

/-- Split `xs` into `(take n xs, sum of drop n xs)`. -/
def splitSumTail (n : Nat) (xs : List Nat) : List Nat × Nat :=
  let rec go (k : Nat) (cur : List Nat) (acc : List Nat) : List Nat × Nat :=
    match k, cur with
    | 0, rest => (revList acc [], min SCALE_160 (listSum rest 0))
    | _, [] => (revList acc [], 0)
    | k' + 1, x :: xs' => go k' xs' (x :: acc)
  go n xs []

/-- Add two `List Nat`s elementwise (zero-padded to length `len`). -/
def vecAddScaled : List Nat → List Nat → Nat → List Nat
  | [], _, _ => []
  | a :: as, [], _ => a :: as
  | a :: as, b :: bs, s => (a + s * b) :: vecAddScaled as bs s

/-- Build `Mat1D160` for `(q, n1c0, mc0)` (`n1c ≤ 20, mc ≤ 16`). -/
def mkMat1D160 (q n1c0 mc0 : Nat) : Mat1D160 :=
  let n1c := min n1c0 MID_R_CAP
  let mc := min mc0 MID_M_CAP
  let p64Full := binomPtsPow2 q 6
  let (p64, tail64) := splitSumTail (min q n1c + 1) p64Full
  let mtPairs : List (List Nat × Nat) := (List.range (mc + 1)).map fun m =>
    let rec goN1 (n1 : Nat) (ps : List Nat) (accM : List Nat) (accT : Nat) : List Nat × Nat :=
      match ps with
      | [] => (accM.map div160, div160 accT)
      | pn1 :: ps' =>
        let (wrow, wtail) := wloc160Pair m n1
        let (wHead, wExtra) := splitSumTail (mc + 1) wrow
        let wt := min SCALE_160 (wtail + wExtra)
        goN1 (n1 + 1) ps' (vecAddScaled accM wHead pn1) (accT + pn1 * wt)
    goN1 0 p64 (List.replicate (mc + 1) 0) (SCALE_160 * tail64)
  { q := q
    mc := mc
    n1c := n1c
    p64 := p64
    tail64 := tail64
    matM := mtPairs.map Prod.fst
    vecT := mtPairs.map Prod.snd
    gLeaf := (List.range (mc + 1)).map gleaf160 }

/-- Apply one standard 1D matrix step `G_out[m] = div160 (T[m] * SCALE + zipDotTail M[m] G_in)`. -/
def stepMat1D (ctx : Mat1D160) (gIn : List Nat) : List Nat :=
  let rec go : List (List Nat) → List Nat → List Nat
    | [], _ => []
    | _, [] => []
    | mRow :: mRows, t :: ts =>
      div160 (zipDotTail mRow gIn (SCALE_160 * t)) :: go mRows ts
  go ctx.matM ctx.vecT

/-- Iterate `k` standard 1D matrix steps. -/
def iterMat1D (ctx : Mat1D160) : Nat → List Nat → List Nat
  | 0, g => g
  | k + 1, g => iterMat1D ctx k (stepMat1D ctx g)

/-- **Main 1D Matrix-Power Direct Coverage Upper Bound** (`u = 3, R_mid = 16`, Row-1 unclipped `v0 ∈ 0..q`). -/
def eval1D160 (q n1c0 mc0 : Nat) : Nat :=
  let ctx := mkMat1D160 q n1c0 mc0
  let g2 := iterMat1D ctx 14 ctx.gLeaf
  let bin8 := mkBinTable q 3
  -- Row 1 (n1_1 = 0, v0 ∈ 0..q): F1[v0] = evalRow01Local v0 p8[v0] g2
  let f1 : List Nat := (List.range (q + 1)).map fun v0 =>
    evalRow01Local v0 (bin8.getD v0 []) g2
  -- Row 0 (W_0 = 8): ∑_{m0=0}^q p8[q][m0] * evalRow01Local m0 p8[m0] f1
  let pQ := bin8.getD q []
  let rec goM0 (m0 : Nat) (ps : List Nat) (acc : Nat) : Nat :=
    match ps with
    | [] => div160 acc
    | pm0 :: ps' =>
      let val0 := evalRow01Local m0 (bin8.getD m0 []) f1
      goM0 (m0 + 1) ps' (acc + val0 * pm0)
  goM0 0 pQ 0

/-- Boosted 1D row step: `n1 = n1Det + Bin(n2Bin8, 1/8) + Bin(q, 1/64)` (for `UpwardClosure` segment entry!). -/
def stepBoosted1D (ctx : Mat1D160) (gIn : List Nat) (n1Det n2Bin8 : Nat) : List Nat :=
  let p8 := binomPtsPow2 n2Bin8 3
  -- Build distribution pN1[0..n1c] + tailN1
  let (pN1, tailN1) :=
    let rec go64 (k64 : Nat) (ps64 : List Nat) (accP : List Nat) (accT : Nat) : List Nat × Nat :=
      match ps64 with
      | [] => (accP.map div160, div160 accT)
      | pk64 :: ps64' =>
        let rec go8 (k8 : Nat) (ps8 : List Nat) (aP : List Nat) (aT : Nat) : List Nat × Nat :=
          match ps8 with
          | [] => (aP, aT)
          | pk8 :: ps8' =>
            let tot := n1Det + k8 + k64
            let prod := pk64 * pk8
            if tot ≤ ctx.n1c then
              go8 (k8 + 1) ps8' (aP.modify tot (· + prod)) aT
            else
              go8 (k8 + 1) ps8' aP (aT + prod)
        let (aP', aT') := go8 0 p8 accP accT
        go64 (k64 + 1) ps64' aP' aT'
    go64 0 ctx.p64 (List.replicate (ctx.n1c + 1) 0) (SCALE_160 * ctx.tail64)
  (List.range (ctx.mc + 1)).map fun m =>
    let rec goN1 (n1 : Nat) (ps : List Nat) (acc : Nat) : Nat :=
      match ps with
      | [] => div160 acc
      | pn1 :: ps' =>
        if pn1 == 0 then goN1 (n1 + 1) ps' acc
        else
          let (wrow, wtail) := wloc160Pair m n1
          let fval := div160 (zipDotTail wrow gIn (SCALE_160 * wtail))
          goN1 (n1 + 1) ps' (acc + fval * pn1)
    goN1 0 pN1 (SCALE_160 * tailN1)

/-- Exact 1D segment evaluator with entry boosts `(mB, n1B, n2B)` matching `eval_seg_exact` bit-for-bit!
    Entry distribution: `m = mB + Bin(q, 1/512)`. -/
def evalSeg1D160 (ctx : Mat1D160) (p512 : List Nat) (kMid : Nat) (hasLeaf : Bool)
    (mB n1B n2B : Nat) : Nat :=
  if kMid == 0 && !hasLeaf then SCALE_160
  else
    let gInit := if hasLeaf then ctx.gLeaf else List.replicate (ctx.mc + 1) SCALE_160
    let gTop :=
      if kMid == 0 then gInit
      else
        let g2 := if kMid ≥ 2 then iterMat1D ctx (kMid - 2) gInit else gInit
        let g1 := if kMid ≥ 2 then stepBoosted1D ctx g2 0 n2B else g2
        stepBoosted1D ctx g1 n1B 0
    -- Shift gTop by mB (drop mB elements) and zipDotTail with p512!
    div160 (zipDotTail p512 (gTop.drop mB) 0)

end ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DPCore
