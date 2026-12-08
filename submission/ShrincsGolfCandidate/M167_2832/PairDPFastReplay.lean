import ShrincsGolfCandidate.M167_2832.PairDPTableCert4e
import ShrincsGolfCandidate.M167_2832.PairDPKSplitCert
import ShrincsGolfCandidate.M167_2832.PairDPTableCert1b
import ShrincsGolfCandidate.M167_2832.PairDPTableCert2b
import ShrincsGolfCandidate.M167_2832.PairDPTableCert3e

/-!
# Low-RAM Factored 3-State PairDP Fast Evaluator & Checkpoint Soundness (`PairDPFastReplay.lean`)

Uses the precomputed, kernel-certified literal tables from `PairDPTableDataA/B/C` + `PairDPTableCert0..4e`:
- Precomputed `k1M`, `k2M`, `k10Diag`, `k20Diag`, `sqSM`, `wVsDiffM` (`K_split`), `wVsDiff0Diag` (`K_split` diag)
- Precomputed `w1Same` (eliminates triple loop in `stepV1`)
- Precomputed `capK1M`, `minK1M`, `capK10Diag`, `minK10Diag` + sparse `deltaCapK1M`
  (`m16 - delta` factorization for `s2TII`, >2× speedup and >2× lower kernel memory!)
- Compact upper-triangle checkpoint representation `PairCkpt` (`vs`, `v1Up`, `v2Up`)
  with exact round-by-round, multi-slice (`2..6` slices), and split-root soundness theorems
  into `PairDPKernel.pairDPVal` (`Q_PAIR = 22`).
-/

namespace ShrincsGolfCandidate.M167_2832.PairDPFastReplay

open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.PairDPLocalData (MCAP PUNIT Q_PAIR loc1GL256 loc2GL256
  loc1Arr0 loc1ArrM loc2Arr0 loc2ArrM tvL1_256 tvL2_256 glCellIdx)
open ShrincsGolfCandidate.M167_2832.OccDP (cdiv)
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPTableDataA
open ShrincsGolfCandidate.M167_2832.PairDPTableDataB
open ShrincsGolfCandidate.M167_2832.PairDPTableDataC
open ShrincsGolfCandidate.M167_2832.PairDPTableCert0
open ShrincsGolfCandidate.M167_2832.PairDPTableCert1a
open ShrincsGolfCandidate.M167_2832.PairDPTableCert1b
open ShrincsGolfCandidate.M167_2832.PairDPTableCert2a
open ShrincsGolfCandidate.M167_2832.PairDPTableCert2b
open ShrincsGolfCandidate.M167_2832.PairDPTableCert3a
open ShrincsGolfCandidate.M167_2832.PairDPTableCert3e
open ShrincsGolfCandidate.M167_2832.PairDPTableCert4a
open ShrincsGolfCandidate.M167_2832.PairDPTableCert4e
open scoped BigOperators

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

/-! ### 1. Fast Structural Helpers & Optimized Stepper -/

def dot2Nat : List (List Nat) → List (List Nat) → Nat
  | [], _ => 0
  | _, [] => 0
  | r1 :: rs1, r2 :: rs2 => dotNat r1 r2 + dot2Nat rs1 rs2

def subNatList : List Nat → List Nat → List Nat
  | [], _ => []
  | a :: as, [] => a :: as
  | a :: as, b :: bs => (a - b) :: subNatList as bs

def axpyK1Dense (dj2 : Nat) : List Nat → List (List Nat) → List Nat → List Nat
  | [], _, acc => acc
  | _, [], acc => acc
  | w :: ws, row :: rows, acc =>
    let acc' := if w = 0 then acc else axpyNat w acc (row.drop dj2)
    axpyK1Dense dj2 ws rows acc'

def axpyK1Sparse (dj2 : Nat) (tri : List (List Nat)) (dj1 : Nat) :
    List (Nat × Nat) → List Nat → List Nat
  | [], acc => acc
  | (k1, d) :: rest, acc =>
    axpyK1Sparse dj2 tri dj1 rest (axpyNat d acc ((listGet [] tri (dj1 + k1)).drop dj2))

/-- Base `m16` `T_II` sums shared across ALL `m2` for a fixed `(z1, z2)`. -/
def computeS2BaseM16 (z1 z2 : Nat) (e2r : List (List (List (List Nat)))) : List (List Nat) :=
  let m16_2 := listGet [] m16ExactTbl z2
  (List.range (z1 + 1)).map fun j1 =>
    let j1c := min j1 MCAP
    let dj1 := j1 - j1c
    let lenK2 := z1 - j1 + 1
    let e2_j1 := listGet [] e2r j1c
    let init := List.replicate lenK2 0
    (List.range (z2 + 1)).foldl (fun aII j2 =>
      let j2c := min j2 MCAP
      let dj2 := j2 - j2c
      let tri := listGet [] e2_j1 j2c
      let m16j := (listGet [] m16_2 j2).drop 1
      axpyK1Dense dj2 m16j (tri.drop (dj1 + 1)) aII) init

/-- Mid-round (`is0 = false`) shared `(ts1, tI, tII)` using precomputed `baseII` and sparse `deltaCapK1MLit`. -/
def computeS2OptMid (z1 z2 m2 : Nat) (baseII : List (List Nat))
    (e1r : List (List (List Nat))) (e2r : List (List (List (List Nat)))) :
    List Nat × List (List Nat) × List (List Nat) :=
  let k1_2 := listGet [] (listGet [] k1MLit z2) m2
  let cap2 := listGet [] (listGet [] capK1MLit z2) m2
  let del2 := listGet [] (listGet [] deltaCapK1MLit z2) m2
  let ts1 := (List.range (z1 + 1)).map fun j1 =>
    let j1c := min j1 MCAP
    let s := (List.range (z2 + 1)).foldl (fun acc j2 =>
      let kv := listGetN k1_2 j2
      if kv = 0 then acc
      else acc + kv * listGetN (listGet [] (listGet [] e1r (j1 + j2)) j1c) (min j2 MCAP)) 0
    pRnd1 s
  let pairs := (List.range (z1 + 1)).map fun j1 =>
    let j1c := min j1 MCAP
    let dj1 := j1 - j1c
    let lenK2 := z1 - j1 + 1
    let e2_j1 := listGet [] e2r j1c
    let init := List.replicate lenK2 0
    let accI := (List.range (z2 + 1)).foldl (fun aI j2 =>
      let m20 := listGetN (listGet [] cap2 j2) 0
      if m20 = 0 then aI
      else
        let j2c := min j2 MCAP
        let dj2 := j2 - j2c
        let tri := listGet [] e2_j1 j2c
        axpyNat m20 aI ((listGet [] tri dj1).drop dj2)) init
    let deltaII := (List.range (z2 + 1)).foldl (fun aD j2 =>
      match listGet [] del2 j2 with
      | [] => aD
      | sp =>
        let j2c := min j2 MCAP
        let dj2 := j2 - j2c
        let tri := listGet [] e2_j1 j2c
        axpyK1Sparse dj2 tri dj1 sp aD) init
    let accII := subNatList (listGet [] baseII j1) deltaII
    (accI.map pRnd1, accII.map pRnd1)
  (ts1, pairs.map Prod.fst, pairs.map Prod.snd)

def evalS2OptMid (z1 m1 : Nat) (ts1 : List Nat) (tI tII : List (List Nat)) : Nat :=
  let k1_1 := listGet [] (listGet [] k1MLit z1) m1
  let cap1 := listGet [] (listGet [] capK1MLit z1) m1
  let min1 := listGet [] (listGet [] minK1MLit z1) m1
  let sSame := dotNat k1_1 ts1
  let sI := dot2Nat cap1 tI
  let sII := dot2Nat min1 tII
  min PUNIT (cdiv (pRnd1 sSame + 15 * pRnd1 (sI + sII)) 16)

/-- Round-0 (`is0 = true`, `m = min z MCAP`) shared `(ts1, tI, tII)`. -/
def computeS2Opt0 (z1 z2 : Nat)
    (e1r : List (List (List Nat))) (e2r : List (List (List (List Nat)))) :
    List Nat × List (List Nat) × List (List Nat) :=
  let k1_2 := listGet [] k10DiagLit z2
  let cap2 := listGet [] capK10DiagLit z2
  let ts1 := (List.range (z1 + 1)).map fun j1 =>
    let j1c := min j1 MCAP
    let s := (List.range (z2 + 1)).foldl (fun acc j2 =>
      let kv := listGetN k1_2 j2
      if kv = 0 then acc
      else acc + kv * listGetN (listGet [] (listGet [] e1r (j1 + j2)) j1c) (min j2 MCAP)) 0
    pRnd1 s
  let pairs := (List.range (z1 + 1)).map fun j1 =>
    let j1c := min j1 MCAP
    let dj1 := j1 - j1c
    let lenK2 := z1 - j1 + 1
    let e2_j1 := listGet [] e2r j1c
    let init := List.replicate lenK2 0
    let (accI, accII) := (List.range (z2 + 1)).foldl (fun (aI, aII) j2 =>
      let j2c := min j2 MCAP
      let dj2 := j2 - j2c
      let tri := listGet [] e2_j1 j2c
      let cap2j := listGet [] cap2 j2
      let m20 := listGetN cap2j 0
      let aI' := if m20 = 0 then aI else axpyNat m20 aI ((listGet [] tri dj1).drop dj2)
      let aII' := axpyK1Dense dj2 (cap2j.drop 1) (tri.drop (dj1 + 1)) aII
      (aI', aII')) (init, init)
    (accI.map pRnd1, accII.map pRnd1)
  (ts1, pairs.map Prod.fst, pairs.map Prod.snd)

def evalS2Opt0 (z1 : Nat) (ts1 : List Nat) (tI tII : List (List Nat)) : Nat :=
  let k1_1 := listGet [] k10DiagLit z1
  let cap1 := listGet [] capK10DiagLit z1
  let min1 := listGet [] minK10DiagLit z1
  let sSame := dotNat k1_1 ts1
  let sI := dot2Nat cap1 tI
  let sII := dot2Nat min1 tII
  min PUNIT (cdiv (pRnd1 sSame + 15 * pRnd1 (sI + sII)) 16)

def diagEsOf (q : Nat) (esL : List (List (List Nat))) : List (List Nat) :=
  (List.range (q + 1)).map fun z =>
    let esr := listGet [] esL (q - z)
    (List.range (z + 1)).map fun j => listGetN (listGet [] esr j) (min j MCAP)

def diagE2Of (q : Nat) (e2L : List (List (List (List (List Nat))))) : List (List (List Nat)) :=
  (List.range (q + 1)).map fun z =>
    let e2r := listGet [] e2L (q - z)
    (List.range (z + 1)).map fun a =>
      let ac := min a MCAP
      let e2a := listGet [] e2r ac
      (List.range (z - a + 1)).map fun b =>
        let bc := min b MCAP
        listGetN (listGet [] (listGet [] e2a bc) (a - ac)) (b - bc)

def stepVsOpt (q : Nat) (esL : List (List (List Nat))) (e2L : List (List (List (List (List Nat))))) :
    List (List Nat) :=
  let dEs := diagEsOf q esL
  let dE2 := diagE2Of q e2L
  (List.range (q + 1)).map fun z =>
    let esD := listGet [] dEs z
    let e2D := listGet [] dE2 z
    let k2z := listGet [] k2MLit z
    let wVz := listGet [] wVsDiffMLit z
    (List.range (min z MCAP + 1)).map fun m =>
      let sSame := dotNat (listGet [] k2z m) esD
      let sDiff := dot2Nat (listGet [] wVz m) e2D
      min PUNIT (cdiv (sSame + 15 * sDiff) (16 * PUNIT))

def stepV1UpOpt (q : Nat) (esL : List (List (List Nat))) (e2L : List (List (List (List (List Nat))))) :
    List (List (List Nat)) :=
  let dEs := diagEsOf q esL
  let dE2 := diagE2Of q e2L
  (List.range (q + 1)).map fun z =>
    let esD := listGet [] dEs z
    let e2D := listGet [] dE2 z
    let wSz := listGet [] w1SameLit z
    let sqSz := listGet [] sqSMLit z
    let p16z := listGetN pow16Tbl z
    (List.range (min z MCAP + 1)).map fun m1 =>
      let wSm1 := listGet [] wSz m1
      let sq1 := listGet [] sqSz m1
      (List.range (min z MCAP + 1 - m1)).map fun dm =>
        let m2 := m1 + dm
        if m1 + m2 ≤ z then
          let sSame := cdiv (dotNat (listGet [] wSm1 dm) esD) p16z
          let sq2 := listGet [] sqSz m2
          let sDiff := (List.range (z + 1)).foldl (fun acc1 a =>
            let sq1a := listGet [] sq1 a
            let e2a := listGet [] e2D a
            (List.range (z - a + 1)).foldl (fun acc2 b =>
              acc2 + pRnd1 (listGetN sq1a b * listGetN (listGet [] sq2 b) a) * listGetN e2a b) acc1) 0
          min PUNIT (cdiv (sSame + 15 * sDiff) (16 * PUNIT))
        else PUNIT

def symmV1 (q : Nat) (v1Up : List (List (List Nat))) : List (List (List Nat)) :=
  (List.range (q + 1)).map fun z =>
    let upper := listGet [] v1Up z
    (List.range (min z MCAP + 1)).map fun m1 =>
      (List.range (min z MCAP + 1)).map fun m2 =>
        if m1 ≤ m2 then listGetN (listGet [] upper m1) (m2 - m1)
        else listGetN (listGet [] upper m2) (m1 - m2)

def stepV2SliceOpt (q : Nat) (e1L : List (List (List (List Nat))))
    (e2L : List (List (List (List (List Nat))))) (z1Lo len : Nat) :
    List (List (List (List Nat))) :=
  (List.range' z1Lo len).map fun z1 =>
    (List.range (q - 2 * z1 + 1)).map fun dz =>
      let z2 := z1 + dz
      let rem := q - z1 - z2
      let e1r := listGet [] e1L rem
      let e2r := listGet [] e2L rem
      let baseII := computeS2BaseM16 z1 z2 e2r
      (List.range (min z2 MCAP + 1)).map fun m2 =>
        let (ts1, tI, tII) := computeS2OptMid z1 z2 m2 baseII e1r e2r
        let m1Max := if z1 = z2 then m2 else min z1 MCAP
        (List.range (m1Max + 1)).map fun m1 =>
          evalS2OptMid z1 m1 ts1 tI tII

def repackV2 (q : Nat) (v2Up : List (List (List (List Nat)))) : List (List (List (List Nat))) :=
  let getV2U (z1 m1 z2 m2 : Nat) : Nat :=
    if z1 < z2 ∨ (z1 = z2 ∧ m1 ≤ m2) then
      listGetN (listGet [] (listGet [] (listGet [] v2Up z1) (z2 - z1)) m2) m1
    else
      listGetN (listGet [] (listGet [] (listGet [] v2Up z2) (z1 - z2)) m1) m2
  (List.range (min q MCAP + 1)).map fun m1 =>
    (List.range (min (q - m1) MCAP + 1)).map fun m2 =>
      let side := q - m1 - m2
      (List.range (side + 1)).map fun dz1 =>
        let z1 := m1 + dz1
        (List.range (side - dz1 + 1)).map fun dz2 =>
          getV2U z1 m1 (m2 + dz2) m2

structure PairCkpt where
  vs : List (List Nat)
  v1Up : List (List (List Nat))
  v2Up : List (List (List (List Nat)))
  deriving BEq, DecidableEq

def unpackCkpt (q : Nat) (c : PairCkpt) : PairStateFast :=
  { vs := c.vs, v1 := symmV1 q c.v1Up, v2 := repackV2 q c.v2Up }

def stepCkpt (q : Nat) (st : PairStateFast) : PairCkpt :=
  let esL := buildEsLayers st.vs q
  let e1L := buildE1Layers st.v1 q
  let e2L := buildE2Layers st.v2 q
  { vs := stepVsOpt q esL e2L
    v1Up := stepV1UpOpt q esL e2L
    v2Up := stepV2SliceOpt q e1L e2L 0 (q / 2 + 1) }

def stepPairOpt (q : Nat) (st : PairStateFast) : PairStateFast :=
  unpackCkpt q (stepCkpt q st)

def iterMidOpt (q : Nat) : Nat → PairStateFast → PairStateFast
  | 0, st => st
  | k + 1, st => iterMidOpt q k (stepPairOpt q st)

def step0AndRootOpt (q : Nat) (st : PairStateFast) : Nat :=
  let esL := buildEsLayers st.vs q
  let e1L := buildE1Layers st.v1 q
  let e2L := buildE2Layers st.v2 q
  let dEs := diagEsOf q esL
  let dE2 := diagE2Of q e2L
  let b16q := listGet [] b16ExactTbl q
  let m16q := listGet [] m16ExactTbl q
  let sSame := (List.range (q + 1)).foldl (fun acc z =>
    let sS := dotNat (listGet [] k20DiagLit z) (listGet [] dEs z)
    let sD := dot2Nat (listGet [] wVsDiff0DiagLit z) (listGet [] dE2 z)
    let vsVal := min PUNIT (cdiv (sS + 15 * sD) (16 * PUNIT))
    acc + listGetN b16q z * vsVal) 0
  let sDiff := (List.range (q / 2 + 1)).foldl (fun acc1 z1 =>
    let m16z1 := listGet [] m16q z1
    (List.range (q - 2 * z1 + 1)).foldl (fun acc2 dz =>
      let z2 := z1 + dz
      let rem := q - z1 - z2
      let e1r := listGet [] e1L rem
      let e2r := listGet [] e2L rem
      let (ts1, tI, tII) := computeS2Opt0 z1 z2 e1r e2r
      let v2Val := evalS2Opt0 z1 ts1 tI tII
      let pm := listGetN m16z1 z2
      let mult := if z1 = z2 then 1 else 2
      acc2 + mult * pm * v2Val) acc1) 0
  min PUNIT (cdiv (sSame + 15 * sDiff) (16 * PUNIT))

def runPairOpt (q : Nat) : Nat :=
  step0AndRootOpt q (iterMidOpt q 10 (initPairStateFast q))

def step0SameOpt (q : Nat) (st : PairStateFast) : Nat :=
  let esL := buildEsLayers st.vs q
  let e2L := buildE2Layers st.v2 q
  let dEs := diagEsOf q esL
  let dE2 := diagE2Of q e2L
  let b16q := listGet [] b16ExactTbl q
  (List.range (q + 1)).foldl (fun acc z =>
    let sS := dotNat (listGet [] k20DiagLit z) (listGet [] dEs z)
    let sD := dot2Nat (listGet [] wVsDiff0DiagLit z) (listGet [] dE2 z)
    let vsVal := min PUNIT (cdiv (sS + 15 * sD) (16 * PUNIT))
    acc + listGetN b16q z * vsVal) 0

def step0DiffSliceOpt (q : Nat) (st : PairStateFast) (z1Lo len : Nat) : Nat :=
  let e1L := buildE1Layers st.v1 q
  let e2L := buildE2Layers st.v2 q
  let m16q := listGet [] m16ExactTbl q
  (List.range' z1Lo len).foldl (fun acc1 z1 =>
    let m16z1 := listGet [] m16q z1
    (List.range (q - 2 * z1 + 1)).foldl (fun acc2 dz =>
      let z2 := z1 + dz
      let rem := q - z1 - z2
      let e1r := listGet [] e1L rem
      let e2r := listGet [] e2L rem
      let (ts1, tI, tII) := computeS2Opt0 z1 z2 e1r e2r
      let v2Val := evalS2Opt0 z1 ts1 tI tII
      let pm := listGetN m16z1 z2
      let mult := if z1 = z2 then 1 else 2
      acc2 + mult * pm * v2Val) acc1) 0

/-! ### 2. Checkpoint Composition & Split Helpers -/

theorem iterMidOpt_add (q a b : Nat) (st : PairStateFast) :
    iterMidOpt q (a + b) st = iterMidOpt q b (iterMidOpt q a st) := by
  induction a generalizing st with
  | zero => simp [iterMidOpt]
  | succ a ih =>
    rw [Nat.succ_add, iterMidOpt, iterMidOpt, ih]

theorem iterMidOpt_one (q : Nat) (st : PairStateFast) :
    iterMidOpt q 1 st = stepPairOpt q st := rfl

theorem stepPairOpt_of_ckpt {q : Nat} {st : PairStateFast} {c : PairCkpt}
    (h : stepCkpt q st = c) : stepPairOpt q st = unpackCkpt q c := by
  unfold stepPairOpt; rw [h]

private theorem list_drop_drop {α : Type} (xs : List α) (a b : Nat) :
    (xs.drop a).drop b = xs.drop (a + b) := by
  induction a generalizing xs with
  | zero => simp
  | succ a ih => cases xs with | nil => simp | cons _ xs => simp [Nat.succ_add, ih xs]

private theorem list_drop_take_append {α : Type} (xs : List α) {a b : Nat} (hab : a ≤ b) :
    (xs.drop a).take (b - a) ++ xs.drop b = xs.drop a := by
  have h := List.take_append_drop (b - a) (xs.drop a)
  rw [list_drop_drop, show a + (b - a) = b by omega] at h
  exact h

theorem stepV2SliceOpt_append (q : Nat) (e1L : List (List (List (List Nat))))
    (e2L : List (List (List (List (List Nat))))) (lo len1 len2 : Nat) :
    stepV2SliceOpt q e1L e2L lo (len1 + len2) =
      stepV2SliceOpt q e1L e2L lo len1 ++ stepV2SliceOpt q e1L e2L (lo + len1) len2 := by
  unfold stepV2SliceOpt
  have h := List.range'_append (s := lo) (m := len1) (n := len2) (step := 1)
  simp only [Nat.one_mul] at h
  rw [← h, List.map_append]

theorem stepCkpt_of_parts {q : Nat} {st : PairStateFast} {c : PairCkpt} {zMid : Nat}
    (hMid : zMid ≤ q / 2 + 1)
    (hvs : stepVsOpt q (buildEsLayers st.vs q) (buildE2Layers st.v2 q) = c.vs)
    (hv1 : stepV1UpOpt q (buildEsLayers st.vs q) (buildE2Layers st.v2 q) = c.v1Up)
    (hv2a : stepV2SliceOpt q (buildE1Layers st.v1 q) (buildE2Layers st.v2 q) 0 zMid = c.v2Up.take zMid)
    (hv2b : stepV2SliceOpt q (buildE1Layers st.v1 q) (buildE2Layers st.v2 q) zMid (q / 2 + 1 - zMid) = c.v2Up.drop zMid) :
    stepCkpt q st = c := by
  cases c with
  | mk cvs cv1 cv2 =>
    simp only [stepCkpt, PairCkpt.mk.injEq] at hvs hv1 hv2a hv2b ⊢
    refine ⟨hvs, hv1, ?_⟩
    rw [show q / 2 + 1 = zMid + (q / 2 + 1 - zMid) by omega,
        stepV2SliceOpt_append, Nat.zero_add, hv2a, hv2b, List.take_append_drop]

theorem stepCkpt_of_parts3 {q : Nat} {st : PairStateFast} {c : PairCkpt} {z1 z2 : Nat}
    (h12 : z1 ≤ z2) (h2n : z2 ≤ q / 2 + 1)
    (hvs : stepVsOpt q (buildEsLayers st.vs q) (buildE2Layers st.v2 q) = c.vs)
    (hv1 : stepV1UpOpt q (buildEsLayers st.vs q) (buildE2Layers st.v2 q) = c.v1Up)
    (hv2a : stepV2SliceOpt q (buildE1Layers st.v1 q) (buildE2Layers st.v2 q) 0 z1 = c.v2Up.take z1)
    (hv2b : stepV2SliceOpt q (buildE1Layers st.v1 q) (buildE2Layers st.v2 q) z1 (z2 - z1) = (c.v2Up.drop z1).take (z2 - z1))
    (hv2c : stepV2SliceOpt q (buildE1Layers st.v1 q) (buildE2Layers st.v2 q) z2 (q / 2 + 1 - z2) = c.v2Up.drop z2) :
    stepCkpt q st = c := by
  cases c with
  | mk cvs cv1 cv2 =>
    simp only [stepCkpt, PairCkpt.mk.injEq] at hvs hv1 hv2a hv2b hv2c ⊢
    refine ⟨hvs, hv1, ?_⟩
    rw [show q / 2 + 1 = z1 + ((z2 - z1) + (q / 2 + 1 - z2)) by omega,
        stepV2SliceOpt_append, Nat.zero_add, stepV2SliceOpt_append,
        show z1 + (z2 - z1) = z2 by omega,
        hv2a, hv2b, hv2c, list_drop_take_append cv2 h12, List.take_append_drop]

theorem stepCkpt_of_parts4 {q : Nat} {st : PairStateFast} {c : PairCkpt} {z1 z2 z3 : Nat}
    (h12 : z1 ≤ z2) (h23 : z2 ≤ z3) (h3n : z3 ≤ q / 2 + 1)
    (hvs : stepVsOpt q (buildEsLayers st.vs q) (buildE2Layers st.v2 q) = c.vs)
    (hv1 : stepV1UpOpt q (buildEsLayers st.vs q) (buildE2Layers st.v2 q) = c.v1Up)
    (hv2a : stepV2SliceOpt q (buildE1Layers st.v1 q) (buildE2Layers st.v2 q) 0 z1 = c.v2Up.take z1)
    (hv2b : stepV2SliceOpt q (buildE1Layers st.v1 q) (buildE2Layers st.v2 q) z1 (z2 - z1) = (c.v2Up.drop z1).take (z2 - z1))
    (hv2c : stepV2SliceOpt q (buildE1Layers st.v1 q) (buildE2Layers st.v2 q) z2 (z3 - z2) = (c.v2Up.drop z2).take (z3 - z2))
    (hv2d : stepV2SliceOpt q (buildE1Layers st.v1 q) (buildE2Layers st.v2 q) z3 (q / 2 + 1 - z3) = c.v2Up.drop z3) :
    stepCkpt q st = c := by
  cases c with
  | mk cvs cv1 cv2 =>
    simp only [stepCkpt, PairCkpt.mk.injEq] at hvs hv1 hv2a hv2b hv2c hv2d ⊢
    refine ⟨hvs, hv1, ?_⟩
    rw [show q / 2 + 1 = z1 + ((z2 - z1) + ((z3 - z2) + (q / 2 + 1 - z3))) by omega,
        stepV2SliceOpt_append, Nat.zero_add, stepV2SliceOpt_append,
        show z1 + (z2 - z1) = z2 by omega, stepV2SliceOpt_append,
        show z2 + (z3 - z2) = z3 by omega,
        hv2a, hv2b, hv2c, hv2d,
        list_drop_take_append cv2 h23, list_drop_take_append cv2 h12, List.take_append_drop]

theorem stepCkpt_of_parts7 {q : Nat} {st : PairStateFast} {c : PairCkpt} {z1 z2 z3 z4 z5 z6 : Nat}
    (h12 : z1 ≤ z2) (h23 : z2 ≤ z3) (h34 : z3 ≤ z4) (h45 : z4 ≤ z5) (h56 : z5 ≤ z6) (h6n : z6 ≤ q / 2 + 1)
    (hvs : stepVsOpt q (buildEsLayers st.vs q) (buildE2Layers st.v2 q) = c.vs)
    (hv1 : stepV1UpOpt q (buildEsLayers st.vs q) (buildE2Layers st.v2 q) = c.v1Up)
    (hv2a : stepV2SliceOpt q (buildE1Layers st.v1 q) (buildE2Layers st.v2 q) 0 z1 = c.v2Up.take z1)
    (hv2b : stepV2SliceOpt q (buildE1Layers st.v1 q) (buildE2Layers st.v2 q) z1 (z2 - z1) = (c.v2Up.drop z1).take (z2 - z1))
    (hv2c : stepV2SliceOpt q (buildE1Layers st.v1 q) (buildE2Layers st.v2 q) z2 (z3 - z2) = (c.v2Up.drop z2).take (z3 - z2))
    (hv2d : stepV2SliceOpt q (buildE1Layers st.v1 q) (buildE2Layers st.v2 q) z3 (z4 - z3) = (c.v2Up.drop z3).take (z4 - z3))
    (hv2e : stepV2SliceOpt q (buildE1Layers st.v1 q) (buildE2Layers st.v2 q) z4 (z5 - z4) = (c.v2Up.drop z4).take (z5 - z4))
    (hv2f : stepV2SliceOpt q (buildE1Layers st.v1 q) (buildE2Layers st.v2 q) z5 (z6 - z5) = (c.v2Up.drop z5).take (z6 - z5))
    (hv2g : stepV2SliceOpt q (buildE1Layers st.v1 q) (buildE2Layers st.v2 q) z6 (q / 2 + 1 - z6) = c.v2Up.drop z6) :
    stepCkpt q st = c := by
  cases c with
  | mk cvs cv1 cv2 =>
    simp only [stepCkpt, PairCkpt.mk.injEq] at hvs hv1 hv2a hv2b hv2c hv2d hv2e hv2f hv2g ⊢
    refine ⟨hvs, hv1, ?_⟩
    rw [show q / 2 + 1 = z1 + ((z2 - z1) + ((z3 - z2) + ((z4 - z3) + ((z5 - z4) + ((z6 - z5) + (q / 2 + 1 - z6)))))) by omega,
        stepV2SliceOpt_append, Nat.zero_add, stepV2SliceOpt_append,
        show z1 + (z2 - z1) = z2 by omega, stepV2SliceOpt_append,
        show z2 + (z3 - z2) = z3 by omega, stepV2SliceOpt_append,
        show z3 + (z4 - z3) = z4 by omega, stepV2SliceOpt_append,
        show z4 + (z5 - z4) = z5 by omega, stepV2SliceOpt_append,
        show z5 + (z6 - z5) = z6 by omega,
        hv2a, hv2b, hv2c, hv2d, hv2e, hv2f, hv2g,
        list_drop_take_append cv2 h56, list_drop_take_append cv2 h45,
        list_drop_take_append cv2 h34, list_drop_take_append cv2 h23,
        list_drop_take_append cv2 h12, List.take_append_drop]

theorem stepCkpt_of_parts8 {q : Nat} {st : PairStateFast} {c : PairCkpt} {z1 z2 z3 z4 z5 z6 z7 : Nat}
    (h12 : z1 ≤ z2) (h23 : z2 ≤ z3) (h34 : z3 ≤ z4) (h45 : z4 ≤ z5) (h56 : z5 ≤ z6) (h67 : z6 ≤ z7) (h7n : z7 ≤ q / 2 + 1)
    (hvs : stepVsOpt q (buildEsLayers st.vs q) (buildE2Layers st.v2 q) = c.vs)
    (hv1 : stepV1UpOpt q (buildEsLayers st.vs q) (buildE2Layers st.v2 q) = c.v1Up)
    (hv2a : stepV2SliceOpt q (buildE1Layers st.v1 q) (buildE2Layers st.v2 q) 0 z1 = c.v2Up.take z1)
    (hv2b : stepV2SliceOpt q (buildE1Layers st.v1 q) (buildE2Layers st.v2 q) z1 (z2 - z1) = (c.v2Up.drop z1).take (z2 - z1))
    (hv2c : stepV2SliceOpt q (buildE1Layers st.v1 q) (buildE2Layers st.v2 q) z2 (z3 - z2) = (c.v2Up.drop z2).take (z3 - z2))
    (hv2d : stepV2SliceOpt q (buildE1Layers st.v1 q) (buildE2Layers st.v2 q) z3 (z4 - z3) = (c.v2Up.drop z3).take (z4 - z3))
    (hv2e : stepV2SliceOpt q (buildE1Layers st.v1 q) (buildE2Layers st.v2 q) z4 (z5 - z4) = (c.v2Up.drop z4).take (z5 - z4))
    (hv2f : stepV2SliceOpt q (buildE1Layers st.v1 q) (buildE2Layers st.v2 q) z5 (z6 - z5) = (c.v2Up.drop z5).take (z6 - z5))
    (hv2g : stepV2SliceOpt q (buildE1Layers st.v1 q) (buildE2Layers st.v2 q) z6 (z7 - z6) = (c.v2Up.drop z6).take (z7 - z6))
    (hv2h : stepV2SliceOpt q (buildE1Layers st.v1 q) (buildE2Layers st.v2 q) z7 (q / 2 + 1 - z7) = c.v2Up.drop z7) :
    stepCkpt q st = c := by
  cases c with
  | mk cvs cv1 cv2 =>
    simp only [stepCkpt, PairCkpt.mk.injEq] at hvs hv1 hv2a hv2b hv2c hv2d hv2e hv2f hv2g hv2h ⊢
    refine ⟨hvs, hv1, ?_⟩
    rw [show q / 2 + 1 = z1 + ((z2 - z1) + ((z3 - z2) + ((z4 - z3) + ((z5 - z4) + ((z6 - z5) + ((z7 - z6) + (q / 2 + 1 - z7))))))) by omega,
        stepV2SliceOpt_append, Nat.zero_add, stepV2SliceOpt_append,
        show z1 + (z2 - z1) = z2 by omega, stepV2SliceOpt_append,
        show z2 + (z3 - z2) = z3 by omega, stepV2SliceOpt_append,
        show z3 + (z4 - z3) = z4 by omega, stepV2SliceOpt_append,
        show z4 + (z5 - z4) = z5 by omega, stepV2SliceOpt_append,
        show z5 + (z6 - z5) = z6 by omega, stepV2SliceOpt_append,
        show z6 + (z7 - z6) = z7 by omega,
        hv2a, hv2b, hv2c, hv2d, hv2e, hv2f, hv2g, hv2h,
        list_drop_take_append cv2 h67, list_drop_take_append cv2 h56, list_drop_take_append cv2 h45,
        list_drop_take_append cv2 h34, list_drop_take_append cv2 h23,
        list_drop_take_append cv2 h12, List.take_append_drop]

theorem stepCkpt_of_parts9 {q : Nat} {st : PairStateFast} {c : PairCkpt} {z1 z2 z3 z4 z5 z6 z7 z8 : Nat}
    (h12 : z1 ≤ z2) (h23 : z2 ≤ z3) (h34 : z3 ≤ z4) (h45 : z4 ≤ z5) (h56 : z5 ≤ z6) (h67 : z6 ≤ z7) (h78 : z7 ≤ z8) (h8n : z8 ≤ q / 2 + 1)
    (hvs : stepVsOpt q (buildEsLayers st.vs q) (buildE2Layers st.v2 q) = c.vs)
    (hv1 : stepV1UpOpt q (buildEsLayers st.vs q) (buildE2Layers st.v2 q) = c.v1Up)
    (hv2a : stepV2SliceOpt q (buildE1Layers st.v1 q) (buildE2Layers st.v2 q) 0 z1 = c.v2Up.take z1)
    (hv2b : stepV2SliceOpt q (buildE1Layers st.v1 q) (buildE2Layers st.v2 q) z1 (z2 - z1) = (c.v2Up.drop z1).take (z2 - z1))
    (hv2c : stepV2SliceOpt q (buildE1Layers st.v1 q) (buildE2Layers st.v2 q) z2 (z3 - z2) = (c.v2Up.drop z2).take (z3 - z2))
    (hv2d : stepV2SliceOpt q (buildE1Layers st.v1 q) (buildE2Layers st.v2 q) z3 (z4 - z3) = (c.v2Up.drop z3).take (z4 - z3))
    (hv2e : stepV2SliceOpt q (buildE1Layers st.v1 q) (buildE2Layers st.v2 q) z4 (z5 - z4) = (c.v2Up.drop z4).take (z5 - z4))
    (hv2f : stepV2SliceOpt q (buildE1Layers st.v1 q) (buildE2Layers st.v2 q) z5 (z6 - z5) = (c.v2Up.drop z5).take (z6 - z5))
    (hv2g : stepV2SliceOpt q (buildE1Layers st.v1 q) (buildE2Layers st.v2 q) z6 (z7 - z6) = (c.v2Up.drop z6).take (z7 - z6))
    (hv2h : stepV2SliceOpt q (buildE1Layers st.v1 q) (buildE2Layers st.v2 q) z7 (z8 - z7) = (c.v2Up.drop z7).take (z8 - z7))
    (hv2i : stepV2SliceOpt q (buildE1Layers st.v1 q) (buildE2Layers st.v2 q) z8 (q / 2 + 1 - z8) = c.v2Up.drop z8) :
    stepCkpt q st = c := by
  cases c with
  | mk cvs cv1 cv2 =>
    simp only [stepCkpt, PairCkpt.mk.injEq] at hvs hv1 hv2a hv2b hv2c hv2d hv2e hv2f hv2g hv2h hv2i ⊢
    refine ⟨hvs, hv1, ?_⟩
    rw [show q / 2 + 1 = z1 + ((z2 - z1) + ((z3 - z2) + ((z4 - z3) + ((z5 - z4) + ((z6 - z5) + ((z7 - z6) + ((z8 - z7) + (q / 2 + 1 - z8)))))))) by omega,
        stepV2SliceOpt_append, Nat.zero_add, stepV2SliceOpt_append,
        show z1 + (z2 - z1) = z2 by omega, stepV2SliceOpt_append,
        show z2 + (z3 - z2) = z3 by omega, stepV2SliceOpt_append,
        show z3 + (z4 - z3) = z4 by omega, stepV2SliceOpt_append,
        show z4 + (z5 - z4) = z5 by omega, stepV2SliceOpt_append,
        show z5 + (z6 - z5) = z6 by omega, stepV2SliceOpt_append,
        show z6 + (z7 - z6) = z7 by omega, stepV2SliceOpt_append,
        show z7 + (z8 - z7) = z8 by omega,
        hv2a, hv2b, hv2c, hv2d, hv2e, hv2f, hv2g, hv2h, hv2i,
        list_drop_take_append cv2 h78, list_drop_take_append cv2 h67, list_drop_take_append cv2 h56,
        list_drop_take_append cv2 h45, list_drop_take_append cv2 h34, list_drop_take_append cv2 h23,
        list_drop_take_append cv2 h12, List.take_append_drop]

theorem stepCkpt_of_parts5 {q : Nat} {st : PairStateFast} {c : PairCkpt} {z1 z2 z3 z4 : Nat}
    (h12 : z1 ≤ z2) (h23 : z2 ≤ z3) (h34 : z3 ≤ z4) (h4n : z4 ≤ q / 2 + 1)
    (hvs : stepVsOpt q (buildEsLayers st.vs q) (buildE2Layers st.v2 q) = c.vs)
    (hv1 : stepV1UpOpt q (buildEsLayers st.vs q) (buildE2Layers st.v2 q) = c.v1Up)
    (hv2a : stepV2SliceOpt q (buildE1Layers st.v1 q) (buildE2Layers st.v2 q) 0 z1 = c.v2Up.take z1)
    (hv2b : stepV2SliceOpt q (buildE1Layers st.v1 q) (buildE2Layers st.v2 q) z1 (z2 - z1) = (c.v2Up.drop z1).take (z2 - z1))
    (hv2c : stepV2SliceOpt q (buildE1Layers st.v1 q) (buildE2Layers st.v2 q) z2 (z3 - z2) = (c.v2Up.drop z2).take (z3 - z2))
    (hv2d : stepV2SliceOpt q (buildE1Layers st.v1 q) (buildE2Layers st.v2 q) z3 (z4 - z3) = (c.v2Up.drop z3).take (z4 - z3))
    (hv2e : stepV2SliceOpt q (buildE1Layers st.v1 q) (buildE2Layers st.v2 q) z4 (q / 2 + 1 - z4) = c.v2Up.drop z4) :
    stepCkpt q st = c := by
  cases c with
  | mk cvs cv1 cv2 =>
    simp only [stepCkpt, PairCkpt.mk.injEq] at hvs hv1 hv2a hv2b hv2c hv2d hv2e ⊢
    refine ⟨hvs, hv1, ?_⟩
    rw [show q / 2 + 1 = z1 + ((z2 - z1) + ((z3 - z2) + ((z4 - z3) + (q / 2 + 1 - z4)))) by omega,
        stepV2SliceOpt_append, Nat.zero_add, stepV2SliceOpt_append,
        show z1 + (z2 - z1) = z2 by omega, stepV2SliceOpt_append,
        show z2 + (z3 - z2) = z3 by omega, stepV2SliceOpt_append,
        show z3 + (z4 - z3) = z4 by omega,
        hv2a, hv2b, hv2c, hv2d, hv2e,
        list_drop_take_append cv2 h34, list_drop_take_append cv2 h23,
        list_drop_take_append cv2 h12, List.take_append_drop]

theorem stepCkpt_of_parts6 {q : Nat} {st : PairStateFast} {c : PairCkpt} {z1 z2 z3 z4 z5 : Nat}
    (h12 : z1 ≤ z2) (h23 : z2 ≤ z3) (h34 : z3 ≤ z4) (h45 : z4 ≤ z5) (h5n : z5 ≤ q / 2 + 1)
    (hvs : stepVsOpt q (buildEsLayers st.vs q) (buildE2Layers st.v2 q) = c.vs)
    (hv1 : stepV1UpOpt q (buildEsLayers st.vs q) (buildE2Layers st.v2 q) = c.v1Up)
    (hv2a : stepV2SliceOpt q (buildE1Layers st.v1 q) (buildE2Layers st.v2 q) 0 z1 = c.v2Up.take z1)
    (hv2b : stepV2SliceOpt q (buildE1Layers st.v1 q) (buildE2Layers st.v2 q) z1 (z2 - z1) = (c.v2Up.drop z1).take (z2 - z1))
    (hv2c : stepV2SliceOpt q (buildE1Layers st.v1 q) (buildE2Layers st.v2 q) z2 (z3 - z2) = (c.v2Up.drop z2).take (z3 - z2))
    (hv2d : stepV2SliceOpt q (buildE1Layers st.v1 q) (buildE2Layers st.v2 q) z3 (z4 - z3) = (c.v2Up.drop z3).take (z4 - z3))
    (hv2e : stepV2SliceOpt q (buildE1Layers st.v1 q) (buildE2Layers st.v2 q) z4 (z5 - z4) = (c.v2Up.drop z4).take (z5 - z4))
    (hv2f : stepV2SliceOpt q (buildE1Layers st.v1 q) (buildE2Layers st.v2 q) z5 (q / 2 + 1 - z5) = c.v2Up.drop z5) :
    stepCkpt q st = c := by
  cases c with
  | mk cvs cv1 cv2 =>
    simp only [stepCkpt, PairCkpt.mk.injEq] at hvs hv1 hv2a hv2b hv2c hv2d hv2e hv2f ⊢
    refine ⟨hvs, hv1, ?_⟩
    rw [show q / 2 + 1 = z1 + ((z2 - z1) + ((z3 - z2) + ((z4 - z3) + ((z5 - z4) + (q / 2 + 1 - z5))))) by omega,
        stepV2SliceOpt_append, Nat.zero_add, stepV2SliceOpt_append,
        show z1 + (z2 - z1) = z2 by omega, stepV2SliceOpt_append,
        show z2 + (z3 - z2) = z3 by omega, stepV2SliceOpt_append,
        show z3 + (z4 - z3) = z4 by omega, stepV2SliceOpt_append,
        show z4 + (z5 - z4) = z5 by omega,
        hv2a, hv2b, hv2c, hv2d, hv2e, hv2f,
        list_drop_take_append cv2 h45, list_drop_take_append cv2 h34,
        list_drop_take_append cv2 h23, list_drop_take_append cv2 h12, List.take_append_drop]

/-! ### 3. List, Arithmetic & Table Lookup Equivalences -/

private theorem listGet_map_range {α : Type} (d : α) (n : Nat) (f : Nat → α) {i : Nat} (hi : i < n) :
    listGet d ((List.range n).map f) i = f i := by
  have hgen : ∀ (l : List Nat) (j : Nat) (hj : j < l.length),
      listGet d (l.map f) j = f (l[j]'hj) := by
    intro l; induction l with
    | nil => intro j hj; simp at hj
    | cons a as ih => intro j hj; cases j with | zero => rfl | succ j' => exact ih j' (Nat.lt_of_succ_lt_succ hj)
  rw [hgen (List.range n) i (by simpa using hi)]; simp

private theorem listGet_map_range' {α : Type} (d : α) (s n : Nat) (f : Nat → α) {i : Nat} (hi : i < n) :
    listGet d ((List.range' s n).map f) i = f (s + i) := by
  have hgen : ∀ (l : List Nat) (j : Nat) (hj : j < l.length),
      listGet d (l.map f) j = f (l[j]'hj) := by
    intro l; induction l with
    | nil => intro j hj; simp at hj
    | cons a as ih => intro j hj; cases j with | zero => rfl | succ j' => exact ih j' (Nat.lt_of_succ_lt_succ hj)
  rw [hgen (List.range' s n) i (by simpa using hi)]; simp

private theorem listGetN_map_range (n : Nat) (f : Nat → Nat) {i : Nat} (hi : i < n) :
    listGetN ((List.range n).map f) i = f i := by
  have hgen : ∀ (l : List Nat) (j : Nat) (hj : j < l.length),
      listGetN (l.map f) j = f (l[j]'hj) := by
    intro l; induction l with
    | nil => intro j hj; simp at hj
    | cons a as ih => intro j hj; cases j with | zero => rfl | succ j' => exact ih j' (Nat.lt_of_succ_lt_succ hj)
  rw [hgen (List.range n) i (by simpa using hi)]; simp

private theorem listGetN_map (f : Nat → Nat) (l : List Nat) {i : Nat} (hi : i < l.length) :
    listGetN (l.map f) i = f (listGetN l i) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a as ih => cases i with | zero => rfl | succ i' => exact ih (Nat.lt_of_succ_lt_succ hi)

private theorem listGet_map {α β : Type} (d1 : α) (d2 : β) (f : α → β) (l : List α) {i : Nat}
    (hi : i < l.length) : listGet d2 (l.map f) i = f (listGet d1 l i) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a as ih => cases i with | zero => rfl | succ i' => exact ih (Nat.lt_of_succ_lt_succ hi)

private theorem listGetN_take (n u : Nat) (xs : List Nat) (hu : u < n) :
    listGetN (xs.take n) u = listGetN xs u := by
  induction n generalizing xs u with
  | zero => omega
  | succ n ih => cases xs with
    | nil => rfl
    | cons a as => cases u with | zero => rfl | succ u' => exact ih u' as (Nat.lt_of_succ_lt_succ hu)

private theorem listGet_take {α : Type} (d : α) (n u : Nat) (xs : List α) (hu : u < n) :
    listGet d (xs.take n) u = listGet d xs u := by
  induction n generalizing xs u with
  | zero => omega
  | succ n ih => cases xs with
    | nil => rfl
    | cons a as => cases u with | zero => rfl | succ u' => exact ih u' as (Nat.lt_of_succ_lt_succ hu)

private theorem listGetN_drop (n u : Nat) (xs : List Nat) :
    listGetN (xs.drop n) u = listGetN xs (n + u) := by
  induction n generalizing xs with
  | zero => simp
  | succ n ih => cases xs with
    | nil => simp [listGetN]
    | cons a as =>
      simp only [List.drop_succ_cons, ih as]
      rw [show n + 1 + u = (n + u) + 1 by omega]; rfl

private theorem listGet_drop {α : Type} (d : α) (n u : Nat) (xs : List α) :
    listGet d (xs.drop n) u = listGet d xs (n + u) := by
  induction n generalizing xs with
  | zero => simp
  | succ n ih => cases xs with
    | nil => simp [listGet]
    | cons a as =>
      simp only [List.drop_succ_cons, ih as]
      rw [show n + 1 + u = (n + u) + 1 by omega]; rfl

private theorem listGetN_replicate (n v i : Nat) (hi : i < n) :
    listGetN (List.replicate n v) i = v := by
  induction n generalizing i with
  | zero => omega
  | succ n ih => cases i with | zero => rfl | succ i' => exact ih i' (Nat.lt_of_succ_lt_succ hi)

private theorem foldl_add_range (n : Nat) (f : Nat → Nat) :
    ∀ init, (List.range n).foldl (fun acc i => acc + f i) init = init + ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => intro init; simp
  | succ n ih =>
    intro init
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, Finset.sum_range_succ]
    omega

private theorem range_eq_range'_zero (n : Nat) : List.range n = List.range' 0 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, ih]
    have h := List.range'_append (s := 0) (m := n) (n := 1) (step := 1)
    simp only [Nat.one_mul, Nat.zero_add] at h
    exact h

private theorem foldl_nested_add (f : Nat → Nat → Nat) (g : Nat → Nat) :
    ∀ (xs : List Nat) (init : Nat),
      xs.foldl (fun acc1 a => (List.range (g a)).foldl (fun acc2 b => acc2 + f a b) acc1) init =
        init + xs.foldl (fun acc1 a => (List.range (g a)).foldl (fun acc2 b => acc2 + f a b) acc1) 0 := by
  intro xs; induction xs with
  | nil => intro init; simp
  | cons x xs ih =>
    intro init
    simp only [List.foldl_cons]
    have h1 := foldl_add_range (g x) (f x) init
    have h0 := foldl_add_range (g x) (f x) 0
    rw [h1, h0, Nat.zero_add, ih, ih (∑ i ∈ Finset.range (g x), f x i)]
    omega

private theorem foldl_nested_append (f : Nat → Nat → Nat) (g : Nat → Nat) (xs ys : List Nat) :
    (xs ++ ys).foldl (fun acc1 a => (List.range (g a)).foldl (fun acc2 b => acc2 + f a b) acc1) 0 =
      xs.foldl (fun acc1 a => (List.range (g a)).foldl (fun acc2 b => acc2 + f a b) acc1) 0 +
      ys.foldl (fun acc1 a => (List.range (g a)).foldl (fun acc2 b => acc2 + f a b) acc1) 0 := by
  rw [List.foldl_append, foldl_nested_add]

theorem step0DiffSliceOpt_append (q : Nat) (st : PairStateFast) (lo len1 len2 : Nat) :
    step0DiffSliceOpt q st lo (len1 + len2) =
      step0DiffSliceOpt q st lo len1 + step0DiffSliceOpt q st (lo + len1) len2 := by
  unfold step0DiffSliceOpt
  have h := List.range'_append (s := lo) (m := len1) (n := len2) (step := 1)
  simp only [Nat.one_mul] at h
  rw [← h]
  exact foldl_nested_append _ _ _ _

theorem step0AndRootOpt_of_parts2 {q : Nat} {st : PairStateFast} {zMid sSame sDiffA sDiffB : Nat}
    (hMid : zMid ≤ q / 2 + 1)
    (hSame : step0SameOpt q st = sSame)
    (hA : step0DiffSliceOpt q st 0 zMid = sDiffA)
    (hB : step0DiffSliceOpt q st zMid (q / 2 + 1 - zMid) = sDiffB) :
    step0AndRootOpt q st = min PUNIT (cdiv (sSame + 15 * (sDiffA + sDiffB)) (16 * PUNIT)) := by
  have hDiff : step0DiffSliceOpt q st 0 (q / 2 + 1) = sDiffA + sDiffB := by
    rw [show q / 2 + 1 = zMid + (q / 2 + 1 - zMid) by omega, step0DiffSliceOpt_append, Nat.zero_add, hA, hB]
  unfold step0AndRootOpt
  dsimp only
  change min PUNIT (cdiv (step0SameOpt q st + 15 * _) (16 * PUNIT)) = _
  rw [hSame, ← hDiff]
  unfold step0DiffSliceOpt
  rw [range_eq_range'_zero]

theorem step0AndRootOpt_of_parts3 {q : Nat} {st : PairStateFast} {z1 z2 sSame sDiffA sDiffB sDiffC : Nat}
    (h12 : z1 ≤ z2) (h2n : z2 ≤ q / 2 + 1)
    (hSame : step0SameOpt q st = sSame)
    (hA : step0DiffSliceOpt q st 0 z1 = sDiffA)
    (hB : step0DiffSliceOpt q st z1 (z2 - z1) = sDiffB)
    (hC : step0DiffSliceOpt q st z2 (q / 2 + 1 - z2) = sDiffC) :
    step0AndRootOpt q st = min PUNIT (cdiv (sSame + 15 * (sDiffA + (sDiffB + sDiffC))) (16 * PUNIT)) := by
  have hDiff : step0DiffSliceOpt q st 0 (q / 2 + 1) = sDiffA + (sDiffB + sDiffC) := by
    rw [show q / 2 + 1 = z1 + ((z2 - z1) + (q / 2 + 1 - z2)) by omega,
        step0DiffSliceOpt_append, Nat.zero_add, step0DiffSliceOpt_append,
        show z1 + (z2 - z1) = z2 by omega, hA, hB, hC]
  unfold step0AndRootOpt
  dsimp only
  change min PUNIT (cdiv (step0SameOpt q st + 15 * _) (16 * PUNIT)) = _
  rw [hSame, ← hDiff]
  unfold step0DiffSliceOpt
  rw [range_eq_range'_zero]

private theorem foldl_add_range' (lo len : Nat) (f : Nat → Nat) :
    ∀ init, (List.range' lo len).foldl (fun acc v => acc + f v) init =
      init + ∑ v ∈ Finset.Ico lo (lo + len), f v := by
  induction len generalizing lo with
  | zero => intro init; simp [List.range']
  | succ len ih =>
    intro init
    rw [List.range'_succ, List.foldl_cons, ih (lo + 1) (init + f lo)]
    have hico : Finset.Ico lo (lo + (len + 1)) = insert lo (Finset.Ico (lo + 1) (lo + 1 + len)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hico, Finset.sum_insert (by simp)]
    omega

private theorem dotNat_eq_sum (xs ys : List Nat) (n : Nat) (hx : xs.length = n) (hy : ys.length = n) :
    dotNat xs ys = ∑ i ∈ Finset.range n, listGetN xs i * listGetN ys i := by
  induction n generalizing xs ys with
  | zero => cases xs <;> cases ys <;> simp_all [dotNat]
  | succ n ih =>
    cases xs with
    | nil => simp at hx
    | cons a as =>
      cases ys with
      | nil => simp at hy
      | cons b bs =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hx hy
        rw [dotNat, ih as bs hx hy, Finset.sum_range_succ']
        simp only [listGetN, Nat.add_comm]

private theorem dot2Nat_eq_sum (xs ys : List (List Nat)) (n : Nat) (f : Nat → Nat)
    (hx : xs.length = n) (hy : ys.length = n)
    (hxr : ∀ i < n, (listGet [] xs i).length = f i)
    (hyr : ∀ i < n, (listGet [] ys i).length = f i) :
    dot2Nat xs ys = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (f i),
      listGetN (listGet [] xs i) j * listGetN (listGet [] ys i) j := by
  induction n generalizing xs ys f with
  | zero => cases xs <;> cases ys <;> simp_all [dot2Nat]
  | succ n ih =>
    cases xs with
    | nil => simp at hx
    | cons a as =>
      cases ys with
      | nil => simp at hy
      | cons b bs =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hx hy
        rw [dot2Nat,
            dotNat_eq_sum a b (f 0) (hxr 0 (Nat.zero_lt_succ n)) (hyr 0 (Nat.zero_lt_succ n)),
            ih as bs (fun i => f (i + 1)) hx hy
              (fun i hi => hxr (i + 1) (Nat.succ_lt_succ hi))
              (fun i hi => hyr (i + 1) (Nat.succ_lt_succ hi)),
            Finset.sum_range_succ']
        simp only [listGet, Nat.add_comm]

private theorem axpyNat_length (w : Nat) (acc row : List Nat) :
    (axpyNat w acc row).length = acc.length := by
  induction acc generalizing row with
  | nil => rfl
  | cons a as ih => cases row with | nil => simp [axpyNat] | cons e es => simp [axpyNat, ih es]

private theorem listGetN_axpyNat (w : Nat) (acc row : List Nat) {k : Nat}
    (h1 : k < acc.length) (h2 : k < row.length) :
    listGetN (axpyNat w acc row) k = listGetN acc k + w * listGetN row k := by
  induction acc generalizing row k with
  | nil => simp at h1
  | cons a as ih =>
    cases row with
    | nil => simp at h2
    | cons e es => cases k with | zero => rfl | succ k' => exact ih es (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)

private theorem subNatList_length (as bs : List Nat) : (subNatList as bs).length = as.length := by
  induction as generalizing bs with
  | nil => rfl
  | cons a as ih => cases bs with | nil => rfl | cons b bs => simp [subNatList, ih bs]

private theorem listGetN_subNatList (as bs : List Nat) {k : Nat} (ha : k < as.length) (hb : k < bs.length) :
    listGetN (subNatList as bs) k = listGetN as k - listGetN bs k := by
  induction as generalizing bs k with
  | nil => simp at ha
  | cons a as ih =>
    cases bs with
    | nil => simp at hb
    | cons b bs => cases k with | zero => rfl | succ k' => exact ih bs (Nat.lt_of_succ_lt_succ ha) (Nat.lt_of_succ_lt_succ hb)

private theorem b16ExactTbl_get {n k : Nat} (hn : n ≤ Q_PAIR) (hk : k ≤ n) :
    listGetN (listGet [] b16ExactTbl n) k = b16Exact n k := by
  unfold b16ExactTbl b16Exact
  rw [listGet_map_range [] (Q_PAIR + 1) _ (by omega), listGetN_map_range (n + 1) _ (by omega),
      choose17Tbl_get hn hk, pow15Tbl_get (by omega)]
  unfold pow2ShiftTbl
  rw [listGetN_map_range (Q_PAIR + 1) _ (by omega)]

private theorem m16ExactTbl_get {n a b : Nat} (hn : n ≤ Q_PAIR) (hab : a + b ≤ n) :
    listGetN (listGet [] (listGet [] m16ExactTbl n) a) b = m16Exact n a b := by
  unfold m16ExactTbl m16Exact
  rw [listGet_map_range [] (Q_PAIR + 1) _ (by omega),
      listGet_map_range [] (n + 1) _ (by omega),
      listGetN_map_range (n - a + 1) _ (by omega),
      choose17Tbl_get hn (by omega), choose17Tbl_get (by omega) (by omega), pow14Tbl_get (by omega)]
  unfold pow2ShiftTbl
  rw [listGetN_map_range (Q_PAIR + 1) _ (by omega)]

private theorem capPigeonFast_eq {z a b : Nat} (hz : z ≤ Q_PAIR) (hab : a + b ≤ z) (val : Nat) :
    capPigeonFast (listGet [] m16ExactTbl z) z a b val = capPigeon z a b val := by
  unfold capPigeonFast capPigeon
  rw [m16ExactTbl_get hz hab]

private theorem glCellIdx_lt_28 {v o : Nat} (hvo : v + o ≤ 6) : glCellIdx v o < 28 := by
  unfold glCellIdx
  have hv : v ≤ 6 := by omega
  have ho : o ≤ 6 := by omega
  interval_cases v <;> omega

private theorem listGetN_splitRowsQOpt (r k u : Nat) (xs : List Nat) (hk : k < r) (hu : u ≤ Q_PAIR) :
    listGetN (listGet [] (splitRowsQOpt r xs) k) u = listGetN xs (k * (Q_PAIR + 1) + u) := by
  induction r generalizing k xs with
  | zero => omega
  | succ r ih =>
    cases k with
    | zero =>
      simp only [splitRowsQOpt, listGet, Nat.zero_mul, Nat.zero_add]
      exact listGetN_take (Q_PAIR + 1) u xs (by omega)
    | succ k' =>
      simp only [splitRowsQOpt, listGet]
      rw [ih k' (xs.drop (Q_PAIR + 1)) (Nat.lt_of_succ_lt_succ hk), listGetN_drop]
      congr 1; ring

private theorem listGetN_toList_eq_getD (arr : Array Nat) (i : Nat) :
    listGetN arr.toList i = arr.getD i 0 := by
  have hgen : ∀ (l : List Nat) (j : Nat), listGetN l j = l.getD j 0 := by
    intro l; induction l with
    | nil => intro j; cases j <;> rfl
    | cons a as ih => intro j; cases j with | zero => rfl | succ j' => exact ih j'
  rw [hgen, Array.getD, List.getD_eq_getElem?_getD]
  by_cases hi : i < arr.size
  · have hlt : i < arr.toList.length := by simpa using hi
    rw [dif_pos hi, List.getElem?_eq_getElem hlt]; rfl
  · have hge : arr.toList.length ≤ i := by simpa using Nat.le_of_not_lt hi
    rw [dif_neg hi, List.getElem?_eq_none hge]; rfl

private theorem buildK1Opt_get (is0 : Bool) {z m j : Nat} (hz : z ≤ Q_PAIR) (hm : m ≤ min z MCAP) (hj : j ≤ z) :
    listGetN (listGet [] (listGet [] (buildK1Opt is0) z) m) j = k1Entry is0 z m j := by
  unfold buildK1Opt k1Entry
  rw [listGet_map_range [] (Q_PAIR + 1) _ (by omega),
      listGet_map_range [] (min z MCAP + 1) _ (by omega)]
  dsimp only
  by_cases hmc : MCAP ≤ m
  · rw [if_pos hmc, if_pos hmc]; exact b16ExactTbl_get hz hj
  · rw [if_neg hmc, if_neg hmc]
    rw [listGetN_map_range (z + 1) _ (by omega), b16ExactTbl_get hz hj, pow16Tbl_get hz]
    congr 2
    rw [foldl_add_range', Nat.zero_add]
    have hico : Finset.Ico (j - (z - m)) (j - (z - m) + (min m j + 1 - (j - (z - m)))) =
        Finset.Icc (j - (z - m)) (min m j) := by
      ext v; simp only [Finset.mem_Ico, Finset.mem_Icc, le_min_iff]; omega
    rw [hico]
    refine Finset.sum_congr rfl fun v hv => ?_
    simp only [Finset.mem_Icc, le_min_iff] at hv
    have hm6 : m ≤ 6 := by unfold MCAP at hmc; omega
    have hmz : m ≤ z := hm.trans (min_le_left _ _)
    rw [choose17Tbl_get (by omega) hv.2.1, choose17Tbl_get (by omega) (by omega), pow15Tbl_get (by omega)]
    congr 1
    have hvo : v + (m - v) ≤ 6 := by omega
    have hu : (z - m) - (j - v) ≤ Q_PAIR := by omega
    rw [listGetN_splitRowsQOpt 28 _ _ _ (glCellIdx_lt_28 hvo) hu]
    unfold loc1GL256
    cases is0
    · simp only [Bool.false_eq_true, ↓reduceIte, hvo, hu, and_self, listGetN_toList_eq_getD]
    · simp only [↓reduceIte, hvo, hu, and_self, listGetN_toList_eq_getD]

private theorem buildK2Opt_get (is0 : Bool) {z m j : Nat} (hz : z ≤ Q_PAIR) (hm : m ≤ min z MCAP) (hj : j ≤ z) :
    listGetN (listGet [] (listGet [] (buildK2Opt is0) z) m) j = k2Entry is0 z m j := by
  unfold buildK2Opt k2Entry
  rw [listGet_map_range [] (Q_PAIR + 1) _ (by omega),
      listGet_map_range [] (min z MCAP + 1) _ (by omega)]
  dsimp only
  by_cases hmc : MCAP ≤ m
  · rw [if_pos hmc, if_pos hmc]; exact b16ExactTbl_get hz hj
  · rw [if_neg hmc, if_neg hmc]
    rw [listGetN_map_range (z + 1) _ (by omega), b16ExactTbl_get hz hj, pow16Tbl_get hz]
    congr 2
    rw [foldl_add_range', Nat.zero_add]
    have hico : Finset.Ico (j - (z - m)) (j - (z - m) + (min m j + 1 - (j - (z - m)))) =
        Finset.Icc (j - (z - m)) (min m j) := by
      ext v; simp only [Finset.mem_Ico, Finset.mem_Icc, le_min_iff]; omega
    rw [hico]
    refine Finset.sum_congr rfl fun v hv => ?_
    simp only [Finset.mem_Icc, le_min_iff] at hv
    have hm6 : m ≤ 6 := by unfold MCAP at hmc; omega
    have hmz : m ≤ z := hm.trans (min_le_left _ _)
    rw [choose17Tbl_get (by omega) hv.2.1, choose17Tbl_get (by omega) (by omega), pow15Tbl_get (by omega)]
    congr 1
    have hvo : v + (m - v) ≤ 6 := by omega
    have hu : (z - m) - (j - v) ≤ Q_PAIR := by omega
    rw [listGetN_splitRowsQOpt 28 _ _ _ (glCellIdx_lt_28 hvo) hu]
    unfold loc2GL256
    cases is0
    · simp only [Bool.false_eq_true, ↓reduceIte, hvo, hu, and_self, listGetN_toList_eq_getD]
    · simp only [↓reduceIte, hvo, hu, and_self, listGetN_toList_eq_getD]

private theorem k1MLit_get {z m j : Nat} (hz : z ≤ Q_PAIR) (hm : m ≤ min z MCAP) (hj : j ≤ z) :
    listGetN (listGet [] (listGet [] k1MLit z) m) j = k1Entry false z m j := by
  rw [k1MLit_eq]; exact buildK1Opt_get false hz hm hj

private theorem k2MLit_get {z m j : Nat} (hz : z ≤ Q_PAIR) (hm : m ≤ min z MCAP) (hj : j ≤ z) :
    listGetN (listGet [] (listGet [] k2MLit z) m) j = k2Entry false z m j := by
  rw [k2MLit_eq]; exact buildK2Opt_get false hz hm hj

private theorem k10DiagLit_get {z j : Nat} (hz : z ≤ Q_PAIR) (hj : j ≤ z) :
    listGetN (listGet [] k10DiagLit z) j = k1Entry true z (min z MCAP) j := by
  rw [k10DiagLit_eq]; unfold diagOfK
  rw [listGet_map_range [] (Q_PAIR + 1) _ (by omega)]
  exact buildK1Opt_get true hz le_rfl hj

private theorem k20DiagLit_get {z j : Nat} (hz : z ≤ Q_PAIR) (hj : j ≤ z) :
    listGetN (listGet [] k20DiagLit z) j = k2Entry true z (min z MCAP) j := by
  rw [k20DiagLit_eq]; unfold diagOfK
  rw [listGet_map_range [] (Q_PAIR + 1) _ (by omega)]
  exact buildK2Opt_get true hz le_rfl hj

private theorem sqLocLit_get {v o u : Nat} (hvo : v + o ≤ 6) (hu : u ≤ Q_PAIR) :
    listGetN (listGet [] (listGet [] sqLocLit v) o) u = sqLocM2 v o u := by
  rw [sqLocLit_eq]; unfold buildSqLocOpt sqLocM2
  rw [listGet_map_range [] 7 _ (by omega), listGet_map_range [] (7 - v) _ (by omega)]
  have hlen_arr : loc2ArrM.toList.length = 28 * (Q_PAIR + 1) := by decide
  have hlen_row : (listGet [] (splitRowsQOpt 28 loc2ArrM.toList) (glCellIdx v o)).length = Q_PAIR + 1 := by
    have hgen : ∀ (r k : Nat) (xs : List Nat), k < r → r * (Q_PAIR + 1) ≤ xs.length →
        (listGet [] (splitRowsQOpt r xs) k).length = Q_PAIR + 1 := by
      intro r; induction r with
      | zero => intro _ _ hk; omega
      | succ r ih =>
        intro k xs hk hlen
        rw [Nat.succ_mul] at hlen
        cases k with
        | zero => simp only [splitRowsQOpt, listGet, List.length_take]; exact Nat.min_eq_left (by omega)
        | succ k' =>
          simp only [splitRowsQOpt, listGet]
          exact ih k' (xs.drop (Q_PAIR + 1)) (Nat.lt_of_succ_lt_succ hk) (by rw [List.length_drop]; omega)
    exact hgen 28 (glCellIdx v o) loc2ArrM.toList (glCellIdx_lt_28 hvo) (by omega)
  rw [listGetN_map _ _ (by omega), listGetN_splitRowsQOpt 28 _ _ _ (glCellIdx_lt_28 hvo) hu,
      listGetN_toList_eq_getD]
  unfold loc2GL256
  rw [if_pos ⟨hvo, hu⟩]; rfl

private theorem k1MLit_len {z m : Nat} (hz : z ≤ Q_PAIR) (hm : m ≤ min z MCAP) :
    (listGet [] (listGet [] k1MLit z) m).length = z + 1 := by
  rw [k1MLit_eq]; unfold buildK1Opt
  rw [listGet_map_range [] (Q_PAIR + 1) _ (by omega),
      listGet_map_range [] (min z MCAP + 1) _ (by omega)]
  dsimp only
  by_cases hmc : MCAP ≤ m
  · rw [if_pos hmc]; unfold b16ExactTbl; rw [listGet_map_range [] (Q_PAIR + 1) _ (by omega), List.length_map, List.length_range]
  · rw [if_neg hmc, List.length_map, List.length_range]

private theorem k2MLit_len {z m : Nat} (hz : z ≤ Q_PAIR) (hm : m ≤ min z MCAP) :
    (listGet [] (listGet [] k2MLit z) m).length = z + 1 := by
  rw [k2MLit_eq]; unfold buildK2Opt
  rw [listGet_map_range [] (Q_PAIR + 1) _ (by omega),
      listGet_map_range [] (min z MCAP + 1) _ (by omega)]
  dsimp only
  by_cases hmc : MCAP ≤ m
  · rw [if_pos hmc]; unfold b16ExactTbl; rw [listGet_map_range [] (Q_PAIR + 1) _ (by omega), List.length_map, List.length_range]
  · rw [if_neg hmc, List.length_map, List.length_range]

private theorem k10DiagLit_len {z : Nat} (hz : z ≤ Q_PAIR) :
    (listGet [] k10DiagLit z).length = z + 1 := by
  rw [k10DiagLit_eq]; unfold diagOfK buildK1Opt
  rw [listGet_map_range [] (Q_PAIR + 1) _ (by omega),
      listGet_map_range [] (Q_PAIR + 1) _ (by omega),
      listGet_map_range [] (min z MCAP + 1) _ (by omega)]
  dsimp only
  by_cases hmc : MCAP ≤ min z MCAP
  · rw [if_pos hmc]; unfold b16ExactTbl; rw [listGet_map_range [] (Q_PAIR + 1) _ (by omega), List.length_map, List.length_range]
  · rw [if_neg hmc, List.length_map, List.length_range]

private theorem k20DiagLit_len {z : Nat} (hz : z ≤ Q_PAIR) :
    (listGet [] k20DiagLit z).length = z + 1 := by
  rw [k20DiagLit_eq]; unfold diagOfK buildK2Opt
  rw [listGet_map_range [] (Q_PAIR + 1) _ (by omega),
      listGet_map_range [] (Q_PAIR + 1) _ (by omega),
      listGet_map_range [] (min z MCAP + 1) _ (by omega)]
  dsimp only
  by_cases hmc : MCAP ≤ min z MCAP
  · rw [if_pos hmc]; unfold b16ExactTbl; rw [listGet_map_range [] (Q_PAIR + 1) _ (by omega), List.length_map, List.length_range]
  · rw [if_neg hmc, List.length_map, List.length_range]

private theorem sqSMLit_get {z m a b : Nat} (hz : z ≤ Q_PAIR) (hm : m ≤ min z MCAP) (hab : a + b ≤ z) :
    listGetN (listGet [] (listGet [] (listGet [] sqSMLit z) m) a) b = sqSEntry false z m a b := by
  rw [sqSMLit_get_eq hz]; unfold buildSqSM_z sqSEntry
  rw [listGet_map_range [] (min z MCAP + 1) _ (by omega),
      listGet_map_range [] (z + 1) _ (by omega),
      listGetN_map_range (z - a + 1) _ (by omega),
      k2MLit_get hz hm (by omega), capPigeonFast_eq hz hab]

private theorem buildKSplit_z_len {is0 : Bool} {z m : Nat} (hz : z ≤ Q_PAIR) (hm : m ≤ min z MCAP) :
    (listGet [] (buildKSplit_z is0 z) m).length = z + 1 := by
  unfold buildKSplit_z
  rw [listGet_map_range [] (min z MCAP + 1) _ (by omega)]
  dsimp only
  by_cases hmc : MCAP ≤ m
  · rw [if_pos hmc]; unfold m16ExactTbl
    rw [listGet_map_range [] (Q_PAIR + 1) _ (by omega), List.length_map, List.length_range]
  · rw [if_neg hmc, List.length_map, List.length_range]

private theorem buildKSplit_z_row_len {is0 : Bool} {z m a : Nat}
    (hz : z ≤ Q_PAIR) (hm : m ≤ min z MCAP) (ha : a ≤ z) :
    (listGet [] (listGet [] (buildKSplit_z is0 z) m) a).length = z - a + 1 := by
  unfold buildKSplit_z
  rw [listGet_map_range [] (min z MCAP + 1) _ (by omega)]
  dsimp only
  by_cases hmc : MCAP ≤ m
  · rw [if_pos hmc]; unfold m16ExactTbl
    rw [listGet_map_range [] (Q_PAIR + 1) _ (by omega),
        listGet_map_range [] (z + 1) _ (by omega), List.length_map, List.length_range]
  · rw [if_neg hmc, listGet_map_range [] (z + 1) _ (by omega), List.length_map, List.length_range]

private theorem wVsDiffMLit_get {z m a b : Nat} (hz : z ≤ Q_PAIR) (hm : m ≤ min z MCAP) (hab : a + b ≤ z) :
    listGetN (listGet [] (listGet [] (listGet [] wVsDiffMLit z) m) a) b =
      kSplitEntry false z m a b := by
  rw [wVsDiffMLit_get_eq hz]
  exact buildKSplit_z_get false hz hm hab

private theorem wVsDiff0DiagLit_get {z a b : Nat} (hz : z ≤ Q_PAIR) (hab : a + b ≤ z) :
    listGetN (listGet [] (listGet [] wVsDiff0DiagLit z) a) b =
      kSplitEntry true z (min z MCAP) a b := by
  rw [wVsDiff0DiagLit_eq]; unfold buildKSplit0Diag
  rw [listGet_map_range [] (Q_PAIR + 1) _ (by omega)]
  exact buildKSplit_z_get true hz le_rfl hab

private theorem capK1MLit_get {z m j k : Nat} (hz : z ≤ Q_PAIR) (hm : m ≤ min z MCAP) (hjk : j + k ≤ z) :
    listGetN (listGet [] (listGet [] (listGet [] capK1MLit z) m) j) k =
      capPigeon z j k (k1Entry false z m j) := by
  rw [capK1MLit_get_eq hz]; unfold buildCapK1_z
  rw [listGet_map_range [] (min z MCAP + 1) _ (by omega),
      listGet_map_range [] (z + 1) _ (by omega),
      listGetN_map_range (z - j + 1) _ (by omega),
      k1MLit_get hz hm (by omega), capPigeonFast_eq hz hjk]

private theorem minK1MLit_get {z m j k : Nat} (hz : z ≤ Q_PAIR) (hm : m ≤ min z MCAP) (hjk : j + k ≤ z) :
    listGetN (listGet [] (listGet [] (listGet [] minK1MLit z) m) j) k =
      min (m16Exact z j k) (k1Entry false z m j) := by
  rw [minK1MLit_get_eq hz]; unfold buildMinK1_z
  rw [listGet_map_range [] (min z MCAP + 1) _ (by omega),
      listGet_map_range [] (z + 1) _ (by omega),
      listGetN_map_range (z - j + 1) _ (by omega),
      k1MLit_get hz hm (by omega), m16ExactTbl_get hz hjk]

private theorem capK10DiagLit_get {z j k : Nat} (hz : z ≤ Q_PAIR) (hjk : j + k ≤ z) :
    listGetN (listGet [] (listGet [] capK10DiagLit z) j) k =
      capPigeon z j k (k1Entry true z (min z MCAP) j) := by
  rw [capK10DiagLit_eq]; unfold buildCapK1Diag
  rw [listGet_map_range [] (Q_PAIR + 1) _ (by omega),
      listGet_map_range [] (z + 1) _ (by omega),
      listGetN_map_range (z - j + 1) _ (by omega),
      k10DiagLit_get hz (by omega), capPigeonFast_eq hz hjk]

private theorem minK10DiagLit_get {z j k : Nat} (hz : z ≤ Q_PAIR) (hjk : j + k ≤ z) :
    listGetN (listGet [] (listGet [] minK10DiagLit z) j) k =
      min (m16Exact z j k) (k1Entry true z (min z MCAP) j) := by
  rw [minK10DiagLit_eq]; unfold buildMinK1Diag
  rw [listGet_map_range [] (Q_PAIR + 1) _ (by omega),
      listGet_map_range [] (z + 1) _ (by omega),
      listGetN_map_range (z - j + 1) _ (by omega),
      k10DiagLit_get hz (by omega), m16ExactTbl_get hz hjk]

/-! ### 4. Structural Layer Spec Lemmas (`Es`, `E1`, `E2`) & `initPairState_rel` -/

private theorem initPairState_rel_opt (q : Nat) : StateRel q initPairState (initPairStateFast q) := by
  refine ⟨by simp [initPairStateFast], ?_, ?_, by simp [initPairStateFast], ?_, ?_, ?_,
    by simp [initPairStateFast], ?_, ?_, ?_, ?_⟩
  · intro z hz; simp only [initPairStateFast]
    rw [listGet_map_range [] (q + 1) _ (by omega), List.length_take, List.length_map, List.length_range]; omega
  · intro z hz m hm; simp only [initPairStateFast, initPairState]
    rw [listGet_map_range [] (q + 1) _ (by omega), listGetN_take _ _ _ (by omega),
        listGetN_map_range (MCAP + 1) _ (by omega), Nat.min_eq_left (hm.trans (min_le_right _ _))]
  · intro z hz; simp only [initPairStateFast]
    rw [listGet_map_range [] (q + 1) _ (by omega), List.length_map, List.length_take, List.length_map, List.length_range]; omega
  · intro z hz m1 hm1; simp only [initPairStateFast]
    rw [listGet_map_range [] (q + 1) _ (by omega)]
    have hlt : m1 < (((List.range (MCAP + 1)).map (fun m1 => (List.range (MCAP + 1)).map fun m2 =>
        pRnd1 (listGetN ((List.range (MCAP + 1)).map tvL1_256) m1 * listGetN ((List.range (MCAP + 1)).map tvL1_256) m2))).take (min z MCAP + 1)).length := by
      rw [List.length_take, List.length_map, List.length_range]; omega
    rw [listGet_map [] [] _ _ hlt, listGet_take [] _ _ _ (by omega), listGet_map_range [] (MCAP + 1) _ (by omega),
        List.length_take, List.length_map, List.length_range]; omega
  · intro z hz m1 hm1 m2 hm2; simp only [initPairStateFast, initPairState]
    rw [listGet_map_range [] (q + 1) _ (by omega)]
    have hlt : m1 < (((List.range (MCAP + 1)).map (fun m1 => (List.range (MCAP + 1)).map fun m2 =>
        pRnd1 (listGetN ((List.range (MCAP + 1)).map tvL1_256) m1 * listGetN ((List.range (MCAP + 1)).map tvL1_256) m2))).take (min z MCAP + 1)).length := by
      rw [List.length_take, List.length_map, List.length_range]; omega
    rw [listGet_map [] [] _ _ hlt, listGet_take [] _ _ _ (by omega), listGet_map_range [] (MCAP + 1) _ (by omega),
        listGetN_take _ _ _ (by omega), listGetN_map_range (MCAP + 1) _ (by omega),
        listGetN_map_range (MCAP + 1) _ (by omega), listGetN_map_range (MCAP + 1) _ (by omega),
        Nat.min_eq_left (hm1.trans (min_le_right _ _)), Nat.min_eq_left (hm2.trans (min_le_right _ _))]
  · intro m1 hm1; simp only [initPairStateFast]
    rw [listGet_map_range [] (min q MCAP + 1) _ (by omega), List.length_map, List.length_range]
  · intro m1 hm1 m2 hm2; simp only [initPairStateFast]
    rw [listGet_map_range [] (min q MCAP + 1) _ (by omega),
        listGet_map_range [] (min (q - m1) MCAP + 1) _ (by omega), List.length_map, List.length_range]
  · intro m1 hm1 m2 hm2 dz1 hdz1; simp only [initPairStateFast]
    rw [listGet_map_range [] (min q MCAP + 1) _ (by omega),
        listGet_map_range [] (min (q - m1) MCAP + 1) _ (by omega),
        listGet_map_range [] (q - m1 - m2 + 1) _ (by omega), List.length_replicate]
  · intro m1 hm1 m2 hm2 dz1 hdz1 dz2 hdz2; simp only [initPairStateFast, initPairState]
    rw [listGet_map_range [] (min q MCAP + 1) _ (by omega),
        listGet_map_range [] (min (q - m1) MCAP + 1) _ (by omega),
        listGet_map_range [] (q - m1 - m2 + 1) _ (by omega),
        listGetN_replicate _ _ _ (by omega),
        listGet_map_range [] (MCAP + 1) _ (by omega),
        listGetN_map_range (MCAP + 1) _ (by omega),
        listGetN_map_range (MCAP + 1) _ (by omega),
        listGetN_map_range (MCAP + 1) _ (by omega),
        Nat.min_eq_left (hm1.trans (min_le_right _ _)), Nat.min_eq_left (hm2.trans (min_le_right _ _))]

private theorem stepRow16_length (r0 r1 : List Nat) : (stepRow16 r0 r1).length = min r0.length r1.length := by
  induction r0 generalizing r1 with
  | nil => simp [stepRow16]
  | cons a as ih => cases r1 with | nil => simp [stepRow16] | cons b bs => simp [stepRow16, ih bs]

private theorem listGetN_stepRow16 (r0 r1 : List Nat) {m : Nat} (h0 : m < r0.length) (h1 : m < r1.length) :
    listGetN (stepRow16 r0 r1) m = cdiv (listGetN r1 m + 15 * listGetN r0 m) 16 := by
  induction r0 generalizing r1 m with
  | nil => simp at h0
  | cons a as ih => cases r1 with
    | nil => simp at h1
    | cons b bs => cases m with | zero => rfl | succ m' => exact ih bs (Nat.lt_of_succ_lt_succ h0) (Nat.lt_of_succ_lt_succ h1)

private theorem stepEsLayer_length (ls : List (List Nat)) : (stepEsLayer ls).length = ls.length - 1 := by
  induction ls with
  | nil => rfl
  | cons r0 rest ih => cases rest with | nil => rfl | cons r1 rs => simp only [stepEsLayer, List.length_cons, ih]; omega

private theorem listGet_stepEsLayer (ls : List (List Nat)) {z : Nat} (hz : z + 1 < ls.length) :
    listGet [] (stepEsLayer ls) z = stepRow16 (listGet [] ls z) (listGet [] ls (z + 1)) := by
  induction ls generalizing z with
  | nil => simp at hz
  | cons r0 rest ih => cases rest with
    | nil => simp at hz
    | cons r1 rs => cases z with | zero => rfl | succ z' => exact ih (Nat.lt_of_succ_lt_succ hz)

private theorem buildEsLayers_spec (vs : Nat → Nat → Nat) (q : Nat) :
    ∀ (rem : Nat) (cur : List (List Nat)) (n : Nat), rem ≤ n → n ≤ q →
      cur.length = q - (n - rem) + 1 →
      (∀ z ≤ q - (n - rem), (listGet [] cur z).length = min z MCAP + 1) →
      (∀ z ≤ q - (n - rem), ∀ m ≤ min z MCAP, listGetN (listGet [] cur z) m = esStep vs (n - rem) z m) →
      ∀ r ≤ rem, ∀ z ≤ q - (n - rem + r), ∀ m ≤ min z MCAP,
        listGetN (listGet [] (listGet [] (buildEsLayers cur rem) r) z) m = esStep vs (n - rem + r) z m := by
  intro rem; induction rem with
  | zero =>
    intro cur n _ _ _ _ hval r hr z hz m hm
    have hr0 : r = 0 := by omega
    subst hr0; simpa [buildEsLayers, listGet] using hval z hz m hm
  | succ rem ih =>
    intro cur n hle hnq hlen hrow hval r hr z hz m hm
    cases r with
    | zero => simpa [buildEsLayers, listGet] using hval z hz m hm
    | succ r' =>
      simp only [buildEsLayers, listGet]
      have hlen' : (stepEsLayer cur).length = q - (n - rem) + 1 := by rw [stepEsLayer_length, hlen]; omega
      have hrow' : ∀ z' ≤ q - (n - rem), (listGet [] (stepEsLayer cur) z').length = min z' MCAP + 1 := by
        intro z' hz'
        rw [listGet_stepEsLayer cur (by omega), stepRow16_length, hrow z' (by omega), hrow (z' + 1) (by omega)]; omega
      have hval' : ∀ z' ≤ q - (n - rem), ∀ m' ≤ min z' MCAP,
          listGetN (listGet [] (stepEsLayer cur) z') m' = esStep vs (n - rem) z' m' := by
        intro z' hz' m' hm'
        rw [listGet_stepEsLayer cur (by omega), listGetN_stepRow16 _ _ (by rw [hrow z' (by omega)]; omega)
          (by rw [hrow (z' + 1) (by omega)]; omega),
          hval (z' + 1) (by omega) m' (by omega), hval z' (by omega) m' hm',
          show n - rem = (n - (rem + 1)) + 1 by omega]; rfl
      have hres := ih (stepEsLayer cur) n (by omega) hnq hlen' hrow' hval' r' (by omega) z (by omega) m hm
      rwa [show n - rem + r' = n - (rem + 1) + (r' + 1) by omega] at hres

private theorem buildEsLayers_get {q : Nat} {st : PairState} {stF : PairStateFast}
    (hrel : StateRel q st stF) {rem z m : Nat} (hrem : rem ≤ q) (hz : z ≤ q - rem) (hm : m ≤ min z MCAP) :
    listGetN (listGet [] (listGet [] (buildEsLayers stF.vs q) rem) z) m = esStep st.vs rem z m := by
  have h := buildEsLayers_spec st.vs q q stF.vs q le_rfl le_rfl (by simpa using hrel.1)
    (by simpa using hrel.2.1) (by simpa [esStep] using hrel.2.2.1) rem hrem z (by omega) m hm
  simpa using h

private theorem stepMat16_length (m0 m1 : List (List Nat)) :
    (stepMat16 m0 m1).length = min m0.length m1.length := by
  induction m0 generalizing m1 with
  | nil => simp [stepMat16]
  | cons a as ih => cases m1 with | nil => simp [stepMat16] | cons b bs => simp [stepMat16, ih bs]

private theorem listGet_stepMat16 (m0 m1 : List (List Nat)) {i : Nat} (h0 : i < m0.length) (h1 : i < m1.length) :
    listGet [] (stepMat16 m0 m1) i = stepRow16 (listGet [] m0 i) (listGet [] m1 i) := by
  induction m0 generalizing m1 i with
  | nil => simp at h0
  | cons a as ih => cases m1 with
    | nil => simp at h1
    | cons b bs => cases i with | zero => rfl | succ i' => exact ih bs (Nat.lt_of_succ_lt_succ h0) (Nat.lt_of_succ_lt_succ h1)

private theorem stepE1Layer_length (ls : List (List (List Nat))) : (stepE1Layer ls).length = ls.length - 1 := by
  induction ls with
  | nil => rfl
  | cons r0 rest ih => cases rest with | nil => rfl | cons r1 rs => simp only [stepE1Layer, List.length_cons, ih]; omega

private theorem listGet_stepE1Layer (ls : List (List (List Nat))) {z : Nat} (hz : z + 1 < ls.length) :
    listGet [] (stepE1Layer ls) z = stepMat16 (listGet [] ls z) (listGet [] ls (z + 1)) := by
  induction ls generalizing z with
  | nil => simp at hz
  | cons r0 rest ih => cases rest with
    | nil => simp at hz
    | cons r1 rs => cases z with | zero => rfl | succ z' => exact ih (Nat.lt_of_succ_lt_succ hz)

private theorem buildE1Layers_spec (v1 : Nat → Nat → Nat → Nat) (q : Nat) :
    ∀ (rem : Nat) (cur : List (List (List Nat))) (n : Nat), rem ≤ n → n ≤ q →
      cur.length = q - (n - rem) + 1 →
      (∀ z ≤ q - (n - rem), (listGet [] cur z).length = min z MCAP + 1) →
      (∀ z ≤ q - (n - rem), ∀ m1 ≤ min z MCAP, (listGet [] (listGet [] cur z) m1).length = min z MCAP + 1) →
      (∀ z ≤ q - (n - rem), ∀ m1 ≤ min z MCAP, ∀ m2 ≤ min z MCAP,
        listGetN (listGet [] (listGet [] cur z) m1) m2 = e1Step v1 (n - rem) z m1 m2) →
      ∀ r ≤ rem, ∀ z ≤ q - (n - rem + r), ∀ m1 ≤ min z MCAP, ∀ m2 ≤ min z MCAP,
        listGetN (listGet [] (listGet [] (listGet [] (buildE1Layers cur rem) r) z) m1) m2 =
          e1Step v1 (n - rem + r) z m1 m2 := by
  intro rem; induction rem with
  | zero =>
    intro cur n _ _ _ _ _ hval r hr z hz m1 hm1 m2 hm2
    have hr0 : r = 0 := by omega
    subst hr0; simpa [buildE1Layers, listGet] using hval z hz m1 hm1 m2 hm2
  | succ rem ih =>
    intro cur n hle hnq hlen hrow1 hrow2 hval r hr z hz m1 hm1 m2 hm2
    cases r with
    | zero => simpa [buildE1Layers, listGet] using hval z hz m1 hm1 m2 hm2
    | succ r' =>
      simp only [buildE1Layers, listGet]
      have hlen' : (stepE1Layer cur).length = q - (n - rem) + 1 := by rw [stepE1Layer_length, hlen]; omega
      have hrow1' : ∀ z' ≤ q - (n - rem), (listGet [] (stepE1Layer cur) z').length = min z' MCAP + 1 := by
        intro z' hz'
        rw [listGet_stepE1Layer cur (by omega), stepMat16_length, hrow1 z' (by omega), hrow1 (z' + 1) (by omega)]; omega
      have hrow2' : ∀ z' ≤ q - (n - rem), ∀ m1' ≤ min z' MCAP,
          (listGet [] (listGet [] (stepE1Layer cur) z') m1').length = min z' MCAP + 1 := by
        intro z' hz' m1' hm1'
        rw [listGet_stepE1Layer cur (by omega),
            listGet_stepMat16 _ _ (by rw [hrow1 z' (by omega)]; omega) (by rw [hrow1 (z' + 1) (by omega)]; omega),
            stepRow16_length, hrow2 z' (by omega) m1' hm1', hrow2 (z' + 1) (by omega) m1' (by omega)]; omega
      have hval' : ∀ z' ≤ q - (n - rem), ∀ m1' ≤ min z' MCAP, ∀ m2' ≤ min z' MCAP,
          listGetN (listGet [] (listGet [] (stepE1Layer cur) z') m1') m2' = e1Step v1 (n - rem) z' m1' m2' := by
        intro z' hz' m1' hm1' m2' hm2'
        rw [listGet_stepE1Layer cur (by omega),
            listGet_stepMat16 _ _ (by rw [hrow1 z' (by omega)]; omega) (by rw [hrow1 (z' + 1) (by omega)]; omega),
            listGetN_stepRow16 _ _ (by rw [hrow2 z' (by omega) m1' hm1']; omega)
              (by rw [hrow2 (z' + 1) (by omega) m1' (by omega)]; omega),
            hval (z' + 1) (by omega) m1' (by omega) m2' (by omega), hval z' (by omega) m1' hm1' m2' hm2',
            show n - rem = (n - (rem + 1)) + 1 by omega]; rfl
      have hres := ih (stepE1Layer cur) n (by omega) hnq hlen' hrow1' hrow2' hval' r' (by omega) z (by omega) m1 hm1 m2 hm2
      rwa [show n - rem + r' = n - (rem + 1) + (r' + 1) by omega] at hres

private theorem buildE1Layers_get {q : Nat} {st : PairState} {stF : PairStateFast}
    (hrel : StateRel q st stF) {rem z m1 m2 : Nat} (hrem : rem ≤ q) (hz : z ≤ q - rem)
    (hm1 : m1 ≤ min z MCAP) (hm2 : m2 ≤ min z MCAP) :
    listGetN (listGet [] (listGet [] (listGet [] (buildE1Layers stF.v1 q) rem) z) m1) m2 =
      e1Step st.v1 rem z m1 m2 := by
  have h := buildE1Layers_spec st.v1 q q stF.v1 q le_rfl le_rfl (by simpa using hrel.2.2.2.1)
    (by simpa using hrel.2.2.2.2.1) (by simpa using hrel.2.2.2.2.2.1)
    (by simpa [e1Step] using hrel.2.2.2.2.2.2.1) rem hrem z (by omega) m1 hm1 m2 hm2
  simpa using h

private theorem zipRow16_length (r0 r1 : List Nat) :
    (zipRow16 r0 r1).length = min (r0.length - 1) r1.length := by
  induction r0 generalizing r1 with
  | nil => simp [zipRow16]
  | cons a rest ih => cases rest with
    | nil => simp [zipRow16]
    | cons a' as => cases r1 with | nil => simp [zipRow16] | cons b bs => simp only [zipRow16, List.length_cons, ih bs]; omega

private theorem listGetN_zipRow16 (r0 r1 : List Nat) {j : Nat}
    (h0 : j + 1 < r0.length) (h1 : j < r1.length) :
    listGetN (zipRow16 r0 r1) j =
      cdiv (listGetN r1 j + listGetN r0 (j + 1) + 14 * listGetN r0 j) 16 := by
  induction r0 generalizing r1 j with
  | nil => simp at h0
  | cons a rest ih => cases rest with
    | nil => simp at h0
    | cons a' as => cases r1 with
      | nil => simp at h1
      | cons b bs => cases j with | zero => rfl | succ j' => exact ih bs (Nat.lt_of_succ_lt_succ h0) (Nat.lt_of_succ_lt_succ h1)

private theorem stepTri_length (tri : List (List Nat)) : (stepTri tri).length = tri.length - 1 := by
  induction tri with
  | nil => rfl
  | cons r0 rest ih => cases rest with | nil => rfl | cons r1 rs => simp only [stepTri, List.length_cons, ih]; omega

private theorem listGet_stepTri (tri : List (List Nat)) {i : Nat} (hi : i + 1 < tri.length) :
    listGet [] (stepTri tri) i = zipRow16 (listGet [] tri i) (listGet [] tri (i + 1)) := by
  induction tri generalizing i with
  | nil => simp at hi
  | cons r0 rest ih => cases rest with
    | nil => simp at hi
    | cons r1 rs => cases i with | zero => rfl | succ i' => exact ih (Nat.lt_of_succ_lt_succ hi)

private theorem buildE2Layers_spec (v2 : Nat → Nat → Nat → Nat → Nat) (q : Nat) :
    ∀ (rem : Nat) (cur : List (List (List (List Nat)))) (n : Nat), rem ≤ n → n ≤ q →
      cur.length = min q MCAP + 1 →
      (∀ m1 ≤ min q MCAP, (listGet [] cur m1).length = min (q - m1) MCAP + 1) →
      (∀ m1 ≤ min q MCAP, ∀ m2 ≤ min (q - m1) MCAP,
        m1 + m2 + (n - rem) ≤ q →
        (listGet [] (listGet [] cur m1) m2).length = q - (n - rem) - m1 - m2 + 1) →
      (∀ m1 ≤ min q MCAP, ∀ m2 ≤ min (q - m1) MCAP,
        m1 + m2 + (n - rem) ≤ q →
        ∀ dz1 ≤ q - (n - rem) - m1 - m2,
          (listGet [] (listGet [] (listGet [] cur m1) m2) dz1).length =
            q - (n - rem) - m1 - m2 - dz1 + 1) →
      (∀ m1 ≤ min q MCAP, ∀ m2 ≤ min (q - m1) MCAP,
        m1 + m2 + (n - rem) ≤ q →
        ∀ dz1 ≤ q - (n - rem) - m1 - m2, ∀ dz2 ≤ q - (n - rem) - m1 - m2 - dz1,
          listGetN (listGet [] (listGet [] (listGet [] cur m1) m2) dz1) dz2 =
            e2Step v2 (n - rem) (m1 + dz1) m1 (m2 + dz2) m2) →
      ∀ r ≤ rem, ∀ m1 ≤ min q MCAP, ∀ m2 ≤ min (q - m1) MCAP,
        m1 + m2 + (n - rem + r) ≤ q →
        (listGet [] (listGet [] (listGet [] (buildE2Layers cur rem) r) m1) m2).length =
          q - (n - rem + r) - m1 - m2 + 1 ∧
        (∀ dz1 ≤ q - (n - rem + r) - m1 - m2,
          (listGet [] (listGet [] (listGet [] (listGet [] (buildE2Layers cur rem) r) m1) m2) dz1).length =
            q - (n - rem + r) - m1 - m2 - dz1 + 1) ∧
        (∀ dz1 ≤ q - (n - rem + r) - m1 - m2, ∀ dz2 ≤ q - (n - rem + r) - m1 - m2 - dz1,
          listGetN (listGet [] (listGet [] (listGet [] (listGet [] (buildE2Layers cur rem) r) m1) m2) dz1) dz2 =
            e2Step v2 (n - rem + r) (m1 + dz1) m1 (m2 + dz2) m2) := by
  intro rem; induction rem with
  | zero =>
    intro cur n _ _ _ _ htlen hrlen hval r hr m1 hm1 m2 hm2 hsum
    have hr0 : r = 0 := by omega
    subst hr0; simp only [buildE2Layers, listGet, Nat.add_zero]
    exact ⟨htlen m1 hm1 m2 hm2 hsum, hrlen m1 hm1 m2 hm2 hsum, hval m1 hm1 m2 hm2 hsum⟩
  | succ rem ih =>
    intro cur n hle hnq hlen1 hlen2 htlen hrlen hval r hr m1 hm1 m2 hm2 hsum
    cases r with
    | zero =>
      simp only [buildE2Layers, listGet, Nat.add_zero]
      exact ⟨htlen m1 hm1 m2 hm2 hsum, hrlen m1 hm1 m2 hm2 hsum, hval m1 hm1 m2 hm2 hsum⟩
    | succ r' =>
      simp only [buildE2Layers, listGet]
      have hget_step : ∀ m1' ≤ min q MCAP, ∀ m2' ≤ min (q - m1') MCAP,
          listGet [] (listGet [] (stepE2Layer cur) m1') m2' =
            stepTri (listGet [] (listGet [] cur m1') m2') := by
        intro m1' hm1' m2' hm2'; unfold stepE2Layer
        rw [listGet_map [] [] _ cur (by omega),
            listGet_map [] [] stepTri (listGet [] cur m1') (by rw [hlen2 m1' hm1']; omega)]
      have hlen1' : (stepE2Layer cur).length = min q MCAP + 1 := by unfold stepE2Layer; rw [List.length_map, hlen1]
      have hlen2' : ∀ m1' ≤ min q MCAP, (listGet [] (stepE2Layer cur) m1').length = min (q - m1') MCAP + 1 := by
        intro m1' hm1'; unfold stepE2Layer; rw [listGet_map [] [] _ cur (by omega), List.length_map, hlen2 m1' hm1']
      have htlen' : ∀ m1' ≤ min q MCAP, ∀ m2' ≤ min (q - m1') MCAP, m1' + m2' + (n - rem) ≤ q →
          (listGet [] (listGet [] (stepE2Layer cur) m1') m2').length = q - (n - rem) - m1' - m2' + 1 := by
        intro m1' hm1' m2' hm2' hs; rw [hget_step m1' hm1' m2' hm2', stepTri_length, htlen m1' hm1' m2' hm2' (by omega)]; omega
      have hrlen' : ∀ m1' ≤ min q MCAP, ∀ m2' ≤ min (q - m1') MCAP, m1' + m2' + (n - rem) ≤ q →
          ∀ dz1 ≤ q - (n - rem) - m1' - m2',
            (listGet [] (listGet [] (listGet [] (stepE2Layer cur) m1') m2') dz1).length =
              q - (n - rem) - m1' - m2' - dz1 + 1 := by
        intro m1' hm1' m2' hm2' hs dz1 hdz1
        rw [hget_step m1' hm1' m2' hm2', listGet_stepTri _ (by rw [htlen m1' hm1' m2' hm2' (by omega)]; omega),
            zipRow16_length, hrlen m1' hm1' m2' hm2' (by omega) dz1 (by omega),
            hrlen m1' hm1' m2' hm2' (by omega) (dz1 + 1) (by omega)]; omega
      have hval' : ∀ m1' ≤ min q MCAP, ∀ m2' ≤ min (q - m1') MCAP, m1' + m2' + (n - rem) ≤ q →
          ∀ dz1 ≤ q - (n - rem) - m1' - m2', ∀ dz2 ≤ q - (n - rem) - m1' - m2' - dz1,
            listGetN (listGet [] (listGet [] (listGet [] (stepE2Layer cur) m1') m2') dz1) dz2 =
              e2Step v2 (n - rem) (m1' + dz1) m1' (m2' + dz2) m2' := by
        intro m1' hm1' m2' hm2' hs dz1 hdz1 dz2 hdz2
        rw [hget_step m1' hm1' m2' hm2', listGet_stepTri _ (by rw [htlen m1' hm1' m2' hm2' (by omega)]; omega),
            listGetN_zipRow16 _ _ (by rw [hrlen m1' hm1' m2' hm2' (by omega) dz1 (by omega)]; omega)
              (by rw [hrlen m1' hm1' m2' hm2' (by omega) (dz1 + 1) (by omega)]; omega),
            hval m1' hm1' m2' hm2' (by omega) (dz1 + 1) (by omega) dz2 (by omega),
            hval m1' hm1' m2' hm2' (by omega) dz1 (by omega) (dz2 + 1) (by omega),
            hval m1' hm1' m2' hm2' (by omega) dz1 (by omega) dz2 (by omega),
            show n - rem = (n - (rem + 1)) + 1 by omega,
            show m1' + (dz1 + 1) = (m1' + dz1) + 1 by omega,
            show m2' + (dz2 + 1) = (m2' + dz2) + 1 by omega]; rfl
      have hres := ih (stepE2Layer cur) n (by omega) hnq hlen1' hlen2' htlen' hrlen' hval'
        r' (by omega) m1 hm1 m2 hm2 (by omega)
      have heq : n - rem + r' = n - (rem + 1) + (r' + 1) := by omega
      rwa [heq] at hres

private theorem buildE2Layers_all {q : Nat} {st : PairState} {stF : PairStateFast}
    (hrel : StateRel q st stF) {rem m1 m2 : Nat}
    (hrem : rem ≤ q) (hm1 : m1 ≤ min q MCAP) (hm2 : m2 ≤ min (q - m1) MCAP) (hsum : m1 + m2 + rem ≤ q) :
    (listGet [] (listGet [] (listGet [] (buildE2Layers stF.v2 q) rem) m1) m2).length = q - rem - m1 - m2 + 1 ∧
    (∀ dz1 ≤ q - rem - m1 - m2,
      (listGet [] (listGet [] (listGet [] (listGet [] (buildE2Layers stF.v2 q) rem) m1) m2) dz1).length =
        q - rem - m1 - m2 - dz1 + 1) ∧
    (∀ dz1 ≤ q - rem - m1 - m2, ∀ dz2 ≤ q - rem - m1 - m2 - dz1,
      listGetN (listGet [] (listGet [] (listGet [] (listGet [] (buildE2Layers stF.v2 q) rem) m1) m2) dz1) dz2 =
        e2Step st.v2 rem (m1 + dz1) m1 (m2 + dz2) m2) := by
  have h := buildE2Layers_spec st.v2 q q stF.v2 q le_rfl le_rfl
    hrel.2.2.2.2.2.2.2.1 hrel.2.2.2.2.2.2.2.2.1
    (fun m1 hm1 m2 hm2 _ => by simpa using hrel.2.2.2.2.2.2.2.2.2.1 m1 hm1 m2 hm2)
    (fun m1 hm1 m2 hm2 _ dz1 hdz1 => by simpa using hrel.2.2.2.2.2.2.2.2.2.2.1 m1 hm1 m2 hm2 dz1 (by omega))
    (fun m1 hm1 m2 hm2 _ dz1 hdz1 dz2 hdz2 => by
      simpa [e2Step] using hrel.2.2.2.2.2.2.2.2.2.2.2 m1 hm1 m2 hm2 dz1 (by omega) dz2 (by omega))
    rem hrem m1 hm1 m2 hm2 (by omega)
  simpa using h

/-! ### 5. Exact Equivalence of `stepVsOpt`, `stepV1UpOpt`, `computeS2OptMid/0`, `evalS2OptMid/0` -/

private theorem diagEsOf_get {q : Nat} {st : PairState} {stF : PairStateFast}
    (hrel : StateRel q st stF) {z j : Nat} (hz : z ≤ q) (hj : j ≤ z) :
    listGetN (listGet [] (diagEsOf q (buildEsLayers stF.vs q)) z) j =
      esStep st.vs (q - z) j (min j MCAP) := by
  unfold diagEsOf
  rw [listGet_map_range [] (q + 1) _ (by omega), listGetN_map_range (z + 1) _ (by omega)]
  exact buildEsLayers_get hrel (by omega) (by omega) le_rfl

private theorem diagE2Of_get {q : Nat} {st : PairState} {stF : PairStateFast}
    (hrel : StateRel q st stF) {z a b : Nat} (hz : z ≤ q) (hab : a + b ≤ z) :
    listGetN (listGet [] (listGet [] (diagE2Of q (buildE2Layers stF.v2 q)) z) a) b =
      e2Step st.v2 (q - z) a (min a MCAP) b (min b MCAP) := by
  unfold diagE2Of
  rw [listGet_map_range [] (q + 1) _ (by omega),
      listGet_map_range [] (z + 1) _ (by omega),
      listGetN_map_range (z - a + 1) _ (by omega)]
  have hall := buildE2Layers_all hrel (rem := q - z) (m1 := min a MCAP) (m2 := min b MCAP)
    (by omega) (by omega) (by omega) (by omega)
  have hval := hall.2.2 (a - min a MCAP) (by omega) (b - min b MCAP) (by omega)
  rw [show min a MCAP + (a - min a MCAP) = a by omega,
      show min b MCAP + (b - min b MCAP) = b by omega] at hval
  exact hval

private theorem stepVsOpt_get {q : Nat} (hq : q ≤ Q_PAIR) {st : PairState} {stF : PairStateFast}
    (hrel : StateRel q st stF) {z m : Nat} (hz : z ≤ q) (hm : m ≤ min z MCAP) :
    listGetN (listGet [] (stepVsOpt q (buildEsLayers stF.vs q) (buildE2Layers stF.v2 q)) z) m =
      stepVsDef q false st z m := by
  unfold stepVsOpt stepVsDef
  rw [listGet_map_range [] (q + 1) _ (by omega),
      listGetN_map_range (min z MCAP + 1) _ (by omega),
      Nat.min_eq_left (hm.trans (min_le_right _ _))]
  have hS : dotNat (listGet [] (listGet [] k2MLit z) m) (listGet [] (diagEsOf q (buildEsLayers stF.vs q)) z) =
      ∑ j ∈ Finset.range (z + 1), k2Entry false z m j * esStep st.vs (q - z) j (min j MCAP) := by
    rw [dotNat_eq_sum _ _ (z + 1) (k2MLit_len (by omega) hm) (by
      unfold diagEsOf; rw [listGet_map_range [] (q + 1) _ (by omega), List.length_map, List.length_range])]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ z := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [k2MLit_get (by omega) hm hj', diagEsOf_get hrel hz hj']
  have hD : dot2Nat (listGet [] (listGet [] wVsDiffMLit z) m) (listGet [] (diagE2Of q (buildE2Layers stF.v2 q)) z) =
      ∑ a ∈ Finset.range (z + 1), ∑ b ∈ Finset.range (z - a + 1),
        kSplitEntry false z m a b *
          e2Step st.v2 (q - z) a (min a MCAP) b (min b MCAP) := by
    rw [dot2Nat_eq_sum _ _ (z + 1) (fun a => z - a + 1)]
    · refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
      have ha' : a ≤ z := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have hb' : b ≤ z - a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
      rw [wVsDiffMLit_get (by omega) hm (by omega), diagE2Of_get hrel hz (by omega)]
    · rw [wVsDiffMLit_get_eq (by omega)]
      exact buildKSplit_z_len (by omega) hm
    · unfold diagE2Of; rw [listGet_map_range [] (q + 1) _ (by omega), List.length_map, List.length_range]
    · intro a ha
      rw [wVsDiffMLit_get_eq (by omega)]
      exact buildKSplit_z_row_len (by omega) hm (Nat.lt_succ_iff.mp ha)
    · intro a ha
      unfold diagE2Of
      rw [listGet_map_range [] (q + 1) _ (by omega),
          listGet_map_range [] (z + 1) _ ha, List.length_map, List.length_range]
  rw [hS, hD]

/-- Regroup a triple sum over `(v1, v2, jc)` by diagonal `j = v1 + v2 + jc`. -/
private theorem sum_triple_by_diag {m1 m2 c : Nat} (F : Nat → Nat → Nat → Nat) (G : Nat → Nat) :
    ∑ v1 ∈ Finset.range (m1 + 1), ∑ v2 ∈ Finset.range (m2 + 1), ∑ jc ∈ Finset.range (c + 1),
      F v1 v2 jc * G (v1 + v2 + jc) =
    ∑ j ∈ Finset.range (m1 + m2 + c + 1),
      (∑ v1 ∈ Finset.range (m1 + 1), ∑ v2 ∈ Finset.range (m2 + 1),
        if v1 + v2 ≤ j ∧ j ≤ v1 + v2 + c then F v1 v2 (j - v1 - v2) else 0) * G j := by
  have hpush : ∀ j,
      (∑ v1 ∈ Finset.range (m1 + 1), ∑ v2 ∈ Finset.range (m2 + 1),
        if v1 + v2 ≤ j ∧ j ≤ v1 + v2 + c then F v1 v2 (j - v1 - v2) else 0) * G j =
      ∑ v1 ∈ Finset.range (m1 + 1), ∑ v2 ∈ Finset.range (m2 + 1),
        if v1 + v2 ≤ j ∧ j ≤ v1 + v2 + c then F v1 v2 (j - v1 - v2) * G j else 0 := by
    intro j
    simp_rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun v1 _ => Finset.sum_congr rfl fun v2 _ => ?_
    split_ifs <;> simp
  symm
  simp_rw [hpush]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v1 hv1 => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v2 hv2 => ?_
  have hv1' : v1 ≤ m1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv1)
  have hv2' : v2 ≤ m2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv2)
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun jc _ => v1 + v2 + jc) ?_ ?_ ?_ ?_
  · intro jc hjc
    have hjc' : jc ≤ c := Nat.lt_succ_iff.mp (Finset.mem_range.mp hjc)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
  · intro a _ b _ h; omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    exact ⟨j - v1 - v2, Finset.mem_range.mpr (by omega), by omega⟩
  · intro jc _; rw [show v1 + v2 + jc - v1 - v2 = jc by omega]

private theorem stepV1UpOpt_get {q : Nat} (hq : q ≤ Q_PAIR) {st : PairState} {stF : PairStateFast}
    (hrel : StateRel q st stF) {z m1 dm : Nat} (hz : z ≤ q)
    (hm1 : m1 ≤ min z MCAP) (hdm : dm ≤ min z MCAP - m1) :
    listGetN (listGet [] (listGet [] (stepV1UpOpt q (buildEsLayers stF.vs q) (buildE2Layers stF.v2 q)) z) m1) dm =
      stepV1Raw q st z m1 (m1 + dm) := by
  unfold stepV1UpOpt stepV1Raw
  rw [listGet_map_range [] (q + 1) _ (by omega),
      listGet_map_range [] (min z MCAP + 1) _ (by omega),
      listGetN_map_range (min z MCAP + 1 - m1) _ (by omega)]
  set m2 := m1 + dm
  have hm2 : m2 ≤ min z MCAP := by omega
  by_cases hsum : m1 + m2 ≤ z
  · rw [if_pos hsum, if_pos hsum]
    have hSame : dotNat (listGet [] (listGet [] (listGet [] w1SameLit z) m1) dm)
        (listGet [] (diagEsOf q (buildEsLayers stF.vs q)) z) =
        ∑ v1 ∈ Finset.range (m1 + 1), ∑ v2 ∈ Finset.range (m2 + 1), ∑ jc ∈ Finset.range (z - m1 - m2 + 1),
          m1.choose v1 * m2.choose v2 * (z - m1 - m2).choose jc * 15 ^ (z - (v1 + v2 + jc)) *
            pRnd1 ((if m1 = MCAP then PUNIT else sqLocM2 v1 (m1 - v1) (m2 - v2 + (z - m1 - m2 - jc))) *
                   (if m2 = MCAP then PUNIT else sqLocM2 v2 (m2 - v2) (m1 - v1 + (z - m1 - m2 - jc)))) *
            esStep st.vs (q - z) (v1 + v2 + jc) (min (v1 + v2 + jc) MCAP) := by
      rw [w1SameLit_get_eq (by omega)]; unfold buildW1Same_z
      rw [listGet_map_range [] (min z MCAP + 1) _ (by omega),
          listGet_map_range [] (min z MCAP + 1 - m1) _ (by omega),
          if_pos hsum]
      rw [dotNat_eq_sum _ _ (z + 1) (by rw [List.length_map, List.length_range]) (by
        unfold diagEsOf; rw [listGet_map_range [] (q + 1) _ (by omega), List.length_map, List.length_range])]
      have htri := sum_triple_by_diag (m1 := m1) (m2 := m2) (c := z - m1 - m2)
        (F := fun v1 v2 jc =>
          m1.choose v1 * m2.choose v2 * (z - m1 - m2).choose jc * 15 ^ (z - (v1 + v2 + jc)) *
            pRnd1 ((if m1 = MCAP then PUNIT else sqLocM2 v1 (m1 - v1) (m2 - v2 + (z - m1 - m2 - jc))) *
                   (if m2 = MCAP then PUNIT else sqLocM2 v2 (m2 - v2) (m1 - v1 + (z - m1 - m2 - jc)))))
        (G := fun j => esStep st.vs (q - z) j (min j MCAP))
      rw [show m1 + m2 + (z - m1 - m2) = z by omega] at htri
      rw [htri]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j ≤ z := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [listGetN_map_range (z + 1) _ (by omega), diagEsOf_get hrel hz hj']
      congr 1
      unfold w1SameEntry
      dsimp only
      have hfold2 : ∀ (n1 n2 : Nat) (f : Nat → Nat → Nat),
          (List.range n1).foldl (fun acc1 a => (List.range n2).foldl (fun acc2 b => acc2 + f a b) acc1) 0 =
            ∑ a ∈ Finset.range n1, ∑ b ∈ Finset.range n2, f a b := by
        intro n1 n2 f
        have hs (a acc1) := foldl_add_range n2 (f a) acc1
        simp_rw [hs]; simpa using foldl_add_range n1 (fun a => ∑ b ∈ Finset.range n2, f a b) 0
      -- Rewrite the `if ... then acc2 + ... else acc2` inside the inner foldl
      have hite_fold : ∀ (n1 n2 : Nat) (P : Nat → Nat → Prop) [∀ a b, Decidable (P a b)] (f : Nat → Nat → Nat),
          (List.range n1).foldl (fun acc1 a =>
            (List.range n2).foldl (fun acc2 b => if P a b then acc2 + f a b else acc2) acc1) 0 =
          ∑ a ∈ Finset.range n1, ∑ b ∈ Finset.range n2, if P a b then f a b else 0 := by
        intro n1 n2 P _ f
        have hstep : ∀ a b acc2, (if P a b then acc2 + f a b else acc2) = acc2 + (if P a b then f a b else 0) := by
          intro a b acc2; split_ifs <;> omega
        simp_rw [hstep]; exact hfold2 n1 n2 _
      rw [hite_fold]
      refine Finset.sum_congr rfl fun v1 hv1 => Finset.sum_congr rfl fun v2 hv2 => ?_
      have hv1' : v1 ≤ m1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv1)
      have hv2' : v2 ≤ m2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv2)
      by_cases hcond : v1 + v2 ≤ j ∧ j ≤ v1 + v2 + (z - m1 - m2)
      · rw [if_pos hcond, if_pos hcond]
        have hjeq : v1 + v2 + (j - v1 - v2) = j := by omega
        rw [hjeq, choose17Tbl_get (by omega) hv1', choose17Tbl_get (by omega) hv2',
            choose17Tbl_get (by omega) (by omega), pow15Tbl_get (by omega)]
        congr 1; congr 1; congr 1
        · by_cases hm1c : m1 = MCAP
          · simp only [hm1c, ↓reduceIte]
          · simp only [hm1c, ↓reduceIte]
            have hm1_6 : m1 ≤ 6 := by unfold MCAP at hm1c; have := hm1.trans (min_le_right _ _); unfold MCAP at this; omega
            exact sqLocLit_get (v := v1) (o := m1 - v1) (u := m2 - v2 + (z - m1 - m2 - (j - v1 - v2))) (by omega) (by omega)
        · by_cases hm2c : m2 = MCAP
          · dsimp only [m2] at hm2c; simp only [m2, hm2c, ↓reduceIte]
          · dsimp only [m2] at hm2c; simp only [m2, hm2c, ↓reduceIte]
            have hm2_6 : m1 + dm ≤ 6 := by unfold MCAP at hm2c; have := hm2.trans (min_le_right _ _); dsimp only [m2] at this; unfold MCAP at this; omega
            exact sqLocLit_get (v := v2) (o := m1 + dm - v2) (u := m1 - v1 + (z - m1 - (m1 + dm) - (j - v1 - v2))) (by omega) (by omega)
      · rw [if_neg hcond, if_neg hcond]
    have hDiff : (List.range (z + 1)).foldl (fun acc1 a =>
          (List.range (z - a + 1)).foldl (fun acc2 b =>
            acc2 + pRnd1 (listGetN (listGet [] (listGet [] (listGet [] sqSMLit z) m1) a) b *
              listGetN (listGet [] (listGet [] (listGet [] sqSMLit z) m2) b) a) *
              listGetN (listGet [] (listGet [] (diagE2Of q (buildE2Layers stF.v2 q)) z) a) b) acc1) 0 =
        ∑ a ∈ Finset.range (z + 1), ∑ b ∈ Finset.range (z - a + 1),
          pRnd1 (sqSEntry false z m1 a b * sqSEntry false z m2 b a) *
            e2Step st.v2 (q - z) a (min a MCAP) b (min b MCAP) := by
      have hfold : ∀ (n : Nat) (f : Nat → Nat → Nat) (g : Nat → Nat),
          (List.range n).foldl (fun acc1 a => (List.range (g a)).foldl (fun acc2 b => acc2 + f a b) acc1) 0 =
            ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range (g a), f a b := by
        intro n f g
        have hs (a acc1) := foldl_add_range (g a) (f a) acc1
        simp_rw [hs]; simpa using foldl_add_range n (fun a => ∑ b ∈ Finset.range (g a), f a b) 0
      rw [hfold]
      refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
      have ha' : a ≤ z := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have hb' : b ≤ z - a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
      rw [sqSMLit_get (by omega) hm1 (by omega), sqSMLit_get (by omega) hm2 (by omega),
          diagE2Of_get hrel hz (by omega)]
    dsimp only
    rw [hSame, pow16Tbl_get (by omega), hDiff]
  · rw [if_neg hsum, if_neg hsum]

/-! #### Sparse `base - delta` Equivalence for `axpyK1Dense` & `axpyK1Sparse` -/

private theorem axpyK1Dense_spec (dj2 : Nat) :
    ∀ (ws : List Nat) (rows : List (List Nat)) (acc : List Nat),
      ws.length ≤ rows.length →
      (∀ r < ws.length, dj2 + acc.length ≤ (listGet [] rows r).length) →
      (axpyK1Dense dj2 ws rows acc).length = acc.length ∧
      ∀ k2 < acc.length,
        listGetN (axpyK1Dense dj2 ws rows acc) k2 =
          listGetN acc k2 + ∑ r ∈ Finset.range ws.length, listGetN ws r * listGetN (listGet [] rows r) (dj2 + k2) := by
  intro ws; induction ws with
  | nil => intro rows acc _ _; simp [axpyK1Dense]
  | cons w ws ih =>
    intro rows acc hlen hrows
    cases rows with
    | nil => simp at hlen
    | cons row rows =>
      simp only [axpyK1Dense]
      have hlen' : ws.length ≤ rows.length := by simp at hlen; omega
      have hrow0 : dj2 + acc.length ≤ row.length := hrows 0 (Nat.zero_lt_succ _)
      have hrows' : ∀ r < ws.length, dj2 + acc.length ≤ (listGet [] rows r).length :=
        fun r hr => hrows (r + 1) (Nat.succ_lt_succ hr)
      by_cases hw0 : w = 0
      · rw [if_pos hw0]
        have ⟨hl, hv⟩ := ih rows acc hlen' hrows'
        refine ⟨hl, fun k2 hk2 => ?_⟩
        rw [hv k2 hk2]
        simp only [List.length_cons, Finset.sum_range_succ', listGetN, listGet, hw0, Nat.zero_mul, Nat.add_zero]
      · rw [if_neg hw0]
        have haxlen : (axpyNat w acc (row.drop dj2)).length = acc.length := axpyNat_length w acc _
        have hrows'' : ∀ r < ws.length, dj2 + (axpyNat w acc (row.drop dj2)).length ≤ (listGet [] rows r).length := by
          simpa [haxlen] using hrows'
        have ⟨hl, hv⟩ := ih rows (axpyNat w acc (row.drop dj2)) hlen' hrows''
        refine ⟨hl.trans haxlen, fun k2 hk2 => ?_⟩
        rw [hv k2 (by omega),
            listGetN_axpyNat w acc (row.drop dj2) hk2 (by rw [List.length_drop]; omega),
            listGetN_drop]
        simp only [List.length_cons, Finset.sum_range_succ', listGetN, listGet]; omega

private theorem axpyK1Sparse_spec (dj2 : Nat) (tri : List (List Nat)) (dj1 L : Nat) :
    ∀ (sp : List (Nat × Nat)) (acc : List Nat),
      (∀ p ∈ sp, 1 ≤ p.1 ∧ p.1 ≤ L) →
      (∀ k1, 1 ≤ k1 → k1 ≤ L → dj2 + acc.length ≤ (listGet [] tri (dj1 + k1)).length) →
      (axpyK1Sparse dj2 tri dj1 sp acc).length = acc.length ∧
      ∀ k2 < acc.length,
        listGetN (axpyK1Sparse dj2 tri dj1 sp acc) k2 =
          listGetN acc k2 + (sp.map fun p => p.2 * listGetN (listGet [] tri (dj1 + p.1)) (dj2 + k2)).sum := by
  intro sp; induction sp with
  | nil => intro acc _ _; simp [axpyK1Sparse]
  | cons p rest ih =>
    intro acc hsp htri
    rcases p with ⟨k1, d⟩
    simp only [axpyK1Sparse]
    have hp : 1 ≤ k1 ∧ k1 ≤ L := hsp (k1, d) (by simp)
    have hrest : ∀ p' ∈ rest, 1 ≤ p'.1 ∧ p'.1 ≤ L := fun p' hp' => hsp p' (by simp [hp'])
    have haxlen : (axpyNat d acc ((listGet [] tri (dj1 + k1)).drop dj2)).length = acc.length := axpyNat_length d acc _
    have htri' : ∀ k1', 1 ≤ k1' → k1' ≤ L →
        dj2 + (axpyNat d acc ((listGet [] tri (dj1 + k1)).drop dj2)).length ≤ (listGet [] tri (dj1 + k1')).length := by
      simpa [haxlen] using htri
    have ⟨hl, hv⟩ := ih (axpyNat d acc ((listGet [] tri (dj1 + k1)).drop dj2)) hrest htri'
    refine ⟨hl.trans haxlen, fun k2 hk2 => ?_⟩
    rw [hv k2 (by omega),
        listGetN_axpyNat d acc _ hk2 (by rw [List.length_drop]; have := htri k1 hp.1 hp.2; omega),
        listGetN_drop]
    simp only [List.map_cons, List.sum_cons]
    omega

private theorem addAt_length (i d : Nat) (xs : List Nat) : (addAt i d xs).length = xs.length := by
  induction i generalizing xs with
  | zero => cases xs <;> simp [addAt]
  | succ i ih => cases xs with | nil => simp [addAt] | cons x xs => simp [addAt, ih xs]

private theorem listGetN_addAt (i d : Nat) (xs : List Nat) {r : Nat} (hr : r < xs.length) :
    listGetN (addAt i d xs) r = if r = i then listGetN xs r + d else listGetN xs r := by
  induction i generalizing xs r with
  | zero =>
    cases xs with
    | nil => simp at hr
    | cons x xs => cases r <;> simp [addAt, listGetN]
  | succ i ih =>
    cases xs with
    | nil => simp at hr
    | cons x xs =>
      cases r with
      | zero => simp [addAt, listGetN]
      | succ r' =>
        simp only [addAt, listGetN, Nat.succ.injEq]
        exact ih xs (Nat.lt_of_succ_lt_succ hr)

private theorem sum_addAt (i d : Nat) (xs : List Nat) (hi : i < xs.length) (g : Nat → Nat) :
    ∑ r ∈ Finset.range xs.length, listGetN (addAt i d xs) r * g r =
      (∑ r ∈ Finset.range xs.length, listGetN xs r * g r) + d * g i := by
  have hterm : ∀ r ∈ Finset.range xs.length,
      listGetN (addAt i d xs) r * g r =
        listGetN xs r * g r + (if r = i then d * g i else 0) := by
    intro r hr
    rw [listGetN_addAt i d xs (Finset.mem_range.mp hr)]
    split_ifs with hri
    · subst hri; ring
    · omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
  rw [if_pos (Finset.mem_range.mpr hi)]

private theorem addSparseDelta_length (xs : List Nat) (sp : List (Nat × Nat)) :
    (addSparseDelta xs sp).length = xs.length := by
  induction sp generalizing xs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k1, d⟩
    simp only [addSparseDelta, ih, addAt_length]

private theorem sum_addSparseDelta (sp : List (Nat × Nat)) (xs : List Nat) (g : Nat → Nat)
    (hsp : ∀ p ∈ sp, 1 ≤ p.1 ∧ p.1 ≤ xs.length) :
    ∑ r ∈ Finset.range xs.length, listGetN (addSparseDelta xs sp) r * g r =
      (∑ r ∈ Finset.range xs.length, listGetN xs r * g r) +
        (sp.map fun p => p.2 * g (p.1 - 1)).sum := by
  induction sp generalizing xs with
  | nil => simp [addSparseDelta]
  | cons p rest ih =>
    rcases p with ⟨k1, d⟩
    have hp : 1 ≤ k1 ∧ k1 ≤ xs.length := hsp (k1, d) (by simp)
    have hrest : ∀ p' ∈ rest, 1 ≤ p'.1 ∧ p'.1 ≤ (addAt (k1 - 1) d xs).length := by
      intro p' hp'; rw [addAt_length]; exact hsp p' (by simp [hp'])
    simp only [addSparseDelta, List.map_cons, List.sum_cons]
    have hih := ih (addAt (k1 - 1) d xs) hrest
    rw [addAt_length] at hih
    rw [hih, sum_addAt (k1 - 1) d xs (by omega) g]
    omega

private theorem computeS2OptMid_spec {q : Nat} (hq : q ≤ Q_PAIR)
    {st : PairState} {stF : PairStateFast} (hrel : StateRel q st stF)
    {z1 z2 m2 : Nat} (hz12 : z1 + z2 ≤ q) (hm2 : m2 ≤ min z2 MCAP) :
    let rem := q - z1 - z2
    let e1r := listGet [] (buildE1Layers stF.v1 q) rem
    let e2r := listGet [] (buildE2Layers stF.v2 q) rem
    let baseII := computeS2BaseM16 z1 z2 e2r
    let res := computeS2OptMid z1 z2 m2 baseII e1r e2r
    res.1.length = z1 + 1 ∧
    (∀ j1 ≤ z1, listGetN res.1 j1 = s2Ts1 q false st z1 z2 m2 j1) ∧
    res.2.1.length = z1 + 1 ∧
    (∀ j1 ≤ z1, (listGet [] res.2.1 j1).length = z1 - j1 + 1) ∧
    (∀ j1 ≤ z1, ∀ k2 ≤ z1 - j1, listGetN (listGet [] res.2.1 j1) k2 = s2TI q false st z1 z2 m2 j1 k2) ∧
    res.2.2.length = z1 + 1 ∧
    (∀ j1 ≤ z1, (listGet [] res.2.2 j1).length = z1 - j1 + 1) ∧
    (∀ j1 ≤ z1, ∀ k2 ≤ z1 - j1, listGetN (listGet [] res.2.2 j1) k2 = s2TII q false st z1 z2 m2 j1 k2) := by
  intro rem e1r e2r baseII res
  have hz2q : z2 ≤ Q_PAIR := by omega
  have hts1_len : res.1.length = z1 + 1 := by simp [res, computeS2OptMid]
  have hts1_val : ∀ j1 ≤ z1, listGetN res.1 j1 = s2Ts1 q false st z1 z2 m2 j1 := by
    intro j1 hj1
    simp only [res, computeS2OptMid, s2Ts1]
    rw [listGetN_map_range (z1 + 1) _ (by omega)]
    congr 1
    have hfold : ∀ (n : Nat) (f : Nat → Nat) (g : Nat → Nat),
        (List.range n).foldl (fun acc i => if f i = 0 then acc else acc + f i * g i) 0 =
          ∑ i ∈ Finset.range n, f i * g i := by
      intro n f g
      have hstep : ∀ acc i, (if f i = 0 then acc else acc + f i * g i) = acc + f i * g i := by
        intro acc i; by_cases h0 : f i = 0 <;> simp [h0]
      simp_rw [hstep]; simpa using foldl_add_range n (fun i => f i * g i) 0
    rw [hfold]
    refine Finset.sum_congr rfl fun j2 hj2 => ?_
    have hj2' : j2 ≤ z2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj2)
    rw [k1MLit_get hz2q hm2 hj2',
        buildE1Layers_get hrel (rem := rem) (z := j1 + j2) (m1 := min j1 MCAP) (m2 := min j2 MCAP)
          (by omega) (by omega) (by omega) (by omega)]
  -- Helper for foldl over j2 of `accI`, `baseII`, `deltaII` for a fixed `j1 ≤ z1`
  have hbase_spec : ∀ j1 ≤ z1,
      (listGet [] baseII j1).length = z1 - j1 + 1 ∧
      ∀ k2 ≤ z1 - j1,
        listGetN (listGet [] baseII j1) k2 =
          ∑ j2 ∈ Finset.range (z2 + 1), ∑ k1 ∈ Finset.Icc 1 (z2 - j2),
            m16Exact z2 j2 k1 * e2Step st.v2 rem (j1 + k1) (min j1 MCAP) (j2 + k2) (min j2 MCAP) := by
    intro j1 hj1
    unfold baseII computeS2BaseM16
    rw [listGet_map_range [] (z1 + 1) _ (by omega)]
    set j1c := min j1 MCAP
    set dj1 := j1 - j1c
    set lenK2 := z1 - j1 + 1
    have hinv : ∀ n ≤ z2 + 1,
        let acc := (List.range n).foldl (fun aII j2 =>
          axpyK1Dense (j2 - min j2 MCAP)
            ((listGet [] (listGet [] m16ExactTbl z2) j2).drop 1)
            ((listGet [] (listGet [] e2r j1c) (min j2 MCAP)).drop (dj1 + 1)) aII) (List.replicate lenK2 0)
        acc.length = lenK2 ∧
        ∀ k2 < lenK2, listGetN acc k2 =
          ∑ j2 ∈ Finset.range n, ∑ k1 ∈ Finset.Icc 1 (z2 - j2),
            m16Exact z2 j2 k1 * e2Step st.v2 rem (j1 + k1) j1c (j2 + k2) (min j2 MCAP) := by
      intro n; induction n with
      | zero => intro _; exact ⟨by simp, fun k2 hk2 => by simp [listGetN_replicate _ _ _ hk2]⟩
      | succ n ih =>
        intro hn
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have ⟨hlen_prev, hval_prev⟩ := ih (by omega)
        set accP := (List.range n).foldl (fun aII j2 =>
          axpyK1Dense (j2 - min j2 MCAP)
            ((listGet [] (listGet [] m16ExactTbl z2) j2).drop 1)
            ((listGet [] (listGet [] e2r j1c) (min j2 MCAP)).drop (dj1 + 1)) aII) (List.replicate lenK2 0)
        have hm16_len : ((listGet [] (listGet [] m16ExactTbl z2) n).drop 1).length = z2 - n := by
          unfold m16ExactTbl
          rw [listGet_map_range [] (Q_PAIR + 1) _ (by omega),
              listGet_map_range [] (z2 + 1) _ (by omega),
              List.length_drop, List.length_map, List.length_range]; omega
        have hall := buildE2Layers_all hrel (rem := rem) (m1 := j1c) (m2 := min n MCAP)
          (by omega) (by omega) (by omega) (by omega)
        have hrows_len : ((listGet [] (listGet [] m16ExactTbl z2) n).drop 1).length ≤
            ((listGet [] (listGet [] e2r j1c) (min n MCAP)).drop (dj1 + 1)).length := by
          rw [hm16_len, List.length_drop, hall.1]; omega
        have hrows_each : ∀ r < ((listGet [] (listGet [] m16ExactTbl z2) n).drop 1).length,
            (n - min n MCAP) + accP.length ≤
              (listGet [] ((listGet [] (listGet [] e2r j1c) (min n MCAP)).drop (dj1 + 1)) r).length := by
          intro r hr; rw [hm16_len] at hr
          rw [listGet_drop, hall.2.1 (dj1 + 1 + r) (by omega), hlen_prev]; omega
        have ⟨hl, hv⟩ := axpyK1Dense_spec (n - min n MCAP) _ _ accP hrows_len hrows_each
        refine ⟨hl.trans hlen_prev, fun k2 hk2 => ?_⟩
        rw [hv k2 (by omega), hval_prev k2 hk2, hm16_len, Finset.sum_range_succ]
        congr 1
        refine Finset.sum_bij (fun r _ => r + 1) ?_ ?_ ?_ ?_
        · intro r hr; simp only [Finset.mem_range] at hr; exact Finset.mem_Icc.mpr (by omega)
        · intro a _ b _ h; omega
        · intro k1 hk1; simp only [Finset.mem_Icc] at hk1; exact ⟨k1 - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro r hr
          have hr' : r < z2 - n := Finset.mem_range.mp hr
          rw [listGetN_drop, m16ExactTbl_get hz2q (by omega), listGet_drop]
          have he := hall.2.2 (dj1 + 1 + r) (by omega) (n - min n MCAP + k2) (by omega)
          rw [show j1c + (dj1 + 1 + r) = j1 + (r + 1) by omega,
              show min n MCAP + (n - min n MCAP + k2) = n + k2 by omega] at he
          rw [he, show 1 + r = r + 1 by omega]
    have ⟨hl, hv⟩ := hinv (z2 + 1) le_rfl
    exact ⟨hl, fun k2 hk2 => hv k2 (by omega)⟩
  -- Now prove `accI` and `deltaII` specs for fixed `j1 ≤ z1`
  have hpairs_spec : ∀ j1 ≤ z1,
      let j1c := min j1 MCAP
      let dj1 := j1 - j1c
      let lenK2 := z1 - j1 + 1
      let e2_j1 := listGet [] e2r j1c
      let init := List.replicate lenK2 0
      let cap2 := listGet [] (listGet [] capK1MLit z2) m2
      let del2 := listGet [] (listGet [] deltaCapK1MLit z2) m2
      let accI := (List.range (z2 + 1)).foldl (fun aI j2 =>
        let m20 := listGetN (listGet [] cap2 j2) 0
        if m20 = 0 then aI
        else axpyNat m20 aI ((listGet [] (listGet [] e2_j1 (min j2 MCAP)) dj1).drop (j2 - min j2 MCAP))) init
      let deltaII := (List.range (z2 + 1)).foldl (fun aD j2 =>
        match listGet [] del2 j2 with
        | [] => aD
        | sp => axpyK1Sparse (j2 - min j2 MCAP) (listGet [] e2_j1 (min j2 MCAP)) dj1 sp aD) init
      accI.length = lenK2 ∧
      (∀ k2 ≤ z1 - j1, pRnd1 (listGetN accI k2) = s2TI q false st z1 z2 m2 j1 k2) ∧
      deltaII.length = lenK2 ∧
      (∀ k2 ≤ z1 - j1, pRnd1 (listGetN (subNatList (listGet [] baseII j1) deltaII) k2) =
        s2TII q false st z1 z2 m2 j1 k2) := by
    intro j1 hj1
    set j1c := min j1 MCAP
    set dj1 := j1 - j1c
    set lenK2 := z1 - j1 + 1
    set e2_j1 := listGet [] e2r j1c
    set init := List.replicate lenK2 0
    set cap2 := listGet [] (listGet [] capK1MLit z2) m2
    set del2 := listGet [] (listGet [] deltaCapK1MLit z2) m2
    have hI : ∀ n ≤ z2 + 1,
        let accI := (List.range n).foldl (fun aI j2 =>
          let m20 := listGetN (listGet [] cap2 j2) 0
          if m20 = 0 then aI
          else axpyNat m20 aI ((listGet [] (listGet [] e2_j1 (min j2 MCAP)) dj1).drop (j2 - min j2 MCAP))) init
        accI.length = lenK2 ∧
        ∀ k2 < lenK2, listGetN accI k2 =
          ∑ j2 ∈ Finset.range n, min (m16Exact z2 j2 0) (k1Entry false z2 m2 j2) *
            e2Step st.v2 rem j1 j1c (j2 + k2) (min j2 MCAP) := by
      intro n; induction n with
      | zero => intro _; exact ⟨by simp [init], fun k2 hk2 => by simp [init, listGetN_replicate _ _ _ hk2]⟩
      | succ n ih =>
        intro hn
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have ⟨hlp, hvp⟩ := ih (by omega)
        set m20 := listGetN (listGet [] cap2 n) 0
        have hm20 : m20 = min (m16Exact z2 n 0) (k1Entry false z2 m2 n) := by
          have hc := capK1MLit_get hz2q hm2 (j := n) (k := 0) (by omega)
          simpa [m20, cap2, capPigeon] using hc
        by_cases h0 : m20 = 0
        · rw [if_pos h0]
          refine ⟨hlp, fun k2 hk2 => ?_⟩
          rw [hvp k2 hk2, Finset.sum_range_succ, ← hm20, h0, Nat.zero_mul, Nat.add_zero]
        · rw [if_neg h0]
          have hall := buildE2Layers_all hrel (rem := rem) (m1 := j1c) (m2 := min n MCAP)
            (by omega) (by omega) (by omega) (by omega)
          refine ⟨(axpyNat_length _ _ _).trans hlp, fun k2 hk2 => ?_⟩
          rw [listGetN_axpyNat _ _ _ (by omega) (by rw [List.length_drop, hall.2.1 dj1 (by omega)]; omega),
              hvp k2 hk2, listGetN_drop, Finset.sum_range_succ, hm20]
          have he := hall.2.2 dj1 (by omega) (n - min n MCAP + k2) (by omega)
          rw [show j1c + dj1 = j1 by omega, show min n MCAP + (n - min n MCAP + k2) = n + k2 by omega] at he
          rw [he]
    have hD : ∀ n ≤ z2 + 1,
        let deltaII := (List.range n).foldl (fun aD j2 =>
          match listGet [] del2 j2 with
          | [] => aD
          | sp => axpyK1Sparse (j2 - min j2 MCAP) (listGet [] e2_j1 (min j2 MCAP)) dj1 sp aD) init
        deltaII.length = lenK2 ∧
        ∀ k2 < lenK2, listGetN deltaII k2 +
          ∑ j2 ∈ Finset.range n, ∑ k1 ∈ Finset.Icc 1 (z2 - j2),
            capPigeon z2 j2 k1 (k1Entry false z2 m2 j2) *
              e2Step st.v2 rem (j1 + k1) j1c (j2 + k2) (min j2 MCAP) =
          ∑ j2 ∈ Finset.range n, ∑ k1 ∈ Finset.Icc 1 (z2 - j2),
            m16Exact z2 j2 k1 * e2Step st.v2 rem (j1 + k1) j1c (j2 + k2) (min j2 MCAP) := by
      intro n; induction n with
      | zero => intro _; exact ⟨by simp [init], fun k2 hk2 => by simp [init, listGetN_replicate _ _ _ hk2]⟩
      | succ n ih =>
        intro hn
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have ⟨hlp, hvp⟩ := ih (by omega)
        set aDp := (List.range n).foldl (fun aD j2 =>
          match listGet [] del2 j2 with
          | [] => aD
          | sp => axpyK1Sparse (j2 - min j2 MCAP) (listGet [] e2_j1 (min j2 MCAP)) dj1 sp aD) init
        set sp := listGet [] del2 n
        have hchk : checkDeltaRow (z2 - n) ((listGet [] cap2 n).drop 1)
            ((listGet [] (listGet [] m16ExactTbl z2) n).drop 1) sp = true := by
          have h1 := List.all_eq_true.mp deltaCapK1M_ok z2 (List.mem_range.mpr (by omega))
          unfold checkDeltaCapK1M_z at h1
          have h2 := List.all_eq_true.mp h1 m2 (List.mem_range.mpr (by omega))
          exact List.all_eq_true.mp h2 n (List.mem_range.mpr (by omega))
        unfold checkDeltaRow at hchk
        simp only [Bool.and_eq_true, beq_iff_eq] at hchk
        have hsp_bnd : ∀ p ∈ sp, 1 ≤ p.1 ∧ p.1 ≤ z2 - n := fun p hp =>
          of_decide_eq_true (List.all_eq_true.mp hchk.1 p hp)
        have hcap_len : ((listGet [] cap2 n).drop 1).length = z2 - n := by
          simp only [cap2, capK1MLit_get_eq hz2q]; unfold buildCapK1_z
          rw [listGet_map_range [] (min z2 MCAP + 1) _ (by omega),
              listGet_map_range [] (z2 + 1) _ (by omega),
              List.length_drop, List.length_map, List.length_range]; omega
        have hall := buildE2Layers_all hrel (rem := rem) (m1 := j1c) (m2 := min n MCAP)
          (by omega) (by omega) (by omega) (by omega)
        have htri_len : ∀ k1, 1 ≤ k1 → k1 ≤ z2 - n →
            (n - min n MCAP) + aDp.length ≤ (listGet [] (listGet [] e2_j1 (min n MCAP)) (dj1 + k1)).length := by
          intro k1 hk1a hk1b
          rw [hall.2.1 (dj1 + k1) (by omega), hlp]; omega
        have hsp_eq : ∀ s : List (Nat × Nat), (match s with
            | [] => aDp
            | t => axpyK1Sparse (n - min n MCAP) (listGet [] e2_j1 (min n MCAP)) dj1 t aDp) =
            axpyK1Sparse (n - min n MCAP) (listGet [] e2_j1 (min n MCAP)) dj1 s aDp :=
          fun s => by cases s <;> rfl
        rw [hsp_eq sp]
        have ⟨hl, hv⟩ := axpyK1Sparse_spec (n - min n MCAP) (listGet [] e2_j1 (min n MCAP)) dj1 (z2 - n)
          sp aDp hsp_bnd htri_len
        refine ⟨hl.trans hlp, fun k2 hk2 => ?_⟩
        rw [hv k2 (by omega), Finset.sum_range_succ, Finset.sum_range_succ]
        have hrow_id : (sp.map fun p => p.2 * listGetN (listGet [] (listGet [] e2_j1 (min n MCAP)) (dj1 + p.1))
              ((n - min n MCAP) + k2)).sum +
            ∑ k1 ∈ Finset.Icc 1 (z2 - n),
              capPigeon z2 n k1 (k1Entry false z2 m2 n) *
                e2Step st.v2 rem (j1 + k1) j1c (n + k2) (min n MCAP) =
            ∑ k1 ∈ Finset.Icc 1 (z2 - n),
              m16Exact z2 n k1 * e2Step st.v2 rem (j1 + k1) j1c (n + k2) (min n MCAP) := by
          have hsd := sum_addSparseDelta sp ((listGet [] cap2 n).drop 1)
            (fun r => e2Step st.v2 rem (j1 + (r + 1)) j1c (n + k2) (min n MCAP))
            (by rw [hcap_len]; exact hsp_bnd)
          rw [hchk.2, hcap_len] at hsd
          have hbij : ∀ (f : Nat → Nat),
              ∑ r ∈ Finset.range (z2 - n), f (r + 1) = ∑ k1 ∈ Finset.Icc 1 (z2 - n), f k1 := by
            intro f
            refine Finset.sum_bij (fun r _ => r + 1) ?_ ?_ ?_ ?_
            · intro r hr; exact Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hr; omega)
            · intro a _ b _ h; omega
            · intro k1 hk1; simp only [Finset.mem_Icc] at hk1; exact ⟨k1 - 1, Finset.mem_range.mpr (by omega), by omega⟩
            · intro _ _; rfl
          have hL : ∑ r ∈ Finset.range (z2 - n),
              listGetN ((listGet [] (listGet [] m16ExactTbl z2) n).drop 1) r *
                e2Step st.v2 rem (j1 + (r + 1)) j1c (n + k2) (min n MCAP) =
              ∑ k1 ∈ Finset.Icc 1 (z2 - n),
                m16Exact z2 n k1 * e2Step st.v2 rem (j1 + k1) j1c (n + k2) (min n MCAP) := by
            rw [← hbij]
            refine Finset.sum_congr rfl fun r hr => ?_
            have hr' : r < z2 - n := Finset.mem_range.mp hr
            rw [listGetN_drop, m16ExactTbl_get hz2q (by omega), show 1 + r = r + 1 by omega]
          have hC : ∑ r ∈ Finset.range (z2 - n),
              listGetN ((listGet [] cap2 n).drop 1) r *
                e2Step st.v2 rem (j1 + (r + 1)) j1c (n + k2) (min n MCAP) =
              ∑ k1 ∈ Finset.Icc 1 (z2 - n),
                capPigeon z2 n k1 (k1Entry false z2 m2 n) *
                  e2Step st.v2 rem (j1 + k1) j1c (n + k2) (min n MCAP) := by
            rw [← hbij]
            refine Finset.sum_congr rfl fun r hr => ?_
            have hr' : r < z2 - n := Finset.mem_range.mp hr
            rw [listGetN_drop, show 1 + r = r + 1 by omega, capK1MLit_get hz2q hm2 (by omega)]
          have hS : (sp.map fun p => p.2 * listGetN (listGet [] (listGet [] e2_j1 (min n MCAP)) (dj1 + p.1))
                ((n - min n MCAP) + k2)).sum =
              (sp.map fun p => p.2 * e2Step st.v2 rem (j1 + (p.1 - 1 + 1)) j1c (n + k2) (min n MCAP)).sum := by
            congr 1
            refine List.map_congr_left fun p hp => ?_
            have hb := hsp_bnd p hp
            have he := hall.2.2 (dj1 + p.1) (by omega) ((n - min n MCAP) + k2) (by omega)
            rw [show j1c + (dj1 + p.1) = j1 + (p.1 - 1 + 1) by omega,
                show min n MCAP + (n - min n MCAP + k2) = n + k2 by omega] at he
            rw [he]
          rw [hL, hC, ← hS] at hsd
          omega
        have hprev := hvp k2 hk2
        omega
    have ⟨hlI, hvI⟩ := hI (z2 + 1) le_rfl
    have ⟨hlD, hvD⟩ := hD (z2 + 1) le_rfl
    have ⟨hlB, hvB⟩ := hbase_spec j1 hj1
    refine ⟨hlI, fun k2 hk2 => ?_, hlD, fun k2 hk2 => ?_⟩
    · rw [hvI k2 (by omega)]; rfl
    · have hlenB : (listGet [] baseII j1).length = z1 - j1 + 1 := hlB
      have hlenD : ((List.range (z2 + 1)).foldl (fun aD j2 =>
            match listGet [] del2 j2 with
            | [] => aD
            | sp => axpyK1Sparse (j2 - min j2 MCAP) (listGet [] e2_j1 (min j2 MCAP)) dj1 sp aD) init).length =
            z1 - j1 + 1 := hlD
      rw [listGetN_subNatList _ _ (by rw [hlenB]; omega) (by rw [hlenD]; omega)]
      have hsub := hvD k2 (by omega)
      have hsub' : listGetN (listGet [] baseII j1) k2 -
          listGetN ((List.range (z2 + 1)).foldl (fun aD j2 =>
            match listGet [] del2 j2 with
            | [] => aD
            | sp => axpyK1Sparse (j2 - min j2 MCAP) (listGet [] e2_j1 (min j2 MCAP)) dj1 sp aD) init) k2 =
          ∑ j2 ∈ Finset.range (z2 + 1), ∑ k1 ∈ Finset.Icc 1 (z2 - j2),
            capPigeon z2 j2 k1 (k1Entry false z2 m2 j2) *
              e2Step st.v2 rem (j1 + k1) (min j1 MCAP) (j2 + k2) (min j2 MCAP) := by
        dsimp only [j1c] at hsub
        rw [hvB k2 hk2]; omega
      rw [hsub']; rfl
  refine ⟨hts1_len, hts1_val, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [res, computeS2OptMid]
  · intro j1 hj1
    simp only [res, computeS2OptMid]
    rw [listGet_map ([], []) [] Prod.fst _ (by simp; omega), listGet_map_range ([], []) (z1 + 1) _ (by omega), List.length_map]
    exact (hpairs_spec j1 hj1).1
  · intro j1 hj1 k2 hk2
    simp only [res, computeS2OptMid]
    rw [listGet_map ([], []) [] Prod.fst _ (by simp; omega), listGet_map_range ([], []) (z1 + 1) _ (by omega),
        listGetN_map _ _ (by rw [(hpairs_spec j1 hj1).1]; omega)]
    exact (hpairs_spec j1 hj1).2.1 k2 hk2
  · simp [res, computeS2OptMid]
  · intro j1 hj1
    simp only [res, computeS2OptMid]
    rw [listGet_map ([], []) [] Prod.snd _ (by simp; omega), listGet_map_range ([], []) (z1 + 1) _ (by omega),
        List.length_map, subNatList_length]
    exact (hbase_spec j1 hj1).1
  · intro j1 hj1 k2 hk2
    simp only [res, computeS2OptMid]
    rw [listGet_map ([], []) [] Prod.snd _ (by simp; omega), listGet_map_range ([], []) (z1 + 1) _ (by omega),
        listGetN_map _ _ (by rw [subNatList_length, (hbase_spec j1 hj1).1]; omega)]
    exact (hpairs_spec j1 hj1).2.2.2 k2 hk2

private theorem evalS2OptMid_eq {q : Nat} (hq : q ≤ Q_PAIR)
    {st : PairState} {stF : PairStateFast} (hrel : StateRel q st stF)
    {z1 z2 m1 m2 : Nat} (hz12 : z1 + z2 ≤ q) (hm1 : m1 ≤ min z1 MCAP) (hm2 : m2 ≤ min z2 MCAP) :
    let rem := q - z1 - z2
    let e1r := listGet [] (buildE1Layers stF.v1 q) rem
    let e2r := listGet [] (buildE2Layers stF.v2 q) rem
    let baseII := computeS2BaseM16 z1 z2 e2r
    let sh := computeS2OptMid z1 z2 m2 baseII e1r e2r
    evalS2OptMid z1 m1 sh.1 sh.2.1 sh.2.2 = stepV2Raw q false st z1 m1 z2 m2 := by
  intro rem e1r e2r baseII sh
  have hsh := computeS2OptMid_spec hq hrel hz12 hm2
  dsimp only at hsh
  unfold evalS2OptMid stepV2Raw
  have hS : dotNat (listGet [] (listGet [] k1MLit z1) m1) sh.1 =
      ∑ j1 ∈ Finset.range (z1 + 1), k1Entry false z1 m1 j1 * s2Ts1 q false st z1 z2 m2 j1 := by
    rw [dotNat_eq_sum _ _ (z1 + 1) (k1MLit_len (by omega) hm1) hsh.1]
    refine Finset.sum_congr rfl fun j1 hj1 => ?_
    have hj1' : j1 ≤ z1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj1)
    rw [k1MLit_get (by omega) hm1 hj1', hsh.2.1 j1 hj1']
  have hI : dot2Nat (listGet [] (listGet [] capK1MLit z1) m1) sh.2.1 =
      ∑ j1 ∈ Finset.range (z1 + 1), ∑ k2 ∈ Finset.range (z1 - j1 + 1),
        capPigeon z1 j1 k2 (k1Entry false z1 m1 j1) * s2TI q false st z1 z2 m2 j1 k2 := by
    rw [dot2Nat_eq_sum _ _ (z1 + 1) (fun j1 => z1 - j1 + 1)]
    · refine Finset.sum_congr rfl fun j1 hj1 => Finset.sum_congr rfl fun k2 hk2 => ?_
      have hj1' : j1 ≤ z1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj1)
      have hk2' : k2 ≤ z1 - j1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk2)
      rw [capK1MLit_get (by omega) hm1 (by omega), hsh.2.2.2.2.1 j1 hj1' k2 hk2']
    · rw [capK1MLit_get_eq (by omega)]; unfold buildCapK1_z
      rw [listGet_map_range [] (min z1 MCAP + 1) _ (by omega), List.length_map, List.length_range]
    · exact hsh.2.2.1
    · intro j1 hj1
      rw [capK1MLit_get_eq (by omega)]; unfold buildCapK1_z
      rw [listGet_map_range [] (min z1 MCAP + 1) _ (by omega),
          listGet_map_range [] (z1 + 1) _ hj1, List.length_map, List.length_range]
    · intro j1 hj1; exact hsh.2.2.2.1 j1 (Nat.lt_succ_iff.mp hj1)
  have hII : dot2Nat (listGet [] (listGet [] minK1MLit z1) m1) sh.2.2 =
      ∑ j1 ∈ Finset.range (z1 + 1), ∑ k2 ∈ Finset.range (z1 - j1 + 1),
        min (m16Exact z1 j1 k2) (k1Entry false z1 m1 j1) * s2TII q false st z1 z2 m2 j1 k2 := by
    rw [dot2Nat_eq_sum _ _ (z1 + 1) (fun j1 => z1 - j1 + 1)]
    · refine Finset.sum_congr rfl fun j1 hj1 => Finset.sum_congr rfl fun k2 hk2 => ?_
      have hj1' : j1 ≤ z1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj1)
      have hk2' : k2 ≤ z1 - j1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk2)
      rw [minK1MLit_get (by omega) hm1 (by omega), hsh.2.2.2.2.2.2.2 j1 hj1' k2 hk2']
    · rw [minK1MLit_get_eq (by omega)]; unfold buildMinK1_z
      rw [listGet_map_range [] (min z1 MCAP + 1) _ (by omega), List.length_map, List.length_range]
    · exact hsh.2.2.2.2.2.1
    · intro j1 hj1
      rw [minK1MLit_get_eq (by omega)]; unfold buildMinK1_z
      rw [listGet_map_range [] (min z1 MCAP + 1) _ (by omega),
          listGet_map_range [] (z1 + 1) _ hj1, List.length_map, List.length_range]
    · intro j1 hj1; exact hsh.2.2.2.2.2.2.1 j1 (Nat.lt_succ_iff.mp hj1)
  dsimp only
  rw [hS, hI, hII]

private theorem stepPairOpt_rel {q : Nat} (hq : q ≤ Q_PAIR)
    {st : PairState} {stF : PairStateFast} (hrel : StateRel q st stF) :
    StateRel q (stepPairDef q false st) (stepPairOpt q stF) := by
  refine ⟨by simp [stepPairOpt, unpackCkpt, stepCkpt, stepVsOpt], ?_, ?_,
    by simp [stepPairOpt, unpackCkpt, stepCkpt, symmV1], ?_, ?_, ?_,
    by simp [stepPairOpt, unpackCkpt, stepCkpt, repackV2], ?_, ?_, ?_, ?_⟩
  · intro z hz; simp only [stepPairOpt, unpackCkpt, stepCkpt, stepVsOpt]
    rw [listGet_map_range [] (q + 1) _ (by omega), List.length_map, List.length_range]
  · intro z hz m hm
    exact stepVsOpt_get hq hrel hz hm
  · intro z hz; simp only [stepPairOpt, unpackCkpt, stepCkpt, symmV1]
    rw [listGet_map_range [] (q + 1) _ (by omega), List.length_map, List.length_range]
  · intro z hz m1 hm1; simp only [stepPairOpt, unpackCkpt, stepCkpt, symmV1]
    rw [listGet_map_range [] (q + 1) _ (by omega),
        listGet_map_range [] (min z MCAP + 1) _ (by omega), List.length_map, List.length_range]
  · intro z hz m1 hm1 m2 hm2
    simp only [stepPairOpt, unpackCkpt, stepCkpt, symmV1, stepPairDef, stepV1Def, Bool.false_eq_true, ↓reduceIte]
    rw [listGet_map_range [] (q + 1) _ (by omega),
        listGet_map_range [] (min z MCAP + 1) _ (by omega),
        listGetN_map_range (min z MCAP + 1) _ (by omega),
        Nat.min_eq_left (hm1.trans (min_le_right _ _)),
        Nat.min_eq_left (hm2.trans (min_le_right _ _))]
    split_ifs with h12
    · simpa [show m1 + (m2 - m1) = m2 by omega] using stepV1UpOpt_get hq hrel hz hm1 (Nat.sub_le_sub_right hm2 m1)
    · simpa [show m2 + (m1 - m2) = m1 by omega] using stepV1UpOpt_get hq hrel hz hm2 (Nat.sub_le_sub_right hm1 m2)
  · intro m1 hm1; simp only [stepPairOpt, unpackCkpt, stepCkpt, repackV2]
    rw [listGet_map_range [] (min q MCAP + 1) _ (by omega), List.length_map, List.length_range]
  · intro m1 hm1 m2 hm2; simp only [stepPairOpt, unpackCkpt, stepCkpt, repackV2]
    rw [listGet_map_range [] (min q MCAP + 1) _ (by omega),
        listGet_map_range [] (min (q - m1) MCAP + 1) _ (by omega), List.length_map, List.length_range]
  · intro m1 hm1 m2 hm2 dz1 hdz1; simp only [stepPairOpt, unpackCkpt, stepCkpt, repackV2]
    rw [listGet_map_range [] (min q MCAP + 1) _ (by omega),
        listGet_map_range [] (min (q - m1) MCAP + 1) _ (by omega),
        listGet_map_range [] (q - m1 - m2 + 1) _ (by omega), List.length_map, List.length_range]
  · intro m1 hm1 m2 hm2 dz1 hdz1 dz2 hdz2
    simp only [stepPairOpt, unpackCkpt, stepCkpt, repackV2, stepPairDef, stepV2Def]
    rw [listGet_map_range [] (min q MCAP + 1) _ (by omega),
        listGet_map_range [] (min (q - m1) MCAP + 1) _ (by omega),
        listGet_map_range [] (q - m1 - m2 + 1) _ (by omega),
        listGetN_map_range (q - m1 - m2 - dz1 + 1) _ (by omega),
        Nat.min_eq_left (hm1.trans (min_le_right _ _)),
        Nat.min_eq_left (hm2.trans (min_le_right _ _))]
    set z1 := m1 + dz1
    set z2 := m2 + dz2
    unfold stepV2SliceOpt
    split_ifs with hord
    · rw [listGet_map_range' [] 0 (q / 2 + 1) _ (by omega), Nat.zero_add,
          listGet_map_range [] (q - 2 * z1 + 1) _ (by omega),
          show z1 + (z2 - z1) = z2 by omega,
          listGet_map_range [] (min z2 MCAP + 1) _ (by omega),
          listGetN_map_range ((if z1 = z2 then m2 else min z1 MCAP) + 1) _ (by split_ifs <;> omega)]
      exact evalS2OptMid_eq hq hrel (by omega) (by omega) (by omega)
    · rw [listGet_map_range' [] 0 (q / 2 + 1) _ (by omega), Nat.zero_add,
          listGet_map_range [] (q - 2 * z2 + 1) _ (by omega),
          show z2 + (z1 - z2) = z1 by omega,
          listGet_map_range [] (min z1 MCAP + 1) _ (by omega),
          listGetN_map_range ((if z2 = z1 then m1 else min z2 MCAP) + 1) _ (by split_ifs <;> omega)]
      exact evalS2OptMid_eq hq hrel (by omega) (by omega) (by omega)

theorem iterMidOpt_rel {q : Nat} (hq : q ≤ Q_PAIR) :
    ∀ k ≤ 10, StateRel q (pairStateRev q k) (iterMidOpt q k (initPairStateFast q)) := by
  intro k; induction k with
  | zero => intro _; exact initPairState_rel_opt q
  | succ k ih =>
    intro hk
    have h10 : (k == 10) = false := by cases k <;> simp_all; omega
    have hstep : pairStateRev q (k + 1) = stepPairDef q false (pairStateRev q k) := by simp [pairStateRev, h10]
    rw [hstep]
    have hiter : ∀ m (stF : PairStateFast), iterMidOpt q (m + 1) stF = stepPairOpt q (iterMidOpt q m stF) := by
      intro m; induction m with
      | zero => intro _; rfl
      | succ m ihm => intro stF; exact ihm (stepPairOpt q stF)
    rw [hiter]
    exact stepPairOpt_rel hq (ih (by omega))

/-! ### 6. Round-0 (`step0AndRootOpt`) Equivalence & Master Theorem `runPairOpt_eq` -/

private theorem computeS2Opt0_spec {q : Nat} (hq : q ≤ Q_PAIR)
    {st : PairState} {stF : PairStateFast} (hrel : StateRel q st stF)
    {z1 z2 : Nat} (hz12 : z1 + z2 ≤ q) :
    let rem := q - z1 - z2
    let e1r := listGet [] (buildE1Layers stF.v1 q) rem
    let e2r := listGet [] (buildE2Layers stF.v2 q) rem
    let res := computeS2Opt0 z1 z2 e1r e2r
    res.1.length = z1 + 1 ∧
    (∀ j1 ≤ z1, listGetN res.1 j1 = s2Ts1 q true st z1 z2 (min z2 MCAP) j1) ∧
    res.2.1.length = z1 + 1 ∧
    (∀ j1 ≤ z1, (listGet [] res.2.1 j1).length = z1 - j1 + 1) ∧
    (∀ j1 ≤ z1, ∀ k2 ≤ z1 - j1, listGetN (listGet [] res.2.1 j1) k2 = s2TI q true st z1 z2 (min z2 MCAP) j1 k2) ∧
    res.2.2.length = z1 + 1 ∧
    (∀ j1 ≤ z1, (listGet [] res.2.2 j1).length = z1 - j1 + 1) ∧
    (∀ j1 ≤ z1, ∀ k2 ≤ z1 - j1, listGetN (listGet [] res.2.2 j1) k2 = s2TII q true st z1 z2 (min z2 MCAP) j1 k2) := by
  intro rem e1r e2r res
  have hz2q : z2 ≤ Q_PAIR := by omega
  have hts1_val : ∀ j1 ≤ z1, listGetN res.1 j1 = s2Ts1 q true st z1 z2 (min z2 MCAP) j1 := by
    intro j1 hj1
    simp only [res, computeS2Opt0, s2Ts1]
    rw [listGetN_map_range (z1 + 1) _ (by omega)]; congr 1
    have hfold : ∀ (n : Nat) (f : Nat → Nat) (g : Nat → Nat),
        (List.range n).foldl (fun acc i => if f i = 0 then acc else acc + f i * g i) 0 =
          ∑ i ∈ Finset.range n, f i * g i := by
      intro n f g
      have hstep : ∀ acc i, (if f i = 0 then acc else acc + f i * g i) = acc + f i * g i := by
        intro acc i; by_cases h0 : f i = 0 <;> simp [h0]
      simp_rw [hstep]; simpa using foldl_add_range n (fun i => f i * g i) 0
    rw [hfold]
    refine Finset.sum_congr rfl fun j2 hj2 => ?_
    have hj2' : j2 ≤ z2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj2)
    rw [k10DiagLit_get hz2q hj2',
        buildE1Layers_get hrel (rem := rem) (z := j1 + j2) (m1 := min j1 MCAP) (m2 := min j2 MCAP)
          (by omega) (by omega) (by omega) (by omega)]
  have hpairs : ∀ j1 ≤ z1,
      let j1c := min j1 MCAP
      let dj1 := j1 - j1c
      let lenK2 := z1 - j1 + 1
      let e2_j1 := listGet [] e2r j1c
      let init := List.replicate lenK2 0
      let cap2 := listGet [] capK10DiagLit z2
      let p := (List.range (z2 + 1)).foldl (fun (aI, aII) j2 =>
        let j2c := min j2 MCAP
        let dj2 := j2 - j2c
        let tri := listGet [] e2_j1 j2c
        let cap2j := listGet [] cap2 j2
        let m20 := listGetN cap2j 0
        let aI' := if m20 = 0 then aI else axpyNat m20 aI ((listGet [] tri dj1).drop dj2)
        let aII' := axpyK1Dense dj2 (cap2j.drop 1) (tri.drop (dj1 + 1)) aII
        (aI', aII')) (init, init)
      p.1.length = lenK2 ∧
      (∀ k2 ≤ z1 - j1, pRnd1 (listGetN p.1 k2) = s2TI q true st z1 z2 (min z2 MCAP) j1 k2) ∧
      p.2.length = lenK2 ∧
      (∀ k2 ≤ z1 - j1, pRnd1 (listGetN p.2 k2) = s2TII q true st z1 z2 (min z2 MCAP) j1 k2) := by
    intro j1 hj1
    set j1c := min j1 MCAP
    set dj1 := j1 - j1c
    set lenK2 := z1 - j1 + 1
    set e2_j1 := listGet [] e2r j1c
    set init := List.replicate lenK2 0
    set cap2 := listGet [] capK10DiagLit z2
    have hinv : ∀ n ≤ z2 + 1,
        let p := (List.range n).foldl (fun (aI, aII) j2 =>
          let j2c := min j2 MCAP
          let dj2 := j2 - j2c
          let tri := listGet [] e2_j1 j2c
          let cap2j := listGet [] cap2 j2
          let m20 := listGetN cap2j 0
          let aI' := if m20 = 0 then aI else axpyNat m20 aI ((listGet [] tri dj1).drop dj2)
          let aII' := axpyK1Dense dj2 (cap2j.drop 1) (tri.drop (dj1 + 1)) aII
          (aI', aII')) (init, init)
        p.1.length = lenK2 ∧
        (∀ k2 < lenK2, listGetN p.1 k2 =
          ∑ j2 ∈ Finset.range n, min (m16Exact z2 j2 0) (k1Entry true z2 (min z2 MCAP) j2) *
            e2Step st.v2 rem j1 j1c (j2 + k2) (min j2 MCAP)) ∧
        p.2.length = lenK2 ∧
        (∀ k2 < lenK2, listGetN p.2 k2 =
          ∑ j2 ∈ Finset.range n, ∑ k1 ∈ Finset.Icc 1 (z2 - j2),
            capPigeon z2 j2 k1 (k1Entry true z2 (min z2 MCAP) j2) *
              e2Step st.v2 rem (j1 + k1) j1c (j2 + k2) (min j2 MCAP)) := by
      intro n; induction n with
      | zero => intro _; exact ⟨by simp [init], fun k2 hk2 => by simp [init, listGetN_replicate _ _ _ hk2],
          by simp [init], fun k2 hk2 => by simp [init, listGetN_replicate _ _ _ hk2]⟩
      | succ n ih =>
        intro hn
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have ⟨hl1, hv1, hl2, hv2⟩ := ih (by omega)
        set pPrev := (List.range n).foldl (fun (aI, aII) j2 =>
          let j2c := min j2 MCAP
          let dj2 := j2 - j2c
          let tri := listGet [] e2_j1 j2c
          let cap2j := listGet [] cap2 j2
          let m20 := listGetN cap2j 0
          let aI' := if m20 = 0 then aI else axpyNat m20 aI ((listGet [] tri dj1).drop dj2)
          let aII' := axpyK1Dense dj2 (cap2j.drop 1) (tri.drop (dj1 + 1)) aII
          (aI', aII')) (init, init)
        have hall := buildE2Layers_all hrel (rem := rem) (m1 := j1c) (m2 := min n MCAP)
          (by omega) (by omega) (by omega) (by omega)
        set cap2n := listGet [] cap2 n
        set m20 := listGetN cap2n 0
        have hm20 : m20 = min (m16Exact z2 n 0) (k1Entry true z2 (min z2 MCAP) n) := by
          have hc := capK10DiagLit_get hz2q (j := n) (k := 0) (by omega)
          simpa [m20, cap2n, cap2, capPigeon] using hc
        have hcapn_len : (cap2n.drop 1).length = z2 - n := by
          simp only [cap2n, cap2, capK10DiagLit_eq]; unfold buildCapK1Diag
          rw [listGet_map_range [] (Q_PAIR + 1) _ (by omega),
              listGet_map_range [] (z2 + 1) _ (by omega),
              List.length_drop, List.length_map, List.length_range]; omega
        have ⟨hlA, hvA⟩ := axpyK1Dense_spec (n - min n MCAP) (cap2n.drop 1)
          ((listGet [] e2_j1 (min n MCAP)).drop (dj1 + 1)) pPrev.2
          (by rw [hcapn_len, List.length_drop, hall.1]; omega)
          (fun r hr => by
            rw [hcapn_len] at hr; rw [listGet_drop, hall.2.1 (dj1 + 1 + r) (by omega), hl2]; omega)
        refine ⟨?_, ?_, hlA.trans hl2, fun k2 hk2 => ?_⟩
        · dsimp only; split_ifs; exact hl1; exact (axpyNat_length _ _ _).trans hl1
        · intro k2 hk2; dsimp only
          by_cases h0 : m20 = 0
          · rw [if_pos h0, hv1 k2 hk2, Finset.sum_range_succ, ← hm20, h0, Nat.zero_mul, Nat.add_zero]
          · rw [if_neg h0,
                listGetN_axpyNat _ _ _ (by omega) (by rw [List.length_drop, hall.2.1 dj1 (by omega)]; omega),
                hv1 k2 hk2, listGetN_drop, Finset.sum_range_succ]
            have he := hall.2.2 dj1 (by omega) (n - min n MCAP + k2) (by omega)
            rw [show j1c + dj1 = j1 by omega, show min n MCAP + (n - min n MCAP + k2) = n + k2 by omega] at he
            rw [he, show listGetN (listGet [] cap2 n) 0 = min (m16Exact z2 n 0) (k1Entry true z2 (min z2 MCAP) n) from hm20]
        · dsimp only
          rw [hvA k2 (by omega), hv2 k2 hk2, hcapn_len, Finset.sum_range_succ]
          congr 1
          refine Finset.sum_bij (fun r _ => r + 1) ?_ ?_ ?_ ?_
          · intro r hr; exact Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hr; omega)
          · intro a _ b _ h; omega
          · intro k1 hk1; simp only [Finset.mem_Icc] at hk1; exact ⟨k1 - 1, Finset.mem_range.mpr (by omega), by omega⟩
          · intro r hr
            have hr' : r < z2 - n := Finset.mem_range.mp hr
            rw [listGetN_drop, show 1 + r = r + 1 by omega, capK10DiagLit_get hz2q (by omega), listGet_drop]
            have he := hall.2.2 (dj1 + 1 + r) (by omega) (n - min n MCAP + k2) (by omega)
            rw [show j1c + (dj1 + 1 + r) = j1 + (r + 1) by omega,
                show min n MCAP + (n - min n MCAP + k2) = n + k2 by omega] at he
            rw [he]
    have ⟨hl1, hv1, hl2, hv2⟩ := hinv (z2 + 1) le_rfl
    exact ⟨hl1, fun k2 hk2 => by rw [hv1 k2 (by omega)]; rfl, hl2, fun k2 hk2 => by rw [hv2 k2 (by omega)]; rfl⟩
  refine ⟨by simp [res, computeS2Opt0], hts1_val, by simp [res, computeS2Opt0], ?_, ?_,
    by simp [res, computeS2Opt0], ?_, ?_⟩
  · intro j1 hj1; simp only [res, computeS2Opt0]
    rw [listGet_map ([], []) [] Prod.fst _ (by simp; omega), listGet_map_range ([], []) (z1 + 1) _ (by omega), List.length_map]
    exact (hpairs j1 hj1).1
  · intro j1 hj1 k2 hk2; simp only [res, computeS2Opt0]
    rw [listGet_map ([], []) [] Prod.fst _ (by simp; omega), listGet_map_range ([], []) (z1 + 1) _ (by omega),
        listGetN_map _ _ (by rw [(hpairs j1 hj1).1]; omega)]
    exact (hpairs j1 hj1).2.1 k2 hk2
  · intro j1 hj1; simp only [res, computeS2Opt0]
    rw [listGet_map ([], []) [] Prod.snd _ (by simp; omega), listGet_map_range ([], []) (z1 + 1) _ (by omega), List.length_map]
    exact (hpairs j1 hj1).2.2.1
  · intro j1 hj1 k2 hk2; simp only [res, computeS2Opt0]
    rw [listGet_map ([], []) [] Prod.snd _ (by simp; omega), listGet_map_range ([], []) (z1 + 1) _ (by omega),
        listGetN_map _ _ (by rw [(hpairs j1 hj1).2.2.1]; omega)]
    exact (hpairs j1 hj1).2.2.2 k2 hk2

private theorem evalS2Opt0_eq {q : Nat} (hq : q ≤ Q_PAIR)
    {st : PairState} {stF : PairStateFast} (hrel : StateRel q st stF)
    {z1 z2 : Nat} (hz12 : z1 + z2 ≤ q) :
    let rem := q - z1 - z2
    let e1r := listGet [] (buildE1Layers stF.v1 q) rem
    let e2r := listGet [] (buildE2Layers stF.v2 q) rem
    let sh := computeS2Opt0 z1 z2 e1r e2r
    evalS2Opt0 z1 sh.1 sh.2.1 sh.2.2 = stepV2Raw q true st z1 (min z1 MCAP) z2 (min z2 MCAP) := by
  intro rem e1r e2r sh
  have hsh := computeS2Opt0_spec hq hrel hz12
  dsimp only at hsh
  unfold evalS2Opt0 stepV2Raw
  have hS : dotNat (listGet [] k10DiagLit z1) sh.1 =
      ∑ j1 ∈ Finset.range (z1 + 1), k1Entry true z1 (min z1 MCAP) j1 * s2Ts1 q true st z1 z2 (min z2 MCAP) j1 := by
    rw [dotNat_eq_sum _ _ (z1 + 1) (k10DiagLit_len (by omega)) hsh.1]
    refine Finset.sum_congr rfl fun j1 hj1 => ?_
    have hj1' : j1 ≤ z1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj1)
    rw [k10DiagLit_get (by omega) hj1', hsh.2.1 j1 hj1']
  have hI : dot2Nat (listGet [] capK10DiagLit z1) sh.2.1 =
      ∑ j1 ∈ Finset.range (z1 + 1), ∑ k2 ∈ Finset.range (z1 - j1 + 1),
        capPigeon z1 j1 k2 (k1Entry true z1 (min z1 MCAP) j1) * s2TI q true st z1 z2 (min z2 MCAP) j1 k2 := by
    rw [dot2Nat_eq_sum _ _ (z1 + 1) (fun j1 => z1 - j1 + 1)]
    · refine Finset.sum_congr rfl fun j1 hj1 => Finset.sum_congr rfl fun k2 hk2 => ?_
      have hj1' : j1 ≤ z1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj1)
      have hk2' : k2 ≤ z1 - j1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk2)
      rw [capK10DiagLit_get (by omega) (by omega), hsh.2.2.2.2.1 j1 hj1' k2 hk2']
    · rw [capK10DiagLit_eq]; unfold buildCapK1Diag
      rw [listGet_map_range [] (Q_PAIR + 1) _ (by omega), List.length_map, List.length_range]
    · exact hsh.2.2.1
    · intro j1 hj1
      rw [capK10DiagLit_eq]; unfold buildCapK1Diag
      rw [listGet_map_range [] (Q_PAIR + 1) _ (by omega), listGet_map_range [] (z1 + 1) _ hj1,
          List.length_map, List.length_range]
    · intro j1 hj1; exact hsh.2.2.2.1 j1 (Nat.lt_succ_iff.mp hj1)
  have hII : dot2Nat (listGet [] minK10DiagLit z1) sh.2.2 =
      ∑ j1 ∈ Finset.range (z1 + 1), ∑ k2 ∈ Finset.range (z1 - j1 + 1),
        min (m16Exact z1 j1 k2) (k1Entry true z1 (min z1 MCAP) j1) * s2TII q true st z1 z2 (min z2 MCAP) j1 k2 := by
    rw [dot2Nat_eq_sum _ _ (z1 + 1) (fun j1 => z1 - j1 + 1)]
    · refine Finset.sum_congr rfl fun j1 hj1 => Finset.sum_congr rfl fun k2 hk2 => ?_
      have hj1' : j1 ≤ z1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj1)
      have hk2' : k2 ≤ z1 - j1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk2)
      rw [minK10DiagLit_get (by omega) (by omega), hsh.2.2.2.2.2.2.2 j1 hj1' k2 hk2']
    · rw [minK10DiagLit_eq]; unfold buildMinK1Diag
      rw [listGet_map_range [] (Q_PAIR + 1) _ (by omega), List.length_map, List.length_range]
    · exact hsh.2.2.2.2.2.1
    · intro j1 hj1
      rw [minK10DiagLit_eq]; unfold buildMinK1Diag
      rw [listGet_map_range [] (Q_PAIR + 1) _ (by omega), listGet_map_range [] (z1 + 1) _ hj1,
          List.length_map, List.length_range]
    · intro j1 hj1; exact hsh.2.2.2.2.2.2.1 j1 (Nat.lt_succ_iff.mp hj1)
  dsimp only
  rw [hS, hI, hII]

theorem step0AndRootOpt_eq {q : Nat} (hq : q ≤ Q_PAIR)
    {st : PairState} {stF : PairStateFast} (hrel : StateRel q st stF) :
    step0AndRootOpt q stF = rootProjPairDef q (stepPairDef q true st) := by
  unfold step0AndRootOpt rootProjPairDef
  dsimp only [stepPairDef]
  rw [foldl_add_range, Nat.zero_add]
  have hsame : ∑ z ∈ Finset.range (q + 1),
      listGetN (listGet [] b16ExactTbl q) z *
        min PUNIT (cdiv (dotNat (listGet [] k20DiagLit z) (listGet [] (diagEsOf q (buildEsLayers stF.vs q)) z) +
          15 * dot2Nat (listGet [] wVsDiff0DiagLit z) (listGet [] (diagE2Of q (buildE2Layers stF.v2 q)) z)) (16 * PUNIT)) =
      ∑ z ∈ Finset.range (q + 1), b16Exact q z * stepVsDef q true st z (min z MCAP) := by
    refine Finset.sum_congr rfl fun z hz => ?_
    have hzq : z ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hz)
    rw [b16ExactTbl_get hq hzq]
    congr 1; unfold stepVsDef
    rw [Nat.min_eq_left (min_le_right _ _)]
    have hS : dotNat (listGet [] k20DiagLit z) (listGet [] (diagEsOf q (buildEsLayers stF.vs q)) z) =
        ∑ j ∈ Finset.range (z + 1), k2Entry true z (min z MCAP) j * esStep st.vs (q - z) j (min j MCAP) := by
      rw [dotNat_eq_sum _ _ (z + 1) (k20DiagLit_len (by omega)) (by
        unfold diagEsOf; rw [listGet_map_range [] (q + 1) _ (by omega), List.length_map, List.length_range])]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j ≤ z := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [k20DiagLit_get (by omega) hj', diagEsOf_get hrel hzq hj']
    have hD : dot2Nat (listGet [] wVsDiff0DiagLit z) (listGet [] (diagE2Of q (buildE2Layers stF.v2 q)) z) =
        ∑ a ∈ Finset.range (z + 1), ∑ b ∈ Finset.range (z - a + 1),
          kSplitEntry true z (min z MCAP) a b *
            e2Step st.v2 (q - z) a (min a MCAP) b (min b MCAP) := by
      rw [dot2Nat_eq_sum _ _ (z + 1) (fun a => z - a + 1)]
      · refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
        have ha' : a ≤ z := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        have hb' : b ≤ z - a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
        rw [wVsDiff0DiagLit_get (by omega) (by omega), diagE2Of_get hrel hzq (by omega)]
      · rw [wVsDiff0DiagLit_eq]; unfold buildKSplit0Diag
        rw [listGet_map_range [] (Q_PAIR + 1) _ (by omega)]
        exact buildKSplit_z_len (by omega) le_rfl
      · unfold diagE2Of; rw [listGet_map_range [] (q + 1) _ (by omega), List.length_map, List.length_range]
      · intro a ha
        rw [wVsDiff0DiagLit_eq]; unfold buildKSplit0Diag
        rw [listGet_map_range [] (Q_PAIR + 1) _ (by omega)]
        exact buildKSplit_z_row_len (by omega) le_rfl (Nat.lt_succ_iff.mp ha)
      · intro a ha
        unfold diagE2Of; rw [listGet_map_range [] (q + 1) _ (by omega), listGet_map_range [] (z + 1) _ ha,
            List.length_map, List.length_range]
    rw [hS, hD]
  have hdiff_fold : ∀ (n : Nat) (f : Nat → Nat → Nat) (g : Nat → Nat),
      (List.range n).foldl (fun acc1 a => (List.range (g a)).foldl (fun acc2 b => acc2 + f a b) acc1) 0 =
        ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range (g a), f a b := by
    intro n f g
    have hs (a acc1) := foldl_add_range (g a) (f a) acc1
    simp_rw [hs]; simpa using foldl_add_range n (fun a => ∑ b ∈ Finset.range (g a), f a b) 0
  rw [hdiff_fold]
  have hdiff_eval :
      ∑ z1 ∈ Finset.range (q / 2 + 1), ∑ dz ∈ Finset.range (q - 2 * z1 + 1),
        (if z1 = z1 + dz then 1 else 2) * listGetN (listGet [] (listGet [] m16ExactTbl q) z1) (z1 + dz) *
          evalS2Opt0 z1
            (computeS2Opt0 z1 (z1 + dz) (listGet [] (buildE1Layers stF.v1 q) (q - z1 - (z1 + dz)))
              (listGet [] (buildE2Layers stF.v2 q) (q - z1 - (z1 + dz)))).1
            (computeS2Opt0 z1 (z1 + dz) (listGet [] (buildE1Layers stF.v1 q) (q - z1 - (z1 + dz)))
              (listGet [] (buildE2Layers stF.v2 q) (q - z1 - (z1 + dz)))).2.1
            (computeS2Opt0 z1 (z1 + dz) (listGet [] (buildE1Layers stF.v1 q) (q - z1 - (z1 + dz)))
              (listGet [] (buildE2Layers stF.v2 q) (q - z1 - (z1 + dz)))).2.2 =
      ∑ z1 ∈ Finset.range (q + 1), ∑ z2 ∈ Finset.range (q - z1 + 1),
        m16Exact q z1 z2 * stepV2Def q true st z1 (min z1 MCAP) z2 (min z2 MCAP) := by
    have hterm : ∀ z1 ∈ Finset.range (q / 2 + 1), ∀ dz ∈ Finset.range (q - 2 * z1 + 1),
        (if z1 = z1 + dz then 1 else 2) * listGetN (listGet [] (listGet [] m16ExactTbl q) z1) (z1 + dz) *
          evalS2Opt0 z1
            (computeS2Opt0 z1 (z1 + dz) (listGet [] (buildE1Layers stF.v1 q) (q - z1 - (z1 + dz)))
              (listGet [] (buildE2Layers stF.v2 q) (q - z1 - (z1 + dz)))).1
            (computeS2Opt0 z1 (z1 + dz) (listGet [] (buildE1Layers stF.v1 q) (q - z1 - (z1 + dz)))
              (listGet [] (buildE2Layers stF.v2 q) (q - z1 - (z1 + dz)))).2.1
            (computeS2Opt0 z1 (z1 + dz) (listGet [] (buildE1Layers stF.v1 q) (q - z1 - (z1 + dz)))
              (listGet [] (buildE2Layers stF.v2 q) (q - z1 - (z1 + dz)))).2.2 =
        (if dz = 0 then 1 else 2) *
          (m16Exact q z1 (z1 + dz) * stepV2Def q true st z1 (min z1 MCAP) (z1 + dz) (min (z1 + dz) MCAP)) := by
      intro z1 hz1 dz hdz
      have hz1' : z1 ≤ q / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hz1)
      have hdz' : dz ≤ q - 2 * z1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hdz)
      rw [m16ExactTbl_get hq (by omega), evalS2Opt0_eq hq hrel (by omega)]
      have hdef : stepV2Def q true st z1 (min z1 MCAP) (z1 + dz) (min (z1 + dz) MCAP) =
          stepV2Raw q true st z1 (min z1 MCAP) (z1 + dz) (min (z1 + dz) MCAP) := by
        unfold stepV2Def
        rw [Nat.min_eq_left (min_le_right _ _), Nat.min_eq_left (min_le_right _ _)]
        have hcond : z1 < z1 + dz ∨ (z1 = z1 + dz ∧ min z1 MCAP ≤ min (z1 + dz) MCAP) := by
          by_cases hd0 : dz = 0
          · right; exact ⟨by omega, by omega⟩
          · left; omega
        rw [if_pos hcond]
      rw [hdef]; simp only [show (z1 = z1 + dz) ↔ dz = 0 by omega, Nat.mul_assoc]
    rw [Finset.sum_congr rfl fun z1 hz1 => Finset.sum_congr rfl fun dz hdz => hterm z1 hz1 dz hdz]
    let F (a b : Nat) : Nat := m16Exact q a b * stepV2Def q true st a (min a MCAP) b (min b MCAP)
    have hFsymm : ∀ a b, a + b ≤ q → F a b = F b a := by
      intro a b hab; dsimp only [F]
      have hm16 : m16Exact q a b = m16Exact q b a := by
        unfold m16Exact
        have hch : q.choose a * (q - a).choose b = q.choose b * (q - b).choose a := by
          have h1 := Nat.choose_mul (n := q) (k := a + b) (s := a) (by omega)
          have h2 := Nat.choose_mul (n := q) (k := a + b) (s := b) (by omega)
          rw [show a + b - a = b by omega] at h1
          rw [show a + b - b = a by omega] at h2
          have hsym := Nat.choose_symm (n := a + b) (k := a) (by omega)
          rw [show a + b - a = b by omega] at hsym
          rw [hsym] at h2; exact h1.symm.trans h2
        rw [hch, show q - a - b = q - b - a by omega]
      have hv2 : stepV2Def q true st a (min a MCAP) b (min b MCAP) =
          stepV2Def q true st b (min b MCAP) a (min a MCAP) :=
        stepPairDef_v2Symm q true st a (min a MCAP) b (min b MCAP)
      rw [hm16, hv2]
    change ∑ z1 ∈ Finset.range (q / 2 + 1), ∑ dz ∈ Finset.range (q - 2 * z1 + 1),
        (if dz = 0 then 1 else 2) * F z1 (z1 + dz) =
      ∑ z1 ∈ Finset.range (q + 1), ∑ z2 ∈ Finset.range (q - z1 + 1), F z1 z2
    let S : Finset (Nat × Nat) := (Finset.range (q + 1)).sigma (fun z1 => Finset.range (q - z1 + 1)) |>.map
      ⟨fun x => (x.1, x.2), fun ⟨a1, b1⟩ ⟨a2, b2⟩ h => by cases h; rfl⟩
    have hRHS : ∑ z1 ∈ Finset.range (q + 1), ∑ z2 ∈ Finset.range (q - z1 + 1), F z1 z2 = ∑ p ∈ S, F p.1 p.2 := by
      simp only [S, Finset.sum_map, Finset.sum_sigma]; rfl
    have hmemS : ∀ a b, (a, b) ∈ S ↔ a + b ≤ q := by
      intro a b; simp only [S, Finset.mem_map, Finset.mem_sigma, Finset.mem_range]
      constructor
      · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, h⟩; cases h; omega
      · intro h; exact ⟨⟨a, b⟩, ⟨by dsimp; omega, by dsimp; omega⟩, rfl⟩
    let Slt := S.filter fun p => p.1 < p.2
    let Seq := S.filter fun p => p.1 = p.2
    let Sgt := S.filter fun p => p.2 < p.1
    have hpart : ∑ p ∈ S, F p.1 p.2 = (∑ p ∈ Seq, F p.1 p.2) + (∑ p ∈ Slt, F p.1 p.2) + (∑ p ∈ Sgt, F p.1 p.2) := by
      have h1 : S = Seq ∪ (Slt ∪ Sgt) := by
        ext ⟨a, b⟩; simp only [Seq, Slt, Sgt, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro h; rcases lt_trichotomy a b with h1 | h2 | h3
          · right; left; exact ⟨h, h1⟩
          · left; exact ⟨h, h2⟩
          · right; right; exact ⟨h, h3⟩
        · rintro (h | h | h) <;> exact h.1
      have hd1 : Disjoint Seq (Slt ∪ Sgt) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        simp only [Seq, Slt, Sgt, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
      have hd2 : Disjoint Slt Sgt := by
        rw [Finset.disjoint_left]; intro p h1 h2
        simp only [Slt, Sgt, Finset.mem_filter] at h1 h2; omega
      rw [h1, Finset.sum_union hd1, Finset.sum_union hd2, Nat.add_assoc]
    have hswap : ∑ p ∈ Sgt, F p.1 p.2 = ∑ p ∈ Slt, F p.1 p.2 := by
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro ⟨a, b⟩ hp; simp only [Sgt, Slt, Finset.mem_filter, hmemS] at hp ⊢; omega
      · intro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h; cases h; rfl
      · intro ⟨a, b⟩ hp; simp only [Slt, Finset.mem_filter, hmemS] at hp
        exact ⟨(b, a), Finset.mem_filter.mpr ⟨(hmemS b a).mpr (by omega), hp.2⟩, rfl⟩
      · intro ⟨a, b⟩ hp; simp only [Sgt, Finset.mem_filter, hmemS] at hp; exact hFsymm a b hp.1
    have hLHS : ∑ z1 ∈ Finset.range (q / 2 + 1), ∑ dz ∈ Finset.range (q - 2 * z1 + 1),
          (if dz = 0 then 1 else 2) * F z1 (z1 + dz) =
        (∑ p ∈ Seq, F p.1 p.2) + 2 * (∑ p ∈ Slt, F p.1 p.2) := by
      have hsplit (z1 : Nat) : ∑ dz ∈ Finset.range (q - 2 * z1 + 1), (if dz = 0 then 1 else 2) * F z1 (z1 + dz) =
          F z1 z1 + 2 * ∑ k ∈ Finset.range (q - 2 * z1), F z1 (z1 + (k + 1)) := by
        rw [Finset.sum_range_succ', if_pos rfl, one_mul, Nat.add_zero, Nat.add_comm, Finset.mul_sum]; congr 1
      simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      · refine Finset.sum_bij (fun z1 _ => (z1, z1)) ?_ ?_ ?_ ?_
        · intro z1 hz1; simp only [Finset.mem_range] at hz1
          exact Finset.mem_filter.mpr ⟨(hmemS z1 z1).mpr (by omega), rfl⟩
        · intro a _ b _ h; cases h; rfl
        · intro ⟨a, b⟩ hp; simp only [Seq, Finset.mem_filter, hmemS] at hp
          exact ⟨a, Finset.mem_range.mpr (by omega), by cases hp.2; rfl⟩
        · intro _ _; rfl
      · congr 1
        rw [← Finset.sum_sigma (s := Finset.range (q / 2 + 1))
              (t := fun i => Finset.range (q - 2 * i)) (f := fun p => F p.1 (p.1 + (p.2 + 1)))]
        refine Finset.sum_bij (fun p _ => (p.1, p.1 + (p.2 + 1))) ?_ ?_ ?_ ?_
        · intro ⟨z1, k⟩ hp; simp only [Finset.mem_sigma, Finset.mem_range] at hp
          exact Finset.mem_filter.mpr ⟨(hmemS _ _).mpr (by dsimp; omega), by dsimp; omega⟩
        · intro ⟨a1, k1⟩ _ ⟨a2, k2⟩ _ h; simp only [Prod.mk.injEq] at h
          exact Sigma.ext h.1 (heq_of_eq (by dsimp; omega))
        · intro ⟨a, b⟩ hp; simp only [Slt, Finset.mem_filter, hmemS] at hp
          exact ⟨⟨a, b - a - 1⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp; omega),
            Finset.mem_range.mpr (by dsimp; omega)⟩, by dsimp; exact Prod.ext rfl (by omega)⟩
        · intro _ _; rfl
    rw [hRHS, hpart, hswap, hLHS]; omega
  rw [hsame, hdiff_eval]

/-- **Master Equivalence Theorem (`q ≤ Q_PAIR`):** `runPairOpt q = pairDPVal q`. -/
theorem runPairOpt_eq {q : Nat} (hq : q ≤ Q_PAIR) :
    runPairOpt q = pairDPVal q := by
  unfold runPairOpt pairDPVal
  have h11 : pairStateRev q 11 = stepPairDef q true (pairStateRev q 10) := rfl
  rw [h11]
  exact step0AndRootOpt_eq hq (iterMidOpt_rel hq 10 le_rfl)

end ShrincsGolfCandidate.M167_2832.PairDPFastReplay
