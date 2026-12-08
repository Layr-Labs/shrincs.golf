import ShrincsGolfCandidate.M167_2832.PairDPTableDataC
import ShrincsGolfCandidate.M167_2832.MergeFastData

/-!
# Fast program for the pair recursion with the exact merge table (`MergeFast.lean`)

Copied from `PairDPFastReplay.lean` (contest entry #612); the same-leaf weights are `MergeFastData.w1JLit`. Only the program and the
lemmas that join slices are here, so the tables `MergeReplay*` depend on literals only. `MergeFastEq.lean` proves
`runPairJ q = pairValJ q`.
-/

namespace ShrincsGolfCandidate.M167_2832.MergeFast

open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.PairDPLocalData (MCAP PUNIT Q_PAIR loc1GL256 loc2GL256
  loc1Arr0 loc1ArrM loc2Arr0 loc2ArrM tvL1_256 tvL2_256 glCellIdx)
open ShrincsGolfCandidate.M167_2832.OccDP (cdiv)
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPTableDataA
open ShrincsGolfCandidate.M167_2832.PairDPTableDataB
open ShrincsGolfCandidate.M167_2832.PairDPTableDataC
open ShrincsGolfCandidate.M167_2832.MergeFastData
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

/-- Cells with one last symbol and two paths, `z` signatures on that symbol. -/
def v1Row (dEs : List (List Nat)) (dE2 : List (List (List Nat))) (z : Nat) : List (List Nat) :=
  let esD := listGet [] dEs z
  let e2D := listGet [] dE2 z
  let wSz := listGet [] w1JLit z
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

def stepV1UpOpt (q : Nat) (esL : List (List (List Nat))) (e2L : List (List (List (List (List Nat))))) :
    List (List (List Nat)) :=
  let dEs := diagEsOf q esL
  let dE2 := diagE2Of q e2L
  (List.range (q + 1)).map (v1Row dEs dE2)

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

theorem list_drop_drop {α : Type} (xs : List α) (a b : Nat) :
    (xs.drop a).drop b = xs.drop (a + b) := by
  induction a generalizing xs with
  | zero => simp
  | succ a ih => cases xs with | nil => simp | cons _ xs => simp [Nat.succ_add, ih xs]

theorem list_drop_take_append {α : Type} (xs : List α) {a b : Nat} (hab : a ≤ b) :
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

theorem listGet_map_range {α : Type} (d : α) (n : Nat) (f : Nat → α) {i : Nat} (hi : i < n) :
    listGet d ((List.range n).map f) i = f i := by
  have hgen : ∀ (l : List Nat) (j : Nat) (hj : j < l.length),
      listGet d (l.map f) j = f (l[j]'hj) := by
    intro l; induction l with
    | nil => intro j hj; simp at hj
    | cons a as ih => intro j hj; cases j with | zero => rfl | succ j' => exact ih j' (Nat.lt_of_succ_lt_succ hj)
  rw [hgen (List.range n) i (by simpa using hi)]; simp

theorem listGet_map_range' {α : Type} (d : α) (s n : Nat) (f : Nat → α) {i : Nat} (hi : i < n) :
    listGet d ((List.range' s n).map f) i = f (s + i) := by
  have hgen : ∀ (l : List Nat) (j : Nat) (hj : j < l.length),
      listGet d (l.map f) j = f (l[j]'hj) := by
    intro l; induction l with
    | nil => intro j hj; simp at hj
    | cons a as ih => intro j hj; cases j with | zero => rfl | succ j' => exact ih j' (Nat.lt_of_succ_lt_succ hj)
  rw [hgen (List.range' s n) i (by simpa using hi)]; simp

theorem listGetN_map_range (n : Nat) (f : Nat → Nat) {i : Nat} (hi : i < n) :
    listGetN ((List.range n).map f) i = f i := by
  have hgen : ∀ (l : List Nat) (j : Nat) (hj : j < l.length),
      listGetN (l.map f) j = f (l[j]'hj) := by
    intro l; induction l with
    | nil => intro j hj; simp at hj
    | cons a as ih => intro j hj; cases j with | zero => rfl | succ j' => exact ih j' (Nat.lt_of_succ_lt_succ hj)
  rw [hgen (List.range n) i (by simpa using hi)]; simp

theorem listGetN_map (f : Nat → Nat) (l : List Nat) {i : Nat} (hi : i < l.length) :
    listGetN (l.map f) i = f (listGetN l i) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a as ih => cases i with | zero => rfl | succ i' => exact ih (Nat.lt_of_succ_lt_succ hi)

theorem listGet_map {α β : Type} (d1 : α) (d2 : β) (f : α → β) (l : List α) {i : Nat}
    (hi : i < l.length) : listGet d2 (l.map f) i = f (listGet d1 l i) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a as ih => cases i with | zero => rfl | succ i' => exact ih (Nat.lt_of_succ_lt_succ hi)

theorem listGetN_take (n u : Nat) (xs : List Nat) (hu : u < n) :
    listGetN (xs.take n) u = listGetN xs u := by
  induction n generalizing xs u with
  | zero => omega
  | succ n ih => cases xs with
    | nil => rfl
    | cons a as => cases u with | zero => rfl | succ u' => exact ih u' as (Nat.lt_of_succ_lt_succ hu)

theorem listGet_take {α : Type} (d : α) (n u : Nat) (xs : List α) (hu : u < n) :
    listGet d (xs.take n) u = listGet d xs u := by
  induction n generalizing xs u with
  | zero => omega
  | succ n ih => cases xs with
    | nil => rfl
    | cons a as => cases u with | zero => rfl | succ u' => exact ih u' as (Nat.lt_of_succ_lt_succ hu)

theorem listGetN_drop (n u : Nat) (xs : List Nat) :
    listGetN (xs.drop n) u = listGetN xs (n + u) := by
  induction n generalizing xs with
  | zero => simp
  | succ n ih => cases xs with
    | nil => simp [listGetN]
    | cons a as =>
      simp only [List.drop_succ_cons, ih as]
      rw [show n + 1 + u = (n + u) + 1 by omega]; rfl

theorem listGet_drop {α : Type} (d : α) (n u : Nat) (xs : List α) :
    listGet d (xs.drop n) u = listGet d xs (n + u) := by
  induction n generalizing xs with
  | zero => simp
  | succ n ih => cases xs with
    | nil => simp [listGet]
    | cons a as =>
      simp only [List.drop_succ_cons, ih as]
      rw [show n + 1 + u = (n + u) + 1 by omega]; rfl

theorem listGetN_replicate (n v i : Nat) (hi : i < n) :
    listGetN (List.replicate n v) i = v := by
  induction n generalizing i with
  | zero => omega
  | succ n ih => cases i with | zero => rfl | succ i' => exact ih i' (Nat.lt_of_succ_lt_succ hi)

theorem foldl_add_range (n : Nat) (f : Nat → Nat) :
    ∀ init, (List.range n).foldl (fun acc i => acc + f i) init = init + ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => intro init; simp
  | succ n ih =>
    intro init
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, Finset.sum_range_succ]
    omega

theorem range_eq_range'_zero (n : Nat) : List.range n = List.range' 0 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, ih]
    have h := List.range'_append (s := 0) (m := n) (n := 1) (step := 1)
    simp only [Nat.one_mul, Nat.zero_add] at h
    exact h

theorem foldl_nested_add (f : Nat → Nat → Nat) (g : Nat → Nat) :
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

theorem foldl_nested_append (f : Nat → Nat → Nat) (g : Nat → Nat) (xs ys : List Nat) :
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
/-! ### 3. Joining slices -/

theorem v2_join {q : Nat} {e1L : List (List (List (List Nat)))} {e2L : List (List (List (List (List Nat))))}
    {c : List (List (List (List Nat)))} {lo a b : Nat}
    (ha : stepV2SliceOpt q e1L e2L lo a = (c.drop lo).take a)
    (hb : stepV2SliceOpt q e1L e2L (lo + a) b = (c.drop (lo + a)).take b) :
    stepV2SliceOpt q e1L e2L lo (a + b) = (c.drop lo).take (a + b) := by
  rw [stepV2SliceOpt_append, ha, hb, List.take_add, List.drop_drop]

theorem step_of_parts {q : Nat} {st : PairStateFast} {c : PairCkpt} (hl : c.v2Up.length = q / 2 + 1)
    (hvs : stepVsOpt q (buildEsLayers st.vs q) (buildE2Layers st.v2 q) = c.vs)
    (hv1 : stepV1UpOpt q (buildEsLayers st.vs q) (buildE2Layers st.v2 q) = c.v1Up)
    (hv2 : stepV2SliceOpt q (buildE1Layers st.v1 q) (buildE2Layers st.v2 q) 0 (q / 2 + 1) = (c.v2Up.drop 0).take (q / 2 + 1)) :
    stepPairOpt q st = unpackCkpt q c := by
  refine stepPairOpt_of_ckpt ?_
  rw [List.drop_zero, ← hl, List.take_length, hl] at hv2
  cases c
  simp only [stepCkpt, PairCkpt.mk.injEq]
  exact ⟨hvs, hv1, hv2⟩

/-- Boolean check of one whole round. -/
def chkCkpt (q : Nat) (st : PairStateFast) (c : PairCkpt) : Bool :=
  let r := stepCkpt q st
  (r.vs == c.vs) && (r.v1Up == c.v1Up) && (r.v2Up == c.v2Up)

theorem step_of_chk {q : Nat} {st : PairStateFast} {c : PairCkpt} (h : chkCkpt q st c = true) :
    stepPairOpt q st = unpackCkpt q c := by
  refine stepPairOpt_of_ckpt ?_
  simp only [chkCkpt, Bool.and_eq_true, beq_iff_eq] at h
  cases c
  exact PairCkpt.mk.injEq .. ▸ ⟨h.1.1, h.1.2, h.2⟩

theorem diff_join {q : Nat} {st : PairStateFast} {lo a lo' b n x y : Nat} (ha : step0DiffSliceOpt q st lo a = x)
    (hb : step0DiffSliceOpt q st lo' b = y) (h : lo + a = lo') (hn : a + b = n) : step0DiffSliceOpt q st lo n = x + y := by
  subst h hn
  rw [step0DiffSliceOpt_append, ha, hb]

theorem root_of_parts {q n : Nat} {st : PairStateFast} {x y : Nat} (hS : step0SameOpt q st = x)
    (hD : step0DiffSliceOpt q st 0 n = y) (hn : q / 2 + 1 = n) :
    step0AndRootOpt q st = min PUNIT (cdiv (x + 15 * y) (16 * PUNIT)) := by
  subst hn
  unfold step0AndRootOpt
  dsimp only
  change min PUNIT (cdiv (step0SameOpt q st + 15 * _) (16 * PUNIT)) = _
  rw [hS, ← hD]
  unfold step0DiffSliceOpt
  rw [range_eq_range'_zero]

/-! ### 4. Boolean checks for the tables -/

/-- One round: the cells with one path. -/
def chkVs (q : Nat) (st : PairStateFast) (c : PairCkpt) : Bool :=
  stepVsOpt q (buildEsLayers st.vs q) (buildE2Layers st.v2 q) == c.vs

/-- One round: the cells with one last symbol and two paths, `lo ≤ z < lo + n`. -/
def chkV1 (q : Nat) (st : PairStateFast) (c : PairCkpt) (lo n : Nat) : Bool :=
  let dEs := diagEsOf q (buildEsLayers st.vs q)
  let dE2 := diagE2Of q (buildE2Layers st.v2 q)
  (List.range' lo n).map (v1Row dEs dE2) == (c.v1Up.drop lo).take n

theorem chkV1_join {q : Nat} {st : PairStateFast} {c : PairCkpt} {lo a lo' b n : Nat} (ha : chkV1 q st c lo a = true)
    (hb : chkV1 q st c lo' b = true) (h : lo + a = lo') (hn : a + b = n) : chkV1 q st c lo n = true := by
  subst h hn
  have h := List.range'_append (s := lo) (m := a) (n := b) (step := 1)
  rw [Nat.one_mul] at h
  refine beq_iff_eq.mpr ?_
  rw [← h, List.map_append, beq_iff_eq.mp ha, beq_iff_eq.mp hb, List.take_add, List.drop_drop]

/-- One round: the cells with two last symbols, smaller load `lo ≤ z1 < lo + n`. -/
def chkS (q : Nat) (st : PairStateFast) (c : PairCkpt) (lo n : Nat) : Bool :=
  stepV2SliceOpt q (buildE1Layers st.v1 q) (buildE2Layers st.v2 q) lo n == (c.v2Up.drop lo).take n

theorem chkS_join {q : Nat} {st : PairStateFast} {c : PairCkpt} {lo a lo' b n : Nat} (ha : chkS q st c lo a = true)
    (hb : chkS q st c lo' b = true) (h : lo + a = lo') (hn : a + b = n) : chkS q st c lo n = true := by
  subst h hn
  exact beq_iff_eq.mpr (v2_join (beq_iff_eq.mp ha) (beq_iff_eq.mp hb))

theorem step_of_slices {q n : Nat} {st : PairStateFast} {c : PairCkpt} (hs : chkVs q st c = true)
    (hV : chkV1 q st c 0 (q + 1) = true) (hS : chkS q st c 0 n = true) (hn : q / 2 + 1 = n) (hl : c.v2Up.length = n)
    (hl1 : c.v1Up.length = q + 1) : stepPairOpt q st = unpackCkpt q c := by
  subst hn
  have h1 := beq_iff_eq.mp hV
  rw [List.drop_zero, ← hl1, List.take_length, hl1, ← range_eq_range'_zero] at h1
  exact step_of_parts hl (beq_iff_eq.mp hs) h1 (beq_iff_eq.mp hS)

/-- Add a round at the end. -/
theorem iter_snoc {q k : Nat} {s t u : PairStateFast} (h : iterMidOpt q k s = t) (h' : stepPairOpt q t = u) :
    iterMidOpt q (k + 1) s = u := by
  rw [iterMidOpt_add, h, iterMidOpt_one, h']

/-- Add `m + 1` rounds at the end. -/
theorem iter_snocs {q k m n : Nat} {s t u : PairStateFast} (h : iterMidOpt q k s = t)
    (h' : stepPairOpt q (iterMidOpt q m t) = u) (hn : k + (m + 1) = n) : iterMidOpt q n s = u := by
  subst hn
  rw [iterMidOpt_add, h, iterMidOpt_add, iterMidOpt_one, h']

/-- The whole run. -/
def runPairJ (q : Nat) : Nat := runPairOpt q

end ShrincsGolfCandidate.M167_2832.MergeFast
