import ShrincsGolfCandidate.Fable.T1.RhoKernelsD180

/-!
# FABLE-T1 · `PairDP`: exact-step 4-state Butterfly PairDP `(Vs, Vts, Vtd, Vtd_sat)` (`9L5`, `mc2 = 7, Kc = 8`)
-/

namespace ShrincsGolfCandidate.Fable.T1.PairDP

open ShrincsGolfCandidate.Fable.T1.RhoKernelsD180

def SCALE_DP : Nat := 2135987035920910082395021706169552114602704522356652769947041607822219725780640550022962086936576
def B96 : Nat := 79228162514264337593543950336
def B96sq : Nat := 6277101735386680763835789423207666416102355444464034512896
def divCeil (a b : Nat) : Nat := (a + b - 1) / b

def up {α : Type} : List α → List α
  | [] => [] | [x] => [x] | _ :: y :: ys => y :: up (y :: ys)
def lin2 (w : Nat) : List Nat → List Nat → List Nat
  | a :: as, b :: bs => (w * a + b) :: lin2 w as bs | _, _ => []
def step1 (w : Nat) (V : List Nat) : List Nat := lin2 w V (up V)
def lin3 (w : Nat) : List Nat → List Nat → List Nat → List Nat
  | a :: as, b :: bs, c :: cs => (w * a + b + c) :: lin3 w as bs cs | _, _, _ => []
def rows2 (w : Nat) : List (List Nat) → List (List Nat) → List (List Nat)
  | r :: rs, r' :: rs' => lin3 w r r' (up r) :: rows2 w rs rs' | _, _ => []
def step2 (w : Nat) (M : List (List Nat)) : List (List Nat) := rows2 w M (up M)
def addRow3 : List Nat → List Nat → List Nat
  | a :: as, b :: bs => (a + 3 * b) :: addRow3 as bs | _, _ => []
def addMat3 : List (List Nat) → List (List Nat) → List (List Nat)
  | a :: as, b :: bs => addRow3 a b :: addMat3 as bs | _, _ => []
def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x | n + 1, x => iter f n (f x)
def scanRev {α : Type} (f : α → α) : Nat → α → List α → List α
  | 0, x, acc => x :: acc | n + 1, x, acc => scanRev f n (f x) (x :: acc)
def wins {α : Type} (f : α → α) (q k : Nat) (V : α) : List α :=
  let km := min q k
  scanRev f km (iter f (q - km) V) []

def scanRemTd (q k : Nat) (V : List (List Nat)) : List (List (List Nat)) :=
  let rec go : Nat → Nat → List (List Nat) → List (List (List Nat)) → List (List (List Nat))
    | 0, _, cur, acc => cur :: acc
    | step + 1, rem, cur, acc =>
      let acc' := if step + 1 ≤ k then cur :: acc else acc
      let nxt := if rem < 12 then step2 30 cur else step2 122 cur
      go step (rem + 1) nxt acc'
  go q 0 V []

def dot : List Nat → List Nat → Nat | a :: as, b :: bs => a * b + dot as bs | _, _ => 0
def dot2 : List (List Nat) → List (List Nat) → Nat | a :: as, b :: bs => dot a b + dot2 as bs | _, _ => 0

def dot2_11 (k : List (List Nat)) (w : List (List Nat)) : Nat :=
  let rec goRows : List (List Nat) → List (List Nat) → Nat
    | kr :: krs, wr :: wrs => dot kr (wr.drop 1) + goRows krs wrs
    | _, _ => 0
  goRows k (w.drop 1)

def dot2_10 (k : List (List Nat)) (w : List (List Nat)) : Nat :=
  dot2 k (w.drop 1)

def dotS1Td (s1 : List Nat) (wts wtd : List (List Nat)) : Nat :=
  let rec go : List Nat → List (List Nat) → List (List Nat) → Nat
    | s :: ss, rt :: rts, rd :: rds => s * (rt.headD 0 + 3 * rd.headD 0) + go ss rts rds
    | _, _, _ => 0
  go s1 (wts.drop 1) (wtd.drop 1)

def mkSym9 (rows7 : List (List Nat)) (b8 : List Nat) (v88 : Nat) : List (List Nat) :=
  let c (r : List Nat) (i : Nat) := r.getD i 0
  let r1 := rows7.getD 0 []; let r2 := rows7.getD 1 []; let r3 := rows7.getD 2 []
  let r4 := rows7.getD 3 []; let r5 := rows7.getD 4 []; let r6 := rows7.getD 5 []; let r7 := rows7.getD 6 []
  [[0,0,0,0,0,0,0,0,0],
   0 :: r1 ++ [c b8 0],
   [0, c r1 1] ++ r2 ++ [c b8 1],
   [0, c r1 2, c r2 1] ++ r3 ++ [c b8 2],
   [0, c r1 3, c r2 2, c r3 1] ++ r4 ++ [c b8 3],
   [0, c r1 4, c r2 3, c r3 2, c r4 1] ++ r5 ++ [c b8 4],
   [0, c r1 5, c r2 4, c r3 3, c r4 2, c r5 1] ++ r6 ++ [c b8 5],
   [0, c r1 6, c r2 5, c r3 4, c r4 3, c r5 2, c r6 1] ++ r7 ++ [c b8 6],
   0 :: b8 ++ [v88]]

def stepLayer (q : Nat) (densVs : List Nat) (densTs : List (List Nat)) (densTd : List (List Nat))
    (dens32 : List (List Nat)) (densB8 : List Nat) (denSat : Nat)
    (st : List Nat × List (List Nat) × List (List Nat) × List (List Nat))
    : List Nat × List (List Nat) × List (List Nat) × List (List Nat) :=
  let (Vs, Vts, Vtd, VtdSat) := st
  let w1 := wins (step1 127) q 14 Vs
  let w2ts128 := wins (step2 126) q 14 Vts
  let w2td128 := wins (step2 126) q 14 Vtd
  let Wunsat := addMat3 Vts Vtd
  let wtdKE := scanRemTd q 14 Wunsat
  let wtd32 := wins (step2 30) q 14 Wunsat
  let w1sat := wins (step1 31) q 7 Vs
  let w2tss := wins (step2 30) q 7 Vts
  let w2tdss := wins (step2 30) q 7 VtdSat
  let sat1 := (w1sat.headD []).headD 0
  let satTs := ((w2tss.headD []).headD []).headD 0
  let satTd := ((w2tdss.headD []).headD []).headD 0
  let satSame := min SCALE_DP (divCeil (sat1 + 7 * satTs + 24 * satTd) (32 * denSat))
  let satDiff := min SCALE_DP (divCeil (satTs + 3 * satTd) (4 * denSat))
  let nVs := 0 :: (List.range' 1 10).map (fun n =>
    if n ≤ min q 10 then
      let a2 := dot (tkD180_S2_4.getD n []) ((w1.getD n []).drop 1)
      let aj := dot2_11 (tkD180_SJts.getD n []) (w2ts128.getD n []) + dot2_11 (tkD180_SJtd.getD n []) (w2td128.getD n [])
      min SCALE_DP (divCeil (a2 + aj) (densVs.getD n 1))
    else 0) ++ [if 11 ≤ q then satSame else 0]
  let triTs := (List.range 7).map fun i =>
    let n1 := i + 1
    let mRow := tkD180_M_tri.getD i []; let xtsRow := tkD180_Xts_tri.getD i []
    let xtdRow := tkD180_Xtd_tri.getD i []; let dRow := densTs.getD i []
    (List.range (7 - i)).map fun j =>
      let rem := 2 * n1 + j
      if rem ≤ q then
        let aM := dot (mRow.getD j []) ((w1.getD rem []).drop 1)
        let aX := dot2_11 (xtsRow.getD j []) (w2ts128.getD rem []) + dot2_11 (xtdRow.getD j []) (w2td128.getD rem [])
        min SCALE_DP (divCeil (aM + aX) (dRow.getD j 1))
      else 0
  let triTd := (List.range 7).map fun i =>
    let n1 := i + 1
    let pRow := tkD180_P11_tri.getD i []; let dRow := densTd.getD i []
    (List.range (7 - i)).map fun j =>
      let rem := 2 * n1 + j
      if rem ≤ q then
        let aP := dot2_11 (pRow.getD j []) (wtdKE.getD rem [])
        min SCALE_DP (divCeil aP (dRow.getD j 1))
      else 0
  let triTds := (List.range 7).map fun i =>
    let n1 := i + 1
    let pRow := tkD180_P11_tri.getD i []; let dRow := dens32.getD i []
    (List.range (7 - i)).map fun j =>
      let rem := 2 * n1 + j
      if rem ≤ q then
        let aP := dot2_11 (pRow.getD j []) (wtd32.getD rem [])
        min SCALE_DP (divCeil aP (dRow.getD j 1))
      else 0
  let b8Ts := (List.range 7).map fun i =>
    let n1 := i + 1
    if n1 + 8 ≤ q then
      let a1 := dot (tkD180_S1a_1.getD n1 []) ((w1sat.getD n1 []).drop 1)
      let wts := w2tss.getD n1 []; let wtd := w2tdss.getD n1 []
      let ax := dot2_10 (tkD180_XAs.getD n1 []) wts + dot2_10 (tkD180_XAd.getD n1 []) wtd
      min SCALE_DP (divCeil (a1 + ax) (128 * densB8.getD i 1))
    else 0
  let b8Td := (List.range 7).map fun i =>
    let n1 := i + 1
    if n1 + 8 ≤ q then
      min SCALE_DP (divCeil (dotS1Td (tkD180_S1_1.getD n1 []) (w2tss.getD n1 []) (w2tdss.getD n1 [])) (4 * densB8.getD i 1))
    else 0
  let v88ts := if 16 ≤ q then satSame else 0
  let v88td := if 16 ≤ q then satDiff else 0
  (nVs, mkSym9 triTs b8Ts v88ts, mkSym9 triTd b8Td v88td, mkSym9 triTds b8Td v88td)

def densFor (q : Nat) :=
  let denSat := 32 ^ q
  let densVs := (List.range 11).map fun n => 128 * 32 ^ n * B96 * 128 ^ (q - n)
  let densTs := (List.range 7).map fun i =>
    let n1 := i + 1
    (List.range (7 - i)).map fun j =>
      let rem := 2 * n1 + j
      if rem ≤ q then 128 * 32 ^ rem * B96sq * 128 ^ (q - rem) else 1
  let densTd := (List.range 7).map fun i =>
    let n1 := i + 1
    (List.range (7 - i)).map fun j =>
      let rem := 2 * n1 + j
      if rem ≤ q then
        let r := q - rem
        4 * 32 ^ rem * B96sq * (32 ^ (min r 12) * 124 ^ (r - min r 12))
      else 1
  let dens32 := (List.range 7).map fun i =>
    let n1 := i + 1
    (List.range (7 - i)).map fun j =>
      let rem := 2 * n1 + j
      if rem ≤ q then 4 * 32 ^ rem * B96sq * 32 ^ (q - rem) else 1
  let densB8 := (List.range 7).map fun i =>
    let n1 := i + 1
    32 ^ n1 * B96 * 32 ^ (q - n1)
  (densVs, densTs, densTd, dens32, densB8, denSat)

def initSt : List Nat × List (List Nat) × List (List Nat) × List (List Nat) :=
  (List.replicate 12 SCALE_DP, List.replicate 9 (List.replicate 9 SCALE_DP),
   List.replicate 9 (List.replicate 9 SCALE_DP), List.replicate 9 (List.replicate 9 SCALE_DP))

def step3 (q : Nat) (st : List Nat × List (List Nat) × List (List Nat) × List (List Nat)) :=
  let (dVs, dTs, dTd, d32, dB8, dSat) := densFor q
  iter (stepLayer q dVs dTs dTd d32 dB8 dSat) 3 st

def finish3 (q : Nat) (st : List Nat × List (List Nat) × List (List Nat) × List (List Nat)) : Nat :=
  let (dVs, dTs, dTd, d32, dB8, dSat) := densFor q
  let (Vs, Vts, Vtd, _) := iter (stepLayer q dVs dTs dTd d32 dB8 dSat) 3 st
  let top_s := (iter (step1 15) q Vs).headD 0
  let top_ts := ((iter (step2 14) q Vts).headD []).headD 0
  let top_td := ((iter (step2 14) q Vtd).headD []).headD 0
  divCeil (top_s + 3 * top_ts + 12 * top_td) (16 * 16 ^ q)

def pairNum (q : Nat) : Nat := finish3 q (step3 q (step3 q initSt))
def pairDen (_q : Nat) : Nat := SCALE_DP

end ShrincsGolfCandidate.Fable.T1.PairDP
