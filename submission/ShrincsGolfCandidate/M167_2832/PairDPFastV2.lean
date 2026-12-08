-- optimize-pairdp: v1
import ShrincsGolfCandidate.M167_2832.PairDPFastReplay
import ShrincsGolfCandidate.M167_2832.PairDPFastV2Cert

/-!
# PairDP Fast Replay V2 (`PairDPFastV2.lean`)

Drop-in kernel-verified speedup over `PairDPFastReplay` with zero modifications to
`PairDPKernel.lean`, `PairDPBridge.lean`, or `PairDPFastReplay.lean`.
-/

namespace ShrincsGolfCandidate.M167_2832.PairDPFastV2

open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.PairDPLocalData (MCAP PUNIT Q_PAIR)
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
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPFastV2Tables
open ShrincsGolfCandidate.M167_2832.PairDPFastV2Cert
open scoped BigOperators

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

/-! ### 1. Fast Structural Helpers & Zero-Triangle Compaction -/

def dropS {α : Type} : Nat → List α → List α
  | 0, xs => xs
  | _ + 1, [] => []
  | n + 1, _ :: xs => dropS n xs

def isAllZeroRow : List Nat → Bool
  | [] => true
  | x :: xs => if Nat.beq x 0 then isAllZeroRow xs else false

def isAllZeroTri : List (List Nat) → Bool
  | [] => true
  | r :: rs => if isAllZeroRow r then isAllZeroTri rs else false

def repackV2Compact (q : Nat) (v2Up : List (List (List (List Nat)))) : List (List (List (List Nat))) :=
  let getV2U (z1 m1 z2 m2 : Nat) : Nat :=
    if Nat.blt z1 z2 || (Nat.beq z1 z2 && Nat.ble m1 m2) then
      listGetN (listGet [] (listGet [] (listGet [] v2Up z1) (z2 - z1)) m2) m1
    else
      listGetN (listGet [] (listGet [] (listGet [] v2Up z2) (z1 - z2)) m1) m2
  (List.range (min q MCAP + 1)).map fun m1 =>
    (List.range (min (q - m1) MCAP + 1)).map fun m2 =>
      let side := q - m1 - m2
      let tri := (List.range (side + 1)).map fun dz1 =>
        let z1 := m1 + dz1
        (List.range (side - dz1 + 1)).map fun dz2 =>
          getV2U z1 m1 (m2 + dz2) m2
      if Nat.beq m1 0 || Nat.beq m2 0 then
        if isAllZeroTri tri then [] else tri
      else tri

def compactE2 (v2 : List (List (List (List Nat)))) : List (List (List (List Nat))) :=
  v2.map fun rows => rows.map fun tri => if isAllZeroTri tri then [] else tri

def axpyK1GapS (dj2 : Nat) : List (List Nat) → List (Nat × Nat) → List Nat → List Nat
  | _, [], acc => acc
  | [], _, acc => acc
  | rows, (dk, w) :: rest, acc =>
    match dropS dk rows with
    | [] => acc
    | row :: rows' =>
      axpyK1GapS dj2 rows' rest (axpyNat w acc (dropS dj2 row))

def foldDel2Fast (dj1 : Nat) (e2_j1 : List (List (List Nat))) :
    List (Nat × List (Nat × Nat)) → List Nat → List Nat
  | [], acc => acc
  | (j2, sp) :: rest, acc =>
    let j2c := min j2 MCAP
    match listGet [] e2_j1 j2c with
    | [] => foldDel2Fast dj1 e2_j1 rest acc
    | tri => foldDel2Fast dj1 e2_j1 rest (axpyK1GapS (j2 - j2c) (dropS (dj1 + 1) tri) sp acc)

def foldCapI2Fast (dj1 : Nat) (e2_j1 : List (List (List Nat))) :
    List (Nat × Nat) → List Nat → List Nat
  | [], acc => acc
  | (j2, m20) :: rest, acc =>
    let j2c := min j2 MCAP
    match listGet [] e2_j1 j2c with
    | [] => foldCapI2Fast dj1 e2_j1 rest acc
    | tri => foldCapI2Fast dj1 e2_j1 rest (axpyNat m20 acc (dropS (j2 - j2c) (listGet [] tri dj1)))

def buildE1Mat (z1 z2 : Nat) (e1r : List (List (List Nat))) : List (List Nat) :=
  (List.range (z1 + 1)).map fun j1 =>
    let j1c := min j1 MCAP
    (List.range (z2 + 1)).map fun j2 =>
      listGetN (listGet [] (listGet [] e1r (j1 + j2)) j1c) (min j2 MCAP)

def computeS2BaseFast (z1 z2 : Nat) (e2r : List (List (List (List Nat)))) : List (List Nat) :=
  let m16_2 := listGet [] m16ExactLit z2
  (List.range (z1 + 1)).map fun j1 =>
    let j1c := min j1 MCAP
    let dj1 := j1 - j1c
    let e2_j1 := listGet [] e2r j1c
    let init := List.replicate (z1 - j1 + 1) 0
    (List.range (z2 + 1)).foldl (fun aII j2 =>
      let j2c := min j2 MCAP
      match listGet [] e2_j1 j2c with
      | [] => aII
      | tri =>
        let dj2 := j2 - j2c
        let m16j := dropS 1 (listGet [] m16_2 j2)
        axpyK1Dense dj2 m16j (dropS (dj1 + 1) tri) aII) init

def evalS2Fast (z1 m1Max : Nat) (ts1 : List Nat) (tI tII : List (List Nat)) : List Nat :=
  let k1_z1 := listGet [] k1MLit z1
  let cap_z1 := listGet [] capK1MLit z1
  let min_z1 := listGet [] minK1MLit z1
  (List.range (m1Max + 1)).map fun m1 =>
    if Nat.beq m1 0 && Nat.blt z1 zZeroLimit then 0
    else
      let sSame := dotNat (listGet [] k1_z1 m1) ts1
      let sI := dot2Nat (listGet [] cap_z1 m1) tI
      let sII := dot2Nat (listGet [] min_z1 m1) tII
      min PUNIT (cdiv (pRnd1 sSame + 15 * pRnd1 (sI + sII)) 16)

def runEvalCellFast (z1 z2 m2 m1Max : Nat) (baseII baseIIRnd : List (List Nat))
    (e1Mat : List (List Nat)) (e2r : List (List (List (List Nat)))) : List Nat :=
  let k1_2 := listGet [] (listGet [] k1MLit z2) m2
  let capI2 := listGet [] (listGet [] capIFlatLit z2) m2
  let del2 := listGet [] (listGet [] delCapGapLit z2) m2
  let ts1 := e1Mat.map fun row => pRnd1 (dotNat k1_2 row)
  let tI := (List.range (z1 + 1)).map fun j1 =>
    let j1c := min j1 MCAP
    let dj1 := j1 - j1c
    let e2_j1 := listGet [] e2r j1c
    let init := List.replicate (z1 - j1 + 1) 0
    (foldCapI2Fast dj1 e2_j1 capI2 init).map pRnd1
  let tII :=
    if del2.isEmpty then
      if Nat.beq m2 0 then
        (List.range (z1 + 1)).map fun j1 => List.replicate (z1 - j1 + 1) 0
      else baseIIRnd
    else
      (List.range (z1 + 1)).map fun j1 =>
        let j1c := min j1 MCAP
        let dj1 := j1 - j1c
        let e2_j1 := listGet [] e2r j1c
        let init := List.replicate (z1 - j1 + 1) 0
        let accD := foldDel2Fast dj1 e2_j1 del2 init
        let accII := if Nat.beq m2 0 then accD else subNatList (listGet [] baseII j1) accD
        accII.map pRnd1
  evalS2Fast z1 m1Max ts1 tI tII

def stepV1UpV2 (q : Nat) (esL : List (List (List Nat))) (e2L : List (List (List (List (List Nat))))) :
    List (List (List Nat)) :=
  let dEs := diagEsOf q esL
  let dE2 := diagE2Of q e2L
  (List.range (q + 1)).map fun z =>
    let esD := listGet [] dEs z
    let e2D := listGet [] dE2 z
    let wSz := listGet [] w1SameLit z
    let wV1z := listGet [] wV1DiffMLit z
    let p16z := listGetN pow16Tbl z
    (List.range (min z MCAP + 1)).map fun m1 =>
      let wSm1 := listGet [] wSz m1
      let wV1m1 := listGet [] wV1z m1
      (List.range (min z MCAP + 1 - m1)).map fun dm =>
        let m2 := m1 + dm
        if Nat.ble (m1 + m2) z then
          let sSame := cdiv (dotNat (listGet [] wSm1 dm) esD) p16z
          let sDiff := dot2Nat (listGet [] wV1m1 dm) e2D
          min PUNIT (cdiv (sSame + 15 * sDiff) (16 * PUNIT))
        else PUNIT

def stepV2SliceV2 (q : Nat) (e1L : List (List (List (List Nat))))
    (e2L : List (List (List (List (List Nat))))) (z1Lo len : Nat) :
    List (List (List (List Nat))) :=
  (List.range' z1Lo len).map fun z1 =>
    if Nat.beq z1 0 && Nat.blt 0 zZeroLimit then
      (List.range (q + 1)).map fun z2 =>
        List.replicate (min z2 MCAP + 1) [0]
    else
      (List.range (q - 2 * z1 + 1)).map fun dz =>
        let z2 := z1 + dz
        let rem := q - z1 - z2
        let e1Mat := buildE1Mat z1 z2 (listGet [] e1L rem)
        let e2r := listGet [] e2L rem
        let baseII := computeS2BaseFast z1 z2 e2r
        let baseIIRnd := baseII.map (·.map pRnd1)
        (List.range (min z2 MCAP + 1)).map fun m2 =>
          let m1Max := if Nat.beq z1 z2 then m2 else min z1 MCAP
          if Nat.beq m2 0 && Nat.blt z2 zZeroLimit then
            List.replicate (m1Max + 1) 0
          else
            runEvalCellFast z1 z2 m2 m1Max baseII baseIIRnd e1Mat e2r

/-! ### 1b. Primitive-Nat Fast Evaluators (Zero Typeclass / `2^256` Overhead in `decide +kernel`) -/

def minNat (a b : Nat) : Nat := if Nat.ble a b then a else b

def cdiv16F (x : Nat) : Nat := Nat.div (Nat.add x 15) 16

def pRnd1F (x : Nat) : Nat :=
  let q := Nat.div (Nat.add x pUnitM1Lit) pUnitLit
  if Nat.ble q pUnitLit then q else pUnitLit

def pRnd16F (x : Nat) : Nat :=
  let q := Nat.div (Nat.add x pUnit16M1Lit) pUnit16Lit
  if Nat.ble q pUnitLit then q else pUnitLit

def dotNatF (acc : Nat) : List Nat → List Nat → Nat
  | [], _ => acc
  | _, [] => acc
  | a :: as, b :: bs => dotNatF (Nat.add acc (Nat.mul a b)) as bs

def dot2NatF (acc : Nat) : List (List Nat) → List (List Nat) → Nat
  | [], _ => acc
  | _, [] => acc
  | r1 :: rs1, r2 :: rs2 => dot2NatF (dotNatF acc r1 r2) rs1 rs2

def axpyNatF (w : Nat) : List Nat → List Nat → List Nat
  | [], _ => []
  | a :: as, [] => a :: as
  | a :: as, e :: es => Nat.add a (Nat.mul w e) :: axpyNatF w as es

def subNatListF : List Nat → List Nat → List Nat
  | [], _ => []
  | a :: as, [] => a :: as
  | a :: as, b :: bs => Nat.sub a b :: subNatListF as bs

def stepRow16F : List Nat → List Nat → List Nat
  | a :: as, b :: bs => cdiv16F (Nat.add b (Nat.mul 15 a)) :: stepRow16F as bs
  | _, _ => []

def stepEsLayerF : List (List Nat) → List (List Nat)
  | r0 :: r1 :: rest => stepRow16F r0 r1 :: stepEsLayerF (r1 :: rest)
  | _ => []

def buildEsLayersF (cur : List (List Nat)) : Nat → List (List (List Nat))
  | 0 => [cur]
  | n + 1 => cur :: buildEsLayersF (stepEsLayerF cur) n

def stepMat16F : List (List Nat) → List (List Nat) → List (List Nat)
  | a :: as, b :: bs => stepRow16F a b :: stepMat16F as bs
  | _, _ => []

def stepE1LayerF : List (List (List Nat)) → List (List (List Nat))
  | m0 :: m1 :: rest => stepMat16F m0 m1 :: stepE1LayerF (m1 :: rest)
  | _ => []

def buildE1LayersF (cur : List (List (List Nat))) : Nat → List (List (List (List Nat)))
  | 0 => [cur]
  | n + 1 => cur :: buildE1LayersF (stepE1LayerF cur) n

def zipRow16F : List Nat → List Nat → List Nat
  | a :: a' :: as, b :: bs => cdiv16F (Nat.add (Nat.add b a') (Nat.mul 14 a)) :: zipRow16F (a' :: as) bs
  | _, _ => []

def stepTriF : List (List Nat) → List (List Nat)
  | r0 :: r1 :: rest => zipRow16F r0 r1 :: stepTriF (r1 :: rest)
  | _ => []

def stepE2LayerF (e2 : List (List (List (List Nat)))) : List (List (List (List Nat))) :=
  e2.map fun rows => rows.map stepTriF

def buildE2LayersF (cur : List (List (List (List Nat)))) : Nat → List (List (List (List (List Nat))))
  | 0 => [cur]
  | n + 1 => cur :: buildE2LayersF (stepE2LayerF cur) n

def axpyK1DenseF (dj2 : Nat) : List Nat → List (List Nat) → List Nat → List Nat
  | [], _, acc => acc
  | _, [], acc => acc
  | w :: ws, row :: rows, acc =>
    let acc' := if Nat.beq w 0 then acc else axpyNatF w acc (dropS dj2 row)
    axpyK1DenseF dj2 ws rows acc'

def axpyK1GapSF (dj2 : Nat) : List (List Nat) → List (Nat × Nat) → List Nat → List Nat
  | _, [], acc => acc
  | [], _, acc => acc
  | rows, (dk, w) :: rest, acc =>
    match dropS dk rows with
    | [] => acc
    | row :: rows' =>
      axpyK1GapSF dj2 rows' rest (axpyNatF w acc (dropS dj2 row))

def foldDel2FastF (dj1 : Nat) (e2_j1 : List (List (List Nat))) :
    List (Nat × List (Nat × Nat)) → List Nat → List Nat
  | [], acc => acc
  | (j2, sp) :: rest, acc =>
    let j2c := minNat j2 MCAP
    match listGet [] e2_j1 j2c with
    | [] => foldDel2FastF dj1 e2_j1 rest acc
    | tri => foldDel2FastF dj1 e2_j1 rest (axpyK1GapSF (Nat.sub j2 j2c) (dropS (Nat.add dj1 1) tri) sp acc)

def foldCapI2FastF (dj1 : Nat) (e2_j1 : List (List (List Nat))) :
    List (Nat × Nat) → List Nat → List Nat
  | [], acc => acc
  | (j2, m20) :: rest, acc =>
    let j2c := minNat j2 MCAP
    match listGet [] e2_j1 j2c with
    | [] => foldCapI2FastF dj1 e2_j1 rest acc
    | tri => foldCapI2FastF dj1 e2_j1 rest (axpyNatF m20 acc (dropS (Nat.sub j2 j2c) (listGet [] tri dj1)))

def computeS2BaseFastF (z1 z2 : Nat) (e2r : List (List (List (List Nat)))) : List (List Nat) :=
  let m16_2 := listGet [] m16ExactLit z2
  (List.range (Nat.add z1 1)).map fun j1 =>
    let j1c := minNat j1 MCAP
    let dj1 := Nat.sub j1 j1c
    let e2_j1 := listGet [] e2r j1c
    let init := List.replicate (Nat.add (Nat.sub z1 j1) 1) 0
    (List.range (Nat.add z2 1)).foldl (fun aII j2 =>
      let j2c := minNat j2 MCAP
      match listGet [] e2_j1 j2c with
      | [] => aII
      | tri =>
        let dj2 := Nat.sub j2 j2c
        let m16j := dropS 1 (listGet [] m16_2 j2)
        axpyK1DenseF dj2 m16j (dropS (Nat.add dj1 1) tri) aII) init

def evalS2FastF (z1 m1Max : Nat) (ts1 : List Nat) (tI tII : List (List Nat)) : List Nat :=
  let k1_z1 := listGet [] k1MLit z1
  let cap_z1 := listGet [] capK1MLit z1
  let min_z1 := listGet [] minK1MLit z1
  (List.range (Nat.add m1Max 1)).map fun m1 =>
    if Nat.beq m1 0 && Nat.blt z1 zZeroLimit then 0
    else
      let sSame := dotNatF 0 (listGet [] k1_z1 m1) ts1
      let sI := dot2NatF 0 (listGet [] cap_z1 m1) tI
      let sII := dot2NatF 0 (listGet [] min_z1 m1) tII
      let v := cdiv16F (Nat.add (pRnd1F sSame) (Nat.mul 15 (pRnd1F (Nat.add sI sII))))
      if Nat.ble v pUnitLit then v else pUnitLit

def runEvalCellFastF (z1 z2 m2 m1Max : Nat) (baseII baseIIRnd : List (List Nat))
    (e1Mat : List (List Nat)) (e2r : List (List (List (List Nat)))) : List Nat :=
  let k1_2 := listGet [] (listGet [] k1MLit z2) m2
  let capI2 := listGet [] (listGet [] capIFlatLit z2) m2
  let del2 := listGet [] (listGet [] delCapGapLit z2) m2
  let ts1 := e1Mat.map fun row => pRnd1F (dotNatF 0 k1_2 row)
  let tI := (List.range (Nat.add z1 1)).map fun j1 =>
    let j1c := minNat j1 MCAP
    let dj1 := Nat.sub j1 j1c
    let e2_j1 := listGet [] e2r j1c
    let init := List.replicate (Nat.add (Nat.sub z1 j1) 1) 0
    (foldCapI2FastF dj1 e2_j1 capI2 init).map pRnd1F
  let tII :=
    if del2.isEmpty then
      if Nat.beq m2 0 then
        (List.range (Nat.add z1 1)).map fun j1 => List.replicate (Nat.add (Nat.sub z1 j1) 1) 0
      else baseIIRnd
    else
      (List.range (Nat.add z1 1)).map fun j1 =>
        let j1c := minNat j1 MCAP
        let dj1 := Nat.sub j1 j1c
        let e2_j1 := listGet [] e2r j1c
        let init := List.replicate (Nat.add (Nat.sub z1 j1) 1) 0
        let accD := foldDel2FastF dj1 e2_j1 del2 init
        let accII := if Nat.beq m2 0 then accD else subNatListF (listGet [] baseII j1) accD
        accII.map pRnd1F
  evalS2FastF z1 m1Max ts1 tI tII

def stepVsFast (q : Nat) (esL : List (List (List Nat))) (e2L : List (List (List (List (List Nat))))) :
    List (List Nat) :=
  let dEs := diagEsOf q esL
  let dE2 := diagE2Of q e2L
  (List.range (Nat.add q 1)).map fun z =>
    let esD := listGet [] dEs z
    let e2D := listGet [] dE2 z
    let k2z := listGet [] k2MLit z
    let wDz := listGet [] wVsDiffMLit z
    (List.range (Nat.add (minNat z MCAP) 1)).map fun m =>
      let sSame := dotNatF 0 (listGet [] k2z m) esD
      let sDiff := dot2NatF 0 (listGet [] wDz m) e2D
      pRnd16F (Nat.add sSame (Nat.mul 15 sDiff))

def stepV1UpFast (q : Nat) (esL : List (List (List Nat))) (e2L : List (List (List (List (List Nat))))) :
    List (List (List Nat)) :=
  let dEs := diagEsOf q esL
  let dE2 := diagE2Of q e2L
  (List.range (Nat.add q 1)).map fun z =>
    let esD := listGet [] dEs z
    let e2D := listGet [] dE2 z
    let wSz := listGet [] w1SameLit z
    let wV1z := listGet [] wV1DiffMLit z
    let p16z := listGetN pow16Lit z
    let p16zm1 := Nat.sub p16z 1
    (List.range (Nat.add (minNat z MCAP) 1)).map fun m1 =>
      let wSm1 := listGet [] wSz m1
      let wV1m1 := listGet [] wV1z m1
      (List.range (Nat.sub (Nat.add (minNat z MCAP) 1) m1)).map fun dm =>
        let m2 := Nat.add m1 dm
        if Nat.ble (Nat.add m1 m2) z then
          let sSame := Nat.div (Nat.add (dotNatF 0 (listGet [] wSm1 dm) esD) p16zm1) p16z
          let sDiff := dot2NatF 0 (listGet [] wV1m1 dm) e2D
          pRnd16F (Nat.add sSame (Nat.mul 15 sDiff))
        else pUnitLit

def stepV2SliceFast (q : Nat) (e1L : List (List (List (List Nat))))
    (e2L : List (List (List (List (List Nat))))) (z1Lo len : Nat) :
    List (List (List (List Nat))) :=
  (List.range' z1Lo len).map fun z1 =>
    if Nat.beq z1 0 && Nat.blt 0 zZeroLimit then
      (List.range (Nat.add q 1)).map fun z2 =>
        List.replicate (Nat.add (minNat z2 MCAP) 1) [0]
    else
      (List.range (Nat.add (Nat.sub q (Nat.mul 2 z1)) 1)).map fun dz =>
        let z2 := Nat.add z1 dz
        let rem := Nat.sub (Nat.sub q z1) z2
        let e1Mat := buildE1Mat z1 z2 (listGet [] e1L rem)
        let e2r := listGet [] e2L rem
        let baseII := computeS2BaseFastF z1 z2 e2r
        let baseIIRnd := baseII.map (·.map pRnd1F)
        (List.range (Nat.add (minNat z2 MCAP) 1)).map fun m2 =>
          let m1Max := if Nat.beq z1 z2 then m2 else minNat z1 MCAP
          if Nat.beq m2 0 && Nat.blt z2 zZeroLimit then
            List.replicate (Nat.add m1Max 1) 0
          else
            runEvalCellFastF z1 z2 m2 m1Max baseII baseIIRnd e1Mat e2r

def stepCkptFastState (q : Nat) (st : PairStateFast) : PairCkpt :=
  let esL := buildEsLayersF st.vs q
  let e1L := buildE1LayersF st.v1 q
  let e2L := buildE2LayersF (compactE2 st.v2) q
  { vs := stepVsFast q esL e2L
    v1Up := stepV1UpFast q esL e2L
    v2Up := stepV2SliceFast q e1L e2L 0 (Nat.add (Nat.div q 2) 1) }

def stepCkptFast (q : Nat) (c : PairCkpt) : PairCkpt :=
  let esL := buildEsLayersF c.vs q
  let e1L := buildE1LayersF (symmV1 q c.v1Up) q
  let e2L := buildE2LayersF (repackV2Compact q c.v2Up) q
  { vs := stepVsFast q esL e2L
    v1Up := stepV1UpFast q esL e2L
    v2Up := stepV2SliceFast q e1L e2L 0 (Nat.add (Nat.div q 2) 1) }

def iterCkptFast (q : Nat) : Nat → PairCkpt → PairCkpt
  | 0, c => c
  | k + 1, c => iterCkptFast q k (stepCkptFast q c)

def iterCkptFastFromInit (q : Nat) (k : Nat) : PairCkpt :=
  iterCkptFast q k (stepCkptFastState q (initPairStateFast q))

def step0AndRootFast (q : Nat) (c : PairCkpt) : Nat :=
  let esL := buildEsLayersF c.vs q
  let e1L := buildE1LayersF (symmV1 q c.v1Up) q
  let e2L := buildE2LayersF (repackV2Compact q c.v2Up) q
  let dEs := diagEsOf q esL
  let dE2 := diagE2Of q e2L
  let b16q := listGet [] b16ExactLit q
  let m16q := listGet [] m16ExactLit q
  let sSame := (List.range (Nat.add q 1)).foldl (fun acc z =>
    let sS := dotNatF 0 (listGet [] k20DiagLit z) (listGet [] dEs z)
    let sD := dot2NatF 0 (listGet [] wVsDiff0DiagLit z) (listGet [] dE2 z)
    let vsVal := pRnd16F (Nat.add sS (Nat.mul 15 sD))
    Nat.add acc (Nat.mul (listGetN b16q z) vsVal)) 0
  let sDiff := (List.range (Nat.add (Nat.div q 2) 1)).foldl (fun acc1 z1 =>
    let m16z1 := listGet [] m16q z1
    (List.range (Nat.add (Nat.sub q (Nat.mul 2 z1)) 1)).foldl (fun acc2 dz =>
      let z2 := Nat.add z1 dz
      let rem := Nat.sub (Nat.sub q z1) z2
      let e1r := listGet [] e1L rem
      let e2r := listGet [] e2L rem
      let (ts1, tI, tII) := computeS2Opt0 z1 z2 e1r e2r
      let v2Val := evalS2Opt0 z1 ts1 tI tII
      let pm := listGetN m16z1 z2
      let mult := if Nat.beq z1 z2 then 1 else 2
      Nat.add acc2 (Nat.mul (Nat.mul mult pm) v2Val)) acc1) 0
  pRnd16F (Nat.add sSame (Nat.mul 15 sDiff))

def runPairFast (q : Nat) : Nat :=
  step0AndRootFast q (iterCkptFastFromInit q 9)

/-! ### 2. Elementary List & Arithmetic Lemmas -/

section Proofs

attribute [local irreducible]
  k1MLit k2MLit k10DiagLit k20DiagLit sqLocLit sqSMLit
  wVsDiff0DiagLit w1SameLit wVsDiffMLit capK1MLit minK1MLit deltaCapK1MLit
  capK10DiagLit minK10DiagLit m16ExactLit b16ExactLit pow16Lit
  pUnitLit pUnitM1Lit pUnit16Lit pUnit16M1Lit
  wV1DiffMLit delCapGapLit capIFlatLit

private theorem minNat_eq (a b : Nat) : minNat a b = min a b := by
  unfold minNat
  by_cases h : a ≤ b
  · rw [if_pos (Nat.ble_eq.mpr h), Nat.min_eq_left h]
  · rw [if_neg (by rw [Nat.ble_eq]; exact h), Nat.min_eq_right (by omega)]

private theorem cdiv16F_eq (x : Nat) : cdiv16F x = cdiv x 16 := by
  unfold cdiv16F cdiv
  have h : x + 16 - 1 = x + 15 := by omega
  rw [h]; rfl

private theorem pRnd1F_eq (x : Nat) : pRnd1F x = pRnd1 x := by
  unfold pRnd1F pRnd1 cdiv
  have h1 : Nat.add x pUnitM1Lit = x + PUNIT - 1 := by
    have hm := pUnitM1Lit_eq
    have hp := pUnit_pos_nat
    change x + pUnitM1Lit = x + PUNIT - 1
    omega
  rw [h1, pUnitLit_eq]
  change (if Nat.ble ((x + PUNIT - 1) / PUNIT) PUNIT = true then (x + PUNIT - 1) / PUNIT else PUNIT) =
    min PUNIT ((x + PUNIT - 1) / PUNIT)
  by_cases hle : (x + PUNIT - 1) / PUNIT ≤ PUNIT
  · rw [if_pos (Nat.ble_eq.mpr hle), Nat.min_eq_right hle]
  · rw [if_neg (by rw [Nat.ble_eq]; exact hle), Nat.min_eq_left (by omega)]

private theorem pRnd16F_eq (x : Nat) : pRnd16F x = min PUNIT (cdiv x (16 * PUNIT)) := by
  unfold pRnd16F cdiv
  have h1 : Nat.add x pUnit16M1Lit = x + 16 * PUNIT - 1 := by
    have hm := pUnit16M1Lit_eq
    have hp := pUnit_pos_nat
    change x + pUnit16M1Lit = x + 16 * PUNIT - 1
    omega
  rw [h1, pUnit16Lit_eq, pUnitLit_eq]
  change (if Nat.ble ((x + 16 * PUNIT - 1) / (16 * PUNIT)) PUNIT = true
    then (x + 16 * PUNIT - 1) / (16 * PUNIT) else PUNIT) =
    min PUNIT ((x + 16 * PUNIT - 1) / (16 * PUNIT))
  by_cases hle : (x + 16 * PUNIT - 1) / (16 * PUNIT) ≤ PUNIT
  · rw [if_pos (Nat.ble_eq.mpr hle), Nat.min_eq_right hle]
  · rw [if_neg (by rw [Nat.ble_eq]; exact hle), Nat.min_eq_left (by omega)]

private theorem dotNatF_eq (acc : Nat) (xs ys : List Nat) : dotNatF acc xs ys = acc + dotNat xs ys := by
  induction xs generalizing acc ys with
  | nil => simp [dotNatF, dotNat]
  | cons a as ih =>
    cases ys with
    | nil => simp [dotNatF, dotNat]
    | cons b bs =>
      simp only [dotNatF, dotNat, ih]
      change acc + a * b + dotNat as bs = acc + (a * b + dotNat as bs)
      omega

private theorem dotNatF_zero (xs ys : List Nat) : dotNatF 0 xs ys = dotNat xs ys := by
  rw [dotNatF_eq, Nat.zero_add]

private theorem dot2NatF_eq (acc : Nat) (xs ys : List (List Nat)) : dot2NatF acc xs ys = acc + dot2Nat xs ys := by
  induction xs generalizing acc ys with
  | nil => simp [dot2NatF, dot2Nat]
  | cons r1 rs1 ih =>
    cases ys with
    | nil => simp [dot2NatF, dot2Nat]
    | cons r2 rs2 =>
      simp only [dot2NatF, dot2Nat, ih, dotNatF_eq]
      omega

private theorem dot2NatF_zero (xs ys : List (List Nat)) : dot2NatF 0 xs ys = dot2Nat xs ys := by
  rw [dot2NatF_eq, Nat.zero_add]

private theorem axpyNatF_eq (w : Nat) (acc row : List Nat) : axpyNatF w acc row = axpyNat w acc row := by
  induction acc generalizing row with
  | nil => rfl
  | cons a as ih =>
    cases row with
    | nil => rfl
    | cons e es => simp only [axpyNatF, axpyNat, ih es]; rfl

private theorem subNatListF_eq (xs ys : List Nat) : subNatListF xs ys = subNatList xs ys := by
  induction xs generalizing ys with
  | nil => rfl
  | cons a as ih =>
    cases ys with
    | nil => rfl
    | cons b bs => simp only [subNatListF, subNatList, ih bs]; rfl

private theorem stepRow16F_eq (a b : List Nat) : stepRow16F a b = stepRow16 a b := by
  induction a generalizing b with
  | nil => rfl
  | cons x xs ih =>
    cases b with
    | nil => rfl
    | cons y ys => simp only [stepRow16F, stepRow16, cdiv16F_eq, ih ys]; rfl

private theorem stepEsLayerF_eq (es : List (List Nat)) : stepEsLayerF es = stepEsLayer es := by
  induction es with
  | nil => rfl
  | cons r0 rest ih =>
    cases rest with
    | nil => rfl
    | cons r1 rs => simp only [stepEsLayerF, stepEsLayer, stepRow16F_eq, ih]

theorem buildEsLayersF_eq (cur : List (List Nat)) (n : Nat) : buildEsLayersF cur n = buildEsLayers cur n := by
  induction n generalizing cur with
  | zero => rfl
  | succ n ih => simp only [buildEsLayersF, buildEsLayers, stepEsLayerF_eq, ih]

private theorem stepMat16F_eq (a b : List (List Nat)) : stepMat16F a b = stepMat16 a b := by
  induction a generalizing b with
  | nil => rfl
  | cons x xs ih =>
    cases b with
    | nil => rfl
    | cons y ys => simp only [stepMat16F, stepMat16, stepRow16F_eq, ih ys]

private theorem stepE1LayerF_eq (e1 : List (List (List Nat))) : stepE1LayerF e1 = stepE1Layer e1 := by
  induction e1 with
  | nil => rfl
  | cons m0 rest ih =>
    cases rest with
    | nil => rfl
    | cons m1 ms => simp only [stepE1LayerF, stepE1Layer, stepMat16F_eq, ih]

theorem buildE1LayersF_eq (cur : List (List (List Nat))) (n : Nat) : buildE1LayersF cur n = buildE1Layers cur n := by
  induction n generalizing cur with
  | zero => rfl
  | succ n ih => simp only [buildE1LayersF, buildE1Layers, stepE1LayerF_eq, ih]

private theorem zipRow16F_eq (a b : List Nat) : zipRow16F a b = zipRow16 a b := by
  induction a generalizing b with
  | nil => rfl
  | cons x rest ih =>
    cases rest with
    | nil => rfl
    | cons x' xs =>
      cases b with
      | nil => rfl
      | cons y ys => simp only [zipRow16F, zipRow16, cdiv16F_eq, ih ys]; rfl

private theorem stepTriF_eq (t : List (List Nat)) : stepTriF t = stepTri t := by
  induction t with
  | nil => rfl
  | cons r0 rest ih =>
    cases rest with
    | nil => rfl
    | cons r1 rs => simp only [stepTriF, stepTri, zipRow16F_eq, ih]

private theorem stepE2LayerF_eq (e2 : List (List (List (List Nat)))) : stepE2LayerF e2 = stepE2Layer e2 := by
  unfold stepE2LayerF stepE2Layer
  apply List.map_congr_left; intro rows _
  apply List.map_congr_left; intro tri _
  exact stepTriF_eq tri

theorem buildE2LayersF_eq (cur : List (List (List (List Nat)))) (n : Nat) :
    buildE2LayersF cur n = buildE2Layers cur n := by
  induction n generalizing cur with
  | zero => rfl
  | succ n ih => simp only [buildE2LayersF, buildE2Layers, stepE2LayerF_eq, ih]

private theorem dropS_eq_drop {α : Type} (n : Nat) (xs : List α) : dropS n xs = xs.drop n := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih => cases xs with | nil => rfl | cons _ xs => exact ih xs

private theorem listGet_append_left {α : Type} (d : α) (xs ys : List α) {i : Nat} (hi : i < xs.length) :
    listGet d (xs ++ ys) i = listGet d xs i := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons _ as ih => cases i with | zero => rfl | succ i' => exact ih (Nat.lt_of_succ_lt_succ hi)

private theorem listGet_append_right {α : Type} (d : α) (xs ys : List α) {i : Nat} (hi : xs.length ≤ i) :
    listGet d (xs ++ ys) i = listGet d ys (i - xs.length) := by
  induction xs generalizing i with
  | nil => simp
  | cons _ as ih =>
    cases i with
    | zero => simp at hi
    | succ i' =>
      simp only [List.cons_append, listGet, List.length_cons, Nat.succ_sub_succ_eq_sub]
      exact ih (by simpa using hi)

private theorem listGet_map_range {α : Type} (d : α) (n : Nat) (f : Nat → α) {i : Nat} (hi : i < n) :
    listGet d ((List.range n).map f) i = f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil]
    by_cases h : i < n
    · rw [listGet_append_left d _ _ (by simp [h])]; exact ih h
    · have heq : i = n := by omega
      subst heq
      rw [listGet_append_right d _ _ (by simp)]
      simp [listGet]

private theorem listGetN_map_range (n : Nat) (f : Nat → Nat) {i : Nat} (hi : i < n) :
    listGetN ((List.range n).map f) i = f i := by
  have h : ∀ (l : List Nat) (k : Nat), listGetN l k = listGet 0 l k := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons _ as ih => intro k; cases k with | zero => rfl | succ k' => exact ih k'
  rw [h, listGet_map_range 0 n f hi]

private theorem listGet_map {α β : Type} (d1 : α) (d2 : β) (f : α → β) (l : List α) {i : Nat}
    (hi : i < l.length) : listGet d2 (l.map f) i = f (listGet d1 l i) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a as ih => cases i with | zero => rfl | succ i' => exact ih (Nat.lt_of_succ_lt_succ hi)

private theorem listGetN_map (f : Nat → Nat) (l : List Nat) {i : Nat} (hi : i < l.length) :
    listGetN (l.map f) i = f (listGetN l i) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a as ih => cases i with | zero => rfl | succ i' => exact ih (Nat.lt_of_succ_lt_succ hi)

private theorem listGet_oob {α : Type} (d : α) (l : List α) {i : Nat} (hi : l.length ≤ i) :
    listGet d l i = d := by
  induction l generalizing i with
  | nil => rfl
  | cons _ as ih =>
    cases i with
    | zero => simp at hi
    | succ i' => exact ih (by simpa using hi)

private theorem listGetN_oob (l : List Nat) {i : Nat} (hi : l.length ≤ i) :
    listGetN l i = 0 := by
  induction l generalizing i with
  | nil => rfl
  | cons _ as ih =>
    cases i with
    | zero => simp at hi
    | succ i' => exact ih (by simpa using hi)

private theorem listGet_drop {α : Type} (d : α) (n u : Nat) (xs : List α) :
    listGet d (xs.drop n) u = listGet d xs (n + u) := by
  induction n generalizing xs with
  | zero => simp
  | succ n ih => cases xs with
    | nil => simp [listGet]
    | cons _ as =>
      simp only [List.drop_succ_cons, ih as]
      rw [show n + 1 + u = (n + u) + 1 by omega]; rfl

private theorem listGetN_drop (n u : Nat) (xs : List Nat) :
    listGetN (xs.drop n) u = listGetN xs (n + u) := by
  induction n generalizing xs with
  | zero => simp
  | succ n ih => cases xs with
    | nil => simp [listGetN]
    | cons _ as =>
      simp only [List.drop_succ_cons, ih as]
      rw [show n + 1 + u = (n + u) + 1 by omega]; rfl

private theorem listGetN_replicate (n v i : Nat) (hi : i < n) :
    listGetN (List.replicate n v) i = v := by
  induction n generalizing i with
  | zero => omega
  | succ n ih => cases i with | zero => rfl | succ i' => exact ih i' (Nat.lt_of_succ_lt_succ hi)

private theorem list_eq_of_listGetN {a b : List Nat} (hlen : a.length = b.length)
    (h : ∀ i < a.length, listGetN a i = listGetN b i) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x xs ih =>
    cases b with
    | nil => simp at hlen
    | cons y ys =>
      have h0 : x = y := h 0 (by simp)
      subst h0
      congr 1
      exact ih (by simpa using hlen) (fun i hi => h (i + 1) (Nat.succ_lt_succ hi))

private theorem list_all_zero_getN {xs : List Nat} (h : xs.all (· == 0) = true) (i : Nat) :
    listGetN xs i = 0 := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    cases i with
    | zero => exact h.1
    | succ i' => exact ih h.2 i'

private theorem list2_all_zero_getN {xss : List (List Nat)} (h : xss.all (fun r => r.all (· == 0)) = true)
    (i j : Nat) : listGetN (listGet [] xss i) j = 0 := by
  induction xss generalizing i with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    cases i with
    | zero => exact list_all_zero_getN h.1 j
    | succ i' => exact ih h.2 i'

private theorem foldl_add_range (n : Nat) (f : Nat → Nat) :
    ∀ init, (List.range n).foldl (fun acc i => acc + f i) init = init + ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => intro init; simp
  | succ n ih =>
    intro init
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, Finset.sum_range_succ]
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

private theorem dotNat_eq_of_zero_left (xs ys : List Nat) (hz : ∀ i, listGetN xs i = 0) :
    dotNat xs ys = 0 := by
  induction xs generalizing ys with
  | nil => simp [dotNat]
  | cons a as ih =>
    cases ys with
    | nil => simp [dotNat]
    | cons b bs =>
      have ha : a = 0 := hz 0
      rw [dotNat, ha, Nat.zero_mul, Nat.zero_add]
      exact ih bs (fun i => hz (i + 1))

private theorem dotNat_eq_of_zero_right (xs ys : List Nat) (hz : ∀ i, listGetN ys i = 0) :
    dotNat xs ys = 0 := by
  induction xs generalizing ys with
  | nil => simp [dotNat]
  | cons a as ih =>
    cases ys with
    | nil => simp [dotNat]
    | cons b bs =>
      have hb : b = 0 := hz 0
      rw [dotNat, hb, Nat.mul_zero, Nat.zero_add]
      exact ih bs (fun i => hz (i + 1))

private theorem dot2Nat_eq_of_zero_left (xs ys : List (List Nat))
    (hz : ∀ i j, listGetN (listGet [] xs i) j = 0) : dot2Nat xs ys = 0 := by
  induction xs generalizing ys with
  | nil => simp [dot2Nat]
  | cons r rs ih =>
    cases ys with
    | nil => simp [dot2Nat]
    | cons s ss =>
      rw [dot2Nat, dotNat_eq_of_zero_left r s (hz 0), Nat.zero_add]
      exact ih ss (fun i j => hz (i + 1) j)

private theorem dot2Nat_eq_of_zero_right (xs ys : List (List Nat))
    (hz : ∀ i j, listGetN (listGet [] ys i) j = 0) : dot2Nat xs ys = 0 := by
  induction xs generalizing ys with
  | nil => simp [dot2Nat]
  | cons r rs ih =>
    cases ys with
    | nil => simp [dot2Nat]
    | cons s ss =>
      rw [dot2Nat, dotNat_eq_of_zero_right r s (hz 0), Nat.zero_add]
      exact ih ss (fun i j => hz (i + 1) j)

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
  | cons a as ih =>
    cases row with
    | nil => rfl
    | cons e es => simp [axpyNat, ih es]

private theorem listGetN_axpyNat (w : Nat) (acc row : List Nat) {k : Nat} (hk : k < acc.length) :
    listGetN (axpyNat w acc row) k = listGetN acc k + w * listGetN row k := by
  induction acc generalizing row k with
  | nil => simp at hk
  | cons a as ih =>
    cases row with
    | nil => simp [axpyNat, listGetN]
    | cons e es =>
      cases k with
      | zero => rfl
      | succ k' => exact ih es (Nat.lt_of_succ_lt_succ hk)

private theorem axpyNat_zero_row (w : Nat) (acc row : List Nat) (hz : ∀ j, listGetN row j = 0) :
    axpyNat w acc row = acc := by
  apply list_eq_of_listGetN (axpyNat_length w acc row)
  intro i hi
  rw [axpyNat_length] at hi
  rw [listGetN_axpyNat w acc row hi, hz i, Nat.mul_zero, Nat.add_zero]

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
    | cons b bs =>
      cases k with
      | zero => rfl
      | succ k' => exact ih bs (Nat.lt_of_succ_lt_succ ha) (Nat.lt_of_succ_lt_succ hb)

private theorem subNatList_zero_right (as bs : List Nat) (hz : ∀ i, listGetN bs i = 0) :
    subNatList as bs = as := by
  induction as generalizing bs with
  | nil => rfl
  | cons a as ih =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      have hb : b = 0 := hz 0
      simp only [subNatList, hb, Nat.sub_zero]
      congr 1; exact ih bs (fun i => hz (i + 1))

private theorem pRnd1_zero : pRnd1 0 = 0 := by
  unfold pRnd1 cdiv
  have h1 : (0 + PUNIT - 1) / PUNIT = 0 := Nat.div_eq_of_lt (by have := pUnit_pos_nat; omega)
  rw [h1]; exact Nat.min_eq_right (Nat.zero_le _)

private theorem cdiv_zero_16 : cdiv 0 16 = 0 := by decide

attribute [local irreducible] pRnd1 b16ExactTbl m16ExactTbl

/-! ### 3. Zero-Triangle Compaction Soundness (`TriCompat` / `E2LayersCompat`) -/

private theorem isAllZeroRow_spec (r : List Nat) (h : isAllZeroRow r = true) (j : Nat) :
    listGetN r j = 0 := by
  induction r generalizing j with
  | nil => rfl
  | cons x xs ih =>
    simp only [isAllZeroRow] at h
    split at h
    · rename_i hx
      have hx0 : x = 0 := by simpa using hx
      cases j with
      | zero => exact hx0
      | succ j' => exact ih h j'
    · contradiction

private theorem isAllZeroTri_spec (tri : List (List Nat)) (h : isAllZeroTri tri = true) (i j : Nat) :
    listGetN (listGet [] tri i) j = 0 := by
  induction tri generalizing i with
  | nil => rfl
  | cons r rs ih =>
    simp only [isAllZeroTri] at h
    split at h
    · rename_i hr
      cases i with
      | zero => exact isAllZeroRow_spec r hr j
      | succ i' => exact ih h i'
    · contradiction

def TriCompat (t1 t2 : List (List Nat)) : Prop :=
  t1 = t2 ∨ (t1 = [] ∧ ∀ i j, listGetN (listGet [] t2 i) j = 0)

def E2Compat (e1 e2 : List (List (List (List Nat)))) : Prop :=
  e1.length = e2.length ∧
  ∀ m1, (listGet [] e1 m1).length = (listGet [] e2 m1).length ∧
    ∀ m2, TriCompat (listGet [] (listGet [] e1 m1) m2) (listGet [] (listGet [] e2 m1) m2)

def E2LayersCompat (l1 l2 : List (List (List (List (List Nat))))) : Prop :=
  l1.length = l2.length ∧
  ∀ rem, E2Compat (listGet [] l1 rem) (listGet [] l2 rem)

private theorem triCompat_get {t1 t2 : List (List Nat)} (h : TriCompat t1 t2) (i j : Nat) :
    listGetN (listGet [] t1 i) j = listGetN (listGet [] t2 i) j := by
  rcases h with rfl | ⟨rfl, hz⟩
  · rfl
  · simp [listGet, listGetN, hz i j]

private theorem zipRow16_zero (r0 r1 : List Nat)
    (h0 : ∀ j, listGetN r0 j = 0) (h1 : ∀ j, listGetN r1 j = 0) (j : Nat) :
    listGetN (zipRow16 r0 r1) j = 0 := by
  induction r0 generalizing r1 j with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons a' as =>
      cases r1 with
      | nil => rfl
      | cons b bs =>
        cases j with
        | zero =>
          have ha : a = 0 := h0 0
          have ha' : a' = 0 := h0 1
          have hb : b = 0 := h1 0
          simp [zipRow16, listGetN, ha, ha', hb, cdiv_zero_16]
        | succ j' =>
          exact ih bs (fun k => h0 (k + 1)) (fun k => h1 (k + 1)) j'

private theorem stepTri_zero (t : List (List Nat))
    (h : ∀ i j, listGetN (listGet [] t i) j = 0) (i j : Nat) :
    listGetN (listGet [] (stepTri t) i) j = 0 := by
  induction t generalizing i with
  | nil => rfl
  | cons r0 rest ih =>
    cases rest with
    | nil => rfl
    | cons r1 rs =>
      cases i with
      | zero => exact zipRow16_zero r0 r1 (h 0) (h 1) j
      | succ i' => exact ih (fun a b => h (a + 1) b) i'

private theorem triCompat_stepTri {t1 t2 : List (List Nat)} (h : TriCompat t1 t2) :
    TriCompat (stepTri t1) (stepTri t2) := by
  rcases h with rfl | ⟨rfl, hz⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨rfl, stepTri_zero t2 hz⟩

private theorem e2Compat_stepE2Layer {e1 e2 : List (List (List (List Nat)))} (h : E2Compat e1 e2) :
    E2Compat (stepE2Layer e1) (stepE2Layer e2) := by
  rcases h with ⟨hlen, hm⟩
  refine ⟨by simp [stepE2Layer, hlen], fun m1 => ?_⟩
  by_cases hm1 : m1 < e1.length
  · have hm1' : m1 < e2.length := hlen ▸ hm1
    have hrow := hm m1
    rw [stepE2Layer, stepE2Layer, listGet_map [] [] _ e1 hm1, listGet_map [] [] _ e2 hm1']
    refine ⟨by simp [hrow.1], fun m2 => ?_⟩
    by_cases hm2 : m2 < (listGet [] e1 m1).length
    · have hm2' : m2 < (listGet [] e2 m1).length := hrow.1 ▸ hm2
      rw [listGet_map [] [] stepTri _ hm2, listGet_map [] [] stepTri _ hm2']
      exact triCompat_stepTri (hrow.2 m2)
    · have hm2' : ¬ m2 < (listGet [] e2 m1).length := hrow.1 ▸ hm2
      rw [listGet_oob [] _ (by simp; omega), listGet_oob [] _ (by simp; omega)]
      exact Or.inl rfl
  · have hm1' : ¬ m1 < e2.length := hlen ▸ hm1
    rw [listGet_oob [] _ (by simp [stepE2Layer]; omega),
        listGet_oob [] _ (by simp [stepE2Layer]; omega)]
    exact ⟨rfl, fun _ => Or.inl rfl⟩

theorem buildE2Layers_compat {e1 e2 : List (List (List (List Nat)))}
    (h : E2Compat e1 e2) (n : Nat) :
    E2LayersCompat (buildE2Layers e1 n) (buildE2Layers e2 n) := by
  induction n generalizing e1 e2 with
  | zero =>
    refine ⟨rfl, fun rem => ?_⟩
    cases rem with
    | zero => exact h
    | succ _ => exact ⟨rfl, fun _ => ⟨rfl, fun _ => Or.inl rfl⟩⟩
  | succ n ih =>
    have ih' := ih (e2Compat_stepE2Layer h)
    refine ⟨by simp [buildE2Layers, ih'.1], fun rem => ?_⟩
    cases rem with
    | zero => exact h
    | succ r => exact ih'.2 r

private theorem blt_cond_iff (z1 m1 z2 m2 : Nat) :
    (Nat.blt z1 z2 || (Nat.beq z1 z2 && Nat.ble m1 m2)) = true ↔
      (z1 < z2 ∨ (z1 = z2 ∧ m1 ≤ m2)) := by
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, Nat.ble_eq]

theorem repackV2Compact_compat (q : Nat) (v2Up : List (List (List (List Nat)))) :
    E2Compat (repackV2Compact q v2Up) (repackV2 q v2Up) := by
  unfold repackV2Compact repackV2
  refine ⟨by simp, fun m1 => ?_⟩
  by_cases hm1 : m1 < min q MCAP + 1
  · rw [listGet_map_range [] _ _ hm1, listGet_map_range [] _ _ hm1]
    refine ⟨by simp, fun m2 => ?_⟩
    by_cases hm2 : m2 < min (q - m1) MCAP + 1
    · rw [listGet_map_range [] _ _ hm2, listGet_map_range [] _ _ hm2]
      have htri :
          ((List.range (q - m1 - m2 + 1)).map fun dz1 =>
            (List.range (q - m1 - m2 - dz1 + 1)).map fun dz2 =>
              if (Nat.blt (m1 + dz1) (m2 + dz2) || (Nat.beq (m1 + dz1) (m2 + dz2) && Nat.ble m1 m2)) = true then
                listGetN (listGet [] (listGet [] (listGet [] v2Up (m1 + dz1)) (m2 + dz2 - (m1 + dz1))) m2) m1
              else
                listGetN (listGet [] (listGet [] (listGet [] v2Up (m2 + dz2)) (m1 + dz1 - (m2 + dz2))) m1) m2) =
          ((List.range (q - m1 - m2 + 1)).map fun dz1 =>
            (List.range (q - m1 - m2 - dz1 + 1)).map fun dz2 =>
              if m1 + dz1 < m2 + dz2 ∨ m1 + dz1 = m2 + dz2 ∧ m1 ≤ m2 then
                listGetN (listGet [] (listGet [] (listGet [] v2Up (m1 + dz1)) (m2 + dz2 - (m1 + dz1))) m2) m1
              else
                listGetN (listGet [] (listGet [] (listGet [] v2Up (m2 + dz2)) (m1 + dz1 - (m2 + dz2))) m1) m2) := by
        apply List.map_congr_left; intro dz1 _
        apply List.map_congr_left; intro dz2 _
        by_cases hcond : m1 + dz1 < m2 + dz2 ∨ m1 + dz1 = m2 + dz2 ∧ m1 ≤ m2
        · have hb := (blt_cond_iff (m1 + dz1) m1 (m2 + dz2) m2).mpr hcond
          simp only [hb, hcond, ↓reduceIte]
        · have hb : (Nat.blt (m1 + dz1) (m2 + dz2) || (Nat.beq (m1 + dz1) (m2 + dz2) && Nat.ble m1 m2)) = false := by
            cases hc : (Nat.blt (m1 + dz1) (m2 + dz2) || (Nat.beq (m1 + dz1) (m2 + dz2) && Nat.ble m1 m2))
            · rfl
            · exact absurd ((blt_cond_iff _ _ _ _).mp hc) hcond
          simp only [hb, hcond, ↓reduceIte, Bool.false_eq_true]
      dsimp only
      rw [htri]
      split
      · split
        · rename_i hzero
          exact Or.inr ⟨rfl, isAllZeroTri_spec _ hzero⟩
        · exact Or.inl rfl
      · exact Or.inl rfl
    · rw [listGet_oob [] _ (by simp; omega), listGet_oob [] _ (by simp; omega)]
      exact Or.inl rfl
  · rw [listGet_oob [] _ (by simp; omega), listGet_oob [] _ (by simp; omega)]
    exact ⟨rfl, fun _ => Or.inl rfl⟩

theorem compactE2_compat (v2 : List (List (List (List Nat)))) :
    E2Compat (compactE2 v2) v2 := by
  unfold compactE2
  refine ⟨by simp, fun m1 => ?_⟩
  by_cases hm1 : m1 < v2.length
  · rw [listGet_map [] [] _ v2 hm1]
    refine ⟨by simp, fun m2 => ?_⟩
    by_cases hm2 : m2 < (listGet [] v2 m1).length
    · rw [listGet_map [] [] _ _ hm2]
      split
      · rename_i hz
        exact Or.inr ⟨rfl, isAllZeroTri_spec _ hz⟩
      · exact Or.inl rfl
    · rw [listGet_oob [] _ (by simp; omega), listGet_oob [] _ (by omega)]
      exact Or.inl rfl
  · rw [listGet_oob [] _ (by simp; omega), listGet_oob [] _ (by omega)]
    exact ⟨rfl, fun _ => Or.inl rfl⟩

/-! ### 4. Equivalence of `stepVsOpt` & `stepV1UpFast` -/

theorem diagE2Of_compat {q : Nat} {e2LC e2L : List (List (List (List (List Nat))))}
    (h : E2LayersCompat e2LC e2L) : diagE2Of q e2LC = diagE2Of q e2L := by
  unfold diagE2Of
  apply List.map_congr_left; intro z _
  apply List.map_congr_left; intro a _
  apply List.map_congr_left; intro b _
  exact triCompat_get ((h.2 (q - z)).2 (min a MCAP) |>.2 (min b MCAP)) (a - min a MCAP) (b - min b MCAP)

theorem stepVsOpt_compat {q : Nat} {esL : List (List (List Nat))}
    {e2LC e2L : List (List (List (List (List Nat))))}
    (h : E2LayersCompat e2LC e2L) :
    stepVsOpt q esL e2LC = stepVsOpt q esL e2L := by
  unfold stepVsOpt
  rw [diagE2Of_compat h]

private theorem stepV1UpV2_eq {q : Nat} (hq : q ≤ Q_PAIR) {esL : List (List (List Nat))}
    {e2LC e2L : List (List (List (List (List Nat))))}
    (h : E2LayersCompat e2LC e2L) :
    stepV1UpV2 q esL e2LC = stepV1UpOpt q esL e2L := by
  unfold stepV1UpV2 stepV1UpOpt
  rw [diagE2Of_compat h]
  apply List.map_congr_left; intro z hz
  have hz' : z ≤ q := Nat.lt_succ_iff.mp (List.mem_range.mp hz)
  have hzQ : z ≤ Q_PAIR := le_trans hz' hq
  rw [wV1DiffMLit_eq hzQ]
  have he2D_len : (listGet [] (diagE2Of q e2L) z).length = z + 1 := by
    unfold diagE2Of
    rw [listGet_map_range [] _ _ (Nat.lt_succ_of_le hz')]
    simp
  have he2D_rlen : ∀ a < z + 1, (listGet [] (listGet [] (diagE2Of q e2L) z) a).length = z - a + 1 := by
    intro a ha
    unfold diagE2Of
    rw [listGet_map_range [] _ _ (Nat.lt_succ_of_le hz'), listGet_map_range [] _ _ ha]
    simp
  apply List.map_congr_left; intro m1 hm1
  have hm1' : m1 < min z MCAP + 1 := List.mem_range.mp hm1
  apply List.map_congr_left; intro dm hdm
  have hdm' : dm < min z MCAP + 1 - m1 := List.mem_range.mp hdm
  dsimp only
  by_cases hle : m1 + (m1 + dm) ≤ z
  · have hble : Nat.ble (m1 + (m1 + dm)) z = true := Nat.ble_eq.mpr hle
    simp only [hble, hle, ↓reduceIte]
    have hmat : listGet [] (listGet [] (buildWV1Diff_z z) m1) dm =
        (List.range (z + 1)).map fun a =>
          (List.range (z - a + 1)).map fun b =>
            pRnd1 (listGetN (listGet [] (listGet [] (listGet [] sqSMLit z) m1) a) b *
              listGetN (listGet [] (listGet [] (listGet [] sqSMLit z) (m1 + dm)) b) a) := by
      unfold buildWV1Diff_z
      rw [listGet_map_range [] _ _ hm1', listGet_map_range [] _ _ hdm']
      simp [hle]
    rw [hmat]
    have hsDiff :
        dot2Nat ((List.range (z + 1)).map fun a =>
          (List.range (z - a + 1)).map fun b =>
            pRnd1 (listGetN (listGet [] (listGet [] (listGet [] sqSMLit z) m1) a) b *
              listGetN (listGet [] (listGet [] (listGet [] sqSMLit z) (m1 + dm)) b) a))
          (listGet [] (diagE2Of q e2L) z) =
        (List.range (z + 1)).foldl (fun acc1 a =>
          (List.range (z - a + 1)).foldl (fun acc2 b =>
            acc2 + pRnd1 (listGetN (listGet [] (listGet [] (listGet [] sqSMLit z) m1) a) b *
              listGetN (listGet [] (listGet [] (listGet [] sqSMLit z) (m1 + dm)) b) a) *
              listGetN (listGet [] (listGet [] (diagE2Of q e2L) z) a) b) acc1) 0 := by
      rw [dot2Nat_eq_sum _ _ (z + 1) (fun a => z - a + 1)
            (by simp) he2D_len
            (fun a ha => by rw [listGet_map_range [] _ _ ha]; simp)
            he2D_rlen]
      have houter : (List.range (z + 1)).foldl (fun acc1 a =>
          (List.range (z - a + 1)).foldl (fun acc2 b =>
            acc2 + pRnd1 (listGetN (listGet [] (listGet [] (listGet [] sqSMLit z) m1) a) b *
              listGetN (listGet [] (listGet [] (listGet [] sqSMLit z) (m1 + dm)) b) a) *
              listGetN (listGet [] (listGet [] (diagE2Of q e2L) z) a) b) acc1) 0 =
          ∑ a ∈ Finset.range (z + 1), ∑ b ∈ Finset.range (z - a + 1),
            pRnd1 (listGetN (listGet [] (listGet [] (listGet [] sqSMLit z) m1) a) b *
              listGetN (listGet [] (listGet [] (listGet [] sqSMLit z) (m1 + dm)) b) a) *
            listGetN (listGet [] (listGet [] (diagE2Of q e2L) z) a) b := by
        have hstep : ∀ (a acc1 : Nat),
            (List.range (z - a + 1)).foldl (fun acc2 b =>
              acc2 + pRnd1 (listGetN (listGet [] (listGet [] (listGet [] sqSMLit z) m1) a) b *
                listGetN (listGet [] (listGet [] (listGet [] sqSMLit z) (m1 + dm)) b) a) *
                listGetN (listGet [] (listGet [] (diagE2Of q e2L) z) a) b) acc1 =
            acc1 + ∑ b ∈ Finset.range (z - a + 1),
              pRnd1 (listGetN (listGet [] (listGet [] (listGet [] sqSMLit z) m1) a) b *
                listGetN (listGet [] (listGet [] (listGet [] sqSMLit z) (m1 + dm)) b) a) *
              listGetN (listGet [] (listGet [] (diagE2Of q e2L) z) a) b :=
          fun a acc1 => foldl_add_range (z - a + 1) _ acc1
        simp_rw [hstep]
        rw [foldl_add_range]; omega
      rw [houter]
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha' : a < z + 1 := Finset.mem_range.mp ha
      refine Finset.sum_congr rfl fun b hb => ?_
      have hb' : b < z - a + 1 := Finset.mem_range.mp hb
      rw [listGet_map_range [] _ _ ha', listGetN_map_range _ _ hb']
    rw [hsDiff]
  · have hble : Nat.ble (m1 + (m1 + dm)) z = false := by
      cases hc : Nat.ble (m1 + (m1 + dm)) z
      · rfl
      · exact absurd (Nat.ble_eq.mp hc) hle
    simp only [hble, hle, ↓reduceIte, Bool.false_eq_true]

/-! ### 5. Equivalence of `stepV2SliceFast` -/

private theorem axpyK1Dense_zero_tri (dj2 : Nat) (ws : List Nat) (rows : List (List Nat)) (acc : List Nat)
    (hz : ∀ i j, listGetN (listGet [] rows i) j = 0) :
    axpyK1Dense dj2 ws rows acc = acc := by
  induction ws generalizing rows acc with
  | nil => simp [axpyK1Dense]
  | cons w ws ih =>
    cases rows with
    | nil => simp [axpyK1Dense]
    | cons r rs =>
      simp only [axpyK1Dense]
      have hacc : (if w = 0 then acc else axpyNat w acc (r.drop dj2)) = acc := by
        split
        · rfl
        · exact axpyNat_zero_row w acc (r.drop dj2) (fun j => by rw [listGetN_drop]; exact hz 0 (dj2 + j))
      rw [hacc]
      exact ih rs acc (fun i j => hz (i + 1) j)

private theorem computeS2BaseFast_eq (z1 z2 : Nat) {e2rC e2r : List (List (List (List Nat)))}
    (h : E2Compat e2rC e2r) :
    computeS2BaseFast z1 z2 e2rC = computeS2BaseM16 z1 z2 e2r := by
  unfold computeS2BaseFast computeS2BaseM16
  rw [m16ExactLit_eq]
  apply List.map_congr_left; intro j1 _
  have hfold : ∀ (ls : List Nat) (init : List Nat),
      ls.foldl (fun aII j2 =>
        let j2c := min j2 MCAP
        match listGet [] (listGet [] e2rC (min j1 MCAP)) j2c with
        | [] => aII
        | tri => axpyK1Dense (j2 - j2c) (dropS 1 (listGet [] (listGet [] m16ExactTbl z2) j2))
            (dropS (j1 - min j1 MCAP + 1) tri) aII) init =
      ls.foldl (fun aII j2 =>
        axpyK1Dense (j2 - min j2 MCAP) ((listGet [] (listGet [] m16ExactTbl z2) j2).drop 1)
          ((listGet [] (listGet [] e2r (min j1 MCAP)) (min j2 MCAP)).drop (j1 - min j1 MCAP + 1)) aII) init := by
    intro ls
    induction ls with
    | nil => intro init; rfl
    | cons j2 rest ih =>
      intro init
      simp only [List.foldl_cons]
      have htri := (h.2 (min j1 MCAP)).2 (min j2 MCAP)
      have hstep :
          (match listGet [] (listGet [] e2rC (min j1 MCAP)) (min j2 MCAP) with
          | [] => init
          | tri => axpyK1Dense (j2 - min j2 MCAP) (dropS 1 (listGet [] (listGet [] m16ExactTbl z2) j2))
              (dropS (j1 - min j1 MCAP + 1) tri) init) =
          axpyK1Dense (j2 - min j2 MCAP) ((listGet [] (listGet [] m16ExactTbl z2) j2).drop 1)
            ((listGet [] (listGet [] e2r (min j1 MCAP)) (min j2 MCAP)).drop (j1 - min j1 MCAP + 1)) init := by
        rcases htri with heq | ⟨hemp, hz⟩
        · rw [heq]
          cases hte : listGet [] (listGet [] e2r (min j1 MCAP)) (min j2 MCAP) with
          | nil =>
            simp only [List.drop_nil]
            cases (listGet [] (listGet [] m16ExactTbl z2) j2).drop 1 <;> rfl
          | cons r rs =>
            simp only [dropS_eq_drop]
        · rw [hemp]
          symm
          exact axpyK1Dense_zero_tri _ _ _ _ (fun i j => by rw [listGet_drop]; exact hz _ _)
      rw [hstep]
      exact ih _
  exact hfold _ _

private theorem axpyK1GapS_eq_axpyK1Sparse (dj2 : Nat) (tri : List (List Nat)) (base : Nat)
    (sp : List (Nat × Nat)) (acc : List Nat) :
    axpyK1GapS dj2 (tri.drop base) sp acc =
      axpyK1Sparse dj2 tri 0 (decodeGaps base sp) acc := by
  induction sp generalizing base acc with
  | nil =>
    cases tri.drop base <;> rfl
  | cons p rest ih =>
    rcases p with ⟨dk, w⟩
    simp only [decodeGaps]
    have hrest : ∀ (b : Nat) (s : List (Nat × Nat)) (a : List Nat),
        tri.length ≤ b → axpyK1Sparse dj2 tri 0 (decodeGaps b s) a = a := by
      intro b s
      induction s generalizing b with
      | nil => intro a _; rfl
      | cons q qs ihs =>
        rcases q with ⟨dk', w'⟩
        intro a hb
        simp only [decodeGaps, axpyK1Sparse]
        have ho : listGet [] tri (0 + (b + dk')) = [] := listGet_oob [] tri (by omega)
        rw [ho, List.drop_nil, axpyNat_zero_row w' a [] (fun _ => rfl)]
        exact ihs (b + dk' + 1) a (by omega)
    cases hdrop : tri.drop base with
    | nil =>
      have hlen : tri.length ≤ base := List.drop_eq_nil_iff.mp hdrop
      have h1 : listGet [] tri (0 + (base + dk)) = [] := listGet_oob [] tri (by omega)
      simp only [axpyK1GapS, axpyK1Sparse, h1, List.drop_nil, axpyNat_zero_row w acc [] (fun _ => rfl)]
      symm
      exact hrest (base + dk + 1) rest acc (by omega)
    | cons r0 rs0 =>
      simp only [axpyK1GapS, dropS_eq_drop, ← hdrop, List.drop_drop, axpyK1Sparse]
      cases hdrop2 : tri.drop (base + dk) with
      | nil =>
        have hlen : tri.length ≤ base + dk := List.drop_eq_nil_iff.mp hdrop2
        have h1 : listGet [] tri (0 + (base + dk)) = [] := listGet_oob [] tri (by omega)
        rw [h1, List.drop_nil, axpyNat_zero_row w acc [] (fun _ => rfl)]
        symm
        exact hrest (base + dk + 1) rest acc (by omega)
      | cons row rows' =>
        have hrow : row = listGet [] tri (0 + (base + dk)) := by
          have h0 : listGet [] (tri.drop (base + dk)) 0 = row := by rw [hdrop2]; rfl
          rw [listGet_drop] at h0; simpa using h0.symm
        have htail : rows' = tri.drop (base + dk + 1) := by
          have h1 : (tri.drop (base + dk)).drop 1 = rows' := by rw [hdrop2]; rfl
          rw [List.drop_drop] at h1; exact h1.symm
        rw [hrow, htail]
        exact ih (base + dk + 1) _

private theorem axpyK1Sparse_shift (dj2 : Nat) (tri : List (List Nat)) (dj1 : Nat)
    (sp : List (Nat × Nat)) (acc : List Nat) :
    axpyK1Sparse dj2 (tri.drop dj1) 0 sp acc = axpyK1Sparse dj2 tri dj1 sp acc := by
  induction sp generalizing acc with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k1, d⟩
    simp only [axpyK1Sparse, Nat.zero_add, listGet_drop]
    exact ih _

private theorem axpyK1Sparse_zero_tri (dj2 : Nat) (tri : List (List Nat)) (dj1 : Nat)
    (sp : List (Nat × Nat)) (acc : List Nat)
    (hz : ∀ i j, listGetN (listGet [] tri i) j = 0) :
    axpyK1Sparse dj2 tri dj1 sp acc = acc := by
  induction sp generalizing acc with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k1, d⟩
    simp only [axpyK1Sparse]
    rw [axpyNat_zero_row d acc _ (fun j => by rw [listGetN_drop]; exact hz _ _)]
    exact ih acc

private theorem axpyK1Sparse_length (dj2 : Nat) (tri : List (List Nat)) (dj1 : Nat)
    (sp : List (Nat × Nat)) (acc : List Nat) :
    (axpyK1Sparse dj2 tri dj1 sp acc).length = acc.length := by
  induction sp generalizing acc with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k1, d⟩
    simp only [axpyK1Sparse, ih, axpyNat_length]

private theorem listGetN_axpyK1Sparse (dj2 : Nat) (tri : List (List Nat)) (dj1 : Nat)
    (sp : List (Nat × Nat)) (acc : List Nat) {k2 : Nat} (hk2 : k2 < acc.length) :
    listGetN (axpyK1Sparse dj2 tri dj1 sp acc) k2 =
      listGetN acc k2 + (sp.foldl (fun s p => s + p.2 * listGetN (listGet [] tri (dj1 + p.1)) (dj2 + k2)) 0) := by
  have hgen : ∀ (init : Nat),
      listGetN (axpyK1Sparse dj2 tri dj1 sp acc) k2 + init =
        listGetN acc k2 + sp.foldl (fun s p => s + p.2 * listGetN (listGet [] tri (dj1 + p.1)) (dj2 + k2)) init := by
    induction sp generalizing acc with
    | nil => intro init; simp [axpyK1Sparse]
    | cons p rest ih =>
      rcases p with ⟨k1, d⟩
      intro init
      simp only [axpyK1Sparse, List.foldl_cons]
      have hk' : k2 < (axpyNat d acc ((listGet [] tri (dj1 + k1)).drop dj2)).length := by
        rw [axpyNat_length]; exact hk2
      have h1 := ih (axpyNat d acc ((listGet [] tri (dj1 + k1)).drop dj2)) hk'
        (init + d * listGetN (listGet [] tri (dj1 + k1)) (dj2 + k2))
      rw [listGetN_axpyNat d acc _ hk2, listGetN_drop] at h1
      omega
  simpa using hgen 0

private theorem axpyK1Dense_length (dj2 : Nat) (ws : List Nat) (rows : List (List Nat)) (acc : List Nat) :
    (axpyK1Dense dj2 ws rows acc).length = acc.length := by
  induction ws generalizing rows acc with
  | nil => rfl
  | cons w ws ih =>
    cases rows with
    | nil => rfl
    | cons r rs =>
      simp only [axpyK1Dense, ih]
      split <;> simp [axpyNat_length]

private theorem listGetN_axpyK1Dense (dj2 : Nat) (ws : List Nat) (rows : List (List Nat)) (acc : List Nat)
    {k2 : Nat} (hk2 : k2 < acc.length) :
    listGetN (axpyK1Dense dj2 ws rows acc) k2 =
      listGetN acc k2 + ∑ i ∈ Finset.range ws.length, listGetN ws i * listGetN (listGet [] rows i) (dj2 + k2) := by
  induction ws generalizing rows acc with
  | nil => simp [axpyK1Dense]
  | cons w ws ih =>
    cases rows with
    | nil =>
      simp only [axpyK1Dense, List.length_cons]
      have h0 : ∑ i ∈ Finset.range (ws.length + 1), listGetN (w :: ws) i * listGetN (listGet [] ([] : List (List Nat)) i) (dj2 + k2) = 0 := by
        apply Finset.sum_eq_zero; intro i _; simp [listGet, listGetN]
      omega
    | cons r rs =>
      simp only [axpyK1Dense, List.length_cons, Finset.sum_range_succ']
      split
      · rename_i hw
        rw [ih rs acc hk2]
        simp [listGetN, listGet, hw]
      · have hk' : k2 < (axpyNat w acc (r.drop dj2)).length := by rw [axpyNat_length]; exact hk2
        rw [ih rs (axpyNat w acc (r.drop dj2)) hk', listGetN_axpyNat w acc _ hk2, listGetN_drop]
        simp only [listGetN, listGet]; omega

private theorem listGetN_addAt (i d : Nat) (xs : List Nat) {r : Nat} (hr : r < xs.length) :
    listGetN (addAt i d xs) r = listGetN xs r + if r = i then d else 0 := by
  induction xs generalizing i r with
  | nil => simp at hr
  | cons x xs ih =>
    cases i with
    | zero =>
      cases r with
      | zero => simp [addAt, listGetN]
      | succ r' => simp [addAt, listGetN]
    | succ i' =>
      cases r with
      | zero => simp [addAt, listGetN]
      | succ r' =>
        simp only [addAt, listGetN, Nat.succ.injEq]
        exact ih i' (Nat.lt_of_succ_lt_succ hr)

private theorem addAt_length (i d : Nat) (xs : List Nat) : (addAt i d xs).length = xs.length := by
  induction xs generalizing i with
  | nil => cases i <;> rfl
  | cons x xs ih => cases i with | zero => rfl | succ i' => simp [addAt, ih i']

private theorem sum_addAt (i d : Nat) (xs : List Nat) (hi : i < xs.length) (g : Nat → Nat) :
    ∑ r ∈ Finset.range xs.length, listGetN (addAt i d xs) r * g r =
      (∑ r ∈ Finset.range xs.length, listGetN xs r * g r) + d * g i := by
  have hcongr : ∑ r ∈ Finset.range xs.length, listGetN (addAt i d xs) r * g r =
      ∑ r ∈ Finset.range xs.length, (listGetN xs r * g r + (if r = i then d * g r else 0)) := by
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [listGetN_addAt i d xs (Finset.mem_range.mp hr), Nat.add_mul]
    split <;> simp
  rw [hcongr, Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.range xs.length) i (fun r => d * g r)]
  simp [Finset.mem_range.mpr hi]

private theorem sum_addSparseDelta (sp : List (Nat × Nat)) (xs : List Nat) (g : Nat → Nat)
    (hsp : ∀ p ∈ sp, 1 ≤ p.1 ∧ p.1 ≤ xs.length) :
    ∑ r ∈ Finset.range xs.length, listGetN (addSparseDelta xs sp) r * g r =
      (∑ r ∈ Finset.range xs.length, listGetN xs r * g r) +
      sp.foldl (fun s p => s + p.2 * g (p.1 - 1)) 0 := by
  have hgen : ∀ (init : Nat),
      (∑ r ∈ Finset.range xs.length, listGetN (addSparseDelta xs sp) r * g r) + init =
        (∑ r ∈ Finset.range xs.length, listGetN xs r * g r) +
        sp.foldl (fun s p => s + p.2 * g (p.1 - 1)) init := by
    induction sp generalizing xs with
    | nil => intro init; simp [addSparseDelta]
    | cons p rest ih =>
      rcases p with ⟨k1, d⟩
      intro init
      have hp := hsp (k1, d) (List.mem_cons_self ..)
      have hrest : ∀ q ∈ rest, 1 ≤ q.1 ∧ q.1 ≤ (addAt (k1 - 1) d xs).length := by
        intro q hq; rw [addAt_length]; exact hsp q (List.mem_cons_of_mem _ hq)
      simp only [addSparseDelta, List.foldl_cons]
      have h1 := ih (addAt (k1 - 1) d xs) hrest (init + d * g (k1 - 1))
      rw [addAt_length, sum_addAt (k1 - 1) d xs (by omega) g] at h1
      omega
  simpa using hgen 0

private theorem foldCapI2Fast_eq (z2 m2 dj1 j1c : Nat) (hz2 : z2 ≤ Q_PAIR) (hm2 : m2 ≤ min z2 MCAP)
    {e2rC e2r : List (List (List (List Nat)))} (h : E2Compat e2rC e2r) (init : List Nat) :
    foldCapI2Fast dj1 (listGet [] e2rC j1c) (listGet [] (listGet [] capIFlatLit z2) m2) init =
      (List.range (z2 + 1)).foldl (fun aI j2 =>
        let m20 := listGetN (listGet [] (listGet [] (listGet [] capK1MLit z2) m2) j2) 0
        if m20 = 0 then aI
        else
          let j2c := min j2 MCAP
          let dj2 := j2 - j2c
          let tri := listGet [] (listGet [] e2r j1c) j2c
          axpyNat m20 aI ((listGet [] tri dj1).drop dj2)) init := by
  rw [capIFlatLit_eq hz2]
  unfold buildCapIFlat_z
  rw [listGet_map_range [] _ _ (Nat.lt_succ_of_le hm2)]
  have hgen : ∀ (ls : List Nat) (acc : List Nat),
      foldCapI2Fast dj1 (listGet [] e2rC j1c)
        (ls.filterMap fun j =>
          let v := listGetN (listGet [] (listGet [] (listGet [] capK1MLit z2) m2) j) 0
          if v = 0 then none else some (j, v)) acc =
      ls.foldl (fun aI j2 =>
        let m20 := listGetN (listGet [] (listGet [] (listGet [] capK1MLit z2) m2) j2) 0
        if m20 = 0 then aI
        else
          let j2c := min j2 MCAP
          let dj2 := j2 - j2c
          let tri := listGet [] (listGet [] e2r j1c) j2c
          axpyNat m20 aI ((listGet [] tri dj1).drop dj2)) acc := by
    intro ls
    induction ls with
    | nil => intro acc; rfl
    | cons j2 rest ih =>
      intro acc
      simp only [List.filterMap_cons, List.foldl_cons]
      by_cases hv : listGetN (listGet [] (listGet [] (listGet [] capK1MLit z2) m2) j2) 0 = 0
      · simp only [hv, ↓reduceIte]
        exact ih acc
      · simp only [hv, ↓reduceIte, foldCapI2Fast]
        have htri := (h.2 j1c).2 (min j2 MCAP)
        rcases htri with heq | ⟨hemp, hz⟩
        · rw [heq]
          cases hte : listGet [] (listGet [] e2r j1c) (min j2 MCAP) with
          | nil =>
            dsimp only
            rw [axpyNat_zero_row _ acc _ (fun _ => by simp [listGet, listGetN])]
            exact ih acc
          | cons r rs =>
            dsimp only
            rw [dropS_eq_drop]
            exact ih _
        · rw [hemp]
          dsimp only
          rw [axpyNat_zero_row _ acc _ (fun k => by rw [listGetN_drop]; exact hz _ _)]
          exact ih acc
  exact hgen _ init

private theorem foldDel2Fast_eq_decoded (dj1 j1c : Nat) {e2rC e2r : List (List (List (List Nat)))}
    (h : E2Compat e2rC e2r) (rows : List (Nat × List (Nat × Nat))) (init : List Nat) :
    foldDel2Fast dj1 (listGet [] e2rC j1c) rows init =
      (rows.map fun (j, sp) => (j, decodeGaps 1 sp)).foldl (fun aD p =>
        let j2 := p.1
        let j2c := min j2 MCAP
        let dj2 := j2 - j2c
        let tri := listGet [] (listGet [] e2r j1c) j2c
        axpyK1Sparse dj2 tri dj1 p.2 aD) init := by
  induction rows generalizing init with
  | nil => rfl
  | cons r rest ih =>
    rcases r with ⟨j2, sp⟩
    simp only [foldDel2Fast, List.map_cons, List.foldl_cons]
    have htri := (h.2 j1c).2 (min j2 MCAP)
    rcases htri with heq | ⟨hemp, hz⟩
    · rw [heq]
      cases hte : listGet [] (listGet [] e2r j1c) (min j2 MCAP) with
      | nil =>
        dsimp only
        rw [axpyK1Sparse_zero_tri _ [] dj1 _ init (fun _ _ => rfl)]
        exact ih init
      | cons r0 rs0 =>
        dsimp only
        have hd : dropS (dj1 + 1) (r0 :: rs0) = ((r0 :: rs0).drop dj1).drop 1 := by
          rw [dropS_eq_drop, List.drop_drop, Nat.add_comm]
        rw [hd, axpyK1GapS_eq_axpyK1Sparse, axpyK1Sparse_shift]
        exact ih _
    · rw [hemp]
      dsimp only
      rw [axpyK1Sparse_zero_tri _ _ dj1 _ init hz]
      exact ih init

private theorem foldDel2Fast_eq_m2_pos (z2 m2 dj1 j1c : Nat) (hz2 : z2 ≤ Q_PAIR)
    (hm2 : m2 ≤ min z2 MCAP) (hm2pos : m2 ≠ 0)
    {e2rC e2r : List (List (List (List Nat)))} (h : E2Compat e2rC e2r) (init : List Nat) :
    foldDel2Fast dj1 (listGet [] e2rC j1c) (listGet [] (listGet [] delCapGapLit z2) m2) init =
      (List.range (z2 + 1)).foldl (fun aD j2 =>
        match listGet [] (listGet [] (listGet [] deltaCapK1MLit z2) m2) j2 with
        | [] => aD
        | sp =>
          let j2c := min j2 MCAP
          let dj2 := j2 - j2c
          let tri := listGet [] (listGet [] e2r j1c) j2c
          axpyK1Sparse dj2 tri dj1 sp aD) init := by
  rw [foldDel2Fast_eq_decoded dj1 j1c h]
  have hdec := delCapGapLit_eq hz2
  have hlen : (listGet [] delCapGapLit z2).length = min z2 MCAP + 1 := by
    have hl := congrArg List.length hdec
    simp [buildDelCapDecoded_z] at hl
    exact hl
  have hm2_lt : m2 < (listGet [] delCapGapLit z2).length := by omega
  have hrow : (listGet [] (listGet [] delCapGapLit z2) m2).map (fun (j, sp) => (j, decodeGaps 1 sp)) =
      listGet [] (buildDelCapDecoded_z z2) m2 := by
    rw [← hdec, listGet_map [] [] _ _ hm2_lt]
  rw [hrow]
  unfold buildDelCapDecoded_z
  rw [listGet_map_range [] _ _ (Nat.lt_succ_of_le hm2)]
  simp only [hm2pos, ↓reduceIte]
  have hgen : ∀ (ls : List Nat) (acc : List Nat),
      (ls.filterMap fun j =>
        match listGet [] (listGet [] (listGet [] deltaCapK1MLit z2) m2) j with
        | [] => none
        | sp => some (j, sp)).foldl (fun aD p =>
          axpyK1Sparse (p.1 - min p.1 MCAP) (listGet [] (listGet [] e2r j1c) (min p.1 MCAP)) dj1 p.2 aD) acc =
      ls.foldl (fun aD j2 =>
        match listGet [] (listGet [] (listGet [] deltaCapK1MLit z2) m2) j2 with
        | [] => aD
        | sp =>
          axpyK1Sparse (j2 - min j2 MCAP) (listGet [] (listGet [] e2r j1c) (min j2 MCAP)) dj1 sp aD) acc := by
    intro ls
    induction ls with
    | nil => intro acc; rfl
    | cons j2 rest ih =>
      intro acc
      simp only [List.filterMap_cons, List.foldl_cons]
      cases hsp : listGet [] (listGet [] (listGet [] deltaCapK1MLit z2) m2) j2 with
      | nil => exact ih acc
      | cons x xs =>
        simp only [List.foldl_cons]
        exact ih _
  exact hgen _ init

private theorem foldDel2Fast_eq_m2_zero (z1 z2 j1 : Nat) (hz2 : z2 ≤ Q_PAIR) (hj1 : j1 < z1 + 1)
    {e2rC e2r : List (List (List (List Nat)))} (h : E2Compat e2rC e2r) :
    let j1c := min j1 MCAP
    let dj1 := j1 - j1c
    let init := List.replicate (z1 - j1 + 1) 0
    foldDel2Fast dj1 (listGet [] e2rC j1c) (listGet [] (listGet [] delCapGapLit z2) 0) init =
      subNatList (listGet [] (computeS2BaseM16 z1 z2 e2r) j1)
        ((List.range (z2 + 1)).foldl (fun aD j2 =>
          match listGet [] (listGet [] (listGet [] deltaCapK1MLit z2) 0) j2 with
          | [] => aD
          | sp =>
            let j2c := min j2 MCAP
            let dj2 := j2 - j2c
            let tri := listGet [] (listGet [] e2r j1c) j2c
            axpyK1Sparse dj2 tri dj1 sp aD) init) := by
  intro j1c dj1 init
  rw [foldDel2Fast_eq_decoded dj1 j1c h]
  have hdec := delCapGapLit_eq hz2
  have hlen : (listGet [] delCapGapLit z2).length = min z2 MCAP + 1 := by
    have hl := congrArg List.length hdec
    simp [buildDelCapDecoded_z] at hl
    exact hl
  have h0_lt : 0 < (listGet [] delCapGapLit z2).length := by omega
  have hrow : (listGet [] (listGet [] delCapGapLit z2) 0).map (fun (j, sp) => (j, decodeGaps 1 sp)) =
      listGet [] (buildDelCapDecoded_z z2) 0 := by
    rw [← hdec, listGet_map [] [] _ _ h0_lt]
  rw [hrow]
  unfold buildDelCapDecoded_z
  rw [listGet_map_range [] _ _ (Nat.zero_lt_succ _)]
  simp only [↓reduceIte]
  set cap0 := listGet [] (listGet [] capK1MLit z2) 0
  set del0 := listGet [] (listGet [] deltaCapK1MLit z2) 0
  set m16_2 := listGet [] m16ExactTbl z2
  set lhs := ((List.range (z2 + 1)).filterMap fun j =>
      let row := listGet [] cap0 j
      let sp := (List.range' 1 (z2 - j)).filterMap fun k1 =>
        let v := listGetN row k1
        if v = 0 then none else some (k1, v)
      if sp.isEmpty then none else some (j, sp)).foldl (fun aD p =>
        axpyK1Sparse (p.1 - min p.1 MCAP) (listGet [] (listGet [] e2r j1c) (min p.1 MCAP)) dj1 p.2 aD) init
  set delSum := (List.range (z2 + 1)).foldl (fun aD j2 =>
      match listGet [] del0 j2 with
      | [] => aD
      | sp => axpyK1Sparse (j2 - min j2 MCAP) (listGet [] (listGet [] e2r j1c) (min j2 MCAP)) dj1 sp aD) init
  set baseJ1 := listGet [] (computeS2BaseM16 z1 z2 e2r) j1
  have hlen_lhs : lhs.length = z1 - j1 + 1 := by
    have hfold_len : ∀ (ps : List (Nat × List (Nat × Nat))) (acc : List Nat),
        (ps.foldl (fun aD p =>
          axpyK1Sparse (p.1 - min p.1 MCAP) (listGet [] (listGet [] e2r j1c) (min p.1 MCAP)) dj1 p.2 aD) acc).length =
        acc.length := by
      intro ps; induction ps with
      | nil => intro acc; rfl
      | cons p rest ih => intro acc; simp only [List.foldl_cons, ih, axpyK1Sparse_length]
    rw [hfold_len]; simp [init]
  have hlen_base : baseJ1.length = z1 - j1 + 1 := by
    have hbase_eq : baseJ1 = (List.range (z2 + 1)).foldl (fun aII j2 =>
        axpyK1Dense (j2 - min j2 MCAP) ((listGet [] m16_2 j2).drop 1)
          ((listGet [] (listGet [] e2r j1c) (min j2 MCAP)).drop (dj1 + 1)) aII) init := by
      unfold baseJ1 computeS2BaseM16
      rw [listGet_map_range [] _ _ hj1]
    rw [hbase_eq]
    have hfold_len : ∀ (js : List Nat) (acc : List Nat),
        (js.foldl (fun aII j2 =>
          axpyK1Dense (j2 - min j2 MCAP) ((listGet [] m16_2 j2).drop 1)
            ((listGet [] (listGet [] e2r j1c) (min j2 MCAP)).drop (dj1 + 1)) aII) acc).length = acc.length := by
      intro js; induction js with
      | nil => intro acc; rfl
      | cons j2 rest ih => intro acc; simp only [List.foldl_cons, ih, axpyK1Dense_length]
    rw [hfold_len]; simp [init]
  have hlen_del : delSum.length = z1 - j1 + 1 := by
    have hfold_len : ∀ (js : List Nat) (acc : List Nat),
        (js.foldl (fun aD j2 =>
          match listGet [] del0 j2 with
          | [] => aD
          | sp => axpyK1Sparse (j2 - min j2 MCAP) (listGet [] (listGet [] e2r j1c) (min j2 MCAP)) dj1 sp aD) acc).length = acc.length := by
      intro js; induction js with
      | nil => intro acc; rfl
      | cons j2 rest ih =>
        intro acc; simp only [List.foldl_cons]
        cases listGet [] del0 j2 with
        | nil => exact ih acc
        | cons _ _ => rw [ih, axpyK1Sparse_length]
    rw [hfold_len]; simp [init]
  apply list_eq_of_listGetN (by rw [hlen_lhs, subNatList_length, hlen_base])
  intro k2 hk2
  rw [hlen_lhs] at hk2
  rw [listGetN_subNatList baseJ1 delSum (by omega) (by omega)]
  suffices hadd : listGetN lhs k2 + listGetN delSum k2 = listGetN baseJ1 k2 by omega
  have hlhs_k2 : listGetN lhs k2 =
      ∑ j2 ∈ Finset.range (z2 + 1),
        ∑ r ∈ Finset.range (z2 - j2),
          listGetN ((listGet [] cap0 j2).drop 1) r *
            listGetN (listGet [] (listGet [] (listGet [] e2r j1c) (min j2 MCAP)) (dj1 + (r + 1))) (j2 - min j2 MCAP + k2) := by
    let optFn : Nat → Option (Nat × List (Nat × Nat)) := fun j =>
      let row := listGet [] cap0 j
      let sp := (List.range' 1 (z2 - j)).filterMap fun k1 =>
        let v := listGetN row k1
        if v = 0 then none else some (k1, v)
      if sp.isEmpty then none else some (j, sp)
    have hstep_sp : ∀ (j2 : Nat) (acc : List Nat), k2 < acc.length →
        listGetN (match optFn j2 with
          | none => acc
          | some p => axpyK1Sparse (p.1 - min p.1 MCAP) (listGet [] (listGet [] e2r j1c) (min p.1 MCAP)) dj1 p.2 acc) k2 =
        listGetN acc k2 + ∑ r ∈ Finset.range (z2 - j2),
          listGetN ((listGet [] cap0 j2).drop 1) r *
            listGetN (listGet [] (listGet [] (listGet [] e2r j1c) (min j2 MCAP)) (dj1 + (r + 1))) (j2 - min j2 MCAP + k2) := by
      intro j2 acc hkacc
      dsimp only [optFn]
      set row := listGet [] cap0 j2
      set sp := (List.range' 1 (z2 - j2)).filterMap fun k1 =>
        let v := listGetN row k1
        if v = 0 then none else some (k1, v)
      have hsp_sum :
          sp.foldl (fun s p => s + p.2 * listGetN (listGet [] (listGet [] (listGet [] e2r j1c) (min j2 MCAP)) (dj1 + p.1)) (j2 - min j2 MCAP + k2)) 0 =
          ∑ r ∈ Finset.range (z2 - j2),
            listGetN (row.drop 1) r *
              listGetN (listGet [] (listGet [] (listGet [] e2r j1c) (min j2 MCAP)) (dj1 + (r + 1))) (j2 - min j2 MCAP + k2) := by
        have hgen : ∀ (lo len : Nat) (s0 : Nat),
            ((List.range' lo len).filterMap fun k1 =>
              let v := listGetN row k1
              if v = 0 then none else some (k1, v)).foldl
              (fun s p => s + p.2 * listGetN (listGet [] (listGet [] (listGet [] e2r j1c) (min j2 MCAP)) (dj1 + p.1)) (j2 - min j2 MCAP + k2)) s0 =
            s0 + ∑ r ∈ Finset.range len,
              listGetN row (lo + r) *
                listGetN (listGet [] (listGet [] (listGet [] e2r j1c) (min j2 MCAP)) (dj1 + (lo + r))) (j2 - min j2 MCAP + k2) := by
          intro lo len
          induction len generalizing lo with
          | zero => intro s0; simp [List.range']
          | succ len ih =>
            intro s0
            rw [List.range'_succ, List.filterMap_cons, Finset.sum_range_succ']
            by_cases hv : listGetN row lo = 0
            · simp only [hv, ↓reduceIte, Nat.zero_mul, Nat.add_zero]
              rw [ih (lo + 1) s0]
              congr 1; apply Finset.sum_congr rfl; intro r _
              rw [show lo + 1 + r = lo + (r + 1) by omega]
            · simp only [hv, ↓reduceIte, List.foldl_cons]
              rw [ih (lo + 1)]
              have hcong : ∑ r ∈ Finset.range len,
                  listGetN row (lo + 1 + r) *
                    listGetN (listGet [] (listGet [] (listGet [] e2r j1c) (min j2 MCAP)) (dj1 + (lo + 1 + r))) (j2 - min j2 MCAP + k2) =
                  ∑ r ∈ Finset.range len,
                    listGetN row (lo + (r + 1)) *
                      listGetN (listGet [] (listGet [] (listGet [] e2r j1c) (min j2 MCAP)) (dj1 + (lo + (r + 1)))) (j2 - min j2 MCAP + k2) := by
                apply Finset.sum_congr rfl; intro r _
                rw [show lo + 1 + r = lo + (r + 1) by omega]
              rw [hcong]; simp only [Nat.add_zero]; omega
        rw [hgen 1 (z2 - j2) 0, Nat.zero_add]
        apply Finset.sum_congr rfl; intro r _
        rw [listGetN_drop, show 1 + r = r + 1 by omega]
      cases hsp_eq : sp with
      | nil =>
        simp only [List.isEmpty_nil, ↓reduceIte]
        rw [hsp_eq, List.foldl_nil] at hsp_sum; omega
      | cons x xs =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
        rw [listGetN_axpyK1Sparse _ _ _ _ acc hkacc, ← hsp_eq, hsp_sum]
    have hfold_eq : ∀ (js : List Nat) (acc : List Nat), k2 < acc.length →
        listGetN ((js.filterMap optFn).foldl (fun aD p =>
            axpyK1Sparse (p.1 - min p.1 MCAP) (listGet [] (listGet [] e2r j1c) (min p.1 MCAP)) dj1 p.2 aD) acc) k2 =
        js.foldl (fun s j2 => s + ∑ r ∈ Finset.range (z2 - j2),
          listGetN ((listGet [] cap0 j2).drop 1) r *
            listGetN (listGet [] (listGet [] (listGet [] e2r j1c) (min j2 MCAP)) (dj1 + (r + 1))) (j2 - min j2 MCAP + k2)) (listGetN acc k2) := by
      intro js
      induction js with
      | nil => intro acc _; rfl
      | cons j2 rest ih =>
        intro acc hkacc
        simp only [List.filterMap_cons, List.foldl_cons]
        have hstep := hstep_sp j2 acc hkacc
        cases hopt : optFn j2 with
        | none =>
          rw [hopt] at hstep
          dsimp only at hstep ⊢
          rw [ih acc hkacc, ← hstep]
        | some p =>
          rw [hopt] at hstep
          dsimp only at hstep ⊢
          simp only [List.foldl_cons]
          rw [ih _ (by rw [axpyK1Sparse_length]; exact hkacc), hstep]
    rw [show lhs = ((List.range (z2 + 1)).filterMap optFn).foldl (fun aD p =>
          axpyK1Sparse (p.1 - min p.1 MCAP) (listGet [] (listGet [] e2r j1c) (min p.1 MCAP)) dj1 p.2 aD) init from rfl]
    rw [hfold_eq (List.range (z2 + 1)) init (by simp [init]; omega),
        listGetN_replicate _ _ _ hk2, foldl_add_range, Nat.zero_add]
  have hdel_k2 : listGetN delSum k2 =
      ∑ j2 ∈ Finset.range (z2 + 1),
        (listGet [] del0 j2).foldl (fun s p =>
          s + p.2 * listGetN (listGet [] (listGet [] (listGet [] e2r j1c) (min j2 MCAP)) (dj1 + p.1)) (j2 - min j2 MCAP + k2)) 0 := by
    have hfold_eq : ∀ (js : List Nat) (acc : List Nat), k2 < acc.length →
        listGetN (js.foldl (fun aD j2 =>
          match listGet [] del0 j2 with
          | [] => aD
          | sp => axpyK1Sparse (j2 - min j2 MCAP) (listGet [] (listGet [] e2r j1c) (min j2 MCAP)) dj1 sp aD) acc) k2 =
        js.foldl (fun s j2 => s + (listGet [] del0 j2).foldl (fun s' p =>
          s' + p.2 * listGetN (listGet [] (listGet [] (listGet [] e2r j1c) (min j2 MCAP)) (dj1 + p.1)) (j2 - min j2 MCAP + k2)) 0)
          (listGetN acc k2) := by
      intro js; induction js with
      | nil => intro acc _; rfl
      | cons j2 rest ih =>
        intro acc hkacc
        simp only [List.foldl_cons]
        cases hsp : listGet [] del0 j2 with
        | nil => simp [ih acc hkacc]
        | cons x xs =>
          rw [ih _ (by rw [axpyK1Sparse_length]; exact hkacc),
              listGetN_axpyK1Sparse _ _ _ _ acc hkacc]
    rw [hfold_eq (List.range (z2 + 1)) init (by simp [init]; omega),
        listGetN_replicate _ _ _ hk2, foldl_add_range, Nat.zero_add]
  have hbase_k2 : listGetN baseJ1 k2 =
      ∑ j2 ∈ Finset.range (z2 + 1),
        ∑ r ∈ Finset.range (z2 - j2),
          listGetN ((listGet [] m16_2 j2).drop 1) r *
            listGetN (listGet [] (listGet [] (listGet [] e2r j1c) (min j2 MCAP)) (dj1 + (r + 1))) (j2 - min j2 MCAP + k2) := by
    have hbase_eq : baseJ1 = (List.range (z2 + 1)).foldl (fun aII j2 =>
        axpyK1Dense (j2 - min j2 MCAP) ((listGet [] m16_2 j2).drop 1)
          ((listGet [] (listGet [] e2r j1c) (min j2 MCAP)).drop (dj1 + 1)) aII) init := by
      unfold baseJ1 computeS2BaseM16
      rw [listGet_map_range [] _ _ hj1]
    rw [hbase_eq]
    have hfold_eq : ∀ (js : List Nat) (acc : List Nat), (∀ j2 ∈ js, j2 ≤ z2) → k2 < acc.length →
        listGetN (js.foldl (fun aII j2 =>
          axpyK1Dense (j2 - min j2 MCAP) ((listGet [] m16_2 j2).drop 1)
            ((listGet [] (listGet [] e2r j1c) (min j2 MCAP)).drop (dj1 + 1)) aII) acc) k2 =
        js.foldl (fun s j2 => s + ∑ r ∈ Finset.range (z2 - j2),
          listGetN ((listGet [] m16_2 j2).drop 1) r *
            listGetN (listGet [] (listGet [] (listGet [] e2r j1c) (min j2 MCAP)) (dj1 + (r + 1))) (j2 - min j2 MCAP + k2))
          (listGetN acc k2) := by
      intro js; induction js with
      | nil => intro acc _ _; rfl
      | cons j2 rest ih =>
        intro acc hjs hkacc
        simp only [List.foldl_cons]
        have hj2 : j2 ≤ z2 := hjs j2 (List.mem_cons_self ..)
        have hmlen : ((listGet [] m16_2 j2).drop 1).length = z2 - j2 := by
          unfold m16_2 m16ExactTbl
          rw [listGet_map_range [] _ _ (Nat.lt_succ_of_le hz2),
              listGet_map_range [] _ _ (Nat.lt_succ_of_le hj2)]
          simp
        rw [ih _ (fun x hx => hjs x (List.mem_cons_of_mem _ hx)) (by rw [axpyK1Dense_length]; exact hkacc),
            listGetN_axpyK1Dense _ _ _ acc hkacc, hmlen]
        congr 2; apply Finset.sum_congr rfl; intro r _
        rw [listGet_drop, show dj1 + 1 + r = dj1 + (r + 1) by omega]
    rw [hfold_eq (List.range (z2 + 1)) init (fun j2 hj2 => Nat.lt_succ_iff.mp (List.mem_range.mp hj2))
          (by simp [init]; omega),
        listGetN_replicate _ _ _ hk2, foldl_add_range, Nat.zero_add]
  rw [hlhs_k2, hdel_k2, hbase_k2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j2 hj2 => ?_
  have hj2' : j2 ≤ z2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj2)
  have hchk : checkDeltaRow (z2 - j2) ((listGet [] cap0 j2).drop 1) ((listGet [] m16_2 j2).drop 1)
      (listGet [] del0 j2) = true := by
    have h1 := List.all_eq_true.mp deltaCapK1M_ok z2 (List.mem_range.mpr (Nat.lt_succ_of_le hz2))
    have h2 := List.all_eq_true.mp h1 0 (List.mem_range.mpr (Nat.zero_lt_succ _))
    exact List.all_eq_true.mp h2 j2 (List.mem_range.mpr (Nat.lt_succ_of_le hj2'))
  unfold checkDeltaRow at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  have hclen : ((listGet [] cap0 j2).drop 1).length = z2 - j2 := by
    rw [List.length_drop, capK1MLit_m0_len hz2 hj2']
    omega
  have hsp_b : ∀ p ∈ listGet [] del0 j2, 1 ≤ p.1 ∧ p.1 ≤ ((listGet [] cap0 j2).drop 1).length := by
    intro p hp
    have hb := List.all_eq_true.mp hchk.1 p hp
    rw [hclen]; exact of_decide_eq_true hb
  let g := fun r => listGetN (listGet [] (listGet [] (listGet [] e2r j1c) (min j2 MCAP)) (dj1 + (r + 1))) (j2 - min j2 MCAP + k2)
  have hsd := sum_addSparseDelta (listGet [] del0 j2) ((listGet [] cap0 j2).drop 1) g hsp_b
  rw [hchk.2, hclen] at hsd
  rw [hsd]
  congr 1
  have hfold_g : ∀ (ps : List (Nat × Nat)) (s0 : Nat),
      (∀ p ∈ ps, 1 ≤ p.1) →
      ps.foldl (fun s p => s + p.2 * listGetN (listGet [] (listGet [] (listGet [] e2r j1c) (min j2 MCAP)) (dj1 + p.1)) (j2 - min j2 MCAP + k2)) s0 =
      ps.foldl (fun s p => s + p.2 * g (p.1 - 1)) s0 := by
    intro ps; induction ps with
    | nil => intro s0 _; rfl
    | cons p rest ih =>
      intro s0 hps
      simp only [List.foldl_cons]
      have hp1 : 1 ≤ p.1 := hps p (List.mem_cons_self ..)
      have heq_p : dj1 + p.1 = dj1 + (p.1 - 1 + 1) := by omega
      dsimp only [g]
      rw [heq_p]
      exact ih _ (fun q hq => hps q (List.mem_cons_of_mem _ hq))
  exact hfold_g _ 0 (fun p hp => (hsp_b p hp).1)

private theorem evalS2OptMid_zero_m1 (z1 : Nat) (hz : z1 < zZeroLimit) (ts1 : List Nat) (tI tII : List (List Nat)) :
    evalS2OptMid z1 0 ts1 tI tII = 0 := by
  unfold evalS2OptMid
  dsimp only
  rw [dotNat_eq_of_zero_left _ ts1 (list_all_zero_getN (zZeroLimit_k1_zero hz)),
      dot2Nat_eq_of_zero_left _ tI (list2_all_zero_getN (zZeroLimit_cap_zero hz)),
      dot2Nat_eq_of_zero_left _ tII (list2_all_zero_getN (zZeroLimit_min_zero hz))]
  simp only [Nat.add_zero, Nat.mul_zero, pRnd1_zero, cdiv_zero_16]
  exact Nat.min_eq_right (Nat.zero_le _)

private theorem evalS2OptMid_zero_args (z1 m1 : Nat) (ts1 : List Nat) (tI tII : List (List Nat))
    (hs : ∀ i, listGetN ts1 i = 0)
    (hI : ∀ i j, listGetN (listGet [] tI i) j = 0)
    (hII : ∀ i j, listGetN (listGet [] tII i) j = 0) :
    evalS2OptMid z1 m1 ts1 tI tII = 0 := by
  unfold evalS2OptMid
  dsimp only
  rw [dotNat_eq_of_zero_right _ ts1 hs,
      dot2Nat_eq_of_zero_right _ tI hI,
      dot2Nat_eq_of_zero_right _ tII hII]
  simp only [Nat.add_zero, Nat.mul_zero, pRnd1_zero, cdiv_zero_16]
  exact Nat.min_eq_right (Nat.zero_le _)

private theorem evalS2Fast_eq (z1 m1Max : Nat) (ts1 : List Nat) (tI tII : List (List Nat)) :
    evalS2Fast z1 m1Max ts1 tI tII = (List.range (m1Max + 1)).map fun m1 => evalS2OptMid z1 m1 ts1 tI tII := by
  unfold evalS2Fast
  apply List.map_congr_left; intro m1 _
  cases hc : (Nat.beq m1 0 && Nat.blt z1 zZeroLimit) with
  | true =>
    simp only [↓reduceIte]
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hc
    rw [hc.1, evalS2OptMid_zero_m1 z1 hc.2]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rfl

private theorem ts1_fast_eq_gen (f : Nat → Nat) (z1 z2 : Nat) (kRow : List Nat) (hklen : kRow.length = z2 + 1)
    (e1r : List (List (List Nat))) :
    (buildE1Mat z1 z2 e1r).map (fun row => f (dotNat kRow row)) =
      (List.range (z1 + 1)).map fun j1 =>
        let j1c := min j1 MCAP
        let s := (List.range (z2 + 1)).foldl (fun acc j2 =>
          let kv := listGetN kRow j2
          if kv = 0 then acc
          else acc + kv * listGetN (listGet [] (listGet [] e1r (j1 + j2)) j1c) (min j2 MCAP)) 0
        f s := by
  unfold buildE1Mat
  rw [List.map_map]
  apply List.map_congr_left; intro j1 _
  dsimp only [Function.comp_def]
  apply congrArg f
  rw [dotNat_eq_sum _ _ (z2 + 1) hklen (by rw [List.length_map, List.length_range])]
  have hfold : ∀ (js : List Nat) (acc : Nat),
      js.foldl (fun a j2 =>
        let kv := listGetN kRow j2
        if kv = 0 then a
        else a + kv * listGetN (listGet [] (listGet [] e1r (j1 + j2)) (min j1 MCAP)) (min j2 MCAP)) acc =
      js.foldl (fun a j2 =>
        a + listGetN kRow j2 *
          listGetN (listGet [] (listGet [] e1r (j1 + j2)) (min j1 MCAP)) (min j2 MCAP)) acc := by
    intro js; induction js with
    | nil => intro acc; rfl
    | cons j2 rest ih =>
      intro acc
      simp only [List.foldl_cons]
      by_cases hkv : listGetN kRow j2 = 0
      · simp only [hkv, ↓reduceIte, Nat.zero_mul, Nat.add_zero]; exact ih acc
      · simp only [hkv, ↓reduceIte]; exact ih _
  rw [hfold, foldl_add_range, Nat.zero_add]
  refine Finset.sum_congr rfl fun j2 hj2 => ?_
  rw [listGetN_map_range _ _ (Finset.mem_range.mp hj2)]

private theorem ts1_fast_eq (z1 z2 m2 : Nat) (hz2 : z2 ≤ Q_PAIR) (hm2 : m2 ≤ min z2 MCAP)
    (e1r : List (List (List Nat))) :
    (buildE1Mat z1 z2 e1r).map (fun row => pRnd1 (dotNat (listGet [] (listGet [] k1MLit z2) m2) row)) =
      (List.range (z1 + 1)).map fun j1 =>
        let j1c := min j1 MCAP
        let s := (List.range (z2 + 1)).foldl (fun acc j2 =>
          let kv := listGetN (listGet [] (listGet [] k1MLit z2) m2) j2
          if kv = 0 then acc
          else acc + kv * listGetN (listGet [] (listGet [] e1r (j1 + j2)) j1c) (min j2 MCAP)) 0
        pRnd1 s :=
  ts1_fast_eq_gen pRnd1 z1 z2 _ (k1MLit_len hz2 hm2) e1r

private theorem runEvalCellFast_eq (z1 z2 m2 m1Max : Nat) (hz2 : z2 ≤ Q_PAIR) (hm2 : m2 ≤ min z2 MCAP)
    (e1r : List (List (List Nat))) {e2rC e2r : List (List (List (List Nat)))} (h : E2Compat e2rC e2r) :
    let baseII := computeS2BaseFast z1 z2 e2rC
    let baseIIRnd := baseII.map (·.map pRnd1)
    let e1Mat := buildE1Mat z1 z2 e1r
    runEvalCellFast z1 z2 m2 m1Max baseII baseIIRnd e1Mat e2rC =
      let (ts1, tI, tII) := computeS2OptMid z1 z2 m2 (computeS2BaseM16 z1 z2 e2r) e1r e2r
      (List.range (m1Max + 1)).map fun m1 => evalS2OptMid z1 m1 ts1 tI tII := by
  intro baseII baseIIRnd e1Mat
  have hbase : baseII = computeS2BaseM16 z1 z2 e2r := computeS2BaseFast_eq z1 z2 h
  unfold runEvalCellFast
  rw [evalS2Fast_eq]
  unfold computeS2OptMid
  dsimp only
  have hts1 : e1Mat.map (fun row => pRnd1 (dotNat (listGet [] (listGet [] k1MLit z2) m2) row)) =
      (List.range (z1 + 1)).map fun j1 =>
        pRnd1 ((List.range (z2 + 1)).foldl (fun acc j2 =>
          let kv := listGetN (listGet [] (listGet [] k1MLit z2) m2) j2
          if kv = 0 then acc
          else acc + kv * listGetN (listGet [] (listGet [] e1r (j1 + j2)) (min j1 MCAP)) (min j2 MCAP)) 0) :=
    ts1_fast_eq z1 z2 m2 hz2 hm2 e1r
  have htI :
      ((List.range (z1 + 1)).map fun j1 =>
        (foldCapI2Fast (j1 - min j1 MCAP) (listGet [] e2rC (min j1 MCAP))
          (listGet [] (listGet [] capIFlatLit z2) m2) (List.replicate (z1 - j1 + 1) 0)).map pRnd1) =
      ((List.range (z1 + 1)).map fun j1 =>
        (((List.range (z2 + 1)).foldl (fun aI j2 =>
          let m20 := listGetN (listGet [] (listGet [] (listGet [] capK1MLit z2) m2) j2) 0
          if m20 = 0 then aI
          else axpyNat m20 aI ((listGet [] (listGet [] (listGet [] e2r (min j1 MCAP)) (min j2 MCAP)) (j1 - min j1 MCAP)).drop (j2 - min j2 MCAP)))
          (List.replicate (z1 - j1 + 1) 0)).map pRnd1,
        (subNatList (listGet [] (computeS2BaseM16 z1 z2 e2r) j1)
          ((List.range (z2 + 1)).foldl (fun aD j2 =>
            match listGet [] (listGet [] (listGet [] deltaCapK1MLit z2) m2) j2 with
            | [] => aD
            | sp => axpyK1Sparse (j2 - min j2 MCAP) (listGet [] (listGet [] e2r (min j1 MCAP)) (min j2 MCAP)) (j1 - min j1 MCAP) sp aD)
            (List.replicate (z1 - j1 + 1) 0))).map pRnd1)).map Prod.fst := by
    rw [List.map_map]
    apply List.map_congr_left; intro j1 _
    dsimp only [Function.comp_def]
    apply congrArg (List.map pRnd1)
    exact foldCapI2Fast_eq z2 m2 (j1 - min j1 MCAP) (min j1 MCAP) hz2 hm2 h _
  have htII :
      (if (listGet [] (listGet [] delCapGapLit z2) m2).isEmpty = true then
        if Nat.beq m2 0 = true then
          (List.range (z1 + 1)).map fun j1 => List.replicate (z1 - j1 + 1) 0
        else baseIIRnd
      else
        (List.range (z1 + 1)).map fun j1 =>
          let accD := foldDel2Fast (j1 - min j1 MCAP) (listGet [] e2rC (min j1 MCAP))
            (listGet [] (listGet [] delCapGapLit z2) m2) (List.replicate (z1 - j1 + 1) 0)
          (if Nat.beq m2 0 = true then accD else subNatList (listGet [] baseII j1) accD).map pRnd1) =
      ((List.range (z1 + 1)).map fun j1 =>
        (((List.range (z2 + 1)).foldl (fun aI j2 =>
          let m20 := listGetN (listGet [] (listGet [] (listGet [] capK1MLit z2) m2) j2) 0
          if m20 = 0 then aI
          else axpyNat m20 aI ((listGet [] (listGet [] (listGet [] e2r (min j1 MCAP)) (min j2 MCAP)) (j1 - min j1 MCAP)).drop (j2 - min j2 MCAP)))
          (List.replicate (z1 - j1 + 1) 0)).map pRnd1,
        (subNatList (listGet [] (computeS2BaseM16 z1 z2 e2r) j1)
          ((List.range (z2 + 1)).foldl (fun aD j2 =>
            match listGet [] (listGet [] (listGet [] deltaCapK1MLit z2) m2) j2 with
            | [] => aD
            | sp => axpyK1Sparse (j2 - min j2 MCAP) (listGet [] (listGet [] e2r (min j1 MCAP)) (min j2 MCAP)) (j1 - min j1 MCAP) sp aD)
            (List.replicate (z1 - j1 + 1) 0))).map pRnd1)).map Prod.snd := by
    rw [List.map_map]
    by_cases hemp : (listGet [] (listGet [] delCapGapLit z2) m2).isEmpty = true
    · simp only [hemp, ↓reduceIte]
      have hnil : listGet [] (listGet [] delCapGapLit z2) m2 = [] := List.isEmpty_iff.mp hemp
      by_cases hm0 : m2 = 0
      · subst hm0
        simp only [Nat.beq_refl, ↓reduceIte]
        apply List.map_congr_left; intro j1 hj1
        have hj1' : j1 < z1 + 1 := List.mem_range.mp hj1
        dsimp only [Function.comp_def]
        have hf0 := foldDel2Fast_eq_m2_zero z1 z2 j1 hz2 hj1' h
        dsimp only at hf0
        rw [hnil, foldDel2Fast] at hf0
        rw [← hf0]
        rw [List.map_replicate, pRnd1_zero]
      · have hb0 : Nat.beq m2 0 = false := by
          cases hc : Nat.beq m2 0
          · rfl
          · exact absurd (Nat.beq_eq.mp hc) hm0
        simp only [hb0, ↓reduceIte, Bool.false_eq_true]
        change (baseII.map (·.map pRnd1)) = _
        rw [hbase]
        have hmap_base : (computeS2BaseM16 z1 z2 e2r).map (·.map pRnd1) =
            (List.range (z1 + 1)).map fun j1 => (listGet [] (computeS2BaseM16 z1 z2 e2r) j1).map pRnd1 := by
          unfold computeS2BaseM16
          rw [List.map_map]
          apply List.map_congr_left; intro j1 hj1
          dsimp only [Function.comp_def]
          rw [listGet_map_range [] _ _ (List.mem_range.mp hj1)]
        rw [hmap_base]
        apply List.map_congr_left; intro j1 hj1
        have hj1' : j1 < z1 + 1 := List.mem_range.mp hj1
        dsimp only [Function.comp_def]
        have hfpos := foldDel2Fast_eq_m2_pos z2 m2 (j1 - min j1 MCAP) (min j1 MCAP) hz2 hm2 hm0 h (List.replicate (z1 - j1 + 1) 0)
        rw [hnil, foldDel2Fast] at hfpos
        rw [← hfpos, subNatList_zero_right]
        intro i
        by_cases hi : i < z1 - j1 + 1
        · exact listGetN_replicate _ _ _ hi
        · exact listGetN_oob _ (by rw [List.length_replicate]; omega)
    · simp only [hemp]
      apply List.map_congr_left; intro j1 hj1
      have hj1' : j1 < z1 + 1 := List.mem_range.mp hj1
      dsimp only [Function.comp_def]
      by_cases hm0 : m2 = 0
      · subst hm0
        simp only [Nat.beq_refl, ↓reduceIte]
        apply congrArg (List.map pRnd1)
        exact foldDel2Fast_eq_m2_zero z1 z2 j1 hz2 hj1' h
      · have hb0 : Nat.beq m2 0 = false := by
          cases hc : Nat.beq m2 0
          · rfl
          · exact absurd (Nat.beq_eq.mp hc) hm0
        simp only [hb0, ↓reduceIte, Bool.false_eq_true, hbase]
        apply congrArg (List.map pRnd1)
        apply congrArg (subNatList (listGet [] (computeS2BaseM16 z1 z2 e2r) j1))
        exact foldDel2Fast_eq_m2_pos z2 m2 (j1 - min j1 MCAP) (min j1 MCAP) hz2 hm2 hm0 h _
  rw [hts1, htI, htII]
  rfl

private theorem list_map_const_eq_replicate {α β : Type} (l : List α) (v : β) (f : α → β)
    (hf : ∀ x ∈ l, f x = v) : l.map f = List.replicate l.length v := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, List.length_cons, List.replicate_succ]
    rw [hf a (List.mem_cons_self ..), ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))]

private theorem stepV2SliceV2_eq {q : Nat} (hq : q ≤ Q_PAIR) {e1L : List (List (List (List Nat)))}
    {e2LC e2L : List (List (List (List (List Nat))))} (h : E2LayersCompat e2LC e2L)
    (z1Lo len : Nat) (hSlice : z1Lo + len ≤ q / 2 + 1) :
    stepV2SliceV2 q e1L e2LC z1Lo len = stepV2SliceOpt q e1L e2L z1Lo len := by
  unfold stepV2SliceV2 stepV2SliceOpt
  apply List.map_congr_left; intro z1 hz1
  have hz1_lt : z1 < z1Lo + len := by
    have hmem := List.mem_range'.mp hz1
    omega
  by_cases hz0 : (Nat.beq z1 0 && Nat.blt 0 zZeroLimit) = true
  · simp only [hz0, ↓reduceIte]
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hz0
    rcases hz0 with ⟨rfl, hz0le⟩
    simp only [Nat.mul_zero, Nat.sub_zero, Nat.zero_add]
    apply List.map_congr_left; intro z2 _
    symm
    refine (list_map_const_eq_replicate (List.range (min z2 MCAP + 1)) [0] _ ?_).trans (by rw [List.length_range])
    intro m2 hm2
    have hm2' := List.mem_range.mp hm2
    have hm1 : (if (0 : Nat) = z2 then m2 else min 0 MCAP) = 0 := by
      split
      · rename_i h0z; subst h0z; simp at hm2'; omega
      · simp
    rw [hm1]
    simp only [Nat.zero_add, List.range_one, List.map_cons, List.map_nil]
    apply congrArg (fun x => [x])
    exact evalS2OptMid_zero_m1 0 hz0le _ _ _
  · rw [if_neg hz0]
    apply List.map_congr_left; intro dz hdz
    have hdz' : dz < q - 2 * z1 + 1 := List.mem_range.mp hdz
    have hz2Q : z1 + dz ≤ Q_PAIR := by omega
    have he2r : E2Compat (listGet [] e2LC (q - z1 - (z1 + dz))) (listGet [] e2L (q - z1 - (z1 + dz))) :=
      h.2 (q - z1 - (z1 + dz))
    apply List.map_congr_left; intro m2 hm2
    have hm2' : m2 ≤ min (z1 + dz) MCAP := Nat.lt_succ_iff.mp (List.mem_range.mp hm2)
    have hm1Max_eq : (if Nat.beq z1 (z1 + dz) = true then m2 else min z1 MCAP) =
        (if z1 = z1 + dz then m2 else min z1 MCAP) := by
      by_cases heq : z1 = z1 + dz
      · rw [if_pos heq, if_pos (Nat.beq_eq.mpr heq)]
      · rw [if_neg heq, if_neg (by rw [Nat.beq_eq]; exact heq)]
    rw [hm1Max_eq]
    by_cases hm2z : (Nat.beq m2 0 && Nat.blt (z1 + dz) zZeroLimit) = true
    · simp only [hm2z, ↓reduceIte]
      simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hm2z
      rcases hm2z with ⟨rfl, hz2le⟩
      set m1Max := if z1 = z1 + dz then 0 else min z1 MCAP
      have hrun := runEvalCellFast_eq z1 (z1 + dz) 0 m1Max hz2Q (Nat.zero_le _)
        (listGet [] e1L (q - z1 - (z1 + dz))) he2r
      dsimp only at hrun
      rw [← hrun]
      unfold runEvalCellFast
      rw [evalS2Fast_eq]
      have hk1_0 : ∀ j, listGetN (listGet [] (listGet [] k1MLit (z1 + dz)) 0) j = 0 :=
        list_all_zero_getN (zZeroLimit_k1_zero hz2le)
      have hcap_0 : ∀ j k, listGetN (listGet [] (listGet [] (listGet [] capK1MLit (z1 + dz)) 0) j) k = 0 :=
        list2_all_zero_getN (zZeroLimit_cap_zero hz2le)
      have hts1_z : ∀ i, listGetN ((buildE1Mat z1 (z1 + dz) (listGet [] e1L (q - z1 - (z1 + dz)))).map
          (fun row => pRnd1 (dotNat (listGet [] (listGet [] k1MLit (z1 + dz)) 0) row))) i = 0 := by
        intro i
        have hdot0 : ∀ row, pRnd1 (dotNat (listGet [] (listGet [] k1MLit (z1 + dz)) 0) row) = 0 := fun row => by
          rw [dotNat_eq_of_zero_left _ row hk1_0, pRnd1_zero]
        have hrep : (buildE1Mat z1 (z1 + dz) (listGet [] e1L (q - z1 - (z1 + dz)))).map
            (fun row => pRnd1 (dotNat (listGet [] (listGet [] k1MLit (z1 + dz)) 0) row)) =
            List.replicate (buildE1Mat z1 (z1 + dz) (listGet [] e1L (q - z1 - (z1 + dz)))).length 0 :=
          list_map_const_eq_replicate _ 0 _ (fun r _ => hdot0 r)
        rw [hrep]
        by_cases hi : i < (buildE1Mat z1 (z1 + dz) (listGet [] e1L (q - z1 - (z1 + dz)))).length
        · exact listGetN_replicate _ _ _ hi
        · exact listGetN_oob _ (by rw [List.length_replicate]; omega)
      have hcapIFlat_nil : listGet [] (listGet [] capIFlatLit (z1 + dz)) 0 = [] := by
        rw [capIFlatLit_eq hz2Q]
        unfold buildCapIFlat_z
        rw [listGet_map_range [] _ _ (Nat.zero_lt_succ _)]
        have hfm : ∀ ls : List Nat, (ls.filterMap fun j =>
            let v := listGetN (listGet [] (listGet [] (listGet [] capK1MLit (z1 + dz)) 0) j) 0
            if v = 0 then none else some (j, v)) = [] := by
          intro ls; induction ls with
          | nil => rfl
          | cons j rest ih => simp only [List.filterMap_cons, hcap_0 j 0, ↓reduceIte, ih]
        exact hfm _
      have htI_z : ∀ i j, listGetN (listGet [] ((List.range (z1 + 1)).map fun j1 =>
          (foldCapI2Fast (j1 - min j1 MCAP) (listGet [] (listGet [] e2LC (q - z1 - (z1 + dz))) (min j1 MCAP))
            (listGet [] (listGet [] capIFlatLit (z1 + dz)) 0) (List.replicate (z1 - j1 + 1) 0)).map pRnd1) i) j = 0 := by
        intro i j
        rw [hcapIFlat_nil]
        by_cases hi : i < z1 + 1
        · rw [listGet_map_range [] _ _ hi, foldCapI2Fast, List.map_replicate, pRnd1_zero]
          by_cases hj : j < z1 - i + 1
          · exact listGetN_replicate _ _ _ hj
          · exact listGetN_oob _ (by rw [List.length_replicate]; omega)
        · rw [listGet_oob [] _ (by rw [List.length_map, List.length_range]; omega)]; rfl
      have hdel_nil : listGet [] (listGet [] delCapGapLit (z1 + dz)) 0 = [] := by
        have hdec := delCapGapLit_eq hz2Q
        have hlen : (listGet [] delCapGapLit (z1 + dz)).length = min (z1 + dz) MCAP + 1 := by
          have hl := congrArg List.length hdec
          unfold buildDelCapDecoded_z at hl
          rw [List.length_map, List.length_map, List.length_range] at hl
          exact hl
        have hrow : (listGet [] (listGet [] delCapGapLit (z1 + dz)) 0).map (fun (j, sp) => (j, decodeGaps 1 sp)) =
            listGet [] (buildDelCapDecoded_z (z1 + dz)) 0 := by
          rw [← hdec, listGet_map [] [] _ _ (by omega)]
        unfold buildDelCapDecoded_z at hrow
        rw [listGet_map_range [] _ _ (Nat.zero_lt_succ _)] at hrow
        simp only [↓reduceIte] at hrow
        have hfm : ∀ ls : List Nat, (ls.filterMap fun j =>
            let sp := (List.range' 1 (z1 + dz - j)).filterMap fun k1 =>
              let v := listGetN (listGet [] (listGet [] (listGet [] capK1MLit (z1 + dz)) 0) j) k1
              if v = 0 then none else some (k1, v)
            if sp.isEmpty then none else some (j, sp)) = [] := by
          intro ls; induction ls with
          | nil => rfl
          | cons j rest ih =>
            have hsp0 : ∀ ks : List Nat, (ks.filterMap fun k1 =>
                let v := listGetN (listGet [] (listGet [] (listGet [] capK1MLit (z1 + dz)) 0) j) k1
                if v = 0 then none else some (k1, v)) = [] := by
              intro ks; induction ks with
              | nil => rfl
              | cons k restk ihk => simp only [List.filterMap_cons, hcap_0 j k, ↓reduceIte, ihk]
            simp only [List.filterMap_cons, hsp0, List.isEmpty_nil, ↓reduceIte, ih]
        rw [hfm] at hrow
        exact List.map_eq_nil_iff.mp hrow
      have htII_z : ∀ i j, listGetN (listGet [] (if (listGet [] (listGet [] delCapGapLit (z1 + dz)) 0).isEmpty = true then
          if Nat.beq 0 0 = true then
            (List.range (z1 + 1)).map fun j1 => List.replicate (z1 - j1 + 1) 0
          else (computeS2BaseFast z1 (z1 + dz) (listGet [] e2LC (q - z1 - (z1 + dz)))).map (·.map pRnd1)
        else
          (List.range (z1 + 1)).map fun j1 =>
            let accD := foldDel2Fast (j1 - min j1 MCAP) (listGet [] (listGet [] e2LC (q - z1 - (z1 + dz))) (min j1 MCAP))
              (listGet [] (listGet [] delCapGapLit (z1 + dz)) 0) (List.replicate (z1 - j1 + 1) 0)
            (if Nat.beq 0 0 = true then accD else subNatList (listGet [] (computeS2BaseFast z1 (z1 + dz) (listGet [] e2LC (q - z1 - (z1 + dz)))) j1) accD).map pRnd1) i) j = 0 := by
        intro i j
        rw [hdel_nil]
        simp only [List.isEmpty_nil, Nat.beq_refl, ↓reduceIte]
        by_cases hi : i < z1 + 1
        · rw [listGet_map_range [] _ _ hi]
          by_cases hj : j < z1 - i + 1
          · exact listGetN_replicate _ _ _ hj
          · exact listGetN_oob _ (by rw [List.length_replicate]; omega)
        · rw [listGet_oob [] _ (by rw [List.length_map, List.length_range]; omega)]; rfl
      symm
      refine (list_map_const_eq_replicate (List.range (m1Max + 1)) 0 _ ?_).trans (by rw [List.length_range])
      intro m1 _
      exact evalS2OptMid_zero_args z1 m1 _ _ _ hts1_z htI_z htII_z
    · simp only [hm2z]
      exact runEvalCellFast_eq z1 (z1 + dz) m2 _ hz2Q hm2'
        (listGet [] e1L (q - z1 - (z1 + dz))) he2r

/-! ### 5b. Primitive-Nat Equivalence & Truncated Layer Compatibility -/

theorem buildE2LayersF_compat {e1 e2 : List (List (List (List Nat)))}
    (h : E2Compat e1 e2) (n : Nat) :
    E2LayersCompat (buildE2LayersF e1 n) (buildE2Layers e2 n) := by
  rw [buildE2LayersF_eq]; exact buildE2Layers_compat h n

def E1LayersTruncCompat (k : Nat) (l1 l2 : List (List (List (List Nat)))) : Prop :=
  ∀ rem ≤ k, listGet [] l1 rem = listGet [] l2 rem

def E2LayersTruncCompat (k : Nat) (l1 l2 : List (List (List (List (List Nat))))) : Prop :=
  ∀ rem ≤ k, E2Compat (listGet [] l1 rem) (listGet [] l2 rem)

theorem buildE1LayersF_trunc (cur : List (List (List Nat))) (k q : Nat) (hk : k ≤ q) :
    E1LayersTruncCompat k (buildE1LayersF cur k) (buildE1Layers cur q) := by
  rw [buildE1LayersF_eq]
  induction k generalizing cur q with
  | zero =>
    intro rem hrem
    have hr : rem = 0 := by omega
    subst hr
    cases q <;> rfl
  | succ k ih =>
    intro rem hrem
    cases q with
    | zero => omega
    | succ q' =>
      cases rem with
      | zero => rfl
      | succ r => exact ih (stepE1Layer cur) q' (by omega) r (by omega)

theorem buildE2LayersF_trunc {e1 e2 : List (List (List (List Nat)))}
    (h : E2Compat e1 e2) (k q : Nat) (hk : k ≤ q) :
    E2LayersTruncCompat k (buildE2LayersF e1 k) (buildE2Layers e2 q) := by
  rw [buildE2LayersF_eq]
  induction k generalizing e1 e2 q with
  | zero =>
    intro rem hrem
    have hr : rem = 0 := by omega
    subst hr
    cases q <;> exact h
  | succ k ih =>
    intro rem hrem
    cases q with
    | zero => omega
    | succ q' =>
      cases rem with
      | zero => exact h
      | succ r => exact ih (e2Compat_stepE2Layer h) q' (by omega) r (by omega)

private theorem axpyK1DenseF_eq (dj2 : Nat) (ws : List Nat) (rows : List (List Nat)) (acc : List Nat) :
    axpyK1DenseF dj2 ws rows acc = axpyK1Dense dj2 ws rows acc := by
  induction ws generalizing rows acc with
  | nil => rfl
  | cons w ws ih =>
    cases rows with
    | nil => rfl
    | cons row rows =>
      unfold axpyK1DenseF axpyK1Dense
      by_cases hw : w = 0
      · rw [if_pos (Nat.beq_eq.mpr hw), if_pos hw]; exact ih rows acc
      · rw [if_neg (by rw [Nat.beq_eq]; exact hw), if_neg hw, axpyNatF_eq, dropS_eq_drop]
        exact ih rows _

private theorem axpyK1GapSF_eq (dj2 : Nat) (rows : List (List Nat)) (sp : List (Nat × Nat)) (acc : List Nat) :
    axpyK1GapSF dj2 rows sp acc = axpyK1GapS dj2 rows sp acc := by
  induction sp generalizing rows acc with
  | nil => cases rows <;> rfl
  | cons kv rest ih =>
    cases rows with
    | nil => rfl
    | cons r rs =>
      rcases kv with ⟨dk, w⟩
      unfold axpyK1GapSF axpyK1GapS
      cases dropS dk (r :: rs) with
      | nil => rfl
      | cons row rows' =>
        simp only [axpyNatF_eq]
        exact ih rows' _

private theorem foldDel2FastF_eq (dj1 : Nat) (e2_j1 : List (List (List Nat)))
    (sp : List (Nat × List (Nat × Nat))) (acc : List Nat) :
    foldDel2FastF dj1 e2_j1 sp acc = foldDel2Fast dj1 e2_j1 sp acc := by
  induction sp generalizing acc with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨j2, s⟩
    unfold foldDel2FastF foldDel2Fast
    simp only [minNat_eq]
    cases listGet [] e2_j1 (min j2 MCAP) with
    | nil => exact ih acc
    | cons r rs =>
      simp only [axpyK1GapSF_eq]
      exact ih _

private theorem foldCapI2FastF_eq (dj1 : Nat) (e2_j1 : List (List (List Nat)))
    (sp : List (Nat × Nat)) (acc : List Nat) :
    foldCapI2FastF dj1 e2_j1 sp acc = foldCapI2Fast dj1 e2_j1 sp acc := by
  induction sp generalizing acc with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨j2, m20⟩
    unfold foldCapI2FastF foldCapI2Fast
    simp only [minNat_eq]
    cases listGet [] e2_j1 (min j2 MCAP) with
    | nil => exact ih acc
    | cons r rs =>
      simp only [axpyNatF_eq]
      exact ih _

private theorem list_foldl_congr {α β : Type} {f g : β → α → β} {l : List α} (b : β)
    (h : ∀ acc x, x ∈ l → f acc x = g acc x) : l.foldl f b = l.foldl g b := by
  induction l generalizing b with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [h b x (List.mem_cons_self ..)]
    exact ih _ (fun acc y hy => h acc y (List.mem_cons_of_mem _ hy))

private theorem computeS2BaseFastF_eq (z1 z2 : Nat) (e2r : List (List (List (List Nat)))) :
    computeS2BaseFastF z1 z2 e2r = computeS2BaseFast z1 z2 e2r := by
  unfold computeS2BaseFastF computeS2BaseFast
  apply List.map_congr_left; intro j1 _
  dsimp only
  simp only [minNat_eq]
  refine list_foldl_congr _ fun aII j2 _ => ?_
  cases listGet [] (listGet [] e2r (min j1 MCAP)) (min j2 MCAP) with
  | nil => rfl
  | cons _ _ => exact axpyK1DenseF_eq _ _ _ _

private theorem evalS2FastF_eq (z1 m1Max : Nat) (ts1 : List Nat) (tI tII : List (List Nat)) :
    evalS2FastF z1 m1Max ts1 tI tII = evalS2Fast z1 m1Max ts1 tI tII := by
  unfold evalS2FastF evalS2Fast
  apply List.map_congr_left; intro m1 _
  split
  · rfl
  · simp only [dotNatF_zero, dot2NatF_zero, pRnd1F_eq, cdiv16F_eq, pUnitLit_eq]
    change (if Nat.ble (cdiv (pRnd1 (dotNat (listGet [] (listGet [] k1MLit z1) m1) ts1) +
        15 * pRnd1 (dot2Nat (listGet [] (listGet [] capK1MLit z1) m1) tI +
          dot2Nat (listGet [] (listGet [] minK1MLit z1) m1) tII)) 16) PUNIT = true
      then cdiv (pRnd1 (dotNat (listGet [] (listGet [] k1MLit z1) m1) ts1) +
        15 * pRnd1 (dot2Nat (listGet [] (listGet [] capK1MLit z1) m1) tI +
          dot2Nat (listGet [] (listGet [] minK1MLit z1) m1) tII)) 16
      else PUNIT) =
      min PUNIT (cdiv (pRnd1 (dotNat (listGet [] (listGet [] k1MLit z1) m1) ts1) +
        15 * pRnd1 (dot2Nat (listGet [] (listGet [] capK1MLit z1) m1) tI +
          dot2Nat (listGet [] (listGet [] minK1MLit z1) m1) tII)) 16)
    generalize cdiv (pRnd1 (dotNat (listGet [] (listGet [] k1MLit z1) m1) ts1) +
        15 * pRnd1 (dot2Nat (listGet [] (listGet [] capK1MLit z1) m1) tI +
          dot2Nat (listGet [] (listGet [] minK1MLit z1) m1) tII)) 16 = v
    by_cases hv : v ≤ PUNIT
    · rw [if_pos (Nat.ble_eq.mpr hv), Nat.min_eq_right hv]
    · rw [if_neg (by rw [Nat.ble_eq]; exact hv), Nat.min_eq_left (by omega)]

private theorem runEvalCellFastF_eq (z1 z2 m2 m1Max : Nat) (baseII baseIIRnd : List (List Nat))
    (e1Mat : List (List Nat)) (e2r : List (List (List (List Nat)))) :
    runEvalCellFastF z1 z2 m2 m1Max baseII baseIIRnd e1Mat e2r =
      runEvalCellFast z1 z2 m2 m1Max baseII baseIIRnd e1Mat e2r := by
  unfold runEvalCellFastF runEvalCellFast
  rw [evalS2FastF_eq]
  have hts1 : e1Mat.map (fun row => pRnd1F (dotNatF 0 (listGet [] (listGet [] k1MLit z2) m2) row)) =
      e1Mat.map (fun row => pRnd1 (dotNat (listGet [] (listGet [] k1MLit z2) m2) row)) := by
    apply List.map_congr_left; intro row _
    rw [dotNatF_zero, pRnd1F_eq]
  have htI :
      ((List.range (Nat.add z1 1)).map fun j1 =>
        let j1c := minNat j1 MCAP
        (foldCapI2FastF (Nat.sub j1 j1c) (listGet [] e2r j1c)
          (listGet [] (listGet [] capIFlatLit z2) m2) (List.replicate (Nat.add (Nat.sub z1 j1) 1) 0)).map pRnd1F) =
      ((List.range (z1 + 1)).map fun j1 =>
        let j1c := min j1 MCAP
        (foldCapI2Fast (j1 - j1c) (listGet [] e2r j1c)
          (listGet [] (listGet [] capIFlatLit z2) m2) (List.replicate (z1 - j1 + 1) 0)).map pRnd1) := by
    apply List.map_congr_left; intro j1 _
    simp only [minNat_eq, foldCapI2FastF_eq]
    apply List.map_congr_left; intro x _; exact pRnd1F_eq x
  have htII :
      (if (listGet [] (listGet [] delCapGapLit z2) m2).isEmpty = true then
        if Nat.beq m2 0 = true then
          (List.range (Nat.add z1 1)).map fun j1 => List.replicate (Nat.add (Nat.sub z1 j1) 1) 0
        else baseIIRnd
      else
        (List.range (Nat.add z1 1)).map fun j1 =>
          let j1c := minNat j1 MCAP
          let accD := foldDel2FastF (Nat.sub j1 j1c) (listGet [] e2r j1c)
            (listGet [] (listGet [] delCapGapLit z2) m2) (List.replicate (Nat.add (Nat.sub z1 j1) 1) 0)
          (if Nat.beq m2 0 = true then accD else subNatListF (listGet [] baseII j1) accD).map pRnd1F) =
      (if (listGet [] (listGet [] delCapGapLit z2) m2).isEmpty = true then
        if Nat.beq m2 0 = true then
          (List.range (z1 + 1)).map fun j1 => List.replicate (z1 - j1 + 1) 0
        else baseIIRnd
      else
        (List.range (z1 + 1)).map fun j1 =>
          let j1c := min j1 MCAP
          let accD := foldDel2Fast (j1 - j1c) (listGet [] e2r j1c)
            (listGet [] (listGet [] delCapGapLit z2) m2) (List.replicate (z1 - j1 + 1) 0)
          (if Nat.beq m2 0 = true then accD else subNatList (listGet [] baseII j1) accD).map pRnd1) := by
    split
    · rfl
    · apply List.map_congr_left; intro j1 _
      simp only [minNat_eq, foldDel2FastF_eq, subNatListF_eq]
      apply List.map_congr_left; intro x _; exact pRnd1F_eq x
  dsimp only
  rw [hts1, htI, htII]

theorem stepVsFast_eq {q : Nat} {esL : List (List (List Nat))}
    {e2LC e2L : List (List (List (List (List Nat))))} (h : E2LayersCompat e2LC e2L) :
    stepVsFast q esL e2LC = stepVsOpt q esL e2L := by
  rw [← stepVsOpt_compat h]
  unfold stepVsFast stepVsOpt
  apply List.map_congr_left; intro z _
  simp only [minNat_eq]
  apply List.map_congr_left; intro m _
  simp only [dotNatF_zero, dot2NatF_zero, pRnd16F_eq]; rfl

private theorem stepV1UpFast_eq_v2 (q : Nat) (esL : List (List (List Nat)))
    (e2L : List (List (List (List (List Nat))))) :
    stepV1UpFast q esL e2L = stepV1UpV2 q esL e2L := by
  unfold stepV1UpFast stepV1UpV2
  rw [pow16Lit_eq]
  apply List.map_congr_left; intro z _
  simp only [minNat_eq]
  apply List.map_congr_left; intro m1 _
  apply List.map_congr_left; intro dm _
  have hcond : Nat.ble (Nat.add m1 (Nat.add m1 dm)) z = Nat.ble (m1 + (m1 + dm)) z := rfl
  rw [hcond]
  by_cases hle : Nat.ble (m1 + (m1 + dm)) z = true
  · rw [if_pos hle, if_pos hle]
    simp only [dotNatF_zero, dot2NatF_zero, pRnd16F_eq]
    have hcdiv : Nat.div (Nat.add (dotNat (listGet [] (listGet [] (listGet [] w1SameLit z) m1) dm)
        (listGet [] (diagEsOf q esL) z)) (Nat.sub (listGetN pow16Tbl z) 1)) (listGetN pow16Tbl z) =
      cdiv (dotNat (listGet [] (listGet [] (listGet [] w1SameLit z) m1) dm)
        (listGet [] (diagEsOf q esL) z)) (listGetN pow16Tbl z) := by
      unfold cdiv
      rcases Nat.eq_zero_or_pos (listGetN pow16Tbl z) with hz | hp
      · rw [hz]; change (_ + (0 - 1)) / 0 = _; simp
      · change (dotNat _ _ + (listGetN pow16Tbl z - 1)) / listGetN pow16Tbl z = _
        have heq : dotNat (listGet [] (listGet [] (listGet [] w1SameLit z) m1) dm) (listGet [] (diagEsOf q esL) z) +
            (listGetN pow16Tbl z - 1) =
            dotNat (listGet [] (listGet [] (listGet [] w1SameLit z) m1) dm) (listGet [] (diagEsOf q esL) z) +
            listGetN pow16Tbl z - 1 := by omega
        rw [heq]
    rw [hcdiv]
    rfl
  · rw [if_neg hle, if_neg hle]
    exact pUnitLit_eq

theorem stepV1UpFast_eq {q : Nat} (hq : q ≤ Q_PAIR) {esL : List (List (List Nat))}
    {e2LC e2L : List (List (List (List (List Nat))))} (h : E2LayersCompat e2LC e2L) :
    stepV1UpFast q esL e2LC = stepV1UpOpt q esL e2L := by
  rw [stepV1UpFast_eq_v2]; exact stepV1UpV2_eq hq h

private theorem stepV2SliceFast_eq_v2 (q : Nat) (e1L : List (List (List (List Nat))))
    (e2L : List (List (List (List (List Nat))))) (z1Lo len : Nat) :
    stepV2SliceFast q e1L e2L z1Lo len = stepV2SliceV2 q e1L e2L z1Lo len := by
  unfold stepV2SliceFast stepV2SliceV2
  apply List.map_congr_left; intro z1 _
  split
  · apply List.map_congr_left; intro z2 _; simp only [minNat_eq]
  · apply List.map_congr_left; intro dz _
    have hb : computeS2BaseFastF z1 (Nat.add z1 dz) (listGet [] e2L (Nat.sub (Nat.sub q z1) (Nat.add z1 dz))) =
        computeS2BaseFast z1 (z1 + dz) (listGet [] e2L (q - z1 - (z1 + dz))) :=
      computeS2BaseFastF_eq z1 (z1 + dz) _
    have hbr : (computeS2BaseFast z1 (z1 + dz) (listGet [] e2L (q - z1 - (z1 + dz)))).map (·.map pRnd1F) =
      (computeS2BaseFast z1 (z1 + dz) (listGet [] e2L (q - z1 - (z1 + dz)))).map (·.map pRnd1) := by
      apply List.map_congr_left; intro row _
      apply List.map_congr_left; intro x _; exact pRnd1F_eq x
    dsimp only
    rw [hb, hbr]
    simp only [minNat_eq]
    apply List.map_congr_left; intro m2 _
    have hm2c : (Nat.beq m2 0 && Nat.blt (Nat.add z1 dz) zZeroLimit) =
        (Nat.beq m2 0 && Nat.blt (z1 + dz) zZeroLimit) := rfl
    rw [hm2c]
    by_cases hm2z : (Nat.beq m2 0 && Nat.blt (z1 + dz) zZeroLimit) = true
    · rw [if_pos hm2z, if_pos hm2z]; rfl
    · rw [if_neg hm2z, if_neg hm2z]; exact runEvalCellFastF_eq _ _ _ _ _ _ _ _

theorem stepV2SliceFast_eq {q : Nat} (hq : q ≤ Q_PAIR) {e1L : List (List (List (List Nat)))}
    {e2LC e2L : List (List (List (List (List Nat))))} (h : E2LayersCompat e2LC e2L)
    (z1Lo len : Nat) (hSlice : z1Lo + len ≤ q / 2 + 1) :
    stepV2SliceFast q e1L e2LC z1Lo len = stepV2SliceOpt q e1L e2L z1Lo len := by
  rw [stepV2SliceFast_eq_v2]; exact stepV2SliceV2_eq hq h z1Lo len hSlice

private theorem e2Compat_refl (e : List (List (List (List Nat)))) : E2Compat e e :=
  ⟨rfl, fun _ => ⟨rfl, fun _ => Or.inl rfl⟩⟩

private theorem e2LayersCompat_refl (l : List (List (List (List (List Nat))))) : E2LayersCompat l l :=
  ⟨rfl, fun _ => e2Compat_refl _⟩

theorem stepV2SliceFast_eq_trunc {q z1Lo len k : Nat} (hq : q ≤ Q_PAIR)
    (hSlice : z1Lo + len ≤ q / 2 + 1) (hk : q - 2 * z1Lo ≤ k)
    {e1LC e1L : List (List (List (List Nat)))} (he1 : E1LayersTruncCompat k e1LC e1L)
    {e2LC e2L : List (List (List (List (List Nat))))} (he2 : E2LayersTruncCompat k e2LC e2L) :
    stepV2SliceFast q e1LC e2LC z1Lo len = stepV2SliceOpt q e1L e2L z1Lo len := by
  rw [stepV2SliceFast_eq_v2]
  have hprefix : stepV2SliceV2 q e1LC e2LC z1Lo len = stepV2SliceV2 q e1L e2L z1Lo len := by
    unfold stepV2SliceV2
    apply List.map_congr_left; intro z1 hz1
    have hz1_ge : z1Lo ≤ z1 := by
      have hm := List.mem_range'.mp hz1
      omega
    split
    · rfl
    · apply List.map_congr_left; intro dz hdz
      have hrem : q - z1 - (z1 + dz) ≤ k := by omega
      have h1 : listGet [] e1LC (q - z1 - (z1 + dz)) = listGet [] e1L (q - z1 - (z1 + dz)) := he1 _ hrem
      have h2 : E2Compat (listGet [] e2LC (q - z1 - (z1 + dz))) (listGet [] e2L (q - z1 - (z1 + dz))) := he2 _ hrem
      have hz2Q : z1 + dz ≤ Q_PAIR := by
        have hm := List.mem_range'.mp hz1
        have hd := List.mem_range.mp hdz
        omega
      dsimp only
      rw [h1]
      apply List.map_congr_left; intro m2 hm2
      have hm2' : m2 ≤ min (z1 + dz) MCAP := Nat.lt_succ_iff.mp (List.mem_range.mp hm2)
      split
      · rfl
      · have hrunC := runEvalCellFast_eq z1 (z1 + dz) m2 (if Nat.beq z1 (z1 + dz) = true then m2 else min z1 MCAP)
          hz2Q hm2' (listGet [] e1L (q - z1 - (z1 + dz))) h2
        have hrunRef := runEvalCellFast_eq z1 (z1 + dz) m2 (if Nat.beq z1 (z1 + dz) = true then m2 else min z1 MCAP)
          hz2Q hm2' (listGet [] e1L (q - z1 - (z1 + dz))) (e2Compat_refl (listGet [] e2L (q - z1 - (z1 + dz))))
        dsimp only at hrunC hrunRef
        exact hrunC.trans hrunRef.symm
  rw [hprefix]
  exact stepV2SliceV2_eq hq (e2LayersCompat_refl e2L) z1Lo len hSlice

/-! ### 6. Top-Level Stepper, Checkpoint & Root Equivalence Theorems -/

theorem stepCkptFast_eq {q : Nat} (hq : q ≤ Q_PAIR) (c : PairCkpt) :
    stepCkptFast q c = stepCkpt q (unpackCkpt q c) := by
  unfold stepCkptFast stepCkpt unpackCkpt
  dsimp only
  rw [buildEsLayersF_eq, buildE1LayersF_eq]
  have he2 := buildE2LayersF_compat (repackV2Compact_compat q c.v2Up) q
  congr 1
  · exact stepVsFast_eq he2
  · exact stepV1UpFast_eq hq he2
  · exact stepV2SliceFast_eq hq he2 0 (q / 2 + 1) (by omega)

theorem stepCkptFastState_eq {q : Nat} (hq : q ≤ Q_PAIR) (st : PairStateFast) :
    stepCkptFastState q st = stepCkpt q st := by
  unfold stepCkptFastState stepCkpt
  dsimp only
  rw [buildEsLayersF_eq, buildE1LayersF_eq]
  have he2 := buildE2LayersF_compat (compactE2_compat st.v2) q
  congr 1
  · exact stepVsFast_eq he2
  · exact stepV1UpFast_eq hq he2
  · exact stepV2SliceFast_eq hq he2 0 (q / 2 + 1) (by omega)

theorem iterCkptFast_eq {q : Nat} (hq : q ≤ Q_PAIR) (k : Nat) (c : PairCkpt) :
    unpackCkpt q (iterCkptFast q k c) = iterMidOpt q k (unpackCkpt q c) := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih =>
    simp only [iterCkptFast, iterMidOpt]
    rw [ih, stepCkptFast_eq hq c]
    rfl

theorem iterCkptFastFromInit_eq {q : Nat} (hq : q ≤ Q_PAIR) (k : Nat) :
    unpackCkpt q (iterCkptFastFromInit q k) = iterMidOpt q (k + 1) (initPairStateFast q) := by
  unfold iterCkptFastFromInit
  rw [iterCkptFast_eq hq k, stepCkptFastState_eq hq]
  have h1 : k + 1 = 1 + k := Nat.add_comm k 1
  rw [h1, iterMidOpt_add, iterMidOpt_one, stepPairOpt]

private theorem computeS2Opt0_compat (z1 z2 : Nat) (e1r : List (List (List Nat)))
    {e2rC e2r : List (List (List (List Nat)))} (h : E2Compat e2rC e2r) :
    computeS2Opt0 z1 z2 e1r e2rC = computeS2Opt0 z1 z2 e1r e2r := by
  unfold computeS2Opt0
  dsimp only
  congr 1
  have hpairs :
      ((List.range (z1 + 1)).map fun j1 =>
        let j1c := min j1 MCAP
        let dj1 := j1 - j1c
        let lenK2 := z1 - j1 + 1
        let e2_j1 := listGet [] e2rC j1c
        let init := List.replicate lenK2 0
        let (accI, accII) := (List.range (z2 + 1)).foldl (fun (aI, aII) j2 =>
          let j2c := min j2 MCAP
          let dj2 := j2 - j2c
          let tri := listGet [] e2_j1 j2c
          let cap2j := listGet [] (listGet [] capK10DiagLit z2) j2
          let m20 := listGetN cap2j 0
          let aI' := if m20 = 0 then aI else axpyNat m20 aI ((listGet [] tri dj1).drop dj2)
          let aII' := axpyK1Dense dj2 (cap2j.drop 1) (tri.drop (dj1 + 1)) aII
          (aI', aII')) (init, init)
        (accI.map pRnd1, accII.map pRnd1)) =
      ((List.range (z1 + 1)).map fun j1 =>
        let j1c := min j1 MCAP
        let dj1 := j1 - j1c
        let lenK2 := z1 - j1 + 1
        let e2_j1 := listGet [] e2r j1c
        let init := List.replicate lenK2 0
        let (accI, accII) := (List.range (z2 + 1)).foldl (fun (aI, aII) j2 =>
          let j2c := min j2 MCAP
          let dj2 := j2 - j2c
          let tri := listGet [] e2_j1 j2c
          let cap2j := listGet [] (listGet [] capK10DiagLit z2) j2
          let m20 := listGetN cap2j 0
          let aI' := if m20 = 0 then aI else axpyNat m20 aI ((listGet [] tri dj1).drop dj2)
          let aII' := axpyK1Dense dj2 (cap2j.drop 1) (tri.drop (dj1 + 1)) aII
          (aI', aII')) (init, init)
        (accI.map pRnd1, accII.map pRnd1)) := by
    apply List.map_congr_left; intro j1 _
    have hfold : ∀ (js : List Nat) (acc : List Nat × List Nat),
        js.foldl (fun (aI, aII) j2 =>
          let j2c := min j2 MCAP
          let dj2 := j2 - j2c
          let tri := listGet [] (listGet [] e2rC (min j1 MCAP)) j2c
          let cap2j := listGet [] (listGet [] capK10DiagLit z2) j2
          let m20 := listGetN cap2j 0
          (if m20 = 0 then aI else axpyNat m20 aI ((listGet [] tri (j1 - min j1 MCAP)).drop dj2),
           axpyK1Dense dj2 (cap2j.drop 1) (tri.drop (j1 - min j1 MCAP + 1)) aII)) acc =
        js.foldl (fun (aI, aII) j2 =>
          let j2c := min j2 MCAP
          let dj2 := j2 - j2c
          let tri := listGet [] (listGet [] e2r (min j1 MCAP)) j2c
          let cap2j := listGet [] (listGet [] capK10DiagLit z2) j2
          let m20 := listGetN cap2j 0
          (if m20 = 0 then aI else axpyNat m20 aI ((listGet [] tri (j1 - min j1 MCAP)).drop dj2),
           axpyK1Dense dj2 (cap2j.drop 1) (tri.drop (j1 - min j1 MCAP + 1)) aII)) acc := by
      intro js; induction js with
      | nil => intro acc; rfl
      | cons j2 rest ih =>
        intro ⟨aI, aII⟩
        simp only [List.foldl_cons]
        have htri := (h.2 (min j1 MCAP)).2 (min j2 MCAP)
        rcases htri with heq | ⟨hemp, hz⟩
        · rw [heq]; exact ih _
        · rw [hemp]
          have h1 : (if listGetN (listGet [] (listGet [] capK10DiagLit z2) j2) 0 = 0 then aI
              else axpyNat (listGetN (listGet [] (listGet [] capK10DiagLit z2) j2) 0) aI
                ((listGet [] ([] : List (List Nat)) (j1 - min j1 MCAP)).drop (j2 - min j2 MCAP))) =
            (if listGetN (listGet [] (listGet [] capK10DiagLit z2) j2) 0 = 0 then aI
              else axpyNat (listGetN (listGet [] (listGet [] capK10DiagLit z2) j2) 0) aI
                ((listGet [] (listGet [] (listGet [] e2r (min j1 MCAP)) (min j2 MCAP)) (j1 - min j1 MCAP)).drop (j2 - min j2 MCAP))) := by
            split
            · rfl
            · rw [axpyNat_zero_row _ aI _ (fun _ => by simp [listGet, listGetN]),
                  axpyNat_zero_row _ aI _ (fun k => by rw [listGetN_drop]; exact hz _ _)]
          have h2 : axpyK1Dense (j2 - min j2 MCAP) ((listGet [] (listGet [] capK10DiagLit z2) j2).drop 1)
              (([] : List (List Nat)).drop (j1 - min j1 MCAP + 1)) aII =
            axpyK1Dense (j2 - min j2 MCAP) ((listGet [] (listGet [] capK10DiagLit z2) j2).drop 1)
              ((listGet [] (listGet [] e2r (min j1 MCAP)) (min j2 MCAP)).drop (j1 - min j1 MCAP + 1)) aII := by
            rw [axpyK1Dense_zero_tri _ _ _ _ (fun _ _ => by simp [listGet, listGetN]),
                axpyK1Dense_zero_tri _ _ _ _ (fun i k => by rw [listGet_drop]; exact hz _ _)]
          rw [h1, h2]; exact ih _
    dsimp only
    rw [hfold]
  rw [hpairs]

private theorem step0AndRoot_diff_compat (q : Nat) (m16q : List (List Nat))
    (e1L : List (List (List (List Nat)))) {e2LC e2L : List (List (List (List (List Nat))))}
    (he2 : E2LayersCompat e2LC e2L) (z1s : List Nat) (acc : Nat) :
    z1s.foldl (fun acc1 z1 =>
      let m16z1 := listGet [] m16q z1
      (List.range (q - 2 * z1 + 1)).foldl (fun acc2 dz =>
        let z2 := z1 + dz
        let rem := q - z1 - z2
        let e1r := listGet [] e1L rem
        let e2r := listGet [] e2LC rem
        let (ts1, tI, tII) := computeS2Opt0 z1 z2 e1r e2r
        let v2Val := evalS2Opt0 z1 ts1 tI tII
        let pm := listGetN m16z1 z2
        let mult := if z1 = z2 then 1 else 2
        acc2 + mult * pm * v2Val) acc1) acc =
    z1s.foldl (fun acc1 z1 =>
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
        acc2 + mult * pm * v2Val) acc1) acc := by
  refine list_foldl_congr acc fun acc1 z1 _ => ?_
  refine list_foldl_congr acc1 fun acc2 dz _ => ?_
  dsimp only
  rw [computeS2Opt0_compat z1 (z1 + dz) _ (he2.2 (q - z1 - (z1 + dz)))]

theorem step0AndRootFast_eq {q : Nat} (c : PairCkpt) :
    step0AndRootFast q c = step0AndRootOpt q (unpackCkpt q c) := by
  unfold step0AndRootFast step0AndRootOpt unpackCkpt
  dsimp only
  rw [buildEsLayersF_eq, buildE1LayersF_eq, pRnd16F_eq]
  have he2 := buildE2LayersF_compat (repackV2Compact_compat q c.v2Up) q
  have hdE2 : diagE2Of q (buildE2LayersF (repackV2Compact q c.v2Up) q) =
      diagE2Of q (buildE2Layers (repackV2 q c.v2Up) q) := diagE2Of_compat he2
  have hb16 : listGet [] b16ExactLit q = listGet [] b16ExactTbl q := congrArg (fun t => listGet [] t q) b16ExactLit_eq
  have hm16 : listGet [] m16ExactLit q = listGet [] m16ExactTbl q := congrArg (fun t => listGet [] t q) m16ExactLit_eq
  have hsSame :
      (List.range (Nat.add q 1)).foldl (fun acc z =>
        let sS := dotNatF 0 (listGet [] k20DiagLit z) (listGet [] (diagEsOf q (buildEsLayers c.vs q)) z)
        let sD := dot2NatF 0 (listGet [] wVsDiff0DiagLit z)
          (listGet [] (diagE2Of q (buildE2LayersF (repackV2Compact q c.v2Up) q)) z)
        let vsVal := pRnd16F (Nat.add sS (Nat.mul 15 sD))
        Nat.add acc (Nat.mul (listGetN (listGet [] b16ExactLit q) z) vsVal)) 0 =
      (List.range (q + 1)).foldl (fun acc z =>
        let sS := dotNat (listGet [] k20DiagLit z) (listGet [] (diagEsOf q (buildEsLayers c.vs q)) z)
        let sD := dot2Nat (listGet [] wVsDiff0DiagLit z)
          (listGet [] (diagE2Of q (buildE2Layers (repackV2 q c.v2Up) q)) z)
        let vsVal := min PUNIT (cdiv (sS + 15 * sD) (16 * PUNIT))
        acc + listGetN (listGet [] b16ExactTbl q) z * vsVal) 0 := by
    refine list_foldl_congr 0 fun acc z _ => ?_
    rw [hdE2, hb16]
    simp only [dotNatF_zero, dot2NatF_zero, pRnd16F_eq]; rfl
  have hsDiff :
      (List.range (Nat.add (Nat.div q 2) 1)).foldl (fun acc1 z1 =>
        let m16z1 := listGet [] (listGet [] m16ExactLit q) z1
        (List.range (Nat.add (Nat.sub q (Nat.mul 2 z1)) 1)).foldl (fun acc2 dz =>
          let z2 := Nat.add z1 dz
          let rem := Nat.sub (Nat.sub q z1) z2
          let e1r := listGet [] (buildE1Layers (symmV1 q c.v1Up) q) rem
          let e2r := listGet [] (buildE2LayersF (repackV2Compact q c.v2Up) q) rem
          let (ts1, tI, tII) := computeS2Opt0 z1 z2 e1r e2r
          let v2Val := evalS2Opt0 z1 ts1 tI tII
          let pm := listGetN m16z1 z2
          let mult := if Nat.beq z1 z2 then 1 else 2
          Nat.add acc2 (Nat.mul (Nat.mul mult pm) v2Val)) acc1) 0 =
      (List.range (q / 2 + 1)).foldl (fun acc1 z1 =>
        let m16z1 := listGet [] (listGet [] m16ExactTbl q) z1
        (List.range (q - 2 * z1 + 1)).foldl (fun acc2 dz =>
          let z2 := z1 + dz
          let rem := q - z1 - z2
          let e1r := listGet [] (buildE1Layers (symmV1 q c.v1Up) q) rem
          let e2r := listGet [] (buildE2Layers (repackV2 q c.v2Up) q) rem
          let (ts1, tI, tII) := computeS2Opt0 z1 z2 e1r e2r
          let v2Val := evalS2Opt0 z1 ts1 tI tII
          let pm := listGetN m16z1 z2
          let mult := if z1 = z2 then 1 else 2
          acc2 + mult * pm * v2Val) acc1) 0 := by
    rw [hm16]
    have hstep := step0AndRoot_diff_compat q (listGet [] m16ExactTbl q) (buildE1Layers (symmV1 q c.v1Up) q) he2
      (List.range (q / 2 + 1)) 0
    rw [← hstep]
    refine list_foldl_congr 0 fun acc1 z1 _ => ?_
    refine list_foldl_congr acc1 fun acc2 dz _ => ?_
    dsimp only
    have hbeq : Nat.beq z1 (Nat.add z1 dz) = Nat.beq z1 (z1 + dz) := rfl
    rw [hbeq]
    by_cases heq : z1 = z1 + dz
    · rw [if_pos (Nat.beq_eq.mpr heq), if_pos heq]; rfl
    · rw [if_neg (by rw [Nat.beq_eq]; exact heq), if_neg heq]; rfl
  rw [hsSame, hsDiff]; rfl

theorem runPairFast_eq {q : Nat} (hq : q ≤ Q_PAIR) :
    runPairFast q = pairDPVal q := by
  unfold runPairFast
  rw [step0AndRootFast_eq, iterCkptFastFromInit_eq hq 9]
  exact runPairOpt_eq hq

end Proofs

end ShrincsGolfCandidate.M167_2832.PairDPFastV2

