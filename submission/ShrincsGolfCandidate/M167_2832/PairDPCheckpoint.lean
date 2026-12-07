import ShrincsGolfCandidate.M167_2832.PairDPTablesLit

/-!
# `M167_2832` Transparent Chunked Checkpointing Helpers for `PairDPReplay` (`PairDPCheckpoint.lean`)

Provides exact `rfl`-level decompositions of `stepPairMidCached` into independent `vs`, `v1`,
and `v2Upper` row chunks plus `extractV2UpperRow` / `repackV2` (zero extra `v2Upper` literals!)
and `pairDPVal_of_ten_steps` / `pairDPVal_of_runLit`, with ZERO edits to `PairDPKernel.lean`
or `PairDPBridge.lean`.
-/

namespace ShrincsGolfCandidate.M167_2832.PairDPCheckpoint

open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPLocalData (Q_PAIR MCAP)
open ShrincsGolfCandidate.M167_2832.PairDPTablesLit (pairTablesLit buildPairTables_eq_lit)

/-! ### 1. Boolean Equality for `PairStateFast` -/

def eqPairStateFast (a b : PairStateFast) : Bool :=
  a.vs == b.vs && a.v1 == b.v1 && a.v2 == b.v2

theorem eqPairStateFast_eq {a b : PairStateFast} (h : eqPairStateFast a b = true) : a = b := by
  cases a; cases b
  unfold eqPairStateFast at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨h1, h2⟩, h3⟩
  simp only [h1, h2, h3]

/-! ### 2. Transparent Row / Chunk Evaluators Matching `stepPairMidCached` by `rfl` -/

def stepVsRow (q : Nat) (tbl : PairTables) (esL : List (List (List Nat)))
    (e2L : List (List (List (List (List Nat))))) (z : Nat) : List Nat :=
  let rem := q - z
  let esr := listGet [] esL rem
  let e2r := listGet [] e2L rem
  let k2z := listGet [] tbl.k2M z
  let sqSz := listGet [] tbl.sqSM z
  (List.range (min z MCAP + 1)).map fun m =>
    stepVsCellFast z (listGet [] k2z m) (listGet [] sqSz m) esr e2r

def stepVsChunk (q : Nat) (tbl : PairTables) (st : PairStateFast) (zs : List Nat) :
    List (List Nat) :=
  let esL := buildEsLayers st.vs q
  let e2L := buildE2Layers st.v2 q
  zs.map (stepVsRow q tbl esL e2L)

def stepV1Row (q : Nat) (tbl : PairTables) (esL : List (List (List Nat)))
    (e2L : List (List (List (List (List Nat))))) (z : Nat) : List (List Nat) :=
  let rem := q - z
  let esr := listGet [] esL rem
  let e2r := listGet [] e2L rem
  let upper := (List.range (min z MCAP + 1)).map fun m1 =>
    (List.range (min z MCAP + 1 - m1)).map fun dm =>
      stepV1CellFast tbl z m1 (m1 + dm) esr e2r
  (List.range (min z MCAP + 1)).map fun m1 =>
    (List.range (min z MCAP + 1)).map fun m2 =>
      if m1 ≤ m2 then listGetN (listGet [] upper m1) (m2 - m1)
      else listGetN (listGet [] upper m2) (m1 - m2)

def stepV1Chunk (q : Nat) (tbl : PairTables) (st : PairStateFast) (zs : List Nat) :
    List (List (List Nat)) :=
  let esL := buildEsLayers st.vs q
  let e2L := buildE2Layers st.v2 q
  zs.map (stepV1Row q tbl esL e2L)

def stepV2UpperRow (q : Nat) (tbl : PairTables) (e1L : List (List (List (List Nat))))
    (e2L : List (List (List (List (List Nat))))) (z1 : Nat) : List (List (List Nat)) :=
  (List.range (q - 2 * z1 + 1)).map fun dz =>
    let z2 := z1 + dz
    let rem := q - z1 - z2
    let e1r := listGet [] e1L rem
    let e2r := listGet [] e2L rem
    (List.range (min z2 MCAP + 1)).map fun m2 =>
      let (ts1, tI, tII) := computeS2Shared tbl false z1 z2 m2 e1r e2r
      let m1Max := if z1 = z2 then m2 else min z1 MCAP
      (List.range (m1Max + 1)).map fun m1 =>
        evalS2FromShared tbl false z1 m1 ts1 tI tII

def stepV2UpperChunk (q : Nat) (tbl : PairTables) (st : PairStateFast) (z1s : List Nat) :
    List (List (List (List Nat))) :=
  let e1L := buildE1Layers st.v1 q
  let e2L := buildE2Layers st.v2 q
  z1s.map (stepV2UpperRow q tbl e1L e2L)

def repackV2 (q : Nat) (v2Upper : List (List (List (List Nat)))) :
    List (List (List (List Nat))) :=
  let getV2U (z1 m1 z2 m2 : Nat) : Nat :=
    if z1 < z2 ∨ (z1 = z2 ∧ m1 ≤ m2) then
      listGetN (listGet [] (listGet [] (listGet [] v2Upper z1) (z2 - z1)) m2) m1
    else
      listGetN (listGet [] (listGet [] (listGet [] v2Upper z2) (z1 - z2)) m1) m2
  (List.range (min q MCAP + 1)).map fun m1 =>
    (List.range (min (q - m1) MCAP + 1)).map fun m2 =>
      let side := q - m1 - m2
      (List.range (side + 1)).map fun dz1 =>
        let z1 := m1 + dz1
        (List.range (side - dz1 + 1)).map fun dz2 =>
          getV2U z1 m1 (m2 + dz2) m2

def extractV2UpperRow (q : Nat) (nV2 : List (List (List (List Nat)))) (z1 : Nat) :
    List (List (List Nat)) :=
  (List.range (q - 2 * z1 + 1)).map fun dz =>
    let z2 := z1 + dz
    (List.range (min z2 MCAP + 1)).map fun m2 =>
      let m1Max := if z1 = z2 then m2 else min z1 MCAP
      (List.range (m1Max + 1)).map fun m1 =>
        listGetN (listGet [] (listGet [] (listGet [] nV2 m1) m2) (z1 - m1)) (z2 - m2)

def extractV2UpperChunk (q : Nat) (nV2 : List (List (List (List Nat)))) (z1s : List Nat) :
    List (List (List (List Nat))) :=
  z1s.map (extractV2UpperRow q nV2)

/-! ### 3. Structural Equivalence & Chunk Assembly Theorems -/

theorem stepPairMidCached_vs_eq (q : Nat) (tbl : PairTables) (st : PairStateFast) :
    (stepPairMidCached q tbl st).vs = stepVsChunk q tbl st (List.range (q + 1)) := rfl

theorem stepPairMidCached_v1_eq (q : Nat) (tbl : PairTables) (st : PairStateFast) :
    (stepPairMidCached q tbl st).v1 = stepV1Chunk q tbl st (List.range (q + 1)) := rfl

theorem stepPairMidCached_v2_eq (q : Nat) (tbl : PairTables) (st : PairStateFast) :
    (stepPairMidCached q tbl st).v2 =
      repackV2 q (stepV2UpperChunk q tbl st (List.range (q / 2 + 1))) := rfl

theorem stepVsChunk_append (q : Nat) (tbl : PairTables) (st : PairStateFast)
    (a b : List Nat) :
    stepVsChunk q tbl st (a ++ b) = stepVsChunk q tbl st a ++ stepVsChunk q tbl st b :=
  List.map_append

theorem stepV1Chunk_append (q : Nat) (tbl : PairTables) (st : PairStateFast)
    (a b : List Nat) :
    stepV1Chunk q tbl st (a ++ b) = stepV1Chunk q tbl st a ++ stepV1Chunk q tbl st b :=
  List.map_append

theorem stepV2UpperChunk_append (q : Nat) (tbl : PairTables) (st : PairStateFast)
    (a b : List Nat) :
    stepV2UpperChunk q tbl st (a ++ b) =
      stepV2UpperChunk q tbl st a ++ stepV2UpperChunk q tbl st b :=
  List.map_append

theorem extractV2UpperChunk_append (q : Nat) (nV2 : List (List (List (List Nat))))
    (a b : List Nat) :
    extractV2UpperChunk q nV2 (a ++ b) =
      extractV2UpperChunk q nV2 a ++ extractV2UpperChunk q nV2 b :=
  List.map_append

theorem stepPairMidCached_eq_of_parts {q : Nat} {tbl : PairTables} {stIn stOut : PairStateFast}
    (hvs : stepVsChunk q tbl stIn (List.range (q + 1)) = stOut.vs)
    (hv1 : stepV1Chunk q tbl stIn (List.range (q + 1)) = stOut.v1)
    (hv2u : stepV2UpperChunk q tbl stIn (List.range (q / 2 + 1)) =
      extractV2UpperChunk q stOut.v2 (List.range (q / 2 + 1)))
    (hrep : repackV2 q (extractV2UpperChunk q stOut.v2 (List.range (q / 2 + 1))) = stOut.v2) :
    stepPairMidCached q tbl stIn = stOut := by
  have h1 : (stepPairMidCached q tbl stIn).vs = stOut.vs := hvs
  have h2 : (stepPairMidCached q tbl stIn).v1 = stOut.v1 := hv1
  have h3 : (stepPairMidCached q tbl stIn).v2 = stOut.v2 := by
    rw [stepPairMidCached_v2_eq, hv2u, hrep]
  cases h : stepPairMidCached q tbl stIn
  cases stOut
  simp only [h] at h1 h2 h3
  simp only [h1, h2, h3]

/-! ### 4. Top-Level `pairDPVal` Closure Lemmas -/

theorem pairDPVal_of_runLit {q val : Nat} (hq : q ≤ Q_PAIR)
    (h : runPairCached q pairTablesLit = val) : pairDPVal q = val := by
  rw [← runPairCached_eq hq, buildPairTables_eq_lit]
  exact h

theorem pairDPVal_of_ten_steps {q val : Nat} (hq : q ≤ Q_PAIR)
    (st1 st2 st3 st4 st5 st6 st7 st8 st9 st10 : PairStateFast)
    (h0 : stepPairMidCached q pairTablesLit (initPairStateFast q) = st1)
    (h1 : stepPairMidCached q pairTablesLit st1 = st2)
    (h2 : stepPairMidCached q pairTablesLit st2 = st3)
    (h3 : stepPairMidCached q pairTablesLit st3 = st4)
    (h4 : stepPairMidCached q pairTablesLit st4 = st5)
    (h5 : stepPairMidCached q pairTablesLit st5 = st6)
    (h6 : stepPairMidCached q pairTablesLit st6 = st7)
    (h7 : stepPairMidCached q pairTablesLit st7 = st8)
    (h8 : stepPairMidCached q pairTablesLit st8 = st9)
    (h9 : stepPairMidCached q pairTablesLit st9 = st10)
    (hroot : step0AndRootCached q pairTablesLit st10 = val) :
    pairDPVal q = val := by
  rw [← runPairCached_eq hq, runPairCached, buildPairTables_eq_lit]
  simp only [iterMidCached, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, hroot]

theorem iterMidCached_add (q : Nat) (tbl : PairTables) :
    ∀ (a b : Nat) (st : PairStateFast),
      iterMidCached q tbl (a + b) st = iterMidCached q tbl b (iterMidCached q tbl a st)
  | 0, b, st => by rw [Nat.zero_add]; rfl
  | a + 1, b, st => by
    rw [Nat.succ_add]
    exact iterMidCached_add q tbl a b (stepPairMidCached q tbl st)

theorem iterMidCached_five_eq {q : Nat} {tbl : PairTables}
    {st0 st1 st2 st3 st4 st5 : PairStateFast}
    (h0 : stepPairMidCached q tbl st0 = st1)
    (h1 : stepPairMidCached q tbl st1 = st2)
    (h2 : stepPairMidCached q tbl st2 = st3)
    (h3 : stepPairMidCached q tbl st3 = st4)
    (h4 : stepPairMidCached q tbl st4 = st5) :
    iterMidCached q tbl 5 st0 = st5 := by
  simp only [iterMidCached, h0, h1, h2, h3, h4]

theorem pairDPVal_of_split5 {q val : Nat} (hq : q ≤ Q_PAIR)
    {st5 st10 : PairStateFast}
    (hA : iterMidCached q pairTablesLit 5 (initPairStateFast q) = st5)
    (hB : iterMidCached q pairTablesLit 5 st5 = st10)
    (hroot : step0AndRootCached q pairTablesLit st10 = val) :
    pairDPVal q = val := by
  rw [← runPairCached_eq hq, runPairCached, buildPairTables_eq_lit,
    show (10 : Nat) = 5 + 5 from rfl, iterMidCached_add, hA, hB, hroot]

end ShrincsGolfCandidate.M167_2832.PairDPCheckpoint
