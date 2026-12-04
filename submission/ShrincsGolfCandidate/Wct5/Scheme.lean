import ShrincsGolfCandidate.Wct5.R117SignatureCodec
import ShrincsGolfCandidate.Wct5.Wire
import ShrincsGolfCandidate.Wct5.Codebook

/-!
# WCT5-H43 heterogeneous Functional Specification (`keygen`, `sign`, `verify`) and Signature Codec

Defines the ideal `OracleComp HashSpec` programs for the `het_3437` design (`S = 3436` B), proves
canonical encoding/decoding injectivity, functional correctness (`sign → verify`), and
exact deterministic compression counts for `keygen` (`367,871`) and `verify` (`≤ 2,808`).
-/

namespace ShrincsGolfCandidate.Wct5.Scheme

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Wct5
open ShrincsGolfCandidate.Wct5.Wire
open ShrincsGolfCandidate.Wct5.Codebook

/-! ### Legacy (machine-internal) Signature Layout (`3437` B) -/

/-- Pack `ParsedSig` into `3437` bytes (`27496` bits) in little-endian layout:
    - `0..15` (`bits 0..127`): `R`
    - `16..3391` (`bits 128..27135`): `211 × 128`-bit node low halves
    - `bits 27136..27346`: `211` node high bits (`OFF_HI = 3392`)
    - `bits 27347..27374`: `ctrFts` (28-bit LE), bit `27375` zero pad
    - `3422..3436` (`bits 27376..27495`): `5 × 24`-bit `ctrsHt` (LE) -/
def legacySigBit (p : ParsedSig) (i : Nat) : Bool :=
  if i < 128 then p.r.getLsbD i
  else if i < 8 * OFF_HI then
    let k := (i - 128) / 128
    let b := (i - 128) % 128
    if hk : k < TOTAL_NODES then (nodeLo (p.nodes ⟨k, hk⟩)).getLsbD b else false
  else if i < OFF_CTR_FTS_BIT then
    let k := i - 8 * OFF_HI
    if hk : k < TOTAL_NODES then nodeHi (p.nodes ⟨k, hk⟩) else false
  else if i < 8 * OFF_CTR_HT then p.ctrFts.getLsbD (i - OFF_CTR_FTS_BIT)
  else
    let l := (i - 8 * OFF_CTR_HT) / 24
    let b := (i - 8 * OFF_CTR_HT) % 24
    if hl : l < D_LAYERS then (p.ctrsHt ⟨l, hl⟩).getLsbD b else false

def legacyEncodeSig (p : ParsedSig) : Bytes LEGACY_S_BYTES :=
  bitVecOfFn (8 * LEGACY_S_BYTES) (legacySigBit p)

def legacyDecodeSig (sig : Bytes LEGACY_S_BYTES) : Option ParsedSig :=
  some {
    r := sig.extractLsb' 0 128
    nodes := fun k =>
      mkNode (sig.extractLsb' (8 * (OFF_NODES + 16 * k.val)) 128)
             (sig.getLsbD (8 * OFF_HI + k.val))
    ctrFts := sig.extractLsb' OFF_CTR_FTS_BIT 28
    ctrsHt := fun l => sig.extractLsb' (8 * (OFF_CTR_HT + 3 * l.val)) 24
  }

theorem getLsbD_legacyEncodeSig (p : ParsedSig) (i : Nat) (hi : i < 8 * LEGACY_S_BYTES) :
    (legacyEncodeSig p).getLsbD i = legacySigBit p i :=
  getLsbD_bitVecOfFn (8 * LEGACY_S_BYTES) (legacySigBit p) i hi

theorem legacyDecodeSig_legacyEncodeSig (p : ParsedSig) : legacyDecodeSig (legacyEncodeSig p) = some p := by
  unfold legacyDecodeSig
  simp only [Option.some.injEq]
  have hr : (legacyEncodeSig p).extractLsb' 0 128 = p.r := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', Nat.zero_add, hi, decide_true, Bool.true_and]
    rw [getLsbD_legacyEncodeSig _ _ (by simp [LEGACY_S_BYTES]; omega)]
    unfold legacySigBit; rw [if_pos hi]
  have hnodes : (fun k : Fin TOTAL_NODES =>
      mkNode ((legacyEncodeSig p).extractLsb' (8 * (OFF_NODES + 16 * k.val)) 128)
             ((legacyEncodeSig p).getLsbD (8 * OFF_HI + k.val))) = p.nodes := by
    funext k
    apply node_ext
    · rw [nodeLo_mkNode]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
      have hlt : 8 * (OFF_NODES + 16 * k.val) + i < 8 * LEGACY_S_BYTES := by
        have := k.isLt; simp [OFF_NODES, TOTAL_NODES, LEGACY_S_BYTES] at *; omega
      rw [getLsbD_legacyEncodeSig _ _ hlt]
      unfold legacySigBit
      have h1 : ¬ (8 * (OFF_NODES + 16 * k.val) + i < 128) := by simp [OFF_NODES]; omega
      have h2 : 8 * (OFF_NODES + 16 * k.val) + i < 8 * OFF_HI := by
        have := k.isLt; simp [OFF_NODES, OFF_HI, TOTAL_NODES] at *; omega
      have hdiv : (8 * (OFF_NODES + 16 * k.val) + i - 128) / 128 = k.val := by
        simp [OFF_NODES]; omega
      have hmod : (8 * (OFF_NODES + 16 * k.val) + i - 128) % 128 = i := by
        simp [OFF_NODES]; omega
      rw [if_neg h1, if_pos h2]; dsimp only
      rw [hdiv, hmod, dif_pos k.isLt]
    · rw [nodeHi_mkNode]
      have hlt : 8 * OFF_HI + k.val < 8 * LEGACY_S_BYTES := by
        have := k.isLt; simp [OFF_HI, TOTAL_NODES, LEGACY_S_BYTES] at *; omega
      rw [getLsbD_legacyEncodeSig _ _ hlt]
      unfold legacySigBit
      have h1 : ¬ (8 * OFF_HI + k.val < 128) := by simp [OFF_HI]; omega
      have h2 : ¬ (8 * OFF_HI + k.val < 8 * OFF_HI) := by omega
      have h3 : 8 * OFF_HI + k.val < OFF_CTR_FTS_BIT := by
        simp [OFF_CTR_FTS_BIT, k.isLt]
      rw [if_neg h1, if_neg h2, if_pos h3]; dsimp only
      have hsub : 8 * OFF_HI + k.val - 8 * OFF_HI = k.val := by omega
      simp only [hsub, k.isLt, ↓reduceDIte]
  have hfts : (legacyEncodeSig p).extractLsb' OFF_CTR_FTS_BIT 28 = p.ctrFts := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    have hlt : OFF_CTR_FTS_BIT + i < 8 * LEGACY_S_BYTES := by
      simp [OFF_CTR_FTS_BIT, OFF_HI, TOTAL_NODES, LEGACY_S_BYTES]; omega
    rw [getLsbD_legacyEncodeSig _ _ hlt]
    unfold legacySigBit
    have h1 : ¬ (OFF_CTR_FTS_BIT + i < 128) := by simp [OFF_CTR_FTS_BIT, OFF_HI, TOTAL_NODES]; omega
    have h2 : ¬ (OFF_CTR_FTS_BIT + i < 8 * OFF_HI) := by simp [OFF_CTR_FTS_BIT, OFF_HI, TOTAL_NODES]; omega
    have h3 : ¬ (OFF_CTR_FTS_BIT + i < OFF_CTR_FTS_BIT) := by omega
    have h4 : OFF_CTR_FTS_BIT + i < 8 * OFF_CTR_HT := by
      simp [OFF_CTR_FTS_BIT, OFF_HI, TOTAL_NODES, OFF_CTR_HT]; omega
    rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4]
    exact congrArg p.ctrFts.getLsbD (by omega)
  have hht : (fun l : Fin D_LAYERS => (legacyEncodeSig p).extractLsb' (8 * (OFF_CTR_HT + 3 * l.val)) 24) = p.ctrsHt := by
    funext l
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    have hlt : 8 * (OFF_CTR_HT + 3 * l.val) + i < 8 * LEGACY_S_BYTES := by
      have := l.isLt; simp [OFF_CTR_HT, D_LAYERS, LEGACY_S_BYTES] at *; omega
    rw [getLsbD_legacyEncodeSig _ _ hlt]
    unfold legacySigBit
    have h1 : ¬ (8 * (OFF_CTR_HT + 3 * l.val) + i < 128) := by simp [OFF_CTR_HT]; omega
    have h2 : ¬ (8 * (OFF_CTR_HT + 3 * l.val) + i < 8 * OFF_HI) := by simp [OFF_CTR_HT, OFF_HI]; omega
    have h3 : ¬ (8 * (OFF_CTR_HT + 3 * l.val) + i < OFF_CTR_FTS_BIT) := by
      simp [OFF_CTR_HT, OFF_CTR_FTS_BIT, OFF_HI, TOTAL_NODES]; omega
    have h4 : ¬ (8 * (OFF_CTR_HT + 3 * l.val) + i < 8 * OFF_CTR_HT) := by omega
    have hdiv : (8 * (OFF_CTR_HT + 3 * l.val) + i - 8 * OFF_CTR_HT) / 24 = l.val := by omega
    have hmod : (8 * (OFF_CTR_HT + 3 * l.val) + i - 8 * OFF_CTR_HT) % 24 = i := by omega
    rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4]; dsimp only
    rw [hdiv, hmod, dif_pos l.isLt]
  cases p
  dsimp only at hr hnodes hfts hht
  rw [hr, hnodes, hfts, hht]

theorem encodeSig_prefix (p : ParsedSig) (i : Nat) (hi : i < 27347) :
    (encodeSig p).getLsbD i = (legacyEncodeSig p).getLsbD i := by
  rw [getLsbD_encodeSig _ _ (by unfold S_BYTES; omega), getLsbD_legacyEncodeSig _ _ (by unfold LEGACY_S_BYTES; omega)]
  have hb : (i - 128) % 128 < 128 := Nat.mod_lt _ (by decide)
  unfold sigBit R117SignatureCodec.sigBit legacySigBit
  dsimp only [ParsedSig.toWire, OFF_HI, OFF_CTR_FTS_BIT, TOTAL_NODES, nodeHi]
  by_cases hr : i < 128
  · simp only [hr, ↓reduceIte]
  · by_cases hl : i < 27136
    · simp only [hr, hl, ↓reduceIte]
      by_cases hk : (i-128)/128 < 211
      · simp only [hk, ↓reduceDIte, nodeLo, BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and, Nat.zero_add]
      · simp only [hk, ↓reduceDIte]
    · simp only [hr, hl, hi, ↓reduceIte]
      rfl

theorem encodeSig_counterBit (p : ParsedSig) (i : Nat) (lo : 27347 ≤ i) (hi : i < 27488) :
    (encodeSig p).getLsbD i = R117CounterCodec.counterBit p.ctrFts p.ctrsHt (i-27347) := by
  rw [getLsbD_encodeSig _ _ hi, sigBit, R117SignatureCodec.sigBit, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  rfl

/-! ### Ideal `OracleComp HashSpec` Primitives -/

def hQuery (q : Query) : OracleComp HashSpec (BitVec 256) := HashSpec.query q

/-- Apply `steps` chain steps starting from `start` on `nd`. -/
def chainM (isWct : Bool) (layer tree leaf chain : Nat) :
    Nat → Nat → Node → OracleComp HashSpec Node
  | _, 0, nd => pure nd
  | start, steps + 1, nd => do
      let ans ← hQuery (wireF isWct layer tree leaf chain start nd)
      chainM isWct layer tree leaf chain (start + 1) steps (ansNode ans)

theorem chainM_add (isWct : Bool) (layer tree leaf chain : Nat) :
    ∀ s1 s2 start nd,
      (do let mid ← chainM isWct layer tree leaf chain start s1 nd
          chainM isWct layer tree leaf chain (start + s1) s2 mid) =
      chainM isWct layer tree leaf chain start (s1 + s2) nd := by
  intro s1
  induction s1 with
  | zero => intro s2 start nd; simp [chainM]
  | succ s1 ih =>
    intro s2 start nd
    rw [show s1 + 1 + s2 = (s1 + s2) + 1 by omega]
    simp only [chainM, bind_assoc]
    congr 1; funext ans
    rw [show start + (s1 + 1) = (start + 1) + s1 by omega]
    exact ih s2 (start + 1) (ansNode ans)

/-- Run one chain and optionally save the intermediate node at step `maxStep - vf ci`. -/
def chainWithSave (isWct : Bool) (layer tree leaf ci maxStep : Nat)
    (saveV : Option (Nat → Nat)) (s : Node) : OracleComp HashSpec (Node × Option Node) :=
  match saveV with
  | none => do
      let e ← chainM isWct layer tree leaf ci 0 maxStep s
      pure (e, none)
  | some vf => do
      let v := vf ci
      let st := maxStep - v
      let mid ← chainM isWct layer tree leaf ci 0 st s
      let e ← chainM isWct layer tree leaf ci st v mid
      pure (e, some mid)

/-- Number of chains of a leaf: WCT `L_c = 4`; HT layer `l` uses `htL l` (21 or 20). -/
def leafL (isWct : Bool) (layer : Nat) : Nat := if isWct then WCT_LC else htL layer

/-- Maximum chain step of a leaf: WCT `w_c - 1 = 42`; HT layer `l` uses `htW l - 1` (55 or 71). -/
def leafMaxStep (isWct : Bool) (layer : Nat) : Nat := if isWct then WCT_WC - 1 else htW layer - 1

/-- HT chain-step vector of a WOTS+C codeword (digits beyond `htL l` are zero on valid codewords). -/
def htVf (v : WotsDigits) : Nat → Nat := fun ci => if h : ci < 21 then (v ⟨ci, h⟩).val else 0

/-- Compute all `L` chains of one leaf (`isWct = false` → HT layer `layer`; `true` → WCT `L=4, W=43`),
    optionally saving the intermediate node at step `(W-1) - v_i` when `saveV = some v`. -/
def leafM (isWct : Bool) (skSeed : BitVec 128) (layer tree leaf : Nat)
    (saveV : Option (Nat → Nat)) : OracleComp HashSpec (Node × List Node) := do
  let L := leafL isWct layer
  let maxStep := leafMaxStep isWct layer
  let numPairs := (L + 1) / 2
  let rec goPairs (pair : Nat) (rem : Nat) (ends saved : List Node) :
      OracleComp HashSpec (List Node × List Node) :=
    match rem with
    | 0 => pure (ends.reverse, saved.reverse)
    | rem + 1 => do
        let ans ← hQuery (wirePrf isWct layer tree leaf pair skSeed)
        let s0 := seedNode (ans.extractLsb' 0 128)
        let s1 := seedNode (ans.extractLsb' 128 128)
        let (e0, sv0) ← chainWithSave isWct layer tree leaf (2 * pair) maxStep saveV s0
        let ends1 := e0 :: ends
        let saved1 := match sv0 with | some nd => nd :: saved | none => saved
        if 2 * pair + 1 < L then do
          let (e1, sv1) ← chainWithSave isWct layer tree leaf (2 * pair + 1) maxStep saveV s1
          let ends2 := e1 :: ends1
          let saved2 := match sv1 with | some nd => nd :: saved1 | none => saved1
          goPairs (pair + 1) rem ends2 saved2
        else
          goPairs (pair + 1) rem ends1 saved1
  let (endpoints, saved) ← goPairs 0 numPairs [] []
  let leafAns ← hQuery (if isWct then wireWctLeaf layer tree leaf endpoints
                        else wireWotsLeaf layer tree leaf endpoints)
  pure (ansNode leafAns, saved)

/-- Post-order recursive Merkle treehash (identical query sequence to iterative stack treehash!).
    Returns `(root, authPath_bottom_to_top, savedChains)`. -/
def treehashM (isWct : Bool) (skSeed : BitVec 128) (layer tree : Nat)
    (targetLeaf : Option Nat) (saveV : Option (Nat → Nat)) :
    Nat → Nat → OracleComp HashSpec (Node × List Node × List Node)
  | 0, base => do
      let sv := match targetLeaf with
        | some tl => if tl = base then saveV else none
        | none => none
      let (nd, saved) ← leafM isWct skSeed layer tree base sv
      pure (nd, [], saved)
  | h + 1, base => do
      let (left, authL, svL) ← treehashM isWct skSeed layer tree targetLeaf saveV h (2 * base)
      let (right, authR, svR) ← treehashM isWct skSeed layer tree targetLeaf saveV h (2 * base + 1)
      let ans ← hQuery (wireH isWct layer tree base (h + 1) left right)
      let root := ansNode ans
      match targetLeaf with
      | none => pure (root, [], [])
      | some tl =>
          if tl / 2 ^ h = 2 * base then
            pure (root, authL ++ [right], svL)
          else if tl / 2 ^ h = 2 * base + 1 then
            pure (root, authR ++ [left], svR)
          else
            pure (root, [], [])

/-- Generic fresh-counter search loop (exact match to RV64IM search loops). -/
def searchLoop {β : Type} (inputs : Nat → Query) (decode : BitVec 256 → Option β) :
    Nat → Nat → OracleComp HashSpec (Option (Nat × β))
  | 0, _ => pure none
  | fuel + 1, ctr => do
      let ans ← hQuery (inputs ctr)
      match decode ans with
      | some v => pure (some (ctr, v))
      | none => searchLoop inputs decode fuel (ctr + 1)

/-- Climb `auth` path bottom-to-top from leaf `(leafIdx, cur)`. -/
def authClimbM (isWct : Bool) (layer tree : Nat) :
    Nat → Nat → Node → List Node → OracleComp HashSpec Node
  | _, _, cur, [] => pure cur
  | lvl, nidx, cur, sib :: rest => do
      let (left, right) := if nidx % 2 = 0 then (cur, sib) else (sib, cur)
      let ans ← hQuery (wireH isWct layer tree (nidx / 2) (lvl + 1) left right)
      authClimbM isWct layer tree (lvl + 1) (nidx / 2) (ansNode ans) rest

/-- Verify one WCT or HT leaf + auth path given `L` chain nodes and `h` auth nodes. -/
def verifyTreeM (isWct : Bool) (layer tree leaf _height : Nat)
    (vf : Nat → Nat) (chains auth : List Node) : OracleComp HashSpec Node := do
  let maxStep := leafMaxStep isWct layer
  let rec goChains (ci : Nat) (cs : List Node) (acc : List Node) : OracleComp HashSpec (List Node) :=
    match cs with
    | [] => pure acc.reverse
    | nd :: rest => do
        let v := vf ci
        let e ← chainM isWct layer tree leaf ci (maxStep - v) v nd
        goChains (ci + 1) rest (e :: acc)
  let endpoints ← goChains 0 chains []
  let leafAns ← hQuery (if isWct then wireWctLeaf layer tree leaf endpoints
                        else wireWotsLeaf layer tree leaf endpoints)
  authClimbM isWct layer tree 0 leaf (ansNode leafAns) auth

/-! ### Top-Level Ideal `keygen`, `sign`, `verify` -/

def skPrfOf (sk : SecretKey) : BitVec 128 := sk.extractLsb' 0 128
def skSeedOf (sk : SecretKey) : BitVec 128 := sk.extractLsb' 128 128

def keygenIdeal (sk : SecretKey) : OracleComp HashSpec (Option PublicKey) := do
  let (root, _, _) ← treehashM false (skSeedOf sk) 4 0 none none (htHeight 4) 0
  pure (some (nodeLo root))

def signWctLoop (skSeed : BitVec 128) (pos : Nat) (coords : WctCoords) :
    Nat → List Node → List Node → OracleComp HashSpec (List Node × List Node)
  | 0, roots, sigNodes => pure (roots.reverse, sigNodes)
  | rem + 1, roots, sigNodes => do
      let j := WCT_K - (rem + 1)
      let (child, rank) := coords ⟨j, by dsimp only [j]; unfold WCT_K; omega⟩
      let vc := wctUnrank rank
      let vf : Nat → Nat := fun ci => if h : ci < WCT_LC then (vc ⟨ci, h⟩).val else 0
      let (rootJ, authJ, chainsJ) ← treehashM true skSeed j pos (some child.val) (some vf) (wctHeight j) 0
      signWctLoop skSeed pos coords rem (rootJ :: roots) (sigNodes ++ chainsJ ++ authJ)

def signHtLoop (skSeed : BitVec 128) :
    Nat → Nat → Node → List Node → List (BitVec 24) →
    OracleComp HashSpec (Option (List Node × List (BitVec 24)))
  | 0, _, _, sigNodes, ctrs => pure (some (sigNodes, ctrs.reverse))
  | rem + 1, remPos, curRoot, sigNodes, ctrs => do
      let l := D_LAYERS - (rem + 1)
      let hl := htHeight l
      let leaf := remPos % 2 ^ hl
      let tree := remPos / 2 ^ hl
      let found ← searchLoop (fun c => wireHWots l tree leaf c curRoot) (decodeWots l) M_WOTS 0
      match found with
      | none => pure none
      | some (ctrL, vHt) => do
          let (nextRoot, authL, chainsL) ← treehashM false skSeed l tree (some leaf) (some (htVf vHt)) hl 0
          signHtLoop skSeed rem tree nextRoot (sigNodes ++ chainsL ++ authL) (BitVec.ofNat 24 ctrL :: ctrs)

def signIdeal (input : SecretKey × Message) : OracleComp HashSpec (Option (Bytes S_BYTES)) := do
  let (sk, msg) := input
  let skPrf := skPrfOf sk
  let skSeed := skSeedOf sk
  let rAns ← hQuery (wirePrfMsg skPrf msg)
  let r := rAns.extractLsb' 0 128
  let found ← searchLoop (fun c => wireHMsg c r msg) decodeHMsg M_FTS 0
  match found with
  | none => pure none
  | some (ctrFts, (posBv, coords)) => do
      let pos := posBv.toNat
      let (treeRoots, wctSigNodes) ← signWctLoop skSeed pos coords WCT_K [] []
      let frAns ← hQuery (wireForestRoot pos treeRoots)
      let frRoot := ansNode frAns
      let htRes ← signHtLoop skSeed D_LAYERS pos frRoot wctSigNodes []
      match htRes with
      | none => pure none
      | some (allNodes, ctrsHt) =>
          let p : ParsedSig := {
            r := r
            nodes := fun k => allNodes.getD k.val 0
            ctrFts := BitVec.ofNat 28 ctrFts
            ctrsHt := fun l => ctrsHt.getD l.val 0
          }
          pure (some (encodeSig p))

def sliceNodes (nodes : Fin TOTAL_NODES → Node) (start len : Nat) : List Node :=
  (List.range len).map fun i => if h : start + i < TOTAL_NODES then nodes ⟨start + i, h⟩ else 0

def verifyWctLoop (pos : Nat) (coords : WctCoords)
    (nodes : Fin TOTAL_NODES → Node) :
    Nat → List Node → OracleComp HashSpec (List Node)
  | 0, roots => pure roots.reverse
  | rem + 1, roots => do
      let j := WCT_K - (rem + 1)
      let (child, rank) := coords ⟨j, by dsimp only [j]; unfold WCT_K; omega⟩
      let vc := wctUnrank rank
      let vf : Nat → Nat := fun ci => if h : ci < WCT_LC then (vc ⟨ci, h⟩).val else 0
      let base := wctSigBase j
      let chains := sliceNodes nodes base WCT_LC
      let auth := sliceNodes nodes (base + WCT_LC) (wctHeight j)
      let rootJ ← verifyTreeM true j pos child.val (wctHeight j) vf chains auth
      verifyWctLoop pos coords nodes rem (rootJ :: roots)

def verifyHtLoop (nodes : Fin TOTAL_NODES → Node) (ctrsHt : Fin D_LAYERS → BitVec 24) :
    Nat → Nat → Node → OracleComp HashSpec (Option Node)
  | 0, _, curRoot => pure (some curRoot)
  | rem + 1, remPos, curRoot => do
      let l := D_LAYERS - (rem + 1)
      let hl := htHeight l
      let leaf := remPos % 2 ^ hl
      let tree := remPos / 2 ^ hl
      let ctrL := (ctrsHt ⟨l, by dsimp only [l]; unfold D_LAYERS; omega⟩).toNat
      let wAns ← hQuery (wireHWots l tree leaf ctrL curRoot)
      match decodeWots l wAns with
      | none => pure none
      | some vHt => do
          let base := htSigBase l
          let chains := sliceNodes nodes base (htL l)
          let auth := sliceNodes nodes (base + htL l) hl
          let nextRoot ← verifyTreeM false l tree leaf hl (htVf vHt) chains auth
          verifyHtLoop nodes ctrsHt rem tree nextRoot

def verifyIdeal (input : Message × PublicKey × Bytes S_BYTES) : OracleComp HashSpec (Option Unit) := do
  let (msg, pk, sig) := input
  match decodeSig sig with
  | none => pure none
  | some p => do
      let mAns ← hQuery (wireHMsg p.ctrFts.toNat p.r msg)
      match decodeHMsg mAns with
      | none => pure none
      | some (posBv, coords) => do
          let pos := posBv.toNat
          let treeRoots ← verifyWctLoop pos coords p.nodes WCT_K []
          let frAns ← hQuery (wireForestRoot pos treeRoots)
          let frRoot := ansNode frAns
          match ← verifyHtLoop p.nodes p.ctrsHt D_LAYERS pos frRoot with
          | none => pure none
          | some topRoot =>
              if nodeLo topRoot = pk then pure (some ()) else pure none

/-- Unified ideal entry point matching `ShrincsGolf.Program`. -/
def idealProgram : (p : Program) → Input wct5Sizes p → OracleComp HashSpec (Option (Output wct5Sizes p))
  | .keygen, sk => keygenIdeal sk
  | .sign, input => signIdeal input
  | .verify, input => verifyIdeal input

/-! ### Exact Block-Counting Function on `OracleComp HashSpec` -/

/-- Exact total 64-byte compressions (blocks) spent along a fixed-hash execution. -/
def compBlocks {α : Type} (h : Hash) (p : OracleComp HashSpec α) : Nat :=
  OracleComp.construct (fun _ => 0) (fun q _ next => q.blocks + next (h q)) p

@[simp] theorem compBlocks_pure {α : Type} (h : Hash) (a : α) :
    compBlocks h (pure a) = 0 := rfl

theorem compBlocks_bind {α β : Type} (h : Hash) (p : OracleComp HashSpec α)
    (k : α → OracleComp HashSpec β) :
    compBlocks h (p >>= k) = compBlocks h p + compBlocks h (k (evalWithAnswerFn h p)) := by
  induction p using OracleComp.inductionOn with
  | pure a => simp [compBlocks]
  | query_bind q f ih =>
    rw [bind_assoc, evalWithAnswerFn_bind]
    change q.blocks + compBlocks h (f (h q) >>= k) =
      (q.blocks + compBlocks h (f (h q))) + compBlocks h (k (evalWithAnswerFn h (f (h q))))
    rw [ih, Nat.add_assoc]

theorem compBlocks_hQuery (h : Hash) (q : Query) :
    compBlocks h (hQuery q) = q.blocks := by
  change q.blocks + 0 = q.blocks; omega

theorem compBlocks_chainM (h : Hash) (isWct : Bool) (layer tree leaf chain : Nat) :
    ∀ steps start nd,
      compBlocks h (chainM isWct layer tree leaf chain start steps nd) = steps := by
  intro steps
  induction steps with
  | zero => intro _ _; simp [chainM]
  | succ steps ih =>
    intro start nd
    simp only [chainM, compBlocks_bind, compBlocks_hQuery, blocks_wireF, ih]
    omega

theorem compBlocks_authClimbM (h : Hash) (isWct : Bool) (layer tree : Nat) :
    ∀ auth lvl nidx cur,
      compBlocks h (authClimbM isWct layer tree lvl nidx cur auth) = auth.length := by
  intro auth
  induction auth with
  | nil => intro _ _ _; simp [authClimbM]
  | cons sib rest ih =>
    intro lvl nidx cur
    simp only [authClimbM, compBlocks_bind, compBlocks_hQuery, blocks_wireH, ih, List.length_cons]
    omega

theorem compBlocks_verifyTreeM (h : Hash) (isWct : Bool) (layer tree leaf height : Nat)
    (vf : Nat → Nat) (chains auth : List Node) :
    compBlocks h (verifyTreeM isWct layer tree leaf height vf chains auth) =
      (∑ i ∈ Finset.range chains.length, vf i) + (if isWct then 2 else 6) + auth.length := by
  unfold verifyTreeM
  rw [compBlocks_bind]
  have hgo : ∀ (cs : List Node) (ci : Nat) (acc : List Node),
      compBlocks h (verifyTreeM.goChains isWct layer tree leaf vf (leafMaxStep isWct layer) ci cs acc) =
        ∑ i ∈ Finset.range cs.length, vf (ci + i) := by
    intro cs
    induction cs with
    | nil => intro _ _; simp [verifyTreeM.goChains]
    | cons nd rest ih =>
      intro ci acc
      simp only [verifyTreeM.goChains, compBlocks_bind, compBlocks_chainM, ih,
        List.length_cons, Finset.sum_range_succ', Nat.add_zero]
      have hsh : (∑ k ∈ Finset.range rest.length, vf (ci + 1 + k)) =
          ∑ k ∈ Finset.range rest.length, vf (ci + (k + 1)) := by
        apply Finset.sum_congr rfl; intro k _; rw [show ci + 1 + k = ci + (k + 1) by omega]
      rw [hsh]; omega
  rw [hgo chains 0 []]
  simp only [Nat.zero_add, compBlocks_bind, compBlocks_hQuery, compBlocks_authClimbM]
  cases isWct <;> simp [Nat.add_assoc]

@[simp] theorem evalWithAnswerFn_hQuery (h : Hash) (q : Query) :
    evalWithAnswerFn h (hQuery q) = h q := rfl

private theorem sum_range_dite_fin {n : Nat} (f : Fin n → Nat) :
    (∑ i ∈ Finset.range n, if h : i < n then f ⟨i, h⟩ else 0) = ∑ i : Fin n, f i := by
  symm
  have h1 : (∑ i : Fin n, f i) = ∑ i : Fin n, (if h : i.val < n then f ⟨i.val, h⟩ else 0) :=
    Finset.sum_congr rfl (fun i _ => by simp)
  rw [h1, Fin.sum_univ_eq_sum_range (fun i => if h : i < n then f ⟨i, h⟩ else 0) n]

theorem htVf_sum_range21 (v : WotsDigits) : ∑ i ∈ Finset.range 21, htVf v i = wotsSum v := by
  unfold htVf wotsSum
  exact sum_range_dite_fin (fun i : Fin 21 => (v i).val)

theorem htVf_sum {l : Nat} {v : WotsDigits} (hv : wotsValid l v) :
    ∑ i ∈ Finset.range (htL l), htVf v i = htV l := by
  obtain ⟨_, hz, hs⟩ := hv
  rw [← hs, ← htVf_sum_range21]
  unfold htL
  split_ifs with hl
  · rfl
  · have h20 : htVf v 20 = 0 := by
      simp only [htVf, show (20 : Nat) < 21 by decide, ↓reduceDIte]
      exact hz ⟨20, by decide⟩ (by simp [htL, hl])
    have hsplit : ∑ i ∈ Finset.range 21, htVf v i = ∑ i ∈ Finset.range 20, htVf v i + htVf v 20 :=
      Finset.sum_range_succ _ _
    rw [hsplit, h20, Nat.add_zero]

theorem htVf_le {l : Nat} {v : WotsDigits} (hv : wotsValid l v) (ci : Nat) (hci : ci < htL l) :
    htVf v ci ≤ htW l - 1 := by
  have h21 : ci < 21 := by unfold htL at hci; split_ifs at hci <;> omega
  have := hv.1 ⟨ci, h21⟩
  simp only [htVf, h21, ↓reduceDIte]
  omega

/-- Cumulative verify blocks of the top `rem` HT layers (`1 + htV l + 6 + htHeight l` per layer). -/
def htVerBound : Nat → Nat
  | 0 => 0
  | 1 => 523
  | 2 => 1046
  | 3 => 1570
  | 4 => 2032
  | _ => 2494

theorem compBlocks_verifyIdeal_le (h : Hash) (input : Message × PublicKey × Bytes S_BYTES) :
    compBlocks h (verifyIdeal input) ≤ VERIFY_MAX_BLOCKS := by
  rcases input with ⟨msg, pk, sig⟩
  unfold verifyIdeal
  dsimp only
  cases hdec : decodeSig sig with
  | none => simp [VERIFY_MAX_BLOCKS]
  | some p =>
    dsimp only
    rw [compBlocks_bind, compBlocks_hQuery, blocks_wireHMsg, evalWithAnswerFn_hQuery]
    cases hm : decodeHMsg (h (wireHMsg p.ctrFts.toNat p.r msg)) with
    | none => simp [VERIFY_MAX_BLOCKS]
    | some d =>
      rcases d with ⟨posBv, coords⟩
      dsimp only
      rw [compBlocks_bind, compBlocks_bind, compBlocks_hQuery, blocks_wireForestRoot,
          compBlocks_bind]
      -- WCT loop exact blocks = 63 + 4 * 62 = 311
      have hwct : ∀ rem roots, rem ≤ WCT_K →
          compBlocks h (verifyWctLoop posBv.toNat coords p.nodes rem roots) =
            62 * rem + (if rem = 5 then 1 else 0) := by
        intro rem
        induction rem with
        | zero => intro roots _; simp [verifyWctLoop]
        | succ rem ih =>
          intro roots hrem
          simp only [verifyWctLoop, compBlocks_bind, compBlocks_verifyTreeM, ih _ (by omega),
            sliceNodes, List.length_map, List.length_range, ite_true]
          have hsum : (∑ i ∈ Finset.range WCT_LC,
              if hi : i < WCT_LC then (wctUnrank (coords ⟨WCT_K - (rem + 1), by unfold WCT_K; omega⟩).2 ⟨i, hi⟩).val else 0) =
              WCT_VC := by
            change (∑ i ∈ Finset.range 4,
              if hi : i < 4 then (wctUnrank (coords ⟨WCT_K - (rem + 1), by unfold WCT_K; omega⟩).2 ⟨i, hi⟩).val else 0) = WCT_VC
            rw [sum_range_dite_fin (fun i : Fin 4 => (wctUnrank (coords ⟨WCT_K - (rem + 1), by unfold WCT_K; omega⟩).2 i).val)]
            exact wctUnrank_sum _
          rw [hsum]
          have hcases : rem = 0 ∨ rem = 1 ∨ rem = 2 ∨ rem = 3 ∨ rem = 4 := by unfold WCT_K at hrem; omega
          rcases hcases with rfl | rfl | rfl | rfl | rfl <;> decide
      -- HT loop blocks ≤ htVerBound rem
      have hht : ∀ rem remPos curRoot, rem ≤ D_LAYERS →
          compBlocks h (verifyHtLoop p.nodes p.ctrsHt rem remPos curRoot) ≤ htVerBound rem := by
        intro rem
        induction rem with
        | zero => intro _ _ _; simp [verifyHtLoop, htVerBound]
        | succ rem ih =>
          intro remPos curRoot hrem
          have hcases : rem = 0 ∨ rem = 1 ∨ rem = 2 ∨ rem = 3 ∨ rem = 4 := by unfold D_LAYERS at hrem; omega
          have hpos : 1 ≤ htVerBound (rem + 1) := by rcases hcases with rfl | rfl | rfl | rfl | rfl <;> decide
          simp only [verifyHtLoop]
          rw [compBlocks_bind, compBlocks_hQuery, blocks_wireHWots, evalWithAnswerFn_hQuery]
          cases hw : decodeWots (D_LAYERS - (rem + 1)) (h (wireHWots (D_LAYERS - (rem + 1)) (remPos / 2 ^ htHeight (D_LAYERS - (rem + 1)))
              (remPos % 2 ^ htHeight (D_LAYERS - (rem + 1))) (p.ctrsHt ⟨D_LAYERS - (rem + 1), by unfold D_LAYERS; omega⟩).toNat curRoot)) with
          | none => simp only [compBlocks_pure]; omega
          | some vHt =>
            dsimp only
            rw [compBlocks_bind, compBlocks_verifyTreeM]
            simp only [sliceNodes, List.length_map, List.length_range, Bool.false_eq_true, ↓reduceIte]
            rw [htVf_sum ((decodeWots_some_iff _ _ vHt).mp hw).2]
            refine le_trans (Nat.add_le_add_left (Nat.add_le_add_left (ih _ _ (by omega)) _) 1) ?_
            rcases hcases with rfl | rfl | rfl | rfl | rfl <;> decide
      have hwct5 := hwct WCT_K [] le_rfl
      have hht5 := hht D_LAYERS posBv.toNat
        (ansNode (h (wireForestRoot posBv.toNat (evalWithAnswerFn h (verifyWctLoop posBv.toNat coords p.nodes WCT_K [])))))
        le_rfl
      have hend : ∀ opt, compBlocks h (match opt with
          | none => pure none
          | some topRoot => if nodeLo topRoot = pk then pure (some ()) else pure none) = 0 := by
        rintro (_ | nd) <;> simp; split_ifs <;> rfl
      rw [hwct5, evalWithAnswerFn_hQuery]
      have hend0 : compBlocks h
          (match evalWithAnswerFn h (verifyHtLoop p.nodes p.ctrsHt D_LAYERS posBv.toNat
            (ansNode (h (wireForestRoot posBv.toNat
              (evalWithAnswerFn h (verifyWctLoop posBv.toNat coords p.nodes WCT_K [])))))) with
          | none => pure none
          | some topRoot => if nodeLo topRoot = pk then pure (some ()) else pure none) = 0 :=
        hend _
      rw [hend0]
      simp only [WCT_K, D_LAYERS, VERIFY_MAX_BLOCKS, htVerBound, ↓reduceIte] at hht5 hwct5 ⊢
      omega

/-! ### Exact Block Counts for `leafM`, `treehashM`, `keygenIdeal`, `signWctLoop` -/

def validSaveV (isWct : Bool) (layer : Nat) (saveV : Option (Nat → Nat)) : Prop :=
  match saveV with
  | none => True
  | some vf => ∀ i < leafL isWct layer, vf i ≤ leafMaxStep isWct layer

/-- Exact compressions of one leaf: WCT `2 + 4·42 + 2 = 172`; HT L21 `11 + 21·55 + 6 = 1172`;
HT L20 `10 + 20·71 + 6 = 1436`. -/
def leafBlocks (isWct : Bool) (layer : Nat) : Nat :=
  if isWct then 172 else if layer < 2 then 1172 else 1436

theorem htVf_validSaveV {l : Nat} {v : WotsDigits} (hv : wotsValid l v) :
    validSaveV false l (some (htVf v)) := by
  intro ci hci
  simp only [leafL, leafMaxStep, Bool.false_eq_true, ↓reduceIte] at hci ⊢
  exact htVf_le hv ci hci

theorem compBlocks_chainWithSave (h : Hash) (isWct : Bool) (layer tree leaf ci maxStep : Nat)
    (saveV : Option (Nat → Nat)) (s : Node)
    (hle : ∀ vf, saveV = some vf → vf ci ≤ maxStep) :
    compBlocks h (chainWithSave isWct layer tree leaf ci maxStep saveV s) = maxStep := by
  unfold chainWithSave
  cases saveV with
  | none =>
    simp only [compBlocks_bind, compBlocks_chainM, compBlocks_pure, Nat.add_zero]
  | some vf =>
    have hvle := hle vf rfl
    simp only [compBlocks_bind, compBlocks_chainM, compBlocks_pure, Nat.add_zero]
    omega

theorem compBlocks_leafM (h : Hash) (isWct : Bool) (skSeed : BitVec 128) (layer tree leaf : Nat)
    (saveV : Option (Nat → Nat)) (hsv : validSaveV isWct layer saveV) :
    compBlocks h (leafM isWct skSeed layer tree leaf saveV) = leafBlocks isWct layer := by
  unfold leafM
  dsimp only
  set L := leafL isWct layer
  set maxStep := leafMaxStep isWct layer
  have hleOf : ∀ ci, ci < L → ∀ vf, saveV = some vf → vf ci ≤ maxStep := by
    intro ci hci vf hvf; subst hvf; exact hsv ci hci
  have hgo : ∀ rem pair ends saved,
      2 * pair ≤ L → L ≤ 2 * (pair + rem) → 2 * (pair + rem) ≤ L + 1 →
      compBlocks h (leafM.goPairs isWct skSeed layer tree leaf saveV L maxStep pair rem ends saved) =
        rem + (L - 2 * pair) * maxStep := by
    intro rem
    induction rem with
    | zero =>
      intro pair ends saved h1 h2 _
      have heq : L - 2 * pair = 0 := by omega
      simp [leafM.goPairs, heq]
    | succ rem ih =>
      intro pair ends saved h1 h2 h3
      unfold leafM.goPairs
      rw [compBlocks_bind, compBlocks_hQuery, blocks_wirePrf, compBlocks_bind,
          compBlocks_chainWithSave _ _ _ _ _ _ _ _ _ (hleOf (2 * pair) (by omega))]
      by_cases hci1 : 2 * pair + 1 < L
      · simp only [hci1, ↓reduceIte]
        rw [compBlocks_bind, compBlocks_chainWithSave _ _ _ _ _ _ _ _ _ (hleOf (2 * pair + 1) hci1)]
        rw [ih (pair + 1) _ _ (by omega) (by omega) (by omega)]
        have hsub : L - 2 * pair = (L - 2 * (pair + 1)) + 2 := by omega
        rw [hsub, Nat.add_mul]
        omega
      · simp only [hci1, ↓reduceIte]
        have hrem0 : rem = 0 := by omega
        subst hrem0
        simp only [leafM.goPairs, compBlocks_pure]
        have hsub : L - 2 * pair = 1 := by omega
        rw [hsub]; omega
  rw [compBlocks_bind, hgo ((L + 1) / 2) 0 [] [] (by omega) (by omega) (by omega),
      compBlocks_bind, compBlocks_hQuery, compBlocks_pure]
  cases isWct
  · simp only [L, maxStep, leafL, leafMaxStep, leafBlocks, htL, htW, Bool.false_eq_true, ↓reduceIte,
      blocks_wireWotsLeaf]
    split_ifs <;> rfl
  · simp only [L, maxStep, leafL, leafMaxStep, leafBlocks, WCT_LC, WCT_WC, ↓reduceIte, blocks_wireWctLeaf]

theorem compBlocks_treehashM (h : Hash) (isWct : Bool) (skSeed : BitVec 128) (layer tree : Nat)
    (targetLeaf : Option Nat) (saveV : Option (Nat → Nat)) (hsv : validSaveV isWct layer saveV) :
    ∀ height base,
      compBlocks h (treehashM isWct skSeed layer tree targetLeaf saveV height base) =
        2 ^ height * leafBlocks isWct layer + (2 ^ height - 1) := by
  intro height
  induction height with
  | zero =>
    intro base
    unfold treehashM
    rw [compBlocks_bind, compBlocks_pure, Nat.add_zero]
    have hsv' : validSaveV isWct layer (match targetLeaf with | some tl => if tl = base then saveV else none | none => none) := by
      cases targetLeaf with
      | none => trivial
      | some tl =>
        by_cases hEq : tl = base
        · simp only [hEq, ↓reduceIte]; exact hsv
        · simp only [hEq, ↓reduceIte]; trivial
    rw [compBlocks_leafM h isWct skSeed layer tree base _ hsv']
    simp
  | succ height ih =>
    intro base
    unfold treehashM
    rw [compBlocks_bind, ih (2 * base), compBlocks_bind, ih (2 * base + 1),
        compBlocks_bind, compBlocks_hQuery, blocks_wireH]
    have hend : ∀ (r : Node) (a1 s1 a2 s2 : List Node),
      compBlocks h (match targetLeaf with
        | none => pure (r, [], [])
        | some tl =>
            if tl / 2 ^ height = 2 * base then pure (r, a1, s1)
            else if tl / 2 ^ height = 2 * base + 1 then pure (r, a2, s2)
            else pure (r, [], [])) = 0 := by
      intro r a1 s1 a2 s2
      cases targetLeaf with
      | none => rfl
      | some tl => dsimp only; split_ifs <;> rfl
    rw [hend, Nat.add_zero]
    have hpow : 2 ^ (height + 1) = 2 ^ height + 2 ^ height := by rw [pow_succ]; omega
    have hpos : 1 ≤ 2 ^ height := Nat.one_le_pow height 2 (by decide)
    rw [hpow, Nat.add_mul]
    omega

theorem compBlocks_keygenIdeal (h : Hash) (sk : SecretKey) :
    compBlocks h (keygenIdeal sk) = KEYGEN_BLOCKS := by
  unfold keygenIdeal
  rw [compBlocks_bind, compBlocks_treehashM h false (skSeedOf sk) 4 0 none none trivial (htHeight 4) 0]
  generalize evalWithAnswerFn h (treehashM false (skSeedOf sk) 4 0 none none (htHeight 4) 0) = res
  rcases res with ⟨root, a, s⟩
  simp only [compBlocks_pure, Bool.false_eq_true, ↓reduceIte, htHeight, leafBlocks, KEYGEN_BLOCKS]
  norm_num

theorem compBlocks_signWctLoop (h : Hash) (skSeed : BitVec 128) (pos : Nat) (coords : WctCoords) :
    ∀ rem roots sigNodes, rem ≤ WCT_K →
      compBlocks h (signWctLoop skSeed pos coords rem roots sigNodes) =
        88575 * rem + (if rem = 5 then 88576 else 0) := by
  intro rem
  induction rem with
  | zero => intro _ _ _; simp [signWctLoop]
  | succ rem ih =>
    intro roots sigNodes hrem
    unfold signWctLoop
    dsimp only
    have hsv : validSaveV true (WCT_K - (rem + 1)) (some fun ci =>
        if hi : ci < WCT_LC then (wctUnrank (coords ⟨WCT_K - (rem + 1), by unfold WCT_K; omega⟩).2 ⟨ci, hi⟩).val else 0) := by
      intro ci hci
      simp only [leafL, leafMaxStep, ite_true] at hci ⊢
      rw [dif_pos hci]
      have hlt := (wctUnrank (coords ⟨WCT_K - (rem + 1), by unfold WCT_K; omega⟩).2 ⟨ci, hci⟩).isLt
      simp only [WCT_WC]; omega
    rw [compBlocks_bind, compBlocks_treehashM h true skSeed _ pos _ _ hsv _ 0]
    generalize evalWithAnswerFn h (treehashM true skSeed _ pos _ _ (wctHeight (WCT_K - (rem + 1))) 0) = res
    rcases res with ⟨rootJ, authJ, chainsJ⟩
    rw [ih _ _ (by omega)]
    simp only [leafBlocks, ite_true]
    have hcases : rem = 0 ∨ rem = 1 ∨ rem = 2 ∨ rem = 3 ∨ rem = 4 := by unfold WCT_K at hrem; omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl <;> simp [wctHeight, WCT_K]

/-! ### Functional Correctness (`signIdeal → verifyIdeal`) -/

theorem evalWithAnswerFn_searchLoop_some {β : Type} (h : Hash)
    (inputs : Nat → Query) (decode : BitVec 256 → Option β) :
    ∀ fuel ctr0 ctr v,
      evalWithAnswerFn h (searchLoop inputs decode fuel ctr0) = some (ctr, v) →
      ctr0 ≤ ctr ∧ ctr < ctr0 + fuel ∧ decode (h (inputs ctr)) = some v := by
  intro fuel
  induction fuel with
  | zero => intro ctr0 ctr v heq; simp [searchLoop] at heq
  | succ fuel ih =>
    intro ctr0 ctr v heq
    unfold searchLoop at heq
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at heq
    cases hd : decode (h (inputs ctr0)) with
    | some v0 =>
      rw [hd] at heq
      simp only [evalWithAnswerFn_pure, Option.some.injEq, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      exact ⟨le_rfl, by omega, hd⟩
    | none =>
      rw [hd] at heq
      obtain ⟨h1, h2, h3⟩ := ih (ctr0 + 1) ctr v heq
      exact ⟨by omega, by omega, h3⟩

theorem evalWithAnswerFn_authClimbM_append (h : Hash) (isWct : Bool) (layer tree : Nat) :
    ∀ auth1 auth2 lvl nidx cur,
      evalWithAnswerFn h (authClimbM isWct layer tree lvl nidx cur (auth1 ++ auth2)) =
        evalWithAnswerFn h (authClimbM isWct layer tree (lvl + auth1.length) (nidx / 2 ^ auth1.length)
          (evalWithAnswerFn h (authClimbM isWct layer tree lvl nidx cur auth1)) auth2) := by
  intro auth1
  induction auth1 with
  | nil => intro auth2 lvl nidx cur; simp [authClimbM]
  | cons sib rest ih =>
    intro auth2 lvl nidx cur
    simp only [List.cons_append, authClimbM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, List.length_cons]
    rw [ih auth2 (lvl + 1) (nidx / 2)]
    rw [show lvl + 1 + rest.length = lvl + (rest.length + 1) by omega]
    rw [Nat.div_div_eq_div_mul, show 2 * 2 ^ rest.length = 2 ^ (rest.length + 1) by rw [pow_succ]; ring]

private theorem evalWithAnswerFn_goChains_append (h : Hash) (isWct : Bool) (layer tree leaf maxStep : Nat)
    (vf : Nat → Nat) :
    ∀ cs1 cs2 ci acc,
      evalWithAnswerFn h (verifyTreeM.goChains isWct layer tree leaf vf maxStep ci (cs1 ++ cs2) acc) =
        evalWithAnswerFn h (verifyTreeM.goChains isWct layer tree leaf vf maxStep (ci + cs1.length) cs2
          ((evalWithAnswerFn h (verifyTreeM.goChains isWct layer tree leaf vf maxStep ci cs1 acc)).reverse)) := by
  intro cs1
  induction cs1 with
  | nil => intro cs2 ci acc; simp [verifyTreeM.goChains]
  | cons nd rest ih =>
    intro cs2 ci acc
    simp only [List.cons_append, verifyTreeM.goChains, evalWithAnswerFn_bind, List.length_cons]
    rw [ih cs2 (ci + 1), show ci + 1 + rest.length = ci + (rest.length + 1) by omega]

private theorem evalWithAnswerFn_goChains_rev (h : Hash) (isWct : Bool) (layer tree leaf maxStep : Nat)
    (vf : Nat → Nat) :
    ∀ cs ci acc,
      evalWithAnswerFn h (verifyTreeM.goChains isWct layer tree leaf vf maxStep ci cs acc) =
        acc.reverse ++ evalWithAnswerFn h (verifyTreeM.goChains isWct layer tree leaf vf maxStep ci cs []) := by
  intro cs
  induction cs with
  | nil => intro ci acc; simp [verifyTreeM.goChains]
  | cons nd rest ih =>
    intro ci acc
    simp only [verifyTreeM.goChains, evalWithAnswerFn_bind]
    rw [ih (ci + 1), ih (ci + 1) [_], List.reverse_cons, List.append_assoc]
    simp

theorem evalWithAnswerFn_leafM_spec (h : Hash) (isWct : Bool) (skSeed : BitVec 128)
    (layer tree leaf : Nat) (saveV : Option (Nat → Nat)) (hsv : validSaveV isWct layer saveV) :
    let res := evalWithAnswerFn h (leafM isWct skSeed layer tree leaf saveV)
    res.1 = (evalWithAnswerFn h (leafM isWct skSeed layer tree leaf none)).1 ∧
    (∀ vf, saveV = some vf →
      res.2.length = leafL isWct layer ∧
      evalWithAnswerFn h (verifyTreeM isWct layer tree leaf 0 vf res.2 []) = res.1) := by
  set L := leafL isWct layer
  set maxStep := leafMaxStep isWct layer
  have hsplit : ∀ (vf : Nat → Nat) ci s, ci < L → vf ci ≤ maxStep →
      let mid := evalWithAnswerFn h (chainM isWct layer tree leaf ci 0 (maxStep - vf ci) s)
      let e := evalWithAnswerFn h (chainM isWct layer tree leaf ci (maxStep - vf ci) (vf ci) mid)
      e = evalWithAnswerFn h (chainM isWct layer tree leaf ci 0 maxStep s) := by
    intro vf ci s _ hvle
    have hadd := congrArg (evalWithAnswerFn h) (chainM_add isWct layer tree leaf ci (maxStep - vf ci) (vf ci) 0 s)
    rw [evalWithAnswerFn_bind, Nat.zero_add, show maxStep - vf ci + vf ci = maxStep by omega] at hadd
    exact hadd
  have hgo : ∀ rem pair ends endsN saved,
      ends = endsN →
      2 * pair ≤ L → L ≤ 2 * (pair + rem) → 2 * (pair + rem) ≤ L + 1 →
      (∀ vf, saveV = some vf →
        saved.length = 2 * pair ∧
        evalWithAnswerFn h (verifyTreeM.goChains isWct layer tree leaf vf maxStep 0 saved.reverse []) = ends.reverse) →
      let r1 := evalWithAnswerFn h (leafM.goPairs isWct skSeed layer tree leaf saveV L maxStep pair rem ends saved)
      let r0 := evalWithAnswerFn h (leafM.goPairs isWct skSeed layer tree leaf none L maxStep pair rem endsN [])
      r1.1 = r0.1 ∧
      (∀ vf, saveV = some vf →
        r1.2.length = L ∧
        evalWithAnswerFn h (verifyTreeM.goChains isWct layer tree leaf vf maxStep 0 r1.2 []) = r1.1) := by
    intro rem
    induction rem with
    | zero =>
      intro pair ends endsN saved heq h1 h2 _ hinv
      simp only [leafM.goPairs, evalWithAnswerFn_pure, heq, true_and]
      intro vf hvf
      obtain ⟨hlen, hch⟩ := hinv vf hvf
      have hp : 2 * pair = L := by omega
      exact ⟨by simp [hlen, hp], by rw [hch, heq]⟩
    | succ rem ih =>
      intro pair ends endsN saved heq h1 h2 h3 hinv
      unfold leafM.goPairs
      simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
      set ans := h (wirePrf isWct layer tree leaf pair skSeed)
      set s0 := seedNode (ans.extractLsb' 0 128)
      set s1 := seedNode (ans.extractLsb' 128 128)
      cases saveV with
      | none =>
        simp only [chainWithSave, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
        by_cases hci1 : 2 * pair + 1 < L
        · simp only [hci1, ↓reduceIte, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
          exact ih (pair + 1) _ _ _ (by simp [heq]) (by omega) (by omega) (by omega) (fun _ hc => by cases hc)
        · simp only [hci1, ↓reduceIte]
          have hrem0 : rem = 0 := by omega
          subst hrem0
          simp [leafM.goPairs, heq]
      | some vf =>
        simp only [chainWithSave, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
        have he0 : evalWithAnswerFn h (chainM isWct layer tree leaf (2 * pair) (maxStep - vf (2 * pair)) (vf (2 * pair))
            (evalWithAnswerFn h (chainM isWct layer tree leaf (2 * pair) 0 (maxStep - vf (2 * pair)) s0))) =
            evalWithAnswerFn h (chainM isWct layer tree leaf (2 * pair) 0 maxStep s0) :=
          hsplit vf (2 * pair) s0 (by omega) (hsv (2 * pair) (by omega))
        set mid0 := evalWithAnswerFn h (chainM isWct layer tree leaf (2 * pair) 0 (maxStep - vf (2 * pair)) s0)
        set e0 := evalWithAnswerFn h (chainM isWct layer tree leaf (2 * pair) 0 maxStep s0)
        rw [he0]
        obtain ⟨hlen, hch⟩ := hinv vf rfl
        have hch1 : evalWithAnswerFn h (verifyTreeM.goChains isWct layer tree leaf vf maxStep 0 (mid0 :: saved).reverse []) =
            (e0 :: ends).reverse := by
          rw [List.reverse_cons, evalWithAnswerFn_goChains_append, hch, List.length_reverse, hlen]
          simp only [Nat.zero_add, verifyTreeM.goChains, evalWithAnswerFn_bind, evalWithAnswerFn_pure,
            List.reverse_cons, List.reverse_reverse, he0]
        by_cases hci1 : 2 * pair + 1 < L
        · simp only [hci1, ↓reduceIte, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
          have he1 : evalWithAnswerFn h (chainM isWct layer tree leaf (2 * pair + 1) (maxStep - vf (2 * pair + 1)) (vf (2 * pair + 1))
              (evalWithAnswerFn h (chainM isWct layer tree leaf (2 * pair + 1) 0 (maxStep - vf (2 * pair + 1)) s1))) =
              evalWithAnswerFn h (chainM isWct layer tree leaf (2 * pair + 1) 0 maxStep s1) :=
            hsplit vf (2 * pair + 1) s1 hci1 (hsv (2 * pair + 1) hci1)
          set mid1 := evalWithAnswerFn h (chainM isWct layer tree leaf (2 * pair + 1) 0 (maxStep - vf (2 * pair + 1)) s1)
          set e1 := evalWithAnswerFn h (chainM isWct layer tree leaf (2 * pair + 1) 0 maxStep s1)
          rw [he1]
          have hch2 : evalWithAnswerFn h (verifyTreeM.goChains isWct layer tree leaf vf maxStep 0 (mid1 :: mid0 :: saved).reverse []) =
              (e1 :: e0 :: ends).reverse := by
            rw [List.reverse_cons, evalWithAnswerFn_goChains_append, hch1, List.length_reverse, List.length_cons, hlen]
            simp only [Nat.zero_add, verifyTreeM.goChains, evalWithAnswerFn_bind, evalWithAnswerFn_pure,
              List.reverse_cons, List.reverse_reverse, he1]
          exact ih (pair + 1) _ _ _ (by simp [heq]) (by omega) (by omega) (by omega) (fun vf' hvf' => by
            injection hvf' with hEq; subst hEq
            exact ⟨by simp [hlen]; omega, hch2⟩)
        · simp only [hci1, ↓reduceIte]
          have hrem0 : rem = 0 := by omega
          subst hrem0
          have hL : 2 * pair + 1 = L := by omega
          simp only [leafM.goPairs, evalWithAnswerFn_pure, heq, true_and]
          intro vf' hvf'
          injection hvf' with hEq; subst hEq
          exact ⟨by simp [hlen, hL], by rw [hch1, heq]⟩
  have hres := hgo ((L + 1) / 2) 0 [] [] [] rfl (by omega) (by omega) (by omega)
    (fun vf _ => ⟨rfl, by simp [verifyTreeM.goChains]⟩)
  unfold leafM
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]
  constructor
  · rw [hres.1]
  · intro vf hvf
    obtain ⟨hlen, hch⟩ := hres.2 vf hvf
    refine ⟨hlen, ?_⟩
    unfold verifyTreeM
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, authClimbM, evalWithAnswerFn_pure]
    rw [hch]

theorem evalWithAnswerFn_treehashM_spec (h : Hash) (isWct : Bool) (skSeed : BitVec 128)
    (layer tree : Nat) (targetLeaf : Option Nat) (saveV : Option (Nat → Nat))
    (hsv : validSaveV isWct layer saveV) :
    ∀ height base,
      let res := evalWithAnswerFn h (treehashM isWct skSeed layer tree targetLeaf saveV height base)
      res.1 = (evalWithAnswerFn h (treehashM isWct skSeed layer tree none none height base)).1 ∧
      (∀ tl vf, targetLeaf = some tl → saveV = some vf → tl / 2 ^ height = base →
        res.2.2.length = leafL isWct layer ∧
        res.2.1.length = height ∧
        evalWithAnswerFn h (verifyTreeM isWct layer tree tl height vf res.2.2 res.2.1) = res.1) := by
  intro height
  induction height with
  | zero =>
    intro base
    unfold treehashM
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    have hsv' : validSaveV isWct layer (match targetLeaf with | some tl => if tl = base then saveV else none | none => none) := by
      cases targetLeaf with
      | none => trivial
      | some tl =>
        by_cases heq : tl = base
        · simp only [heq, ↓reduceIte]; exact hsv
        · simp only [heq, ↓reduceIte]; trivial
    have hlf := evalWithAnswerFn_leafM_spec h isWct skSeed layer tree base _ hsv'
    refine ⟨hlf.1, fun tl vf htl hvf hdiv => ?_⟩
    subst htl hvf
    simp only [pow_zero, Nat.div_one] at hdiv
    subst hdiv
    simp only [↓reduceIte] at hlf ⊢
    obtain ⟨hlen, hv⟩ := hlf.2 vf rfl
    exact ⟨hlen, rfl, hv⟩
  | succ height ih =>
    intro base
    unfold treehashM
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    have ihL := ih (2 * base)
    have ihR := ih (2 * base + 1)
    set resL := evalWithAnswerFn h (treehashM isWct skSeed layer tree targetLeaf saveV height (2 * base))
    set resR := evalWithAnswerFn h (treehashM isWct skSeed layer tree targetLeaf saveV height (2 * base + 1))
    set root := ansNode (h (wireH isWct layer tree base (height + 1) resL.1 resR.1))
    have hfst : (evalWithAnswerFn h (match targetLeaf with
        | none => pure (root, [], [])
        | some tl =>
            if tl / 2 ^ height = 2 * base then pure (root, resL.2.1 ++ [resR.1], resL.2.2)
            else if tl / 2 ^ height = 2 * base + 1 then pure (root, resR.2.1 ++ [resL.1], resR.2.2)
            else pure (root, [], []))).1 = root := by
      cases targetLeaf with
      | none => rfl
      | some tl => dsimp only; split_ifs <;> rfl
    refine ⟨?_, fun tl vf htl hvf hdiv => ?_⟩
    · rw [hfst]
      simp only [evalWithAnswerFn_pure, root]
      rw [ihL.1, ihR.1]
    · subst htl hvf
      dsimp only
      have hcases : tl / 2 ^ height = 2 * base ∨ tl / 2 ^ height = 2 * base + 1 := by
        have h2 : (tl / 2 ^ height) / 2 = base := by
          rw [Nat.div_div_eq_div_mul, ← pow_succ]; exact hdiv
        omega
      rcases hcases with hL | hR
      · simp only [hL, ↓reduceIte, evalWithAnswerFn_pure]
        obtain ⟨hsvL, hlenL, hverL⟩ := ihL.2 tl vf rfl rfl hL
        refine ⟨hsvL, by simp [hlenL], ?_⟩
        unfold verifyTreeM at hverL ⊢
        simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at hverL ⊢
        rw [evalWithAnswerFn_authClimbM_append, hverL, hlenL, Nat.zero_add, hL]
        simp only [authClimbM, Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_cancel_left _ (by decide : 0 < 2),
          evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure, root]
      · have hne : ¬ (2 * base + 1 = 2 * base) := by omega
        simp only [hR, hne, ↓reduceIte, evalWithAnswerFn_pure]
        obtain ⟨hsvR, hlenR, hverR⟩ := ihR.2 tl vf rfl rfl hR
        refine ⟨hsvR, by simp [hlenR], ?_⟩
        unfold verifyTreeM at hverR ⊢
        simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at hverR ⊢
        rw [evalWithAnswerFn_authClimbM_append, hverR, hlenR, Nat.zero_add, hR]
        have hmod : (2 * base + 1) % 2 ≠ 0 := by omega
        have hdv : (2 * base + 1) / 2 = base := by omega
        simp only [authClimbM, hmod, ↓reduceIte, hdv,
          evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure, root]

private theorem sliceNodes_eq (nodes : Fin TOTAL_NODES → Node) (start len : Nat) (sub : List Node)
    (hlen : sub.length = len) (hbound : start + len ≤ TOTAL_NODES)
    (hget : ∀ i (hi : i < len), nodes ⟨start + i, by omega⟩ = sub.getD i 0) :
    sliceNodes nodes start len = sub := by
  apply List.ext_getElem
  · simp [sliceNodes, hlen]
  · intro i hi1 hi2
    simp only [sliceNodes, List.getElem_map, List.getElem_range]
    have hi : i < len := by simp [sliceNodes] at hi1; exact hi1
    rw [dif_pos (by omega), hget i hi]
    simp [List.getD_eq_getElem?_getD, hi2]

private theorem getD_append_left {α : Type} [Inhabited α] (l1 l2 : List α) (i : Nat) (d : α)
    (hi : i < l1.length) : (l1 ++ l2).getD i d = l1.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem getD_append_right {α : Type} [Inhabited α] (l1 l2 : List α) (i : Nat) (d : α)
    (hi : l1.length ≤ i) : (l1 ++ l2).getD i d = l2.getD (i - l1.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

theorem htSigBase_step (l : Nat) (hl : l < D_LAYERS) :
    htSigBase l + htL l + htHeight l = htSigBase (l + 1) := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 := by unfold D_LAYERS at hl; omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl <;> decide

theorem htSigBase_le (l : Nat) : htSigBase l ≤ TOTAL_NODES := by
  unfold htSigBase TOTAL_NODES; split <;> omega

theorem wctSigBase_step (j : Nat) (hj : j < WCT_K) :
    wctSigBase j + WCT_LC + wctHeight j = wctSigBase (j + 1) := by
  have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by unfold WCT_K at hj; omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl <;> decide

theorem wctSigBase_le (j : Nat) : wctSigBase j ≤ 66 := by
  unfold wctSigBase; split <;> omega

private def remPosBound (rem : Nat) : Nat :=
  if rem = 5 then 2 ^ 43 else if rem = 4 then 2 ^ 34 else if rem = 3 then 2 ^ 25 else 2 ^ (8 * rem)

private theorem signHtLoop_counter_bounds (h : Hash) (seed : BitVec 128) (rem pos : Nat) (root : Node)
    (ns : List Node) (cs : List (BitVec 24)) (ons : List Node) (ocs : List (BitVec 24))
    (good : ∀ c ∈ cs, c.toNat < M_WOTS)
    (signed : evalWithAnswerFn h (signHtLoop seed rem pos root ns cs) = some (ons, ocs)) :
    ∀ c ∈ ocs, c.toNat < M_WOTS := by
  induction rem generalizing pos root ns cs with
  | zero =>
    simp only [signHtLoop, evalWithAnswerFn_pure, Option.some.injEq, Prod.mk.injEq] at signed
    rw [← signed.2]; simpa using good
  | succ rem ih =>
    unfold signHtLoop at signed
    rw [evalWithAnswerFn_bind] at signed
    generalize hs : evalWithAnswerFn h (searchLoop _ (decodeWots _) M_WOTS 0) = found at signed
    cases found with
    | none => simp at signed
    | some pair =>
      rcases pair with ⟨ctr, digits⟩
      obtain ⟨_, hc, _⟩ := evalWithAnswerFn_searchLoop_some h _ _ M_WOTS 0 ctr digits hs
      simp only [evalWithAnswerFn_bind] at signed
      apply ih _ _ _ _ _ signed
      intro c hmem
      rcases List.mem_cons.mp hmem with rfl | hm
      · exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hc
      · exact good _ hm

private theorem getD_counter_bounded (xs : List (BitVec 24)) (i : Nat) (good : ∀ c ∈ xs, c.toNat < M_WOTS) :
    (xs.getD i 0).toNat < M_WOTS := by
  rw [List.getD_eq_getElem?_getD]
  cases he : xs[i]? with
  | none => decide
  | some c => exact good c (List.mem_of_getElem? he)

theorem honest_correct (h : Hash) (sk : SecretKey) (msg : Message)
    (pk : PublicKey) (sig : Bytes S_BYTES)
    (hkg : evalWithAnswerFn h (keygenIdeal sk) = some pk)
    (hsg : evalWithAnswerFn h (signIdeal (sk, msg)) = some sig) :
    evalWithAnswerFn h (verifyIdeal (msg, pk, sig)) = some () := by
  unfold keygenIdeal at hkg
  rw [evalWithAnswerFn_bind] at hkg
  generalize hkg_th : evalWithAnswerFn h (treehashM false (skSeedOf sk) 4 0 none none (htHeight 4) 0) = kgRes at hkg
  rcases kgRes with ⟨topRoot, kgAuth, kgSv⟩
  simp only [evalWithAnswerFn_pure, Option.some.injEq] at hkg
  unfold signIdeal at hsg
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at hsg
  set r := (h (wirePrfMsg (skPrfOf sk) msg)).extractLsb' 0 128
  cases hf : evalWithAnswerFn h (searchLoop (fun c => wireHMsg c r msg) decodeHMsg M_FTS 0) with
  | none => rw [hf] at hsg; simp at hsg
  | some pFts =>
    rw [hf] at hsg
    rcases pFts with ⟨ctrFts, posBv, coords⟩
    obtain ⟨_, hctrFtsLt, hdecHMsg⟩ := evalWithAnswerFn_searchLoop_some h _ _ M_FTS 0 ctrFts (posBv, coords) hf
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at hsg
    set wctRes := evalWithAnswerFn h (signWctLoop (skSeedOf sk) posBv.toNat coords WCT_K [] [])
    set frRoot := ansNode (h (wireForestRoot posBv.toNat wctRes.1))
    cases hht : evalWithAnswerFn h (signHtLoop (skSeedOf sk) D_LAYERS posBv.toNat frRoot wctRes.2 []) with
    | none => rw [hht] at hsg; simp at hsg
    | some htRes =>
      rw [hht] at hsg
      rcases htRes with ⟨allNodes, ctrsHt⟩
      simp only [evalWithAnswerFn_pure, Option.some.injEq] at hsg
      set pSig : ParsedSig := {
        r := r
        nodes := fun k => allNodes.getD k.val 0
        ctrFts := BitVec.ofNat 28 ctrFts
        ctrsHt := fun l => ctrsHt.getD l.val 0
      }
      -- Analyze WCT loop: roots, length, prefix preservation, and verification agreement
      have hwctInv : ∀ rem roots accNodes, rem ≤ WCT_K → accNodes.length = wctSigBase (WCT_K - rem) →
          let res := evalWithAnswerFn h (signWctLoop (skSeedOf sk) posBv.toNat coords rem roots accNodes)
          res.2.length = 66 ∧
          (∀ i < accNodes.length, res.2.getD i 0 = accNodes.getD i 0) ∧
          (∀ (nodes : Fin TOTAL_NODES → Node),
            (∀ k : Fin TOTAL_NODES, k.val < 66 → nodes k = res.2.getD k.val 0) →
            evalWithAnswerFn h (verifyWctLoop posBv.toNat coords nodes rem roots) = res.1) := by
        intro rem
        induction rem with
        | zero =>
          intro roots accNodes _ hlen
          simp only [signWctLoop, verifyWctLoop, evalWithAnswerFn_pure]
          exact ⟨by simpa [WCT_K, wctSigBase] using hlen, fun _ _ => trivial, fun _ _ => trivial⟩
        | succ rem ih =>
          intro roots accNodes hrem hlen
          unfold signWctLoop
          rw [evalWithAnswerFn_bind]
          set j := WCT_K - (rem + 1)
          set cr := coords ⟨j, by dsimp only [j]; unfold WCT_K; omega⟩
          set vf : Nat → Nat := fun ci => if hi : ci < WCT_LC then (wctUnrank cr.2 ⟨ci, hi⟩).val else 0
          have hsv : validSaveV true j (some vf) := by
            intro ci hci; simp only [leafL, leafMaxStep, ite_true] at hci ⊢
            simp only [vf, hci, ↓reduceDIte]
            have := (wctUnrank cr.2 ⟨ci, hci⟩).isLt; simp only [WCT_WC]; omega
          have hdiv : cr.1.val / 2 ^ wctHeight j = 0 := Nat.div_eq_of_lt cr.1.isLt
          have hthSpec := (evalWithAnswerFn_treehashM_spec h true (skSeedOf sk) j posBv.toNat (some cr.1.val) (some vf) hsv (wctHeight j) 0).2
            cr.1.val vf rfl rfl hdiv
          generalize hthEq : evalWithAnswerFn h (treehashM true (skSeedOf sk) j posBv.toNat (some cr.1.val) (some vf) (wctHeight j) 0) = th
          rw [hthEq] at hthSpec
          rcases th with ⟨rootJ, authJ, chainsJ⟩
          obtain ⟨hlenCh, hlenAuth, hverTree⟩ := hthSpec
          dsimp only at hlenCh hlenAuth hverTree ⊢
          simp only [leafL, ↓reduceIte] at hlenCh
          have hjLt : j < 5 := by dsimp only [j]; unfold WCT_K; omega
          have hstepJ := wctSigBase_step j hjLt
          have hjSucc : j + 1 = WCT_K - rem := by dsimp only [j]; unfold WCT_K at hrem ⊢; omega
          have haccNewLen : (accNodes ++ chainsJ ++ authJ).length = wctSigBase (WCT_K - rem) := by
            simp only [List.length_append, hlen, hlenCh, hlenAuth]
            rw [← hjSucc, ← hstepJ]
          obtain ⟨hfinLen, hpres, hihVer⟩ := ih (rootJ :: roots) (accNodes ++ chainsJ ++ authJ) (by omega) haccNewLen
          refine ⟨hfinLen, fun i hi => ?_, fun nodes hnodes => ?_⟩
          · rw [hpres i (by simp [List.length_append]; omega)]
            rw [List.append_assoc, getD_append_left _ _ i 0 hi]
          · unfold verifyWctLoop
            rw [evalWithAnswerFn_bind]
            have hbase : wctSigBase j = accNodes.length := by
              rw [hlen]
            have hle66 := wctSigBase_le (j + 1)
            have hLC : WCT_LC = 4 := rfl
            have hchEq : sliceNodes nodes (wctSigBase j) WCT_LC = chainsJ := by
              apply sliceNodes_eq nodes (wctSigBase j) WCT_LC chainsJ hlenCh
                (by simp only [TOTAL_NODES]; omega)
              intro i hi
              have hlt70 : wctSigBase j + i < 66 := by omega
              rw [hnodes ⟨wctSigBase j + i, by simp [TOTAL_NODES]; omega⟩ hlt70]
              have hltNew : wctSigBase j + i < (accNodes ++ chainsJ ++ authJ).length := by
                simp only [List.length_append, hlenCh, hlenAuth, hbase] at *; omega
              rw [hpres _ hltNew, getD_append_left (accNodes ++ chainsJ) authJ _ 0 (by simp [List.length_append, hbase, hlenCh]; omega)]
              rw [getD_append_right accNodes chainsJ _ 0 (by omega)]
              rw [show wctSigBase j + i - accNodes.length = i by omega]
            have hauthEq : sliceNodes nodes (wctSigBase j + WCT_LC) (wctHeight j) = authJ := by
              apply sliceNodes_eq nodes (wctSigBase j + WCT_LC) (wctHeight j) authJ hlenAuth
                (by simp only [TOTAL_NODES]; omega)
              intro i hi
              have hlt70 : wctSigBase j + WCT_LC + i < 66 := by omega
              rw [hnodes ⟨wctSigBase j + WCT_LC + i, by simp [TOTAL_NODES]; omega⟩ hlt70]
              have hltNew : wctSigBase j + WCT_LC + i < (accNodes ++ chainsJ ++ authJ).length := by
                simp only [List.length_append, hlenCh, hlenAuth, hbase] at *; omega
              rw [hpres _ hltNew, getD_append_right (accNodes ++ chainsJ) authJ _ 0
                (by simp [List.length_append, hbase, hlenCh])]
              have hsub : wctSigBase j + WCT_LC + i - (accNodes ++ chainsJ).length = i := by
                simp only [List.length_append, hbase, hlenCh]; omega
              rw [hsub]
            change evalWithAnswerFn h (verifyWctLoop posBv.toNat coords nodes rem
              (evalWithAnswerFn h (verifyTreeM true j posBv.toNat cr.1.val (wctHeight j) vf
                (sliceNodes nodes (wctSigBase j) WCT_LC) (sliceNodes nodes (wctSigBase j + WCT_LC) (wctHeight j))) :: roots)) = _
            rw [hchEq, hauthEq, hverTree]
            exact hihVer nodes hnodes
      -- Analyze HT loop: prefix preservation, ctr preservation, and top-root recovery
      have htopEq0 : topRoot = (evalWithAnswerFn h (treehashM false (skSeedOf sk) 4 0 none none (htHeight 4) 0)).1 := by
        rw [hkg_th]
      have hhtInv : ∀ rem remPos curRoot accNodes accCtrs resNodes resCtrs,
          rem ≤ D_LAYERS →
          remPos < remPosBound rem →
          accNodes.length = htSigBase (D_LAYERS - rem) →
          accCtrs.length = D_LAYERS - rem →
          (rem = 0 → curRoot = topRoot) →
          evalWithAnswerFn h (signHtLoop (skSeedOf sk) rem remPos curRoot accNodes accCtrs) = some (resNodes, resCtrs) →
          (∀ i < accNodes.length, resNodes.getD i 0 = accNodes.getD i 0) ∧
          (∀ i < accCtrs.length, resCtrs.getD i 0 = accCtrs.reverse.getD i 0) ∧
          evalWithAnswerFn h (verifyHtLoop (fun k => resNodes.getD k.val 0) (fun l => resCtrs.getD l.val 0)
            rem remPos curRoot) = some topRoot := by
        intro rem
        induction rem with
        | zero =>
          intro remPos curRoot accNodes accCtrs resNodes resCtrs _ _ _ _ htop hEq
          simp only [signHtLoop, evalWithAnswerFn_pure, Option.some.injEq, Prod.mk.injEq] at hEq
          rcases hEq with ⟨rfl, rfl⟩
          refine ⟨fun _ _ => rfl, fun _ _ => rfl, ?_⟩
          simp [verifyHtLoop, htop rfl]
        | succ rem ih =>
          intro remPos curRoot accNodes accCtrs resNodes resCtrs hrem hposB hlenN hlenC _ hEq
          unfold signHtLoop at hEq
          rw [evalWithAnswerFn_bind] at hEq
          set l := D_LAYERS - (rem + 1)
          set hl := htHeight l
          set leaf := remPos % 2 ^ hl
          set tree := remPos / 2 ^ hl
          cases hs : evalWithAnswerFn h (searchLoop (fun c => wireHWots l tree leaf c curRoot) (decodeWots l) M_WOTS 0) with
          | none => rw [hs] at hEq; simp at hEq
          | some pWots =>
            rw [hs] at hEq
            rcases pWots with ⟨ctrL, vHt⟩
            obtain ⟨_, hctrLt, hdecWots⟩ := evalWithAnswerFn_searchLoop_some h _ _ M_WOTS 0 ctrL vHt hs
            dsimp only at hEq
            rw [evalWithAnswerFn_bind] at hEq
            set vf : Nat → Nat := htVf vHt
            have hsv : validSaveV false l (some vf) :=
              htVf_validSaveV ((decodeWots_some_iff _ _ vHt).mp hdecWots).2
            have hdiv : leaf / 2 ^ hl = 0 := Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity))
            have hthAll := evalWithAnswerFn_treehashM_spec h false (skSeedOf sk) l tree (some leaf) (some vf) hsv hl 0
            generalize hthEq : evalWithAnswerFn h (treehashM false (skSeedOf sk) l tree (some leaf) (some vf) hl 0) = th at hEq
            rw [hthEq] at hthAll
            rcases th with ⟨nextRoot, authL, chainsL⟩
            obtain ⟨hlenCh, hlenAuth, hverTree⟩ := hthAll.2 leaf vf rfl rfl hdiv
            dsimp only at hlenCh hlenAuth hverTree hEq
            have hlLt : l < D_LAYERS := by dsimp only [l]; unfold D_LAYERS at *; omega
            have hnextLenN : (accNodes ++ chainsL ++ authL).length = htSigBase (D_LAYERS - rem) := by
              have hstep := htSigBase_step l hlLt
              have hsucc : l + 1 = D_LAYERS - rem := by omega
              simp only [List.length_append, hlenN, hlenCh, hlenAuth, leafL, Bool.false_eq_true, ↓reduceIte]
              rw [← hsucc]; exact hstep
            have hnextLenC : (BitVec.ofNat 24 ctrL :: accCtrs).length = D_LAYERS - rem := by
              simp only [List.length_cons, hlenC]; omega
            have htreeB : tree < remPosBound rem := by
              have hdivPow : remPosBound (rem + 1) = 2 ^ hl * remPosBound rem := by
                have hcases : rem = 0 ∨ rem = 1 ∨ rem = 2 ∨ rem = 3 ∨ rem = 4 := by unfold D_LAYERS at hrem; omega
                rcases hcases with rfl | rfl | rfl | rfl | rfl <;>
                  (simp only [remPosBound, hl, l, D_LAYERS, htHeight]; norm_num)
              exact Nat.div_lt_of_lt_mul (by rw [← hdivPow]; exact hposB)
            have htopNext : rem = 0 → nextRoot = topRoot := by
              intro hrem0
              subst hrem0
              have hl4 : l = 4 := by simp [l, D_LAYERS]
              have htree0 : tree = 0 := by simp [remPosBound] at htreeB; omega
              have htopEq := hthAll.1
              dsimp only at htopEq
              simp only [hl4, htree0, hl] at htopEq
              exact htopEq.trans htopEq0.symm
            obtain ⟨hpresN, hpresC, hihVer⟩ := ih tree nextRoot (accNodes ++ chainsL ++ authL)
              (BitVec.ofNat 24 ctrL :: accCtrs) resNodes resCtrs (by omega) htreeB hnextLenN hnextLenC htopNext hEq
            refine ⟨fun i hi => ?_, fun i hi => ?_, ?_⟩
            · rw [hpresN i (by simp [List.length_append]; omega)]
              rw [List.append_assoc, getD_append_left _ _ i 0 hi]
            · rw [hpresC i (by simp [List.length_cons]; omega)]
              rw [List.reverse_cons, getD_append_left _ _ i 0 (by simp [hi])]
            · unfold verifyHtLoop
              rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
              have hctrGet : resCtrs.getD l 0 = BitVec.ofNat 24 ctrL := by
                rw [hpresC l (by simp [List.length_cons, hlenC, l])]
                rw [List.reverse_cons, getD_append_right _ _ l 0 (by simp [hlenC, l])]
                simp [hlenC, l]
              have hctrNat : (resCtrs.getD l 0).toNat = ctrL := by
                rw [hctrGet, BitVec.toNat_ofNat]
                exact Nat.mod_eq_of_lt (lt_trans hctrLt (by unfold M_WOTS; norm_num))
              have hdec' : decodeWots l (h (wireHWots l tree leaf (resCtrs.getD l 0).toNat curRoot)) = some vHt := by
                rw [hctrNat]; exact hdecWots
              change evalWithAnswerFn h (match decodeWots l (h (wireHWots l tree leaf (resCtrs.getD l 0).toNat curRoot)) with
                | none => pure none
                | some vHt' => do
                    let nextRoot ← verifyTreeM false l tree leaf hl (htVf vHt')
                      (sliceNodes (fun k => resNodes.getD k.val 0) (htSigBase l) (htL l))
                      (sliceNodes (fun k => resNodes.getD k.val 0) (htSigBase l + htL l) hl)
                    verifyHtLoop (fun k => resNodes.getD k.val 0) (fun l' => resCtrs.getD l'.val 0) rem tree nextRoot) = some topRoot
              rw [hdec']
              dsimp only
              rw [evalWithAnswerFn_bind]
              have hbase : htSigBase l = accNodes.length := hlenN.symm.trans (by rfl)
              have hboundN : htSigBase l + htL l + hl ≤ TOTAL_NODES := by
                rw [htSigBase_step l hlLt]; exact htSigBase_le _
              have hlenCh' : chainsL.length = htL l := by simpa [leafL] using hlenCh
              have hchEq : sliceNodes (fun k => resNodes.getD k.val 0) (htSigBase l) (htL l) = chainsL := by
                apply sliceNodes_eq _ (htSigBase l) (htL l) chainsL hlenCh' (by omega)
                intro i hi
                dsimp only
                rw [hpresN (htSigBase l + i) (by simp [List.length_append, hbase, hlenCh']; omega)]
                rw [getD_append_left (accNodes ++ chainsL) authL _ 0 (by simp [List.length_append, hbase, hlenCh']; omega)]
                rw [getD_append_right accNodes chainsL _ 0 (by omega)]
                rw [show htSigBase l + i - accNodes.length = i by omega]
              have hauthEq : sliceNodes (fun k => resNodes.getD k.val 0) (htSigBase l + htL l) hl = authL := by
                apply sliceNodes_eq _ (htSigBase l + htL l) hl authL hlenAuth hboundN
                intro i hi
                dsimp only
                rw [hpresN (htSigBase l + htL l + i) (by simp [List.length_append, hbase, hlenCh', hlenAuth]; omega)]
                rw [getD_append_right (accNodes ++ chainsL) authL _ 0 (by simp [List.length_append, hbase, hlenCh'])]
                have hsub : htSigBase l + htL l + i - (accNodes ++ chainsL).length = i := by
                  simp only [List.length_append, hbase, hlenCh']; omega
                rw [hsub]
              rw [hchEq, hauthEq, hverTree]
              exact hihVer
      -- Combine WCT and HT invariants on verifyIdeal
      obtain ⟨hwctLen, _, hwctVer⟩ := hwctInv WCT_K [] [] le_rfl (by simp [WCT_K, wctSigBase])
      have hposB5 : posBv.toNat < remPosBound D_LAYERS := by
        simpa [remPosBound, D_LAYERS] using posBv.isLt
      obtain ⟨hhtPresN, _, hhtVer⟩ := hhtInv D_LAYERS posBv.toNat frRoot wctRes.2 [] allNodes ctrsHt
        le_rfl hposB5 (by simpa [htSigBase, D_LAYERS] using hwctLen) (by simp [D_LAYERS]) (by simp [D_LAYERS]) hht
      have hctrBounds := signHtLoop_counter_bounds h _ _ _ _ _ [] _ _ (by simp) hht
      have hfits : Encodable pSig := by
        constructor
        · exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hctrFtsLt
        · intro i; exact getD_counter_bounded _ i.val hctrBounds
      rw [← hsg]
      unfold verifyIdeal
      simp only [decodeSig_encodeSig pSig hfits, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
      have hftsNat : pSig.ctrFts.toNat = ctrFts := by
        simp only [pSig, BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt (lt_trans hctrFtsLt (by unfold M_FTS; norm_num))
      have hdecH' : decodeHMsg (h (wireHMsg pSig.ctrFts.toNat pSig.r msg)) = some (posBv, coords) := by
        rw [hftsNat]; exact hdecHMsg
      rw [hdecH']
      simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
      have hwctNodes : ∀ k : Fin TOTAL_NODES, k.val < 66 → pSig.nodes k = wctRes.2.getD k.val 0 := by
        intro k hk
        exact hhtPresN k.val (by rw [hwctLen]; exact hk)
      rw [hwctVer pSig.nodes hwctNodes]
      change evalWithAnswerFn h (match evalWithAnswerFn h (verifyHtLoop pSig.nodes pSig.ctrsHt D_LAYERS posBv.toNat frRoot) with
        | none => pure none
        | some tr => if nodeLo tr = pk then pure (some ()) else pure none) = some ()
      rw [hhtVer]
      simp only [evalWithAnswerFn_pure, hkg, ↓reduceIte]

end ShrincsGolfCandidate.Wct5.Scheme
