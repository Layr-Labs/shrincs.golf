import ShrincsGolfCandidate.W3.Spec.Cpors
import ShrincsGolfCandidate.W3.Spec.Hypertree

/-!
# Wave 3 (`S = 3,939 B`, `B2`) Frozen Specification, Wire Codec, and Trace Interface

* **Wire codec (`encodeSig` / `decodeSig`):** exact bijective little-endian codec for
  `R_lo[16] || CPORS[1616] || HT[2288] || rhc[4] || wotsCtr[5 × 3]` with both round-trip proofs.
* **Trace interface (`TraceResult`, `projectRun`, `trace`, `Refines`)** as in Wave 2.
* **Scheme-level theorems:** `verifyTrace_compressions_le` (`≤ 3,200`),
  `verificationCompressionLimit_of_refines`, `honest_eq_specHonest`,
  `everyMessageSucceeds_eq_spec`, `securityExperiment_eq_spec`.
-/

namespace ShrincsGolfCandidate.W3.Spec
open ShrincsGolf OracleComp

/-! ### Parsed signature and bijective little-endian wire codec -/

/-- Decoded Wave 3 signature (`S = 3,939 B`). The WOTS+C counters live inside `ht` but are
serialised at the tail of the wire format. -/
structure ParsedSig where
  rlo : Bytes 16
  cp : CpSig
  ht : HtSig
  rhc : Bytes 4

/-- Encode the CPORS part (`1,616 B`): `chain[9×16] || oct[92×16]`. -/
def encodeCp (s : CpSig) : Bytes CP_BYTES :=
  BitVec.cast (by decide) (leCat (leCatVec s.chain) (leCatVec s.oct))

def decodeCp (b : Bytes CP_BYTES) : CpSig :=
  let raw : BitVec (9 * 128 + 92 * 128) := BitVec.cast (by decide) b
  let c : BitVec (9 * 128) := raw.extractLsb' 0 (9 * 128)
  let o : BitVec (92 * 128) := raw.extractLsb' (9 * 128) (92 * 128)
  ⟨fun j : Fin 9 => c.extractLsb' (j.val * 128) 128,
    fun j : Fin 92 => o.extractLsb' (j.val * 128) 128⟩

theorem decodeCp_encode (s : CpSig) : decodeCp (encodeCp s) = s := by
  rcases s with ⟨c, o⟩
  simp only [decodeCp, encodeCp, BitVec.cast_cast, BitVec.cast_eq,
    extractLsb'_leCat_left, extractLsb'_leCat_right, extractLsb'_leCatVec]

theorem encodeCp_decode (b : Bytes CP_BYTES) : encodeCp (decodeCp b) = b := by
  simp only [encodeCp, decodeCp, leCatVec_extractLsb', leCat_extractLsb',
    BitVec.cast_cast, BitVec.cast_eq]

/-- Encode the node part of one hypertree layer (`wotsSig[320] || xmssAuth[16 * hp]`). -/
def encodeLayerNodes {hp : Nat} (s : LayerSig hp) : Bytes (layerNodeBytes hp) :=
  BitVec.cast (by unfold layerNodeBytes WOTS_SIG_BYTES WOTS_ELL; ring)
    (leCat (leCatVec s.wotsSig) (leCatVec s.xmssAuth))

/-- Decode one hypertree layer from its node bytes and its tail counter. -/
def decodeLayerNodes {hp : Nat} (ctr : Bytes 3) (b : Bytes (layerNodeBytes hp)) : LayerSig hp :=
  let raw : BitVec (20 * 128 + hp * 128) :=
    BitVec.cast (by unfold layerNodeBytes WOTS_SIG_BYTES WOTS_ELL; ring) b
  let wRaw : BitVec (20 * 128) := raw.extractLsb' 0 (20 * 128)
  let aRaw : BitVec (hp * 128) := raw.extractLsb' (20 * 128) (hp * 128)
  ⟨ctr, fun i : Fin 20 => wRaw.extractLsb' (i.val * 128) 128,
    fun j : Fin hp => aRaw.extractLsb' (j.val * 128) 128⟩

theorem decodeLayerNodes_encode {hp : Nat} (s : LayerSig hp) :
    decodeLayerNodes s.wotsCtr (encodeLayerNodes s) = s := by
  rcases s with ⟨ctr, wsig, auth⟩
  simp only [decodeLayerNodes, encodeLayerNodes, BitVec.cast_cast, BitVec.cast_eq,
    extractLsb'_leCat_left, extractLsb'_leCat_right, extractLsb'_leCatVec]

theorem encodeLayerNodes_decode {hp : Nat} (ctr : Bytes 3) (b : Bytes (layerNodeBytes hp)) :
    encodeLayerNodes (decodeLayerNodes ctr b) = b := by
  simp only [encodeLayerNodes, decodeLayerNodes, leCatVec_extractLsb', leCat_extractLsb',
    BitVec.cast_cast, BitVec.cast_eq]

/-- Encode the 5 hypertree node blocks bottom-to-top (`2,288 B`). -/
def encodeHtNodes (ht : HtSig) : Bytes HT_NODE_BYTES :=
  BitVec.cast (by decide)
    (leCat (encodeLayerNodes ht.l0)
      (leCat (encodeLayerNodes ht.l1)
        (leCat (encodeLayerNodes ht.l2)
          (leCat (encodeLayerNodes ht.l3) (encodeLayerNodes ht.l4)))))

/-- Encode the 5 WOTS+C counters (`15 B`, layer 0 first). -/
def encodeCtrs (ht : HtSig) : Bytes 15 :=
  BitVec.cast (by decide)
    (leCat ht.l0.wotsCtr (leCat ht.l1.wotsCtr (leCat ht.l2.wotsCtr
      (leCat ht.l3.wotsCtr ht.l4.wotsCtr))))

/-- Decode the hypertree from its node bytes and the counter tail. -/
def decodeHt (b : Bytes HT_NODE_BYTES) (c : Bytes 15) : HtSig :=
  let w9 := 8 * layerNodeBytes 9
  let w8 := 8 * layerNodeBytes 8
  let raw : BitVec (w9 + (w9 + (w9 + (w8 + w8)))) := BitVec.cast (by decide) b
  let b0 : BitVec w9 := raw.extractLsb' 0 w9
  let r1 : BitVec (w9 + (w9 + (w8 + w8))) := raw.extractLsb' w9 (w9 + (w9 + (w8 + w8)))
  let b1 : BitVec w9 := r1.extractLsb' 0 w9
  let r2 : BitVec (w9 + (w8 + w8)) := r1.extractLsb' w9 (w9 + (w8 + w8))
  let b2 : BitVec w9 := r2.extractLsb' 0 w9
  let r3 : BitVec (w8 + w8) := r2.extractLsb' w9 (w8 + w8)
  let b3 : BitVec w8 := r3.extractLsb' 0 w8
  let b4 : BitVec w8 := r3.extractLsb' w8 w8
  let w3 := 8 * 3
  let craw : BitVec (w3 + (w3 + (w3 + (w3 + w3)))) := BitVec.cast (by decide) c
  let c0 : Bytes 3 := craw.extractLsb' 0 w3
  let cr1 : BitVec (w3 + (w3 + (w3 + w3))) := craw.extractLsb' w3 (w3 + (w3 + (w3 + w3)))
  let c1 : Bytes 3 := cr1.extractLsb' 0 w3
  let cr2 : BitVec (w3 + (w3 + w3)) := cr1.extractLsb' w3 (w3 + (w3 + w3))
  let c2 : Bytes 3 := cr2.extractLsb' 0 w3
  let cr3 : BitVec (w3 + w3) := cr2.extractLsb' w3 (w3 + w3)
  let c3 : Bytes 3 := cr3.extractLsb' 0 w3
  let c4 : Bytes 3 := cr3.extractLsb' w3 w3
  ⟨decodeLayerNodes c0 b0, decodeLayerNodes c1 b1, decodeLayerNodes c2 b2,
    decodeLayerNodes c3 b3, decodeLayerNodes c4 b4⟩

theorem decodeHt_encode (ht : HtSig) : decodeHt (encodeHtNodes ht) (encodeCtrs ht) = ht := by
  rcases ht with ⟨l0, l1, l2, l3, l4⟩
  simp only [decodeHt, encodeHtNodes, encodeCtrs, BitVec.cast_cast, BitVec.cast_eq,
    extractLsb'_leCat_left, extractLsb'_leCat_right, decodeLayerNodes_encode]

theorem encodeHt_decode (b : Bytes HT_NODE_BYTES) (c : Bytes 15) :
    encodeHtNodes (decodeHt b c) = b ∧ encodeCtrs (decodeHt b c) = c := by
  constructor
  · simp only [encodeHtNodes, decodeHt, encodeLayerNodes_decode, leCat_extractLsb',
      BitVec.cast_cast, BitVec.cast_eq]
  · simp only [encodeCtrs, decodeHt, decodeLayerNodes, leCat_extractLsb', BitVec.cast_eq]

/-- Frozen wire encoder (`S = 3,939 B`). -/
def encodeSig (s : ParsedSig) : Bytes SIG_BYTES :=
  BitVec.cast (by decide)
    (leCat s.rlo (leCat (encodeCp s.cp) (leCat (encodeHtNodes s.ht)
      (leCat s.rhc (encodeCtrs s.ht)))))

/-- Frozen wire decoder (`S = 3,939 B`). -/
def decodeSig (b : Bytes SIG_BYTES) : ParsedSig :=
  let wr := 8 * 16
  let wc := 8 * CP_BYTES
  let wh := 8 * HT_NODE_BYTES
  let wx := 8 * 4
  let wt := 8 * 15
  let raw : BitVec (wr + (wc + (wh + (wx + wt)))) := BitVec.cast (by decide) b
  let rlo : Bytes 16 := raw.extractLsb' 0 wr
  let r1 : BitVec (wc + (wh + (wx + wt))) := raw.extractLsb' wr (wc + (wh + (wx + wt)))
  let cpRaw : BitVec wc := r1.extractLsb' 0 wc
  let r2 : BitVec (wh + (wx + wt)) := r1.extractLsb' wc (wh + (wx + wt))
  let htRaw : BitVec wh := r2.extractLsb' 0 wh
  let r3 : BitVec (wx + wt) := r2.extractLsb' wh (wx + wt)
  let rhc : Bytes 4 := r3.extractLsb' 0 wx
  let ctrs : Bytes 15 := r3.extractLsb' wx wt
  ⟨rlo, decodeCp cpRaw, decodeHt htRaw ctrs, rhc⟩

theorem decodeSig_encodeSig (s : ParsedSig) : decodeSig (encodeSig s) = s := by
  rcases s with ⟨rlo, cp, ht, rhc⟩
  unfold decodeSig
  dsimp only
  rw [encodeSig, BitVec.cast_cast, BitVec.cast_eq]
  rw [extractLsb'_leCat_left, extractLsb'_leCat_right, extractLsb'_leCat_left,
    extractLsb'_leCat_right, extractLsb'_leCat_left, extractLsb'_leCat_right,
    extractLsb'_leCat_left, extractLsb'_leCat_right, decodeCp_encode, decodeHt_encode]

theorem encodeSig_decodeSig (b : Bytes SIG_BYTES) : encodeSig (decodeSig b) = b := by
  unfold decodeSig
  dsimp only
  rw [encodeSig]
  dsimp only
  rw [encodeCp_decode, (encodeHt_decode _ _).1, (encodeHt_decode _ _).2]
  rw [leCat_extractLsb', leCat_extractLsb', leCat_extractLsb', leCat_extractLsb',
    BitVec.cast_cast, BitVec.cast_eq]

theorem encodeSig_inj : Function.Injective encodeSig := fun a b h => by
  have := congrArg decodeSig h
  simpa [decodeSig_encodeSig] using this

theorem decodeSig_inj : Function.Injective decodeSig := fun a b h => by
  have := congrArg encodeSig h
  simpa [encodeSig_decodeSig] using this

/-! ### Frozen `Spec.trace` and refinement interface -/

/-- Output and compression count projected from `ShrincsGolf.RunResult`, dropping `cycles`. -/
structure TraceResult (α : Type) where
  output : Option α
  compressions : Nat
  deriving DecidableEq

/-- Forget `cycles` from a machine `RunResult`, preserving `(output, compressions)`. -/
def projectRun {α : Type} (r : RunResult α) : TraceResult α :=
  ⟨r.output, r.compressions⟩

/-! ### `H_msg` bounded-retry grinding -/

def hmsgGrindLoop (msg : Message) (rlo : Bytes 16) (rhi : BitVec 4) :
    Nat → Nat → OracleComp HashSpec (Option (Nat × BitVec 256) × Nat)
  | 0, _ => pure (none, 0)
  | rem + 1, ctr => do
      let d ← hashHmsg rlo (rhcOf rhi ctr) msg
      if cpAccept d then
        pure (some (ctr, d), 1)
      else do
        let (res, n) ← hmsgGrindLoop msg rlo rhi rem (ctr + 1)
        pure (res, n + 1)

def hmsgGrind (msg : Message) (rlo : Bytes 16) (rhi : BitVec 4) :
    OracleComp HashSpec (Option (Nat × BitVec 256) × Nat) :=
  hmsgGrindLoop msg rlo rhi T_CPORS 0

theorem eval_hmsgGrindLoop_some (H : Hash) (msg : Message) (rlo : Bytes 16) (rhi : BitVec 4) :
    ∀ (rem ctr : Nat) (c : Nat) (d : BitVec 256),
      (evalWithAnswerFn H (hmsgGrindLoop msg rlo rhi rem ctr)).1 = some (c, d) →
      evalWithAnswerFn H (hashHmsg rlo (rhcOf rhi c) msg) = d ∧ cpAccept d = true
  | 0, _, _, _, h => by simp [hmsgGrindLoop] at h
  | rem + 1, ctr, c, d, h => by
      simp only [hmsgGrindLoop, evalWithAnswerFn_bind] at h
      split_ifs at h with hg
      · simp only [evalWithAnswerFn_pure, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨rfl, hg⟩
      · simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure] at h
        exact eval_hmsgGrindLoop_some H msg rlo rhi rem (ctr + 1) c d h

theorem hmsgGrindLoop_ctr_lt (H : Hash) (msg : Message) (rlo : Bytes 16) (rhi : BitVec 4) :
    ∀ (rem ctr : Nat) (c : Nat) (d : BitVec 256),
      (evalWithAnswerFn H (hmsgGrindLoop msg rlo rhi rem ctr)).1 = some (c, d) →
      c < ctr + rem
  | 0, _, _, _, h => by simp [hmsgGrindLoop] at h
  | rem + 1, ctr, c, d, h => by
      simp only [hmsgGrindLoop, evalWithAnswerFn_bind] at h
      split_ifs at h with hg
      · simp only [evalWithAnswerFn_pure, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        omega
      · simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure] at h
        have := hmsgGrindLoop_ctr_lt H msg rlo rhi rem (ctr + 1) c d h
        omega

/-- Specification trace for `.keygen` (`326,911` compressions, always succeeds). -/
def keygenTrace (sk : SecretKey) : OracleComp HashSpec (TraceResult PublicKey) := do
  let pk ← keygenCore sk
  pure ⟨some pk, KEYGEN_COMPRESSIONS⟩

/-- Specification trace for `.sign`. -/
def signTrace (sk : SecretKey) (msg : Message) :
    OracleComp HashSpec (TraceResult (Bytes SIG_BYTES)) := do
  let (rlo, rhi) ← hashR sk msg
  let (gOpt, trials) ← hmsgGrind msg rlo rhi
  match gOpt with
  | none => pure ⟨none, R_COMPRESSIONS + trials⟩
  | some (ctr, d) => do
      let pos := hmsgPos d
      let sorted := cpSorted d
      let (cpRoot, cpSig) ← cpSign pos sorted sk
      let (htOpt, htComp) ← htSign sk pos cpRoot
      match htOpt with
      | none => pure ⟨none, R_COMPRESSIONS + trials + CP_SIGN_COMPRESSIONS + htComp⟩
      | some htSig =>
          let sig := encodeSig ⟨rlo, cpSig, htSig, rhcOf rhi ctr⟩
          pure ⟨some sig, R_COMPRESSIONS + trials + CP_SIGN_COMPRESSIONS + htComp⟩

/-- Canonical-form check performed right after `H_msg`: PoW, strictly ascending indices,
Octopus size `≤ 92`, and all unused Octopus slots zero. -/
def cpCanonical (d : BitVec 256) (cp : CpSig) : Bool :=
  cpAccept d && octPadZero cp.oct (octSize (cpIdxs d))

/-- Specification trace for `.verify` (universal `≤ 3,200` compressions; early reject after the
single `H_msg` compression on a non-canonical CPORS part or any invalid WOTS+C `digestC`). -/
def verifyTrace (msg : Message) (pk : PublicKey) (sig : Bytes SIG_BYTES) :
    OracleComp HashSpec (TraceResult Unit) := do
  let parsed := decodeSig sig
  let d ← hashHmsg parsed.rlo parsed.rhc msg
  if !cpCanonical d parsed.cp then
    pure ⟨none, 1⟩
  else do
    let pos := hmsgPos d
    let sorted := cpSorted d
    let cpRoot ← cpVerify pos sorted parsed.cp
    let (htPkOpt, htComp) ← htVerify pos cpRoot parsed.ht
    match htPkOpt with
    | none => pure ⟨none, 1 + cpVerifyCompressions sorted + htComp⟩
    | some candPk =>
        let ok := if candPk == pk then some () else none
        pure ⟨ok, 1 + cpVerifyCompressions sorted + htComp⟩

/-- Unified specification trace across all three programs. -/
def trace : (program : Program) → Input W3_SIZES program →
    OracleComp HashSpec (TraceResult (Output W3_SIZES program))
  | .keygen, sk => keygenTrace sk
  | .sign, (sk, msg) => signTrace sk msg
  | .verify, (msg, pk, sig) => verifyTrace msg pk sig

/-! ### Per-program and full submission refinement predicates -/

def RefinesKeygen (submission : Submission) : Prop :=
  ∀ sk : SecretKey, projectRun <$> submission.run .keygen sk = keygenTrace sk

def RefinesSign (submission : Submission) (hs : submission.sizes = W3_SIZES) : Prop :=
  ∀ (sk : SecretKey) (msg : Message),
    (fun r => ⟨r.output.map (cast (congrArg (Output · .sign) hs)), r.compressions⟩) <$>
      submission.run .sign (sk, msg) = signTrace sk msg

def RefinesVerify (submission : Submission) (hs : submission.sizes = W3_SIZES) : Prop :=
  ∀ (msg : Message) (pk : PublicKey) (sig : Bytes W3_SIZES.signature),
    projectRun <$> submission.run .verify
      (msg, pk, cast (congrArg (fun s : Sizes => Bytes s.signature) hs.symm) sig) =
      verifyTrace msg pk sig

/-- A submission refines the frozen Wave 3 specification when `sizes = W3_SIZES` and all three
programs match `Spec.trace` as `OracleComp HashSpec` after projecting `(output, compressions)`. -/
structure Refines (submission : Submission) : Prop where
  sizes_eq : submission.sizes = W3_SIZES
  keygen : RefinesKeygen submission
  sign : RefinesSign submission sizes_eq
  verify : RefinesVerify submission sizes_eq

/-! ### Specification-level honest experiment and exact bridge to `Submission.honest` -/

def specHonest (sk : SecretKey) (msg : Message) : OracleComp HashSpec HonestResult := do
  let mut charges : Program → Nat := fun _ => 0
  let keygen ← keygenTrace sk
  charges := Function.update charges .keygen keygen.compressions
  let some pk := keygen.output
    | return { success := false, compressions := charges }
  let sign ← signTrace sk msg
  charges := Function.update charges .sign sign.compressions
  let some signature := sign.output
    | return { success := false, compressions := charges }
  let verify ← verifyTrace msg pk signature
  charges := Function.update charges .verify verify.compressions
  return { success := verify.output.isSome, compressions := charges }

noncomputable def specEveryMessageSucceeds (sk : SecretKey) : OracleComp HashSpec Bool := do
  let mut allSucceeded := true
  for message in (Finset.univ : Finset Message).toList do
    let result ← specHonest sk message
    allSucceeded := allSucceeded && result.success
  return allSucceeded

private def honestOf (k : OracleComp HashSpec (TraceResult PublicKey))
    (s : OracleComp HashSpec (TraceResult (Bytes SIG_BYTES)))
    (v : PublicKey → Bytes SIG_BYTES → OracleComp HashSpec (TraceResult Unit)) :
    OracleComp HashSpec HonestResult := do
  let mut charges : Program → Nat := fun _ => 0
  let keygen ← k
  charges := Function.update charges .keygen keygen.compressions
  let some pk := keygen.output
    | return { success := false, compressions := charges }
  let sign ← s
  charges := Function.update charges .sign sign.compressions
  let some signature := sign.output
    | return { success := false, compressions := charges }
  let verify ← v pk signature
  charges := Function.update charges .verify verify.compressions
  return { success := verify.output.isSome, compressions := charges }

theorem honest_eq_specHonest {submission : Submission} (href : Refines submission)
    (sk : SecretKey) (msg : Message) :
    submission.honest sk msg = specHonest sk msg := by
  rcases submission with ⟨sizes, layout, image⟩
  rcases href with ⟨hs, hk, hsgn, hv⟩
  dsimp only at hs
  subst hs
  have hk' : projectRun <$> Submission.run ⟨W3_SIZES, layout, image⟩ .keygen sk = keygenTrace sk :=
    hk sk
  have hsgn' : projectRun <$> Submission.run ⟨W3_SIZES, layout, image⟩ .sign (sk, msg) =
      signTrace sk msg := by
    have h := hsgn sk msg
    have hmap : (fun r : RunResult (Output W3_SIZES .sign) =>
        (⟨r.output.map (cast (congrArg (Output · .sign) (rfl : W3_SIZES = W3_SIZES))),
          r.compressions⟩ : TraceResult (Bytes SIG_BYTES))) = projectRun := by
      funext r; cases r with | mk o c m => cases o <;> rfl
    rw [hmap] at h
    exact h
  have hv' : ∀ pk sig,
      projectRun <$> Submission.run ⟨W3_SIZES, layout, image⟩ .verify (msg, pk, sig) =
        verifyTrace msg pk sig := by
    intro pk sig
    simpa only [cast_eq] using hv msg pk sig
  have hL_gen : ∀ (ck : OracleComp HashSpec (RunResult PublicKey))
      (cs : OracleComp HashSpec (RunResult (Bytes SIG_BYTES)))
      (cv : PublicKey → Bytes SIG_BYTES → OracleComp HashSpec (RunResult Unit)),
      (do
        let mut charges : Program → Nat := fun _ => 0
        let keygen ← ck
        charges := Function.update charges .keygen keygen.compressions
        let some pk := keygen.output
          | return { success := false, compressions := charges }
        let sign ← cs
        charges := Function.update charges .sign sign.compressions
        let some signature := sign.output
          | return { success := false, compressions := charges }
        let verify ← cv pk signature
        charges := Function.update charges .verify verify.compressions
        return { success := verify.output.isSome, compressions := charges }) =
      honestOf (projectRun <$> ck) (projectRun <$> cs) (fun pk sig => projectRun <$> cv pk sig) := by
    intro ck cs cv
    unfold honestOf
    dsimp only
    rw [bind_map_left]
    refine bind_congr fun keygen => ?_
    rcases keygen with ⟨ko, kc, km⟩
    cases ko with
    | none => rfl
    | some pk =>
        dsimp only [projectRun]
        rw [bind_map_left]
        refine bind_congr fun sign => ?_
        rcases sign with ⟨so, sc, sm⟩
        cases so with
        | none => rfl
        | some signature =>
            dsimp only [projectRun]
            rw [bind_map_left]
            rfl
  have hL : Submission.honest ⟨W3_SIZES, layout, image⟩ sk msg =
      honestOf (projectRun <$> Submission.run ⟨W3_SIZES, layout, image⟩ .keygen sk)
        (projectRun <$> Submission.run ⟨W3_SIZES, layout, image⟩ .sign (sk, msg))
        (fun pk sig => projectRun <$> Submission.run ⟨W3_SIZES, layout, image⟩ .verify (msg, pk, sig)) := by
    unfold Submission.honest
    convert hL_gen (Submission.run ⟨W3_SIZES, layout, image⟩ .keygen sk)
      (Submission.run ⟨W3_SIZES, layout, image⟩ .sign (sk, msg))
      (fun pk sig => Submission.run ⟨W3_SIZES, layout, image⟩ .verify (msg, pk, sig))
    refine bind_congr fun keygen => ?_
    cases keygen.output with
    | none => rfl
    | some pk =>
        refine bind_congr fun sign => ?_
        cases sign.output with
        | none => rfl
        | some signature =>
            refine bind_congr fun verify => ?_
            rfl
  have hv_fun : (fun pk sig => projectRun <$> Submission.run ⟨W3_SIZES, layout, image⟩ .verify (msg, pk, sig)) =
      (fun pk sig => verifyTrace msg pk sig) := funext fun pk => funext fun sig => hv' pk sig
  have hcongr : ∀ {k₁ k₂ s₁ s₂ v₁ v₂}, k₁ = k₂ → s₁ = s₂ → v₁ = v₂ →
      honestOf k₁ s₁ v₁ = honestOf k₂ s₂ v₂ := by rintro _ _ _ _ _ _ rfl rfl rfl; rfl
  exact hL.trans (hcongr hk' hsgn' hv_fun)

theorem everyMessageSucceeds_eq_spec {submission : Submission} (href : Refines submission)
    (sk : SecretKey) :
    submission.everyMessageSucceeds sk = specEveryMessageSucceeds sk := by
  unfold Submission.everyMessageSucceeds specEveryMessageSucceeds
  simp only [honest_eq_specHonest href]

/-! ### Universal verification compression bound -/

/-- Universal verification compression ceiling: `≤ 3,200` for every oracle, message, pk, and sig. -/
theorem verifyTrace_compressions_le (H : Hash) (msg : Message) (pk : PublicKey)
    (sig : Bytes SIG_BYTES) :
    (evalWithAnswerFn H (verifyTrace msg pk sig)).compressions ≤ VERIFY_MAX_COMPRESSIONS := by
  simp only [verifyTrace, evalWithAnswerFn_bind]
  split_ifs
  · simp only [evalWithAnswerFn_pure]; decide
  · simp only [evalWithAnswerFn_bind]
    set parsed := decodeSig sig
    set d := evalWithAnswerFn H (hashHmsg parsed.rlo parsed.rhc msg)
    set cpRoot := evalWithAnswerFn H (cpVerify (hmsgPos d) (cpSorted d) parsed.cp)
    have hht := eval_htVerify_compressions_le H (hmsgPos d) cpRoot parsed.ht
    have hcp := cpVerifyCompressions_le d
    cases (evalWithAnswerFn H (htVerify (hmsgPos d) cpRoot parsed.ht)).1 <;>
      simp only [evalWithAnswerFn_pure] <;>
      unfold VERIFY_MAX_COMPRESSIONS <;> omega

/-- Any submission satisfying `RefinesVerify` automatically satisfies `VerificationCompressionLimit`. -/
theorem verificationCompressionLimit_of_refines {submission : Submission}
    {hs : submission.sizes = W3_SIZES} (hv : RefinesVerify submission hs) :
    submission.VerificationCompressionLimit := by
  rcases submission with ⟨sizes, layout, image⟩
  dsimp only at hs
  subst hs
  intro H ⟨msg, pk, sig⟩
  have hcomp :
      (evalWithAnswerFn H (Submission.run ⟨W3_SIZES, layout, image⟩ .verify (msg, pk, sig))).compressions =
        (evalWithAnswerFn H (verifyTrace msg pk sig)).compressions := by
    have hv0 : projectRun <$> Submission.run ⟨W3_SIZES, layout, image⟩ .verify (msg, pk, sig) =
        verifyTrace msg pk sig := by simpa only [cast_eq] using hv msg pk sig
    have h := congrArg (fun c => (evalWithAnswerFn H c).compressions) hv0
    rw [evalWithAnswerFn_map] at h
    exact h
  rw [hcomp]
  have hle := verifyTrace_compressions_le H msg pk sig
  have hlim := verify_compression_limit_holds
  calc VERIFICATION_COMPRESSIONS_PER_BYTE_DENOMINATOR *
          (evalWithAnswerFn H (verifyTrace msg pk sig)).compressions
      ≤ VERIFICATION_COMPRESSIONS_PER_BYTE_DENOMINATOR * VERIFY_MAX_COMPRESSIONS :=
        Nat.mul_le_mul_left _ hle
    _ ≤ VERIFICATION_COMPRESSIONS_PER_BYTE_NUMERATOR * SIG_BYTES := hlim

/-! ### Specification-level security experiment and exact bridge to `Submission.securityExperiment` -/

def specSigningOracle (sk : SecretKey) :
    QueryImpl (SigningSpec W3_SIZES)
      (WriterT (SigningLog W3_SIZES) (OracleComp World)) :=
  QueryImpl.withLogging fun request => do
    let run ← liftM (signTrace sk request)
    return run.output

def specInteract (sk : SecretKey) (adversary : Adversary W3_SIZES) (pk : PublicKey) :
    OracleComp World (Option (Forgery W3_SIZES) × SigningLog W3_SIZES) :=
  (simulateQ (QueryImpl.ofLift World (WriterT (SigningLog W3_SIZES) (OracleComp World)) +
    specSigningOracle sk) (adversary pk)).run

def specCheckForgery (pk : PublicKey) (log : SigningLog W3_SIZES)
    (forgery : Forgery W3_SIZES) : OracleComp HashSpec Bool := do
  let verify ← verifyTrace forgery.message pk forgery.signature
  return verify.output.isSome && decide (¬ log.Contains forgery.message forgery.signature)

def specGame (adversary : Adversary W3_SIZES) : OracleComp World Bool := do
  let secretKey ← liftM ($ᵗ SecretKey : ProbComp SecretKey)
  let keygen ← liftM (keygenTrace secretKey)
  let some pk := keygen.output | return false
  let (final, log) ← specInteract secretKey adversary pk
  let some forgery := final | return false
  let forged ← liftM (specCheckForgery pk log forgery)
  return decide log.WithinLifetime && forged

def specSecurityExperiment (adversary : Adversary W3_SIZES) : ProbComp (Bool × Nat) :=
  (simulateQ countedOracle (specGame adversary)).run.run' ∅

private theorem map_output_of_projectRun {α : Type} {c : OracleComp HashSpec (RunResult α)}
    {t : OracleComp HashSpec (TraceResult α)} (h : projectRun <$> c = t) :
    (fun r : RunResult α => r.output) <$> c = (fun r : TraceResult α => r.output) <$> t := by
  rw [← h, Functor.map_map]
  rfl

private def signingOf (f : Message → OracleComp HashSpec (Option (Bytes W3_SIZES.signature))) :
    QueryImpl (SigningSpec W3_SIZES)
      (WriterT (SigningLog W3_SIZES) (OracleComp World)) :=
  QueryImpl.withLogging fun request => liftM (f request)

private def signingOfBox {Box : Type → Type} (out : ∀ {α : Type}, Box α → Option α)
    (f : Message → OracleComp HashSpec (Box (Bytes W3_SIZES.signature))) :
    QueryImpl (SigningSpec W3_SIZES)
      (WriterT (SigningLog W3_SIZES) (OracleComp World)) :=
  QueryImpl.withLogging fun request => do
    let run ← liftM (f request)
    return out run

private def gameOf (adversary : Adversary W3_SIZES)
    (ck : SecretKey → OracleComp HashSpec (Option PublicKey))
    (cs : SecretKey → Message → OracleComp HashSpec (Option (Bytes W3_SIZES.signature)))
    (cv : Message → PublicKey → Bytes W3_SIZES.signature → OracleComp HashSpec (Option Unit)) :
    OracleComp World Bool := do
  let secretKey ← liftM ($ᵗ SecretKey : ProbComp SecretKey)
  let pkOpt ← liftM (ck secretKey)
  let some pk := pkOpt | return false
  let (final, log) ←
    (simulateQ (QueryImpl.ofLift World (WriterT (SigningLog W3_SIZES) (OracleComp World)) +
      signingOf (cs secretKey)) (adversary pk)).run
  let some forgery := final | return false
  let forged ← liftM do
    let okOpt ← cv forgery.message pk forgery.signature
    return okOpt.isSome && decide (¬ log.Contains forgery.message forgery.signature)
  return decide log.WithinLifetime && forged

private theorem bind_liftM_map_out {α β : Type} (c : OracleComp HashSpec α) (g : α → β)
    {γ : Type} (k : β → OracleComp World γ) :
    ((liftM c : OracleComp World α) >>= fun x => k (g x)) =
      (liftM (g <$> c) : OracleComp World β) >>= k := by
  rw [liftM_map, bind_map_left]

private theorem signingOfBox_eq {Box : Type → Type} (out : ∀ {α : Type}, Box α → Option α)
    (f : Message → OracleComp HashSpec (Box (Bytes W3_SIZES.signature))) :
    signingOfBox out f = signingOf (fun req => out <$> f req) := by
  unfold signingOfBox signingOf
  congr 1; funext req
  rw [bind_liftM_map_out (f req) out pure, bind_pure]

private theorem gameOf_eq_of_box {Box : Type → Type}
    (out : ∀ {α : Type}, Box α → Option α)
    (adversary : Adversary W3_SIZES)
    (rk : SecretKey → OracleComp HashSpec (Box PublicKey))
    (rs : SecretKey → Message → OracleComp HashSpec (Box (Bytes W3_SIZES.signature)))
    (rv : Message → PublicKey → Bytes W3_SIZES.signature → OracleComp HashSpec (Box Unit)) :
    (do
      let secretKey ← liftM ($ᵗ SecretKey : ProbComp SecretKey)
      let keygen ← liftM (rk secretKey)
      let some pk := out keygen | return false
      let (final, log) ←
        (simulateQ (QueryImpl.ofLift World (WriterT (SigningLog W3_SIZES) (OracleComp World)) +
          signingOfBox out (rs secretKey)) (adversary pk)).run
      let some forgery := final | return false
      let forged ← liftM do
        let verify ← rv forgery.message pk forgery.signature
        return (out verify).isSome && decide (¬ log.Contains forgery.message forgery.signature)
      return decide log.WithinLifetime && forged) =
    gameOf adversary
      (fun sk => out <$> rk sk)
      (fun sk msg => out <$> rs sk msg)
      (fun msg pk sig => out <$> rv msg pk sig) := by
  unfold gameOf
  refine bind_congr fun sk => ?_
  dsimp only
  rw [liftM_map, bind_map_left]
  refine bind_congr fun keygen => ?_
  cases out keygen with
  | none => rfl
  | some pk =>
      rw [signingOfBox_eq]
      refine bind_congr fun res => ?_
      cases res.1 with
      | none => rfl
      | some forgery =>
          dsimp only
          have hcf :
              (rv forgery.message pk forgery.signature >>= fun v =>
                pure ((out v).isSome && decide (¬ res.2.Contains forgery.message forgery.signature))) =
              ((out <$> rv forgery.message pk forgery.signature) >>= fun o =>
                pure (o.isSome && decide (¬ res.2.Contains forgery.message forgery.signature))) := by
            rw [bind_map_left]
          rw [hcf]

/-- Under `Refines`, a submission's `securityExperiment` is identically equal to
`specSecurityExperiment`, enabling Owner D to prove `Security` purely at spec level. -/
theorem securityExperiment_eq_spec {submission : Submission} (href : Refines submission)
    (adversary : Adversary submission.sizes) :
    submission.securityExperiment adversary =
      specSecurityExperiment (cast (congrArg Adversary href.sizes_eq) adversary) := by
  rcases submission with ⟨sizes, layout, image⟩
  rcases href with ⟨hs, hk, hsgn, hv⟩
  dsimp only at hs
  subst hs
  simp only [cast_eq, Submission.securityExperiment, specSecurityExperiment]
  have hk_out : (fun sk => (fun r : RunResult PublicKey => r.output) <$>
        Submission.run ⟨W3_SIZES, layout, image⟩ .keygen sk) =
      (fun sk => (fun r : TraceResult PublicKey => r.output) <$> keygenTrace sk) :=
    funext fun sk => map_output_of_projectRun (hk sk)
  have hsgn_out : (fun sk msg => (fun r : RunResult (Bytes W3_SIZES.signature) => r.output) <$>
        Submission.run ⟨W3_SIZES, layout, image⟩ .sign (sk, msg)) =
      (fun sk msg => (fun r : TraceResult (Bytes W3_SIZES.signature) => r.output) <$> signTrace sk msg) := by
    funext sk msg
    have h := hsgn sk msg
    have hmap : (fun r : RunResult (Output W3_SIZES .sign) =>
        (⟨r.output.map (cast (congrArg (Output · .sign) (rfl : W3_SIZES = W3_SIZES))),
          r.compressions⟩ : TraceResult (Bytes SIG_BYTES))) = projectRun := by
      funext r; cases r with | mk o c m => cases o <;> rfl
    rw [hmap] at h
    exact map_output_of_projectRun h
  have hv_out : (fun msg pk sig => (fun r : RunResult Unit => r.output) <$>
        Submission.run ⟨W3_SIZES, layout, image⟩ .verify (msg, pk, sig)) =
      (fun msg pk sig => (fun r : TraceResult Unit => r.output) <$> verifyTrace msg pk sig) := by
    funext msg pk sig
    have h : projectRun <$> Submission.run ⟨W3_SIZES, layout, image⟩ .verify (msg, pk, sig) =
        verifyTrace msg pk sig := by simpa only [cast_eq] using hv msg pk sig
    exact map_output_of_projectRun h
  have hSub : Submission.game ⟨W3_SIZES, layout, image⟩ adversary =
      gameOf adversary
        (fun sk => (fun r : RunResult PublicKey => r.output) <$>
          Submission.run ⟨W3_SIZES, layout, image⟩ .keygen sk)
        (fun sk msg => (fun r : RunResult (Bytes W3_SIZES.signature) => r.output) <$>
          Submission.run ⟨W3_SIZES, layout, image⟩ .sign (sk, msg))
        (fun msg pk sig => (fun r : RunResult Unit => r.output) <$>
          Submission.run ⟨W3_SIZES, layout, image⟩ .verify (msg, pk, sig)) := by
    have h := gameOf_eq_of_box (Box := RunResult) (fun r => r.output) adversary
      (fun sk => Submission.run ⟨W3_SIZES, layout, image⟩ .keygen sk)
      (fun sk msg => Submission.run ⟨W3_SIZES, layout, image⟩ .sign (sk, msg))
      (fun msg pk sig => Submission.run ⟨W3_SIZES, layout, image⟩ .verify (msg, pk, sig))
    unfold Submission.game Submission.interact Submission.signingOracle Submission.checkForgery
    unfold signingOfBox at h
    convert h
    all_goals first
      | rfl
      | (rename_i a a' ha; obtain rfl := eq_of_heq ha
         cases a.output with
         | none => rfl
         | some pk =>
             refine bind_congr fun res => ?_
             rcases res with ⟨final, log⟩
             cases final with
             | none => rfl
             | some forgery => congr 1)
  have hSpec : specGame adversary =
      gameOf adversary
        (fun sk => (fun r : TraceResult PublicKey => r.output) <$> keygenTrace sk)
        (fun sk msg => (fun r : TraceResult (Bytes W3_SIZES.signature) => r.output) <$> signTrace sk msg)
        (fun msg pk sig => (fun r : TraceResult Unit => r.output) <$> verifyTrace msg pk sig) := by
    have h := gameOf_eq_of_box (Box := TraceResult) (fun r => r.output) adversary
      keygenTrace signTrace verifyTrace
    exact h
  have hcongr : ∀ {ck₁ ck₂ cs₁ cs₂ cv₁ cv₂}, ck₁ = ck₂ → cs₁ = cs₂ → cv₁ = cv₂ →
      gameOf adversary ck₁ cs₁ cv₁ = gameOf adversary ck₂ cs₂ cv₂ := by
    rintro _ _ _ _ _ _ rfl rfl rfl; rfl
  have hgame : Submission.game ⟨W3_SIZES, layout, image⟩ adversary = specGame adversary :=
    hSub.trans ((hcongr hk_out hsgn_out hv_out).trans hSpec.symm)
  rw [hgame]

end ShrincsGolfCandidate.W3.Spec
