import ShrincsGolfCandidate.W2.Spec.Fors
import ShrincsGolfCandidate.W2.Spec.Hypertree

/-!
# Wave 2A (`S = 4,227 B`) Frozen Specification, Wire Codec, and Trace Interface

This is the single frozen interface consumed by all Wave 2 lanes:
* **Wire codec (`encodeSig` / `decodeSig`):** exact little-endian codec for
  `RC[20] || FORS[1888] || 5 × (wotsCtr[3] || WOTS[320] || auth[16*hp])`
  (`RC = powCtr[26 bits] || R[134 bits]`; FORS = six `240 B` tall trees then two `224 B` short
  trees) with the byte round trip `encodeSig_decodeSig` (zero malleable bits), the parsed round
  trip `decodeSig_encodeSig_of_canon` on canonical, in-range signatures, and explicit
  byte-offset extraction lemmas.
* **Trace interface (`TraceResult`, `projectRun`, `trace`, `Refines`):** machine run equals
  `Spec.trace` as `OracleComp HashSpec` after projecting `(output, compressions)` preserving
  query order and repeats.
* **Immediate scheme-level theorems:**
  - `verifyTrace_compressions_le` (`≤ 3,201`) & `verificationCompressionLimit_of_refines`
  - `honest_eq_specHonest` & `everyMessageSucceeds_eq_spec`
  - `verifyTrace_honest_of_sign_some` (full functional completeness for any fixed `H : Hash`)
-/

namespace ShrincsGolfCandidate.W2.Spec
open ShrincsGolf OracleComp

/-! ### Parsed signature and bijective little-endian wire codec -/

/-- Decoded Wave 2A signature (`S = 4,227 B`). -/
structure ParsedSig where
  r : Bytes R_BYTES
  powCtr : Bytes POW_CTR_BYTES
  fors : ForsSig
  ht : HtSig

/-- Encode one FORS tree signature (`240 B = 1,920 bits`): `skVal[16] || auth[14 × 16]`. -/
def encodeForsTreeSig (s : ForsTreeSig) : Bytes FORS_TREE_BYTES :=
  BitVec.cast (by decide) (leCat s.skVal (leCatVec s.auth))

/-- Decode one FORS tree signature (`240 B = 1,920 bits`). -/
def decodeForsTreeSig (b : Bytes FORS_TREE_BYTES) : ForsTreeSig :=
  let raw : BitVec (128 + 14 * 128) := BitVec.cast (by decide) b
  let skVal : Bytes 16 := raw.extractLsb' 0 128
  let authRaw : BitVec (14 * 128) := raw.extractLsb' 128 (14 * 128)
  ⟨skVal, fun j : Fin 14 => authRaw.extractLsb' (j.val * 128) 128⟩

theorem decodeForsTreeSig_encode (s : ForsTreeSig) :
    decodeForsTreeSig (encodeForsTreeSig s) = s := by
  rcases s with ⟨skVal, auth⟩
  simp only [decodeForsTreeSig, encodeForsTreeSig, BitVec.cast_cast, BitVec.cast_eq,
    extractLsb'_leCat_left, extractLsb'_leCat_right, extractLsb'_leCatVec]

theorem encodeForsTreeSig_decode (b : Bytes FORS_TREE_BYTES) :
    encodeForsTreeSig (decodeForsTreeSig b) = b := by
  simp only [encodeForsTreeSig, decodeForsTreeSig, leCatVec_extractLsb', leCat_extractLsb',
    BitVec.cast_cast, BitVec.cast_eq]

/-- Encode one short FORS tree signature (`224 B`): `skVal[16] || auth[13 × 16]`.
The unused slot `auth ⟨13, _⟩` is not carried on the wire. -/
def encodeForsShortTreeSig (s : ForsTreeSig) : Bytes FORS_SHORT_TREE_BYTES :=
  BitVec.cast (by decide) (leCat s.skVal (leCatVec (cutAuth 13 (by omega) s.auth)))

/-- Decode one short FORS tree signature (`224 B`); the unused auth slot is filled with zero. -/
def decodeForsShortTreeSig (b : Bytes FORS_SHORT_TREE_BYTES) : ForsTreeSig :=
  let raw : BitVec (128 + 13 * 128) := BitVec.cast (by decide) b
  let skVal : Bytes 16 := raw.extractLsb' 0 128
  let authRaw : BitVec (13 * 128) := raw.extractLsb' 128 (13 * 128)
  ⟨skVal, padAuth (h := 12) (fun j : Fin 13 => authRaw.extractLsb' (j.val * 128) 128)⟩

theorem encodeForsShortTreeSig_decode (b : Bytes FORS_SHORT_TREE_BYTES) :
    encodeForsShortTreeSig (decodeForsShortTreeSig b) = b := by
  simp only [encodeForsShortTreeSig, decodeForsShortTreeSig]
  rw [cutAuth_padAuth (h := 12) (by omega)]
  simp only [leCatVec_extractLsb', leCat_extractLsb', BitVec.cast_cast, BitVec.cast_eq]

theorem decodeForsShortTreeSig_encode (s : ForsTreeSig)
    (h13 : s.auth ⟨13, by omega⟩ = 0#128) :
    decodeForsShortTreeSig (encodeForsShortTreeSig s) = s := by
  rcases s with ⟨skVal, auth⟩
  simp only [decodeForsShortTreeSig, encodeForsShortTreeSig, BitVec.cast_cast, BitVec.cast_eq,
    extractLsb'_leCat_left, extractLsb'_leCat_right, extractLsb'_leCatVec]
  congr 1
  funext j
  by_cases hj : j.val < 12 + 1
  · rw [padAuth_of_lt _ j hj]; rfl
  · rw [padAuth_of_ge _ j (by omega)]
    have hj13 : j = ⟨13, by omega⟩ := Fin.ext (by have := j.isLt; show j.val = 13; omega)
    rw [hj13]; exact h13.symm

/-- Encode all 8 FORS tree signatures (`1,888 B`): six tall trees then two short trees. -/
def encodeForsSig (f : ForsSig) : Bytes FORS_BYTES :=
  BitVec.cast (by decide)
    (leCat (leCatVec (fun t : Fin 6 => encodeForsTreeSig (f (⟨t.val, by omega⟩ : Fin 8))))
      (leCatVec (fun t : Fin 2 => encodeForsShortTreeSig (f (⟨6 + t.val, by omega⟩ : Fin 8)))))

/-- Decode all 8 FORS tree signatures (`1,888 B`). -/
def decodeForsSig (b : Bytes FORS_BYTES) : ForsSig :=
  let wt := 6 * (8 * FORS_TREE_BYTES)
  let ws := 2 * (8 * FORS_SHORT_TREE_BYTES)
  let raw : BitVec (wt + ws) := BitVec.cast (by decide) b
  let tall : BitVec wt := raw.extractLsb' 0 wt
  let short : BitVec ws := raw.extractLsb' wt ws
  fun t : Fin 8 =>
    if t.val < 6 then
      decodeForsTreeSig (tall.extractLsb' (t.val * (8 * FORS_TREE_BYTES)) (8 * FORS_TREE_BYTES))
    else
      decodeForsShortTreeSig
        (short.extractLsb' ((t.val - 6) * (8 * FORS_SHORT_TREE_BYTES)) (8 * FORS_SHORT_TREE_BYTES))

theorem decodeForsSig_encode_of_canon (f : ForsSig) (hf : ForsCanon f) :
    decodeForsSig (encodeForsSig f) = f := by
  funext t
  have ht8 : t.val < 8 := t.isLt
  simp only [decodeForsSig, encodeForsSig, BitVec.cast_cast, BitVec.cast_eq,
    extractLsb'_leCat_left, extractLsb'_leCat_right]
  by_cases h : t.val < 6
  · rw [if_pos h]
    have hx := extractLsb'_leCatVec
      (fun t : Fin 6 => encodeForsTreeSig (f (⟨t.val, by omega⟩ : Fin 8))) ⟨t.val, h⟩
    rw [hx, decodeForsTreeSig_encode]
    rfl
  · rw [if_neg h]
    have hlt : t.val - 6 < 2 := by omega
    have hx := extractLsb'_leCatVec
      (fun t : Fin 2 => encodeForsShortTreeSig (f (⟨6 + t.val, by omega⟩ : Fin 8)))
      ⟨t.val - 6, hlt⟩
    rw [hx]
    have ht : (⟨6 + (t.val - 6), by omega⟩ : Fin 8) = t := Fin.ext (by show 6 + (t.val - 6) = t.val; omega)
    rw [ht]
    exact decodeForsShortTreeSig_encode (f t)
      (hf t ⟨13, by omega⟩ (by rw [forsHm1_of_ge h]))

theorem encodeForsSig_decode (b : Bytes FORS_BYTES) : encodeForsSig (decodeForsSig b) = b := by
  simp only [encodeForsSig, decodeForsSig]
  have h1 : ∀ t : Fin 6, ((⟨t.val, by omega⟩ : Fin 8).val < 6) = True := fun t => eq_true t.isLt
  have h2 : ∀ t : Fin 2, ((⟨6 + t.val, by omega⟩ : Fin 8).val < 6) = False := fun t =>
    eq_false (by show ¬ (6 + t.val < 6); omega)
  simp only [h1, h2, if_true, if_false, Nat.add_sub_cancel_left, encodeForsTreeSig_decode,
    encodeForsShortTreeSig_decode, leCatVec_extractLsb', leCat_extractLsb', BitVec.cast_cast,
    BitVec.cast_eq]

/-- Encode one hypertree layer (`wotsCtr[3] || wotsSig[320] || xmssAuth[16 * hp]`). -/
def encodeLayerSig {hp : Nat} (s : LayerSig hp) : Bytes (layerSigBytes hp) :=
  BitVec.cast (by unfold layerSigBytes WOTS_CTR_BYTES WOTS_SIG_BYTES WOTS_ELL; ring)
    (leCat s.wotsCtr (leCat (leCatVec s.wotsSig) (leCatVec s.xmssAuth)))

/-- Decode one hypertree layer. -/
def decodeLayerSig {hp : Nat} (b : Bytes (layerSigBytes hp)) : LayerSig hp :=
  let raw : BitVec (24 + (20 * 128 + hp * 128)) :=
    BitVec.cast (by unfold layerSigBytes WOTS_CTR_BYTES WOTS_SIG_BYTES WOTS_ELL; ring) b
  let ctr : Bytes 3 := raw.extractLsb' 0 24
  let rest : BitVec (20 * 128 + hp * 128) := raw.extractLsb' 24 (20 * 128 + hp * 128)
  let wRaw : BitVec (20 * 128) := rest.extractLsb' 0 (20 * 128)
  let aRaw : BitVec (hp * 128) := rest.extractLsb' (20 * 128) (hp * 128)
  ⟨ctr, fun i : Fin 20 => wRaw.extractLsb' (i.val * 128) 128,
    fun j : Fin hp => aRaw.extractLsb' (j.val * 128) 128⟩

theorem decodeLayerSig_encode {hp : Nat} (s : LayerSig hp) :
    decodeLayerSig (encodeLayerSig s) = s := by
  rcases s with ⟨ctr, wsig, auth⟩
  simp only [decodeLayerSig, encodeLayerSig, BitVec.cast_cast, BitVec.cast_eq,
    extractLsb'_leCat_left, extractLsb'_leCat_right, extractLsb'_leCatVec]

theorem encodeLayerSig_decode {hp : Nat} (b : Bytes (layerSigBytes hp)) :
    encodeLayerSig (decodeLayerSig b) = b := by
  simp only [encodeLayerSig, decodeLayerSig, leCatVec_extractLsb', leCat_extractLsb',
    BitVec.cast_cast, BitVec.cast_eq]

/-- Total byte length of the 5-layer hypertree signature (`4*467 + 451 = 2,319 B`). -/
def HT_SIG_BYTES : Nat := 2319

/-- Encode the 5-layer hypertree signature bottom-to-top (`l0 || l1 || l2 || l3 || l4`). -/
def encodeHtSig (ht : HtSig) : Bytes HT_SIG_BYTES :=
  BitVec.cast (by decide)
    (leCat (encodeLayerSig ht.l0)
      (leCat (encodeLayerSig ht.l1)
        (leCat (encodeLayerSig ht.l2)
          (leCat (encodeLayerSig ht.l3) (encodeLayerSig ht.l4)))))

/-- Decode the 5-layer hypertree signature bottom-to-top. -/
def decodeHtSig (b : Bytes HT_SIG_BYTES) : HtSig :=
  let w9 := 8 * layerSigBytes 9
  let w8 := 8 * layerSigBytes 8
  let raw : BitVec (w9 + (w9 + (w9 + (w9 + w8)))) := BitVec.cast (by decide) b
  let b0 : BitVec w9 := raw.extractLsb' 0 w9
  let r1 : BitVec (w9 + (w9 + (w9 + w8))) := raw.extractLsb' w9 (w9 + (w9 + (w9 + w8)))
  let b1 : BitVec w9 := r1.extractLsb' 0 w9
  let r2 : BitVec (w9 + (w9 + w8)) := r1.extractLsb' w9 (w9 + (w9 + w8))
  let b2 : BitVec w9 := r2.extractLsb' 0 w9
  let r3 : BitVec (w9 + w8) := r2.extractLsb' w9 (w9 + w8)
  let b3 : BitVec w9 := r3.extractLsb' 0 w9
  let b4 : BitVec w8 := r3.extractLsb' w9 w8
  ⟨decodeLayerSig b0, decodeLayerSig b1, decodeLayerSig b2, decodeLayerSig b3, decodeLayerSig b4⟩

theorem decodeHtSig_encode (ht : HtSig) : decodeHtSig (encodeHtSig ht) = ht := by
  rcases ht with ⟨l0, l1, l2, l3, l4⟩
  simp only [decodeHtSig, encodeHtSig, BitVec.cast_cast, BitVec.cast_eq,
    extractLsb'_leCat_left, extractLsb'_leCat_right, decodeLayerSig_encode]

theorem encodeHtSig_decode (b : Bytes HT_SIG_BYTES) : encodeHtSig (decodeHtSig b) = b := by
  simp only [encodeHtSig, decodeHtSig, encodeLayerSig_decode, leCat_extractLsb',
    BitVec.cast_cast, BitVec.cast_eq]

/-! ### Packed `RC = powCtr[0,26) || R[0,134)` field round trips -/

theorem getLsbD_hi_false {w s : Nat} (x : BitVec w) (hx : x.toNat < 2 ^ s) :
    ∀ j, s ≤ j → x.getLsbD j = false := fun j hj => by
  unfold BitVec.getLsbD
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hj))

/-- Decoded 32-bit PoW counter of a packed `RC` field. -/
def rcCtr (rc : Bytes 20) : Bytes 4 := (rc.extractLsb' 0 26).setWidth 32

/-- Decoded 134-bit randomizer of a packed `RC` field (zero-extended to `Bytes 17`). -/
def rcR (rc : Bytes 20) : Bytes 17 := (rc.extractLsb' 26 134).setWidth 136

theorem rcCtr_lt (rc : Bytes 20) : (rcCtr rc).toNat < 2 ^ 26 := by
  simp only [rcCtr, BitVec.toNat_setWidth]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (BitVec.isLt _)

theorem rcR_lt (rc : Bytes 20) : (rcR rc).toNat < 2 ^ 134 := by
  simp only [rcR, BitVec.toNat_setWidth]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (BitVec.isLt _)

theorem rcEncode_decode (rc : Bytes 20) : rcEncode (rcCtr rc) (rcR rc) = rc := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [rcEncode, rcCtr, rcR, BitVec.getLsbD_cast, getLsbD_leCat, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_setWidth]
  by_cases h : i < 26
  · simp [h, show i < 32 by omega]
  · simp [h, show i - 26 < 134 by omega, show i - 26 < 136 by omega, show 26 + (i - 26) = i by omega]

theorem rcCtr_encode (c : Bytes 4) (r : Bytes 17) (hc : c.toNat < 2 ^ 26) :
    rcCtr (rcEncode c r) = c := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [rcEncode, rcCtr, BitVec.getLsbD_cast, getLsbD_leCat, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_setWidth]
  by_cases h : i < 26
  · simp [h, hi]
  · have hz := getLsbD_hi_false c hc i (by omega)
    simp [h, hi]; simpa [hi] using hz

theorem rcR_encode (c : Bytes 4) (r : Bytes 17) (hr : r.toNat < 2 ^ 134) :
    rcR (rcEncode c r) = r := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [rcEncode, rcR, BitVec.getLsbD_cast, getLsbD_leCat, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_setWidth]
  by_cases h : i < 134
  · simp [h, hi, show 26 + i < 160 by omega, show ¬ 26 + i < 26 by omega, show 26 + i - 26 = i by omega]
  · have hz := getLsbD_hi_false r hr i (by omega)
    simp [h, hi]; simpa [hi] using hz

/-- Frozen wire encoder (`S = 4,227 B`): `RC[20] || FORS[1888] || HT[2319]` with
`RC = powCtr[0,26) || R[0,134)` (only in-range `powCtr < 2^26`, `R < 2^134` round-trip). -/
def encodeSig (s : ParsedSig) : Bytes SIG_BYTES :=
  BitVec.cast (by decide)
    (leCat (rcEncode s.powCtr s.r) (leCat (encodeForsSig s.fors) (encodeHtSig s.ht)))

/-- Frozen wire decoder (`S = 4,227 B`). Always produces in-range `powCtr`, `R`. -/
def decodeSig (b : Bytes SIG_BYTES) : ParsedSig :=
  let wc := 8 * 20
  let wf := 8 * FORS_BYTES
  let wh := 8 * HT_SIG_BYTES
  let raw : BitVec (wc + (wf + wh)) := BitVec.cast (by decide) b
  let rc : BitVec wc := raw.extractLsb' 0 wc
  let rest : BitVec (wf + wh) := raw.extractLsb' wc (wf + wh)
  let forsRaw : BitVec wf := rest.extractLsb' 0 wf
  let htRaw : BitVec wh := rest.extractLsb' wf wh
  ⟨rcR rc, rcCtr rc, decodeForsSig forsRaw, decodeHtSig htRaw⟩

/-- In-range parsed signature (`powCtr < 2^26`, `R < 2^134`). -/
def ParsedSig.InRange (s : ParsedSig) : Prop := s.powCtr.toNat < 2 ^ 26 ∧ s.r.toNat < 2 ^ 134

theorem decodeSig_inRange (b : Bytes SIG_BYTES) : (decodeSig b).InRange :=
  ⟨rcCtr_lt _, rcR_lt _⟩

/-- Parsed round trip on canonical, in-range signatures
(every unused short-tree auth slot is zero; `powCtr < 2^26`, `R < 2^134`). -/
theorem decodeSig_encodeSig_of_canon (s : ParsedSig) (hs : ForsCanon s.fors) (hin : s.InRange) :
    decodeSig (encodeSig s) = s := by
  rcases s with ⟨r, powCtr, fors, ht⟩
  rcases hin with ⟨hc, hr⟩
  dsimp only at hc hr
  simp only [decodeSig, encodeSig, BitVec.cast_cast, BitVec.cast_eq,
    extractLsb'_leCat_left, extractLsb'_leCat_right, decodeForsSig_encode_of_canon fors hs,
    decodeHtSig_encode]
  congr 1
  · exact rcR_encode _ _ hr
  · exact rcCtr_encode _ _ hc

theorem encodeSig_decodeSig (b : Bytes SIG_BYTES) : encodeSig (decodeSig b) = b := by
  simp only [encodeSig, decodeSig, encodeForsSig_decode, encodeHtSig_decode, rcEncode_decode,
    leCat_extractLsb', BitVec.cast_cast, BitVec.cast_eq]

theorem decodeSig_inj : Function.Injective decodeSig := fun a b h => by
  have := congrArg encodeSig h
  simpa [encodeSig_decodeSig] using this

/-! ### Explicit wire byte-offset slice theorems (for RV64IM verifier refinement) -/

theorem extractLsb'_encodeSig_rc (s : ParsedSig) :
    (encodeSig s).extractLsb' (8 * OFF_R) (8 * RC_BYTES) = rcEncode s.powCtr s.r := by
  simp only [encodeSig, OFF_R, Nat.mul_zero, BitVec.extractLsb'_cast]
  exact extractLsb'_leCat_left _ _

theorem extractLsb'_encodeSig_fors (s : ParsedSig) :
    (encodeSig s).extractLsb' (8 * OFF_FORS) (8 * FORS_BYTES) = encodeForsSig s.fors := by
  simp only [encodeSig, BitVec.extractLsb'_cast]
  rw [extractLsb'_leCat_of_ge _ _ (by unfold OFF_FORS; omega)]
  have hsub : 8 * OFF_FORS - 8 * 20 = 0 := by unfold OFF_FORS; omega
  rw [hsub]
  exact extractLsb'_leCat_left _ _

theorem extractLsb'_encodeSig_ht (s : ParsedSig) :
    (encodeSig s).extractLsb' (8 * OFF_HT_L0) (8 * HT_SIG_BYTES) = encodeHtSig s.ht := by
  simp only [encodeSig, BitVec.extractLsb'_cast]
  rw [extractLsb'_leCat_of_ge _ _ (by unfold OFF_HT_L0; omega)]
  have hsub : 8 * OFF_HT_L0 - 8 * 20 = 8 * FORS_BYTES := by
    decide
  rw [hsub]
  exact extractLsb'_leCat_right _ _

/-! ### Frozen `Spec.trace` and refinement interface -/

/-- Output and compression count projected from `ShrincsGolf.RunResult`, dropping `cycles`. -/
structure TraceResult (α : Type) where
  output : Option α
  compressions : Nat
  deriving DecidableEq

/-- Forget `cycles` from a machine `RunResult`, preserving `(output, compressions)`. -/
def projectRun {α : Type} (r : RunResult α) : TraceResult α :=
  ⟨r.output, r.compressions⟩

/-- Specification trace for `.keygen` (`326,911` compressions, always succeeds). -/
def keygenTrace (sk : SecretKey) : OracleComp HashSpec (TraceResult PublicKey) := do
  let pk ← keygenCore sk
  pure ⟨some pk, KEYGEN_COMPRESSIONS⟩

/-- Specification trace for `.sign`. -/
def signTrace (sk : SecretKey) (msg : Message) :
    OracleComp HashSpec (TraceResult (Bytes SIG_BYTES)) := do
  let r ← hashR sk msg
  let (powOpt, powTrials) ← powGrind msg r
  match powOpt with
  | none => pure ⟨none, R_COMPRESSIONS + powTrials⟩
  | some (powCtr, hmsgDig) => do
      let pos := hmsgPos hmsgDig
      let idxs := hmsgForsIdx hmsgDig
      let (forsRoot, forsSig) ← forsSign pos idxs sk
      let (htOpt, htComp) ← htSign sk pos forsRoot
      match htOpt with
      | none => pure ⟨none, R_COMPRESSIONS + powTrials + FORS_SIGN_COMPRESSIONS + htComp⟩
      | some htSig =>
          let sig := encodeSig ⟨r, powCtr, forsSig, htSig⟩
          pure ⟨some sig, R_COMPRESSIONS + powTrials + FORS_SIGN_COMPRESSIONS + htComp⟩

/-- Specification trace for `.verify` (universal `≤ 3,202` compressions, early reject on invalid
PoW or any invalid WOTS+C `digestC`). -/
def verifyTrace (msg : Message) (pk : PublicKey) (sig : Bytes SIG_BYTES) :
    OracleComp HashSpec (TraceResult Unit) := do
  let parsed := decodeSig sig
  let hmsgDig ← hashHmsg parsed.powCtr msg parsed.r
  if !powGood hmsgDig then
    pure ⟨none, 1⟩
  else do
    let pos := hmsgPos hmsgDig
    let idxs := hmsgForsIdx hmsgDig
    let forsRoot ← forsVerify pos idxs parsed.fors
    let (htPkOpt, htComp) ← htVerify pos forsRoot parsed.ht
    match htPkOpt with
    | none => pure ⟨none, 1 + FORS_VERIFY_COMPRESSIONS + htComp⟩
    | some candPk =>
        let ok := if candPk == pk then some () else none
        pure ⟨ok, 1 + FORS_VERIFY_COMPRESSIONS + htComp⟩

/-- Unified specification trace across all three programs. -/
def trace : (program : Program) → Input W2_SIZES program →
    OracleComp HashSpec (TraceResult (Output W2_SIZES program))
  | .keygen, sk => keygenTrace sk
  | .sign, (sk, msg) => signTrace sk msg
  | .verify, (msg, pk, sig) => verifyTrace msg pk sig

/-! ### Per-program and full submission refinement predicates -/

def RefinesKeygen (submission : Submission) : Prop :=
  ∀ sk : SecretKey, projectRun <$> submission.run .keygen sk = keygenTrace sk

def RefinesSign (submission : Submission) (hs : submission.sizes = W2_SIZES) : Prop :=
  ∀ (sk : SecretKey) (msg : Message),
    (fun r => ⟨r.output.map (cast (congrArg (Output · .sign) hs)), r.compressions⟩) <$>
      submission.run .sign (sk, msg) = signTrace sk msg

def RefinesVerify (submission : Submission) (hs : submission.sizes = W2_SIZES) : Prop :=
  ∀ (msg : Message) (pk : PublicKey) (sig : Bytes W2_SIZES.signature),
    projectRun <$> submission.run .verify
      (msg, pk, cast (congrArg (fun s : Sizes => Bytes s.signature) hs.symm) sig) =
      verifyTrace msg pk sig

/-- A submission refines the frozen Wave 2 specification when `sizes = W2_SIZES` and all three
programs match `Spec.trace` as `OracleComp HashSpec` after projecting `(output, compressions)`. -/
structure Refines (submission : Submission) : Prop where
  sizes_eq : submission.sizes = W2_SIZES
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
  have hk' : projectRun <$> Submission.run ⟨W2_SIZES, layout, image⟩ .keygen sk = keygenTrace sk :=
    hk sk
  have hsgn' : projectRun <$> Submission.run ⟨W2_SIZES, layout, image⟩ .sign (sk, msg) =
      signTrace sk msg := by
    have h := hsgn sk msg
    have hmap : (fun r : RunResult (Output W2_SIZES .sign) =>
        (⟨r.output.map (cast (congrArg (Output · .sign) (rfl : W2_SIZES = W2_SIZES))),
          r.compressions⟩ : TraceResult (Bytes SIG_BYTES))) = projectRun := by
      funext r; cases r with | mk o c m => cases o <;> rfl
    rw [hmap] at h
    exact h
  have hv' : ∀ pk sig,
      projectRun <$> Submission.run ⟨W2_SIZES, layout, image⟩ .verify (msg, pk, sig) =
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
  have hL : Submission.honest ⟨W2_SIZES, layout, image⟩ sk msg =
      honestOf (projectRun <$> Submission.run ⟨W2_SIZES, layout, image⟩ .keygen sk)
        (projectRun <$> Submission.run ⟨W2_SIZES, layout, image⟩ .sign (sk, msg))
        (fun pk sig => projectRun <$> Submission.run ⟨W2_SIZES, layout, image⟩ .verify (msg, pk, sig)) := by
    unfold Submission.honest
    convert hL_gen (Submission.run ⟨W2_SIZES, layout, image⟩ .keygen sk)
      (Submission.run ⟨W2_SIZES, layout, image⟩ .sign (sk, msg))
      (fun pk sig => Submission.run ⟨W2_SIZES, layout, image⟩ .verify (msg, pk, sig))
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
  have hv_fun : (fun pk sig => projectRun <$> Submission.run ⟨W2_SIZES, layout, image⟩ .verify (msg, pk, sig)) =
      (fun pk sig => verifyTrace msg pk sig) := funext fun pk => funext fun sig => hv' pk sig
  have hcongr : ∀ {k₁ k₂ s₁ s₂ v₁ v₂}, k₁ = k₂ → s₁ = s₂ → v₁ = v₂ →
      honestOf k₁ s₁ v₁ = honestOf k₂ s₂ v₂ := by rintro _ _ _ _ _ _ rfl rfl rfl; rfl
  exact hL.trans (hcongr hk' hsgn' hv_fun)

theorem everyMessageSucceeds_eq_spec {submission : Submission} (href : Refines submission)
    (sk : SecretKey) :
    submission.everyMessageSucceeds sk = specEveryMessageSucceeds sk := by
  unfold Submission.everyMessageSucceeds specEveryMessageSucceeds
  simp only [honest_eq_specHonest href]

/-! ### Universal verification compression bound & full functional completeness -/

/-- Universal verification compression ceiling: `≤ 3,201` for every oracle, message, pk, and sig. -/
theorem verifyTrace_compressions_le (H : Hash) (msg : Message) (pk : PublicKey)
    (sig : Bytes SIG_BYTES) :
    (evalWithAnswerFn H (verifyTrace msg pk sig)).compressions ≤ VERIFY_MAX_COMPRESSIONS := by
  simp only [verifyTrace, evalWithAnswerFn_bind]
  split_ifs
  · simp only [evalWithAnswerFn_pure]; decide
  · simp only [evalWithAnswerFn_bind]
    set parsed := decodeSig sig
    set hmsgDig := evalWithAnswerFn H (hashHmsg parsed.powCtr msg parsed.r)
    set forsRoot := evalWithAnswerFn H (forsVerify (hmsgPos hmsgDig) (hmsgForsIdx hmsgDig) parsed.fors)
    have hht := eval_htVerify_compressions_le H (hmsgPos hmsgDig) forsRoot parsed.ht
    cases (evalWithAnswerFn H (htVerify (hmsgPos hmsgDig) forsRoot parsed.ht)).1 <;>
      simp only [evalWithAnswerFn_pure] <;>
      unfold VERIFY_MAX_COMPRESSIONS <;> omega

/-- Any submission satisfying `RefinesVerify` automatically satisfies `VerificationCompressionLimit`. -/
theorem verificationCompressionLimit_of_refines {submission : Submission}
    {hs : submission.sizes = W2_SIZES} (hv : RefinesVerify submission hs) :
    submission.VerificationCompressionLimit := by
  rcases submission with ⟨sizes, layout, image⟩
  dsimp only at hs
  subst hs
  intro H ⟨msg, pk, sig⟩
  have hcomp :
      (evalWithAnswerFn H (Submission.run ⟨W2_SIZES, layout, image⟩ .verify (msg, pk, sig))).compressions =
        (evalWithAnswerFn H (verifyTrace msg pk sig)).compressions := by
    have hv0 : projectRun <$> Submission.run ⟨W2_SIZES, layout, image⟩ .verify (msg, pk, sig) =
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

theorem hashR_lt (H : Hash) (sk : SecretKey) (msg : Message) :
    (evalWithAnswerFn H (hashR sk msg)).toNat < 2 ^ 134 := by
  simp only [hashR, evalWithAnswerFn_map]
  exact truncR_lt _

private theorem verifyTrace_honest_core (H : Hash) (pk : PublicKey) (msg : Message)
    (r : Bytes R_BYTES) (powCtr : Bytes POW_CTR_BYTES) (hmsgDig : BitVec 256)
    (forsRoot : Bytes 16) (forsSig : ForsSig) (htSig : HtSig)
    (hhmsg : evalWithAnswerFn H (hashHmsg powCtr msg r) = hmsgDig)
    (hpowGood : powGood hmsgDig = true)
    (hcanon : ForsCanon forsSig)
    (hfors : evalWithAnswerFn H (forsVerify (hmsgPos hmsgDig) (hmsgForsIdx hmsgDig) forsSig) = forsRoot)
    (hht : (evalWithAnswerFn H (htVerify (hmsgPos hmsgDig) forsRoot htSig)).1 = some pk)
    (hin : (⟨r, powCtr, forsSig, htSig⟩ : ParsedSig).InRange) :
    (evalWithAnswerFn H (verifyTrace msg pk (encodeSig ⟨r, powCtr, forsSig, htSig⟩))).output =
      some () := by
  simp only [verifyTrace, decodeSig_encodeSig_of_canon ⟨r, powCtr, forsSig, htSig⟩ hcanon hin,
    evalWithAnswerFn_bind, hhmsg, hpowGood,
    Bool.not_true, Bool.false_eq_true, ite_false]
  rw [hfors, hht]
  simp only [evalWithAnswerFn_pure, beq_self_eq_true, ite_true]

/-- **Full scheme functional completeness:** for any fixed oracle `H`, secret key `sk`, and message
`msg`, whenever `signTrace` returns `some sig`, `verifyTrace` accepts `(msg, pk, sig)` for
`pk = keygenCore`. -/
theorem verifyTrace_honest_of_sign_some (H : Hash) (sk : SecretKey) (msg : Message)
    (sig : Bytes SIG_BYTES)
    (hsign : (evalWithAnswerFn H (signTrace sk msg)).output = some sig) :
    (evalWithAnswerFn H (verifyTrace msg (evalWithAnswerFn H (keygenCore sk)) sig)).output =
      some () := by
  simp only [signTrace, evalWithAnswerFn_bind] at hsign
  set r := evalWithAnswerFn H (hashR sk msg)
  cases hpow : (evalWithAnswerFn H (powGrind msg r)).1 with
  | none => rw [hpow] at hsign; simp only [evalWithAnswerFn_pure] at hsign; cases hsign
  | some p =>
      rcases p with ⟨powCtr, hmsgDig⟩
      have ⟨hhmsg, hpowGood⟩ := eval_powGrindLoop_some H msg r T_POW 0 powCtr hmsgDig hpow
      rw [hpow] at hsign
      simp only [evalWithAnswerFn_bind] at hsign
      cases hht : (evalWithAnswerFn H (htSign sk (hmsgPos hmsgDig)
          (evalWithAnswerFn H (forsSign (hmsgPos hmsgDig) (hmsgForsIdx hmsgDig) sk)).1)).1 with
      | none => rw [hht] at hsign; simp only [evalWithAnswerFn_pure] at hsign; cases hsign
      | some htSig =>
          rw [hht] at hsign
          simp only [evalWithAnswerFn_pure, Option.some.injEq] at hsign
          subst hsign
          exact verifyTrace_honest_core H (evalWithAnswerFn H (keygenCore sk)) msg r powCtr hmsgDig
            (evalWithAnswerFn H (forsSign (hmsgPos hmsgDig) (hmsgForsIdx hmsgDig) sk)).1
            (evalWithAnswerFn H (forsSign (hmsgPos hmsgDig) (hmsgForsIdx hmsgDig) sk)).2
            htSig hhmsg hpowGood
            (forsSign_canonical H (hmsgPos hmsgDig) (hmsgForsIdx hmsgDig) sk)
            (forsVerify_honest H (hmsgPos hmsgDig) (hmsgForsIdx hmsgDig) sk)
            (htVerify_honest H sk (hmsgPos hmsgDig) _ htSig hht)
            ⟨eval_powGrind_ctr_lt H msg r powCtr hmsgDig hpow, hashR_lt H sk msg⟩


/-! ### Specification-level security experiment and exact bridge to `Submission.securityExperiment` -/

def specSigningOracle (sk : SecretKey) :
    QueryImpl (SigningSpec W2_SIZES)
      (WriterT (SigningLog W2_SIZES) (OracleComp World)) :=
  QueryImpl.withLogging fun request => do
    let run ← liftM (signTrace sk request)
    return run.output

def specInteract (sk : SecretKey) (adversary : Adversary W2_SIZES) (pk : PublicKey) :
    OracleComp World (Option (Forgery W2_SIZES) × SigningLog W2_SIZES) :=
  (simulateQ (QueryImpl.ofLift World (WriterT (SigningLog W2_SIZES) (OracleComp World)) +
    specSigningOracle sk) (adversary pk)).run

def specCheckForgery (pk : PublicKey) (log : SigningLog W2_SIZES)
    (forgery : Forgery W2_SIZES) : OracleComp HashSpec Bool := do
  let verify ← verifyTrace forgery.message pk forgery.signature
  return verify.output.isSome && decide (¬ log.Contains forgery.message forgery.signature)

def specGame (adversary : Adversary W2_SIZES) : OracleComp World Bool := do
  let secretKey ← liftM ($ᵗ SecretKey : ProbComp SecretKey)
  let keygen ← liftM (keygenTrace secretKey)
  let some pk := keygen.output | return false
  let (final, log) ← specInteract secretKey adversary pk
  let some forgery := final | return false
  let forged ← liftM (specCheckForgery pk log forgery)
  return decide log.WithinLifetime && forged

def specSecurityExperiment (adversary : Adversary W2_SIZES) : ProbComp (Bool × Nat) :=
  (simulateQ countedOracle (specGame adversary)).run.run' ∅

private theorem map_output_of_projectRun {α : Type} {c : OracleComp HashSpec (RunResult α)}
    {t : OracleComp HashSpec (TraceResult α)} (h : projectRun <$> c = t) :
    (fun r : RunResult α => r.output) <$> c = (fun r : TraceResult α => r.output) <$> t := by
  rw [← h, Functor.map_map]
  rfl

private def signingOf (f : Message → OracleComp HashSpec (Option (Bytes W2_SIZES.signature))) :
    QueryImpl (SigningSpec W2_SIZES)
      (WriterT (SigningLog W2_SIZES) (OracleComp World)) :=
  QueryImpl.withLogging fun request => liftM (f request)

private def signingOfBox {Box : Type → Type} (out : ∀ {α : Type}, Box α → Option α)
    (f : Message → OracleComp HashSpec (Box (Bytes W2_SIZES.signature))) :
    QueryImpl (SigningSpec W2_SIZES)
      (WriterT (SigningLog W2_SIZES) (OracleComp World)) :=
  QueryImpl.withLogging fun request => do
    let run ← liftM (f request)
    return out run

private def gameOf (adversary : Adversary W2_SIZES)
    (ck : SecretKey → OracleComp HashSpec (Option PublicKey))
    (cs : SecretKey → Message → OracleComp HashSpec (Option (Bytes W2_SIZES.signature)))
    (cv : Message → PublicKey → Bytes W2_SIZES.signature → OracleComp HashSpec (Option Unit)) :
    OracleComp World Bool := do
  let secretKey ← liftM ($ᵗ SecretKey : ProbComp SecretKey)
  let pkOpt ← liftM (ck secretKey)
  let some pk := pkOpt | return false
  let (final, log) ←
    (simulateQ (QueryImpl.ofLift World (WriterT (SigningLog W2_SIZES) (OracleComp World)) +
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
    (f : Message → OracleComp HashSpec (Box (Bytes W2_SIZES.signature))) :
    signingOfBox out f = signingOf (fun req => out <$> f req) := by
  unfold signingOfBox signingOf
  congr 1; funext req
  rw [bind_liftM_map_out (f req) out pure, bind_pure]

private theorem gameOf_eq_of_box {Box : Type → Type}
    (out : ∀ {α : Type}, Box α → Option α)
    (adversary : Adversary W2_SIZES)
    (rk : SecretKey → OracleComp HashSpec (Box PublicKey))
    (rs : SecretKey → Message → OracleComp HashSpec (Box (Bytes W2_SIZES.signature)))
    (rv : Message → PublicKey → Bytes W2_SIZES.signature → OracleComp HashSpec (Box Unit)) :
    (do
      let secretKey ← liftM ($ᵗ SecretKey : ProbComp SecretKey)
      let keygen ← liftM (rk secretKey)
      let some pk := out keygen | return false
      let (final, log) ←
        (simulateQ (QueryImpl.ofLift World (WriterT (SigningLog W2_SIZES) (OracleComp World)) +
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
        Submission.run ⟨W2_SIZES, layout, image⟩ .keygen sk) =
      (fun sk => (fun r : TraceResult PublicKey => r.output) <$> keygenTrace sk) :=
    funext fun sk => map_output_of_projectRun (hk sk)
  have hsgn_out : (fun sk msg => (fun r : RunResult (Bytes W2_SIZES.signature) => r.output) <$>
        Submission.run ⟨W2_SIZES, layout, image⟩ .sign (sk, msg)) =
      (fun sk msg => (fun r : TraceResult (Bytes W2_SIZES.signature) => r.output) <$> signTrace sk msg) := by
    funext sk msg
    have h := hsgn sk msg
    have hmap : (fun r : RunResult (Output W2_SIZES .sign) =>
        (⟨r.output.map (cast (congrArg (Output · .sign) (rfl : W2_SIZES = W2_SIZES))),
          r.compressions⟩ : TraceResult (Bytes SIG_BYTES))) = projectRun := by
      funext r; cases r with | mk o c m => cases o <;> rfl
    rw [hmap] at h
    exact map_output_of_projectRun h
  have hv_out : (fun msg pk sig => (fun r : RunResult Unit => r.output) <$>
        Submission.run ⟨W2_SIZES, layout, image⟩ .verify (msg, pk, sig)) =
      (fun msg pk sig => (fun r : TraceResult Unit => r.output) <$> verifyTrace msg pk sig) := by
    funext msg pk sig
    have h : projectRun <$> Submission.run ⟨W2_SIZES, layout, image⟩ .verify (msg, pk, sig) =
        verifyTrace msg pk sig := by simpa only [cast_eq] using hv msg pk sig
    exact map_output_of_projectRun h
  have hSub : Submission.game ⟨W2_SIZES, layout, image⟩ adversary =
      gameOf adversary
        (fun sk => (fun r : RunResult PublicKey => r.output) <$>
          Submission.run ⟨W2_SIZES, layout, image⟩ .keygen sk)
        (fun sk msg => (fun r : RunResult (Bytes W2_SIZES.signature) => r.output) <$>
          Submission.run ⟨W2_SIZES, layout, image⟩ .sign (sk, msg))
        (fun msg pk sig => (fun r : RunResult Unit => r.output) <$>
          Submission.run ⟨W2_SIZES, layout, image⟩ .verify (msg, pk, sig)) := by
    have h := gameOf_eq_of_box (Box := RunResult) (fun r => r.output) adversary
      (fun sk => Submission.run ⟨W2_SIZES, layout, image⟩ .keygen sk)
      (fun sk msg => Submission.run ⟨W2_SIZES, layout, image⟩ .sign (sk, msg))
      (fun msg pk sig => Submission.run ⟨W2_SIZES, layout, image⟩ .verify (msg, pk, sig))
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
        (fun sk msg => (fun r : TraceResult (Bytes W2_SIZES.signature) => r.output) <$> signTrace sk msg)
        (fun msg pk sig => (fun r : TraceResult Unit => r.output) <$> verifyTrace msg pk sig) := by
    have h := gameOf_eq_of_box (Box := TraceResult) (fun r => r.output) adversary
      keygenTrace signTrace verifyTrace
    exact h
  have hcongr : ∀ {ck₁ ck₂ cs₁ cs₂ cv₁ cv₂}, ck₁ = ck₂ → cs₁ = cs₂ → cv₁ = cv₂ →
      gameOf adversary ck₁ cs₁ cv₁ = gameOf adversary ck₂ cs₂ cv₂ := by
    rintro _ _ _ _ _ _ rfl rfl rfl; rfl
  have hgame : Submission.game ⟨W2_SIZES, layout, image⟩ adversary = specGame adversary :=
    hSub.trans ((hcongr hk_out hsgn_out hv_out).trans hSpec.symm)
  rw [hgame]

end ShrincsGolfCandidate.W2.Spec
