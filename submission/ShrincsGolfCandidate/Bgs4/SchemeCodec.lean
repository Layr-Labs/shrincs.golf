import ShrincsGolfCandidate.Bgs4.Params
import ShrincsGolfCandidate.Bgs4.Codebook
import ShrincsGolfCandidate.Bgs4.Security.WaveD.FracCodec

/-!
# `S = 2,899 B` split FRAC signature codec (`CONTRACT_2899.md` §7–§8)

Canonical bit-exact layout (`23,192` bits, little-endian bit order, NOT byte aligned):
- `[0, 1186)`: `SMALL`, mixed radix LSB-first (`184` digits): `ctr_ht0..3` (radices `htMaxCtr`), then `12`
  base-141 slot `hi` digits (`8` BGS leaf guards `s = 0..7`, `4` HT step-1 chains), then `168` base-67
  `hi` digits (`48` BGS edges `s = 0..7, j = 0..5`, `80` HT other chains, `3` forest auth, `37` HT auth).
  The decoder rejects `SMALL ≥ ∏ radices` (`∏` has bit length exactly 1,186).
- `[1186, 2638)`: `12 × 121`-bit slot `lo`; `[2638, 2735)`: raw 97-bit `R`;
  `[2735, 18351)`: `128 × 122`-bit chain `lo`; `[18351, 23191)`: `40 × 121`-bit Merkle `lo`.
- bit `23191`: zero pad (rejected if set).

Every node `x` of a FRAC class splits losslessly as `x = lo + hi · 2^k` (`ofParts`; slot `k = 121, hi < 141`,
chain `k = 122, hi < 67`, Merkle `k = 121, hi < 67`). Main results: `decodeSig_encodeSig`,
`encodeSig_of_decodeSig`, `decodeSig_inj`, `decodeSig_encodable`, plus `step1Idx`, `reconstructWotsChains`.

Gate carry (`S = 2,880 B`, `23,040` bits): the last Merkle slot `40` (`auth[3][8]`) holds `auth[3][8] >> 16`
(`InGC`: `< 67 · 2^105`), sent as `105` raw bits at `[22934, 23039)` plus its `SMALL` digit (`value >> 105`, the node's
`>> 121`); the zero pad bit is `23039`. The signer's full view (`EncodableFull`) holds the full node; `gcStripSig` /
`gcSpliceSig` convert between them and the verifier splices the `H_msg` gate bits back as the low `16` bits.
-/

namespace ShrincsGolfCandidate.Bgs4.Scheme

open ShrincsGolf ShrincsGolfCandidate.Bgs4 ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Security.WaveD

/-! ### The parsed (wire-view) signature -/

structure ParsedSig where
  r : RVal
  ctrsHt : Fin D_LAYERS → Nat
  step1 : Fin STEP1_SLOTS → Node
  chains : Fin CHAIN_SLOTS → Node
  merkle : Fin MERKLE_SLOTS → Node
  deriving DecidableEq

theorem ParsedSig.ext' {p q : ParsedSig} (h1 : p.r = q.r) (h2 : p.ctrsHt = q.ctrsHt)
    (h3 : p.step1 = q.step1) (h4 : p.chains = q.chains) (h5 : p.merkle = q.merkle) : p = q := by
  cases p; cases q; simp only at h1 h2 h3 h4 h5; subst h1 h2 h3 h4 h5; rfl

/-- Wire-view range of the gate-carry slot `40` (`auth[3][8] >> 16 < 67 · 2^105`). -/
def InGC (x : Node) : Prop := x.toNat < WIRE_HI * 2 ^ MERKLE_GC_LO

/-- Per-slot Merkle range: `InGC` at the gate-carry slot `40`, `InMerkle` elsewhere. -/
def InMerkleSlot (k : Nat) (x : Node) : Prop := if k = GC_SLOT then InGC x else InMerkle x

/-- A `ParsedSig` (wire view) is encodable iff every counter is below its range and every FRAC node is in range
    (slot `40` holds the stripped `auth[3][8] >> 16`). -/
def Encodable (p : ParsedSig) : Prop :=
  (∀ l : Fin D_LAYERS, p.ctrsHt l < htWireRadix l.val) ∧ (∀ k, InStep1 (p.step1 k)) ∧
    (∀ k, InChain (p.chains k)) ∧ (∀ k : Fin MERKLE_SLOTS, InMerkleSlot k.val (p.merkle k))

/-- The signer's full view (slot `40` unstripped): every Merkle slot `InMerkle`. -/
def EncodableFull (p : ParsedSig) : Prop :=
  (∀ l : Fin D_LAYERS, p.ctrsHt l < htWireRadix l.val) ∧ (∀ k, InStep1 (p.step1 k)) ∧
    (∀ k, InChain (p.chains k)) ∧ (∀ k, InMerkle (p.merkle k))

/-- Raw `lo` split point of Merkle slot `k` (`105` at the gate-carry slot, `121` elsewhere). -/
def merkleRawBits (k : Nat) : Nat := if k = GC_SLOT then MERKLE_GC_LO else MERKLE_WIRE_LO

/-! ### FRAC node parts -/

/-- `lo + hi · 2^k` as a 129-bit node. -/
def ofParts {k : Nat} (lo : BitVec k) (hi : Nat) : Node := BitVec.ofNat 129 (lo.toNat + hi * 2 ^ k)

/-- Slot (`141·2^121`), chain (`67·2^122`), Merkle (`67·2^121`) instances. -/
abbrev slotOfParts (lo : BitVec 121) (hi : Nat) : Node := ofParts lo hi
abbrev chainOfParts (lo : BitVec 122) (hi : Nat) : Node := ofParts lo hi
abbrev merkleOfParts (lo : BitVec 121) (hi : Nat) : Node := ofParts lo hi

theorem ofParts_toNat {k H : Nat} (hk : H * 2 ^ k ≤ 2 ^ 129) (lo : BitVec k) {hi : Nat} (h : hi < H) :
    (ofParts lo hi).toNat = lo.toNat + hi * 2 ^ k := by
  unfold ofParts
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have h1 := lo.isLt
  have h2 : hi * 2 ^ k + 2 ^ k ≤ H * 2 ^ k := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h
  omega

theorem ofParts_lt {k H : Nat} (hk : H * 2 ^ k ≤ 2 ^ 129) (lo : BitVec k) {hi : Nat} (h : hi < H) :
    (ofParts lo hi).toNat < H * 2 ^ k := by
  rw [ofParts_toNat hk lo h]
  have h1 := lo.isLt
  have h2 : hi * 2 ^ k + 2 ^ k ≤ H * 2 ^ k := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h
  omega

theorem ofParts_hi {k H : Nat} (hk : H * 2 ^ k ≤ 2 ^ 129) (lo : BitVec k) {hi : Nat} (h : hi < H) :
    (ofParts lo hi).toNat / 2 ^ k = hi := by
  rw [ofParts_toNat hk lo h, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt lo.isLt, Nat.zero_add]

theorem ofParts_split {k : Nat} (x : Node) : ofParts (x.setWidth k) (x.toNat / 2 ^ k) = x := by
  apply BitVec.eq_of_toNat_eq
  unfold ofParts
  rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth, Nat.mod_add_div', Nat.mod_eq_of_lt x.isLt]

private theorem testBit_lo_add (a b n j : Nat) (ha : a < 2 ^ n) (hj : j < n) :
    (a + b * 2 ^ n).testBit j = a.testBit j := by
  have h1 : (a + b * 2 ^ n) % 2 ^ n = a := by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
  have h2 := Nat.testBit_mod_two_pow (a + b * 2 ^ n) n j
  rw [h1] at h2
  rw [h2]; simp [hj]

theorem ofParts_getLsbD {k H : Nat} (hk : H * 2 ^ k ≤ 2 ^ 129) (lo : BitVec k) {hi : Nat} (h : hi < H)
    {j : Nat} (hj : j < k) : (ofParts lo hi).getLsbD j = lo.getLsbD j := by
  rw [← BitVec.testBit_toNat, ← BitVec.testBit_toNat, ofParts_toNat hk lo h]
  exact testBit_lo_add _ _ _ _ lo.isLt hj

theorem slot_fits : 141 * 2 ^ 121 ≤ 2 ^ 129 := by norm_num
theorem chain_fits : 67 * 2 ^ 122 ≤ 2 ^ 129 := by norm_num
theorem merkle_fits : 67 * 2 ^ 121 ≤ 2 ^ 129 := by norm_num

theorem inStep1_slotOfParts (lo : BitVec 121) {hi : Nat} (h : hi < 141) : InStep1 (slotOfParts lo hi) := by
  have := ofParts_lt slot_fits lo h
  unfold InStep1 STEP1_RADIX; exact this

theorem inChain_chainOfParts (lo : BitVec 122) {hi : Nat} (h : hi < 67) : InChain (chainOfParts lo hi) := by
  have := ofParts_lt chain_fits lo h
  unfold InChain CHAIN_RADIX; rw [show (134 : Nat) * 2 ^ 121 = 67 * 2 ^ 122 by norm_num]; exact this

theorem inMerkle_merkleOfParts (lo : BitVec 121) {hi : Nat} (h : hi < 67) :
    InMerkle (merkleOfParts lo hi) := by
  have := ofParts_lt merkle_fits lo h
  unfold InMerkle MERKLE_RADIX; rw [show (134 : Nat) * 2 ^ 120 = 67 * 2 ^ 121 by norm_num]; exact this

theorem hi_lt_of_inStep1 {x : Node} (h : InStep1 x) : x.toNat / 2 ^ 121 < 141 := by
  unfold InStep1 STEP1_RADIX at h
  exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr h

theorem hi_lt_of_inChain {x : Node} (h : InChain x) : x.toNat / 2 ^ 122 < 67 := by
  unfold InChain CHAIN_RADIX at h
  exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [show (67 : Nat) * 2 ^ 122 = 134 * 2 ^ 121 by norm_num]; exact h)

theorem hi_lt_of_inMerkle {x : Node} (h : InMerkle x) : x.toNat / 2 ^ 121 < 67 := by
  unfold InMerkle MERKLE_RADIX at h
  exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [show (67 : Nat) * 2 ^ 121 = 134 * 2 ^ 120 by norm_num]; exact h)

theorem gc_fits : 67 * 2 ^ 105 ≤ 2 ^ 129 := by norm_num

theorem hi_lt_of_inGC {x : Node} (h : InGC x) : x.toNat / 2 ^ 105 < 67 := by
  unfold InGC WIRE_HI MERKLE_GC_LO at h
  exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr h

theorem inGC_ofParts (lo : BitVec 105) {hi : Nat} (h : hi < 67) : InGC (ofParts lo hi) := by
  have := ofParts_lt gc_fits lo h
  unfold InGC WIRE_HI MERKLE_GC_LO; exact this

theorem merkleRawBits_eq (k : Nat) : merkleRawBits k = if k = 40 then 105 else 121 := rfl

/-! ### `SMALL` mixed-radix digits -/

/-- Radix of `SMALL` digit `i` (`183` digits: `4` counters, `13` base-141 slot, `166` base-67). -/
def smallRadixAt (i : Nat) : Nat := if i < D_LAYERS then htWireRadix i else if i < 17 then STEP1_HI else WIRE_HI

def smallRadices : List Nat := List.ofFn fun i : Fin 183 => smallRadixAt i.val

/-- `SMALL` digit `i` of `p`: counters, `13` slot `hi`, `125` chain `hi`, `41` Merkle `hi`. -/
def smallDigitAt (p : ParsedSig) (i : Nat) : Nat :=
  if h : i < D_LAYERS then p.ctrsHt ⟨i, h⟩
  else if h1 : i < 17 then (p.step1 ⟨i - 4, by unfold STEP1_SLOTS; unfold D_LAYERS at h; omega⟩).toNat / 2 ^ 121
  else if h2 : i < 142 then (p.chains ⟨i - 17, by unfold CHAIN_SLOTS; omega⟩).toNat / 2 ^ 122
  else if h3 : i < 183 then (p.merkle ⟨i - 142, by unfold MERKLE_SLOTS; omega⟩).toNat / 2 ^ merkleRawBits (i - 142)
  else 0

def smallDigits (p : ParsedSig) : List Nat := List.ofFn fun i : Fin 183 => smallDigitAt p i.val

def smallOf (p : ParsedSig) : Nat := FracCodec.encode smallRadices (smallDigits p)

/-- `SMALL` digit of Merkle slot `k`: `p.merkle k >> merkleRawBits k`. -/
theorem smallDigitAt_merkle (p : ParsedSig) (k : Fin MERKLE_SLOTS) :
    smallDigitAt p (142 + k.val) = (p.merkle k).toNat / 2 ^ merkleRawBits k.val := by
  have hk := k.isLt
  unfold MERKLE_SLOTS at hk
  unfold smallDigitAt
  rw [dif_neg (by unfold D_LAYERS; omega), dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
  have e : (⟨142 + k.val - 142, by unfold MERKLE_SLOTS; omega⟩ : Fin MERKLE_SLOTS) = k := Fin.ext (by simp only; omega)
  rw [e, show 142 + k.val - 142 = k.val by omega]

private theorem getD_ofFn' {n : Nat} (f : Fin n → Nat) {i : Nat} (hi : i < n) :
    (List.ofFn f).getD i 0 = f ⟨i, hi⟩ := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem valid_iff_getD : ∀ (rs xs : List Nat), FracCodec.valid rs xs = true ↔
    xs.length = rs.length ∧ ∀ i < xs.length, xs.getD i 0 < rs.getD i 0
  | [], [] => by simp [FracCodec.valid]
  | [], _ :: _ => by simp [FracCodec.valid]
  | _ :: _, [] => by simp [FracCodec.valid]
  | r :: rs, x :: xs => by
    rw [FracCodec.valid_cons, valid_iff_getD rs xs]
    constructor
    · rintro ⟨hx, hl, hi⟩
      refine ⟨by simp [hl], fun i hi' => ?_⟩
      cases i with
      | zero => simpa using hx
      | succ i => simpa using hi i (by simpa using hi')
    · rintro ⟨hl, hi⟩
      refine ⟨by simpa using hi 0 (by simp), by simpa using hl, fun i hi' => ?_⟩
      simpa using hi (i + 1) (by simpa using hi')

theorem smallRadices_prod_lt : smallRadices.prod < 2 ^ 1174 := by decide +kernel

/-- Same multiset as `FracCodec.Inst2899.smallRadices 67 141` (the contract order). -/
theorem smallRadices_eq_inst : smallRadices = FracCodec.Inst2899.smallRadices 67 141 := by decide +kernel

theorem smallRadices_pos : ∀ r ∈ smallRadices, 0 < r := by
  intro r hr
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
  simp only [smallRadices, List.getElem_ofFn]
  unfold smallRadixAt; split_ifs
  · exact htWireRadix_pos _
  · decide
  · decide

theorem merkle_digit_lt {p : ParsedSig} (hmk : ∀ k : Fin MERKLE_SLOTS, InMerkleSlot k.val (p.merkle k))
    (k : Fin MERKLE_SLOTS) : (p.merkle k).toNat / 2 ^ merkleRawBits k.val < 67 := by
  have hm := hmk k
  unfold InMerkleSlot at hm
  unfold merkleRawBits
  split_ifs at hm ⊢ with h40
  · exact hi_lt_of_inGC hm
  · exact hi_lt_of_inMerkle hm

theorem valid_smallDigits {p : ParsedSig} (hp : Encodable p) :
    FracCodec.valid smallRadices (smallDigits p) = true := by
  rw [valid_iff_getD]
  refine ⟨by simp only [smallDigits, smallRadices, List.length_ofFn], fun i hi => ?_⟩
  have hi' : i < 183 := by simpa only [smallDigits, List.length_ofFn] using hi
  rw [smallDigits, smallRadices, getD_ofFn' _ hi', getD_ofFn' _ hi']
  dsimp only
  unfold smallDigitAt smallRadixAt
  obtain ⟨hc, hs, hch, hmk⟩ := hp
  by_cases h4 : i < D_LAYERS
  · rw [dif_pos h4, if_pos h4]; exact hc ⟨i, h4⟩
  · rw [dif_neg h4, if_neg h4]
    unfold STEP1_HI WIRE_HI
    by_cases h17 : i < 17
    · rw [dif_pos h17, if_pos h17]; exact hi_lt_of_inStep1 (hs _)
    · rw [dif_neg h17, if_neg h17]
      by_cases h142 : i < 142
      · rw [dif_pos h142]; exact hi_lt_of_inChain (hch _)
      · rw [dif_neg h142, dif_pos hi']
        exact merkle_digit_lt hmk _

theorem smallOf_lt {p : ParsedSig} (hp : Encodable p) : smallOf p < 2 ^ 1174 :=
  lt_of_lt_of_le (FracCodec.encode_lt (valid_smallDigits hp)) smallRadices_prod_lt.le

/-! ### Bit layout, `encodeSig`, `decodeSig` -/

/-- Bit `i` of the canonical 2,880-byte signature (the gate-carry slot `40` sends its `105` raw bits). -/
def sigBit (p : ParsedSig) (i : Nat) : Bool :=
  if i < 1174 then (smallOf p).testBit i
  else if i < 2747 then
    let k := (i - 1174) / 121
    if hk : k < STEP1_SLOTS then (p.step1 ⟨k, hk⟩).getLsbD ((i - 1174) % 121) else false
  else if i < 2844 then p.r.getLsbD (i - 2747)
  else if i < 18094 then
    let k := (i - 2844) / 122
    if hk : k < CHAIN_SLOTS then (p.chains ⟨k, hk⟩).getLsbD ((i - 2844) % 122) else false
  else if i < 23039 then
    let k := (i - 18094) / 121
    if hk : k < MERKLE_SLOTS then (p.merkle ⟨k, hk⟩).getLsbD ((i - 18094) % 121) else false
  else false

def encodeSig (p : ParsedSig) : Bytes S_BYTES :=
  bitVecOfFn (8 * S_BYTES) (sigBit p)

/-- Decode a 2,880-byte signature; rejects a set pad bit and `SMALL ≥ ∏ radices`. Merkle slot `40` (gate carry)
    has a `105`-bit `lo` field and the wire value `lo + d · 2^105` (`= auth[3][8] >> 16`). -/
def decodeSig (sig : Bytes S_BYTES) : Option ParsedSig :=
  if sig.getLsbD 23039 = false then
    match FracCodec.decodeChecked smallRadices (sig.extractLsb' 0 1174).toNat with
    | none => none
    | some ds => some {
        r := sig.extractLsb' 2747 97
        ctrsHt := fun l => ds.getD l.val 0
        step1 := fun k => slotOfParts (sig.extractLsb' (1174 + 121 * k.val) 121) (ds.getD (4 + k.val) 0)
        chains := fun k => chainOfParts (sig.extractLsb' (2844 + 122 * k.val) 122) (ds.getD (17 + k.val) 0)
        merkle := fun k => if k.val = GC_SLOT then ofParts (sig.extractLsb' 22934 105) (ds.getD 182 0)
          else merkleOfParts (sig.extractLsb' (18094 + 121 * k.val) 121) (ds.getD (142 + k.val) 0) }
  else none

theorem getLsbD_encodeSig (p : ParsedSig) (i : Nat) (hi : i < 8 * S_BYTES) :
    (encodeSig p).getLsbD i = sigBit p i :=
  getLsbD_bitVecOfFn (8 * S_BYTES) (sigBit p) i hi

private theorem extract_small {p : ParsedSig} (hp : Encodable p) :
    ((encodeSig p).extractLsb' 0 1174).toNat = smallOf p := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [BitVec.testBit_toNat, BitVec.getLsbD_extractLsb']
  by_cases hj : j < 1174
  · rw [getLsbD_encodeSig _ _ (by unfold S_BYTES; omega)]
    simp [hj, sigBit]
  · simp only [hj, decide_false, Bool.false_and]
    exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le (smallOf_lt hp)
      (Nat.pow_le_pow_right (by decide) (by omega)))).symm

private theorem getD_smallDigits {p : ParsedSig} {i : Nat} (hi : i < 183) :
    (smallDigits p).getD i 0 = smallDigitAt p i := by
  rw [smallDigits, getD_ofFn' _ hi]

theorem decodeSig_encodeSig (p : ParsedSig) (hp : Encodable p) :
    decodeSig (encodeSig p) = some p := by
  have hpad : (encodeSig p).getLsbD 23039 = false := by
    rw [getLsbD_encodeSig _ _ (by unfold S_BYTES; omega)]
    simp [sigBit]
  unfold decodeSig
  rw [if_pos hpad, extract_small hp, smallOf, FracCodec.decodeChecked_encode (valid_smallDigits hp)]
  dsimp only
  congr 1
  apply ParsedSig.ext'
  · -- `R`
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [BitVec.getLsbD_extractLsb', getLsbD_encodeSig _ _ (by unfold S_BYTES; omega)]
    simp [hj, sigBit, show ¬ (2747 + j < 1174) by omega, show ¬ (2747 + j < 2747) by omega,
      show 2747 + j < 2844 by omega]
  · -- counters
    funext l
    show (smallDigits p).getD l.val 0 = p.ctrsHt l
    rw [getD_smallDigits (by have := l.isLt; unfold D_LAYERS at this; omega)]
    simp [smallDigitAt, l.isLt]
  · -- step-1 slots
    funext k
    have hk := k.isLt
    unfold STEP1_SLOTS at hk
    show slotOfParts _ _ = p.step1 k
    have he : (encodeSig p).extractLsb' (1174 + 121 * k.val) 121 = (p.step1 k).setWidth 121 := by
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      rw [BitVec.getLsbD_extractLsb', getLsbD_encodeSig _ _ (by unfold S_BYTES; omega),
        BitVec.getLsbD_setWidth]
      simp only [hj, decide_true, Bool.true_and]
      unfold sigBit
      rw [if_neg (by omega), if_pos (by omega)]
      dsimp only
      have hdiv : (1174 + 121 * k.val + j - 1174) / 121 = k.val := by omega
      have hmod : (1174 + 121 * k.val + j - 1174) % 121 = j := by omega
      simp only [hdiv, hmod, k.isLt, ↓reduceDIte]
    rw [he, getD_smallDigits (by omega)]
    simp only [smallDigitAt, D_LAYERS, show ¬ (4 + k.val < 4) by omega, show 4 + k.val < 17 by omega,
      ↓reduceDIte, show 4 + k.val - 4 = k.val by omega]
    exact ofParts_split _
  · -- chain slots
    funext k
    have hk := k.isLt
    unfold CHAIN_SLOTS at hk
    show chainOfParts _ _ = p.chains k
    have he : (encodeSig p).extractLsb' (2844 + 122 * k.val) 122 = (p.chains k).setWidth 122 := by
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      rw [BitVec.getLsbD_extractLsb', getLsbD_encodeSig _ _ (by unfold S_BYTES; omega),
        BitVec.getLsbD_setWidth]
      simp only [hj, decide_true, Bool.true_and]
      unfold sigBit
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      dsimp only
      have hdiv : (2844 + 122 * k.val + j - 2844) / 122 = k.val := by omega
      have hmod : (2844 + 122 * k.val + j - 2844) % 122 = j := by omega
      simp only [hdiv, hmod, k.isLt, ↓reduceDIte]
    rw [he, getD_smallDigits (by omega)]
    simp only [smallDigitAt, D_LAYERS, show ¬ (17 + k.val < 4) by omega, show ¬ (17 + k.val < 17) by omega,
      show 17 + k.val < 142 by omega, ↓reduceDIte, show 17 + k.val - 17 = k.val by omega]
    exact ofParts_split _
  · -- Merkle slots
    funext k
    have hk := k.isLt
    unfold MERKLE_SLOTS at hk
    by_cases hgc : k.val = GC_SLOT
    · have hk40 : k.val = 40 := hgc
      show (if k.val = GC_SLOT then _ else _) = p.merkle k
      rw [if_pos hgc]
      have he : (encodeSig p).extractLsb' 22934 105 = (p.merkle k).setWidth 105 := by
        apply BitVec.eq_of_getLsbD_eq; intro j hj
        rw [BitVec.getLsbD_extractLsb', getLsbD_encodeSig _ _ (by unfold S_BYTES; omega),
          BitVec.getLsbD_setWidth]
        simp only [hj, decide_true, Bool.true_and]
        unfold sigBit
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
        dsimp only
        have hdiv : (22934 + j - 18094) / 121 = k.val := by omega
        have hmod : (22934 + j - 18094) % 121 = j := by omega
        simp only [hdiv, hmod, k.isLt, ↓reduceDIte]
      rw [he, show (182 : Nat) = 142 + k.val by omega, getD_smallDigits (by omega), smallDigitAt_merkle,
        show merkleRawBits k.val = 105 by rw [merkleRawBits_eq, if_pos hk40]]
      exact ofParts_split _
    show (if k.val = GC_SLOT then _ else _) = p.merkle k
    rw [if_neg hgc]
    have hk40 : k.val ≠ 40 := hgc
    have he : (encodeSig p).extractLsb' (18094 + 121 * k.val) 121 = (p.merkle k).setWidth 121 := by
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      rw [BitVec.getLsbD_extractLsb', getLsbD_encodeSig _ _ (by unfold S_BYTES; omega),
        BitVec.getLsbD_setWidth]
      simp only [hj, decide_true, Bool.true_and]
      unfold sigBit
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      dsimp only
      have hdiv : (18094 + 121 * k.val + j - 18094) / 121 = k.val := by omega
      have hmod : (18094 + 121 * k.val + j - 18094) % 121 = j := by omega
      simp only [hdiv, hmod, k.isLt, ↓reduceDIte]
    rw [he, getD_smallDigits (by omega), smallDigitAt_merkle,
      show merkleRawBits k.val = 121 by rw [merkleRawBits_eq, if_neg hk40]]
    exact ofParts_split _

private theorem list_ext_getD {l1 l2 : List Nat} (hl : l1.length = l2.length)
    (h : ∀ i < l1.length, l1.getD i 0 = l2.getD i 0) : l1 = l2 := by
  apply List.ext_getElem hl
  intro i h1 h2
  have := h i h1
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] using this

private theorem smallRadices_getD {i : Nat} (hi : i < 183) : smallRadices.getD i 0 = smallRadixAt i := by
  rw [smallRadices, getD_ofFn' _ hi]

/-- Field characterization of a successful decode. -/
theorem decodeSig_fields {sig : Bytes S_BYTES} {p : ParsedSig} (h : decodeSig sig = some p) :
    ∃ ds, FracCodec.decodeChecked smallRadices (sig.extractLsb' 0 1174).toNat = some ds ∧
      sig.getLsbD 23039 = false ∧
      p.r = sig.extractLsb' 2747 97 ∧
      (∀ l, p.ctrsHt l = ds.getD l.val 0) ∧
      (∀ k, p.step1 k = slotOfParts (sig.extractLsb' (1174 + 121 * k.val) 121) (ds.getD (4 + k.val) 0)) ∧
      (∀ k, p.chains k = chainOfParts (sig.extractLsb' (2844 + 122 * k.val) 122) (ds.getD (17 + k.val) 0)) ∧
      (∀ k, p.merkle k = if k.val = GC_SLOT then ofParts (sig.extractLsb' 22934 105) (ds.getD 182 0)
          else merkleOfParts (sig.extractLsb' (18094 + 121 * k.val) 121) (ds.getD (142 + k.val) 0)) := by
  unfold decodeSig at h
  split_ifs at h with hpad
  generalize hds : FracCodec.decodeChecked smallRadices (sig.extractLsb' 0 1174).toNat = dso at h
  cases dso with
  | none => simp at h
  | some ds =>
    simp only [Option.some.injEq] at h
    subst h
    exact ⟨ds, rfl, hpad, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

private theorem decoded_digits_lt {sig : Bytes S_BYTES} {ds : List Nat}
    (hds : FracCodec.decodeChecked smallRadices (sig.extractLsb' 0 1174).toNat = some ds) :
    FracCodec.encode smallRadices ds = (sig.extractLsb' 0 1174).toNat ∧ ds.length = 183 ∧
      (∀ i < 183, ds.getD i 0 < smallRadixAt i) ∧ (∀ i, 4 ≤ i → i < 17 → ds.getD i 0 < 141) ∧
      (∀ i, 17 ≤ i → i < 183 → ds.getD i 0 < 67) := by
  obtain ⟨henc, hval⟩ := FracCodec.encode_of_decodeChecked hds
  obtain ⟨hlen, hlt⟩ := (valid_iff_getD _ _).mp hval
  have hlen183 : ds.length = 183 := by rw [hlen]; simp only [smallRadices, List.length_ofFn]
  have hdlt : ∀ i < 183, ds.getD i 0 < smallRadixAt i := by
    intro i hi; rw [← smallRadices_getD hi]; exact hlt i (by omega)
  refine ⟨henc, hlen183, hdlt, fun i h4 hi => ?_, fun i h4 hi => ?_⟩
  · have := hdlt i (by omega)
    unfold smallRadixAt D_LAYERS STEP1_HI at this
    rw [if_neg (by omega), if_pos hi] at this; exact this
  · have := hdlt i hi
    unfold smallRadixAt D_LAYERS WIRE_HI at this
    rw [if_neg (by omega), if_neg (by omega)] at this; exact this

/-- Decoded signatures are canonical: re-encoding a decoded `ParsedSig` gives back the input bytes. -/
theorem encodeSig_of_decodeSig {sig : Bytes S_BYTES} {p : ParsedSig}
    (h : decodeSig sig = some p) : encodeSig p = sig := by
  obtain ⟨ds, hds, hpad, hr, hc, hs1, hch, hmk⟩ := decodeSig_fields h
  obtain ⟨henc, hlen183, _, hslo, hhi⟩ := decoded_digits_lt hds
  have hdig : smallDigits p = ds := by
    apply list_ext_getD (by simp only [smallDigits, List.length_ofFn, hlen183])
    intro i hi
    have hi' : i < 183 := by simpa only [smallDigits, List.length_ofFn] using hi
    rw [getD_smallDigits hi']
    unfold smallDigitAt
    by_cases h4 : i < D_LAYERS
    · rw [dif_pos h4, hc]
    · rw [dif_neg h4]
      unfold D_LAYERS at h4
      by_cases h17 : i < 17
      · rw [dif_pos h17, hs1]
        dsimp only
        rw [show 4 + (i - 4) = i by omega]
        exact ofParts_hi slot_fits _ (hslo i (by omega) h17)
      · rw [dif_neg h17]
        by_cases h142 : i < 142
        · rw [dif_pos h142, hch]
          dsimp only
          rw [show 17 + (i - 17) = i by omega]
          exact ofParts_hi chain_fits _ (hhi i (by omega) hi')
        · rw [dif_neg h142, dif_pos hi', hmk]
          dsimp only
          by_cases h40 : i - 142 = 40
          · rw [if_pos (show i - 142 = GC_SLOT by unfold GC_SLOT; omega), merkleRawBits_eq, if_pos h40,
              show (182 : Nat) = i by omega]
            exact ofParts_hi gc_fits _ (hhi i (by omega) hi')
          · rw [if_neg (show ¬ (i - 142 = GC_SLOT) by unfold GC_SLOT; omega), merkleRawBits_eq, if_neg h40,
              show 142 + (i - 142) = i by omega]
            exact ofParts_hi merkle_fits _ (hhi i (by omega) hi')
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_encodeSig _ _ hi]
  unfold S_BYTES at hi
  unfold sigBit
  by_cases h1 : i < 1174
  · rw [if_pos h1, smallOf, hdig, henc, BitVec.testBit_toNat, BitVec.getLsbD_extractLsb']
    simp [h1]
  · rw [if_neg h1]
    by_cases h2 : i < 2747
    · rw [if_pos h2]
      have hk : (i - 1174) / 121 < STEP1_SLOTS := by unfold STEP1_SLOTS; omega
      simp only [dif_pos hk, hs1]
      rw [ofParts_getLsbD slot_fits _ (hslo _ (by omega) (by unfold STEP1_SLOTS at hk; omega))
        (Nat.mod_lt _ (by decide)), BitVec.getLsbD_extractLsb']
      simp only [show (i - 1174) % 121 < 121 from Nat.mod_lt _ (by decide), decide_true, Bool.true_and]
      exact congrArg sig.getLsbD (by first | omega | (simp only [Fin.val_mk]; omega))
    · rw [if_neg h2]
      by_cases h3 : i < 2844
      · rw [if_pos h3, hr, BitVec.getLsbD_extractLsb']
        simp only [show i - 2747 < 97 by omega, decide_true, Bool.true_and]
        exact congrArg sig.getLsbD (by omega)
      · rw [if_neg h3]
        by_cases h4 : i < 18094
        · rw [if_pos h4]
          have hk : (i - 2844) / 122 < CHAIN_SLOTS := by unfold CHAIN_SLOTS; omega
          simp only [dif_pos hk, hch]
          rw [ofParts_getLsbD chain_fits _ (hhi _ (by omega) (by unfold CHAIN_SLOTS at hk; omega))
            (Nat.mod_lt _ (by decide)), BitVec.getLsbD_extractLsb']
          simp only [show (i - 2844) % 122 < 122 from Nat.mod_lt _ (by decide), decide_true, Bool.true_and]
          exact congrArg sig.getLsbD (by first | omega | (simp only [Fin.val_mk]; omega))
        · rw [if_neg h4]
          by_cases h5 : i < 23039
          · rw [if_pos h5]
            have hk : (i - 18094) / 121 < MERKLE_SLOTS := by unfold MERKLE_SLOTS; omega
            simp only [dif_pos hk, hmk]
            split_ifs with h40
            · have h40' : (i - 18094) / 121 = 40 := by simpa [GC_SLOT] using h40
              have hj : (i - 18094) % 121 < 105 := by omega
              rw [ofParts_getLsbD gc_fits _ (hhi 182 (by omega) (by omega)) hj, BitVec.getLsbD_extractLsb']
              simp only [hj, decide_true, Bool.true_and]
              exact congrArg sig.getLsbD (by omega)
            · rw [ofParts_getLsbD merkle_fits _ (hhi _ (by omega) (by unfold MERKLE_SLOTS at hk; omega))
                (Nat.mod_lt _ (by decide)), BitVec.getLsbD_extractLsb']
              simp only [show (i - 18094) % 121 < 121 from Nat.mod_lt _ (by decide), decide_true,
                Bool.true_and]
              exact congrArg sig.getLsbD (by first | omega | (simp only [Fin.val_mk]; omega))
          · rw [if_neg h5]
            have hi23039 : i = 23039 := by omega
            subst hi23039
            exact hpad.symm

theorem decodeSig_inj {s1 s2 : Bytes S_BYTES} {p : ParsedSig}
    (h1 : decodeSig s1 = some p) (h2 : decodeSig s2 = some p) : s1 = s2 := by
  rw [← encodeSig_of_decodeSig h1, encodeSig_of_decodeSig h2]

theorem decodeSig_encodable {sig : Bytes S_BYTES} {p : ParsedSig}
    (h : decodeSig sig = some p) : Encodable p := by
  obtain ⟨ds, hds, _, _, hc, hs1, hch, hmk⟩ := decodeSig_fields h
  obtain ⟨_, _, hdlt, hslo, hhi⟩ := decoded_digits_lt hds
  refine ⟨fun l => ?_,
    fun k => (hs1 k) ▸ inStep1_slotOfParts _ (hslo _ (by omega) (by have := k.isLt; unfold STEP1_SLOTS at this; omega)),
    fun k => (hch k) ▸ inChain_chainOfParts _ (hhi _ (by omega) (by have := k.isLt; unfold CHAIN_SLOTS at this; omega)),
    fun k => by
      rw [hmk k]; unfold InMerkleSlot
      have hk := k.isLt; unfold MERKLE_SLOTS at hk
      split_ifs with h40
      · exact inGC_ofParts _ (hhi 182 (by omega) (by omega))
      · exact inMerkle_merkleOfParts _ (hhi _ (by omega) (by omega))⟩
  have hl := l.isLt
  unfold D_LAYERS at hl
  have := hdlt l.val (by omega)
  unfold smallRadixAt at this
  rw [if_pos (by unfold D_LAYERS; omega), ← hc] at this
  exact this

/-! ### Gate carry: strip / splice of the slot-`40` node (`auth[3][8]`) -/

/-- Wire value of the gate-carry slot: `node >> 16`. -/
def gcStrip (x : Node) : Node := BitVec.ofNat 129 (x.toNat / 2 ^ GC_BITS)

/-- Verifier: splice the carried gate bits `c < 2^16` back under the wire value. -/
def gcSplice (w : Node) (c : Nat) : Node := BitVec.ofNat 129 (w.toNat * 2 ^ GC_BITS + c)

/-- The `16` low bits of a node (the signer's gate target). -/
def gcLow (x : Node) : Nat := x.toNat % 2 ^ GC_BITS

theorem gcLow_lt (x : Node) : gcLow x < 2 ^ 16 := Nat.mod_lt _ (by decide)

theorem gcStrip_toNat (x : Node) : (gcStrip x).toNat = x.toNat / 2 ^ 16 := by
  unfold gcStrip GC_BITS
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt)]

theorem gcSplice_strip (x : Node) : gcSplice (gcStrip x) (gcLow x) = x := by
  apply BitVec.eq_of_toNat_eq
  unfold gcSplice gcLow GC_BITS
  rw [gcStrip_toNat, BitVec.toNat_ofNat]
  have h : x.toNat / 2 ^ 16 * 2 ^ 16 + x.toNat % 2 ^ 16 = x.toNat := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
  rw [h]; exact Nat.mod_eq_of_lt x.isLt

theorem inGC_gcStrip {x : Node} (hx : InMerkle x) : InGC (gcStrip x) := by
  unfold InGC; unfold InMerkle MERKLE_RADIX at hx
  rw [gcStrip_toNat]; unfold WIRE_HI MERKLE_GC_LO
  apply Nat.div_lt_of_lt_mul
  calc x.toNat < 134 * 2 ^ 120 := hx
    _ = 2 ^ 16 * (67 * 2 ^ 105) := by norm_num

/-- Strip the gate-carry slot of the signer's full view. -/
def gcStripSig (p : ParsedSig) : ParsedSig :=
  { p with merkle := fun k => if k.val = GC_SLOT then gcStrip (p.merkle k) else p.merkle k }

/-- Verifier: splice the carried gate bits into the gate-carry slot. -/
def gcSpliceSig (p : ParsedSig) (c : Nat) : ParsedSig :=
  { p with merkle := fun k => if k.val = GC_SLOT then gcSplice (p.merkle k) c else p.merkle k }

/-- The signer's gate target: the low `16` bits of its slot-`40` node. -/
def gcTargetOf (p : ParsedSig) : Nat := gcLow (p.merkle ⟨GC_SLOT, by decide⟩)

theorem gcSpliceSig_strip (p : ParsedSig) : gcSpliceSig (gcStripSig p) (gcTargetOf p) = p := by
  refine ParsedSig.ext' rfl rfl rfl rfl ?_
  funext k
  simp only [gcSpliceSig, gcStripSig]
  by_cases hk : k.val = GC_SLOT
  · rw [if_pos hk, if_pos hk]
    have hk' : k = ⟨GC_SLOT, by decide⟩ := Fin.ext hk
    subst hk'
    exact gcSplice_strip _
  · rw [if_neg hk, if_neg hk]

theorem encodable_gcStripSig {p : ParsedSig} (hp : EncodableFull p) : Encodable (gcStripSig p) := by
  obtain ⟨hc, hs, hch, hm⟩ := hp
  refine ⟨hc, hs, hch, fun k => ?_⟩
  have hmk := hm k
  simp only [gcStripSig]
  unfold InMerkleSlot
  by_cases hk : k.val = GC_SLOT
  · simp only [hk, ↓reduceIte]; exact inGC_gcStrip hmk
  · simp only [hk, ↓reduceIte]; exact hmk

theorem gcSplice_toNat {w : Node} {c : Nat} (hw : InGC w) (hc : c < 2 ^ 16) :
    (gcSplice w c).toNat = 2 ^ 16 * w.toNat + c := by
  unfold gcSplice GC_BITS
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt, Nat.mul_comm]
  unfold InGC WIRE_HI MERKLE_GC_LO at hw
  calc w.toNat * 2 ^ 16 + c < w.toNat * 2 ^ 16 + 2 ^ 16 := by omega
    _ = (w.toNat + 1) * 2 ^ 16 := by ring
    _ ≤ (67 * 2 ^ 105) * 2 ^ 16 := Nat.mul_le_mul_right _ hw
    _ < 2 ^ 129 := by norm_num

theorem gcLow_gcSplice {w : Node} {c : Nat} (hw : InGC w) (hc : c < 2 ^ 16) : gcLow (gcSplice w c) = c := by
  unfold gcLow GC_BITS
  rw [gcSplice_toNat hw hc, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]

theorem gcStrip_gcSplice {w : Node} {c : Nat} (hw : InGC w) (hc : c < 2 ^ 16) : gcStrip (gcSplice w c) = w := by
  apply BitVec.eq_of_toNat_eq
  rw [gcStrip_toNat, gcSplice_toNat hw hc, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hc, Nat.add_zero]

theorem inGC_of_encodable {p : ParsedSig} (hp : Encodable p) : InGC (p.merkle ⟨GC_SLOT, by decide⟩) := by
  have := hp.2.2.2 ⟨GC_SLOT, by decide⟩
  unfold InMerkleSlot at this
  simpa using this

theorem gcStripSig_gcSpliceSig {p : ParsedSig} {c : Nat} (hp : Encodable p) (hc : c < 2 ^ 16) :
    gcStripSig (gcSpliceSig p c) = p := by
  refine ParsedSig.ext' rfl rfl rfl rfl ?_
  funext k
  simp only [gcStripSig, gcSpliceSig]
  by_cases hk : k.val = GC_SLOT
  · rw [if_pos hk, if_pos hk]
    have hk' : k = ⟨GC_SLOT, by decide⟩ := Fin.ext hk
    subst hk'
    exact gcStrip_gcSplice (inGC_of_encodable hp) hc
  · rw [if_neg hk, if_neg hk]

theorem gcTargetOf_gcSpliceSig {p : ParsedSig} {c : Nat} (hp : Encodable p) (hc : c < 2 ^ 16) :
    gcTargetOf (gcSpliceSig p c) = c := by
  unfold gcTargetOf gcSpliceSig
  simp only [↓reduceIte]
  exact gcLow_gcSplice (inGC_of_encodable hp) hc

/-! ### Logical views: BGS `58`-node array and per-layer HT pieces -/

/-- Logical BGS node array: layers `s = 8..0`, each `[edge_0, …, edge_4, leafGuard]`, then the
    `4` forest auth nodes. Edge `j` of layer `s` is chain slot `5s + j`; the leaf guard is step-1 slot `s`. -/
def bgsNodesOf (p : ParsedSig) : Fin TOTAL_NODES → Node := fun k =>
  if h1 : k.val < 54 then
    if h2 : k.val % 6 < 5 then p.chains ⟨5 * (8 - k.val / 6) + k.val % 6, by unfold CHAIN_SLOTS; omega⟩
    else p.step1 ⟨8 - k.val / 6, by unfold STEP1_SLOTS; omega⟩
  else if h3 : k.val < 58 then p.merkle ⟨k.val - 54, by unfold MERKLE_SLOTS; omega⟩
  else 0

/-- HT layer `l` step-1 node (step-1 slot `9 + l`). -/
def htStep1Of (p : ParsedSig) (l : Nat) : Node :=
  if h : 9 + l < STEP1_SLOTS then p.step1 ⟨9 + l, h⟩ else 0

/-- HT layer `l` non-step-1 chains (`htL l - 1` chain slots from `htOthBase l`). -/
def htOthersOf (p : ParsedSig) (l : Nat) : List Node :=
  (List.range (htL l - 1)).map fun i =>
    if h : htOthBase l + i < CHAIN_SLOTS then p.chains ⟨htOthBase l + i, h⟩ else 0

/-- HT layer `l` auth path (`htHeight l` Merkle slots from `htAuthBase l`). -/
def htAuthOf (p : ParsedSig) (l : Nat) : List Node :=
  (List.range (htHeight l)).map fun i =>
    if h : htAuthBase l + i < MERKLE_SLOTS then p.merkle ⟨htAuthBase l + i, h⟩ else 0

/-- Assemble the wire view from the signer's lists: `fts` (`58` logical BGS nodes), `s1s` (`4` HT step-1
    nodes), `oths` (`80` HT other chains), `auths` (`37` HT auth nodes), `ctrs` (`4` HT counters). -/
def mkParsedSig (r : RVal) (fts s1s oths auths : List Node) (ctrs : List Nat) : ParsedSig where
  r := r
  ctrsHt := fun l => ctrs.getD l.val 0 % htWireRadix l.val
  step1 := fun k => if k.val < 9 then fts.getD (bgsLayerSigBase k.val + 5) 0 else s1s.getD (k.val - 9) 0
  chains := fun k =>
    if k.val < 45 then fts.getD (bgsLayerSigBase (k.val / 5) + k.val % 5) 0 else oths.getD (k.val - 45) 0
  merkle := fun k => if k.val < 4 then fts.getD (54 + k.val) 0 else auths.getD (k.val - 4) 0

theorem bgsNodesOf_mk (r : RVal) (fts s1s oths auths : List Node) (ctrs : List Nat)
    (k : Fin TOTAL_NODES) (hk : k.val < 58) :
    bgsNodesOf (mkParsedSig r fts s1s oths auths ctrs) k = fts.getD k.val 0 := by
  unfold bgsNodesOf mkParsedSig
  by_cases h1 : k.val < 54
  · rw [dif_pos h1]
    by_cases h2 : k.val % 6 < 5
    · rw [dif_pos h2]
      dsimp only
      rw [if_pos (by omega)]
      exact congrArg (fun n => List.getD fts n 0) (by unfold bgsLayerSigBase BGS_R BGS_L; omega)
    · rw [dif_neg h2]
      dsimp only
      rw [if_pos (by omega)]
      exact congrArg (fun n => List.getD fts n 0) (by unfold bgsLayerSigBase BGS_R BGS_L; omega)
  · rw [dif_neg h1, dif_pos hk]
    dsimp only
    rw [if_pos (by omega)]
    exact congrArg (fun n => List.getD fts n 0) (by first | omega | (simp only [Fin.val_mk]; omega))

private theorem getD_slice {xs : List Node} {base len : Nat} {ys : List Node} (hlen : ys.length = len)
    (h : ∀ i < len, xs.getD (base + i) 0 = ys.getD i 0) :
    (List.range len).map (fun i => xs.getD (base + i) 0) = ys := by
  apply List.ext_getElem (by simp [hlen])
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range]
  have hi : i < len := by simpa using h1
  rw [h i hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  rfl

theorem htStep1Of_mk (r : RVal) (fts s1s oths auths : List Node) (ctrs : List Nat) {l : Nat}
    (hl : l < D_LAYERS) :
    htStep1Of (mkParsedSig r fts s1s oths auths ctrs) l = s1s.getD l 0 := by
  unfold htStep1Of mkParsedSig D_LAYERS at *
  rw [dif_pos (by unfold STEP1_SLOTS; omega)]
  dsimp only
  rw [if_neg (by omega)]
  exact congrArg (fun n => List.getD s1s n 0) (by first | omega | (simp only [Fin.val_mk]; omega))

theorem htOthersOf_mk (r : RVal) (fts s1s oths auths : List Node) (ctrs : List Nat) {l : Nat}
    (hl : l < D_LAYERS) {ys : List Node} (hlen : ys.length = htL l - 1)
    (h : ∀ i < htL l - 1, oths.getD (htOthBase l - 45 + i) 0 = ys.getD i 0) :
    htOthersOf (mkParsedSig r fts s1s oths auths ctrs) l = ys := by
  have hb : htOthBase l + (htL l - 1) ≤ CHAIN_SLOTS := by
    have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
    rcases hcases with rfl | rfl | rfl | rfl <;> decide
  have h45 : 45 ≤ htOthBase l := by
    have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
    rcases hcases with rfl | rfl | rfl | rfl <;> decide
  unfold htOthersOf
  rw [← getD_slice hlen h]
  apply List.map_congr_left
  intro i hi
  have hi' : i < htL l - 1 := List.mem_range.mp hi
  rw [dif_pos (by omega)]
  simp only [mkParsedSig]
  rw [if_neg (by omega)]
  exact congrArg (fun n => List.getD oths n 0) (by first | omega | (simp only [Fin.val_mk]; omega))

theorem htAuthOf_mk (r : RVal) (fts s1s oths auths : List Node) (ctrs : List Nat) {l : Nat}
    (hl : l < D_LAYERS) {ys : List Node} (hlen : ys.length = htHeight l)
    (h : ∀ i < htHeight l, auths.getD (htAuthBase l - 4 + i) 0 = ys.getD i 0) :
    htAuthOf (mkParsedSig r fts s1s oths auths ctrs) l = ys := by
  have hb : htAuthBase l + htHeight l ≤ MERKLE_SLOTS := by
    have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
    rcases hcases with rfl | rfl | rfl | rfl <;> decide
  have h4 : 4 ≤ htAuthBase l := by
    have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
    rcases hcases with rfl | rfl | rfl | rfl <;> decide
  unfold htAuthOf
  rw [← getD_slice hlen h]
  apply List.map_congr_left
  intro i hi
  have hi' : i < htHeight l := List.mem_range.mp hi
  rw [dif_pos (by omega)]
  simp only [mkParsedSig]
  rw [if_neg (by omega)]
  exact congrArg (fun n => List.getD auths n 0) (by first | omega | (simp only [Fin.val_mk]; omega))

/-! ### WOTS step-1 slot (`step1Idx`) and chain reconstruction -/

/-- HT chain-step vector of a WOTS+C codeword (digits beyond `htL l` are zero on valid codewords). -/
def htVf (v : WotsDigits) : Nat → Nat :=
  fun ci => if h : ci < 24 then (v ⟨ci, h⟩).val else 0

/-- The (unique, by `wotsStep1Count ≤ 1`) chain with digit `htW l - 2`, else `0`. -/
def step1Idx (l : Nat) (v : WotsDigits) : Nat :=
  ((List.range (htL l)).find? (fun ci => htVf v ci == htW l - 2)).getD 0

def removeAt (i : Nat) (xs : List Node) : List Node := xs.take i ++ xs.drop (i + 1)
def insertAt (i : Nat) (x : Node) (xs : List Node) : List Node := xs.take i ++ x :: xs.drop i

/-- Verify: insert the step-1 node at `step1Idx l v` into the `htL l - 1` other chains. -/
def reconstructWotsChains (l : Nat) (v : WotsDigits) (s1 : Node) (others : List Node) : List Node :=
  insertAt (step1Idx l v) s1 others

theorem htL_pos (l : Nat) : 0 < htL l := by unfold htL; split <;> omega

theorem step1Idx_lt (l : Nat) (v : WotsDigits) : step1Idx l v < htL l := by
  unfold step1Idx
  cases hf : (List.range (htL l)).find? (fun ci => htVf v ci == htW l - 2) with
  | none => exact htL_pos l
  | some c => exact List.mem_range.mp (List.mem_of_find?_eq_some hf)

theorem length_removeAt {i : Nat} {xs : List Node} (hi : i < xs.length) :
    (removeAt i xs).length = xs.length - 1 := by
  unfold removeAt; simp [List.length_take, List.length_drop]; omega

theorem getD_removeAt {i : Nat} {xs : List Node} (hi : i < xs.length) (j : Nat) :
    (removeAt i xs).getD j 0 = if j < i then xs.getD j 0 else xs.getD (j + 1) 0 := by
  unfold removeAt
  have hlen : (xs.take i).length = i := by simp [List.length_take]; omega
  by_cases hj : j < i
  · rw [if_pos hj, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), List.getElem?_take,
      if_pos hj, ← List.getD_eq_getElem?_getD]
  · rw [if_neg hj, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), List.getElem?_drop,
      hlen, ← List.getD_eq_getElem?_getD]
    exact congrArg (fun n => List.getD xs n 0) (by omega)

theorem insertAt_removeAt {i : Nat} {xs : List Node} (hi : i < xs.length) :
    insertAt i (xs.getD i 0) (removeAt i xs) = xs := by
  unfold insertAt removeAt
  have hlen : (xs.take i).length = i := by simp [List.length_take]; omega
  rw [List.take_left' hlen, List.drop_left' hlen]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
    ← List.drop_eq_getElem_cons hi, List.take_append_drop]

theorem insertAt_inj {i : Nat} {x y : Node} {xs ys : List Node} (hl : xs.length = ys.length)
    (hi : i ≤ xs.length) (h : insertAt i x xs = insertAt i y ys) : x = y ∧ xs = ys := by
  unfold insertAt at h
  have hlx : (xs.take i).length = i := by simp [List.length_take]; omega
  have hly : (ys.take i).length = i := by simp [List.length_take]; omega
  obtain ⟨ht, hc⟩ := List.append_inj h (by rw [hlx, hly])
  simp only [List.cons.injEq] at hc
  refine ⟨hc.1, ?_⟩
  rw [← List.take_append_drop i xs, ← List.take_append_drop i ys, ht, hc.2]

/-- Verify-side reconstruction recovers the signer's chain list from (step-1 node, other chains). -/
theorem reconstructWotsChains_split {l : Nat} {v : WotsDigits} {chains : List Node}
    (hlen : chains.length = htL l) :
    reconstructWotsChains l v (chains.getD (step1Idx l v) 0) (removeAt (step1Idx l v) chains) = chains :=
  insertAt_removeAt (by rw [hlen]; exact step1Idx_lt l v)

/-- Reconstruction is injective in (step-1 node, other chains) for `htL l - 1` other chains. -/
theorem reconstructWotsChains_inj {l : Nat} {v : WotsDigits} {s1 s1' : Node} {o o' : List Node}
    (ho : o.length = htL l - 1) (ho' : o'.length = htL l - 1)
    (h : reconstructWotsChains l v s1 o = reconstructWotsChains l v s1' o') : s1 = s1' ∧ o = o' :=
  insertAt_inj (ho.trans ho'.symm) (by have := step1Idx_lt l v; omega) h

/-- With at most one step-1 digit, every other chain has digit `≠ htW l - 2`. -/
theorem htVf_ne_of_ne_step1Idx {l : Nat} {v : WotsDigits} (hv : wotsStep1Count l v ≤ 1)
    {ci : Nat} (hci : ci < htL l) (hne : ci ≠ step1Idx l v) : htVf v ci ≠ htW l - 2 := by
  intro hbad
  have hci24 : ci < 24 := lt_of_lt_of_le hci (htL_le_24 l)
  cases hf : (List.range (htL l)).find? (fun ci => htVf v ci == htW l - 2) with
  | none =>
    have := List.find?_eq_none.mp hf ci (List.mem_range.mpr hci)
    simp [hbad] at this
  | some c0 =>
    have hc0 := List.find?_some hf
    have hc0L : c0 < htL l := List.mem_range.mp (List.mem_of_find?_eq_some hf)
    have hidx : step1Idx l v = c0 := by unfold step1Idx; rw [hf]; rfl
    have hc024 : c0 < 24 := lt_of_lt_of_le hc0L (htL_le_24 l)
    have hne' : ci ≠ c0 := hidx ▸ hne
    have hc0v : htVf v c0 = htW l - 2 := by simpa using hc0
    have hsub : ({⟨ci, hci24⟩, ⟨c0, hc024⟩} : Finset (Fin 24)) ⊆ Finset.univ := Finset.subset_univ _
    have hsum := Finset.sum_le_sum_of_subset (f := fun i : Fin 24 =>
      if i.val < htL l ∧ (v i).val = htW l - 2 then 1 else 0) hsub
    rw [Finset.sum_pair (by intro h; exact hne' (Fin.mk.inj_iff.mp h))] at hsum
    have e1 : (v ⟨ci, hci24⟩).val = htW l - 2 := by simpa [htVf, hci24] using hbad
    have e2 : (v ⟨c0, hc024⟩).val = htW l - 2 := by simpa [htVf, hc024] using hc0v
    simp only [hci, e1, hc0L, e2, and_self, ↓reduceIte] at hsum
    unfold wotsStep1Count at hv
    omega

end ShrincsGolfCandidate.Bgs4.Scheme
