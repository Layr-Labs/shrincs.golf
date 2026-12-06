import ShrincsGolfCandidate.Bgs4.Params
import ShrincsGolfCandidate.Bgs4.Codebook
import ShrincsGolfCandidate.Bgs4.GateCarry
import ShrincsGolfCandidate.Bgs4.Security.WaveD.FracCodec

/-!
# `S = 2,874 B` split FRAC + gate carry + `U-T` HT digest carry signature codec

Canonical bit-exact layout (`22,991` bits + `1` zero pad bit = `8 · 2874`, little-endian bit order):
- `[0, 1182)`: `SMALL`, mixed radix LSB-first (`183` digits, `37` limbs, top limb `30` bits):
  - `0..3`: `ctr_ht 0..3` at the full PR-30 radices `htMaxCtr l = [1208151, 1208151, 1136753, 1136753]`,
  - `4..7`: the `sq` digit of the top-tree auth node carrying layer `0..3`'s digest carry
    (slots `33, 34, 35, 32`; radices `htCarrySqRadix = [20, 20, 21, 21]`),
  - `8..20`: `13` base-150 slot `hi` digits (`9` BGS leaf guards `s = 0..8`, `4` HT step-1 chains),
  - `21..145`: `125` base-69 chain `hi` digits (`45` BGS edges, `80` HT other chains),
  - `146..182`: `37` base-69 `hi` digits of the non-carried Merkle slots `0..31, 36..40` (`4` forest auth,
    `33` HT auth; at the gate-carry slot `40` the wire value's `x >> 105`).
  The decoder rejects `SMALL ≥ ∏ radices` (`∏` has bit length exactly 1,182).
- `[1182, 2755)`: `13 × 121`-bit slot `lo`; `[2755, 2852)`: raw 97-bit `R`;
  `[2852, 18102)`: `125 × 122`-bit chain `lo`;
- `[18102, 22991)`: `41` Merkle `lo` in slot order (`merkleOff`, `merkleLoBits`): `121` bits, except the
  HT-carry slots `32..35` (`107` bits) and the gate-carry slot `40` = `auth[3][8]` (`105` bits of `node >> 16`);
- bit `22991`: zero pad bit (the decoder rejects `1`).

Every node `x` splits losslessly as `x = lo + hi · 2^k` (`ofParts`; slot `k = 121, hi < 150`,
chain `k = 122, hi < 69`, Merkle slot `k = merkleLoBits k, hi < merkleHiRadix k`).
`Encodable` is the wire view (slot `40` is `InGC`, slots `htCarrySlot l` are `InCarried l`), `EncodableFull`
the signer's full view (every Merkle node `InMerkle`); `stripSig = htCarryStripSig ∘ gcStripSig` maps the
full view to the wire view, `gcSpliceSig` / `htCarryReconstruct` go back.
Main results: `decodeSig_encodeSig`, `encodeSig_of_decodeSig`, `decodeSig_inj`, `decodeSig_encodable`,
`htCarryReconstruct_strip`, `htCarryReconstruct_spec`, `encodable_stripSig`, plus `step1Idx`,
`reconstructWotsChains`.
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

/-! ### Merkle slot geometry (gate carry + `U-T` HT carries) -/

/-- Raw (`lo`) width of Merkle slot `k`: `105` at the gate-carry slot `40`, `107` at the HT-carry slots
    `32..35`, `121` elsewhere. -/
def merkleLoBits (k : Nat) : Nat := if k = 40 then 105 else if 32 ≤ k ∧ k < 36 then 107 else 121

/-- Radix of Merkle slot `k`'s `SMALL` digit: `htCarrySqRadix l` at the slot carrying layer `l`, `69` elsewhere. -/
def merkleHiRadix (k : Nat) : Nat :=
  if k = 32 then htCarrySqRadix 3 else if 33 ≤ k ∧ k < 36 then htCarrySqRadix (k - 33) else WIRE_HI

/-- Offset of Merkle slot `k` inside the Merkle region `[18102, 22991)`. -/
def merkleOff (k : Nat) : Nat :=
  if k ≤ 32 then 121 * k else if k ≤ 36 then 3872 + 107 * (k - 32) else 4300 + 121 * (k - 36)

/-- The Merkle slot owning offset `o < 4889` of the Merkle region. -/
def merkleSlotOfOff (o : Nat) : Nat :=
  if o < 3872 then o / 121 else if o < 4300 then 32 + (o - 3872) / 107 else 36 + (o - 4300) / 121

/-- `SMALL` index of Merkle slot `k`'s digit: `4 + l` at the slot carrying layer `l` (`33, 34, 35, 32` ->
    `4, 5, 6, 7`), `146 + k` for `k < 32`, `142 + k` for `36 ≤ k < 41`. -/
def merkleSmallIdx (k : Nat) : Nat :=
  if k < 32 then 146 + k else if k = 32 then 7 else if k < 36 then k - 29 else 142 + k

/-- Inverse of `merkleSmallIdx` on `[4, 8) ∪ [146, 183)`. -/
def merkleOfSmallIdx (i : Nat) : Nat :=
  if i < 7 then i + 29 else if i < 8 then 32 else if i < 178 then i - 146 else i - 142

theorem merkleLoBits_le (k : Nat) : merkleLoBits k ≤ 121 := by
  unfold merkleLoBits; split_ifs <;> omega

theorem merkleLoBits_gc : merkleLoBits GC_SLOT = 105 := by decide

theorem merkleLoBits_carry (l : Nat) : merkleLoBits (htCarrySlot l) = HT_CARRY_LO := by
  have := htCarrySlot_range l
  unfold merkleLoBits HT_CARRY_LO; rw [if_neg (by omega), if_pos this]

theorem merkleLoBits_of_none {k : Nat} (h : merkleCarryLayer k = none) (hk : k ≠ GC_SLOT) :
    merkleLoBits k = 121 := by
  rw [merkleCarryLayer_none] at h; unfold GC_SLOT at hk
  unfold merkleLoBits; rw [if_neg hk, if_neg (by omega)]

theorem merkleHiRadix_le (k : Nat) : merkleHiRadix k ≤ 69 := by
  unfold merkleHiRadix; split_ifs
  · exact le_trans (htCarrySqRadix_le 3) (by decide)
  · exact le_trans (htCarrySqRadix_le _) (by decide)
  · exact le_refl _

theorem merkleHiRadix_pos (k : Nat) : 0 < merkleHiRadix k := by
  unfold merkleHiRadix; split_ifs
  · exact htCarrySqRadix_pos 3
  · exact htCarrySqRadix_pos _
  · decide

private theorem carry_cases {l : Nat} (hl : l < 4) : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega

theorem merkleHiRadix_carry {l : Nat} (hl : l < 4) : merkleHiRadix (htCarrySlot l) = htCarrySqRadix l := by
  rcases carry_cases hl with rfl | rfl | rfl | rfl <;> decide

theorem merkleHiRadix_of_none {k : Nat} (h : merkleCarryLayer k = none) : merkleHiRadix k = WIRE_HI := by
  rw [merkleCarryLayer_none] at h
  unfold merkleHiRadix; rw [if_neg (by omega), if_neg (by omega)]

theorem merkleHiRadix_gc : merkleHiRadix GC_SLOT = WIRE_HI := by decide

theorem merkleLo_fits (k : Nat) : merkleHiRadix k * 2 ^ merkleLoBits k ≤ 2 ^ 129 :=
  le_trans (Nat.mul_le_mul (merkleHiRadix_le k) (Nat.pow_le_pow_right (by decide) (merkleLoBits_le k)))
    (by norm_num)

/-- Slot `k < 41` ends inside the `4,889`-bit Merkle region. -/
theorem merkleOff_end {k : Nat} (hk : k < MERKLE_SLOTS) : merkleOff k + merkleLoBits k ≤ 4889 := by
  unfold MERKLE_SLOTS at hk; unfold merkleOff merkleLoBits; split_ifs <;> omega

theorem merkleSlotOfOff_off {k j : Nat} (hk : k < MERKLE_SLOTS) (hj : j < merkleLoBits k) :
    merkleSlotOfOff (merkleOff k + j) = k := by
  unfold MERKLE_SLOTS at hk
  have key : ∀ o, merkleOff k = o → merkleSlotOfOff (o + j) = k := by
    intro o ho
    unfold merkleOff at ho; unfold merkleLoBits at hj; unfold merkleSlotOfOff
    split_ifs at ho hj ⊢ <;> omega
  exact key _ rfl

theorem merkleSlotOfOff_spec {o : Nat} (ho : o < 4889) :
    merkleSlotOfOff o < MERKLE_SLOTS ∧ merkleOff (merkleSlotOfOff o) ≤ o ∧
      o < merkleOff (merkleSlotOfOff o) + merkleLoBits (merkleSlotOfOff o) := by
  have key : ∀ k, merkleSlotOfOff o = k →
      k < MERKLE_SLOTS ∧ merkleOff k ≤ o ∧ o < merkleOff k + merkleLoBits k := by
    intro k hk
    unfold merkleSlotOfOff at hk; unfold MERKLE_SLOTS merkleOff merkleLoBits
    split_ifs at hk ⊢ <;> omega
  exact key _ rfl

theorem merkleSmallIdx_range {k : Nat} (hk : k < MERKLE_SLOTS) :
    (4 ≤ merkleSmallIdx k ∧ merkleSmallIdx k < 8) ∨ (146 ≤ merkleSmallIdx k ∧ merkleSmallIdx k < 183) := by
  unfold MERKLE_SLOTS at hk; unfold merkleSmallIdx; split_ifs <;> omega

theorem merkleSmallIdx_lt {k : Nat} (hk : k < MERKLE_SLOTS) : merkleSmallIdx k < 183 := by
  rcases merkleSmallIdx_range hk with h | h <;> omega

theorem merkleOfSmallIdx_smallIdx {k : Nat} (hk : k < MERKLE_SLOTS) : merkleOfSmallIdx (merkleSmallIdx k) = k := by
  unfold MERKLE_SLOTS at hk
  have key : ∀ i, merkleSmallIdx k = i → merkleOfSmallIdx i = k := by
    intro i hi
    unfold merkleSmallIdx at hi; unfold merkleOfSmallIdx
    split_ifs at hi ⊢ <;> omega
  exact key _ rfl

theorem merkleSmallIdx_ofSmallIdx {i : Nat} (hi : (4 ≤ i ∧ i < 8) ∨ (146 ≤ i ∧ i < 183)) :
    merkleOfSmallIdx i < MERKLE_SLOTS ∧ merkleSmallIdx (merkleOfSmallIdx i) = i := by
  unfold MERKLE_SLOTS
  have key : ∀ k, merkleOfSmallIdx i = k → k < 41 ∧ merkleSmallIdx k = i := by
    intro k hk
    unfold merkleOfSmallIdx at hk; unfold merkleSmallIdx
    split_ifs at hk ⊢ <;> omega
  exact key _ rfl

theorem merkleSmallIdx_inj {k k' : Nat} (hk : k < MERKLE_SLOTS) (hk' : k' < MERKLE_SLOTS)
    (h : merkleSmallIdx k = merkleSmallIdx k') : k = k' := by
  rw [← merkleOfSmallIdx_smallIdx hk, h, merkleOfSmallIdx_smallIdx hk']

theorem merkleSmallIdx_carry {l : Nat} (hl : l < 4) : merkleSmallIdx (htCarrySlot l) = 4 + l := by
  rcases carry_cases hl with rfl | rfl | rfl | rfl <;> decide

theorem merkleSmallIdx_gc : merkleSmallIdx GC_SLOT = 182 := by decide

/-! ### Wire ranges -/

/-- Wire-view range of the gate-carry slot `40` (`auth[3][8] >> 16 < 69 · 2^105`). -/
def InGC (x : Node) : Prop := x.toNat < WIRE_HI * 2 ^ MERKLE_GC_LO

/-- Wire-view range of the node carrying layer `l`'s digest carry (`lo + sq · 2^107`, `sq < htCarrySqRadix l`). -/
def InCarried (l : Nat) (x : Node) : Prop := x.toNat < htCarrySqRadix l * 2 ^ HT_CARRY_LO

/-- Per-slot wire range for `p.merkle k`: `x < merkleHiRadix k · 2^merkleLoBits k` (`InGC` at slot `40`,
    `InCarried l` at `htCarrySlot l`, `InMerkle` elsewhere: `inMerkleSlot_gc / _carry / _plain`). -/
def InMerkleSlot (k : Nat) (x : Node) : Prop := x.toNat < merkleHiRadix k * 2 ^ merkleLoBits k

/-- A `ParsedSig` is encodable (wire view) iff every counter is below its range and every wire slot is in range. -/
def Encodable (p : ParsedSig) : Prop :=
  (∀ l : Fin D_LAYERS, p.ctrsHt l < htMaxCtr l.val) ∧ (∀ k, InStep1 (p.step1 k)) ∧
    (∀ k, InChain (p.chains k)) ∧ (∀ k, InMerkleSlot k.val (p.merkle k))

/-- The signer's full view: as `Encodable`, with full Merkle nodes at the gate-carry and HT-carry slots. -/
def EncodableFull (p : ParsedSig) : Prop :=
  (∀ l : Fin D_LAYERS, p.ctrsHt l < htMaxCtr l.val) ∧ (∀ k, InStep1 (p.step1 k)) ∧
    (∀ k, InChain (p.chains k)) ∧ (∀ k, InMerkle (p.merkle k))

theorem inMerkleSlot_gc {x : Node} : InMerkleSlot GC_SLOT x ↔ InGC x := by
  unfold InMerkleSlot InGC; rw [merkleHiRadix_gc, merkleLoBits_gc]; rfl

theorem inMerkleSlot_carry {l : Nat} (hl : l < 4) {x : Node} : InMerkleSlot (htCarrySlot l) x ↔ InCarried l x := by
  unfold InMerkleSlot InCarried; rw [merkleHiRadix_carry hl, merkleLoBits_carry]

theorem inMerkleSlot_plain {k : Nat} (h : merkleCarryLayer k = none) (hk : k ≠ GC_SLOT) {x : Node} :
    InMerkleSlot k x ↔ InMerkle x := by
  unfold InMerkleSlot InMerkle MERKLE_RADIX
  rw [merkleHiRadix_of_none h, merkleLoBits_of_none h hk]; unfold WIRE_HI
  rw [show (69 : Nat) * 2 ^ 121 = 138 * 2 ^ 120 by norm_num]

theorem inMerkle_of_inMerkleSlot {k : Nat} {x : Node} (h : InMerkleSlot k x) : InMerkle x := by
  unfold InMerkleSlot at h; unfold InMerkle MERKLE_RADIX
  calc x.toNat < merkleHiRadix k * 2 ^ merkleLoBits k := h
    _ ≤ 69 * 2 ^ 121 := Nat.mul_le_mul (merkleHiRadix_le k) (Nat.pow_le_pow_right (by decide) (merkleLoBits_le k))
    _ = 138 * 2 ^ 120 := by norm_num

theorem inMerkle_of_inGC {x : Node} (h : InGC x) : InMerkle x :=
  inMerkle_of_inMerkleSlot (inMerkleSlot_gc.mpr h)

theorem inMerkle_of_inCarried {l : Nat} (hl : l < 4) {x : Node} (h : InCarried l x) : InMerkle x :=
  inMerkle_of_inMerkleSlot ((inMerkleSlot_carry hl).mpr h)

theorem encodableFull_of_encodable {p : ParsedSig} (hp : Encodable p) : EncodableFull p :=
  ⟨hp.1, hp.2.1, hp.2.2.1, fun k => inMerkle_of_inMerkleSlot (hp.2.2.2 k)⟩


/-! ### FRAC node parts -/

/-- `lo + hi · 2^k` as a 129-bit node. -/
def ofParts {k : Nat} (lo : BitVec k) (hi : Nat) : Node := BitVec.ofNat 129 (lo.toNat + hi * 2 ^ k)

/-- Slot (`150·2^121`), chain (`69·2^122`), Merkle (`69·2^121`) instances. -/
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

theorem slot_fits : 150 * 2 ^ 121 ≤ 2 ^ 129 := by norm_num
theorem chain_fits : 69 * 2 ^ 122 ≤ 2 ^ 129 := by norm_num
theorem merkle_fits : 69 * 2 ^ 121 ≤ 2 ^ 129 := by norm_num

theorem inStep1_slotOfParts (lo : BitVec 121) {hi : Nat} (h : hi < 150) : InStep1 (slotOfParts lo hi) := by
  have := ofParts_lt slot_fits lo h
  unfold InStep1 STEP1_RADIX; exact this

theorem inChain_chainOfParts (lo : BitVec 122) {hi : Nat} (h : hi < 69) : InChain (chainOfParts lo hi) := by
  have := ofParts_lt chain_fits lo h
  unfold InChain CHAIN_RADIX; rw [show (138 : Nat) * 2 ^ 121 = 69 * 2 ^ 122 by norm_num]; exact this

theorem inMerkle_merkleOfParts (lo : BitVec 121) {hi : Nat} (h : hi < 69) :
    InMerkle (merkleOfParts lo hi) := by
  have := ofParts_lt merkle_fits lo h
  unfold InMerkle MERKLE_RADIX; rw [show (138 : Nat) * 2 ^ 120 = 69 * 2 ^ 121 by norm_num]; exact this

theorem hi_lt_of_inStep1 {x : Node} (h : InStep1 x) : x.toNat / 2 ^ 121 < 150 := by
  unfold InStep1 STEP1_RADIX at h
  exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr h

theorem hi_lt_of_inChain {x : Node} (h : InChain x) : x.toNat / 2 ^ 122 < 69 := by
  unfold InChain CHAIN_RADIX at h
  exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [show (69 : Nat) * 2 ^ 122 = 138 * 2 ^ 121 by norm_num]; exact h)

theorem hi_lt_of_inMerkle {x : Node} (h : InMerkle x) : x.toNat / 2 ^ 121 < 69 := by
  unfold InMerkle MERKLE_RADIX at h
  exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [show (69 : Nat) * 2 ^ 121 = 138 * 2 ^ 120 by norm_num]; exact h)

theorem inMerkleSlot_ofParts {k : Nat} (lo : BitVec (merkleLoBits k)) {hi : Nat} (h : hi < merkleHiRadix k) :
    InMerkleSlot k (ofParts lo hi) :=
  ofParts_lt (merkleLo_fits k) lo h

theorem hi_lt_of_inMerkleSlot {k : Nat} {x : Node} (h : InMerkleSlot k x) :
    x.toNat / 2 ^ merkleLoBits k < merkleHiRadix k :=
  (Nat.div_lt_iff_lt_mul (by positivity)).mpr h

/-- Slot-indexed form of `hi_lt_of_inMerkleSlot` (keeps `merkleLoBits j` syntactic in `j`). -/
theorem hi_lt_of_merkle {p : ParsedSig} (hp : ∀ k, InMerkleSlot k.val (p.merkle k)) (j : Nat)
    (hj : j < MERKLE_SLOTS) : (p.merkle ⟨j, hj⟩).toNat / 2 ^ merkleLoBits j < merkleHiRadix j :=
  hi_lt_of_inMerkleSlot (hp ⟨j, hj⟩)

/-! ### `U-T` digest carry: split / strip / splice / reconstruct of a carried node

A carried node `x < 69 · 2^121` is `x = lo + q · 2^107` with `q < HT_CARRY_MAXQ = 69 · 2^14`; the signer
sends `lo` and `sq = q / T_l` (`htCarryStrip`), the carry `c = q % T_l` (`htCarryOf`) is the layer-`l`
`H_wots` digest carry, recovered by the verifier, which rebuilds `q = c + T_l · sq` (`htCarryReconstruct`). -/

def htCarryOf (l : Nat) (x : Node) : Nat := (x.toNat / 2 ^ HT_CARRY_LO) % htCarryT l

def htCarrySq (l : Nat) (x : Node) : Nat := (x.toNat / 2 ^ HT_CARRY_LO) / htCarryT l

/-- Wire value of a carried node: `lo + sq · 2^107`. -/
def htCarryStrip (l : Nat) (x : Node) : Node := ofParts (x.setWidth HT_CARRY_LO) (htCarrySq l x)

/-- Unchecked splice: `lo + (c + T_l · sq) · 2^107` from a wire value `w = lo + sq · 2^107`. -/
def htCarrySplice (l : Nat) (w : Node) (c : Nat) : Node :=
  BitVec.ofNat 129 (w.toNat % 2 ^ HT_CARRY_LO + (c + htCarryT l * (w.toNat / 2 ^ HT_CARRY_LO)) * 2 ^ HT_CARRY_LO)

/-- Verifier: rebuild the carried node from its wire value `w` and the carry `c`; rejects `q ≥ 69 · 2^14`. -/
def htCarryReconstruct (l : Nat) (w : Node) (c : Nat) : Option Node :=
  if c + htCarryT l * (w.toNat / 2 ^ HT_CARRY_LO) < HT_CARRY_MAXQ then some (htCarrySplice l w c) else none

theorem carried_fits (l : Nat) : htCarrySqRadix l * 2 ^ HT_CARRY_LO ≤ 2 ^ 129 :=
  le_trans (Nat.mul_le_mul_right _ (htCarrySqRadix_le l)) (by unfold HT_CARRY_LO; norm_num)

theorem htCarryOf_lt (l : Nat) (x : Node) : htCarryOf l x < htCarryT l :=
  Nat.mod_lt _ (htCarryT_pos l)

private theorem q_lt_of_inMerkle {x : Node} (hx : InMerkle x) : x.toNat / 2 ^ HT_CARRY_LO < HT_CARRY_MAXQ := by
  rw [Nat.div_lt_iff_lt_mul (by positivity), htCarryMaxQ_mul]; exact hx

theorem htCarrySq_lt (l : Nat) {x : Node} (hx : InMerkle x) : htCarrySq l x < htCarrySqRadix l := by
  unfold htCarrySq
  rw [Nat.div_lt_iff_lt_mul (htCarryT_pos l)]
  have h1 := q_lt_of_inMerkle hx
  have h2 := htCarryMaxQ_le_prod l
  rw [Nat.mul_comm] at h2
  omega

theorem inCarried_htCarryStrip (l : Nat) {x : Node} (hx : InMerkle x) : InCarried l (htCarryStrip l x) :=
  ofParts_lt (carried_fits l) _ (htCarrySq_lt l hx)

theorem htCarryStrip_toNat (l : Nat) {x : Node} (hx : InMerkle x) :
    (htCarryStrip l x).toNat = x.toNat % 2 ^ HT_CARRY_LO + htCarrySq l x * 2 ^ HT_CARRY_LO := by
  unfold htCarryStrip
  rw [ofParts_toNat (carried_fits l) _ (htCarrySq_lt l hx), BitVec.toNat_setWidth]

private theorem strip_lo (l : Nat) {x : Node} (hx : InMerkle x) :
    (htCarryStrip l x).toNat % 2 ^ HT_CARRY_LO = x.toNat % 2 ^ HT_CARRY_LO := by
  rw [htCarryStrip_toNat l hx, Nat.add_mul_mod_self_right, Nat.mod_mod]

private theorem strip_hi (l : Nat) {x : Node} (hx : InMerkle x) :
    (htCarryStrip l x).toNat / 2 ^ HT_CARRY_LO = htCarrySq l x := by
  unfold htCarryStrip; exact ofParts_hi (carried_fits l) _ (htCarrySq_lt l hx)

private theorem carry_add_sq (l : Nat) (x : Node) :
    htCarryOf l x + htCarryT l * htCarrySq l x = x.toNat / 2 ^ HT_CARRY_LO := by
  unfold htCarryOf htCarrySq; exact Nat.mod_add_div _ _

theorem htCarrySplice_strip (l : Nat) {x : Node} (hx : InMerkle x) :
    htCarrySplice l (htCarryStrip l x) (htCarryOf l x) = x := by
  apply BitVec.eq_of_toNat_eq
  unfold htCarrySplice
  rw [strip_lo l hx, strip_hi l hx, carry_add_sq, BitVec.toNat_ofNat, Nat.mod_add_div',
    Nat.mod_eq_of_lt x.isLt]

theorem htCarryReconstruct_strip (l : Nat) {x : Node} (hx : InMerkle x) :
    htCarryReconstruct l (htCarryStrip l x) (htCarryOf l x) = some x := by
  unfold htCarryReconstruct
  rw [strip_hi l hx, carry_add_sq, if_pos (q_lt_of_inMerkle hx), htCarrySplice_strip l hx]

/-- The spliced value, without overflow (`c < T_l`, `sq < sqRadix_l`: `q < T_l · sqRadix_l ≤ 2^21`). -/
theorem htCarrySplice_toNat {l : Nat} {w : Node} {c : Nat} (hw : InCarried l w) (hc : c < htCarryT l) :
    (htCarrySplice l w c).toNat =
      w.toNat % 2 ^ HT_CARRY_LO + (c + htCarryT l * (w.toNat / 2 ^ HT_CARRY_LO)) * 2 ^ HT_CARRY_LO := by
  unfold htCarrySplice
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have hsq : w.toNat / 2 ^ HT_CARRY_LO < htCarrySqRadix l := (Nat.div_lt_iff_lt_mul (by positivity)).mpr hw
  have hq : c + htCarryT l * (w.toNat / 2 ^ HT_CARRY_LO) + 1 ≤ 2 ^ 21 := by
    have h1 : htCarryT l * (w.toNat / 2 ^ HT_CARRY_LO) + htCarryT l ≤ htCarryT l * htCarrySqRadix l := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hsq
    have h2 := htCarry_prod_le l
    omega
  have hlo : w.toNat % 2 ^ HT_CARRY_LO < 2 ^ HT_CARRY_LO := Nat.mod_lt _ (by positivity)
  calc w.toNat % 2 ^ HT_CARRY_LO + (c + htCarryT l * (w.toNat / 2 ^ HT_CARRY_LO)) * 2 ^ HT_CARRY_LO
      < 2 ^ HT_CARRY_LO + (c + htCarryT l * (w.toNat / 2 ^ HT_CARRY_LO)) * 2 ^ HT_CARRY_LO := by omega
    _ = (c + htCarryT l * (w.toNat / 2 ^ HT_CARRY_LO) + 1) * 2 ^ HT_CARRY_LO := by ring
    _ ≤ 2 ^ 21 * 2 ^ HT_CARRY_LO := Nat.mul_le_mul_right _ hq
    _ ≤ 2 ^ 129 := by unfold HT_CARRY_LO; norm_num

private theorem splice_hi {l : Nat} {w : Node} {c : Nat} (hw : InCarried l w) (hc : c < htCarryT l) :
    (htCarrySplice l w c).toNat / 2 ^ HT_CARRY_LO = c + htCarryT l * (w.toNat / 2 ^ HT_CARRY_LO) := by
  rw [htCarrySplice_toNat hw hc, Nat.add_mul_div_right _ _ (by positivity),
    Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity)), Nat.zero_add]

theorem htCarryOf_splice {l : Nat} {w : Node} {c : Nat} (hw : InCarried l w) (hc : c < htCarryT l) :
    htCarryOf l (htCarrySplice l w c) = c := by
  unfold htCarryOf; rw [splice_hi hw hc, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]

theorem htCarrySq_splice {l : Nat} {w : Node} {c : Nat} (hw : InCarried l w) (hc : c < htCarryT l) :
    htCarrySq l (htCarrySplice l w c) = w.toNat / 2 ^ HT_CARRY_LO := by
  unfold htCarrySq
  rw [splice_hi hw hc, Nat.add_mul_div_left _ _ (htCarryT_pos l), Nat.div_eq_of_lt hc, Nat.zero_add]

theorem htCarryStrip_splice {l : Nat} {w : Node} {c : Nat} (hw : InCarried l w) (hc : c < htCarryT l) :
    htCarryStrip l (htCarrySplice l w c) = w := by
  have hsw : (htCarrySplice l w c).setWidth HT_CARRY_LO = w.setWidth HT_CARRY_LO := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, htCarrySplice_toNat hw hc, Nat.add_mul_mod_self_right,
      Nat.mod_mod]
  unfold htCarryStrip; rw [hsw, htCarrySq_splice hw hc]; exact ofParts_split w

theorem inMerkle_htCarrySplice_iff {l : Nat} {w : Node} {c : Nat} (hw : InCarried l w) (hc : c < htCarryT l) :
    InMerkle (htCarrySplice l w c) ↔ c + htCarryT l * (w.toNat / 2 ^ HT_CARRY_LO) < HT_CARRY_MAXQ := by
  unfold InMerkle
  rw [← htCarryMaxQ_mul, htCarrySplice_toNat hw hc]
  have hlo : w.toNat % 2 ^ HT_CARRY_LO < 2 ^ HT_CARRY_LO := Nat.mod_lt _ (by positivity)
  constructor
  · intro h
    by_contra hge
    have := Nat.mul_le_mul_right (2 ^ HT_CARRY_LO) (Nat.le_of_not_lt hge)
    omega
  · intro h
    have := Nat.mul_le_mul_right (2 ^ HT_CARRY_LO) (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at this
    omega

theorem htCarryReconstruct_spec {l : Nat} {w x : Node} {c : Nat}
    (hw : InCarried l w) (hc : c < htCarryT l) (h : htCarryReconstruct l w c = some x) :
    InMerkle x ∧ htCarryStrip l x = w ∧ htCarryOf l x = c := by
  unfold htCarryReconstruct at h
  split_ifs at h with hq
  injection h with hx; subst hx
  exact ⟨(inMerkle_htCarrySplice_iff hw hc).mpr hq, htCarryStrip_splice hw hc, htCarryOf_splice hw hc⟩

/-- Uniqueness: for a wire value `w` and a carry `c < T_l`, the reconstructed node is the unique in-range node
    that strips to `w` with carry `c`. -/
theorem htCarryReconstruct_eq_some_iff {l : Nat} {w x : Node} {c : Nat}
    (hw : InCarried l w) (hc : c < htCarryT l) :
    htCarryReconstruct l w c = some x ↔ InMerkle x ∧ htCarryStrip l x = w ∧ htCarryOf l x = c := by
  constructor
  · exact htCarryReconstruct_spec hw hc
  · rintro ⟨hx, rfl, rfl⟩; exact htCarryReconstruct_strip l hx

/-! ### `SMALL` mixed-radix digits -/

/-- Radix of `SMALL` digit `i` (`183` digits: `4` counters, `4` carried `sq`, `13` base-150, `162` base-69). -/
def smallRadixAt (i : Nat) : Nat :=
  if i < D_LAYERS then htMaxCtr i else if i < 8 then htCarrySqRadix (i - 4) else if i < 21 then STEP1_HI
  else WIRE_HI

def smallRadices : List Nat := List.ofFn fun i : Fin 183 => smallRadixAt i.val

/-- `SMALL` digit of Merkle slot `k`: its wire value divided by `2 ^ merkleLoBits k`. -/
def merkleDigit (p : ParsedSig) (k : Nat) : Nat :=
  if hk : k < MERKLE_SLOTS then (p.merkle ⟨k, hk⟩).toNat / 2 ^ merkleLoBits k else 0

/-- `SMALL` digit `i` of `p`: counters, carried `sq`, `13` slot `hi`, `125` chain `hi`, non-carried Merkle `hi`. -/
def smallDigitAt (p : ParsedSig) (i : Nat) : Nat :=
  if h : i < D_LAYERS then p.ctrsHt ⟨i, h⟩
  else if i < 8 then merkleDigit p (merkleOfSmallIdx i)
  else if h1 : i < 21 then (p.step1 ⟨i - 8, by unfold STEP1_SLOTS; omega⟩).toNat / 2 ^ 121
  else if h2 : i < 146 then (p.chains ⟨i - 21, by unfold CHAIN_SLOTS; omega⟩).toNat / 2 ^ 122
  else if i < 183 then merkleDigit p (merkleOfSmallIdx i)
  else 0

def smallDigits (p : ParsedSig) : List Nat := List.ofFn fun i : Fin 183 => smallDigitAt p i.val

def smallOf (p : ParsedSig) : Nat := FracCodec.encode smallRadices (smallDigits p)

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

theorem smallRadices_prod_lt : smallRadices.prod < 2 ^ 1182 := by decide +kernel

/-- Same list as `FracCodec.Inst2899.smallRadices 69 150` (the contract order). -/
theorem smallRadices_eq_inst : smallRadices = FracCodec.Inst2899.smallRadices 69 150 := by decide +kernel

theorem smallRadices_pos : ∀ r ∈ smallRadices, 0 < r := by
  intro r hr
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
  simp only [smallRadices, List.getElem_ofFn]
  unfold smallRadixAt; split_ifs
  · exact htMaxCtr_pos _
  · exact htCarrySqRadix_pos _
  · decide
  · decide

theorem smallRadixAt_merkle_all : ∀ k < 41, smallRadixAt (merkleSmallIdx k) = merkleHiRadix k := by
  decide +kernel

theorem smallRadixAt_merkle {k : Nat} (hk : k < MERKLE_SLOTS) : smallRadixAt (merkleSmallIdx k) = merkleHiRadix k :=
  smallRadixAt_merkle_all k hk

theorem smallDigitAt_merkle (p : ParsedSig) {k : Nat} (hk : k < MERKLE_SLOTS) :
    smallDigitAt p (merkleSmallIdx k) = (p.merkle ⟨k, hk⟩).toNat / 2 ^ merkleLoBits k := by
  have hinv := merkleOfSmallIdx_smallIdx hk
  have hmd : merkleDigit p k = (p.merkle ⟨k, hk⟩).toNat / 2 ^ merkleLoBits k := by
    unfold merkleDigit; rw [dif_pos hk]
  unfold smallDigitAt
  rcases merkleSmallIdx_range hk with ⟨h4, h8⟩ | ⟨h146, h183⟩
  · rw [dif_neg (by unfold D_LAYERS; omega), if_pos h8, hinv, hmd]
  · rw [dif_neg (by unfold D_LAYERS; omega), if_neg (by omega), dif_neg (by omega), dif_neg (by omega),
      if_pos h183, hinv, hmd]

theorem smallDigitAt_step1 (p : ParsedSig) (k : Fin STEP1_SLOTS) :
    smallDigitAt p (8 + k.val) = (p.step1 k).toNat / 2 ^ 121 := by
  have hk := k.isLt; unfold STEP1_SLOTS at hk
  unfold smallDigitAt
  rw [dif_neg (by unfold D_LAYERS; omega), if_neg (by omega), dif_pos (by omega)]
  simp only [show 8 + k.val - 8 = k.val by omega]

theorem smallDigitAt_chain (p : ParsedSig) (k : Fin CHAIN_SLOTS) :
    smallDigitAt p (21 + k.val) = (p.chains k).toNat / 2 ^ 122 := by
  have hk := k.isLt; unfold CHAIN_SLOTS at hk
  unfold smallDigitAt
  rw [dif_neg (by unfold D_LAYERS; omega), if_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
  simp only [show 21 + k.val - 21 = k.val by omega]

/-- Every `SMALL` index is a counter, a step-1 digit, a chain digit, or a Merkle slot's digit. -/
private theorem small_cases {i : Nat} (hi : i < 183) :
    i < 4 ∨ (∃ k : Fin STEP1_SLOTS, i = 8 + k.val) ∨ (∃ k : Fin CHAIN_SLOTS, i = 21 + k.val) ∨
      (∃ k, k < MERKLE_SLOTS ∧ i = merkleSmallIdx k) := by
  by_cases h4 : i < 4
  · exact Or.inl h4
  · by_cases hm : (4 ≤ i ∧ i < 8) ∨ (146 ≤ i ∧ i < 183)
    · obtain ⟨hk, hidx⟩ := merkleSmallIdx_ofSmallIdx hm
      exact Or.inr (Or.inr (Or.inr ⟨_, hk, hidx.symm⟩))
    · by_cases h21 : i < 21
      · exact Or.inr (Or.inl ⟨⟨i - 8, by unfold STEP1_SLOTS; omega⟩, by simp only; omega⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨⟨i - 21, by unfold CHAIN_SLOTS; omega⟩, by simp only; omega⟩))

theorem valid_smallDigits {p : ParsedSig} (hp : Encodable p) :
    FracCodec.valid smallRadices (smallDigits p) = true := by
  rw [valid_iff_getD]
  refine ⟨by simp only [smallDigits, smallRadices, List.length_ofFn], fun i hi => ?_⟩
  have hi' : i < 183 := by simpa only [smallDigits, List.length_ofFn] using hi
  rw [smallDigits, smallRadices, getD_ofFn' _ hi', getD_ofFn' _ hi']
  dsimp only
  obtain ⟨hc, hs, hch, hmk⟩ := hp
  rcases small_cases hi' with h4 | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, hk, rfl⟩
  · unfold smallDigitAt smallRadixAt
    rw [dif_pos (by unfold D_LAYERS; omega), if_pos (by unfold D_LAYERS; omega)]
    exact hc ⟨i, by unfold D_LAYERS; omega⟩
  · have hk := k.isLt; unfold STEP1_SLOTS at hk
    rw [smallDigitAt_step1]; unfold smallRadixAt STEP1_HI
    rw [if_neg (by unfold D_LAYERS; omega), if_neg (by omega), if_pos (by omega)]
    exact hi_lt_of_inStep1 (hs k)
  · have hk := k.isLt; unfold CHAIN_SLOTS at hk
    rw [smallDigitAt_chain]; unfold smallRadixAt WIRE_HI
    rw [if_neg (by unfold D_LAYERS; omega), if_neg (by omega), if_neg (by omega)]
    exact hi_lt_of_inChain (hch k)
  · rw [smallDigitAt_merkle p hk, smallRadixAt_merkle hk]
    exact hi_lt_of_merkle hmk k hk

theorem smallOf_lt {p : ParsedSig} (hp : Encodable p) : smallOf p < 2 ^ 1182 :=
  lt_of_lt_of_le (FracCodec.encode_lt (valid_smallDigits hp)) smallRadices_prod_lt.le

/-! ### Bit layout, `encodeSig`, `decodeSig` -/

/-- Bit `i` of the canonical 2,874-byte signature (see the module header; bit `22991` is the zero pad bit). -/
def sigBit (p : ParsedSig) (i : Nat) : Bool :=
  if i < 1182 then (smallOf p).testBit i
  else if i < 2755 then
    let k := (i - 1182) / 121
    if hk : k < STEP1_SLOTS then (p.step1 ⟨k, hk⟩).getLsbD ((i - 1182) % 121) else false
  else if i < 2852 then p.r.getLsbD (i - 2755)
  else if i < 18102 then
    let k := (i - 2852) / 122
    if hk : k < CHAIN_SLOTS then (p.chains ⟨k, hk⟩).getLsbD ((i - 2852) % 122) else false
  else if i < 22991 then
    let k := merkleSlotOfOff (i - 18102)
    if hk : k < MERKLE_SLOTS then (p.merkle ⟨k, hk⟩).getLsbD (i - 18102 - merkleOff k) else false
  else false

def encodeSig (p : ParsedSig) : Bytes S_BYTES :=
  bitVecOfFn (8 * S_BYTES) (sigBit p)

/-- Decode a 2,874-byte signature; rejects pad bit `22991 = 1` and `SMALL ≥ ∏ radices`. Merkle slot `k` is
    `ofParts (sig[18102 + merkleOff k ..][merkleLoBits k bits]) ds[merkleSmallIdx k]`. -/
def decodeSig (sig : Bytes S_BYTES) : Option ParsedSig :=
  if sig.getLsbD 22991 then none
  else match FracCodec.decodeChecked smallRadices (sig.extractLsb' 0 1182).toNat with
  | none => none
  | some ds => some {
      r := sig.extractLsb' 2755 97
      ctrsHt := fun l => ds.getD l.val 0
      step1 := fun k => slotOfParts (sig.extractLsb' (1182 + 121 * k.val) 121) (ds.getD (8 + k.val) 0)
      chains := fun k => chainOfParts (sig.extractLsb' (2852 + 122 * k.val) 122) (ds.getD (21 + k.val) 0)
      merkle := fun k =>
        ofParts (sig.extractLsb' (18102 + merkleOff k.val) (merkleLoBits k.val)) (ds.getD (merkleSmallIdx k.val) 0) }

theorem getLsbD_encodeSig (p : ParsedSig) (i : Nat) (hi : i < 8 * S_BYTES) :
    (encodeSig p).getLsbD i = sigBit p i :=
  getLsbD_bitVecOfFn (8 * S_BYTES) (sigBit p) i hi

private theorem extract_small {p : ParsedSig} (hp : Encodable p) :
    ((encodeSig p).extractLsb' 0 1182).toNat = smallOf p := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [BitVec.testBit_toNat, BitVec.getLsbD_extractLsb']
  by_cases hj : j < 1182
  · rw [getLsbD_encodeSig _ _ (by unfold S_BYTES; omega)]
    simp [hj, sigBit]
  · simp only [hj, decide_false, Bool.false_and]
    exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le (smallOf_lt hp)
      (Nat.pow_le_pow_right (by decide) (by omega)))).symm

private theorem getD_smallDigits {p : ParsedSig} {i : Nat} (hi : i < 183) :
    (smallDigits p).getD i 0 = smallDigitAt p i := by
  rw [smallDigits, getD_ofFn' _ hi]

theorem sigBit_pad (p : ParsedSig) : sigBit p 22991 = false := by
  unfold sigBit; simp

/-- Bit `j < merkleLoBits k` of Merkle slot `k`'s wire value sits at `18102 + merkleOff k + j`. -/
theorem sigBit_merkle (p : ParsedSig) (k : Fin MERKLE_SLOTS) {j : Nat} (hj : j < merkleLoBits k.val) :
    sigBit p (18102 + merkleOff k.val + j) = (p.merkle k).getLsbD j := by
  have hend := merkleOff_end k.isLt
  have hslot : merkleSlotOfOff (18102 + merkleOff k.val + j - 18102) = k.val := by
    rw [show 18102 + merkleOff k.val + j - 18102 = merkleOff k.val + j by omega]
    exact merkleSlotOfOff_off k.isLt hj
  unfold sigBit
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  dsimp only
  simp only [hslot, k.isLt, ↓reduceDIte, show 18102 + merkleOff k.val + j - 18102 - merkleOff k.val = j by omega]

theorem decodeSig_encodeSig (p : ParsedSig) (hp : Encodable p) :
    decodeSig (encodeSig p) = some p := by
  unfold decodeSig
  rw [getLsbD_encodeSig _ _ (by unfold S_BYTES; omega), sigBit_pad, if_neg (by simp)]
  rw [extract_small hp, smallOf, FracCodec.decodeChecked_encode (valid_smallDigits hp)]
  dsimp only
  congr 1
  apply ParsedSig.ext'
  · -- `R`
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [BitVec.getLsbD_extractLsb', getLsbD_encodeSig _ _ (by unfold S_BYTES; omega)]
    simp [hj, sigBit, show ¬ (2755 + j < 1182) by omega, show ¬ (2755 + j < 2755) by omega,
      show 2755 + j < 2852 by omega]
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
    have he : (encodeSig p).extractLsb' (1182 + 121 * k.val) 121 = (p.step1 k).setWidth 121 := by
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      rw [BitVec.getLsbD_extractLsb', getLsbD_encodeSig _ _ (by unfold S_BYTES; omega),
        BitVec.getLsbD_setWidth]
      simp only [hj, decide_true, Bool.true_and]
      unfold sigBit
      rw [if_neg (by omega), if_pos (by omega)]
      dsimp only
      have hdiv : (1182 + 121 * k.val + j - 1182) / 121 = k.val := by omega
      have hmod : (1182 + 121 * k.val + j - 1182) % 121 = j := by omega
      simp only [hdiv, hmod, k.isLt, ↓reduceDIte]
    rw [he, getD_smallDigits (by omega), smallDigitAt_step1]
    exact ofParts_split _
  · -- chain slots
    funext k
    have hk := k.isLt
    unfold CHAIN_SLOTS at hk
    show chainOfParts _ _ = p.chains k
    have he : (encodeSig p).extractLsb' (2852 + 122 * k.val) 122 = (p.chains k).setWidth 122 := by
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      rw [BitVec.getLsbD_extractLsb', getLsbD_encodeSig _ _ (by unfold S_BYTES; omega),
        BitVec.getLsbD_setWidth]
      simp only [hj, decide_true, Bool.true_and]
      unfold sigBit
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      dsimp only
      have hdiv : (2852 + 122 * k.val + j - 2852) / 122 = k.val := by omega
      have hmod : (2852 + 122 * k.val + j - 2852) % 122 = j := by omega
      simp only [hdiv, hmod, k.isLt, ↓reduceDIte]
    rw [he, getD_smallDigits (by omega), smallDigitAt_chain]
    exact ofParts_split _
  · -- Merkle slots (`merkleLoBits k` raw bits at `18102 + merkleOff k`)
    funext k
    have hend := merkleOff_end k.isLt
    show ofParts _ _ = p.merkle k
    have he : (encodeSig p).extractLsb' (18102 + merkleOff k.val) (merkleLoBits k.val) =
        (p.merkle k).setWidth (merkleLoBits k.val) := by
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      rw [BitVec.getLsbD_extractLsb', getLsbD_encodeSig _ _ (by unfold S_BYTES; omega),
        BitVec.getLsbD_setWidth]
      simp only [hj, decide_true, Bool.true_and]
      exact sigBit_merkle p k hj
    rw [he, getD_smallDigits (merkleSmallIdx_lt k.isLt), smallDigitAt_merkle p k.isLt]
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
    ∃ ds, sig.getLsbD 22991 = false ∧
      FracCodec.decodeChecked smallRadices (sig.extractLsb' 0 1182).toNat = some ds ∧
      p.r = sig.extractLsb' 2755 97 ∧
      (∀ l, p.ctrsHt l = ds.getD l.val 0) ∧
      (∀ k, p.step1 k = slotOfParts (sig.extractLsb' (1182 + 121 * k.val) 121) (ds.getD (8 + k.val) 0)) ∧
      (∀ k, p.chains k = chainOfParts (sig.extractLsb' (2852 + 122 * k.val) 122) (ds.getD (21 + k.val) 0)) ∧
      (∀ k, p.merkle k = ofParts (sig.extractLsb' (18102 + merkleOff k.val) (merkleLoBits k.val))
        (ds.getD (merkleSmallIdx k.val) 0)) := by
  unfold decodeSig at h
  by_cases hpad : sig.getLsbD 22991 = true
  · rw [if_pos hpad] at h; exact absurd h (by simp)
  · rw [if_neg hpad] at h
    generalize hds : FracCodec.decodeChecked smallRadices (sig.extractLsb' 0 1182).toNat = dso at h
    cases dso with
    | none => simp at h
    | some ds =>
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨ds, by simpa using hpad, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- The decoded gate-carry slot `40`: `105` raw bits at `22886 = 18102 + 4784`, digit `182`. -/
theorem decodeSig_merkle_gc {sig : Bytes S_BYTES} {p : ParsedSig} (h : decodeSig sig = some p) :
    ∃ ds, FracCodec.decodeChecked smallRadices (sig.extractLsb' 0 1182).toNat = some ds ∧
      p.merkle ⟨GC_SLOT, by decide⟩ = ofParts (sig.extractLsb' 22886 105) (ds.getD 182 0) := by
  obtain ⟨ds, _, hds, _, _, _, _, hmk⟩ := decodeSig_fields h
  exact ⟨ds, hds, hmk ⟨GC_SLOT, by decide⟩⟩

/-- The decoded node carrying layer `l`'s digest carry: `107` raw bits, `SMALL` digit `4 + l`. -/
theorem decodeSig_merkle_carry {sig : Bytes S_BYTES} {p : ParsedSig} (h : decodeSig sig = some p)
    {l : Nat} (hl : l < 4) :
    ∃ ds, FracCodec.decodeChecked smallRadices (sig.extractLsb' 0 1182).toNat = some ds ∧
      p.merkle ⟨htCarrySlot l, htCarrySlot_lt l⟩ =
        ofParts (sig.extractLsb' (18102 + merkleOff (htCarrySlot l)) (merkleLoBits (htCarrySlot l)))
          (ds.getD (4 + l) 0) := by
  obtain ⟨ds, _, hds, _, _, _, _, hmk⟩ := decodeSig_fields h
  refine ⟨ds, hds, ?_⟩
  rw [hmk ⟨htCarrySlot l, htCarrySlot_lt l⟩]
  simp only [merkleSmallIdx_carry hl]

private theorem decoded_digits_lt {sig : Bytes S_BYTES} {ds : List Nat}
    (hds : FracCodec.decodeChecked smallRadices (sig.extractLsb' 0 1182).toNat = some ds) :
    FracCodec.encode smallRadices ds = (sig.extractLsb' 0 1182).toNat ∧ ds.length = 183 ∧
      (∀ i < 183, ds.getD i 0 < smallRadixAt i) := by
  obtain ⟨henc, hval⟩ := FracCodec.encode_of_decodeChecked hds
  obtain ⟨hlen, hlt⟩ := (valid_iff_getD _ _).mp hval
  have hlen183 : ds.length = 183 := by rw [hlen]; simp only [smallRadices, List.length_ofFn]
  refine ⟨henc, hlen183, fun i hi => ?_⟩
  rw [← smallRadices_getD hi]; exact hlt i (by omega)

private theorem step1_digit_lt {ds : List Nat} (hdlt : ∀ i < 183, ds.getD i 0 < smallRadixAt i)
    {k : Nat} (hk : k < STEP1_SLOTS) : ds.getD (8 + k) 0 < 150 := by
  unfold STEP1_SLOTS at hk
  have := hdlt (8 + k) (by omega)
  unfold smallRadixAt STEP1_HI at this
  rwa [if_neg (by unfold D_LAYERS; omega), if_neg (by omega), if_pos (by omega)] at this

private theorem chain_digit_lt {ds : List Nat} (hdlt : ∀ i < 183, ds.getD i 0 < smallRadixAt i)
    {k : Nat} (hk : k < CHAIN_SLOTS) : ds.getD (21 + k) 0 < 69 := by
  unfold CHAIN_SLOTS at hk
  have := hdlt (21 + k) (by omega)
  unfold smallRadixAt WIRE_HI at this
  rwa [if_neg (by unfold D_LAYERS; omega), if_neg (by omega), if_neg (by omega)] at this

private theorem merkle_digit_lt {ds : List Nat} (hdlt : ∀ i < 183, ds.getD i 0 < smallRadixAt i)
    {k : Nat} (hk : k < MERKLE_SLOTS) : ds.getD (merkleSmallIdx k) 0 < merkleHiRadix k := by
  have := hdlt _ (merkleSmallIdx_lt hk)
  rwa [smallRadixAt_merkle hk] at this

/-- Decoded signatures are canonical: re-encoding a decoded `ParsedSig` gives back the input bytes. -/
theorem encodeSig_of_decodeSig {sig : Bytes S_BYTES} {p : ParsedSig}
    (h : decodeSig sig = some p) : encodeSig p = sig := by
  obtain ⟨ds, hpad, hds, hr, hc, hs1, hch, hmk⟩ := decodeSig_fields h
  obtain ⟨henc, hlen183, hdlt⟩ := decoded_digits_lt hds
  have hdig : smallDigits p = ds := by
    apply list_ext_getD (by simp only [smallDigits, List.length_ofFn, hlen183])
    intro i hi
    have hi' : i < 183 := by simpa only [smallDigits, List.length_ofFn] using hi
    rw [getD_smallDigits hi']
    rcases small_cases hi' with h4 | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, hk, rfl⟩
    · unfold smallDigitAt; rw [dif_pos (by unfold D_LAYERS; omega), hc]
    · rw [smallDigitAt_step1, hs1]; exact ofParts_hi slot_fits _ (step1_digit_lt hdlt k.isLt)
    · rw [smallDigitAt_chain, hch]; exact ofParts_hi chain_fits _ (chain_digit_lt hdlt k.isLt)
    · rw [smallDigitAt_merkle p hk, hmk]; exact ofParts_hi (merkleLo_fits _) _ (merkle_digit_lt hdlt hk)
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_encodeSig _ _ hi]
  unfold S_BYTES at hi
  by_cases hpd : i = 22991
  · subst hpd; rw [sigBit_pad, hpad]
  unfold sigBit
  by_cases h1 : i < 1182
  · rw [if_pos h1, smallOf, hdig, henc, BitVec.testBit_toNat, BitVec.getLsbD_extractLsb']
    simp [h1]
  · rw [if_neg h1]
    by_cases h2 : i < 2755
    · rw [if_pos h2]
      have hk : (i - 1182) / 121 < STEP1_SLOTS := by unfold STEP1_SLOTS; omega
      simp only [dif_pos hk, hs1]
      rw [ofParts_getLsbD slot_fits _ (step1_digit_lt hdlt hk) (Nat.mod_lt _ (by decide)),
        BitVec.getLsbD_extractLsb']
      simp only [show (i - 1182) % 121 < 121 from Nat.mod_lt _ (by decide), decide_true, Bool.true_and]
      exact congrArg sig.getLsbD (by first | omega | (simp only [Fin.val_mk]; omega))
    · rw [if_neg h2]
      by_cases h3 : i < 2852
      · rw [if_pos h3, hr, BitVec.getLsbD_extractLsb']
        simp only [show i - 2755 < 97 by omega, decide_true, Bool.true_and]
        exact congrArg sig.getLsbD (by omega)
      · rw [if_neg h3]
        by_cases h4 : i < 18102
        · rw [if_pos h4]
          have hk : (i - 2852) / 122 < CHAIN_SLOTS := by unfold CHAIN_SLOTS; omega
          simp only [dif_pos hk, hch]
          rw [ofParts_getLsbD chain_fits _ (chain_digit_lt hdlt hk) (Nat.mod_lt _ (by decide)),
            BitVec.getLsbD_extractLsb']
          simp only [show (i - 2852) % 122 < 122 from Nat.mod_lt _ (by decide), decide_true, Bool.true_and]
          exact congrArg sig.getLsbD (by first | omega | (simp only [Fin.val_mk]; omega))
        · rw [if_neg h4, if_pos (show i < 22991 by omega)]
          obtain ⟨hk, hlo, hhi⟩ := merkleSlotOfOff_spec (show i - 18102 < 4889 by omega)
          have hjlt : i - 18102 - merkleOff (merkleSlotOfOff (i - 18102)) <
              merkleLoBits (merkleSlotOfOff (i - 18102)) := by omega
          simp only [dif_pos hk, hmk]
          rw [ofParts_getLsbD (merkleLo_fits _) _ (merkle_digit_lt hdlt hk) hjlt, BitVec.getLsbD_extractLsb']
          simp only [hjlt, decide_true, Bool.true_and]
          exact congrArg sig.getLsbD (by omega)

theorem decodeSig_inj {s1 s2 : Bytes S_BYTES} {p : ParsedSig}
    (h1 : decodeSig s1 = some p) (h2 : decodeSig s2 = some p) : s1 = s2 := by
  rw [← encodeSig_of_decodeSig h1, encodeSig_of_decodeSig h2]

theorem decodeSig_encodable {sig : Bytes S_BYTES} {p : ParsedSig}
    (h : decodeSig sig = some p) : Encodable p := by
  obtain ⟨ds, _, hds, _, hc, hs1, hch, hmk⟩ := decodeSig_fields h
  obtain ⟨_, _, hdlt⟩ := decoded_digits_lt hds
  refine ⟨fun l => ?_,
    fun k => (hs1 k) ▸ inStep1_slotOfParts _ (step1_digit_lt hdlt k.isLt),
    fun k => (hch k) ▸ inChain_chainOfParts _ (chain_digit_lt hdlt k.isLt),
    fun k => (hmk k) ▸ inMerkleSlot_ofParts _ (merkle_digit_lt hdlt k.isLt)⟩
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
  calc x.toNat < 138 * 2 ^ 120 := hx
    _ = 2 ^ 16 * (69 * 2 ^ 105) := by norm_num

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

theorem gcSplice_toNat {w : Node} {c : Nat} (hw : InGC w) (hc : c < 2 ^ 16) :
    (gcSplice w c).toNat = 2 ^ 16 * w.toNat + c := by
  unfold gcSplice GC_BITS
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt, Nat.mul_comm]
  unfold InGC WIRE_HI MERKLE_GC_LO at hw
  calc w.toNat * 2 ^ 16 + c < w.toNat * 2 ^ 16 + 2 ^ 16 := by omega
    _ = (w.toNat + 1) * 2 ^ 16 := by ring
    _ ≤ (69 * 2 ^ 105) * 2 ^ 16 := Nat.mul_le_mul_right _ hw
    _ < 2 ^ 129 := by norm_num

theorem gcLow_gcSplice {w : Node} {c : Nat} (hw : InGC w) (hc : c < 2 ^ 16) : gcLow (gcSplice w c) = c := by
  unfold gcLow GC_BITS
  rw [gcSplice_toNat hw hc, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]

theorem gcStrip_gcSplice {w : Node} {c : Nat} (hw : InGC w) (hc : c < 2 ^ 16) : gcStrip (gcSplice w c) = w := by
  apply BitVec.eq_of_toNat_eq
  rw [gcStrip_toNat, gcSplice_toNat hw hc, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hc, Nat.add_zero]

theorem inGC_of_encodable {p : ParsedSig} (hp : Encodable p) : InGC (p.merkle ⟨GC_SLOT, by decide⟩) :=
  inMerkleSlot_gc.mp (hp.2.2.2 ⟨GC_SLOT, by decide⟩)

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

/-- The verifier's spliced view is in range: `Encodable p` and `c < 2^16` give `EncodableFull (gcSpliceSig p c)`. -/
theorem encodableFull_gcSpliceSig {p : ParsedSig} {c : Nat} (hp : Encodable p) (hc : c < 2 ^ 16) :
    EncodableFull (gcSpliceSig p c) := by
  obtain ⟨hctr, hs1, hch, hmk⟩ := hp
  refine ⟨hctr, hs1, hch, fun k => ?_⟩
  have hmkk := hmk k
  simp only [gcSpliceSig]
  by_cases hk : k.val = GC_SLOT
  · rw [if_pos hk]
    rw [hk] at hmkk
    replace hmkk : InGC (p.merkle k) := inMerkleSlot_gc.mp hmkk
    unfold InMerkle MERKLE_RADIX
    rw [gcSplice_toNat hmkk hc]
    unfold InGC WIRE_HI MERKLE_GC_LO at hmkk
    calc 2 ^ 16 * (p.merkle k).toNat + c < 2 ^ 16 * (p.merkle k).toNat + 2 ^ 16 := by omega
      _ = 2 ^ 16 * ((p.merkle k).toNat + 1) := by ring
      _ ≤ 2 ^ 16 * (69 * 2 ^ 105) := Nat.mul_le_mul_left _ hmkk
      _ = 138 * 2 ^ 120 := by norm_num
  · rw [if_neg hk]; exact inMerkle_of_inMerkleSlot hmkk

/-! #### Field-by-field strip / splice -/

@[simp] theorem gcStripSig_r (p : ParsedSig) : (gcStripSig p).r = p.r := rfl
@[simp] theorem gcStripSig_ctrsHt (p : ParsedSig) : (gcStripSig p).ctrsHt = p.ctrsHt := rfl
@[simp] theorem gcStripSig_step1 (p : ParsedSig) : (gcStripSig p).step1 = p.step1 := rfl
@[simp] theorem gcStripSig_chains (p : ParsedSig) : (gcStripSig p).chains = p.chains := rfl

theorem gcStripSig_merkle_gc (p : ParsedSig) :
    (gcStripSig p).merkle ⟨GC_SLOT, by decide⟩ = gcStrip (p.merkle ⟨GC_SLOT, by decide⟩) := by
  simp [gcStripSig]

theorem gcStripSig_merkle_ne (p : ParsedSig) {k : Fin MERKLE_SLOTS} (hk : k.val ≠ GC_SLOT) :
    (gcStripSig p).merkle k = p.merkle k := by
  simp [gcStripSig, hk]

@[simp] theorem gcSpliceSig_r (p : ParsedSig) (c : Nat) : (gcSpliceSig p c).r = p.r := rfl
@[simp] theorem gcSpliceSig_ctrsHt (p : ParsedSig) (c : Nat) : (gcSpliceSig p c).ctrsHt = p.ctrsHt := rfl
@[simp] theorem gcSpliceSig_step1 (p : ParsedSig) (c : Nat) : (gcSpliceSig p c).step1 = p.step1 := rfl
@[simp] theorem gcSpliceSig_chains (p : ParsedSig) (c : Nat) : (gcSpliceSig p c).chains = p.chains := rfl

theorem gcSpliceSig_merkle_gc (p : ParsedSig) (c : Nat) :
    (gcSpliceSig p c).merkle ⟨GC_SLOT, by decide⟩ = gcSplice (p.merkle ⟨GC_SLOT, by decide⟩) c := by
  simp [gcSpliceSig]

theorem gcSpliceSig_merkle_ne (p : ParsedSig) (c : Nat) {k : Fin MERKLE_SLOTS} (hk : k.val ≠ GC_SLOT) :
    (gcSpliceSig p c).merkle k = p.merkle k := by
  simp [gcSpliceSig, hk]

/-- The raw (low `105`-bit) part of the stripped slot-`40` value: node bits `16 .. 120`. -/
theorem gcStrip_toNat_lo (x : Node) : (gcStrip x).toNat % 2 ^ MERKLE_GC_LO = x.toNat / 2 ^ 16 % 2 ^ 105 := by
  rw [gcStrip_toNat]; unfold MERKLE_GC_LO; rfl

/-- The high part of the stripped slot-`40` value (its `SMALL` digit) is the unstripped node's `x >> 121`. -/
theorem gcStrip_toNat_hi (x : Node) : (gcStrip x).toNat / 2 ^ MERKLE_GC_LO = x.toNat / 2 ^ 121 := by
  rw [gcStrip_toNat, Nat.div_div_eq_div_mul, ← pow_add]; unfold MERKLE_GC_LO; rfl

/-! ### `U-T` digest carry on `ParsedSig`: strip the four carry slots / set one carried node -/

/-- Strip the four HT-carry slots (`htCarrySlot l`, `l < 4`) of the signer's full view. -/
def htCarryStripSig (p : ParsedSig) : ParsedSig :=
  { p with merkle := fun k => match merkleCarryLayer k.val with
      | some l => htCarryStrip l (p.merkle k)
      | none => p.merkle k }

/-- Verifier: put the reconstructed node carrying layer `l`'s digest carry back into its slot. -/
def htCarrySetSlot (p : ParsedSig) (l : Nat) (x : Node) : ParsedSig :=
  { p with merkle := fun k => if k.val = htCarrySlot l then x else p.merkle k }

/-- The signer's layer-`l` carry target: the carry of its (full) slot-`htCarrySlot l` node. -/
def htCarryTargetOf (p : ParsedSig) (l : Nat) : Nat := htCarryOf l (p.merkle ⟨htCarrySlot l, htCarrySlot_lt l⟩)

@[simp] theorem htCarryStripSig_r (p : ParsedSig) : (htCarryStripSig p).r = p.r := rfl
@[simp] theorem htCarryStripSig_ctrsHt (p : ParsedSig) : (htCarryStripSig p).ctrsHt = p.ctrsHt := rfl
@[simp] theorem htCarryStripSig_step1 (p : ParsedSig) : (htCarryStripSig p).step1 = p.step1 := rfl
@[simp] theorem htCarryStripSig_chains (p : ParsedSig) : (htCarryStripSig p).chains = p.chains := rfl

theorem htCarryStripSig_merkle_carry (p : ParsedSig) {l : Nat} (hl : l < 4) :
    (htCarryStripSig p).merkle ⟨htCarrySlot l, htCarrySlot_lt l⟩ =
      htCarryStrip l (p.merkle ⟨htCarrySlot l, htCarrySlot_lt l⟩) := by
  simp only [htCarryStripSig, merkleCarryLayer_htCarrySlot hl]

theorem htCarryStripSig_merkle_none (p : ParsedSig) {k : Fin MERKLE_SLOTS} (hk : merkleCarryLayer k.val = none) :
    (htCarryStripSig p).merkle k = p.merkle k := by
  simp only [htCarryStripSig, hk]

@[simp] theorem htCarrySetSlot_r (p : ParsedSig) (l : Nat) (x : Node) : (htCarrySetSlot p l x).r = p.r := rfl
@[simp] theorem htCarrySetSlot_ctrsHt (p : ParsedSig) (l : Nat) (x : Node) :
    (htCarrySetSlot p l x).ctrsHt = p.ctrsHt := rfl
@[simp] theorem htCarrySetSlot_step1 (p : ParsedSig) (l : Nat) (x : Node) :
    (htCarrySetSlot p l x).step1 = p.step1 := rfl
@[simp] theorem htCarrySetSlot_chains (p : ParsedSig) (l : Nat) (x : Node) :
    (htCarrySetSlot p l x).chains = p.chains := rfl

theorem htCarrySetSlot_merkle_self (p : ParsedSig) (l : Nat) (x : Node) :
    (htCarrySetSlot p l x).merkle ⟨htCarrySlot l, htCarrySlot_lt l⟩ = x := by
  simp [htCarrySetSlot]

theorem htCarrySetSlot_merkle_ne (p : ParsedSig) (l : Nat) (x : Node) {k : Fin MERKLE_SLOTS}
    (hk : k.val ≠ htCarrySlot l) : (htCarrySetSlot p l x).merkle k = p.merkle k := by
  simp [htCarrySetSlot, hk]

/-- The gate-carry slot is not an HT-carry slot. -/
theorem merkleCarryLayer_gc : merkleCarryLayer GC_SLOT = none := by decide

theorem htCarryStripSig_merkle_gc (p : ParsedSig) :
    (htCarryStripSig p).merkle ⟨GC_SLOT, by decide⟩ = p.merkle ⟨GC_SLOT, by decide⟩ :=
  htCarryStripSig_merkle_none p merkleCarryLayer_gc

/-- The signer's wire view `gcStripSig (htCarryStripSig P)` of a full view `P` is encodable. -/
theorem encodable_gcStripSig_htCarryStripSig {p : ParsedSig} (hp : EncodableFull p) :
    Encodable (gcStripSig (htCarryStripSig p)) := by
  obtain ⟨hc, hs, hch, hm⟩ := hp
  refine ⟨hc, hs, hch, fun k => ?_⟩
  by_cases hg : k.val = GC_SLOT
  · have hk : k = ⟨GC_SLOT, by decide⟩ := Fin.ext hg
    subst hk
    rw [gcStripSig_merkle_gc, htCarryStripSig_merkle_gc]
    exact inMerkleSlot_gc.mpr (inGC_gcStrip (hm _))
  · rw [gcStripSig_merkle_ne _ hg]
    rcases hmc : merkleCarryLayer k.val with _ | l
    · rw [htCarryStripSig_merkle_none _ hmc]; exact (inMerkleSlot_plain hmc hg).mpr (hm k)
    · obtain ⟨hl, hslot⟩ := merkleCarryLayer_some hmc
      have hk : k = ⟨htCarrySlot l, htCarrySlot_lt l⟩ := Fin.ext hslot.symm
      subst hk
      rw [htCarryStripSig_merkle_carry _ hl]
      exact (inMerkleSlot_carry hl).mpr (inCarried_htCarryStrip l (hm _))

/-- The wire value of the carry slot of layer `l` in an encodable signature is `InCarried l`. -/
theorem inCarried_of_encodable {p : ParsedSig} (hp : Encodable p) {l : Nat} (hl : l < 4) :
    InCarried l (p.merkle ⟨htCarrySlot l, htCarrySlot_lt l⟩) :=
  (inMerkleSlot_carry hl).mp (hp.2.2.2 ⟨htCarrySlot l, htCarrySlot_lt l⟩)

/-- Signer -> verifier round trip of one carried slot: the verifier's reconstruction from the wire view and the
    signer's carry target is the signer's node. -/
theorem htCarryReconstruct_stripSig {p : ParsedSig} (hp : EncodableFull p) {l : Nat} (hl : l < 4) :
    htCarryReconstruct l ((gcStripSig (htCarryStripSig p)).merkle ⟨htCarrySlot l, htCarrySlot_lt l⟩)
      (htCarryTargetOf p l) = some (p.merkle ⟨htCarrySlot l, htCarrySlot_lt l⟩) := by
  rw [gcStripSig_merkle_ne _ (htCarrySlot_ne_gc l), htCarryStripSig_merkle_carry _ hl]
  exact htCarryReconstruct_strip l (hp.2.2.2 _)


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
