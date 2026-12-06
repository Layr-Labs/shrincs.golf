import ShrincsGolfCandidate.Bgs4.Params
import ShrincsGolfCandidate.Bgs4.Codebook
import ShrincsGolfCandidate.Bgs4.GateCarry
import ShrincsGolfCandidate.Bgs4.Security.WaveD.FracCodec

/-!
# `S = 2,890 B` split FRAC + B1 Digest Carry + gate carry signature codec

Canonical bit-exact layout (`23,120` bits, little-endian bit order, `0` pad bits):
- `[0, 1184)`: `SMALL` (`37 × 32` exact), mixed radix LSB-first (`184` digits):
  `ctr_ht0..3` (`htMaxCtr`), then `4` carried `auth[l][0]` `sq` digits (`[46, 46, 65, 65]`),
  then `12` base-`141` step-1 `hi` digits, then `164` base-`67` `hi` digits (`128` chains + `36` non-carried Merkle).
  The decoder rejects `SMALL ≥ ∏ radices` (`∏` has bit length `1,184`).
- `[1184, 2636)`: `12 × 121`-bit slot `lo`; `[2636, 2730)`: raw 94-bit `R`;
  `[2730, 18346)`: `128 × 122`-bit chain `lo`; `[18346, 23120)`: `40` Merkle `lo` in ascending slot order
  (`109b` at `k = 3, 12`, `108b` at `k = 21, 31`, `105b` at the gate-carry slot `k = 39`, `121b` elsewhere).
  Slot `39` holds `auth[3][8] >> 16`; the verifier splices the `H_msg` gate bits back (`gcSpliceSig`).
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

/-- Wire-view range for carried `auth[l][0]` (`lo + sq · 2^rawBits`, `sq < htCarrySqRadix l`). -/
def InCarried (l : Nat) (x : Node) : Prop :=
  x.toNat < htCarrySqRadix l * 2 ^ htCarryRawBits l

/-- Wire-view range of the gate-carry slot `39` (`auth[3][8] >> 16 < 67 · 2^105`). -/
def InGC (x : Node) : Prop := x.toNat < WIRE_HI * 2 ^ MERKLE_GC_LO

/-- Per-slot range for `p.merkle k`: `InCarried l` for the 4 carried slots `3, 12, 21, 31`, `InGC` for the
    gate-carry slot `39`, `InMerkle` elsewhere. -/
def InMerkleSlot (k : Nat) (x : Node) : Prop :=
  match merkleCarryLayer k with
  | some l => InCarried l x
  | none => if k = GC_SLOT then InGC x else InMerkle x

/-- Full-node range (the signer's view before the gate-carry strip): `InMerkle` at slot `39`. -/
def InMerkleSlotFull (k : Nat) (x : Node) : Prop :=
  match merkleCarryLayer k with
  | some l => InCarried l x
  | none => InMerkle x

/-- A `ParsedSig` is encodable iff every counter is below its wire radix and every wire slot is in range. -/
def Encodable (p : ParsedSig) : Prop :=
  (∀ l : Fin D_LAYERS, p.ctrsHt l < htWireRadix l.val) ∧ (∀ k, InStep1 (p.step1 k)) ∧
    (∀ k, InChain (p.chains k)) ∧ (∀ k, InMerkleSlot k.val (p.merkle k))

/-- The signer's full view: as `Encodable`, with a full Merkle node at the gate-carry slot. -/
def EncodableFull (p : ParsedSig) : Prop :=
  (∀ l : Fin D_LAYERS, p.ctrsHt l < htWireRadix l.val) ∧ (∀ k, InStep1 (p.step1 k)) ∧
    (∀ k, InChain (p.chains k)) ∧ (∀ k, InMerkleSlotFull k.val (p.merkle k))

/-! ### FRAC node parts & B1 Digest Carry split/reconstruct -/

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
theorem carried_fits (l : Nat) : htCarrySqRadix l * 2 ^ htCarryRawBits l ≤ 2 ^ 129 := by
  match l with | 0 | 1 | 2 => decide | _ + 3 => simp [htCarrySqRadix, htCarryRawBits]

theorem inStep1_slotOfParts (lo : BitVec 121) {hi : Nat} (h : hi < 141) : InStep1 (slotOfParts lo hi) :=
  ofParts_lt slot_fits lo h

theorem inChain_chainOfParts (lo : BitVec 122) {hi : Nat} (h : hi < 67) : InChain (chainOfParts lo hi) :=
  ofParts_lt chain_fits lo h

theorem inMerkle_merkleOfParts (lo : BitVec 121) {hi : Nat} (h : hi < 67) : InMerkle (merkleOfParts lo hi) :=
  ofParts_lt merkle_fits lo h

theorem inCarried_ofParts (l : Nat) (lo : BitVec (htCarryRawBits l)) {sq : Nat} (h : sq < htCarrySqRadix l) :
    InCarried l (ofParts lo sq) :=
  ofParts_lt (carried_fits l) lo h

theorem hi_lt_of_inStep1 {x : Node} (h : InStep1 x) : x.toNat / 2 ^ 121 < 141 :=
  (Nat.div_lt_iff_lt_mul (by positivity)).mpr h

theorem hi_lt_of_inChain {x : Node} (h : InChain x) : x.toNat / 2 ^ 122 < 67 :=
  (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by unfold InChain CHAIN_RADIX at h; omega)

theorem hi_lt_of_inMerkle {x : Node} (h : InMerkle x) : x.toNat / 2 ^ 121 < 67 :=
  (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by unfold InMerkle MERKLE_RADIX at h; omega)

theorem hi_lt_of_inCarried {l : Nat} {x : Node} (h : InCarried l x) :
    x.toNat / 2 ^ htCarryRawBits l < htCarrySqRadix l :=
  (Nat.div_lt_iff_lt_mul (by positivity)).mpr h

/-- Carry value extracted from `auth[l][0]` (`< htCarryT l`). -/
def auth0Carry (l : Nat) (x : Node) : Nat :=
  (x.toNat / 2 ^ htCarryRawBits l) % htCarryT l

/-- `SMALL` quotient digit `sq` extracted from `auth[l][0]` (`< htCarrySqRadix l` when `InMerkle x`). -/
def auth0Sq (l : Nat) (x : Node) : Nat :=
  (x.toNat / 2 ^ htCarryRawBits l) / htCarryT l

/-- Wire-view stripped `auth[l][0]` storing `(lo, sq)` as `lo + sq · 2^rawBits`. -/
def auth0Strip (l : Nat) (x : Node) : Node :=
  ofParts (x.setWidth (htCarryRawBits l)) (auth0Sq l x)

/-- Verify-side reconstruction of `auth[l][0]` from wire node `w` and `H_wots` carry `carry`. -/
def auth0Reconstruct (l : Nat) (w : Node) (carry : Nat) : Option Node :=
  let rb := htCarryRawBits l
  let lo := w.toNat % 2 ^ rb
  let sq := w.toNat / 2 ^ rb
  let q := carry + htCarryT l * sq
  if q < htCarryMaxQ l then some (BitVec.ofNat 129 (lo + q * 2 ^ rb)) else none

theorem auth0Carry_lt (l : Nat) (x : Node) : auth0Carry l x < htCarryT l :=
  Nat.mod_lt _ (htCarryT_pos l)

theorem auth0Sq_lt {l : Nat} {x : Node} (hx : InMerkle x) : auth0Sq l x < htCarrySqRadix l := by
  unfold auth0Sq
  rw [Nat.div_lt_iff_lt_mul (htCarryT_pos l)]
  have hq : x.toNat / 2 ^ htCarryRawBits l < htCarryMaxQ l := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), htCarryMaxQ_mul]
    exact hx
  have hle := htCarryMaxQ_le_prod l
  rw [Nat.mul_comm] at hle
  exact lt_of_lt_of_le hq hle

theorem inCarried_auth0Strip {l : Nat} {x : Node} (hx : InMerkle x) : InCarried l (auth0Strip l x) :=
  inCarried_ofParts l _ (auth0Sq_lt hx)

theorem auth0Reconstruct_strip {l : Nat} {x : Node} (hx : InMerkle x) :
    auth0Reconstruct l (auth0Strip l x) (auth0Carry l x) = some x := by
  unfold auth0Reconstruct auth0Strip
  dsimp only
  have hsq : auth0Sq l x < htCarrySqRadix l := auth0Sq_lt hx
  have hto := ofParts_toNat (carried_fits l) (x.setWidth (htCarryRawBits l)) hsq
  have hlo : (ofParts (x.setWidth (htCarryRawBits l)) (auth0Sq l x)).toNat % 2 ^ htCarryRawBits l =
      x.toNat % 2 ^ htCarryRawBits l := by
    rw [hto, Nat.add_mul_mod_self_right, BitVec.toNat_setWidth, Nat.mod_mod]
  have hdiv : (ofParts (x.setWidth (htCarryRawBits l)) (auth0Sq l x)).toNat / 2 ^ htCarryRawBits l =
      auth0Sq l x := ofParts_hi (carried_fits l) _ hsq
  have hq_eq : auth0Carry l x + htCarryT l * auth0Sq l x = x.toNat / 2 ^ htCarryRawBits l := by
    unfold auth0Carry auth0Sq; exact Nat.mod_add_div _ _
  have hq_lt : x.toNat / 2 ^ htCarryRawBits l < htCarryMaxQ l := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), htCarryMaxQ_mul]; exact hx
  rw [hlo, hdiv, hq_eq, if_pos hq_lt]
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_add_div', Nat.mod_eq_of_lt x.isLt]

theorem auth0Reconstruct_spec {l : Nat} {w x : Node} {carry : Nat}
    (_hw : InCarried l w) (hc : carry < htCarryT l) (h : auth0Reconstruct l w carry = some x) :
    InMerkle x ∧ auth0Strip l x = w ∧ auth0Carry l x = carry := by
  unfold auth0Reconstruct at h; dsimp only at h
  split_ifs at h with hq
  injection h with hx; subst hx
  have hrb : 0 < 2 ^ htCarryRawBits l := by positivity
  have hlo_lt : w.toNat % 2 ^ htCarryRawBits l < 2 ^ htCarryRawBits l := Nat.mod_lt _ hrb
  have hbound : w.toNat % 2 ^ htCarryRawBits l + (carry + htCarryT l * (w.toNat / 2 ^ htCarryRawBits l)) *
      2 ^ htCarryRawBits l < MERKLE_RADIX := by
    rw [← htCarryMaxQ_mul l]
    have : (carry + htCarryT l * (w.toNat / 2 ^ htCarryRawBits l)) * 2 ^ htCarryRawBits l +
        2 ^ htCarryRawBits l ≤ htCarryMaxQ l * 2 ^ htCarryRawBits l := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hq
    omega
  have hmerkle_lt : MERKLE_RADIX ≤ 2 ^ 129 := by unfold MERKLE_RADIX; norm_num
  have hx_nat : (BitVec.ofNat 129 (w.toNat % 2 ^ htCarryRawBits l +
      (carry + htCarryT l * (w.toNat / 2 ^ htCarryRawBits l)) * 2 ^ htCarryRawBits l)).toNat =
      w.toNat % 2 ^ htCarryRawBits l + (carry + htCarryT l * (w.toNat / 2 ^ htCarryRawBits l)) *
      2 ^ htCarryRawBits l := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_lt_of_le hbound hmerkle_lt)]
  have hdiv : (BitVec.ofNat 129 (w.toNat % 2 ^ htCarryRawBits l +
      (carry + htCarryT l * (w.toNat / 2 ^ htCarryRawBits l)) * 2 ^ htCarryRawBits l)).toNat /
      2 ^ htCarryRawBits l = carry + htCarryT l * (w.toNat / 2 ^ htCarryRawBits l) := by
    rw [hx_nat, Nat.add_mul_div_right _ _ hrb, Nat.div_eq_of_lt hlo_lt, Nat.zero_add]
  have hmod : (BitVec.ofNat 129 (w.toNat % 2 ^ htCarryRawBits l +
      (carry + htCarryT l * (w.toNat / 2 ^ htCarryRawBits l)) * 2 ^ htCarryRawBits l)).toNat %
      2 ^ htCarryRawBits l = w.toNat % 2 ^ htCarryRawBits l := by
    rw [hx_nat, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlo_lt]
  refine ⟨?_, ?_, ?_⟩
  · unfold InMerkle; rw [hx_nat]; exact hbound
  · unfold auth0Strip auth0Sq
    rw [hdiv, Nat.add_mul_div_left _ _ (htCarryT_pos l), Nat.div_eq_of_lt hc, Nat.zero_add]
    have hsw : (BitVec.ofNat 129 (w.toNat % 2 ^ htCarryRawBits l +
        (carry + htCarryT l * (w.toNat / 2 ^ htCarryRawBits l)) * 2 ^ htCarryRawBits l)).setWidth
        (htCarryRawBits l) = w.setWidth (htCarryRawBits l) := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hmod]
    rw [hsw]; exact ofParts_split w
  · unfold auth0Carry
    rw [hdiv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]

/-- Strip the head `auth[l][0]` of a layer-`l` auth list for wire storage. -/
def htAuthStrip (l : Nat) : List Node → List Node
  | [] => []
  | a0 :: rest => auth0Strip l a0 :: rest

/-! ### `SMALL` mixed-radix digits & Merkle slot indexing -/

/-- Index in `SMALL` (`0..183`) of Merkle slot `k < 40`: carried slots `3,12,21,31` go to `4..7`,
    the remaining `36` non-carried slots go in order to `148..183`. -/
def merkleSmallIdx (k : Nat) : Nat :=
  if k = 3 then 4
  else if k = 12 then 5
  else if k = 21 then 6
  else if k = 31 then 7
  else if k < 3 then 148 + k
  else if k < 12 then 148 + k - 1
  else if k < 21 then 148 + k - 2
  else if k < 31 then 148 + k - 3
  else 148 + k - 4

/-- Non-carried Merkle slot (`0..39`, avoiding `3, 12, 21, 31`) for `j < 36`. -/
def nonCarriedMerkleSlot (j : Nat) : Nat :=
  if j < 3 then j
  else if j < 11 then j + 1
  else if j < 19 then j + 2
  else if j < 28 then j + 3
  else j + 4

/-- Radix of `SMALL` digit `i` (`184` digits: `4` counters, `4` carried `sq`, `12` base-`141`, `164` base-`67`). -/
def smallRadixAt (i : Nat) : Nat :=
  if i < D_LAYERS then htWireRadix i
  else if i < 8 then htCarrySqRadix (i - 4)
  else if i < 20 then STEP1_HI
  else WIRE_HI

def smallRadices : List Nat := List.ofFn fun i : Fin 184 => smallRadixAt i.val

/-- `SMALL` digit `i` of `p`: counters, `4` carried `sq`, `12` step-1 `hi`, `128` chain `hi`, `36` non-carried Merkle `hi`. -/
def smallDigitAt (p : ParsedSig) (i : Nat) : Nat :=
  if h : i < D_LAYERS then p.ctrsHt ⟨i, h⟩
  else if hsq : i < 8 then
    let l := i - 4
    let k := htAuthBase l
    if hk : k < MERKLE_SLOTS then (p.merkle ⟨k, hk⟩).toNat / 2 ^ htCarryRawBits l else 0
  else if h1 : i < 20 then (p.step1 ⟨i - 8, by unfold STEP1_SLOTS; omega⟩).toNat / 2 ^ 121
  else if h2 : i < 148 then (p.chains ⟨i - 20, by unfold CHAIN_SLOTS; omega⟩).toNat / 2 ^ 122
  else if h3 : i < 184 then
    let k := nonCarriedMerkleSlot (i - 148)
    if hk : k < MERKLE_SLOTS then (p.merkle ⟨k, hk⟩).toNat / 2 ^ merkleRawBits k else 0
  else 0

def smallDigits (p : ParsedSig) : List Nat := List.ofFn fun i : Fin 184 => smallDigitAt p i.val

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

theorem smallRadices_prod_lt : smallRadices.prod < 2 ^ 1184 := by decide +kernel

theorem smallRadices_pos : ∀ r ∈ smallRadices, 0 < r := by
  intro r hr
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
  simp only [smallRadices, List.getElem_ofFn]
  unfold smallRadixAt; split_ifs
  · exact htWireRadix_pos _
  · exact htCarrySqRadix_pos _
  · decide
  · decide

private theorem htAuthBase_carry (l : Nat) (hl : l < 4) :
    htAuthBase l < MERKLE_SLOTS ∧ merkleCarryLayer (htAuthBase l) = some l := by
  have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> decide

private theorem nonCarried_spec (j : Nat) (hj : j < 36) :
    nonCarriedMerkleSlot j < MERKLE_SLOTS ∧ merkleCarryLayer (nonCarriedMerkleSlot j) = none := by
  have hall : (List.range 36).all (fun n =>
      decide (nonCarriedMerkleSlot n < MERKLE_SLOTS ∧ merkleCarryLayer (nonCarriedMerkleSlot n) = none)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hall j (List.mem_range.mpr hj))

set_option maxRecDepth 2000 in
theorem valid_smallDigits {p : ParsedSig} (hp : Encodable p) :
    FracCodec.valid smallRadices (smallDigits p) = true := by
  rw [valid_iff_getD]
  refine ⟨by simp only [smallDigits, smallRadices, List.length_ofFn], fun i hi => ?_⟩
  have hi' : i < 184 := by simpa only [smallDigits, List.length_ofFn] using hi
  rw [smallDigits, smallRadices, getD_ofFn' _ hi', getD_ofFn' _ hi']
  dsimp only
  unfold smallDigitAt smallRadixAt
  obtain ⟨hc, hs, hch, hmk⟩ := hp
  by_cases h4 : i < D_LAYERS
  · rw [dif_pos h4, if_pos h4]; exact hc ⟨i, h4⟩
  · rw [dif_neg h4, if_neg h4]
    unfold D_LAYERS at h4
    by_cases h8 : i < 8
    · rw [dif_pos h8, if_pos h8]
      obtain ⟨hk, hcl⟩ := htAuthBase_carry (i - 4) (by omega)
      rw [dif_pos hk]
      have hmi := hmk ⟨htAuthBase (i - 4), hk⟩
      unfold InMerkleSlot at hmi; rw [hcl] at hmi
      exact hi_lt_of_inCarried hmi
    · rw [dif_neg h8, if_neg h8]
      unfold STEP1_HI WIRE_HI
      by_cases h20 : i < 20
      · rw [dif_pos h20, if_pos h20]; exact hi_lt_of_inStep1 (hs _)
      · rw [dif_neg h20, if_neg h20]
        by_cases h148 : i < 148
        · rw [dif_pos h148]; exact hi_lt_of_inChain (hch _)
        · rw [dif_neg h148, dif_pos hi']
          obtain ⟨hk, hcl⟩ := nonCarried_spec (i - 148) (by omega)
          dsimp only
          rw [dif_pos hk]
          have h1 := hmk ⟨nonCarriedMerkleSlot (i - 148), hk⟩
          have aux : ∀ {k : Nat} {x : Node}, InMerkleSlot k x → merkleCarryLayer k = none →
              x.toNat / 2 ^ merkleRawBits k < 67 := by
            intro k x hx hnone
            unfold InMerkleSlot at hx; unfold merkleRawBits; rw [hnone] at hx ⊢
            dsimp only at hx ⊢
            split_ifs at hx ⊢ with hg
            · unfold InGC WIRE_HI at hx; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hx)
            · exact hi_lt_of_inMerkle hx
          exact aux h1 hcl

theorem smallOf_lt {p : ParsedSig} (hp : Encodable p) : smallOf p < 2 ^ 1184 :=
  lt_of_lt_of_le (FracCodec.encode_lt (valid_smallDigits hp)) smallRadices_prod_lt.le

/-! ### Bit layout (`0` pad bits), `encodeSig`, `decodeSig` -/

/-- Merkle slot `k < 40` owning signature bit `i ∈ [18346, 23120)` (slot `39` is `105` bits wide). -/
def merkleSlotOfBit (i : Nat) : Nat :=
  if i < 18709 then (i - 18346) / 121
  else if i < 18818 then 3
  else if i < 19786 then 4 + (i - 18818) / 121
  else if i < 19895 then 12
  else if i < 20863 then 13 + (i - 19895) / 121
  else if i < 20971 then 21
  else if i < 22060 then 22 + (i - 20971) / 121
  else if i < 22168 then 31
  else 32 + (i - 22168) / 121

/-- Closed-form O(1) expression for `merkleBitOff k` (`k ≤ 40`). -/
def merkleBitOffFast (k : Nat) : Nat :=
  if k ≤ 3 then 18346 + 121 * k
  else if k ≤ 12 then 18818 + 121 * (k - 4)
  else if k ≤ 21 then 19895 + 121 * (k - 13)
  else if k ≤ 31 then 20971 + 121 * (k - 22)
  else if k ≤ 39 then 22168 + 121 * (k - 32)
  else 23120

private theorem merkleRawBits_eq (k : Nat) :
    merkleRawBits k = if k = 3 ∨ k = 12 then 109 else if k = 21 ∨ k = 31 then 108
      else if k = 39 then 105 else 121 := by
  unfold merkleRawBits merkleCarryLayer htCarryRawBits MERKLE_WIRE_LO GC_SLOT MERKLE_GC_LO
  by_cases h3 : k = 3
  · subst h3; rfl
  · by_cases h12 : k = 12
    · subst h12; rfl
    · by_cases h21 : k = 21
      · subst h21; rfl
      · by_cases h31 : k = 31
        · subst h31; rfl
        · have : (match k with | 3 => some 0 | 12 => some 1 | 21 => some 2 | 31 => some 3 | _ => none) = none := by
            split <;> first | rfl | contradiction
          simp [h3, h12, h21, h31]

set_option maxRecDepth 2000 in
private theorem merkleBitOff_eq_fast (k : Nat) (hk : k ≤ MERKLE_SLOTS) :
    merkleBitOff k = merkleBitOffFast k := by
  have hall : (List.range (MERKLE_SLOTS + 1)).all (fun n => decide (merkleBitOff n = merkleBitOffFast n)) = true := by
    decide +kernel
  have hmem : k ∈ List.range (MERKLE_SLOTS + 1) := List.mem_range.mpr (by omega)
  exact of_decide_eq_true (List.all_eq_true.mp hall k hmem)

private theorem merkleBitOff_bounds (k : Fin MERKLE_SLOTS) :
    BIT_MERKLE_LO ≤ merkleBitOff k.val ∧ merkleBitOff k.val + merkleRawBits k.val ≤ 8 * S_BYTES := by
  have hk := k.isLt; unfold MERKLE_SLOTS at hk
  rw [merkleBitOff_eq_fast k.val (by unfold MERKLE_SLOTS; omega), merkleRawBits_eq]
  unfold merkleBitOffFast BIT_MERKLE_LO S_BYTES
  split_ifs <;> omega

private theorem merkleSlotOfBit_inv (k : Fin MERKLE_SLOTS) (j : Nat) (hj : j < merkleRawBits k.val) :
    merkleSlotOfBit (merkleBitOff k.val + j) = k.val := by
  rcases k with ⟨kv, hkv⟩
  dsimp only at hj ⊢
  unfold MERKLE_SLOTS at hkv
  rw [merkleBitOff_eq_fast kv (by unfold MERKLE_SLOTS; omega)]
  rw [merkleRawBits_eq] at hj
  by_cases c0 : kv < 3
  · have hj' : j < 121 := by split_ifs at hj <;> omega
    have hbo : merkleBitOffFast kv = 18346 + 121 * kv := by unfold merkleBitOffFast; rw [if_pos (by omega)]
    rw [hbo]; unfold merkleSlotOfBit; rw [if_pos (by omega)]; omega
  · by_cases c1 : kv = 3
    · subst c1
      have hj' : j < 109 := by split_ifs at hj <;> omega
      have hbo : merkleBitOffFast 3 = 18709 := by decide
      rw [hbo]; unfold merkleSlotOfBit; rw [if_neg (by omega), if_pos (by omega)]
    · by_cases c2 : kv < 12
      · have hj' : j < 121 := by split_ifs at hj <;> omega
        have hbo : merkleBitOffFast kv = 18818 + 121 * (kv - 4) := by
          unfold merkleBitOffFast; rw [if_neg (by omega), if_pos (by omega)]
        rw [hbo]; unfold merkleSlotOfBit; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; omega
      · by_cases c3 : kv = 12
        · subst c3
          have hj' : j < 109 := by split_ifs at hj <;> omega
          have hbo : merkleBitOffFast 12 = 19786 := by decide
          rw [hbo]; unfold merkleSlotOfBit
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
        · by_cases c4 : kv < 21
          · have hj' : j < 121 := by split_ifs at hj <;> omega
            have hbo : merkleBitOffFast kv = 19895 + 121 * (kv - 13) := by
              unfold merkleBitOffFast; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
            rw [hbo]; unfold merkleSlotOfBit
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]; omega
          · by_cases c5 : kv = 21
            · subst c5
              have hj' : j < 108 := by split_ifs at hj <;> omega
              have hbo : merkleBitOffFast 21 = 20863 := by decide
              rw [hbo]; unfold merkleSlotOfBit
              rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
                  if_neg (by omega), if_pos (by omega)]
            · by_cases c6 : kv < 31
              · have hj' : j < 121 := by split_ifs at hj <;> omega
                have hbo : merkleBitOffFast kv = 20971 + 121 * (kv - 22) := by
                  unfold merkleBitOffFast; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
                rw [hbo]; unfold merkleSlotOfBit
                rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
                    if_neg (by omega), if_neg (by omega), if_pos (by omega)]; omega
              · by_cases c7 : kv = 31
                · subst c7
                  have hj' : j < 108 := by split_ifs at hj <;> omega
                  have hbo : merkleBitOffFast 31 = 22060 := by decide
                  rw [hbo]; unfold merkleSlotOfBit
                  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
                      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
                · have hj' : j < 121 := by split_ifs at hj <;> omega
                  have hbo : merkleBitOffFast kv = 22168 + 121 * (kv - 32) := by
                    unfold merkleBitOffFast
                    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
                  rw [hbo]; unfold merkleSlotOfBit
                  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
                      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; omega

set_option maxHeartbeats 2000000 in
private theorem merkleSlotOfBit_spec (i : Nat) (h1 : BIT_MERKLE_LO ≤ i) (h2 : i < 8 * S_BYTES) :
    let k := merkleSlotOfBit i
    k < MERKLE_SLOTS ∧ merkleBitOff k ≤ i ∧ i < merkleBitOff k + merkleRawBits k := by
  unfold BIT_MERKLE_LO at h1; unfold S_BYTES at h2
  dsimp only
  have hlt : merkleSlotOfBit i < MERKLE_SLOTS := by
    unfold merkleSlotOfBit MERKLE_SLOTS; split_ifs <;> omega
  refine ⟨hlt, ?_⟩
  set k := merkleSlotOfBit i with hkdef
  rw [merkleBitOff_eq_fast k (by unfold MERKLE_SLOTS at hlt ⊢; omega), merkleRawBits_eq]
  have hrange : (k < 3 ∧ 18346 + 121 * k ≤ i ∧ i < 18346 + 121 * k + 121) ∨
      (k = 3 ∧ 18709 ≤ i ∧ i < 18818) ∨
      (4 ≤ k ∧ k < 12 ∧ 18818 + 121 * (k - 4) ≤ i ∧ i < 18818 + 121 * (k - 4) + 121) ∨
      (k = 12 ∧ 19786 ≤ i ∧ i < 19895) ∨
      (13 ≤ k ∧ k < 21 ∧ 19895 + 121 * (k - 13) ≤ i ∧ i < 19895 + 121 * (k - 13) + 121) ∨
      (k = 21 ∧ 20863 ≤ i ∧ i < 20971) ∨
      (22 ≤ k ∧ k < 31 ∧ 20971 + 121 * (k - 22) ≤ i ∧ i < 20971 + 121 * (k - 22) + 121) ∨
      (k = 31 ∧ 22060 ≤ i ∧ i < 22168) ∨
      (32 ≤ k ∧ k < 40 ∧ 22168 + 121 * (k - 32) ≤ i ∧ i < 22168 + 121 * (k - 32) + 121) := by
    rw [hkdef]; unfold merkleSlotOfBit; split_ifs <;> omega
  unfold merkleBitOffFast
  rcases hrange with h | h | h | h | h | h | h | h | h <;> (split_ifs <;> omega)

/-- Bit `i` of the canonical 2,890-byte signature (`0` pad bits). -/
def sigBit (p : ParsedSig) (i : Nat) : Bool :=
  if i < 1184 then (smallOf p).testBit i
  else if i < 2636 then
    let k := (i - 1184) / 121
    if hk : k < STEP1_SLOTS then (p.step1 ⟨k, hk⟩).getLsbD ((i - 1184) % 121) else false
  else if i < 2730 then p.r.getLsbD (i - 2636)
  else if i < 18346 then
    let k := (i - 2730) / 122
    if hk : k < CHAIN_SLOTS then (p.chains ⟨k, hk⟩).getLsbD ((i - 2730) % 122) else false
  else if i < 23120 then
    let k := merkleSlotOfBit i
    if hk : k < MERKLE_SLOTS then (p.merkle ⟨k, hk⟩).getLsbD (i - merkleBitOff k) else false
  else false

def encodeSig (p : ParsedSig) : Bytes S_BYTES :=
  bitVecOfFn (8 * S_BYTES) (sigBit p)

/-- Decode a 2,890-byte signature (`0` pad bits); rejects `SMALL ≥ ∏ radices`. -/
def decodeSig (sig : Bytes S_BYTES) : Option ParsedSig :=
  match FracCodec.decodeChecked smallRadices (sig.extractLsb' 0 1184).toNat with
  | none => none
  | some ds => some {
      r := sig.extractLsb' 2636 94
      ctrsHt := fun l => ds.getD l.val 0
      step1 := fun k => slotOfParts (sig.extractLsb' (1184 + 121 * k.val) 121) (ds.getD (8 + k.val) 0)
      chains := fun k => chainOfParts (sig.extractLsb' (2730 + 122 * k.val) 122) (ds.getD (20 + k.val) 0)
      merkle := fun k =>
        ofParts (sig.extractLsb' (merkleBitOff k.val) (merkleRawBits k.val))
          (ds.getD (merkleSmallIdx k.val) 0) }

theorem getLsbD_encodeSig (p : ParsedSig) (i : Nat) (hi : i < 8 * S_BYTES) :
    (encodeSig p).getLsbD i = sigBit p i :=
  getLsbD_bitVecOfFn (8 * S_BYTES) (sigBit p) i hi

private theorem extract_small {p : ParsedSig} (hp : Encodable p) :
    ((encodeSig p).extractLsb' 0 1184).toNat = smallOf p := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [BitVec.testBit_toNat, BitVec.getLsbD_extractLsb']
  by_cases hj : j < 1184
  · rw [getLsbD_encodeSig _ _ (by unfold S_BYTES; omega)]
    simp [hj, sigBit]
  · simp only [hj, decide_false, Bool.false_and]
    exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le (smallOf_lt hp)
      (Nat.pow_le_pow_right (by decide) (by omega)))).symm

private theorem getD_smallDigits {p : ParsedSig} {i : Nat} (hi : i < 184) :
    (smallDigits p).getD i 0 = smallDigitAt p i := by
  rw [smallDigits, getD_ofFn' _ hi]

private theorem smallDigitAt_merkleSmallIdx (p : ParsedSig) (k : Fin MERKLE_SLOTS) :
    smallDigitAt p (merkleSmallIdx k.val) = (p.merkle k).toNat / 2 ^ merkleRawBits k.val := by
  fin_cases k <;> rfl

private theorem merkleSmallIdx_lt (k : Fin MERKLE_SLOTS) : merkleSmallIdx k.val < 184 := by
  have hk := k.isLt; unfold MERKLE_SLOTS at hk; unfold merkleSmallIdx; split_ifs <;> omega

theorem decodeSig_encodeSig (p : ParsedSig) (hp : Encodable p) :
    decodeSig (encodeSig p) = some p := by
  unfold decodeSig
  rw [extract_small hp, smallOf, FracCodec.decodeChecked_encode (valid_smallDigits hp)]
  dsimp only
  congr 1
  apply ParsedSig.ext'
  · -- `R`
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [BitVec.getLsbD_extractLsb', getLsbD_encodeSig _ _ (by unfold S_BYTES; omega)]
    simp [hj, sigBit, show ¬ (2636 + j < 1184) by omega, show ¬ (2636 + j < 2636) by omega,
      show 2636 + j < 2730 by omega]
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
    have he : (encodeSig p).extractLsb' (1184 + 121 * k.val) 121 = (p.step1 k).setWidth 121 := by
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      rw [BitVec.getLsbD_extractLsb', getLsbD_encodeSig _ _ (by unfold S_BYTES; omega),
        BitVec.getLsbD_setWidth]
      simp only [hj, decide_true, Bool.true_and]
      unfold sigBit
      rw [if_neg (by omega), if_pos (by omega)]
      dsimp only
      have hdiv : (1184 + 121 * k.val + j - 1184) / 121 = k.val := by omega
      have hmod : (1184 + 121 * k.val + j - 1184) % 121 = j := by omega
      simp only [hdiv, hmod, k.isLt, ↓reduceDIte]
    rw [he, getD_smallDigits (by omega)]
    simp only [smallDigitAt, D_LAYERS, show ¬ (8 + k.val < 4) by omega, show ¬ (8 + k.val < 8) by omega,
      show 8 + k.val < 20 by omega, ↓reduceDIte, show 8 + k.val - 8 = k.val by omega]
    exact ofParts_split _
  · -- chain slots
    funext k
    have hk := k.isLt
    unfold CHAIN_SLOTS at hk
    show chainOfParts _ _ = p.chains k
    have he : (encodeSig p).extractLsb' (2730 + 122 * k.val) 122 = (p.chains k).setWidth 122 := by
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      rw [BitVec.getLsbD_extractLsb', getLsbD_encodeSig _ _ (by unfold S_BYTES; omega),
        BitVec.getLsbD_setWidth]
      simp only [hj, decide_true, Bool.true_and]
      unfold sigBit
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      dsimp only
      have hdiv : (2730 + 122 * k.val + j - 2730) / 122 = k.val := by omega
      have hmod : (2730 + 122 * k.val + j - 2730) % 122 = j := by omega
      simp only [hdiv, hmod, k.isLt, ↓reduceDIte]
    rw [he, getD_smallDigits (by omega)]
    simp only [smallDigitAt, D_LAYERS, show ¬ (20 + k.val < 4) by omega, show ¬ (20 + k.val < 8) by omega,
      show ¬ (20 + k.val < 20) by omega, show 20 + k.val < 148 by omega, ↓reduceDIte,
      show 20 + k.val - 20 = k.val by omega]
    exact ofParts_split _
  · -- Merkle slots
    funext k
    obtain ⟨hb1, hb2⟩ := merkleBitOff_bounds k
    unfold BIT_MERKLE_LO at hb1; unfold S_BYTES at hb2
    show ofParts _ _ = p.merkle k
    have he : (encodeSig p).extractLsb' (merkleBitOff k.val) (merkleRawBits k.val) =
        (p.merkle k).setWidth (merkleRawBits k.val) := by
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      rw [BitVec.getLsbD_extractLsb', getLsbD_encodeSig _ _ (by unfold S_BYTES; omega),
        BitVec.getLsbD_setWidth]
      simp only [hj, decide_true, Bool.true_and]
      unfold sigBit
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      dsimp only
      rw [merkleSlotOfBit_inv k j hj, dif_pos k.isLt]
      simp only [Nat.add_sub_cancel_left]
    rw [he, getD_smallDigits (merkleSmallIdx_lt k), smallDigitAt_merkleSmallIdx p k]
    exact ofParts_split _

private theorem list_ext_getD {l1 l2 : List Nat} (hl : l1.length = l2.length)
    (h : ∀ i < l1.length, l1.getD i 0 = l2.getD i 0) : l1 = l2 := by
  apply List.ext_getElem hl
  intro i h1 h2
  have := h i h1
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] using this

private theorem smallRadices_getD {i : Nat} (hi : i < 184) : smallRadices.getD i 0 = smallRadixAt i := by
  rw [smallRadices, getD_ofFn' _ hi]

/-- Field characterization of a successful decode. -/
theorem decodeSig_fields {sig : Bytes S_BYTES} {p : ParsedSig} (h : decodeSig sig = some p) :
    ∃ ds, FracCodec.decodeChecked smallRadices (sig.extractLsb' 0 1184).toNat = some ds ∧
      p.r = sig.extractLsb' 2636 94 ∧
      (∀ l, p.ctrsHt l = ds.getD l.val 0) ∧
      (∀ k, p.step1 k = slotOfParts (sig.extractLsb' (1184 + 121 * k.val) 121) (ds.getD (8 + k.val) 0)) ∧
      (∀ k, p.chains k = chainOfParts (sig.extractLsb' (2730 + 122 * k.val) 122) (ds.getD (20 + k.val) 0)) ∧
      (∀ k, p.merkle k = ofParts (sig.extractLsb' (merkleBitOff k.val) (merkleRawBits k.val))
        (ds.getD (merkleSmallIdx k.val) 0)) := by
  unfold decodeSig at h
  generalize hds : FracCodec.decodeChecked smallRadices (sig.extractLsb' 0 1184).toNat = dso at h
  cases dso with
  | none => simp at h
  | some ds =>
    simp only [Option.some.injEq] at h
    subst h
    exact ⟨ds, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

private theorem decoded_digits_lt {sig : Bytes S_BYTES} {ds : List Nat}
    (hds : FracCodec.decodeChecked smallRadices (sig.extractLsb' 0 1184).toNat = some ds) :
    FracCodec.encode smallRadices ds = (sig.extractLsb' 0 1184).toNat ∧ ds.length = 184 ∧
      (∀ i < 184, ds.getD i 0 < smallRadixAt i) ∧
      (∀ l < 4, ds.getD (4 + l) 0 < htCarrySqRadix l) ∧
      (∀ i, 8 ≤ i → i < 20 → ds.getD i 0 < 141) ∧
      (∀ i, 20 ≤ i → i < 184 → ds.getD i 0 < 67) := by
  obtain ⟨henc, hval⟩ := FracCodec.encode_of_decodeChecked hds
  obtain ⟨hlen, hlt⟩ := (valid_iff_getD _ _).mp hval
  have hlen184 : ds.length = 184 := by rw [hlen]; simp only [smallRadices, List.length_ofFn]
  have hdlt : ∀ i < 184, ds.getD i 0 < smallRadixAt i := by
    intro i hi; rw [← smallRadices_getD hi]; exact hlt i (by omega)
  refine ⟨henc, hlen184, hdlt, fun l hl => ?_, fun i h8 hi => ?_, fun i h20 hi => ?_⟩
  · have := hdlt (4 + l) (by omega)
    unfold smallRadixAt D_LAYERS at this
    rw [if_neg (by omega), if_pos (by omega), show 4 + l - 4 = l by omega] at this; exact this
  · have := hdlt i (by omega)
    unfold smallRadixAt D_LAYERS STEP1_HI at this
    rw [if_neg (by omega), if_neg (by omega), if_pos hi] at this; exact this
  · have := hdlt i hi
    unfold smallRadixAt D_LAYERS WIRE_HI at this
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)] at this; exact this

private theorem merkle_slot_fits (k : Fin MERKLE_SLOTS) :
    smallRadixAt (merkleSmallIdx k.val) * 2 ^ merkleRawBits k.val ≤ 2 ^ 129 := by
  have hall : (List.range MERKLE_SLOTS).all (fun n =>
      decide (smallRadixAt (merkleSmallIdx n) * 2 ^ merkleRawBits n ≤ 2 ^ 129)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hall k.val (List.mem_range.mpr k.isLt))

private theorem merkleSmallIdx_nonCarried (j : Nat) (hj : j < 36) :
    merkleSmallIdx (nonCarriedMerkleSlot j) = 148 + j := by
  have hall : (List.range 36).all (fun n =>
      decide (merkleSmallIdx (nonCarriedMerkleSlot n) = 148 + n)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hall j (List.mem_range.mpr hj))

private theorem merkleRawBits_fits (k : Nat) : 67 * 2 ^ merkleRawBits k ≤ 2 ^ 129 := by
  have hle : merkleRawBits k ≤ 121 := by rw [merkleRawBits_eq]; split_ifs <;> omega
  calc 67 * 2 ^ merkleRawBits k ≤ 67 * 2 ^ 121 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hle)
    _ ≤ 2 ^ 129 := merkle_fits

/-- Decoded signatures are canonical: re-encoding a decoded `ParsedSig` gives back the input bytes. -/
theorem encodeSig_of_decodeSig {sig : Bytes S_BYTES} {p : ParsedSig}
    (h : decodeSig sig = some p) : encodeSig p = sig := by
  obtain ⟨ds, hds, hr, hc, hs1, hch, hmk⟩ := decodeSig_fields h
  obtain ⟨henc, hlen184, hdlt, hsq, hslo, hhi⟩ := decoded_digits_lt hds
  have hdig : smallDigits p = ds := by
    apply list_ext_getD (by simp only [smallDigits, List.length_ofFn, hlen184])
    intro i hi
    have hi' : i < 184 := by simpa only [smallDigits, List.length_ofFn] using hi
    rw [getD_smallDigits hi']
    unfold smallDigitAt
    by_cases h4 : i < D_LAYERS
    · rw [dif_pos h4, hc]
    · rw [dif_neg h4]
      unfold D_LAYERS at h4
      by_cases h8 : i < 8
      · rw [dif_pos h8]
        obtain ⟨hk, _⟩ := htAuthBase_carry (i - 4) (by omega)
        rw [dif_pos hk, hmk]
        dsimp only
        have hl : i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
        rcases hl with rfl | rfl | rfl | rfl
        · exact ofParts_hi (k := 109) (H := 46) (by decide) _ (hsq 0 (by decide))
        · exact ofParts_hi (k := 109) (H := 46) (by decide) _ (hsq 1 (by decide))
        · exact ofParts_hi (k := 108) (H := 65) (by decide) _ (hsq 2 (by decide))
        · exact ofParts_hi (k := 108) (H := 65) (by decide) _ (hsq 3 (by decide))
      · rw [dif_neg h8]
        by_cases h20 : i < 20
        · rw [dif_pos h20, hs1]
          dsimp only
          rw [show 8 + (i - 8) = i by omega]
          exact ofParts_hi slot_fits _ (hslo i (by omega) h20)
        · rw [dif_neg h20]
          by_cases h148 : i < 148
          · rw [dif_pos h148, hch]
            dsimp only
            rw [show 20 + (i - 20) = i by omega]
            exact ofParts_hi chain_fits _ (hhi i (by omega) hi')
          · rw [dif_neg h148, dif_pos hi']
            obtain ⟨hk, _⟩ := nonCarried_spec (i - 148) (by omega)
            have hidx := merkleSmallIdx_nonCarried (i - 148) (by omega)
            rw [dif_pos hk, hmk]
            dsimp only
            rw [hidx, show 148 + (i - 148) = i by omega]
            exact ofParts_hi (k := merkleRawBits (nonCarriedMerkleSlot (i - 148))) (H := 67)
              (merkleRawBits_fits _)
              (sig.extractLsb' (merkleBitOff (nonCarriedMerkleSlot (i - 148)))
                (merkleRawBits (nonCarriedMerkleSlot (i - 148))))
              (hhi i (by omega) hi')
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_encodeSig _ _ hi]
  unfold S_BYTES at hi
  unfold sigBit
  by_cases h1 : i < 1184
  · rw [if_pos h1, smallOf, hdig, henc, BitVec.testBit_toNat, BitVec.getLsbD_extractLsb']
    simp [h1]
  · rw [if_neg h1]
    by_cases h2 : i < 2636
    · rw [if_pos h2]
      have hk : (i - 1184) / 121 < STEP1_SLOTS := by unfold STEP1_SLOTS; omega
      simp only [dif_pos hk, hs1]
      rw [ofParts_getLsbD slot_fits _ (hslo _ (by omega) (by unfold STEP1_SLOTS at hk; omega))
        (Nat.mod_lt _ (by decide)), BitVec.getLsbD_extractLsb']
      simp only [show (i - 1184) % 121 < 121 from Nat.mod_lt _ (by decide), decide_true, Bool.true_and]
      exact congrArg sig.getLsbD (by first | omega | (simp only [Fin.val_mk]; omega))
    · rw [if_neg h2]
      by_cases h3 : i < 2730
      · rw [if_pos h3, hr, BitVec.getLsbD_extractLsb']
        simp only [show i - 2636 < 94 by omega, decide_true, Bool.true_and]
        exact congrArg sig.getLsbD (by omega)
      · rw [if_neg h3]
        by_cases h4 : i < 18346
        · rw [if_pos h4]
          have hk : (i - 2730) / 122 < CHAIN_SLOTS := by unfold CHAIN_SLOTS; omega
          simp only [dif_pos hk, hch]
          rw [ofParts_getLsbD chain_fits _ (hhi _ (by omega) (by unfold CHAIN_SLOTS at hk; omega))
            (Nat.mod_lt _ (by decide)), BitVec.getLsbD_extractLsb']
          simp only [show (i - 2730) % 122 < 122 from Nat.mod_lt _ (by decide), decide_true, Bool.true_and]
          exact congrArg sig.getLsbD (by first | omega | (simp only [Fin.val_mk]; omega))
        · rw [if_neg h4, if_pos (by omega)]
          obtain ⟨hk, hlo, hhi_b⟩ := merkleSlotOfBit_spec i (by unfold BIT_MERKLE_LO; omega) (by unfold S_BYTES; omega)
          simp only [dif_pos hk, hmk]
          let kf : Fin MERKLE_SLOTS := ⟨merkleSlotOfBit i, hk⟩
          have hj : i - merkleBitOff kf.val < merkleRawBits kf.val := by change i - merkleBitOff (merkleSlotOfBit i) < merkleRawBits (merkleSlotOfBit i); omega
          rw [ofParts_getLsbD (merkle_slot_fits kf) _ (hdlt _ (merkleSmallIdx_lt kf)) hj,
            BitVec.getLsbD_extractLsb']
          simp only [hj, decide_true, Bool.true_and]
          exact congrArg sig.getLsbD (by change merkleBitOff (merkleSlotOfBit i) + (i - merkleBitOff (merkleSlotOfBit i)) = i; omega)

theorem decodeSig_inj {s1 s2 : Bytes S_BYTES} {p : ParsedSig}
    (h1 : decodeSig s1 = some p) (h2 : decodeSig s2 = some p) : s1 = s2 := by
  rw [← encodeSig_of_decodeSig h1, encodeSig_of_decodeSig h2]

theorem decodeSig_encodable {sig : Bytes S_BYTES} {p : ParsedSig}
    (h : decodeSig sig = some p) : Encodable p := by
  obtain ⟨ds, hds, _, hc, hs1, hch, hmk⟩ := decodeSig_fields h
  obtain ⟨_, _, hdlt, _, hslo, hhi⟩ := decoded_digits_lt hds
  refine ⟨fun l => ?_,
    fun k => (hs1 k) ▸ inStep1_slotOfParts _ (hslo _ (by omega) (by have := k.isLt; unfold STEP1_SLOTS at this; omega)),
    fun k => (hch k) ▸ inChain_chainOfParts _ (hhi _ (by omega) (by have := k.isLt; unfold CHAIN_SLOTS at this; omega)),
    fun k => ?_⟩
  · have hl := l.isLt
    unfold D_LAYERS at hl
    have := hdlt l.val (by omega)
    unfold smallRadixAt at this
    rw [if_pos (by unfold D_LAYERS; omega), ← hc] at this
    exact this
  · rw [hmk k]
    have hd := hdlt _ (merkleSmallIdx_lt k)
    have hlt := ofParts_lt (merkle_slot_fits k) (sig.extractLsb' (merkleBitOff k.val) (merkleRawBits k.val)) hd
    have heq : (smallRadixAt (merkleSmallIdx k.val) * 2 ^ merkleRawBits k.val) =
        match merkleCarryLayer k.val with
        | some l => htCarrySqRadix l * 2 ^ htCarryRawBits l
        | none => if k.val = GC_SLOT then WIRE_HI * 2 ^ MERKLE_GC_LO else MERKLE_RADIX := by
      have hall : (List.range MERKLE_SLOTS).all (fun n =>
        decide (smallRadixAt (merkleSmallIdx n) * 2 ^ merkleRawBits n =
          match merkleCarryLayer n with
          | some l => htCarrySqRadix l * 2 ^ htCarryRawBits l
          | none => if n = GC_SLOT then WIRE_HI * 2 ^ MERKLE_GC_LO else MERKLE_RADIX)) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp hall k.val (List.mem_range.mpr k.isLt))
    unfold InMerkleSlot
    rw [heq] at hlt
    cases hcl : merkleCarryLayer k.val with
    | none =>
      simp only [hcl] at hlt ⊢
      split_ifs at hlt ⊢
      · exact hlt
      · exact hlt
    | some l => simpa [hcl, InCarried] using hlt

/-! ### Gate carry: strip / splice of the slot-`39` node (`auth[3][8]`) -/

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

/-- The signer's gate target: the low `16` bits of its slot-`39` node. -/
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
  unfold InMerkleSlot; unfold InMerkleSlotFull at hmk
  cases hcl : merkleCarryLayer k.val with
  | some l =>
    rw [hcl] at hmk
    have hk : k.val ≠ GC_SLOT := by
      intro h
      have h39 : merkleCarryLayer GC_SLOT = none := by decide
      rw [h, h39] at hcl; cases hcl
    simp only [hk, ↓reduceIte]; exact hmk
  | none =>
    rw [hcl] at hmk
    dsimp only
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
  have hcl : merkleCarryLayer GC_SLOT = none := by decide
  rw [hcl] at this; simpa using this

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

/-! ### Logical views: BGS `59`-node array and per-layer HT pieces -/

/-- Logical BGS node array: layers `s = 7..0`, each `[edge_0, …, edge_5, leafGuard]`, then the
    `3` forest auth nodes. Edge `j` of layer `s` is chain slot `6s + j`; the leaf guard is step-1 slot `s`. -/
def bgsNodesOf (p : ParsedSig) : Fin TOTAL_NODES → Node := fun k =>
  if h1 : k.val < 56 then
    if h2 : k.val % 7 < 6 then p.chains ⟨6 * (7 - k.val / 7) + k.val % 7, by unfold CHAIN_SLOTS; omega⟩
    else p.step1 ⟨7 - k.val / 7, by unfold STEP1_SLOTS; omega⟩
  else if h3 : k.val < 59 then p.merkle ⟨k.val - 56, by unfold MERKLE_SLOTS; omega⟩
  else 0

/-- HT layer `l` step-1 node (step-1 slot `8 + l`). -/
def htStep1Of (p : ParsedSig) (l : Nat) : Node :=
  if h : 8 + l < STEP1_SLOTS then p.step1 ⟨8 + l, h⟩ else 0

/-- HT layer `l` non-step-1 chains (`htL l - 1` chain slots from `htOthBase l`). -/
def htOthersOf (p : ParsedSig) (l : Nat) : List Node :=
  (List.range (htL l - 1)).map fun i =>
    if h : htOthBase l + i < CHAIN_SLOTS then p.chains ⟨htOthBase l + i, h⟩ else 0

/-- HT layer `l` auth path (`htHeight l` Merkle slots from `htAuthBase l`). -/
def htAuthOf (p : ParsedSig) (l : Nat) : List Node :=
  (List.range (htHeight l)).map fun i =>
    if h : htAuthBase l + i < MERKLE_SLOTS then p.merkle ⟨htAuthBase l + i, h⟩ else 0

/-- Assemble the wire view from the signer's lists: `fts` (`59` logical BGS nodes), `s1s` (`4` HT step-1
    nodes), `oths` (`80` HT other chains), `auths` (`37` HT auth nodes), `ctrs` (`4` HT counters). -/
def mkParsedSig (r : RVal) (fts s1s oths auths : List Node) (ctrs : List Nat) : ParsedSig where
  r := r
  ctrsHt := fun l => ctrs.getD l.val 0 % htWireRadix l.val
  step1 := fun k => if k.val < 8 then fts.getD (bgsLayerSigBase k.val + 6) 0 else s1s.getD (k.val - 8) 0
  chains := fun k =>
    if k.val < 48 then fts.getD (bgsLayerSigBase (k.val / 6) + k.val % 6) 0 else oths.getD (k.val - 48) 0
  merkle := fun k => if k.val < 3 then fts.getD (56 + k.val) 0 else auths.getD (k.val - 3) 0

theorem bgsNodesOf_mk (r : RVal) (fts s1s oths auths : List Node) (ctrs : List Nat)
    (k : Fin TOTAL_NODES) (hk : k.val < 59) :
    bgsNodesOf (mkParsedSig r fts s1s oths auths ctrs) k = fts.getD k.val 0 := by
  unfold bgsNodesOf mkParsedSig
  by_cases h1 : k.val < 56
  · rw [dif_pos h1]
    by_cases h2 : k.val % 7 < 6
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
    (h : ∀ i < htL l - 1, oths.getD (htOthBase l - 48 + i) 0 = ys.getD i 0) :
    htOthersOf (mkParsedSig r fts s1s oths auths ctrs) l = ys := by
  have hb : htOthBase l + (htL l - 1) ≤ CHAIN_SLOTS := by
    have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
    rcases hcases with rfl | rfl | rfl | rfl <;> decide
  have h48 : 48 ≤ htOthBase l := by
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
    (h : ∀ i < htHeight l, auths.getD (htAuthBase l - 3 + i) 0 = ys.getD i 0) :
    htAuthOf (mkParsedSig r fts s1s oths auths ctrs) l = ys := by
  have hb : htAuthBase l + htHeight l ≤ MERKLE_SLOTS := by
    have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
    rcases hcases with rfl | rfl | rfl | rfl <;> decide
  have h2 : 3 ≤ htAuthBase l := by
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
