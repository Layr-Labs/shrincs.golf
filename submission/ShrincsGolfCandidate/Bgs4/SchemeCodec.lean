import ShrincsGolfCandidate.Bgs4.Params
import ShrincsGolfCandidate.Bgs4.Codebook
import ShrincsGolfCandidate.Bgs4.Security.WaveD.FracCodec

/-!
# `S = 2,888 B` (`Wave 9B Tier 1B`) Split FRAC + Unranked B1 + Joint `X49` Signature Codec

Canonical bit-exact layout (`23,104` bits, little-endian bit order, `1` zero pad bit at bit `23103`):
- `[0, 1184)`: `SMALL` (`37 × 32` exact), mixed radix LSB-first (`184` digits):
  - `0..3`: `ctr_ht 0..3` (`[756428, 790811, 890297, 1068357]`),
  - `4..7`: `4` HT carried `auth[l][0]` `sq` digits (`[1396, 1396, 22, 22]`),
  - `8`: `1` `H_msg` carried `auth[3][8]` `sq38` digit (`27`),
  - `9..20`: `12` base-`137` step-1 `hi` digits,
  - `21..183`: `163` base-`66` `hi` digits (`128` chains + `35` non-carried Merkle).
  The decoder rejects `SMALL ≥ ∏ radices` and rejects pad bit `23103 = 1`.
- `[1184, 2636)`: `12 × 121`-bit slot `lo`;
- `[2636, 2730)`: raw `94`-bit `R`;
- `[2730, 18346)`: `128 × 122`-bit chain `lo`;
- `[18346, 23103)`: `40` Merkle `lo` in ascending slot order
  (`101b` at `k = 3, 12`; `107b` at `k = 21, 31`; `106b` at `k = 39`; `121b` elsewhere);
- `[23103, 23104)`: `1` zero pad bit.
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

/-- Wire-view range for HT-carried `auth[l][0]` (`lo + sq · 2^rawBits`, `sq < htCarrySqRadix l`). -/
def InCarried (l : Nat) (x : Node) : Prop :=
  x.toNat < htCarrySqRadix l * 2 ^ htCarryRawBits l

/-- Wire-view range for `H_msg`-carried `auth[3][8]` (`lo + sq38 · 2^106`, `sq38 < 27`). -/
def InHMsgCarried (x : Node) : Prop :=
  x.toNat < HMSG_CARRY_SQ_RADIX * 2 ^ HMSG_CARRY_RAW_BITS

/-- Per-slot range for `p.merkle k`: `InCarried l` for `3, 12, 21, 31`, `InHMsgCarried` for `39`, `InMerkle` elsewhere. -/
def InMerkleSlot (k : Nat) (x : Node) : Prop :=
  match merkleCarryLayer k with
  | some l => InCarried l x
  | none => if k = HMSG_CARRY_SLOT then InHMsgCarried x else InMerkle x

/-- A `ParsedSig` is encodable iff every counter is below its range and every wire slot is in range. -/
def Encodable (p : ParsedSig) : Prop :=
  (∀ l : Fin D_LAYERS, p.ctrsHt l < htMaxCtr l.val) ∧ (∀ k, InStep1 (p.step1 k)) ∧
    (∀ k, InChain (p.chains k)) ∧ (∀ k, InMerkleSlot k.val (p.merkle k))

/-! ### FRAC node parts & Digest Carry split/reconstruct -/

/-- `lo + hi · 2^k` as a 129-bit node. -/
def ofParts {k : Nat} (lo : BitVec k) (hi : Nat) : Node := BitVec.ofNat 129 (lo.toNat + hi * 2 ^ k)

/-- Slot (`137·2^121`), chain (`66·2^122`), Merkle (`66·2^121`) instances. -/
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

theorem slot_fits : 137 * 2 ^ 121 ≤ 2 ^ 129 := by norm_num
theorem chain_fits : 66 * 2 ^ 122 ≤ 2 ^ 129 := by norm_num
theorem merkle_fits : 66 * 2 ^ 121 ≤ 2 ^ 129 := by norm_num
theorem carried_fits (l : Nat) : htCarrySqRadix l * 2 ^ htCarryRawBits l ≤ 2 ^ 129 := by
  match l with | 0 | 1 | 2 => decide | _ + 3 => simp [htCarrySqRadix, htCarryRawBits]
theorem hmsgCarried_fits : HMSG_CARRY_SQ_RADIX * 2 ^ HMSG_CARRY_RAW_BITS ≤ 2 ^ 129 := by decide

theorem inStep1_slotOfParts (lo : BitVec 121) {hi : Nat} (h : hi < 137) : InStep1 (slotOfParts lo hi) :=
  ofParts_lt slot_fits lo h

theorem inChain_chainOfParts (lo : BitVec 122) {hi : Nat} (h : hi < 66) : InChain (chainOfParts lo hi) :=
  ofParts_lt chain_fits lo h

theorem inMerkle_merkleOfParts (lo : BitVec 121) {hi : Nat} (h : hi < 66) : InMerkle (merkleOfParts lo hi) :=
  ofParts_lt merkle_fits lo h

theorem inCarried_ofParts (l : Nat) (lo : BitVec (htCarryRawBits l)) {sq : Nat} (h : sq < htCarrySqRadix l) :
    InCarried l (ofParts lo sq) :=
  ofParts_lt (carried_fits l) lo h

theorem inHMsgCarried_ofParts (lo : BitVec HMSG_CARRY_RAW_BITS) {sq : Nat} (h : sq < HMSG_CARRY_SQ_RADIX) :
    InHMsgCarried (ofParts lo sq) :=
  ofParts_lt hmsgCarried_fits lo h

theorem hi_lt_of_inStep1 {x : Node} (h : InStep1 x) : x.toNat / 2 ^ 121 < 137 :=
  (Nat.div_lt_iff_lt_mul (by positivity)).mpr h

theorem hi_lt_of_inChain {x : Node} (h : InChain x) : x.toNat / 2 ^ 122 < 66 :=
  (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by unfold InChain CHAIN_RADIX at h; omega)

theorem hi_lt_of_inMerkle {x : Node} (h : InMerkle x) : x.toNat / 2 ^ 121 < 66 :=
  (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by unfold InMerkle MERKLE_RADIX at h; omega)

theorem hi_lt_of_inCarried {l : Nat} {x : Node} (h : InCarried l x) :
    x.toNat / 2 ^ htCarryRawBits l < htCarrySqRadix l :=
  (Nat.div_lt_iff_lt_mul (by positivity)).mpr h

theorem hi_lt_of_inHMsgCarried {x : Node} (h : InHMsgCarried x) :
    x.toNat / 2 ^ HMSG_CARRY_RAW_BITS < HMSG_CARRY_SQ_RADIX :=
  (Nat.div_lt_iff_lt_mul (by positivity)).mpr h

/-! #### HT `auth[l][0]` B1 carry helpers -/

def auth0Carry (l : Nat) (x : Node) : Nat :=
  (x.toNat / 2 ^ htCarryRawBits l) % htCarryT l

def auth0Sq (l : Nat) (x : Node) : Nat :=
  (x.toNat / 2 ^ htCarryRawBits l) / htCarryT l

def auth0Strip (l : Nat) (x : Node) : Node :=
  ofParts (x.setWidth (htCarryRawBits l)) (auth0Sq l x)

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
  have hbound : w.toNat % 2 ^ htCarryRawBits l +
      (carry + htCarryT l * (w.toNat / 2 ^ htCarryRawBits l)) * 2 ^ htCarryRawBits l < MERKLE_RADIX := by
    rw [← htCarryMaxQ_mul l]
    have h1 : (carry + htCarryT l * (w.toNat / 2 ^ htCarryRawBits l)) * 2 ^ htCarryRawBits l +
        2 ^ htCarryRawBits l ≤ htCarryMaxQ l * 2 ^ htCarryRawBits l := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hq
    omega
  have hlt129 : w.toNat % 2 ^ htCarryRawBits l +
      (carry + htCarryT l * (w.toNat / 2 ^ htCarryRawBits l)) * 2 ^ htCarryRawBits l < 2 ^ 129 :=
    lt_of_lt_of_le hbound (by unfold MERKLE_RADIX; norm_num)
  have hx_nat : (BitVec.ofNat 129 (w.toNat % 2 ^ htCarryRawBits l +
      (carry + htCarryT l * (w.toNat / 2 ^ htCarryRawBits l)) * 2 ^ htCarryRawBits l)).toNat =
      w.toNat % 2 ^ htCarryRawBits l +
      (carry + htCarryT l * (w.toNat / 2 ^ htCarryRawBits l)) * 2 ^ htCarryRawBits l := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt129]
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

/-! #### `H_msg` Joint `X49` top-tree carry helpers (`auth[3][8]` = Merkle slot `39`) -/

def auth38Carry (x : Node) : Nat :=
  (x.toNat / 2 ^ HMSG_CARRY_RAW_BITS) % HMSG_CARRY_T

def auth38Sq (x : Node) : Nat :=
  (x.toNat / 2 ^ HMSG_CARRY_RAW_BITS) / HMSG_CARRY_T

def auth38Strip (x : Node) : Node :=
  ofParts (x.setWidth HMSG_CARRY_RAW_BITS) (auth38Sq x)

def auth38Reconstruct (w : Node) (carry : Nat) : Option Node :=
  let rb := HMSG_CARRY_RAW_BITS
  let lo := w.toNat % 2 ^ rb
  let sq := w.toNat / 2 ^ rb
  let q := carry + HMSG_CARRY_T * sq
  if q < HMSG_CARRY_MAX_Q then some (BitVec.ofNat 129 (lo + q * 2 ^ rb)) else none

/-- Target `H_msg` carry function given top-tree children `L3_top = (top0, top1)`. -/
def l3TopCarryFn (top0 top1 : Node) (leaf3 : Nat) : Nat :=
  auth38Carry (if leaf3 < 256 then top1 else top0)

theorem auth38Carry_lt (x : Node) : auth38Carry x < HMSG_CARRY_T :=
  Nat.mod_lt _ hmsgCarryT_pos

theorem l3TopCarryFn_lt (top0 top1 : Node) (lf : Nat) : l3TopCarryFn top0 top1 lf < HMSG_CARRY_T :=
  auth38Carry_lt _

theorem auth38Sq_lt {x : Node} (hx : InMerkle x) : auth38Sq x < HMSG_CARRY_SQ_RADIX := by
  unfold auth38Sq
  rw [Nat.div_lt_iff_lt_mul hmsgCarryT_pos]
  have hq : x.toNat / 2 ^ HMSG_CARRY_RAW_BITS < HMSG_CARRY_MAX_Q := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), hmsgCarryMaxQ_mul]
    exact hx
  have hle := hmsgCarryMaxQ_le_prod
  rw [Nat.mul_comm] at hle
  exact lt_of_lt_of_le hq hle

theorem inHMsgCarried_auth38Strip {x : Node} (hx : InMerkle x) : InHMsgCarried (auth38Strip x) :=
  inHMsgCarried_ofParts _ (auth38Sq_lt hx)

theorem auth38Reconstruct_strip {x : Node} (hx : InMerkle x) :
    auth38Reconstruct (auth38Strip x) (auth38Carry x) = some x := by
  unfold auth38Reconstruct auth38Strip
  dsimp only
  have hsq : auth38Sq x < HMSG_CARRY_SQ_RADIX := auth38Sq_lt hx
  have hto := ofParts_toNat hmsgCarried_fits (x.setWidth HMSG_CARRY_RAW_BITS) hsq
  have hlo : (ofParts (x.setWidth HMSG_CARRY_RAW_BITS) (auth38Sq x)).toNat % 2 ^ HMSG_CARRY_RAW_BITS =
      x.toNat % 2 ^ HMSG_CARRY_RAW_BITS := by
    rw [hto, Nat.add_mul_mod_self_right, BitVec.toNat_setWidth, Nat.mod_mod]
  have hdiv : (ofParts (x.setWidth HMSG_CARRY_RAW_BITS) (auth38Sq x)).toNat / 2 ^ HMSG_CARRY_RAW_BITS =
      auth38Sq x := ofParts_hi hmsgCarried_fits _ hsq
  have hq_eq : auth38Carry x + HMSG_CARRY_T * auth38Sq x = x.toNat / 2 ^ HMSG_CARRY_RAW_BITS := by
    unfold auth38Carry auth38Sq; exact Nat.mod_add_div _ _
  have hq_lt : x.toNat / 2 ^ HMSG_CARRY_RAW_BITS < HMSG_CARRY_MAX_Q := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), hmsgCarryMaxQ_mul]; exact hx
  rw [hlo, hdiv, hq_eq, if_pos hq_lt]
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_add_div', Nat.mod_eq_of_lt x.isLt]

theorem auth38Reconstruct_spec {w x : Node} {carry : Nat}
    (_hw : InHMsgCarried w) (hc : carry < HMSG_CARRY_T) (h : auth38Reconstruct w carry = some x) :
    InMerkle x ∧ auth38Strip x = w ∧ auth38Carry x = carry := by
  unfold auth38Reconstruct at h; dsimp only at h
  split_ifs at h with hq
  injection h with hx; subst hx
  have hrb : 0 < 2 ^ HMSG_CARRY_RAW_BITS := by positivity
  have hlo_lt : w.toNat % 2 ^ HMSG_CARRY_RAW_BITS < 2 ^ HMSG_CARRY_RAW_BITS := Nat.mod_lt _ hrb
  have hbound : w.toNat % 2 ^ HMSG_CARRY_RAW_BITS +
      (carry + HMSG_CARRY_T * (w.toNat / 2 ^ HMSG_CARRY_RAW_BITS)) * 2 ^ HMSG_CARRY_RAW_BITS < MERKLE_RADIX := by
    rw [← hmsgCarryMaxQ_mul]
    have h1 : (carry + HMSG_CARRY_T * (w.toNat / 2 ^ HMSG_CARRY_RAW_BITS)) * 2 ^ HMSG_CARRY_RAW_BITS +
        2 ^ HMSG_CARRY_RAW_BITS ≤ HMSG_CARRY_MAX_Q * 2 ^ HMSG_CARRY_RAW_BITS := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hq
    omega
  have hlt129 : w.toNat % 2 ^ HMSG_CARRY_RAW_BITS +
      (carry + HMSG_CARRY_T * (w.toNat / 2 ^ HMSG_CARRY_RAW_BITS)) * 2 ^ HMSG_CARRY_RAW_BITS < 2 ^ 129 :=
    lt_of_lt_of_le hbound (by unfold MERKLE_RADIX; norm_num)
  have hx_nat : (BitVec.ofNat 129 (w.toNat % 2 ^ HMSG_CARRY_RAW_BITS +
      (carry + HMSG_CARRY_T * (w.toNat / 2 ^ HMSG_CARRY_RAW_BITS)) * 2 ^ HMSG_CARRY_RAW_BITS)).toNat =
      w.toNat % 2 ^ HMSG_CARRY_RAW_BITS +
      (carry + HMSG_CARRY_T * (w.toNat / 2 ^ HMSG_CARRY_RAW_BITS)) * 2 ^ HMSG_CARRY_RAW_BITS := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt129]
  have hdiv : (BitVec.ofNat 129 (w.toNat % 2 ^ HMSG_CARRY_RAW_BITS +
      (carry + HMSG_CARRY_T * (w.toNat / 2 ^ HMSG_CARRY_RAW_BITS)) * 2 ^ HMSG_CARRY_RAW_BITS)).toNat /
      2 ^ HMSG_CARRY_RAW_BITS = carry + HMSG_CARRY_T * (w.toNat / 2 ^ HMSG_CARRY_RAW_BITS) := by
    rw [hx_nat, Nat.add_mul_div_right _ _ hrb, Nat.div_eq_of_lt hlo_lt, Nat.zero_add]
  have hmod : (BitVec.ofNat 129 (w.toNat % 2 ^ HMSG_CARRY_RAW_BITS +
      (carry + HMSG_CARRY_T * (w.toNat / 2 ^ HMSG_CARRY_RAW_BITS)) * 2 ^ HMSG_CARRY_RAW_BITS)).toNat %
      2 ^ HMSG_CARRY_RAW_BITS = w.toNat % 2 ^ HMSG_CARRY_RAW_BITS := by
    rw [hx_nat, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlo_lt]
  refine ⟨?_, ?_, ?_⟩
  · unfold InMerkle; rw [hx_nat]; exact hbound
  · unfold auth38Strip auth38Sq
    rw [hdiv, Nat.add_mul_div_left _ _ hmsgCarryT_pos, Nat.div_eq_of_lt hc, Nat.zero_add]
    have hsw : (BitVec.ofNat 129 (w.toNat % 2 ^ HMSG_CARRY_RAW_BITS +
        (carry + HMSG_CARRY_T * (w.toNat / 2 ^ HMSG_CARRY_RAW_BITS)) * 2 ^ HMSG_CARRY_RAW_BITS)).setWidth
        HMSG_CARRY_RAW_BITS = w.setWidth HMSG_CARRY_RAW_BITS := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hmod]
    rw [hsw]; exact ofParts_split w
  · unfold auth38Carry
    rw [hdiv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]

/-- Strip carried auth nodes of a layer-`l` auth list for wire storage:
    strips `auth[l][0]` on all layers, and ALSO strips `auth[3][8]` (index 8) on layer 3. -/
def htAuthStrip (l : Nat) (auth : List Node) : List Node :=
  match auth with
  | [] => []
  | a0 :: rest =>
      if l = 3 then
        auth0Strip 3 a0 :: (rest.take 7 ++ (match rest.drop 7 with | a8 :: tail => auth38Strip a8 :: tail | [] => []))
      else auth0Strip l a0 :: rest

/-- Replace Merkle slot `39` (`auth[3][8]`) in `ParsedSig` with its reconstructed full node `a38`. -/
def withAuth38 (p : ParsedSig) (a38 : Node) : ParsedSig :=
  { p with merkle := fun k => if k.val = HMSG_CARRY_SLOT then a38 else p.merkle k }

/-! ### `SMALL` mixed-radix digits & Merkle slot indexing -/

/-- Index in `SMALL` (`0..183`) of Merkle slot `k < 40`:
    carried slots `3,12,21,31` go to `4..7`, `H_msg` carried slot `39` goes to `8`,
    the remaining `35` non-carried slots go in order to `149..183`. -/
def merkleSmallIdx (k : Nat) : Nat :=
  if k = 3 then 4
  else if k = 12 then 5
  else if k = 21 then 6
  else if k = 31 then 7
  else if k = 39 then 8
  else if k < 3 then 149 + k
  else if k < 12 then 149 + k - 1
  else if k < 21 then 149 + k - 2
  else if k < 31 then 149 + k - 3
  else 149 + k - 4

/-- Non-carried Merkle slot (`0..38`, avoiding `3, 12, 21, 31, 39`) for `j < 35`. -/
def nonCarriedMerkleSlot (j : Nat) : Nat :=
  if j < 3 then j
  else if j < 11 then j + 1
  else if j < 19 then j + 2
  else if j < 28 then j + 3
  else j + 4

/-- Radix of `SMALL` digit `i` (`184` digits: `4` counters, `4` HT `sq`, `1` `sq38`, `12` base-`137`, `163` base-`66`). -/
def smallRadixAt (i : Nat) : Nat :=
  if i < D_LAYERS then htMaxCtr i
  else if i < 8 then htCarrySqRadix (i - 4)
  else if i = 8 then HMSG_CARRY_SQ_RADIX
  else if i < 21 then STEP1_HI
  else WIRE_HI

def smallRadices : List Nat := List.ofFn fun i : Fin 184 => smallRadixAt i.val

/-- `SMALL` digit `i` of `p`: counters, `4` HT `sq`, `1` `sq38`, `12` step-1 `hi`, `128` chain `hi`, `35` non-carried Merkle `hi`. -/
def smallDigitAt (p : ParsedSig) (i : Nat) : Nat :=
  if h : i < D_LAYERS then p.ctrsHt ⟨i, h⟩
  else if hsq : i < 8 then
    let l := i - 4
    let k := htAuthBase l
    if hk : k < MERKLE_SLOTS then (p.merkle ⟨k, hk⟩).toNat / 2 ^ htCarryRawBits l else 0
  else if h8 : i = 8 then
    (p.merkle ⟨HMSG_CARRY_SLOT, by decide⟩).toNat / 2 ^ HMSG_CARRY_RAW_BITS
  else if h1 : i < 21 then (p.step1 ⟨i - 9, by unfold STEP1_SLOTS; omega⟩).toNat / 2 ^ 121
  else if h2 : i < 149 then (p.chains ⟨i - 21, by unfold CHAIN_SLOTS; omega⟩).toNat / 2 ^ 122
  else if h3 : i < 184 then
    let k := nonCarriedMerkleSlot (i - 149)
    if hk : k < MERKLE_SLOTS then (p.merkle ⟨k, hk⟩).toNat / 2 ^ 121 else 0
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
  · exact htMaxCtr_pos _
  · exact htCarrySqRadix_pos _
  · decide
  · decide
  · decide

private theorem htAuthBase_carry (l : Nat) (hl : l < 4) :
    htAuthBase l < MERKLE_SLOTS ∧ merkleCarryLayer (htAuthBase l) = some l := by
  have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> decide

private theorem nonCarried_spec (j : Nat) (hj : j < 35) :
    nonCarriedMerkleSlot j < MERKLE_SLOTS ∧ merkleCarryLayer (nonCarriedMerkleSlot j) = none ∧
      nonCarriedMerkleSlot j ≠ HMSG_CARRY_SLOT := by
  have hall : (List.range 35).all (fun n =>
      decide (nonCarriedMerkleSlot n < MERKLE_SLOTS ∧ merkleCarryLayer (nonCarriedMerkleSlot n) = none ∧
        nonCarriedMerkleSlot n ≠ HMSG_CARRY_SLOT)) = true := by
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
      by_cases heq8 : i = 8
      · rw [dif_pos heq8, if_pos heq8]
        have hmi := hmk ⟨HMSG_CARRY_SLOT, by decide⟩
        unfold InMerkleSlot at hmi
        have hnone : merkleCarryLayer HMSG_CARRY_SLOT = none := by decide
        rw [hnone, if_pos rfl] at hmi
        exact hi_lt_of_inHMsgCarried hmi
      · rw [dif_neg heq8, if_neg heq8]
        unfold STEP1_HI WIRE_HI
        by_cases h21 : i < 21
        · rw [dif_pos h21, if_pos h21]; exact hi_lt_of_inStep1 (hs _)
        · rw [dif_neg h21, if_neg h21]
          by_cases h149 : i < 149
          · rw [dif_pos h149]; exact hi_lt_of_inChain (hch _)
          · rw [dif_neg h149, dif_pos hi']
            obtain ⟨hk, hcl, hne39⟩ := nonCarried_spec (i - 149) (by omega)
            dsimp only
            rw [dif_pos hk]
            have h1 := hmk ⟨nonCarriedMerkleSlot (i - 149), hk⟩
            have hmi : InMerkle (p.merkle ⟨nonCarriedMerkleSlot (i - 149), hk⟩) := by
              have aux : ∀ {k : Nat} {x : Node}, InMerkleSlot k x → merkleCarryLayer k = none →
                  k ≠ HMSG_CARRY_SLOT → InMerkle x := by
                intro k x hx hnone hne; unfold InMerkleSlot at hx; rw [hnone, if_neg hne] at hx; exact hx
              exact aux h1 hcl hne39
            exact hi_lt_of_inMerkle hmi

theorem smallOf_lt {p : ParsedSig} (hp : Encodable p) : smallOf p < 2 ^ 1184 :=
  lt_of_lt_of_le (FracCodec.encode_lt (valid_smallDigits hp)) smallRadices_prod_lt.le

/-! ### Bit layout (`1` zero pad bit at bit `23103`), `encodeSig`, `decodeSig` -/

/-- Merkle slot `k < 40` owning signature bit `i ∈ [18346, 23103)`. -/
def merkleSlotOfBit (i : Nat) : Nat :=
  if i < 18709 then (i - 18346) / 121
  else if i < 18810 then 3
  else if i < 19778 then 4 + (i - 18810) / 121
  else if i < 19879 then 12
  else if i < 20847 then 13 + (i - 19879) / 121
  else if i < 20954 then 21
  else if i < 22043 then 22 + (i - 20954) / 121
  else if i < 22150 then 31
  else if i < 22997 then 32 + (i - 22150) / 121
  else 39

/-- Closed-form O(1) expression for `merkleBitOff k` (`k ≤ 40`). -/
def merkleBitOffFast (k : Nat) : Nat :=
  if k ≤ 3 then 18346 + 121 * k
  else if k ≤ 12 then 18810 + 121 * (k - 4)
  else if k ≤ 21 then 19879 + 121 * (k - 13)
  else if k ≤ 31 then 20954 + 121 * (k - 22)
  else if k ≤ 39 then 22150 + 121 * (k - 32)
  else 23103

private theorem merkleRawBits_eq (k : Nat) :
    merkleRawBits k = if k = 3 ∨ k = 12 then 101 else if k = 21 ∨ k = 31 then 107
      else if k = 39 then 106 else 121 := by
  unfold merkleRawBits merkleCarryLayer htCarryRawBits HMSG_CARRY_SLOT HMSG_CARRY_RAW_BITS MERKLE_WIRE_LO
  by_cases h3 : k = 3
  · subst h3; rfl
  · by_cases h12 : k = 12
    · subst h12; rfl
    · by_cases h21 : k = 21
      · subst h21; rfl
      · by_cases h31 : k = 31
        · subst h31; rfl
        · by_cases h39 : k = 39
          · subst h39; rfl
          · have : (match k with | 3 => some 0 | 12 => some 1 | 21 => some 2 | 31 => some 3 | _ => none) = none := by
              split <;> first | rfl | contradiction
            simp [h3, h12, h21, h31, h39]

set_option maxRecDepth 2000 in
private theorem merkleBitOff_eq_fast (k : Nat) (hk : k ≤ MERKLE_SLOTS) :
    merkleBitOff k = merkleBitOffFast k := by
  have hall : (List.range (MERKLE_SLOTS + 1)).all (fun n => decide (merkleBitOff n = merkleBitOffFast n)) = true := by
    decide +kernel
  have hmem : k ∈ List.range (MERKLE_SLOTS + 1) := List.mem_range.mpr (by omega)
  exact of_decide_eq_true (List.all_eq_true.mp hall k hmem)

private theorem merkleBitOff_bounds (k : Fin MERKLE_SLOTS) :
    BIT_MERKLE_LO ≤ merkleBitOff k.val ∧ merkleBitOff k.val + merkleRawBits k.val ≤ BIT_PAD := by
  have hk := k.isLt; unfold MERKLE_SLOTS at hk
  rw [merkleBitOff_eq_fast k.val (by unfold MERKLE_SLOTS; omega), merkleRawBits_eq]
  unfold merkleBitOffFast BIT_MERKLE_LO BIT_PAD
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
      have hj' : j < 101 := by split_ifs at hj <;> omega
      have hbo : merkleBitOffFast 3 = 18709 := by decide
      rw [hbo]; unfold merkleSlotOfBit; rw [if_neg (by omega), if_pos (by omega)]
    · by_cases c2 : kv < 12
      · have hj' : j < 121 := by split_ifs at hj <;> omega
        have hbo : merkleBitOffFast kv = 18810 + 121 * (kv - 4) := by
          unfold merkleBitOffFast; rw [if_neg (by omega), if_pos (by omega)]
        rw [hbo]; unfold merkleSlotOfBit; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; omega
      · by_cases c3 : kv = 12
        · subst c3
          have hj' : j < 101 := by split_ifs at hj <;> omega
          have hbo : merkleBitOffFast 12 = 19778 := by decide
          rw [hbo]; unfold merkleSlotOfBit
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
        · by_cases c4 : kv < 21
          · have hj' : j < 121 := by split_ifs at hj <;> omega
            have hbo : merkleBitOffFast kv = 19879 + 121 * (kv - 13) := by
              unfold merkleBitOffFast; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
            rw [hbo]; unfold merkleSlotOfBit
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]; omega
          · by_cases c5 : kv = 21
            · subst c5
              have hj' : j < 107 := by split_ifs at hj <;> omega
              have hbo : merkleBitOffFast 21 = 20847 := by decide
              rw [hbo]; unfold merkleSlotOfBit
              rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
                  if_neg (by omega), if_pos (by omega)]
            · by_cases c6 : kv < 31
              · have hj' : j < 121 := by split_ifs at hj <;> omega
                have hbo : merkleBitOffFast kv = 20954 + 121 * (kv - 22) := by
                  unfold merkleBitOffFast; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
                rw [hbo]; unfold merkleSlotOfBit
                rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
                    if_neg (by omega), if_neg (by omega), if_pos (by omega)]; omega
              · by_cases c7 : kv = 31
                · subst c7
                  have hj' : j < 107 := by split_ifs at hj <;> omega
                  have hbo : merkleBitOffFast 31 = 22043 := by decide
                  rw [hbo]; unfold merkleSlotOfBit
                  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
                      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
                · by_cases c8 : kv < 39
                  · have hj' : j < 121 := by split_ifs at hj <;> omega
                    have hbo : merkleBitOffFast kv = 22150 + 121 * (kv - 32) := by
                      unfold merkleBitOffFast
                      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
                    rw [hbo]; unfold merkleSlotOfBit
                    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
                        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
                    omega
                  · have h39 : kv = 39 := by omega
                    subst h39
                    have hj' : j < 106 := by split_ifs at hj <;> omega
                    have hbo : merkleBitOffFast 39 = 22997 := by decide
                    rw [hbo]; unfold merkleSlotOfBit
                    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
                        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

private theorem merkleSlotOfBit_spec (i : Nat) (hlo : BIT_MERKLE_LO ≤ i) (hhi : i < BIT_PAD) :
    let k := merkleSlotOfBit i
    k < MERKLE_SLOTS ∧ merkleBitOff k ≤ i ∧ i < merkleBitOff k + merkleRawBits k := by
  unfold BIT_MERKLE_LO at hlo; unfold BIT_PAD at hhi
  dsimp only
  have hgo : ∀ (k : Nat), k < 40 → merkleSlotOfBit i = k →
      merkleBitOffFast k ≤ i ∧ i < merkleBitOffFast k + merkleRawBits k →
      merkleSlotOfBit i < MERKLE_SLOTS ∧ merkleBitOff (merkleSlotOfBit i) ≤ i ∧
        i < merkleBitOff (merkleSlotOfBit i) + merkleRawBits (merkleSlotOfBit i) := by
    intro k hk heq hbd
    rw [heq, merkleBitOff_eq_fast k (by unfold MERKLE_SLOTS; omega)]
    exact ⟨hk, hbd⟩
  by_cases h1 : i < 18709
  · set k := (i - 18346) / 121
    have hk : k < 3 := by omega
    have heq : merkleSlotOfBit i = k := by unfold merkleSlotOfBit; rw [if_pos h1]
    apply hgo k (by omega) heq
    have hbo : merkleBitOffFast k = 18346 + 121 * k := by unfold merkleBitOffFast; split_ifs <;> omega
    have hrb : merkleRawBits k = 121 := by rw [merkleRawBits_eq]; split_ifs <;> omega
    rw [hbo, hrb]; omega
  · by_cases h2 : i < 18810
    · have heq : merkleSlotOfBit i = 3 := by unfold merkleSlotOfBit; rw [if_neg h1, if_pos h2]
      apply hgo 3 (by omega) heq; unfold merkleBitOffFast; rw [merkleRawBits_eq]; simp; omega
    · by_cases h3 : i < 19778
      · set k := 4 + (i - 18810) / 121
        have hk : 4 ≤ k ∧ k < 12 := by omega
        have heq : merkleSlotOfBit i = k := by unfold merkleSlotOfBit; rw [if_neg h1, if_neg h2, if_pos h3]
        apply hgo k (by omega) heq
        have hbo : merkleBitOffFast k = 18810 + 121 * (k - 4) := by unfold merkleBitOffFast; split_ifs <;> omega
        have hrb : merkleRawBits k = 121 := by rw [merkleRawBits_eq]; split_ifs <;> omega
        rw [hbo, hrb]; omega
      · by_cases h4 : i < 19879
        · have heq : merkleSlotOfBit i = 12 := by unfold merkleSlotOfBit; rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4]
          apply hgo 12 (by omega) heq; unfold merkleBitOffFast; rw [merkleRawBits_eq]; simp; omega
        · by_cases h5 : i < 20847
          · set k := 13 + (i - 19879) / 121
            have hk : 13 ≤ k ∧ k < 21 := by omega
            have heq : merkleSlotOfBit i = k := by unfold merkleSlotOfBit; rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h5]
            apply hgo k (by omega) heq
            have hbo : merkleBitOffFast k = 19879 + 121 * (k - 13) := by unfold merkleBitOffFast; split_ifs <;> omega
            have hrb : merkleRawBits k = 121 := by rw [merkleRawBits_eq]; split_ifs <;> omega
            rw [hbo, hrb]; omega
          · by_cases h6 : i < 20954
            · have heq : merkleSlotOfBit i = 21 := by unfold merkleSlotOfBit; rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_pos h6]
              apply hgo 21 (by omega) heq; unfold merkleBitOffFast; rw [merkleRawBits_eq]; simp; omega
            · by_cases h7 : i < 22043
              · set k := 22 + (i - 20954) / 121
                have hk : 22 ≤ k ∧ k < 31 := by omega
                have heq : merkleSlotOfBit i = k := by unfold merkleSlotOfBit; rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_pos h7]
                apply hgo k (by omega) heq
                have hbo : merkleBitOffFast k = 20954 + 121 * (k - 22) := by unfold merkleBitOffFast; split_ifs <;> omega
                have hrb : merkleRawBits k = 121 := by rw [merkleRawBits_eq]; split_ifs <;> omega
                rw [hbo, hrb]; omega
              · by_cases h8 : i < 22150
                · have heq : merkleSlotOfBit i = 31 := by unfold merkleSlotOfBit; rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_pos h8]
                  apply hgo 31 (by omega) heq; unfold merkleBitOffFast; rw [merkleRawBits_eq]; simp; omega
                · by_cases h9 : i < 22997
                  · set k := 32 + (i - 22150) / 121
                    have hk : 32 ≤ k ∧ k < 39 := by omega
                    have heq : merkleSlotOfBit i = k := by unfold merkleSlotOfBit; rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_neg h8, if_pos h9]
                    apply hgo k (by omega) heq
                    have hbo : merkleBitOffFast k = 22150 + 121 * (k - 32) := by unfold merkleBitOffFast; split_ifs <;> omega
                    have hrb : merkleRawBits k = 121 := by rw [merkleRawBits_eq]; split_ifs <;> omega
                    rw [hbo, hrb]; omega
                  · have heq : merkleSlotOfBit i = 39 := by unfold merkleSlotOfBit; rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_neg h8, if_neg h9]
                    apply hgo 39 (by omega) heq; unfold merkleBitOffFast; rw [merkleRawBits_eq]; simp; omega

/-- Bit `i` of the canonical 2,888-byte signature (`1` zero pad bit at `23103`). -/
def sigBit (p : ParsedSig) (i : Nat) : Bool :=
  if i < 1184 then (smallOf p).testBit i
  else if i < 2636 then
    let k := (i - 1184) / 121
    if hk : k < STEP1_SLOTS then (p.step1 ⟨k, hk⟩).getLsbD ((i - 1184) % 121) else false
  else if i < 2730 then p.r.getLsbD (i - 2636)
  else if i < 18346 then
    let k := (i - 2730) / 122
    if hk : k < CHAIN_SLOTS then (p.chains ⟨k, hk⟩).getLsbD ((i - 2730) % 122) else false
  else if i < 23103 then
    let k := merkleSlotOfBit i
    if hk : k < MERKLE_SLOTS then (p.merkle ⟨k, hk⟩).getLsbD (i - merkleBitOff k) else false
  else false

def encodeSig (p : ParsedSig) : Bytes S_BYTES :=
  bitVecOfFn (8 * S_BYTES) (sigBit p)

/-- Decode a 2,888-byte signature (`1` zero pad bit at `23103`); rejects pad bit `1` and `SMALL ≥ ∏ radices`. -/
def decodeSig (sig : Bytes S_BYTES) : Option ParsedSig :=
  if sig.getLsbD BIT_PAD then none
  else match FracCodec.decodeChecked smallRadices (sig.extractLsb' 0 1184).toNat with
  | none => none
  | some ds => some {
      r := sig.extractLsb' 2636 94
      ctrsHt := fun l => ds.getD l.val 0
      step1 := fun k => slotOfParts (sig.extractLsb' (1184 + 121 * k.val) 121) (ds.getD (9 + k.val) 0)
      chains := fun k => chainOfParts (sig.extractLsb' (2730 + 122 * k.val) 122) (ds.getD (21 + k.val) 0)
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
      (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hj)))).symm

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
  have hpad : (encodeSig p).getLsbD BIT_PAD = false := by
    rw [getLsbD_encodeSig _ _ (by unfold BIT_PAD S_BYTES; decide)]
    rfl
  simp only [hpad, Bool.false_eq_true, ↓reduceIte]
  rw [extract_small hp, smallOf, FracCodec.decodeChecked_encode (valid_smallDigits hp)]
  dsimp only
  congr 1
  apply ParsedSig.ext'
  · apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [BitVec.getLsbD_extractLsb', getLsbD_encodeSig _ _ (by unfold S_BYTES; omega)]
    simp [hj, sigBit, show ¬ (2636 + j < 1184) by omega, show ¬ (2636 + j < 2636) by omega,
      show 2636 + j < 2730 by omega]
  · funext l
    show (smallDigits p).getD l.val 0 = p.ctrsHt l
    rw [getD_smallDigits (by have := l.isLt; unfold D_LAYERS at this; omega)]
    simp [smallDigitAt, l.isLt]
  · funext k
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
    simp only [smallDigitAt, D_LAYERS, show ¬ (9 + k.val < 4) by omega, show ¬ (9 + k.val < 8) by omega,
      show 9 + k.val ≠ 8 by omega, show 9 + k.val < 21 by omega, ↓reduceDIte, show 9 + k.val - 9 = k.val by omega]
    exact ofParts_split _
  · funext k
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
    simp only [smallDigitAt, D_LAYERS, show ¬ (21 + k.val < 4) by omega, show ¬ (21 + k.val < 8) by omega,
      show 21 + k.val ≠ 8 by omega, show ¬ (21 + k.val < 21) by omega, show 21 + k.val < 149 by omega,
      ↓reduceDIte, show 21 + k.val - 21 = k.val by omega]
    exact ofParts_split _
  · funext k
    show ofParts _ _ = p.merkle k
    obtain ⟨hlo, hhi⟩ := merkleBitOff_bounds k
    have he : (encodeSig p).extractLsb' (merkleBitOff k.val) (merkleRawBits k.val) =
        (p.merkle k).setWidth (merkleRawBits k.val) := by
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      rw [BitVec.getLsbD_extractLsb', getLsbD_encodeSig _ _ (by unfold BIT_PAD S_BYTES at *; omega),
        BitVec.getLsbD_setWidth]
      simp only [hj, decide_true, Bool.true_and]
      unfold sigBit
      unfold BIT_MERKLE_LO at hlo; unfold BIT_PAD at hhi
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      dsimp only
      rw [merkleSlotOfBit_inv k j hj, dif_pos k.isLt, show merkleBitOff k.val + j - merkleBitOff k.val = j by omega]
    rw [he, getD_smallDigits (merkleSmallIdx_lt k), smallDigitAt_merkleSmallIdx]
    exact ofParts_split _

private theorem decodeSig_fields {sig : Bytes S_BYTES} {p : ParsedSig} (h : decodeSig sig = some p) :
    sig.getLsbD BIT_PAD = false ∧
    ∃ ds, FracCodec.decodeChecked smallRadices (sig.extractLsb' 0 1184).toNat = some ds ∧
      p.r = sig.extractLsb' 2636 94 ∧
      (∀ l : Fin D_LAYERS, p.ctrsHt l = ds.getD l.val 0) ∧
      (∀ k : Fin STEP1_SLOTS, p.step1 k = slotOfParts (sig.extractLsb' (1184 + 121 * k.val) 121) (ds.getD (9 + k.val) 0)) ∧
      (∀ k : Fin CHAIN_SLOTS, p.chains k = chainOfParts (sig.extractLsb' (2730 + 122 * k.val) 122) (ds.getD (21 + k.val) 0)) ∧
      (∀ k : Fin MERKLE_SLOTS, p.merkle k =
        ofParts (sig.extractLsb' (merkleBitOff k.val) (merkleRawBits k.val)) (ds.getD (merkleSmallIdx k.val) 0)) := by
  unfold decodeSig at h
  cases hpad : sig.getLsbD BIT_PAD with
  | true => rw [hpad] at h; simp at h
  | false =>
    simp only [hpad, Bool.false_eq_true, ↓reduceIte] at h
    cases hc : FracCodec.decodeChecked smallRadices (sig.extractLsb' 0 1184).toNat with
    | none => rw [hc] at h; cases h
    | some ds =>
      rw [hc] at h; injection h with hp; subst hp
      exact ⟨rfl, ds, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

private theorem decoded_digits_lt {v : Nat} {ds : List Nat}
    (h : FracCodec.decodeChecked smallRadices v = some ds) :
    ds.length = 184 ∧ FracCodec.encode smallRadices ds = v ∧
      (∀ i < 184, ds.getD i 0 < smallRadixAt i) ∧
      (∀ i, 4 ≤ i → i < 8 → ds.getD i 0 < htCarrySqRadix (i - 4)) ∧
      ds.getD 8 0 < HMSG_CARRY_SQ_RADIX ∧
      (∀ i, 9 ≤ i → i < 21 → ds.getD i 0 < 137) ∧
      (∀ i, 21 ≤ i → i < 184 → ds.getD i 0 < 66) := by
  obtain ⟨henc, hval⟩ := FracCodec.encode_of_decodeChecked h
  rw [valid_iff_getD] at hval
  have hlen : ds.length = 184 := by rw [smallRadices, List.length_ofFn] at hval; exact hval.1
  have hlt : ∀ i < 184, ds.getD i 0 < smallRadixAt i := fun i hi => by
    have := hval.2 i (by omega)
    rwa [smallRadices, getD_ofFn' _ hi] at this
  refine ⟨hlen, henc, hlt, ?_, ?_, ?_, ?_⟩
  · intro i h1 h2
    have := hlt i (by omega)
    unfold smallRadixAt D_LAYERS at this
    rwa [if_neg (by omega), if_pos (by omega)] at this
  · have := hlt 8 (by decide)
    unfold smallRadixAt D_LAYERS at this
    simpa using this
  · intro i h1 h2
    have := hlt i (by omega)
    unfold smallRadixAt D_LAYERS STEP1_HI at this
    rwa [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)] at this
  · intro i h1 h2
    have := hlt i (by omega)
    unfold smallRadixAt D_LAYERS WIRE_HI at this
    rwa [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)] at this

private theorem merkleSmallIdx_nonCarried (j : Nat) (hj : j < 35) :
    merkleSmallIdx (nonCarriedMerkleSlot j) = 149 + j ∧ merkleRawBits (nonCarriedMerkleSlot j) = 121 := by
  have hall : (List.range 35).all (fun n =>
      decide (merkleSmallIdx (nonCarriedMerkleSlot n) = 149 + n ∧
        merkleRawBits (nonCarriedMerkleSlot n) = 121)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hall j (List.mem_range.mpr hj))

private theorem merkleSmallIdx_htAuthBase (l : Nat) (hl : l < 4) :
    merkleSmallIdx (htAuthBase l) = 4 + l ∧ merkleRawBits (htAuthBase l) = htCarryRawBits l := by
  have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> decide

private theorem merkle_slot_fits (k : Fin MERKLE_SLOTS) :
    smallRadixAt (merkleSmallIdx k.val) * 2 ^ merkleRawBits k.val ≤ 2 ^ 129 := by
  have hall : (List.range MERKLE_SLOTS).all (fun n =>
      decide (smallRadixAt (merkleSmallIdx n) * 2 ^ merkleRawBits n ≤ 2 ^ 129)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hall k.val (List.mem_range.mpr k.isLt))

theorem encodeSig_of_decodeSig {sig : Bytes S_BYTES} {p : ParsedSig}
    (h : decodeSig sig = some p) : encodeSig p = sig := by
  obtain ⟨hpad, ds, hds, hr, hc, hs1, hch, hmk⟩ := decodeSig_fields h
  obtain ⟨hlen, henc, hdlt, hsq, hsq38, hslo, hhi⟩ := decoded_digits_lt hds
  have hdig : smallDigits p = ds := by
    apply List.ext_getElem (by rw [smallDigits, List.length_ofFn, hlen])
    intro i hi1 hi2
    have hi' : i < 184 := by omega
    have hL : (smallDigits p)[i]'hi1 = smallDigitAt p i := by simp only [smallDigits, List.getElem_ofFn]
    have hR : ds[i] = ds.getD i 0 := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2]; rfl
    rw [hL, hR]
    unfold smallDigitAt
    by_cases h4 : i < D_LAYERS
    · rw [dif_pos h4, hc]
    · rw [dif_neg h4]; unfold D_LAYERS at h4
      by_cases h8 : i < 8
      · rw [dif_pos h8]
        obtain ⟨hk, _⟩ := htAuthBase_carry (i - 4) (by omega)
        obtain ⟨hidx, hrb⟩ := merkleSmallIdx_htAuthBase (i - 4) (by omega)
        rw [dif_pos hk, hmk]
        dsimp only
        rw [hidx, show 4 + (i - 4) = i by omega]
        have hof := ofParts_hi (k := merkleRawBits (htAuthBase (i - 4))) (H := htCarrySqRadix (i - 4))
          (by rw [hrb]; exact carried_fits _)
          (sig.extractLsb' (merkleBitOff (htAuthBase (i - 4))) (merkleRawBits (htAuthBase (i - 4))))
          (hsq i (by omega) h8)
        have hden : 2 ^ merkleRawBits (htAuthBase (i - 4)) = 2 ^ htCarryRawBits (i - 4) := congrArg (2 ^ ·) hrb
        rw [hden] at hof
        exact hof
      · rw [dif_neg h8]
        by_cases heq8 : i = 8
        · subst heq8
          rw [dif_pos rfl, hmk]
          have hidx : merkleSmallIdx HMSG_CARRY_SLOT = 8 := by decide
          have hrb : merkleRawBits HMSG_CARRY_SLOT = HMSG_CARRY_RAW_BITS := by decide
          dsimp only
          rw [hidx]
          have hof := ofParts_hi (k := merkleRawBits HMSG_CARRY_SLOT) (H := HMSG_CARRY_SQ_RADIX)
            (by rw [hrb]; exact hmsgCarried_fits)
            (sig.extractLsb' (merkleBitOff HMSG_CARRY_SLOT) (merkleRawBits HMSG_CARRY_SLOT))
            hsq38
          have hden : 2 ^ merkleRawBits HMSG_CARRY_SLOT = 2 ^ HMSG_CARRY_RAW_BITS := congrArg (2 ^ ·) hrb
          rw [hden] at hof
          exact hof
        · rw [dif_neg heq8]
          by_cases h21 : i < 21
          · rw [dif_pos h21, hs1]
            dsimp only
            rw [show 9 + (i - 9) = i by omega]
            exact ofParts_hi slot_fits _ (hslo i (by omega) h21)
          · rw [dif_neg h21]
            by_cases h149 : i < 149
            · rw [dif_pos h149, hch]
              dsimp only
              rw [show 21 + (i - 21) = i by omega]
              exact ofParts_hi chain_fits _ (hhi i (by omega) hi')
            · rw [dif_neg h149, dif_pos hi']
              obtain ⟨hk, _, _⟩ := nonCarried_spec (i - 149) (by omega)
              obtain ⟨hidx, hrb⟩ := merkleSmallIdx_nonCarried (i - 149) (by omega)
              rw [dif_pos hk, hmk]
              dsimp only
              rw [hidx, show 149 + (i - 149) = i by omega]
              have hof := ofParts_hi (k := merkleRawBits (nonCarriedMerkleSlot (i - 149))) (H := 66)
                (by rw [hrb]; exact merkle_fits)
                (sig.extractLsb' (merkleBitOff (nonCarriedMerkleSlot (i - 149)))
                  (merkleRawBits (nonCarriedMerkleSlot (i - 149))))
                (hhi i (by omega) hi')
              have hden : 2 ^ merkleRawBits (nonCarriedMerkleSlot (i - 149)) = 2 ^ 121 := congrArg (2 ^ ·) hrb
              rw [hden] at hof
              exact hof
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
      exact congrArg sig.getLsbD (by omega)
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
          exact congrArg sig.getLsbD (by omega)
        · rw [if_neg h4]
          by_cases h5 : i < 23103
          · rw [if_pos h5]
            obtain ⟨hk, hlo, hhi_b⟩ := merkleSlotOfBit_spec i (by unfold BIT_MERKLE_LO; omega) (by unfold BIT_PAD; omega)
            simp only [dif_pos hk, hmk]
            let kf : Fin MERKLE_SLOTS := ⟨merkleSlotOfBit i, hk⟩
            have hj : i - merkleBitOff kf.val < merkleRawBits kf.val := by
              change i - merkleBitOff (merkleSlotOfBit i) < merkleRawBits (merkleSlotOfBit i); omega
            rw [ofParts_getLsbD (merkle_slot_fits kf) _ (hdlt _ (merkleSmallIdx_lt kf)) hj,
              BitVec.getLsbD_extractLsb']
            simp only [hj, decide_true, Bool.true_and]
            exact congrArg sig.getLsbD (by change merkleBitOff (merkleSlotOfBit i) + (i - merkleBitOff (merkleSlotOfBit i)) = i; omega)
          · rw [if_neg h5]
            have hiPad : i = BIT_PAD := by unfold BIT_PAD; omega
            rw [hiPad, hpad]

theorem decodeSig_inj {s1 s2 : Bytes S_BYTES} {p : ParsedSig}
    (h1 : decodeSig s1 = some p) (h2 : decodeSig s2 = some p) : s1 = s2 := by
  rw [← encodeSig_of_decodeSig h1, encodeSig_of_decodeSig h2]

theorem decodeSig_encodable {sig : Bytes S_BYTES} {p : ParsedSig}
    (h : decodeSig sig = some p) : Encodable p := by
  obtain ⟨_, ds, hds, _, hc, hs1, hch, hmk⟩ := decodeSig_fields h
  obtain ⟨_, _, hdlt, _, _, hslo, hhi⟩ := decoded_digits_lt hds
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
        | none => if k.val = HMSG_CARRY_SLOT then HMSG_CARRY_SQ_RADIX * 2 ^ HMSG_CARRY_RAW_BITS else MERKLE_RADIX := by
      have hall : (List.range MERKLE_SLOTS).all (fun n =>
        decide (smallRadixAt (merkleSmallIdx n) * 2 ^ merkleRawBits n =
          match merkleCarryLayer n with
          | some l => htCarrySqRadix l * 2 ^ htCarryRawBits l
          | none => if n = HMSG_CARRY_SLOT then HMSG_CARRY_SQ_RADIX * 2 ^ HMSG_CARRY_RAW_BITS else MERKLE_RADIX)) = true := by
        decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp hall k.val (List.mem_range.mpr k.isLt))
    rw [heq] at hlt
    unfold InMerkleSlot
    cases hm : merkleCarryLayer k.val with
    | some l => rw [hm] at hlt; exact hlt
    | none =>
      rw [hm] at hlt
      split_ifs at hlt ⊢ <;> exact hlt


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
  ctrsHt := fun l => ctrs.getD l.val 0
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
    exact congrArg (fun n => List.getD fts n 0) (by omega)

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
  exact congrArg (fun n => List.getD s1s n 0) (by omega)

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
  exact congrArg (fun n => List.getD oths n 0) (by omega)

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
  exact congrArg (fun n => List.getD auths n 0) (by omega)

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


/-! ### `withAuth38` projections -/

theorem bgsNodesOf_withAuth38 (p : ParsedSig) (a38 : Node) :
    bgsNodesOf (withAuth38 p a38) = bgsNodesOf p := by
  funext k
  unfold bgsNodesOf withAuth38 HMSG_CARRY_SLOT
  split_ifs with h1 h2 h3
  · rfl
  · rfl
  · dsimp only; rw [if_neg (by omega)]
  · rfl

theorem htStep1Of_withAuth38 (p : ParsedSig) (a38 : Node) (l : Nat) :
    htStep1Of (withAuth38 p a38) l = htStep1Of p l := rfl

theorem htOthersOf_withAuth38 (p : ParsedSig) (a38 : Node) (l : Nat) :
    htOthersOf (withAuth38 p a38) l = htOthersOf p l := rfl

theorem htAuthOf_withAuth38_lt3 (p : ParsedSig) (a38 : Node) {l : Nat} (hl : l < 3) :
    htAuthOf (withAuth38 p a38) l = htAuthOf p l := by
  unfold htAuthOf withAuth38 HMSG_CARRY_SLOT
  apply List.map_congr_left
  intro i hi
  have hi' := List.mem_range.mp hi
  have hlt39 : htAuthBase l + i < 39 := by
    have : l = 0 ∨ l = 1 ∨ l = 2 := by omega
    rcases this with rfl | rfl | rfl <;> (simp [htAuthBase, htHeight] at hi' ⊢; omega)
  split_ifs with h
  · dsimp only; rw [if_neg (by omega)]
  · rfl

theorem htAuthOf_withAuth38_3 (p : ParsedSig) (a38 : Node) :
    htAuthOf (withAuth38 p a38) 3 = (htAuthOf p 3).take 8 ++ [a38] := by
  apply List.ext_getElem
  · simp [htAuthOf, htHeight]
  · intro i h1 h2
    have hi9 : i < 9 := by simpa [htAuthOf, htHeight] using h1
    have hlt40 : 31 + i < MERKLE_SLOTS := by unfold MERKLE_SLOTS; omega
    by_cases hi8 : i < 8
    · rw [List.getElem_append_left (by simp [htAuthOf, htHeight, List.length_take]; omega),
        List.getElem_take]
      simp only [htAuthOf, withAuth38, htAuthBase, htHeight, HMSG_CARRY_SLOT,
        List.getElem_map, List.getElem_range, hlt40, ↓reduceDIte, show 31 + i ≠ 39 by omega, ↓reduceIte]
    · have hi : i = 8 := by omega
      subst hi
      rw [List.getElem_append_right (by simp [htAuthOf, htHeight, List.length_take])]
      simp [htAuthOf, withAuth38, htAuthBase, htHeight, HMSG_CARRY_SLOT, MERKLE_SLOTS, List.length_take]

end ShrincsGolfCandidate.Bgs4.Scheme
