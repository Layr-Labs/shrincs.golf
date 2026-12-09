import ShrincsGolfCandidate.M167_2832.Params
import ShrincsGolfCandidate.M167_2832.FracCodec
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Canonical 4-Region 2,802-Byte Signature Codec (`M167_2832`, CHAMP_A)

Layout (`S = 2,802 B`, `R_BITS = 96`, `LO_A = 112`, `N_STEP1 = 9`, `N_CHAINS = 124`, `SMALL`):
- **Region 0** (`0..2,513 B`, bits `0..20,104`):
  - `133` chain-like nodes (`9` step1 + `124` regular chains) × 15 B (`lo120`), bits `0..15,960`,
  - `37` uncarried Merkle nodes (`4` BGS top + `9+9+8+7` HT auth) × 14 B (`lo112`), bits `15,960..20,104`.
- **Region 1** (`2,513..2,578 B`, bits `20,104..20,624`):
  - `5` carried Merkle remainders (`auth_top_rem`, `auth0_rem[0..3]`) × 13 B (`lo104`).
- **Region 2** (`2,578..2,606 B`, bits `20,624..20,848`):
  - `r` (`r[0..96)`, 12 B raw) + `mid128` (16 B, bit 120 of `chainLike[0..127]`).
- **Region 3** (`2,606..2,802 B`, bits `20,848..22,416`):
  - `SMALL` (196 B = 1,568 bits), mixed-radix encoding of `180` small digits (`smallRadList`,
    including `mid5` mod 32 at index 9; `r` is stored raw in Region 2).
-/

namespace ShrincsGolfCandidate.M167_2832

open ShrincsGolf

/-- Wire signature type (`2,802` bytes = `22,416` bits). -/
abbrev Sig := Bytes S_BYTES

/-! ### Bit-level `BitVec` constructor helper -/

def bitVecOfFn : (n : Nat) → (Nat → Bool) → BitVec n
  | 0, _ => 0#0
  | n + 1, f => BitVec.cons (f n) (bitVecOfFn n f)

theorem getLsbD_bitVecOfFn (n : Nat) (f : Nat → Bool) (i : Nat) (hi : i < n) :
    (bitVecOfFn n f).getLsbD i = f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [bitVecOfFn, BitVec.getLsbD_cons]
    by_cases h : i = n
    · subst h; simp
    · simp [h, ih (by omega)]

private theorem toNat_extractLsb'_zero {n m : Nat} (x : BitVec n) (_hm : m ≤ n) :
    (x.extractLsb' 0 m).toNat = x.toNat % 2 ^ m := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [BitVec.testBit_toNat, BitVec.getLsbD_extractLsb', Nat.testBit_mod_two_pow]
  by_cases hk : k < m
  · simp [hk, BitVec.testBit_toNat]
  · simp [hk]

/-! ### Structured Signature & Canonical Encodability -/

structure ParsedSig where
  r          : RVal
  rHt        : Fin 4 → Nat
  authTopRem : Nat
  auth0Rem   : Fin 4 → Nat
  step1      : Fin N_STEP1 → Node
  chains     : Fin N_CHAINS → Node
  merkle     : Fin N_MERKLE_UNCARRY → Node
  deriving DecidableEq

/-- Unified accessor over the `133` chain-like nodes (`0..8` step1, `9..132` regular chains). -/
def ParsedSig.chainLike (p : ParsedSig) (i : Fin N_CHAIN_LIKE) : Node :=
  if h : i.val < N_STEP1 then p.step1 ⟨i.val, h⟩
  else p.chains ⟨i.val - N_STEP1, by have := i.isLt; unfold N_STEP1 N_CHAINS N_CHAIN_LIKE at *; omega⟩

/-- Unified accessor over the `5` carried remainders (`0` = `authTopRem`, `1..4` = `auth0Rem`). -/
def ParsedSig.carryRem (p : ParsedSig) (c : Fin N_CARRY_TOTAL) : Nat :=
  if h : c.val = 0 then p.authTopRem
  else p.auth0Rem ⟨c.val - 1, by have := c.isLt; unfold N_CARRY_TOTAL at *; omega⟩

/-- Canonical encodability invariant matching the exact range of `decodeSig`. -/
def Encodable (p : ParsedSig) : Prop :=
  (∀ l : Fin 4, p.rHt l < htMaxCtr l.val) ∧
  p.authTopRem < AUTH_TOP_HI_RADIX * 2 ^ 104 ∧
  (∀ l : Fin 4, p.auth0Rem l < htAuth0HiRadix l.val * 2 ^ 104) ∧
  (∀ i : Fin N_STEP1, InStep1 (p.step1 i)) ∧
  (∀ i : Fin N_CHAINS, InChain (p.chains i)) ∧
  (∀ j : Fin N_MERKLE_UNCARRY, InMerkle (wireMerkleExtra j.val) (p.merkle j))

/-! ### Top-Tree (`b_omit_top = 1`) and HT Layer-0 Carry Stripping / Reconstruction -/

def authTopStrip (nd : Node) : Nat × Nat :=
  ((nd.toNat / 2) / HMSG_T_MSG, (nd.toNat / 2) % HMSG_T_MSG)

def authTopReconstruct (rem carry : Nat) : Option Node :=
  let v := 2 * (rem * HMSG_T_MSG + carry)
  if v < MERKLE_RADIX authTopExtra then some (BitVec.ofNat 129 v) else none

def auth0Strip (l : Nat) (nd : Node) : Nat × Nat :=
  (nd.toNat / htCarryT l, nd.toNat % htCarryT l)

def auth0Reconstruct (l rem carry : Nat) : Option Node :=
  let v := rem * htCarryT l + carry
  if v < htAuth0Radix l then some (BitVec.ofNat 129 v) else none

theorem authTopStrip_rem_lt {nd : Node} (h : InMerkle authTopExtra nd) :
    (authTopStrip nd).1 < AUTH_TOP_HI_RADIX * 2 ^ 104 := by
  change nd.toNat < 11520 * 2 ^ 112 at h
  change (nd.toNat / 2) / 96800 < 16 * 2 ^ 104
  omega

theorem authTopStrip_carry_lt (nd : Node) : (authTopStrip nd).2 < HMSG_T_MSG :=
  Nat.mod_lt _ (by decide)

theorem node_or_one_toNat_of_even {nd : Node} (heven : nd.toNat % 2 = 0) :
    (nd ||| 1#129).toNat = nd.toNat + 1 := by
  rw [BitVec.toNat_or]
  change nd.toNat ||| 1 = nd.toNat + 1
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_or]
  cases k with
  | zero =>
    simp only [Nat.testBit_zero, decide_true, Bool.or_true]
    have : (nd.toNat + 1) % 2 = 1 := by omega
    simp [this]
  | succ j =>
    have h1 : (1 : Nat).testBit (j + 1) = false :=
      Nat.testBit_lt_two_pow (by have h2 : 2 ≤ 2 ^ (j + 1) := Nat.le_self_pow (Nat.succ_ne_zero j) 2; omega)
    rw [h1, Bool.or_false, Nat.testBit_succ, Nat.testBit_succ]
    congr 1; omega

theorem authTopReconstruct_inMerkle {rem carry : Nat} {nd : Node}
    (h : authTopReconstruct rem carry = some nd) : InMerkle authTopExtra nd := by
  unfold authTopReconstruct at h
  dsimp only at h
  split_ifs at h with hlt
  cases h
  change (BitVec.ofNat 129 _).toNat < MERKLE_RADIX authTopExtra
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans hlt (lt_trans (merkleRadix_lt _) (by decide)))]
  exact hlt

theorem authTopReconstruct_even {rem carry : Nat} {nd : Node}
    (h : authTopReconstruct rem carry = some nd) : nd.toNat % 2 = 0 := by
  unfold authTopReconstruct at h
  dsimp only at h
  split_ifs at h with hlt
  cases h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans hlt (lt_trans (merkleRadix_lt _) (by decide)))]
  omega

theorem authTopReconstruct_odd_toNat {rem carry : Nat} {nd : Node}
    (h : authTopReconstruct rem carry = some nd) : (nd ||| 1#129).toNat = nd.toNat + 1 :=
  node_or_one_toNat_of_even (authTopReconstruct_even h)

theorem authTopReconstruct_odd_inMerkle {rem carry : Nat} {nd : Node}
    (h : authTopReconstruct rem carry = some nd) : InMerkle authTopExtra (nd ||| 1#129) := by
  have hlt : nd.toNat < MERKLE_RADIX authTopExtra := authTopReconstruct_inMerkle h
  have hev := authTopReconstruct_even h
  have hodd := authTopReconstruct_odd_toNat h
  change (nd ||| 1#129).toNat < 11520 * 2 ^ 112
  change nd.toNat < 11520 * 2 ^ 112 at hlt
  omega

theorem authTopReconstruct_strip {nd : Node} (h : InMerkle authTopExtra nd) :
    ∃ nd0 : Node,
      authTopReconstruct (authTopStrip nd).1 (authTopStrip nd).2 = some nd0 ∧
      (nd = nd0 ∨ nd = nd0 ||| 1#129) := by
  refine ⟨BitVec.ofNat 129 (2 * (nd.toNat / 2)), ?_, ?_⟩
  · unfold authTopReconstruct authTopStrip
    dsimp only
    have hrec : (nd.toNat / 2) / HMSG_T_MSG * HMSG_T_MSG + (nd.toNat / 2) % HMSG_T_MSG = nd.toNat / 2 := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
    change nd.toNat < MERKLE_RADIX authTopExtra at h
    have hle : 2 * (nd.toNat / 2) < MERKLE_RADIX authTopExtra := by omega
    rw [hrec, if_pos hle]
  · have hlt129 : 2 * (nd.toNat / 2) < 2 ^ 129 := lt_of_le_of_lt (by omega) nd.isLt
    have hnd0 : (BitVec.ofNat 129 (2 * (nd.toNat / 2))).toNat = 2 * (nd.toNat / 2) := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt129]
    by_cases hev : nd.toNat % 2 = 0
    · left; apply BitVec.eq_of_toNat_eq; rw [hnd0]; omega
    · right; apply BitVec.eq_of_toNat_eq
      rw [node_or_one_toNat_of_even (by rw [hnd0]; omega), hnd0]; omega

theorem authTopReconstruct_strip_eq_even {rem carry : Nat} {nd : Node}
    (hc : carry < HMSG_T_MSG) (h : authTopReconstruct rem carry = some nd) :
    (authTopStrip nd).1 = rem ∧ (authTopStrip nd).2 = carry := by
  unfold authTopReconstruct at h; dsimp only at h
  split_ifs at h with hlt
  cases h
  have hlt129 : 2 * (rem * HMSG_T_MSG + carry) < 2 ^ 129 :=
    lt_trans hlt (lt_trans (merkleRadix_lt _) (by decide))
  have htn : (BitVec.ofNat 129 (2 * (rem * HMSG_T_MSG + carry))).toNat / 2 = rem * HMSG_T_MSG + carry := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt129]; omega
  unfold authTopStrip; rw [htn]
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt hc, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]

theorem authTopReconstruct_strip_eq_odd {rem carry : Nat} {nd : Node}
    (hc : carry < HMSG_T_MSG) (h : authTopReconstruct rem carry = some nd) :
    (authTopStrip (nd ||| 1#129)).1 = rem ∧ (authTopStrip (nd ||| 1#129)).2 = carry := by
  have hodd := authTopReconstruct_odd_toNat h
  have hev := authTopReconstruct_even h
  have hdiv : (nd ||| 1#129).toNat / 2 = nd.toNat / 2 := by omega
  have he := authTopReconstruct_strip_eq_even hc h
  unfold authTopStrip at he ⊢
  rw [hdiv]
  exact he

theorem auth0Strip_rem_lt {l : Nat} (hl : l < 4) {nd : Node} (h : InMerkle (htLeafExtra l) nd) :
    (auth0Strip l nd).1 < htAuth0HiRadix l * 2 ^ 104 := by
  unfold auth0Strip
  rcases l with _ | _ | _ | _ | k
  · change nd.toNat < 17280 * 2 ^ 112 at h; change nd.toNat / 56317 < 79 * 2 ^ 104; omega
  · change nd.toNat < 17280 * 2 ^ 112 at h; change nd.toNat / 56317 < 79 * 2 ^ 104; omega
  · change nd.toNat < 17280 * 2 ^ 112 at h; change nd.toNat / 57177 < 78 * 2 ^ 104; omega
  · change nd.toNat < 17280 * 2 ^ 112 at h; change nd.toNat / 56317 < 79 * 2 ^ 104; omega
  · omega

theorem auth0Strip_carry_lt (l : Nat) (nd : Node) : (auth0Strip l nd).2 < htCarryT l :=
  Nat.mod_lt _ (htCarryT_pos l)

theorem auth0Reconstruct_strip (l : Nat) {nd : Node} (h : InMerkle (htLeafExtra l) nd) :
    auth0Reconstruct l (auth0Strip l nd).1 (auth0Strip l nd).2 = some nd := by
  unfold auth0Reconstruct auth0Strip
  dsimp only
  have hrec : nd.toNat / htCarryT l * htCarryT l + nd.toNat % htCarryT l = nd.toNat := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
  change nd.toNat < MERKLE_RADIX (htLeafExtra l) at h
  rw [← htAuth0Radix_eq] at h
  rw [hrec, if_pos h]
  congr 1; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt nd.isLt]

theorem auth0Reconstruct_inMerkle {l rem carry : Nat} {nd : Node}
    (h : auth0Reconstruct l rem carry = some nd) : InMerkle (htLeafExtra l) nd := by
  unfold auth0Reconstruct at h
  dsimp only at h
  split_ifs at h with hlt
  rw [htAuth0Radix_eq] at hlt
  cases h
  change (BitVec.ofNat 129 _).toNat < MERKLE_RADIX (htLeafExtra l)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans hlt (lt_trans (merkleRadix_lt _) (by decide)))]
  exact hlt

/-! ### `SMALL` 180-Digit Mixed-Radix Table -/

def smallRadList : List Nat :=
  [htMaxCtr 0, htMaxCtr 1, htMaxCtr 2, htMaxCtr 3,
   AUTH_TOP_HI_RADIX,
   htAuth0HiRadix 0, htAuth0HiRadix 1, htAuth0HiRadix 2, htAuth0HiRadix 3,
   32]
  ++ (List.replicate N_STEP1 HI_1
  ++ (List.replicate N_CHAINS HI_A
  ++ (List.finRange N_MERKLE_UNCARRY).map fun j => mHi (wireMerkleExtra j.val)))

theorem smallRadList_length : smallRadList.length = SMALL_DIGITS := by
  unfold smallRadList
  simp only [List.length_append, List.length_replicate, List.length_map, List.length_finRange, List.length_cons, List.length_nil,
    N_STEP1, N_CHAINS, N_MERKLE_UNCARRY, SMALL_DIGITS]

theorem smallRadList_prod_eq :
    smallRadList.prod =
      585580 * 780773 * 1070068 * 1288276 * 16 * 79 * 79 * 78 * 79 * 32 *
      143 ^ 9 * 135 ^ 124 * (17280 ^ 23 * 11520 ^ 14) := by
  unfold smallRadList
  have hM : ((List.finRange N_MERKLE_UNCARRY).map fun j => mHi (wireMerkleExtra j.val)).prod =
      17280 ^ 23 * 11520 ^ 14 := by
    decide +kernel
  rw [List.prod_append, List.prod_append, List.prod_append, List.prod_replicate, List.prod_replicate, hM]
  change (585580 * (780773 * (1070068 * (1288276 * (16 * (79 * (79 * (78 * (79 * (32 * 1)))))))))) *
      (143 ^ 9 * (135 ^ 124 * (17280 ^ 23 * 11520 ^ 14))) = _
  ring

theorem smallRadList_prod_lt : smallRadList.prod < 2 ^ (8 * SMALL_BYTES) := by
  rw [smallRadList_prod_eq]
  unfold SMALL_BYTES
  -- 143^9 * 135^124 * 17280^23 * 11520^14 * head < 2^1568 (0.126 bits of slack): exact check via `decide +kernel`
  decide +kernel

/-! ### Bit-Exact 4-Region Packing & Unpacking (`Sig = BitVec 22416`) -/

abbrev BIT_OFF_R1    : Nat := 8 * REGION0_BYTES                         -- 20104
abbrev BIT_OFF_R2    : Nat := 8 * (REGION0_BYTES + REGION1_BYTES)       -- 20624
abbrev BIT_OFF_MID   : Nat := BIT_OFF_R2 + R_BITS                       -- 20720
abbrev BIT_OFF_SMALL : Nat := BIT_OFF_R2 + 8 * REGION2_BYTES            -- 20848
abbrev SMALL_BITS    : Nat := 8 * SMALL_BYTES                           -- 1568

theorem bit_offsets_total : BIT_OFF_SMALL + SMALL_BITS = 8 * S_BYTES := by decide

/-- Helper for `FracCodec.valid` over append / replicate. -/
private theorem valid_append {rs1 rs2 xs1 xs2 : List Nat}
    (h1 : FracCodec.valid rs1 xs1 = true) (h2 : FracCodec.valid rs2 xs2 = true) :
    FracCodec.valid (rs1 ++ rs2) (xs1 ++ xs2) = true := by
  induction rs1 generalizing xs1 with
  | nil =>
    cases xs1 with
    | nil => exact h2
    | cons _ _ => simp [FracCodec.valid] at h1
  | cons r rs ih =>
    cases xs1 with
    | nil => simp [FracCodec.valid] at h1
    | cons x xs =>
      obtain ⟨hx, hrest⟩ := FracCodec.valid_cons.mp h1
      exact FracCodec.valid_cons.mpr ⟨hx, ih hrest⟩

private theorem valid_replicate_finRange {n rad : Nat} {f : Fin n → Nat} (hf : ∀ i, f i < rad) :
    FracCodec.valid (List.replicate n rad) ((List.finRange n).map f) = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.finRange_succ, List.map_cons, List.map_map]
    exact FracCodec.valid_cons.mpr ⟨hf 0, ih (fun i => hf i.succ)⟩

private theorem valid_map_finRange {n : Nat} {rad f : Fin n → Nat} (hf : ∀ i, f i < rad i) :
    FracCodec.valid ((List.finRange n).map rad) ((List.finRange n).map f) = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.finRange_succ, List.map_cons, List.map_cons, List.map_map, List.map_map]
    exact FracCodec.valid_cons.mpr ⟨hf 0, ih (fun i => hf i.succ)⟩

private theorem valid_getD_lt {rs xs : List Nat} (h : FracCodec.valid rs xs = true) :
    ∀ k < rs.length, xs.getD k 0 < rs.getD k 0 := by
  induction rs generalizing xs with
  | nil => intro k hk; simp at hk
  | cons r rs ih =>
    cases xs with
    | nil => simp [FracCodec.valid] at h
    | cons x xs =>
      obtain ⟨hx, hrest⟩ := FracCodec.valid_cons.mp h
      intro k hk
      cases k with
      | zero => exact hx
      | succ k' => exact ih hrest k' (by simpa using hk)

/-- Extract the 180 mixed-radix small digits from a `ParsedSig`. -/
def smallDigitsOf (p : ParsedSig) : List Nat :=
  let mid5 : Nat :=
    ∑ k ∈ Finset.range 5,
      if hk : k < 5 then
        if (p.chains ⟨119 + k, by unfold N_CHAINS; omega⟩).getLsbD 120 then 2 ^ k else 0
      else 0
  let dHead : List Nat :=
    [p.rHt 0, p.rHt 1, p.rHt 2, p.rHt 3,
     p.authTopRem / 2 ^ 104,
     p.auth0Rem 0 / 2 ^ 104, p.auth0Rem 1 / 2 ^ 104, p.auth0Rem 2 / 2 ^ 104, p.auth0Rem 3 / 2 ^ 104,
     mid5]
  let dStep1  := (List.finRange N_STEP1).map (fun i => (p.step1 i).toNat / 2 ^ 121)
  let dChains := (List.finRange N_CHAINS).map (fun i => (p.chains i).toNat / 2 ^ 121)
  let dMerkle := (List.finRange N_MERKLE_UNCARRY).map (fun j => (p.merkle j).toNat / 2 ^ 112)
  dHead ++ (dStep1 ++ (dChains ++ dMerkle))

theorem smallDigitsOf_valid {p : ParsedSig} (hp : Encodable p) :
    FracCodec.valid smallRadList (smallDigitsOf p) = true := by
  obtain ⟨hrHt, hTop, hAuth0, hStep1, hChains, hMerkle⟩ := hp
  have hmid5 :
      (∑ k ∈ Finset.range 5,
        if hk : k < 5 then
          if (p.chains ⟨119 + k, by unfold N_CHAINS; omega⟩).getLsbD 120 then 2 ^ k else 0
        else 0) < 32 := by
    have hsum : (∑ k ∈ Finset.range 5,
        if hk : k < 5 then
          if (p.chains ⟨119 + k, by unfold N_CHAINS; omega⟩).getLsbD 120 then 2 ^ k else 0
        else 0) ≤
        ∑ k ∈ Finset.range 5, 2 ^ k := by
      apply Finset.sum_le_sum; intro k _; split_ifs
      · exact le_rfl
      · exact Nat.zero_le _
      · exact Nat.zero_le _
    have h31 : ∑ k ∈ Finset.range 5, 2 ^ k = 31 := by decide
    omega
  have hHead : FracCodec.valid
      [htMaxCtr 0, htMaxCtr 1, htMaxCtr 2, htMaxCtr 3, AUTH_TOP_HI_RADIX,
       htAuth0HiRadix 0, htAuth0HiRadix 1, htAuth0HiRadix 2, htAuth0HiRadix 3, 32]
      [p.rHt 0, p.rHt 1, p.rHt 2, p.rHt 3, p.authTopRem / 2 ^ 104,
       p.auth0Rem 0 / 2 ^ 104, p.auth0Rem 1 / 2 ^ 104, p.auth0Rem 2 / 2 ^ 104, p.auth0Rem 3 / 2 ^ 104,
       ∑ k ∈ Finset.range 5,
         if hk : k < 5 then
           if (p.chains ⟨119 + k, by unfold N_CHAINS; omega⟩).getLsbD 120 then 2 ^ k else 0
         else 0] = true := by
    refine FracCodec.valid_cons.mpr ⟨hrHt 0,
      FracCodec.valid_cons.mpr ⟨hrHt 1,
      FracCodec.valid_cons.mpr ⟨hrHt 2,
      FracCodec.valid_cons.mpr ⟨hrHt 3,
      FracCodec.valid_cons.mpr ⟨(Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 104)).mpr hTop,
      FracCodec.valid_cons.mpr ⟨(Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 104)).mpr (hAuth0 0),
      FracCodec.valid_cons.mpr ⟨(Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 104)).mpr (hAuth0 1),
      FracCodec.valid_cons.mpr ⟨(Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 104)).mpr (hAuth0 2),
      FracCodec.valid_cons.mpr ⟨(Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 104)).mpr (hAuth0 3),
      FracCodec.valid_cons.mpr ⟨hmid5, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hS1 := valid_replicate_finRange (n := N_STEP1) (rad := HI_1)
    (f := fun i => (p.step1 i).toNat / 2 ^ 121) (fun i => by
      have h := hStep1 i; unfold InStep1 STEP1_RADIX LO_C at h
      exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 121)).mpr h)
  have hCh := valid_replicate_finRange (n := N_CHAINS) (rad := HI_A)
    (f := fun i => (p.chains i).toNat / 2 ^ 121) (fun i => by
      have h := hChains i; unfold InChain CHAIN_RADIX LO_C at h
      exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 121)).mpr h)
  have hMk := valid_map_finRange (n := N_MERKLE_UNCARRY) (rad := fun j => mHi (wireMerkleExtra j.val))
    (f := fun j => (p.merkle j).toNat / 2 ^ 112) (fun j => by
      have h := hMerkle j; unfold InMerkle MERKLE_RADIX LO_A at h
      exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 112)).mpr h)
  unfold smallRadList smallDigitsOf
  exact valid_append hHead (valid_append hS1 (valid_append hCh hMk))

/-- Pack a `ParsedSig` into the canonical 2,802-byte (`22,416`-bit) wire signature. -/
def encodeSig (p : ParsedSig) : Sig :=
  let smallVal := FracCodec.encode smallRadList (smallDigitsOf p)
  bitVecOfFn (8 * S_BYTES) fun k =>
    if h0c : k < 120 * N_CHAIN_LIKE then
      let slot := k / 120
      let bit  := k % 120
      (p.chainLike ⟨slot, by dsimp only [slot]; unfold N_CHAIN_LIKE at *; omega⟩).getLsbD bit
    else if h0m : k < BIT_OFF_R1 then
      let j   := (k - 120 * N_CHAIN_LIKE) / 112
      let bit := (k - 120 * N_CHAIN_LIKE) % 112
      (p.merkle ⟨j, by dsimp only [j]; unfold BIT_OFF_R1 REGION0_BYTES N_CHAIN_LIKE N_MERKLE_UNCARRY at *; omega⟩).getLsbD bit
    else if h1 : k < BIT_OFF_R2 then
      let c   := (k - BIT_OFF_R1) / 104
      let bit := (k - BIT_OFF_R1) % 104
      (p.carryRem ⟨c, by dsimp only [c]; unfold BIT_OFF_R1 BIT_OFF_R2 REGION0_BYTES REGION1_BYTES N_CARRY_TOTAL at *; omega⟩).testBit bit
    else if h2 : k < BIT_OFF_MID then
      p.r.getLsbD (k - BIT_OFF_R2)
    else if h3 : k < BIT_OFF_SMALL then
      (p.chainLike ⟨k - BIT_OFF_MID, by unfold BIT_OFF_MID BIT_OFF_SMALL BIT_OFF_R2 R_BITS REGION2_BYTES N_CHAIN_LIKE at *; omega⟩).getLsbD 120
    else
      smallVal.testBit (k - BIT_OFF_SMALL)

/-- Helper: reconstruct a 129-bit chain/step1 node from `lo120`, `bit120`, and `hiDig`. -/
def mkChainNode (lo120 : BitVec 120) (bit120 : Bool) (hiDig : Nat) : Node :=
  BitVec.ofNat 129 (lo120.toNat + (if bit120 then 2 ^ 120 else 0) + hiDig * 2 ^ 121)

/-- Helper: reconstruct a 129-bit Merkle node from `lo112` and `hiDig`. -/
def mkMerkleNode (lo112 : BitVec 112) (hiDig : Nat) : Node :=
  BitVec.ofNat 129 (lo112.toNat + hiDig * 2 ^ 112)

/-- Assemble a `ParsedSig` from raw bytes and decoded `SMALL` digits. -/
def mkDecodedSig (raw : Sig) (digs : List Nat) : ParsedSig :=
  let d (k : Nat) : Nat := digs.getD k 0
  let mid5 := d 9
  let r : RVal := raw.extractLsb' BIT_OFF_R2 R_BITS
  let rHt : Fin 4 → Nat := fun l => d l.val
  let carryAt (c : Nat) : Nat :=
    (raw.extractLsb' (BIT_OFF_R1 + 104 * c) 104).toNat + d (4 + c) * 2 ^ 104
  let chainAt (i : Nat) : Node :=
    let lo120 := raw.extractLsb' (120 * i) 120
    let b120  := if i < 128 then raw.getLsbD (BIT_OFF_MID + i) else mid5.testBit (i - 128)
    mkChainNode lo120 b120 (d (10 + i))
  let merkleAt (j : Nat) : Node :=
    let lo112 := raw.extractLsb' (120 * N_CHAIN_LIKE + 112 * j) 112
    mkMerkleNode lo112 (d (143 + j))
  { r := r
    rHt := rHt
    authTopRem := carryAt 0
    auth0Rem := fun l => carryAt (l.val + 1)
    step1 := fun i => chainAt i.val
    chains := fun i => chainAt (N_STEP1 + i.val)
    merkle := fun j => merkleAt j.val }

/-- Unpack and canonically validate a 2,802-byte wire signature. -/
def decodeSig (raw : Sig) : Option ParsedSig :=
  let smallVal := (raw.extractLsb' BIT_OFF_SMALL SMALL_BITS).toNat
  match FracCodec.decodeChecked smallRadList smallVal with
  | none => none
  | some digs => some (mkDecodedSig raw digs)

/-! ### Exact Invertibility Proofs (`decodeSig_encodeSig` and `encodeSig_decodeSig`) -/

private theorem testBit_mid6_sum (b : Fin 5 → Bool) (k : Nat) (hk : k < 5) :
    (∑ j ∈ Finset.range 5, if h : j < 5 then if b ⟨j, h⟩ then 2 ^ j else 0 else 0).testBit k =
    b ⟨k, hk⟩ := by
  have hsum : (∑ j ∈ Finset.range 5, if h : j < 5 then if b ⟨j, h⟩ then 2 ^ j else 0 else 0) =
      (if b 0 then 1 else 0) + (if b 1 then 2 else 0) + (if b 2 then 4 else 0) +
      (if b 3 then 8 else 0) + (if b 4 then 16 else 0) := by
    simp [Finset.sum_range_succ]
  rw [hsum]
  have hcases : ∀ (c0 c1 c2 c3 c4 : Bool) (k : Fin 5),
      ((if c0 then 1 else 0) + (if c1 then 2 else 0) + (if c2 then 4 else 0) +
       (if c3 then 8 else 0) + (if c4 then 16 else 0)).testBit k.val =
      match k.val with
      | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | _ => c4 := by
    decide
  have hk' := hcases (b 0) (b 1) (b 2) (b 3) (b 4) ⟨k, hk⟩
  rw [hk']
  interval_cases k <;> rfl

private theorem nat_eq_of_testBit_lt {x y n : Nat} (hx : x < 2 ^ n) (hy : y < 2 ^ n)
    (h : ∀ k < n, x.testBit k = y.testBit k) : x = y := by
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < n
  · exact h k hk
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega))),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) (by omega)))]

private theorem node_reconstruct_chain {nd : Node} (h : nd.toNat < 2 ^ 129) :
    mkChainNode (nd.extractLsb' 0 120) (nd.getLsbD 120) (nd.toNat / 2 ^ 121) = nd := by
  unfold mkChainNode
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  have hlo : (nd.extractLsb' 0 120).toNat = nd.toNat % 2 ^ 120 :=
    toNat_extractLsb'_zero nd (by decide)
  have hb120 : (if nd.getLsbD 120 then 2 ^ 120 else 0) = ((nd.toNat / 2 ^ 120) % 2) * 2 ^ 120 := by
    rw [← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
    have hmod : (nd.toNat / 2 ^ 120) % 2 < 2 := Nat.mod_lt _ (by decide)
    by_cases h1 : (nd.toNat / 2 ^ 120) % 2 = 1
    · rw [h1]; simp
    · have h0 : (nd.toNat / 2 ^ 120) % 2 = 0 := by omega
      rw [h0]; simp
  have hsum : nd.toNat % 2 ^ 120 + ((nd.toNat / 2 ^ 120) % 2) * 2 ^ 120 + (nd.toNat / 2 ^ 121) * 2 ^ 121 = nd.toNat := by
    have hdiv : nd.toNat / 2 ^ 121 = (nd.toNat / 2 ^ 120) / 2 := by
      rw [Nat.div_div_eq_div_mul]; rfl
    rw [hdiv]
    have h1 := Nat.div_add_mod (nd.toNat / 2 ^ 120) 2
    have h2 := Nat.div_add_mod nd.toNat (2 ^ 120)
    have hpow : (2 ^ 121 : Nat) = 2 * 2 ^ 120 := by decide
    rw [hpow]; omega
  rw [hlo, hb120, hsum, Nat.mod_eq_of_lt h]

private theorem node_reconstruct_merkle (nd : Node) :
    mkMerkleNode (nd.extractLsb' 0 112) (nd.toNat / 2 ^ 112) = nd := by
  unfold mkMerkleNode
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  have hlo : (nd.extractLsb' 0 112).toNat = nd.toNat % 2 ^ 112 :=
    toNat_extractLsb'_zero nd (by decide)
  have hrec : nd.toNat % 2 ^ 112 + (nd.toNat / 2 ^ 112) * 2 ^ 112 = nd.toNat := by
    rw [Nat.mul_comm, Nat.add_comm]; exact Nat.div_add_mod _ _
  rw [hlo, hrec, Nat.mod_eq_of_lt nd.isLt]

private theorem smallDigitsOf_getD_0 (p : ParsedSig) : (smallDigitsOf p).getD 0 0 = p.rHt 0 := rfl
private theorem smallDigitsOf_getD_1 (p : ParsedSig) : (smallDigitsOf p).getD 1 0 = p.rHt 1 := rfl
private theorem smallDigitsOf_getD_2 (p : ParsedSig) : (smallDigitsOf p).getD 2 0 = p.rHt 2 := rfl
private theorem smallDigitsOf_getD_3 (p : ParsedSig) : (smallDigitsOf p).getD 3 0 = p.rHt 3 := rfl
private theorem smallDigitsOf_getD_4 (p : ParsedSig) : (smallDigitsOf p).getD 4 0 = p.authTopRem / 2 ^ 104 := rfl
private theorem smallDigitsOf_getD_5 (p : ParsedSig) : (smallDigitsOf p).getD 5 0 = p.auth0Rem 0 / 2 ^ 104 := rfl
private theorem smallDigitsOf_getD_6 (p : ParsedSig) : (smallDigitsOf p).getD 6 0 = p.auth0Rem 1 / 2 ^ 104 := rfl
private theorem smallDigitsOf_getD_7 (p : ParsedSig) : (smallDigitsOf p).getD 7 0 = p.auth0Rem 2 / 2 ^ 104 := rfl
private theorem smallDigitsOf_getD_8 (p : ParsedSig) : (smallDigitsOf p).getD 8 0 = p.auth0Rem 3 / 2 ^ 104 := rfl
private theorem smallDigitsOf_getD_9 (p : ParsedSig) :
    (smallDigitsOf p).getD 9 0 =
      ∑ k ∈ Finset.range 5,
        if hk : k < 5 then
          if (p.chains ⟨119 + k, by unfold N_CHAINS; omega⟩).getLsbD 120 then 2 ^ k else 0
        else 0 := rfl

private theorem smallDigitsOf_getD_step1 (p : ParsedSig) (i : Fin N_STEP1) :
    (smallDigitsOf p).getD (10 + i.val) 0 = (p.step1 i).toNat / 2 ^ 121 := by
  unfold smallDigitsOf
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by simp)]
  simp only [List.length_cons, List.length_nil, show 10 + i.val - 10 = i.val by omega]
  rw [List.getElem?_append_left (by simp [i.isLt]), List.getElem?_eq_getElem (by simp [i.isLt])]
  simp

private theorem smallDigitsOf_getD_chains (p : ParsedSig) (i : Fin N_CHAINS) :
    (smallDigitsOf p).getD (19 + i.val) 0 = (p.chains i).toNat / 2 ^ 121 := by
  unfold smallDigitsOf
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by simp; omega)]
  simp only [List.length_cons, List.length_nil, show 19 + i.val - 10 = 9 + i.val by omega]
  rw [List.getElem?_append_right (by simp [N_STEP1])]
  simp only [List.length_map, List.length_finRange, N_STEP1, show 9 + i.val - 9 = i.val by omega]
  rw [List.getElem?_append_left (by simp [i.isLt]), List.getElem?_eq_getElem (by simp [i.isLt])]
  simp

private theorem smallDigitsOf_getD_merkle (p : ParsedSig) (j : Fin N_MERKLE_UNCARRY) :
    (smallDigitsOf p).getD (143 + j.val) 0 = (p.merkle j).toNat / 2 ^ 112 := by
  unfold smallDigitsOf
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by simp; omega)]
  simp only [List.length_cons, List.length_nil, show 143 + j.val - 10 = 133 + j.val by omega]
  rw [List.getElem?_append_right (by simp [N_STEP1]; omega)]
  simp only [List.length_map, List.length_finRange, N_STEP1, show 133 + j.val - 9 = 124 + j.val by omega]
  rw [List.getElem?_append_right (by simp [N_CHAINS])]
  simp only [List.length_map, List.length_finRange, N_CHAINS, show 124 + j.val - 124 = j.val by omega]
  rw [List.getElem?_eq_getElem (by simp [j.isLt])]
  simp

private theorem testBit_add_mul_two_pow (a b m k : Nat) (hk : k < m) :
    (a + b * 2 ^ m).testBit k = a.testBit k := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  have hm : 2 ^ m = 2 ^ k * 2 ^ (m - k) := by rw [← Nat.pow_add, Nat.add_sub_cancel' (le_of_lt hk)]
  have h2 : 2 ^ (m - k) = 2 * 2 ^ (m - k - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  have hdiv : (a + b * 2 ^ m) / 2 ^ k = a / 2 ^ k + b * (2 * 2 ^ (m - k - 1)) := by
    rw [hm, ← Nat.mul_assoc, Nat.mul_comm b, Nat.mul_assoc,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos k), h2]
  rw [hdiv, Nat.mul_left_comm, Nat.add_mul_mod_self_left]

private theorem decodeSig_of_parts (raw : Sig) (p : ParsedSig)
    (hsmallExt : (raw.extractLsb' BIT_OFF_SMALL SMALL_BITS).toNat = FracCodec.encode smallRadList (smallDigitsOf p))
    (hdec : FracCodec.decodeChecked smallRadList (FracCodec.encode smallRadList (smallDigitsOf p)) = some (smallDigitsOf p))
    (hrEq : raw.extractLsb' BIT_OFF_R2 R_BITS = p.r)
    (hcarryExt : ∀ c : Fin N_CARRY_TOTAL, (raw.extractLsb' (BIT_OFF_R1 + 104 * c.val) 104).toNat = p.carryRem c % 2 ^ 104)
    (hchainLo : ∀ i : Fin N_CHAIN_LIKE, raw.extractLsb' (120 * i.val) 120 = (p.chainLike i).extractLsb' 0 120)
    (hmerkleLo : ∀ j : Fin N_MERKLE_UNCARRY, raw.extractLsb' (120 * N_CHAIN_LIKE + 112 * j.val) 112 = (p.merkle j).extractLsb' 0 112)
    (hchainB120 : ∀ i : Fin N_CHAIN_LIKE,
      (if i.val < 128 then raw.getLsbD (BIT_OFF_MID + i.val)
       else ((smallDigitsOf p).getD 9 0).testBit (i.val - 128)) = (p.chainLike i).getLsbD 120) :
    decodeSig raw = some p := by
  unfold decodeSig
  dsimp only
  rw [hsmallExt, hdec]
  unfold mkDecodedSig
  dsimp only
  apply congrArg some
  have hmk : ∀ (p1 p2 : ParsedSig),
      p1.r = p2.r → p1.rHt = p2.rHt → p1.authTopRem = p2.authTopRem → p1.auth0Rem = p2.auth0Rem →
      p1.step1 = p2.step1 → p1.chains = p2.chains → p1.merkle = p2.merkle → p1 = p2 := by
    rintro ⟨_,_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_,_⟩ rfl rfl rfl rfl rfl rfl rfl; rfl
  apply hmk
  · exact hrEq
  · funext l; dsimp only; fin_cases l <;> simp [smallDigitsOf]
  · dsimp only
    have hc0 := hcarryExt ⟨0, by decide⟩
    simp only [ParsedSig.carryRem, ↓reduceDIte, Nat.mul_zero, Nat.add_zero] at hc0
    rw [Nat.mul_zero, Nat.add_zero, hc0]
    have hd4 : (smallDigitsOf p).getD 4 0 = p.authTopRem / 2 ^ 104 := by simp [smallDigitsOf]
    rw [hd4, Nat.mul_comm, Nat.add_comm, Nat.div_add_mod]
  · funext l; dsimp only
    have hcl := hcarryExt ⟨l.val + 1, by have := l.isLt; unfold N_CARRY_TOTAL; omega⟩
    simp only [ParsedSig.carryRem, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
      Nat.add_sub_cancel] at hcl
    rw [hcl]
    have hdl : (smallDigitsOf p).getD (4 + (l.val + 1)) 0 = p.auth0Rem l / 2 ^ 104 := by
      fin_cases l <;> simp [smallDigitsOf]
    rw [hdl, Nat.mul_comm, Nat.add_comm, Nat.div_add_mod]
  · funext i; dsimp only
    have hlo := hchainLo ⟨i.val, by have := i.isLt; unfold N_STEP1 N_CHAIN_LIKE at *; omega⟩
    have hb  := hchainB120 ⟨i.val, by have := i.isLt; unfold N_STEP1 N_CHAIN_LIKE at *; omega⟩
    simp only [ParsedSig.chainLike, i.isLt, ↓reduceDIte] at hlo hb
    rw [hlo, hb, smallDigitsOf_getD_step1]
    exact node_reconstruct_chain (p.step1 i).isLt
  · funext i; dsimp only
    have hlo := hchainLo ⟨N_STEP1 + i.val, by have := i.isLt; unfold N_STEP1 N_CHAINS N_CHAIN_LIKE at *; omega⟩
    have hb  := hchainB120 ⟨N_STEP1 + i.val, by have := i.isLt; unfold N_STEP1 N_CHAINS N_CHAIN_LIKE at *; omega⟩
    simp only [ParsedSig.chainLike, show ¬ (N_STEP1 + i.val < N_STEP1) by omega, ↓reduceDIte,
      Nat.add_sub_cancel_left] at hlo hb
    rw [hlo, hb, show 10 + (N_STEP1 + i.val) = 19 + i.val by unfold N_STEP1; omega,
      smallDigitsOf_getD_chains]
    exact node_reconstruct_chain (p.chains i).isLt
  · funext j; dsimp only
    rw [hmerkleLo j, smallDigitsOf_getD_merkle]
    exact node_reconstruct_merkle (p.merkle j)

set_option exponentiation.threshold 2048 in
theorem decodeSig_encodeSig {p : ParsedSig} (hp : Encodable p) :
    decodeSig (encodeSig p) = some p := by
  have hval := smallDigitsOf_valid hp
  have hsmallLt : FracCodec.encode smallRadList (smallDigitsOf p) < 2 ^ SMALL_BITS :=
    lt_trans (FracCodec.encode_lt hval) smallRadList_prod_lt
  have hsmallExt : ((encodeSig p).extractLsb' BIT_OFF_SMALL SMALL_BITS).toNat =
      FracCodec.encode smallRadList (smallDigitsOf p) := by
    apply nat_eq_of_testBit_lt (n := SMALL_BITS) (BitVec.isLt _) hsmallLt
    intro k hk
    rw [BitVec.testBit_toNat, BitVec.getLsbD_extractLsb']
    simp only [hk, decide_true, Bool.true_and, encodeSig]
    rw [getLsbD_bitVecOfFn _ _ _ (by unfold BIT_OFF_SMALL SMALL_BITS S_BYTES BIT_OFF_R2 REGION0_BYTES REGION1_BYTES REGION2_BYTES SMALL_BYTES at *; omega)]
    have h0c : ¬ (BIT_OFF_SMALL + k < 120 * N_CHAIN_LIKE) := by unfold BIT_OFF_SMALL BIT_OFF_R2 REGION0_BYTES REGION1_BYTES REGION2_BYTES N_CHAIN_LIKE; omega
    have h0m : ¬ (BIT_OFF_SMALL + k < BIT_OFF_R1) := by unfold BIT_OFF_SMALL BIT_OFF_R1 BIT_OFF_R2 REGION0_BYTES REGION1_BYTES REGION2_BYTES; omega
    have h1 : ¬ (BIT_OFF_SMALL + k < BIT_OFF_R2) := by unfold BIT_OFF_SMALL BIT_OFF_R2 REGION0_BYTES REGION1_BYTES REGION2_BYTES; omega
    have h2 : ¬ (BIT_OFF_SMALL + k < BIT_OFF_MID) := by unfold BIT_OFF_SMALL BIT_OFF_MID BIT_OFF_R2 R_BITS REGION0_BYTES REGION1_BYTES REGION2_BYTES; omega
    have h3 : ¬ (BIT_OFF_SMALL + k < BIT_OFF_SMALL) := by omega
    simp [h0c, h0m, h1, h2, h3]
  have hdec := FracCodec.decodeChecked_encode hval
  have hmid5Bit : ∀ (k : Nat) (hk : k < 5),
      ((smallDigitsOf p).getD 9 0).testBit k =
      (p.chains ⟨119 + k, by unfold N_CHAINS; omega⟩).getLsbD 120 := by
    intro k hk
    have hget9 : (smallDigitsOf p).getD 9 0 =
        ∑ j ∈ Finset.range 5, if h : j < 5 then if (p.chains ⟨119 + j, by unfold N_CHAINS; omega⟩).getLsbD 120 then 2 ^ j else 0 else 0 := rfl
    rw [hget9]
    exact testBit_mid6_sum (fun j => (p.chains ⟨119 + j.val, by have := j.isLt; unfold N_CHAINS; omega⟩).getLsbD 120) k hk
  have hrEq : (encodeSig p).extractLsb' BIT_OFF_R2 R_BITS = p.r := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and, encodeSig]
    rw [getLsbD_bitVecOfFn _ _ _ (by unfold BIT_OFF_R2 R_BITS REGION0_BYTES REGION1_BYTES S_BYTES at *; omega)]
    have h0c : ¬ (BIT_OFF_R2 + k < 120 * N_CHAIN_LIKE) := by unfold BIT_OFF_R2 REGION0_BYTES REGION1_BYTES N_CHAIN_LIKE; omega
    have h0m : ¬ (BIT_OFF_R2 + k < BIT_OFF_R1) := by unfold BIT_OFF_R2 BIT_OFF_R1 REGION0_BYTES REGION1_BYTES; omega
    have h1 : ¬ (BIT_OFF_R2 + k < BIT_OFF_R2) := by omega
    have h2 : BIT_OFF_R2 + k < BIT_OFF_MID := by unfold BIT_OFF_MID; omega
    simp [h0c, h0m, h1, h2]
  have hcarryExt : ∀ c : Fin N_CARRY_TOTAL,
      ((encodeSig p).extractLsb' (BIT_OFF_R1 + 104 * c.val) 104).toNat = p.carryRem c % 2 ^ 104 := by
    intro c
    apply nat_eq_of_testBit_lt (n := 104) (BitVec.isLt _) (Nat.mod_lt _ (by decide))
    intro k hk
    rw [BitVec.testBit_toNat, BitVec.getLsbD_extractLsb', Nat.testBit_mod_two_pow]
    simp only [hk, decide_true, Bool.true_and, encodeSig]
    have hlt2 : BIT_OFF_R1 + 104 * c.val + k < BIT_OFF_R2 := by
      have := c.isLt; unfold BIT_OFF_R1 BIT_OFF_R2 REGION0_BYTES REGION1_BYTES N_CARRY_TOTAL at *; omega
    rw [getLsbD_bitVecOfFn _ _ _ (by unfold BIT_OFF_R2 REGION0_BYTES REGION1_BYTES S_BYTES at *; omega)]
    have h0c : ¬ (BIT_OFF_R1 + 104 * c.val + k < 120 * N_CHAIN_LIKE) := by unfold BIT_OFF_R1 REGION0_BYTES N_CHAIN_LIKE; omega
    have h0m : ¬ (BIT_OFF_R1 + 104 * c.val + k < BIT_OFF_R1) := by omega
    have hdiv : (BIT_OFF_R1 + 104 * c.val + k - BIT_OFF_R1) / 104 = c.val := by omega
    have hmod : (BIT_OFF_R1 + 104 * c.val + k - BIT_OFF_R1) % 104 = k := by omega
    simp only [h0c, h0m, ↓reduceDIte, hlt2, hdiv, hmod]
  have hchainLo : ∀ i : Fin N_CHAIN_LIKE,
      (encodeSig p).extractLsb' (120 * i.val) 120 = (p.chainLike i).extractLsb' 0 120 := by
    intro i; apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and, Nat.zero_add, encodeSig]
    have h0c : 120 * i.val + k < 120 * N_CHAIN_LIKE := by
      have := i.isLt; unfold N_CHAIN_LIKE at *; omega
    rw [getLsbD_bitVecOfFn _ _ _ (by unfold N_CHAIN_LIKE S_BYTES at *; omega)]
    have hdiv : (120 * i.val + k) / 120 = i.val := by omega
    have hmod : (120 * i.val + k) % 120 = k := by omega
    simp only [h0c, ↓reduceDIte, hdiv, hmod]
  have hmerkleLo : ∀ j : Fin N_MERKLE_UNCARRY,
      (encodeSig p).extractLsb' (120 * N_CHAIN_LIKE + 112 * j.val) 112 = (p.merkle j).extractLsb' 0 112 := by
    intro j; apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and, Nat.zero_add, encodeSig]
    have h0c : ¬ (120 * N_CHAIN_LIKE + 112 * j.val + k < 120 * N_CHAIN_LIKE) := by omega
    have h0m : 120 * N_CHAIN_LIKE + 112 * j.val + k < BIT_OFF_R1 := by
      have := j.isLt; unfold BIT_OFF_R1 REGION0_BYTES N_CHAIN_LIKE N_MERKLE_UNCARRY at *; omega
    rw [getLsbD_bitVecOfFn _ _ _ (by unfold BIT_OFF_R1 REGION0_BYTES S_BYTES at *; omega)]
    have hdiv : (120 * N_CHAIN_LIKE + 112 * j.val + k - 120 * N_CHAIN_LIKE) / 112 = j.val := by omega
    have hmod : (120 * N_CHAIN_LIKE + 112 * j.val + k - 120 * N_CHAIN_LIKE) % 112 = k := by omega
    simp only [h0c, h0m, ↓reduceDIte, hdiv, hmod]
  have hchainB120 : ∀ i : Fin N_CHAIN_LIKE,
      (if i.val < 128 then (encodeSig p).getLsbD (BIT_OFF_MID + i.val)
       else ((smallDigitsOf p).getD 9 0).testBit (i.val - 128)) = (p.chainLike i).getLsbD 120 := by
    intro i
    by_cases hi : i.val < 128
    · rw [if_pos hi]; unfold encodeSig
      have h3 : BIT_OFF_MID + i.val < BIT_OFF_SMALL := by
        unfold BIT_OFF_MID BIT_OFF_SMALL BIT_OFF_R2 R_BITS REGION2_BYTES; omega
      rw [getLsbD_bitVecOfFn _ _ _ (by unfold BIT_OFF_SMALL BIT_OFF_R2 REGION0_BYTES REGION1_BYTES REGION2_BYTES S_BYTES at *; omega)]
      have h0c : ¬ (BIT_OFF_MID + i.val < 120 * N_CHAIN_LIKE) := by unfold BIT_OFF_MID BIT_OFF_R2 R_BITS REGION0_BYTES REGION1_BYTES N_CHAIN_LIKE; omega
      have h0m : ¬ (BIT_OFF_MID + i.val < BIT_OFF_R1) := by unfold BIT_OFF_MID BIT_OFF_R2 BIT_OFF_R1 R_BITS REGION0_BYTES REGION1_BYTES; omega
      have h1 : ¬ (BIT_OFF_MID + i.val < BIT_OFF_R2) := by unfold BIT_OFF_MID R_BITS; omega
      have h2 : ¬ (BIT_OFF_MID + i.val < BIT_OFF_MID) := by omega
      simp only [h0c, h0m, h1, h2, h3, ↓reduceDIte, Nat.add_sub_cancel_left]
    · rw [if_neg hi]
      have hlt5 : i.val - 128 < 5 := by have := i.isLt; unfold N_CHAIN_LIKE at *; omega
      rw [hmid5Bit (i.val - 128) hlt5]
      unfold ParsedSig.chainLike
      rw [dif_neg (by unfold N_STEP1; omega)]
      apply congrArg (fun idx => (p.chains idx).getLsbD 120)
      apply Fin.ext; dsimp only; unfold N_STEP1; omega
  exact decodeSig_of_parts (encodeSig p) p hsmallExt hdec hrEq hcarryExt hchainLo hmerkleLo hchainB120

private theorem smallRadList_getD_step1 (i : Fin N_STEP1) :
    smallRadList.getD (10 + i.val) 0 = HI_1 := by
  unfold smallRadList
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by simp)]
  simp only [List.length_cons, List.length_nil, show 10 + i.val - 10 = i.val by omega]
  rw [List.getElem?_append_left (by simp [i.isLt]), List.getElem?_replicate]
  simp [i.isLt]

private theorem smallRadList_getD_chains (i : Fin N_CHAINS) :
    smallRadList.getD (10 + (N_STEP1 + i.val)) 0 = HI_A := by
  unfold smallRadList
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by simp)]
  simp only [List.length_cons, List.length_nil]
  rw [List.getElem?_append_right (by simp [N_STEP1])]
  simp only [List.length_replicate, N_STEP1, show 10 + (9 + i.val) - 10 - 9 = i.val by omega]
  rw [List.getElem?_append_left (by simp [i.isLt]), List.getElem?_replicate]
  simp [i.isLt]

private theorem smallRadList_getD_merkle (j : Fin N_MERKLE_UNCARRY) :
    smallRadList.getD (143 + j.val) 0 = mHi (wireMerkleExtra j.val) := by
  unfold smallRadList
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by simp; omega)]
  simp only [List.length_cons, List.length_nil]
  rw [List.getElem?_append_right (by simp [N_STEP1]; omega)]
  simp only [List.length_replicate, N_STEP1]
  rw [List.getElem?_append_right (by simp [N_CHAINS]; omega)]
  simp only [List.length_replicate, N_CHAINS, show 143 + j.val - 10 - 9 - 124 = j.val by omega]
  simp

theorem decodeSig_encodable {raw : Sig} {p : ParsedSig}
    (h : decodeSig raw = some p) : Encodable p := by
  unfold decodeSig at h
  dsimp only at h
  cases hd : FracCodec.decodeChecked smallRadList (raw.extractLsb' BIT_OFF_SMALL SMALL_BITS).toNat with
  | none => rw [hd] at h; cases h
  | some digs =>
    rw [hd] at h; cases h
    unfold Encodable mkDecodedSig; dsimp only
    have hval := (FracCodec.encode_of_decodeChecked hd).2
    have hltAt : ∀ (k : Nat) (hk : k < SMALL_DIGITS),
        digs.getD k 0 < smallRadList.getD k 0 := by
      intro k hk
      exact valid_getD_lt hval k (by rw [smallRadList_length]; exact hk)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro l; fin_cases l <;> exact hltAt _ (by decide)
    · have hd4 : digs.getD 4 0 < AUTH_TOP_HI_RADIX := hltAt 4 (by decide)
      have hlo : (raw.extractLsb' (BIT_OFF_R1 + 104 * 0) 104).toNat < 2 ^ 104 := (raw.extractLsb' _ 104).isLt
      have h1 : digs.getD 4 0 * 2 ^ 104 + 2 ^ 104 ≤ AUTH_TOP_HI_RADIX * 2 ^ 104 := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hd4
      linarith
    · intro l
      have hdl : digs.getD (4 + (l.val + 1)) 0 < htAuth0HiRadix l.val := by
        fin_cases l <;> exact hltAt _ (by decide)
      have hlo : (raw.extractLsb' (BIT_OFF_R1 + 104 * (l.val + 1)) 104).toNat < 2 ^ 104 := (raw.extractLsb' _ 104).isLt
      have h1 : digs.getD (4 + (l.val + 1)) 0 * 2 ^ 104 + 2 ^ 104 ≤ htAuth0HiRadix l.val * 2 ^ 104 := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hdl
      linarith
    · intro i
      have hdi : digs.getD (10 + i.val) 0 < HI_1 := by
        have hlt := hltAt (10 + i.val) (by have := i.isLt; unfold N_STEP1 SMALL_DIGITS at *; omega)
        rwa [smallRadList_getD_step1 i] at hlt
      unfold InStep1 mkChainNode STEP1_RADIX LO_C
      rw [BitVec.toNat_ofNat]
      have hlo : (raw.extractLsb' (120 * i.val) 120).toNat < 2 ^ 120 := (raw.extractLsb' _ 120).isLt
      have h1 : digs.getD (10 + i.val) 0 * 2 ^ 121 + 2 ^ 121 ≤ HI_1 * 2 ^ 121 := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hdi
      have h2 : HI_1 * 2 ^ 121 < 2 ^ 129 := step1Radix_lt
      have hb : (if (if i.val < 128 then raw.getLsbD (BIT_OFF_MID + i.val) else (digs.getD 9 0).testBit (i.val - 128)) then 2 ^ 120 else 0) ≤ 2 ^ 120 := by
        split_ifs <;> simp
      have hpow : (2 ^ 120 : Nat) + 2 ^ 120 = 2 ^ 121 := by ring
      have hbound : (raw.extractLsb' (120 * i.val) 120).toNat +
          (if (if i.val < 128 then raw.getLsbD (BIT_OFF_MID + i.val) else (digs.getD 9 0).testBit (i.val - 128)) then 2 ^ 120 else 0) +
          digs.getD (10 + i.val) 0 * 2 ^ 121 < HI_1 * 2 ^ 121 := by linarith
      rw [Nat.mod_eq_of_lt (lt_trans hbound h2)]; exact hbound
    · intro i
      have hdi : digs.getD (10 + (N_STEP1 + i.val)) 0 < HI_A := by
        have hlt := hltAt (10 + (N_STEP1 + i.val)) (by have := i.isLt; unfold N_STEP1 N_CHAINS SMALL_DIGITS at *; omega)
        rwa [smallRadList_getD_chains i] at hlt
      unfold InChain mkChainNode CHAIN_RADIX LO_C
      rw [BitVec.toNat_ofNat]
      have hlo : (raw.extractLsb' (120 * (N_STEP1 + i.val)) 120).toNat < 2 ^ 120 := (raw.extractLsb' _ 120).isLt
      have h1 : digs.getD (10 + (N_STEP1 + i.val)) 0 * 2 ^ 121 + 2 ^ 121 ≤ HI_A * 2 ^ 121 := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hdi
      have h2 : HI_A * 2 ^ 121 < 2 ^ 129 := chainRadix_lt
      have hb : (if (if N_STEP1 + i.val < 128 then raw.getLsbD (BIT_OFF_MID + (N_STEP1 + i.val)) else (digs.getD 9 0).testBit (N_STEP1 + i.val - 128)) then 2 ^ 120 else 0) ≤ 2 ^ 120 := by
        split_ifs <;> simp
      have hpow : (2 ^ 120 : Nat) + 2 ^ 120 = 2 ^ 121 := by ring
      have hbound : (raw.extractLsb' (120 * (N_STEP1 + i.val)) 120).toNat +
          (if (if N_STEP1 + i.val < 128 then raw.getLsbD (BIT_OFF_MID + (N_STEP1 + i.val)) else (digs.getD 9 0).testBit (N_STEP1 + i.val - 128)) then 2 ^ 120 else 0) +
          digs.getD (10 + (N_STEP1 + i.val)) 0 * 2 ^ 121 < HI_A * 2 ^ 121 := by linarith
      rw [Nat.mod_eq_of_lt (lt_trans hbound h2)]; exact hbound
    · intro j
      have hdj : digs.getD (143 + j.val) 0 < mHi (wireMerkleExtra j.val) := by
        have hlt := hltAt (143 + j.val) (by have := j.isLt; unfold N_MERKLE_UNCARRY SMALL_DIGITS at *; omega)
        rwa [smallRadList_getD_merkle j] at hlt
      unfold InMerkle mkMerkleNode MERKLE_RADIX LO_A
      rw [BitVec.toNat_ofNat]
      have hlo := (raw.extractLsb' (120 * N_CHAIN_LIKE + 112 * j.val) 112).isLt
      have h1 : (digs.getD (143 + j.val) 0 + 1) * 2 ^ 112 ≤ mHi (wireMerkleExtra j.val) * 2 ^ 112 := Nat.mul_le_mul_right _ hdj
      have h2 : mHi (wireMerkleExtra j.val) * 2 ^ 112 < 2 ^ 129 := lt_trans (merkleRadix_lt _) (by decide)
      have hbound : (raw.extractLsb' (120 * N_CHAIN_LIKE + 112 * j.val) 112).toNat +
          digs.getD (143 + j.val) 0 * 2 ^ 112 < mHi (wireMerkleExtra j.val) * 2 ^ 112 := by omega
      rw [Nat.mod_eq_of_lt (lt_trans hbound h2)]; exact hbound

private theorem mkChainNode_getLsbD_lo (lo : BitVec 120) (b : Bool) (hi : Nat)
    (bit : Nat) (hbit : bit < 120) :
    (mkChainNode lo b hi).getLsbD bit = lo.getLsbD bit := by
  unfold mkChainNode; rw [BitVec.getLsbD_ofNat]
  simp only [show bit < 129 by omega, decide_true, Bool.true_and]
  have hrew : lo.toNat + (if b then 2 ^ 120 else 0) + hi * 2 ^ 121 =
      lo.toNat + ((if b then 1 else 0) + 2 * hi) * 2 ^ 120 := by cases b <;> simp <;> ring
  rw [hrew, testBit_add_mul_two_pow _ _ 120 bit hbit, BitVec.testBit_toNat]

private theorem mkChainNode_getLsbD_120 (lo : BitVec 120) (b : Bool) (hi : Nat) :
    (mkChainNode lo b hi).getLsbD 120 = b := by
  unfold mkChainNode; rw [BitVec.getLsbD_ofNat]
  simp only [show (120 : Nat) < 129 by decide, decide_true, Bool.true_and, Nat.testBit_eq_decide_div_mod_eq]
  have hlo := lo.isLt
  have h2 : (2 ^ 121 : Nat) = 2 * 2 ^ 120 := by decide
  rw [h2]; cases b <;> simp <;> omega

private theorem mkChainNode_toNat_div (lo : BitVec 120) (b : Bool) (hi : Nat)
    (hhi : hi * 2 ^ 121 + 2 ^ 121 ≤ 2 ^ 129) :
    (mkChainNode lo b hi).toNat / 2 ^ 121 = hi := by
  unfold mkChainNode; rw [BitVec.toNat_ofNat]
  have hlo := lo.isLt
  have htot : lo.toNat + (if b then 2 ^ 120 else 0) + hi * 2 ^ 121 < 2 ^ 129 := by split_ifs <;> omega
  rw [Nat.mod_eq_of_lt htot]; split_ifs <;> omega

private theorem mkMerkleNode_getLsbD_lo (lo : BitVec 112) (hi : Nat)
    (bit : Nat) (hbit : bit < 112) :
    (mkMerkleNode lo hi).getLsbD bit = lo.getLsbD bit := by
  unfold mkMerkleNode; rw [BitVec.getLsbD_ofNat]
  simp only [show bit < 129 by omega, decide_true, Bool.true_and]
  rw [testBit_add_mul_two_pow _ _ 112 bit hbit, BitVec.testBit_toNat]

private theorem mkMerkleNode_toNat_div (lo : BitVec 112) (hi : Nat)
    (hhi : hi * 2 ^ 112 + 2 ^ 112 ≤ 2 ^ 129) :
    (mkMerkleNode lo hi).toNat / 2 ^ 112 = hi := by
  unfold mkMerkleNode; rw [BitVec.toNat_ofNat]
  have hlo := lo.isLt
  have htot : lo.toNat + hi * 2 ^ 112 < 2 ^ 129 := by omega
  rw [Nat.mod_eq_of_lt htot]; omega

private theorem smallDigitsOf_mkDecodedSig (raw : Sig) (digs : List Nat)
    (hlen : digs.length = SMALL_DIGITS)
    (hmid5Lt : digs.getD 9 0 < 32)
    (hhiS1 : ∀ i : Fin N_STEP1, digs.getD (10 + i.val) 0 * 2 ^ 121 + 2 ^ 121 ≤ 2 ^ 129)
    (hhiCh : ∀ i : Fin N_CHAINS, digs.getD (10 + (N_STEP1 + i.val)) 0 * 2 ^ 121 + 2 ^ 121 ≤ 2 ^ 129)
    (hhiMk : ∀ j : Fin N_MERKLE_UNCARRY, digs.getD (143 + j.val) 0 * 2 ^ 112 + 2 ^ 112 ≤ 2 ^ 129) :
    smallDigitsOf (mkDecodedSig raw digs) = digs := by
  have hlen1 : (smallDigitsOf (mkDecodedSig raw digs)).length = SMALL_DIGITS := by
    unfold smallDigitsOf
    simp only [List.length_append, List.length_map, List.length_finRange, List.length_cons,
      List.length_nil, N_STEP1, N_CHAINS, N_MERKLE_UNCARRY, SMALL_DIGITS]
  apply List.ext_getElem (hlen1.trans hlen.symm)
  intro k hk1 hk2
  have hgetL : (smallDigitsOf (mkDecodedSig raw digs))[k] = (smallDigitsOf (mkDecodedSig raw digs)).getD k 0 :=
    (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1]; rfl : (smallDigitsOf (mkDecodedSig raw digs)).getD k 0 = _).symm
  have hgetR : digs[k] = digs.getD k 0 :=
    (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk2]; rfl : digs.getD k 0 = _).symm
  refine hgetL.trans (Eq.trans ?_ hgetR.symm)
  by_cases h10 : k < 10
  · interval_cases k
    · rw [smallDigitsOf_getD_0]; rfl
    · rw [smallDigitsOf_getD_1]; rfl
    · rw [smallDigitsOf_getD_2]; rfl
    · rw [smallDigitsOf_getD_3]; rfl
    · rw [smallDigitsOf_getD_4]; unfold mkDecodedSig; dsimp only
      have hlo := (raw.extractLsb' (BIT_OFF_R1 + 104 * 0) 104).isLt
      rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlo, Nat.zero_add]
    · rw [smallDigitsOf_getD_5]; unfold mkDecodedSig; dsimp only
      rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (raw.extractLsb' _ 104).isLt, Nat.zero_add]; rfl
    · rw [smallDigitsOf_getD_6]; unfold mkDecodedSig; dsimp only
      rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (raw.extractLsb' _ 104).isLt, Nat.zero_add]; rfl
    · rw [smallDigitsOf_getD_7]; unfold mkDecodedSig; dsimp only
      rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (raw.extractLsb' _ 104).isLt, Nat.zero_add]; rfl
    · rw [smallDigitsOf_getD_8]; unfold mkDecodedSig; dsimp only
      rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (raw.extractLsb' _ 104).isLt, Nat.zero_add]; rfl
    · have hget9 : (smallDigitsOf (mkDecodedSig raw digs)).getD 9 0 =
          ∑ j ∈ Finset.range 5, if h : j < 5 then if (digs.getD 9 0).testBit j then 2 ^ j else 0 else 0 := by
        rw [smallDigitsOf_getD_9]
        apply Finset.sum_congr rfl; intro j hj
        have hj5 : j < 5 := Finset.mem_range.mp hj
        rw [dif_pos hj5, dif_pos hj5]
        have hge : ¬ (N_STEP1 + (119 + j) < 128) := by unfold N_STEP1; omega
        have hb : ((mkDecodedSig raw digs).chains ⟨119 + j, by unfold N_CHAINS; omega⟩).getLsbD 120 =
            (digs.getD 9 0).testBit j := by
          unfold mkDecodedSig; dsimp only
          rw [mkChainNode_getLsbD_120, if_neg hge, show N_STEP1 + (119 + j) - 128 = j by unfold N_STEP1; omega]
        rw [hb]
      rw [hget9]
      apply nat_eq_of_testBit_lt (n := 5) _ hmid5Lt
      · intro b hb
        exact testBit_mid6_sum (fun j => (digs.getD 9 0).testBit j.val) b hb
      · have hsum : (∑ j ∈ Finset.range 5, if h : j < 5 then if (digs.getD 9 0).testBit j then 2 ^ j else 0 else 0) ≤
            ∑ j ∈ Finset.range 5, 2 ^ j := by
          apply Finset.sum_le_sum; intro j _; split_ifs
          · exact le_rfl
          · exact Nat.zero_le _
          · exact Nat.zero_le _
        have h31 : ∑ j ∈ Finset.range 5, 2 ^ j = 31 := by decide
        exact Nat.lt_of_le_of_lt (hsum.trans_eq h31) (by decide)
  · by_cases h19 : k < 19
    · have hi : k - 10 < N_STEP1 := by unfold N_STEP1; omega
      rw [show k = 10 + (k - 10) by omega, smallDigitsOf_getD_step1 _ ⟨k - 10, hi⟩]
      unfold mkDecodedSig; dsimp only
      exact mkChainNode_toNat_div _ _ _ (hhiS1 ⟨k - 10, hi⟩)
    · by_cases h143 : k < 143
      · have hi : k - 19 < N_CHAINS := by unfold N_CHAINS; omega
        rw [show k = 19 + (k - 19) by omega, smallDigitsOf_getD_chains _ ⟨k - 19, hi⟩]
        unfold mkDecodedSig; dsimp only
        exact (mkChainNode_toNat_div _ _ _ (hhiCh ⟨k - 19, hi⟩)).trans
          (congrArg (fun idx => digs.getD idx 0) (by change 10 + (9 + (k - 19)) = 19 + (k - 19); omega))
      · have hj : k - 143 < N_MERKLE_UNCARRY := by
          have hk' : k < 180 := by unfold SMALL_DIGITS at hlen; omega
          change k - 143 < 37; omega
        rw [show k = 143 + (k - 143) by omega, smallDigitsOf_getD_merkle _ ⟨k - 143, hj⟩]
        unfold mkDecodedSig; dsimp only
        exact mkMerkleNode_toNat_div _ _ (hhiMk ⟨k - 143, hj⟩)

private theorem encodeSig_mkDecodedSig (raw : Sig) (digs : List Nat)
    (hencEq : FracCodec.encode smallRadList digs = (raw.extractLsb' BIT_OFF_SMALL SMALL_BITS).toNat)
    (hdigsEq : smallDigitsOf (mkDecodedSig raw digs) = digs) :
    encodeSig (mkDecodedSig raw digs) = raw := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  unfold encodeSig
  rw [getLsbD_bitVecOfFn _ _ k hk]
  by_cases h0c : k < 120 * N_CHAIN_LIKE
  · rw [dif_pos h0c]
    let slot := k / 120; let bit := k % 120
    have hbit : bit < 120 := Nat.mod_lt _ (by decide)
    have hkRec : 120 * slot + bit = k := by omega
    unfold ParsedSig.chainLike; dsimp only
    by_cases h9 : slot < N_STEP1
    · rw [dif_pos h9]; unfold mkDecodedSig; dsimp only
      rw [mkChainNode_getLsbD_lo _ _ _ bit hbit, BitVec.getLsbD_extractLsb']
      simp only [hbit, decide_true, Bool.true_and]; exact congrArg raw.getLsbD hkRec
    · rw [dif_neg h9]; unfold mkDecodedSig; dsimp only
      have hadd : N_STEP1 + (slot - N_STEP1) = slot := by
        have h9' : ¬ (slot < 9) := h9; change 9 + (slot - 9) = slot; omega
      rw [mkChainNode_getLsbD_lo _ _ _ bit hbit, BitVec.getLsbD_extractLsb']
      simp only [hbit, decide_true, Bool.true_and]
      exact congrArg raw.getLsbD (by change 120 * (N_STEP1 + (slot - N_STEP1)) + bit = k; rw [hadd]; exact hkRec)
  · rw [dif_neg h0c]
    by_cases h0m : k < BIT_OFF_R1
    · rw [dif_pos h0m]
      let j := (k - 120 * N_CHAIN_LIKE) / 112; let bit := (k - 120 * N_CHAIN_LIKE) % 112
      have hbit : bit < 112 := Nat.mod_lt _ (by decide)
      have hkRec : 120 * N_CHAIN_LIKE + 112 * j + bit = k := by dsimp only [j, bit]; omega
      unfold mkDecodedSig; dsimp only
      rw [mkMerkleNode_getLsbD_lo _ _ bit hbit, BitVec.getLsbD_extractLsb']
      simp only [hbit, decide_true, Bool.true_and]
      exact congrArg raw.getLsbD hkRec
    · rw [dif_neg h0m]
      by_cases h1 : k < BIT_OFF_R2
      · rw [dif_pos h1]
        let c := (k - BIT_OFF_R1) / 104; let bit := (k - BIT_OFF_R1) % 104
        have hbit : bit < 104 := Nat.mod_lt _ (by decide)
        have hkc : BIT_OFF_R1 + 104 * c + bit = k := by dsimp only [c, bit]; omega
        have htest : ∀ (lo : BitVec 104) (hi : Nat), (lo.toNat + hi * 2 ^ 104).testBit bit = lo.getLsbD bit := by
          intro lo hi; rw [testBit_add_mul_two_pow _ _ 104 bit hbit, BitVec.testBit_toNat]
        unfold ParsedSig.carryRem; dsimp only
        by_cases hc0 : (k - BIT_OFF_R1) / 104 = 0
        · rw [dif_pos hc0]; unfold mkDecodedSig; dsimp only
          rw [htest, BitVec.getLsbD_extractLsb']
          simp only [hbit, decide_true, Bool.true_and]
          exact congrArg raw.getLsbD (by have : c = 0 := hc0; rw [← this]; exact hkc)
        · rw [dif_neg hc0]; unfold mkDecodedSig; dsimp only
          have hsub : (k - BIT_OFF_R1) / 104 - 1 + 1 = c := by dsimp only [c]; omega
          rw [hsub, htest, BitVec.getLsbD_extractLsb']
          simp only [hbit, decide_true, Bool.true_and]; exact congrArg raw.getLsbD hkc
      · rw [dif_neg h1]
        by_cases h2 : k < BIT_OFF_MID
        · rw [dif_pos h2]; unfold mkDecodedSig; dsimp only
          have hbit : k - BIT_OFF_R2 < R_BITS := by
            have h1' : ¬ (k < 20624) := h1; have h2' : k < 20720 := h2; change k - 20624 < 96; omega
          rw [BitVec.getLsbD_extractLsb']
          simp only [hbit, decide_true, Bool.true_and]
          exact congrArg raw.getLsbD (by have h1' : ¬ (k < 20624) := h1; change 20624 + (k - 20624) = k; omega)
        · rw [dif_neg h2]
          by_cases h3 : k < BIT_OFF_SMALL
          · rw [dif_pos h3]
            have hidx128 : k - BIT_OFF_MID < 128 := by
              have h2' : ¬ (k < 20720) := h2; have h3' : k < 20848 := h3; change k - 20720 < 128; omega
            unfold ParsedSig.chainLike
            by_cases h9 : k - BIT_OFF_MID < N_STEP1
            · rw [dif_pos h9]; unfold mkDecodedSig; dsimp only
              rw [mkChainNode_getLsbD_120, if_pos hidx128]
              exact congrArg raw.getLsbD (Nat.add_sub_of_le (Nat.le_of_not_lt h2))
            · rw [dif_neg h9]; unfold mkDecodedSig; dsimp only
              have hadd : N_STEP1 + (k - BIT_OFF_MID - N_STEP1) = k - BIT_OFF_MID :=
                Nat.add_sub_of_le (Nat.le_of_not_lt h9)
              rw [mkChainNode_getLsbD_120, hadd, if_pos hidx128]
              exact congrArg raw.getLsbD (Nat.add_sub_of_le (Nat.le_of_not_lt h2))
          · rw [dif_neg h3, hdigsEq, hencEq]
            rw [BitVec.testBit_toNat, BitVec.getLsbD_extractLsb']
            have hbit : k - BIT_OFF_SMALL < SMALL_BITS := by
              have hk' : k < 22416 := hk; have h3' : ¬ (k < 20848) := h3; change k - 20848 < 1568; omega
            simp only [hbit, decide_true, Bool.true_and]
            exact congrArg raw.getLsbD (by have h3' : ¬ (k < 20848) := h3; change 20848 + (k - 20848) = k; omega)

theorem encodeSig_decodeSig {raw : Sig} {p : ParsedSig}
    (h : decodeSig raw = some p) : encodeSig p = raw := by
  unfold decodeSig at h; dsimp only at h
  cases hd : FracCodec.decodeChecked smallRadList (raw.extractLsb' BIT_OFF_SMALL SMALL_BITS).toNat with
  | none => rw [hd] at h; cases h
  | some digs =>
    rw [hd] at h; cases h
    obtain ⟨hencEq, hval⟩ := FracCodec.encode_of_decodeChecked hd
    have hlen : digs.length = SMALL_DIGITS := by rw [FracCodec.valid_length hval, smallRadList_length]
    have hltAt : ∀ (k : Nat), k < SMALL_DIGITS → digs.getD k 0 < smallRadList.getD k 0 :=
      fun k hk => valid_getD_lt hval k (by rw [smallRadList_length]; exact hk)
    have hmid5Lt : digs.getD 9 0 < 32 := hltAt 9 (by decide)
    have hhiS1 : ∀ i : Fin N_STEP1, digs.getD (10 + i.val) 0 * 2 ^ 121 + 2 ^ 121 ≤ 2 ^ 129 := by
      intro i
      have hdi : digs.getD (10 + i.val) 0 < HI_1 := by
        have hlt := hltAt (10 + i.val) (by have := i.isLt; unfold N_STEP1 SMALL_DIGITS at *; omega)
        rwa [smallRadList_getD_step1 i] at hlt
      have h1 : (digs.getD (10 + i.val) 0 + 1) * 2 ^ 121 ≤ HI_1 * 2 ^ 121 := Nat.mul_le_mul_right _ hdi
      have h2 := step1Radix_lt; unfold STEP1_RADIX LO_C at h2; omega
    have hhiCh : ∀ i : Fin N_CHAINS, digs.getD (10 + (N_STEP1 + i.val)) 0 * 2 ^ 121 + 2 ^ 121 ≤ 2 ^ 129 := by
      intro i
      have hdi : digs.getD (10 + (N_STEP1 + i.val)) 0 < HI_A := by
        have hlt := hltAt (10 + (N_STEP1 + i.val)) (by have := i.isLt; unfold N_STEP1 N_CHAINS SMALL_DIGITS at *; omega)
        rwa [smallRadList_getD_chains i] at hlt
      have h1 : (digs.getD (10 + (N_STEP1 + i.val)) 0 + 1) * 2 ^ 121 ≤ HI_A * 2 ^ 121 := Nat.mul_le_mul_right _ hdi
      have h2 := chainRadix_lt; unfold CHAIN_RADIX LO_C at h2; omega
    have hhiMk : ∀ j : Fin N_MERKLE_UNCARRY, digs.getD (143 + j.val) 0 * 2 ^ 112 + 2 ^ 112 ≤ 2 ^ 129 := by
      intro j
      have hdj : digs.getD (143 + j.val) 0 < mHi (wireMerkleExtra j.val) := by
        have hlt := hltAt (143 + j.val) (by have := j.isLt; unfold N_MERKLE_UNCARRY SMALL_DIGITS at *; omega)
        rwa [smallRadList_getD_merkle j] at hlt
      have h1 : (digs.getD (143 + j.val) 0 + 1) * 2 ^ 112 ≤ mHi (wireMerkleExtra j.val) * 2 ^ 112 := Nat.mul_le_mul_right _ hdj
      have h2 := merkleRadix_lt (wireMerkleExtra j.val); unfold MERKLE_RADIX LO_A at h2; omega
    exact encodeSig_mkDecodedSig raw digs hencEq
      (smallDigitsOf_mkDecodedSig raw digs hlen hmid5Lt hhiS1 hhiCh hhiMk)

end ShrincsGolfCandidate.M167_2832
