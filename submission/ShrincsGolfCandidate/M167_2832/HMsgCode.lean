import ShrincsGolfCandidate.M167_2832.Params
import ShrincsGolfCandidate.M167_2832.BgsCode
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# 4-Word `H_msg` Top-Tree Gate Carry Decoder & Exact Bijection (`M167_2832`)

Bit-exact match to `wave3_ref.c` lines 429–479 (`decode_hmsg`):
- Word 0 (`64 bits`): `lf0_lo[5], lf1_lo[5], lf2[9], lf3_lo[5], uInit[4], leaves[0..8][9×4]`.
- Word 1 (`64 bits`): `leaves[9][4], leaves[10][4], leaves[11][2], rem54[54]`.
- Rejection gates:
  - `rem54 < HMSG_M1_LIM` (`= HMSG_Q1 * HMSG_M1_BASE`)
  - `w2 < HMSG_M2_LIM` (`= HMSG_Q2 * HMSG_NM5`)
  - `w3 < HMSG_M2_LIM`
  - `G = (rem54 / HMSG_M1_BASE) * HMSG_Q2 + (w2 / HMSG_NM5) < HMSG_GATE_LIM` (`= HMSG_K_MSG * HMSG_T_MSG`)
- `carry_msg = G % HMSG_T_MSG` (`< 128,634`).
- Exact uniform fiber `HMsgFiber = Fin HMSG_K_MSG × Fin HMSG_Q2` of size `HMSG_MULT = HMSG_K_MSG * HMSG_Q2`
  for every `(gd, carry_msg)` and for any target carry function `targetFn : Nat → Nat`.
- Weighted codeword law: the rank fields are `rk0 : Fin BGS_N0`, `rkM k : Fin BGS_NM` (rank radices,
  `BgsCode.r0Word` / `rMWord` map them to codewords through the cumulative tables) and `rk11 : Fin BGS_NL`;
  `card_goodDigest = HT_INST * (2^50 * BGS_N0 * BGS_NM^10 * BGS_NL)`, and the decoder fiber
  (`decodeHMsgTargetEquiv`, `card_decodeHMsgTarget_fiber`) is exact at these radices.
-/

namespace ShrincsGolfCandidate.M167_2832

open ShrincsGolf

/-! ### 64-Bit Word Splitting & Reassembly of `BitVec 256` -/

def hMsgW0 (a : BitVec 256) : BitVec 64 := a.extractLsb' 0 64
def hMsgW1 (a : BitVec 256) : BitVec 64 := a.extractLsb' 64 64
def hMsgW2 (a : BitVec 256) : BitVec 64 := a.extractLsb' 128 64
def hMsgW3 (a : BitVec 256) : BitVec 64 := a.extractLsb' 192 64

def bv256OfWords (w0 w1 w2 w3 : BitVec 64) : BitVec 256 :=
  (w3 ++ w2 ++ w1 ++ w0).cast (by decide)

theorem bv256_extract_w0 (w0 w1 w2 w3 : BitVec 64) :
    hMsgW0 (bv256OfWords w0 w1 w2 w3) = w0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [hMsgW0, bv256OfWords, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast,
    BitVec.getLsbD_append, Nat.zero_add, hi, decide_true, Bool.true_and, ↓reduceIte]

theorem bv256_extract_w1 (w0 w1 w2 w3 : BitVec 64) :
    hMsgW1 (bv256OfWords w0 w1 w2 w3) = w1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [hMsgW1, bv256OfWords, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast,
    BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
  rw [if_neg (by omega), if_pos (by omega), show 64 + i - 64 = i by omega]

theorem bv256_extract_w2 (w0 w1 w2 w3 : BitVec 64) :
    hMsgW2 (bv256OfWords w0 w1 w2 w3) = w2 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [hMsgW2, bv256OfWords, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast,
    BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), show 128 + i - 64 - 64 = i by omega]

theorem bv256_extract_w3 (w0 w1 w2 w3 : BitVec 64) :
    hMsgW3 (bv256OfWords w0 w1 w2 w3) = w3 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [hMsgW3, bv256OfWords, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast,
    BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
  have h1 : ¬ (192 + i < 64) := by omega
  have h2 : ¬ (192 + i - 64 < 64) := by omega
  have h3 : ¬ (192 + i - 64 - 64 < 64) := by omega
  have h4 : 192 + i - 64 - 64 - 64 = i := by omega
  simp [h1, h2, h3, h4]

theorem bv256_ext_words {a b : BitVec 256}
    (h0 : hMsgW0 a = hMsgW0 b) (h1 : hMsgW1 a = hMsgW1 b)
    (h2 : hMsgW2 a = hMsgW2 b) (h3 : hMsgW3 a = hMsgW3 b) : a = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases c0 : i < 64
  · have := congrArg (fun v : BitVec 64 => v.getLsbD i) h0
    simpa [hMsgW0, c0] using this
  · by_cases c1 : i < 128
    · have := congrArg (fun v : BitVec 64 => v.getLsbD (i - 64)) h1
      simpa [hMsgW1, show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega] using this
    · by_cases c2 : i < 192
      · have := congrArg (fun v : BitVec 64 => v.getLsbD (i - 128)) h2
        simpa [hMsgW2, show i - 128 < 64 by omega, show 128 + (i - 128) = i by omega] using this
      · have := congrArg (fun v : BitVec 64 => v.getLsbD (i - 192)) h3
        simpa [hMsgW3, show i - 192 < 64 by omega, show 192 + (i - 192) = i by omega] using this

/-! ### Base-`BGS_NM` 5-Digit Rank Word Helpers -/

/-- Pack 5 base-`BGS_NM` digits and a quotient `q < HMSG_Q2` into a 64-bit word. -/
def packRank5 (q : Fin HMSG_Q2) (d : Fin 5 → Fin BGS_NM) : BitVec 64 :=
  let v := (d 0).val
    + BGS_NM * ((d 1).val
    + BGS_NM * ((d 2).val
    + BGS_NM * ((d 3).val
    + BGS_NM * (d 4).val)))
  BitVec.ofNat 64 (v + HMSG_NM5 * q.val)

/-- Extract digit `j ∈ 0..4` from a 64-bit word modulo `HMSG_NM5`. -/
def unpackRank5 (w : BitVec 64) (j : Fin 5) : Fin BGS_NM :=
  ⟨((w.toNat % HMSG_NM5) / BGS_NM ^ j.val) % BGS_NM, Nat.mod_lt _ (by decide)⟩

private theorem packRank5_val_lt (d : Fin 5 → Fin BGS_NM) :
    (d 0).val + BGS_NM * ((d 1).val + BGS_NM * ((d 2).val + BGS_NM * ((d 3).val + BGS_NM * (d 4).val))) <
      HMSG_NM5 := by
  have h0 := (d 0).isLt; have h1 := (d 1).isLt; have h2 := (d 2).isLt
  have h3 := (d 3).isLt; have h4 := (d 4).isLt
  unfold HMSG_NM5 BGS_NM at *
  omega

theorem packRank5_toNat (q : Fin HMSG_Q2) (d : Fin 5 → Fin BGS_NM) :
    (packRank5 q d).toNat =
      (d 0).val + BGS_NM * ((d 1).val + BGS_NM * ((d 2).val + BGS_NM * ((d 3).val + BGS_NM * (d 4).val))) +
      HMSG_NM5 * q.val := by
  unfold packRank5
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have hv := packRank5_val_lt d
  have hq := q.isLt
  have hm : HMSG_NM5 * (q.val + 1) ≤ HMSG_M2_LIM := by
    unfold HMSG_M2_LIM; rw [Nat.mul_comm HMSG_Q2 HMSG_NM5]
    exact Nat.mul_le_mul_left _ hq
  have hlim : HMSG_M2_LIM < 2 ^ 64 := by decide
  have hm' : HMSG_NM5 * q.val + HMSG_NM5 ≤ HMSG_M2_LIM := by simpa [Nat.mul_add] using hm
  omega

theorem packRank5_lt_lim (q : Fin HMSG_Q2) (d : Fin 5 → Fin BGS_NM) :
    (packRank5 q d).toNat < HMSG_M2_LIM := by
  rw [packRank5_toNat]
  have hv := packRank5_val_lt d
  have hq := q.isLt
  have hm : HMSG_NM5 * (q.val + 1) ≤ HMSG_M2_LIM := by
    unfold HMSG_M2_LIM; rw [Nat.mul_comm HMSG_Q2 HMSG_NM5]
    exact Nat.mul_le_mul_left _ hq
  have hm' : HMSG_NM5 * q.val + HMSG_NM5 ≤ HMSG_M2_LIM := by simpa [Nat.mul_add] using hm
  omega

theorem packRank5_div (q : Fin HMSG_Q2) (d : Fin 5 → Fin BGS_NM) :
    (packRank5 q d).toNat / HMSG_NM5 = q.val := by
  rw [packRank5_toNat, Nat.add_mul_div_left _ _ (by decide : 0 < HMSG_NM5),
    Nat.div_eq_of_lt (packRank5_val_lt d), Nat.zero_add]

theorem packRank5_mod (q : Fin HMSG_Q2) (d : Fin 5 → Fin BGS_NM) :
    (packRank5 q d).toNat % HMSG_NM5 =
      (d 0).val + BGS_NM * ((d 1).val + BGS_NM * ((d 2).val + BGS_NM * ((d 3).val + BGS_NM * (d 4).val))) := by
  rw [packRank5_toNat, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (packRank5_val_lt d)]

theorem unpackRank5_packRank5 (q : Fin HMSG_Q2) (d : Fin 5 → Fin BGS_NM) (j : Fin 5) :
    unpackRank5 (packRank5 q d) j = d j := by
  apply Fin.ext
  change (((packRank5 q d).toNat % HMSG_NM5) / BGS_NM ^ j.val) % BGS_NM = (d j).val
  rw [packRank5_mod]
  have h0 : (d 0).val < BGS_NM := (d 0).isLt
  have h1 : (d 1).val < BGS_NM := (d 1).isLt
  have h2 : (d 2).val < BGS_NM := (d 2).isLt
  have h3 : (d 3).val < BGS_NM := (d 3).isLt
  have h4 : (d 4).val < BGS_NM := (d 4).isLt
  fin_cases j
  · change (_ / BGS_NM ^ 0) % BGS_NM = (d 0).val; unfold BGS_NM at *; omega
  · change (_ / BGS_NM ^ 1) % BGS_NM = (d 1).val; unfold BGS_NM at *; omega
  · change (_ / BGS_NM ^ 2) % BGS_NM = (d 2).val; unfold BGS_NM at *; omega
  · change (_ / BGS_NM ^ 3) % BGS_NM = (d 3).val; unfold BGS_NM at *; omega
  · change (_ / BGS_NM ^ 4) % BGS_NM = (d 4).val; unfold BGS_NM at *; omega

theorem packRank5_unpackRank5 {w : BitVec 64} (hw : w.toNat < HMSG_M2_LIM) :
    packRank5 ⟨w.toNat / HMSG_NM5, by
      have hlim : HMSG_M2_LIM = HMSG_Q2 * HMSG_NM5 := rfl
      rw [hlim, Nat.mul_comm] at hw
      exact (Nat.div_lt_iff_lt_mul (by decide : 0 < HMSG_NM5)).mpr hw⟩ (unpackRank5 w) = w := by
  apply BitVec.eq_of_toNat_eq
  rw [packRank5_toNat]
  have hlt : w.toNat % HMSG_NM5 < HMSG_NM5 := Nat.mod_lt _ (by decide)
  set v := w.toNat % HMSG_NM5
  have hv_eq : v % BGS_NM + BGS_NM * ((v / BGS_NM) % BGS_NM + BGS_NM * ((v / BGS_NM ^ 2) % BGS_NM +
      BGS_NM * ((v / BGS_NM ^ 3) % BGS_NM + BGS_NM * ((v / BGS_NM ^ 4) % BGS_NM)))) = v := by
    have h4 : v / BGS_NM ^ 4 < BGS_NM := by
      unfold HMSG_NM5 BGS_NM at hlt; unfold BGS_NM; omega
    have h4m : (v / BGS_NM ^ 4) % BGS_NM = v / BGS_NM ^ 4 := Nat.mod_eq_of_lt h4
    rw [h4m]; unfold BGS_NM at *; omega
  simp only [unpackRank5, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 5).val = 3 from rfl,
    show (4 : Fin 5).val = 4 from rfl, pow_zero, Nat.div_one, pow_one]
  rw [hv_eq, Nat.add_comm, Nat.div_add_mod]

/-! ### `HTPos`, `BgsChoice`, `GoodDigest`, and Sparse De Bruijn Owners -/

/-- Hypertree leaf coordinates `(lf0, lf1, lf2, lf3) ∈ 992 × 992 × 512 × 416`. -/
abbrev HTPos := Fin (htN 0) × Fin (htN 1) × Fin (htN 2) × Fin (htN 3)

/-- Packed 38-bit integer representation `lf0 | (lf1 << 10) | (lf2 << 20) | (lf3 << 29)`. -/
def htPosToNat (p : HTPos) : Nat :=
  p.1.val + p.2.1.val * 2 ^ 10 + p.2.2.1.val * 2 ^ 20 + p.2.2.2.val * 2 ^ 29

def htPosToBV (p : HTPos) : BitVec 38 := BitVec.ofNat 38 (htPosToNat p)

theorem htPosToNat_lt (p : HTPos) : htPosToNat p < 2 ^ 38 := by
  have h0 : p.1.val < 992 := p.1.isLt
  have h1 : p.2.1.val < 992 := p.2.1.isLt
  have h2 : p.2.2.1.val < 512 := p.2.2.1.isLt
  have h3 : p.2.2.2.val < 416 := p.2.2.2.isLt
  unfold htPosToNat; omega

theorem htPosToBV_toNat (p : HTPos) : (htPosToBV p).toNat = htPosToNat p := by
  unfold htPosToBV; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (htPosToNat_lt p)]

theorem htLeaf_htPosToNat_0 (p : HTPos) : htLeaf 0 (htPosToNat p) = p.1.val := by
  have h0 : p.1.val < 992 := p.1.isLt
  change (htPosToNat p / 2 ^ 0) % 2 ^ 10 = p.1.val
  unfold htPosToNat; omega

theorem htLeaf_htPosToNat_1 (p : HTPos) : htLeaf 1 (htPosToNat p) = p.2.1.val := by
  have h0 : p.1.val < 992 := p.1.isLt
  have h1 : p.2.1.val < 992 := p.2.1.isLt
  change (htPosToNat p / 2 ^ 10) % 2 ^ 10 = p.2.1.val
  unfold htPosToNat; omega

theorem htLeaf_htPosToNat_2 (p : HTPos) : htLeaf 2 (htPosToNat p) = p.2.2.1.val := by
  have h0 : p.1.val < 992 := p.1.isLt
  have h1 : p.2.1.val < 992 := p.2.1.isLt
  have h2 : p.2.2.1.val < 512 := p.2.2.1.isLt
  change (htPosToNat p / 2 ^ 20) % 2 ^ 9 = p.2.2.1.val
  unfold htPosToNat; omega

theorem htLeaf_htPosToNat_3 (p : HTPos) : htLeaf 3 (htPosToNat p) = p.2.2.2.val := by
  have h0 : p.1.val < 992 := p.1.isLt
  have h1 : p.2.1.val < 992 := p.2.1.isLt
  have h2 : p.2.2.1.val < 512 := p.2.2.1.isLt
  have h3 : p.2.2.2.val < 416 := p.2.2.2.isLt
  change (htPosToNat p / 2 ^ 29) % 2 ^ 9 = p.2.2.2.val
  unfold htPosToNat; omega

theorem htPosToNat_inj {p q : HTPos} (h : htPosToNat p = htPosToNat q) : p = q := by
  have h0 : p.1.val = q.1.val := by rw [← htLeaf_htPosToNat_0 p, ← htLeaf_htPosToNat_0 q, h]
  have h1 : p.2.1.val = q.2.1.val := by rw [← htLeaf_htPosToNat_1 p, ← htLeaf_htPosToNat_1 q, h]
  have h2 : p.2.2.1.val = q.2.2.1.val := by rw [← htLeaf_htPosToNat_2 p, ← htLeaf_htPosToNat_2 q, h]
  have h3 : p.2.2.2.val = q.2.2.2.val := by rw [← htLeaf_htPosToNat_3 p, ← htLeaf_htPosToNat_3 q, h]
  exact Prod.ext (Fin.ext h0) (Prod.ext (Fin.ext h1) (Prod.ext (Fin.ext h2) (Fin.ext h3)))

theorem card_htPos : Fintype.card HTPos = HT_INST := by
  simp only [Fintype.card_prod, Fintype.card_fin, htN, HT_INST]

/-- BGS-CC FTS choice independent of HT position. -/
structure BgsChoice where
  uInit   : Fin BGS_U
  leaves0 : Fin 11 → Fin BGS_U
  leaf11  : Fin 4
  rk0     : Fin BGS_N0
  rkM     : Fin 10 → Fin BGS_NM
  rk11    : Fin BGS_NL
  deriving DecidableEq

def bgsChoiceEquiv :
    BgsChoice ≃ (Fin BGS_U × (Fin 11 → Fin BGS_U) × Fin 4 × Fin BGS_N0 × (Fin 10 → Fin BGS_NM) × Fin BGS_NL) where
  toFun b := (b.uInit, b.leaves0, b.leaf11, b.rk0, b.rkM, b.rk11)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype BgsChoice := Fintype.ofEquiv _ bgsChoiceEquiv.symm

theorem card_bgsChoice :
    Fintype.card BgsChoice = 2 ^ 50 * BGS_N0 * BGS_NM ^ 10 * BGS_NL := by
  rw [Fintype.card_congr bgsChoiceEquiv]
  simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ]
  unfold BGS_U BGS_N0 BGS_NM BGS_NL
  norm_num

/-- Sparse De Bruijn owner recurrence: `owners[0] = uInit`, `owners[r+1] = ((owners[r] % 16) << 4) | leaves[r]`. -/
def bgsOwnerOf (uInit : Fin BGS_U) (leaves0 : Fin 11 → Fin BGS_U) : Nat → Nat
  | 0 => uInit.val
  | r + 1 =>
    if h : r < 11 then
      (bgsOwnerOf uInit leaves0 r % 16) * 16 + (leaves0 ⟨r, h⟩).val
    else 0

theorem bgsOwnerOf_zero (uInit : Fin BGS_U) (leaves0 : Fin 11 → Fin BGS_U) :
    bgsOwnerOf uInit leaves0 0 = uInit.val := rfl

theorem bgsOwnerOf_mod16 (uInit : Fin BGS_U) (leaves0 : Fin 11 → Fin BGS_U) {r : Nat} (hr : r < 11) :
    bgsOwnerOf uInit leaves0 (r + 1) % 16 = (leaves0 ⟨r, hr⟩).val := by
  unfold bgsOwnerOf
  rw [dif_pos hr]
  have hlt : (leaves0 ⟨r, hr⟩).val < 16 := (leaves0 ⟨r, hr⟩).isLt
  omega

theorem bgsOwnerOf_one (uInit : Fin BGS_U) (leaves0 : Fin 11 → Fin BGS_U) :
    bgsOwnerOf uInit leaves0 1 = uInit.val * 16 + (leaves0 ⟨0, by decide⟩).val := by
  change (if h : 0 < 11 then (bgsOwnerOf uInit leaves0 0 % 16) * 16 + (leaves0 ⟨0, h⟩).val else 0) = _
  rw [dif_pos (by decide)]
  have hu : uInit.val < 16 := uInit.isLt
  rw [bgsOwnerOf_zero, Nat.mod_eq_of_lt hu]

theorem bgsOwnerOf_succ_succ (uInit : Fin BGS_U) (leaves0 : Fin 11 → Fin BGS_U) {r : Nat} (hr : r < 10) :
    bgsOwnerOf uInit leaves0 (r + 2) =
      (leaves0 ⟨r, by omega⟩).val * 16 + (leaves0 ⟨r + 1, by omega⟩).val := by
  change bgsOwnerOf uInit leaves0 ((r + 1) + 1) = _
  unfold bgsOwnerOf
  rw [dif_pos (by omega), bgsOwnerOf_mod16 uInit leaves0 (by omega)]

theorem bgsOwnerOf_lt_256 (uInit : Fin BGS_U) (leaves0 : Fin 11 → Fin BGS_U) (r : Nat) :
    bgsOwnerOf uInit leaves0 r < 256 := by
  cases r with
  | zero => have := uInit.isLt; unfold BGS_U at this; simp [bgsOwnerOf]; omega
  | succ k =>
    unfold bgsOwnerOf
    split
    · rename_i hk
      have h1 : bgsOwnerOf uInit leaves0 k % 16 < 16 := Nat.mod_lt _ (by decide)
      have h2 : (leaves0 ⟨k, hk⟩).val < 16 := (leaves0 ⟨k, hk⟩).isLt
      omega
    · omega

/-- Full decoded `H_msg` digest (HT position + BGS-CC FTS choice). -/
structure GoodDigest where
  lf0     : Fin (htN 0)
  lf1     : Fin (htN 1)
  lf2     : Fin (htN 2)
  lf3     : Fin (htN 3)
  uInit   : Fin BGS_U
  leaves0 : Fin 11 → Fin BGS_U
  leaf11  : Fin 4
  rk0     : Fin BGS_N0
  rkM     : Fin 10 → Fin BGS_NM
  rk11    : Fin BGS_NL
  deriving DecidableEq

def GoodDigest.htPos (gd : GoodDigest) : HTPos := (gd.lf0, gd.lf1, gd.lf2, gd.lf3)
def GoodDigest.bgs (gd : GoodDigest) : BgsChoice := ⟨gd.uInit, gd.leaves0, gd.leaf11, gd.rk0, gd.rkM, gd.rk11⟩
def GoodDigest.posNat (gd : GoodDigest) : Nat := htPosToNat gd.htPos
def GoodDigest.pos (gd : GoodDigest) : BitVec 38 := htPosToBV gd.htPos

def GoodDigest.htLeafAt (gd : GoodDigest) : Nat → Nat
  | 0 => gd.lf0.val
  | 1 => gd.lf1.val
  | 2 => gd.lf2.val
  | _ => gd.lf3.val

def GoodDigest.leaf (gd : GoodDigest) (r : Nat) : Nat :=
  if h : r < 11 then (gd.leaves0 ⟨r, h⟩).val
  else if r = 11 then gd.leaf11.val
  else 0

def GoodDigest.owner (gd : GoodDigest) (r : Nat) : Nat :=
  bgsOwnerOf gd.uInit gd.leaves0 r

def GoodDigest.rank (gd : GoodDigest) (r : Nat) : Nat :=
  if r = 0 then gd.rk0.val
  else if r = 11 then gd.rk11.val
  else if h : r - 1 < 10 then (gd.rkM ⟨r - 1, h⟩).val
  else 0

def GoodDigest.roundDigits (gd : GoodDigest) (r : Nat) : List Nat :=
  if r = 0 then BgsCode.unrank0 gd.rk0.val
  else if r = 11 then BgsCode.unrankL gd.rk11.val
  else if h : r - 1 < 10 then BgsCode.unrankM (gd.rkM ⟨r - 1, h⟩).val
  else []

def goodDigestEquiv : GoodDigest ≃ HTPos × BgsChoice where
  toFun gd := (gd.htPos, gd.bgs)
  invFun p := ⟨p.1.1, p.1.2.1, p.1.2.2.1, p.1.2.2.2,
               p.2.uInit, p.2.leaves0, p.2.leaf11, p.2.rk0, p.2.rkM, p.2.rk11⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype GoodDigest := Fintype.ofEquiv _ goodDigestEquiv.symm

theorem card_goodDigest :
    Fintype.card GoodDigest = HT_INST * (2 ^ 50 * BGS_N0 * BGS_NM ^ 10 * BGS_NL) := by
  rw [Fintype.card_congr goodDigestEquiv, Fintype.card_prod, card_htPos, card_bgsChoice]

theorem GoodDigest.htLeaf_posNat (gd : GoodDigest) {l : Nat} (hl : l < 4) :
    htLeaf l gd.posNat = gd.htLeafAt l := by
  rcases l with _ | _ | _ | _ | k
  · exact htLeaf_htPosToNat_0 gd.htPos
  · exact htLeaf_htPosToNat_1 gd.htPos
  · exact htLeaf_htPosToNat_2 gd.htPos
  · exact htLeaf_htPosToNat_3 gd.htPos
  · omega

/-! ### Bit-Exact 4-Word `H_msg` Decoder (`decodeHMsgCarry` & `decodeHMsgTarget`) -/

/-- Extract the 54-bit top field `rem54 = w1 >> 10`. -/
def hMsgRem54 (a : BitVec 256) : Nat := (hMsgW1 a).toNat / 2 ^ 10

/-- Acceptance predicate on the 4 words of `H_msg`. -/
def hMsgCond (a : BitVec 256) : Prop :=
  let rem54 := hMsgRem54 a
  let w2 := (hMsgW2 a).toNat
  let w3 := (hMsgW3 a).toNat
  rem54 < HMSG_M1_LIM ∧
  w2 < HMSG_M2_LIM ∧
  w3 < HMSG_M2_LIM ∧
  (rem54 / HMSG_M1_BASE) * HMSG_Q2 + (w2 / HMSG_NM5) < HMSG_GATE_LIM

instance (a : BitVec 256) : Decidable (hMsgCond a) := by
  unfold hMsgCond; infer_instance

/-- Extract `GoodDigest` from a 256-bit `H_msg` answer (well-formed for all `a`). -/
def mkGoodDigestOfAns (a : BitVec 256) : GoodDigest :=
  let w0 := (hMsgW0 a).toNat
  let w1 := (hMsgW1 a).toNat
  let rem54 := w1 / 2 ^ 10
  let v1 := rem54 % HMSG_M1_BASE
  let posHi := v1 % HMSG_POS_ODD
  let rks := v1 / HMSG_POS_ODD
  let lf0Lo := w0 % 32
  let lf1Lo := (w0 / 32) % 32
  let lf2Val := (w0 / 2 ^ 10) % 512
  let lf3Lo := (w0 / 2 ^ 19) % 32
  let lf0Hi := posHi % 31
  let lf1Hi := (posHi / 31) % 31
  let lf3Hi := (posHi / (31 * 31)) % 13
  let lf0Val := lf0Hi * 32 + lf0Lo
  let lf1Val := lf1Hi * 32 + lf1Lo
  let lf3Val := lf3Hi * 32 + lf3Lo
  let uInitVal := (w0 / 2 ^ 24) % 16
  let leaves0Fn : Fin 11 → Fin BGS_U := fun r =>
    if r.val < 9 then
      ⟨(w0 / 2 ^ (28 + 4 * r.val)) % 16, Nat.mod_lt _ (by decide)⟩
    else if r.val = 9 then
      ⟨w1 % 16, Nat.mod_lt _ (by decide)⟩
    else
      ⟨(w1 / 16) % 16, Nat.mod_lt _ (by decide)⟩
  let leaf11Val := (w1 / 256) % 4
  let rk0Val := rks % BGS_N0
  let rk11Val := (rks / BGS_N0) % BGS_NL
  let rkMFn : Fin 10 → Fin BGS_NM := fun i =>
    if h : i.val < 5 then
      unpackRank5 (hMsgW2 a) ⟨i.val, h⟩
    else
      unpackRank5 (hMsgW3 a) ⟨i.val - 5, by omega⟩
  { lf0 := ⟨lf0Val, by
      have h1 : lf0Hi < 31 := Nat.mod_lt _ (by decide)
      have h2 : lf0Lo < 32 := Nat.mod_lt _ (by decide)
      show lf0Hi * 32 + lf0Lo < 992; omega⟩
    lf1 := ⟨lf1Val, by
      have h1 : lf1Hi < 31 := Nat.mod_lt _ (by decide)
      have h2 : lf1Lo < 32 := Nat.mod_lt _ (by decide)
      show lf1Hi * 32 + lf1Lo < 992; omega⟩
    lf2 := ⟨lf2Val, Nat.mod_lt _ (by decide)⟩
    lf3 := ⟨lf3Val, by
      have h1 : lf3Hi < 13 := Nat.mod_lt _ (by decide)
      have h2 : lf3Lo < 32 := Nat.mod_lt _ (by decide)
      show lf3Hi * 32 + lf3Lo < 416; omega⟩
    uInit := ⟨uInitVal, Nat.mod_lt _ (by decide)⟩
    leaves0 := leaves0Fn
    leaf11 := ⟨leaf11Val, Nat.mod_lt _ (by decide)⟩
    rk0 := ⟨rk0Val, Nat.mod_lt _ (by decide)⟩
    rkM := rkMFn
    rk11 := ⟨rk11Val, Nat.mod_lt _ (by decide)⟩ }

/-- Combined gate value `G = (rem54 / HMSG_M1_BASE) * HMSG_Q2 + (w2 / HMSG_NM5)`. -/
def hMsgGateVal (a : BitVec 256) : Nat :=
  (hMsgRem54 a / HMSG_M1_BASE) * HMSG_Q2 + ((hMsgW2 a).toNat / HMSG_NM5)

/-- Full 4-word `H_msg` decoder returning `(gd, carry_msg)` with `carry_msg < HMSG_T_MSG`. -/
def decodeHMsgCarry (a : BitVec 256) : Option (GoodDigest × Nat) :=
  if hMsgCond a then
    some (mkGoodDigestOfAns a, hMsgGateVal a % HMSG_T_MSG)
  else
    none

/-- Target-carry `H_msg` decoder matching `carry_msg = targetFn gd.lf3.val`. -/
def decodeHMsgTarget (targetFn : Nat → Nat) (a : BitVec 256) : Option GoodDigest :=
  match decodeHMsgCarry a with
  | some (gd, c) => if c = targetFn gd.lf3.val then some gd else none
  | none => none

theorem decodeHMsgCarry_carry_lt {a : BitVec 256} {gd : GoodDigest} {c : Nat}
    (h : decodeHMsgCarry a = some (gd, c)) : c < HMSG_T_MSG := by
  unfold decodeHMsgCarry at h
  split at h
  · cases h; exact Nat.mod_lt _ (by decide)
  · cases h

theorem decodeHMsgTarget_some_iff (targetFn : Nat → Nat) (a : BitVec 256) (gd : GoodDigest) :
    decodeHMsgTarget targetFn a = some gd ↔
      decodeHMsgCarry a = some (gd, targetFn gd.lf3.val) := by
  unfold decodeHMsgTarget
  cases h : decodeHMsgCarry a with
  | none => simp
  | some p =>
    rcases p with ⟨gd', c⟩
    simp only [Option.some.injEq, Prod.mk.injEq]
    by_cases hc : c = targetFn gd'.lf3.val
    · rw [if_pos hc]; constructor
      · rintro ⟨rfl⟩; exact ⟨rfl, hc⟩
      · rintro ⟨rfl, _⟩; rfl
    · rw [if_neg hc]; constructor
      · intro h0; cases h0
      · rintro ⟨rfl, h1⟩; exact absurd h1 hc

/-! ### Constructive Inverse & Exact Uniform Fiber Bijection -/

/-- Exact uniform fiber of `decodeHMsgCarry` / `decodeHMsgTarget`: `(gate_q, q3)`. -/
abbrev HMsgFiber := Fin HMSG_K_MSG × Fin HMSG_Q2

theorem card_hMsgFiber : Fintype.card HMsgFiber = HMSG_MULT := by
  simp [HMsgFiber, HMSG_MULT]

/-- Pack word 0 (`64 bits`): `lf0_lo[5], lf1_lo[5], lf2[9], lf3_lo[5], uInit[4], leaves[0..8][9×4]`. -/
def packHMsgW0 (gd : GoodDigest) : BitVec 64 :=
  let v :=
    (gd.lf0.val % 32)
    + (gd.lf1.val % 32) * 2 ^ 5
    + gd.lf2.val * 2 ^ 10
    + (gd.lf3.val % 32) * 2 ^ 19
    + gd.uInit.val * 2 ^ 24
    + (gd.leaves0 ⟨0, by decide⟩).val * 2 ^ 28
    + (gd.leaves0 ⟨1, by decide⟩).val * 2 ^ 32
    + (gd.leaves0 ⟨2, by decide⟩).val * 2 ^ 36
    + (gd.leaves0 ⟨3, by decide⟩).val * 2 ^ 40
    + (gd.leaves0 ⟨4, by decide⟩).val * 2 ^ 44
    + (gd.leaves0 ⟨5, by decide⟩).val * 2 ^ 48
    + (gd.leaves0 ⟨6, by decide⟩).val * 2 ^ 52
    + (gd.leaves0 ⟨7, by decide⟩).val * 2 ^ 56
    + (gd.leaves0 ⟨8, by decide⟩).val * 2 ^ 60
  BitVec.ofNat 64 v

/-- Pack word 1 (`64 bits`): `leaves[9][4], leaves[10][4], leaves[11][2], rem54[54]`. -/
def packHMsgW1 (gd : GoodDigest) (rem54 : Nat) : BitVec 64 :=
  let v :=
    (gd.leaves0 ⟨9, by decide⟩).val
    + (gd.leaves0 ⟨10, by decide⟩).val * 2 ^ 4
    + gd.leaf11.val * 2 ^ 8
    + rem54 * 2 ^ 10
  BitVec.ofNat 64 v

/-- Constructive encoder `(gd, c, fb) ↦ BitVec 256`. -/
def encodeGoodHMsgCarry (gd : GoodDigest) (c : Nat) (fb : HMsgFiber) : BitVec 256 :=
  let G := fb.1.val * HMSG_T_MSG + c
  let w1Q := G / HMSG_Q2
  let w2Q : Fin HMSG_Q2 := ⟨G % HMSG_Q2, Nat.mod_lt _ (by decide)⟩
  let posHi := (gd.lf0.val / 32) + 31 * ((gd.lf1.val / 32) + 31 * (gd.lf3.val / 32))
  let v1 := posHi + HMSG_POS_ODD * (gd.rk0.val + BGS_N0 * gd.rk11.val)
  let rem54 := v1 + HMSG_M1_BASE * w1Q
  let w0 := packHMsgW0 gd
  let w1 := packHMsgW1 gd rem54
  let w2 := packRank5 w2Q (fun j => gd.rkM ⟨j.val, by omega⟩)
  let w3 := packRank5 fb.2 (fun j => gd.rkM ⟨j.val + 5, by omega⟩)
  bv256OfWords w0 w1 w2 w3

private theorem packHMsgW0_toNat (gd : GoodDigest) :
    (packHMsgW0 gd).toNat =
      (gd.lf0.val % 32)
      + (gd.lf1.val % 32) * 2 ^ 5
      + gd.lf2.val * 2 ^ 10
      + (gd.lf3.val % 32) * 2 ^ 19
      + gd.uInit.val * 2 ^ 24
      + (gd.leaves0 ⟨0, by decide⟩).val * 2 ^ 28
      + (gd.leaves0 ⟨1, by decide⟩).val * 2 ^ 32
      + (gd.leaves0 ⟨2, by decide⟩).val * 2 ^ 36
      + (gd.leaves0 ⟨3, by decide⟩).val * 2 ^ 40
      + (gd.leaves0 ⟨4, by decide⟩).val * 2 ^ 44
      + (gd.leaves0 ⟨5, by decide⟩).val * 2 ^ 48
      + (gd.leaves0 ⟨6, by decide⟩).val * 2 ^ 52
      + (gd.leaves0 ⟨7, by decide⟩).val * 2 ^ 56
      + (gd.leaves0 ⟨8, by decide⟩).val * 2 ^ 60 := by
  unfold packHMsgW0
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have h0 : gd.lf0.val % 32 < 32 := Nat.mod_lt _ (by decide)
  have h1 : gd.lf1.val % 32 < 32 := Nat.mod_lt _ (by decide)
  have h2 : gd.lf2.val < 512 := gd.lf2.isLt
  have h3 : gd.lf3.val % 32 < 32 := Nat.mod_lt _ (by decide)
  have hu : gd.uInit.val < 16 := gd.uInit.isLt
  have hl0 : (gd.leaves0 ⟨0, by decide⟩).val < 16 := (gd.leaves0 ⟨0, by decide⟩).isLt
  have hl1 : (gd.leaves0 ⟨1, by decide⟩).val < 16 := (gd.leaves0 ⟨1, by decide⟩).isLt
  have hl2 : (gd.leaves0 ⟨2, by decide⟩).val < 16 := (gd.leaves0 ⟨2, by decide⟩).isLt
  have hl3 : (gd.leaves0 ⟨3, by decide⟩).val < 16 := (gd.leaves0 ⟨3, by decide⟩).isLt
  have hl4 : (gd.leaves0 ⟨4, by decide⟩).val < 16 := (gd.leaves0 ⟨4, by decide⟩).isLt
  have hl5 : (gd.leaves0 ⟨5, by decide⟩).val < 16 := (gd.leaves0 ⟨5, by decide⟩).isLt
  have hl6 : (gd.leaves0 ⟨6, by decide⟩).val < 16 := (gd.leaves0 ⟨6, by decide⟩).isLt
  have hl7 : (gd.leaves0 ⟨7, by decide⟩).val < 16 := (gd.leaves0 ⟨7, by decide⟩).isLt
  have hl8 : (gd.leaves0 ⟨8, by decide⟩).val < 16 := (gd.leaves0 ⟨8, by decide⟩).isLt
  omega

private theorem packHMsgW1_toNat (gd : GoodDigest) {rem54 : Nat} (hrem : rem54 < 2 ^ 54) :
    (packHMsgW1 gd rem54).toNat =
      (gd.leaves0 ⟨9, by decide⟩).val
      + (gd.leaves0 ⟨10, by decide⟩).val * 2 ^ 4
      + gd.leaf11.val * 2 ^ 8
      + rem54 * 2 ^ 10 := by
  unfold packHMsgW1
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have h9 : (gd.leaves0 ⟨9, by decide⟩).val < 16 := (gd.leaves0 ⟨9, by decide⟩).isLt
  have h10 : (gd.leaves0 ⟨10, by decide⟩).val < 16 := (gd.leaves0 ⟨10, by decide⟩).isLt
  have h11 : gd.leaf11.val < 4 := gd.leaf11.isLt
  omega

private theorem encode_posHi_lt (gd : GoodDigest) :
    (gd.lf0.val / 32) + 31 * ((gd.lf1.val / 32) + 31 * (gd.lf3.val / 32)) < HMSG_POS_ODD := by
  have h0 : gd.lf0.val < 992 := gd.lf0.isLt
  have h1 : gd.lf1.val < 992 := gd.lf1.isLt
  have h3 : gd.lf3.val < 416 := gd.lf3.isLt
  unfold HMSG_POS_ODD; omega

private theorem encode_v1_lt (gd : GoodDigest) :
    ((gd.lf0.val / 32) + 31 * ((gd.lf1.val / 32) + 31 * (gd.lf3.val / 32))) +
      HMSG_POS_ODD * (gd.rk0.val + BGS_N0 * gd.rk11.val) < HMSG_M1_BASE := by
  have hp := encode_posHi_lt gd
  have hr0 : gd.rk0.val < BGS_N0 := gd.rk0.isLt
  have hr11 : gd.rk11.val < BGS_NL := gd.rk11.isLt
  unfold HMSG_M1_BASE HMSG_POS_ODD BGS_N0 BGS_NL at *; omega

private theorem encode_gate_lt {c : Nat} (hc : c < HMSG_T_MSG) (fb : HMsgFiber) :
    fb.1.val * HMSG_T_MSG + c < HMSG_GATE_LIM := by
  have hq := fb.1.isLt
  unfold HMSG_GATE_LIM HMSG_T_MSG HMSG_K_MSG at *
  omega

private theorem encode_rem54_lt (gd : GoodDigest) {c : Nat} (hc : c < HMSG_T_MSG) (fb : HMsgFiber) :
    let G := fb.1.val * HMSG_T_MSG + c
    let posHi := (gd.lf0.val / 32) + 31 * ((gd.lf1.val / 32) + 31 * (gd.lf3.val / 32))
    let v1 := posHi + HMSG_POS_ODD * (gd.rk0.val + BGS_N0 * gd.rk11.val)
    v1 + HMSG_M1_BASE * (G / HMSG_Q2) < HMSG_M1_LIM := by
  dsimp only
  have hv1 := encode_v1_lt gd
  have hG : fb.1.val * HMSG_T_MSG + c < HMSG_Q1 * HMSG_Q2 :=
    lt_trans (encode_gate_lt hc fb) (by decide : HMSG_GATE_LIM < HMSG_Q1 * HMSG_Q2)
  have hw1Q : (fb.1.val * HMSG_T_MSG + c) / HMSG_Q2 < HMSG_Q1 :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < HMSG_Q2)).mpr hG
  have hm : HMSG_M1_BASE * ((fb.1.val * HMSG_T_MSG + c) / HMSG_Q2 + 1) ≤ HMSG_M1_LIM := by
    unfold HMSG_M1_LIM; rw [Nat.mul_comm HMSG_Q1 HMSG_M1_BASE]
    exact Nat.mul_le_mul_left _ hw1Q
  have hm' : HMSG_M1_BASE * ((fb.1.val * HMSG_T_MSG + c) / HMSG_Q2) + HMSG_M1_BASE ≤ HMSG_M1_LIM := by
    simpa [Nat.mul_add] using hm
  omega

private theorem div_mod_split {a b c base rad : Nat} (ha : a < base) (hb : b < rad) :
    (a + b * base + c * (rad * base)) / base % rad = b := by
  have h1 : a + b * base + c * (rad * base) = a + (b + c * rad) * base := by ring
  have hbase : 0 < base := by omega
  rw [h1, Nat.add_mul_div_right _ _ hbase, Nat.div_eq_of_lt ha, Nat.zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]

private theorem div_mod_top {a b base rad : Nat} (ha : a < base) (hb : b < rad) :
    (a + b * base) / base % rad = b := by
  have h := div_mod_split (c := 0) ha hb
  simpa using h

private theorem packHMsgW0_field_lo (gd : GoodDigest) :
    (packHMsgW0 gd).toNat % 32 = gd.lf0.val % 32 ∧
    (packHMsgW0 gd).toNat / 32 % 32 = gd.lf1.val % 32 ∧
    (packHMsgW0 gd).toNat / 2 ^ 10 % 512 = gd.lf2.val ∧
    (packHMsgW0 gd).toNat / 2 ^ 19 % 32 = gd.lf3.val % 32 ∧
    (packHMsgW0 gd).toNat / 2 ^ 24 % 16 = gd.uInit.val := by
  have h0Nat := packHMsgW0_toNat gd
  set x0 := gd.lf0.val % 32; set x1 := gd.lf1.val % 32; set x2 := gd.lf2.val
  set x3 := gd.lf3.val % 32; set xu := gd.uInit.val
  set y0 := (gd.leaves0 ⟨0, by decide⟩).val; set y1 := (gd.leaves0 ⟨1, by decide⟩).val
  set y2 := (gd.leaves0 ⟨2, by decide⟩).val; set y3 := (gd.leaves0 ⟨3, by decide⟩).val
  set y4 := (gd.leaves0 ⟨4, by decide⟩).val; set y5 := (gd.leaves0 ⟨5, by decide⟩).val
  set y6 := (gd.leaves0 ⟨6, by decide⟩).val; set y7 := (gd.leaves0 ⟨7, by decide⟩).val
  set y8 := (gd.leaves0 ⟨8, by decide⟩).val
  have hx0 : x0 < 32 := Nat.mod_lt _ (by decide)
  have hx1 : x1 < 32 := Nat.mod_lt _ (by decide)
  have hx2 : x2 < 512 := gd.lf2.isLt
  have hx3 : x3 < 32 := Nat.mod_lt _ (by decide)
  have hxu : xu < 16 := gd.uInit.isLt
  set tail := y0 + y1 * 2^4 + y2 * 2^8 + y3 * 2^12 + y4 * 2^16 + y5 * 2^20 + y6 * 2^24 + y7 * 2^28 + y8 * 2^32
  have hw : (packHMsgW0 gd).toNat = x0 + x1 * 2^5 + x2 * 2^10 + x3 * 2^19 + xu * 2^24 + tail * 2^28 := by
    rw [h0Nat]; dsimp only [tail]; ring
  rw [hw]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h : x0 + x1 * 2^5 + x2 * 2^10 + x3 * 2^19 + xu * 2^24 + tail * 2^28 =
        x0 + 32 * (x1 + x2 * 2^5 + x3 * 2^14 + xu * 2^19 + tail * 2^23) := by ring
    rw [h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx0]
  · have h := div_mod_split (base := 32) (rad := 32) (a := x0) (b := x1)
      (c := x2 + x3 * 2^9 + xu * 2^14 + tail * 2^18) hx0 hx1
    have heq : x0 + x1 * 2^5 + x2 * 2^10 + x3 * 2^19 + xu * 2^24 + tail * 2^28 =
        x0 + x1 * 32 + (x2 + x3 * 2^9 + xu * 2^14 + tail * 2^18) * (32 * 32) := by ring
    rwa [heq]
  · have h := div_mod_split (base := 2^10) (rad := 512) (a := x0 + x1 * 2^5) (b := x2)
      (c := x3 + xu * 2^5 + tail * 2^9) (by omega) hx2
    have heq : x0 + x1 * 2^5 + x2 * 2^10 + x3 * 2^19 + xu * 2^24 + tail * 2^28 =
        (x0 + x1 * 2^5) + x2 * 2^10 + (x3 + xu * 2^5 + tail * 2^9) * (512 * 2^10) := by ring
    rwa [heq]
  · have h := div_mod_split (base := 2^19) (rad := 32) (a := x0 + x1 * 2^5 + x2 * 2^10) (b := x3)
      (c := xu + tail * 2^4) (by omega) hx3
    have heq : x0 + x1 * 2^5 + x2 * 2^10 + x3 * 2^19 + xu * 2^24 + tail * 2^28 =
        (x0 + x1 * 2^5 + x2 * 2^10) + x3 * 2^19 + (xu + tail * 2^4) * (32 * 2^19) := by ring
    rwa [heq]
  · have h := div_mod_split (base := 2^24) (rad := 16) (a := x0 + x1 * 2^5 + x2 * 2^10 + x3 * 2^19) (b := xu)
      (c := tail) (by omega) hxu
    have heq : x0 + x1 * 2^5 + x2 * 2^10 + x3 * 2^19 + xu * 2^24 + tail * 2^28 =
        (x0 + x1 * 2^5 + x2 * 2^10 + x3 * 2^19) + xu * 2^24 + tail * (16 * 2^24) := by ring
    rwa [heq]

private theorem packHMsgW0_leaves (gd : GoodDigest) :
    ∀ (k : Nat) (hk : k < 9), (packHMsgW0 gd).toNat / 2 ^ (28 + 4 * k) % 16 = (gd.leaves0 ⟨k, by omega⟩).val := by
  have h0Nat := packHMsgW0_toNat gd
  set p0 := gd.lf0.val % 32 + gd.lf1.val % 32 * 2^5 + gd.lf2.val * 2^10 + gd.lf3.val % 32 * 2^19 + gd.uInit.val * 2^24
  have hp0 : p0 < 2 ^ 28 := by
    have h0 : gd.lf0.val % 32 < 32 := Nat.mod_lt _ (by decide)
    have h1 : gd.lf1.val % 32 < 32 := Nat.mod_lt _ (by decide)
    have h2 : gd.lf2.val < 512 := gd.lf2.isLt
    have h3 : gd.lf3.val % 32 < 32 := Nat.mod_lt _ (by decide)
    have hu : gd.uInit.val < 16 := gd.uInit.isLt
    dsimp only [p0]; omega
  set y0 := (gd.leaves0 ⟨0, by decide⟩).val; set y1 := (gd.leaves0 ⟨1, by decide⟩).val
  set y2 := (gd.leaves0 ⟨2, by decide⟩).val; set y3 := (gd.leaves0 ⟨3, by decide⟩).val
  set y4 := (gd.leaves0 ⟨4, by decide⟩).val; set y5 := (gd.leaves0 ⟨5, by decide⟩).val
  set y6 := (gd.leaves0 ⟨6, by decide⟩).val; set y7 := (gd.leaves0 ⟨7, by decide⟩).val
  set y8 := (gd.leaves0 ⟨8, by decide⟩).val
  have hl0 : y0 < 16 := (gd.leaves0 ⟨0, by decide⟩).isLt
  have hl1 : y1 < 16 := (gd.leaves0 ⟨1, by decide⟩).isLt
  have hl2 : y2 < 16 := (gd.leaves0 ⟨2, by decide⟩).isLt
  have hl3 : y3 < 16 := (gd.leaves0 ⟨3, by decide⟩).isLt
  have hl4 : y4 < 16 := (gd.leaves0 ⟨4, by decide⟩).isLt
  have hl5 : y5 < 16 := (gd.leaves0 ⟨5, by decide⟩).isLt
  have hl6 : y6 < 16 := (gd.leaves0 ⟨6, by decide⟩).isLt
  have hl7 : y7 < 16 := (gd.leaves0 ⟨7, by decide⟩).isLt
  have hl8 : y8 < 16 := (gd.leaves0 ⟨8, by decide⟩).isLt
  set hi := y0 + y1 * 16 + y2 * 16^2 + y3 * 16^3 + y4 * 16^4 + y5 * 16^5 + y6 * 16^6 + y7 * 16^7 + y8 * 16^8
  have hw : (packHMsgW0 gd).toNat = p0 + hi * 2 ^ 28 := by
    rw [h0Nat]; dsimp only [p0, hi]; ring
  have hdiv28 : (packHMsgW0 gd).toNat / 2 ^ 28 = hi := by
    rw [hw, Nat.add_mul_div_right _ _ (by decide : 0 < 2^28), Nat.div_eq_of_lt hp0, Nat.zero_add]
  intro k hk
  have hpow : 2 ^ (28 + 4 * k) = 2 ^ 28 * 16 ^ k := by
    rw [pow_add, show (16 : Nat) = 2 ^ 4 by decide, ← pow_mul]
  rw [hpow, ← Nat.div_div_eq_div_mul, hdiv28]
  interval_cases k <;> (dsimp only [hi]; omega)

private theorem mkGoodDigestOfAns_eq_of_words (a : BitVec 256) (gd : GoodDigest)
    (rem54 _w1Q : Nat) (w2Q q3 : Fin HMSG_Q2)
    (hrem54Lt : rem54 < 2 ^ 54)
    (hremEq : hMsgRem54 a = rem54)
    (hremMod : rem54 % HMSG_M1_BASE =
      ((gd.lf0.val / 32) + 31 * ((gd.lf1.val / 32) + 31 * (gd.lf3.val / 32))) +
        HMSG_POS_ODD * (gd.rk0.val + BGS_N0 * gd.rk11.val))
    (hw0 : hMsgW0 a = packHMsgW0 gd)
    (hw1 : hMsgW1 a = packHMsgW1 gd rem54)
    (hw2 : hMsgW2 a = packRank5 w2Q (fun j => gd.rkM ⟨j.val, by omega⟩))
    (hw3 : hMsgW3 a = packRank5 q3 (fun j => gd.rkM ⟨j.val + 5, by omega⟩)) :
    mkGoodDigestOfAns a = gd := by
  set posHi := (gd.lf0.val / 32) + 31 * ((gd.lf1.val / 32) + 31 * (gd.lf3.val / 32))
  set v1 := posHi + HMSG_POS_ODD * (gd.rk0.val + BGS_N0 * gd.rk11.val)
  have hpLt : posHi < HMSG_POS_ODD := encode_posHi_lt gd
  have hv1Mod : v1 % HMSG_POS_ODD = posHi := by
    rw [show v1 = posHi + HMSG_POS_ODD * (gd.rk0.val + BGS_N0 * gd.rk11.val) from rfl,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hpLt]
  have hv1Div : v1 / HMSG_POS_ODD = gd.rk0.val + BGS_N0 * gd.rk11.val := by
    rw [show v1 = posHi + HMSG_POS_ODD * (gd.rk0.val + BGS_N0 * gd.rk11.val) from rfl,
      Nat.add_mul_div_left _ _ (by decide : 0 < HMSG_POS_ODD),
      Nat.div_eq_of_lt hpLt, Nat.zero_add]
  obtain ⟨hw0_0, hw0_1, hw0_2, hw0_3, hw0_u⟩ := packHMsgW0_field_lo gd
  have h1Nat : (hMsgW1 a).toNat = (packHMsgW1 gd rem54).toNat := by rw [hw1]
  rw [packHMsgW1_toNat gd hrem54Lt] at h1Nat
  have hlf0Lt : gd.lf0.val < 992 := gd.lf0.isLt
  have hlf1Lt : gd.lf1.val < 992 := gd.lf1.isLt
  have hlf3Lt : gd.lf3.val < 416 := gd.lf3.isLt
  have hl9 : (gd.leaves0 ⟨9, by decide⟩).val < 16 := (gd.leaves0 ⟨9, by decide⟩).isLt
  have hl10 : (gd.leaves0 ⟨10, by decide⟩).val < 16 := (gd.leaves0 ⟨10, by decide⟩).isLt
  have hl11 : gd.leaf11.val < 4 := gd.leaf11.isLt
  have hr0Lt : gd.rk0.val < BGS_N0 := gd.rk0.isLt
  have hr11Lt : gd.rk11.val < BGS_NL := gd.rk11.isLt
  have hrem' : (hMsgW1 a).toNat / 2 ^ 10 = rem54 := hremEq
  have hmk : ∀ (g1 g2 : GoodDigest),
      g1.lf0 = g2.lf0 → g1.lf1 = g2.lf1 → g1.lf2 = g2.lf2 → g1.lf3 = g2.lf3 →
      g1.uInit = g2.uInit → g1.leaves0 = g2.leaves0 → g1.leaf11 = g2.leaf11 →
      g1.rk0 = g2.rk0 → g1.rkM = g2.rkM → g1.rk11 = g2.rk11 → g1 = g2 := by
    rintro ⟨_,_,_,_,_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_,_,_,_,_⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl; rfl
  apply hmk
  · apply Fin.ext; dsimp only [mkGoodDigestOfAns]
    rw [hrem', hremMod, hv1Mod, hw0, hw0_0]; dsimp only [posHi]; omega
  · apply Fin.ext; dsimp only [mkGoodDigestOfAns]
    rw [hrem', hremMod, hv1Mod, hw0, hw0_1]; dsimp only [posHi]; omega
  · apply Fin.ext; dsimp only [mkGoodDigestOfAns]; rw [hw0]; exact hw0_2
  · apply Fin.ext; dsimp only [mkGoodDigestOfAns]
    rw [hrem', hremMod, hv1Mod, hw0, hw0_3]
    have hdiv : posHi / (31 * 31) = gd.lf3.val / 32 := by
      have : 31 * 31 = 961 := by decide
      rw [this]; dsimp only [posHi]; omega
    rw [hdiv]; omega
  · apply Fin.ext; dsimp only [mkGoodDigestOfAns]; rw [hw0]; exact hw0_u
  · funext r
    by_cases hr9 : r.val < 9
    · apply Fin.ext; dsimp only [mkGoodDigestOfAns]
      simp only [hr9, ↓reduceIte]; rw [hw0]; exact packHMsgW0_leaves gd r.val hr9
    · by_cases hr9e : r.val = 9
      · apply Fin.ext; dsimp only [mkGoodDigestOfAns]
        rw [if_neg hr9, if_pos hr9e]; dsimp only; rw [h1Nat]
        have hrEq : r = ⟨9, by decide⟩ := Fin.ext hr9e
        have h9 : (gd.leaves0 ⟨9, by decide⟩).val < 16 := (gd.leaves0 ⟨9, by decide⟩).isLt
        have h10 : (gd.leaves0 ⟨10, by decide⟩).val < 16 := (gd.leaves0 ⟨10, by decide⟩).isLt
        have h11 : gd.leaf11.val < 4 := gd.leaf11.isLt
        rw [hrEq]; omega
      · apply Fin.ext; dsimp only [mkGoodDigestOfAns]
        rw [if_neg hr9, if_neg hr9e]; dsimp only; rw [h1Nat]
        have hr10 : r.val = 10 := by have := r.isLt; omega
        have hrEq : r = ⟨10, by decide⟩ := Fin.ext hr10
        have h9 : (gd.leaves0 ⟨9, by decide⟩).val < 16 := (gd.leaves0 ⟨9, by decide⟩).isLt
        have h10 : (gd.leaves0 ⟨10, by decide⟩).val < 16 := (gd.leaves0 ⟨10, by decide⟩).isLt
        have h11 : gd.leaf11.val < 4 := gd.leaf11.isLt
        rw [hrEq]; omega
  · apply Fin.ext; dsimp only [mkGoodDigestOfAns]; rw [h1Nat]; omega
  · apply Fin.ext; dsimp only [mkGoodDigestOfAns]; rw [hrem', hremMod, hv1Div]; unfold BGS_N0 at *; omega
  · funext i; dsimp only [mkGoodDigestOfAns]
    by_cases hi : i.val < 5
    · rw [dif_pos hi, hw2, unpackRank5_packRank5]
    · rw [dif_neg hi, hw3, unpackRank5_packRank5]
      congr 1; apply Fin.ext; dsimp only; omega
  · apply Fin.ext; dsimp only [mkGoodDigestOfAns]; rw [hrem', hremMod, hv1Div]; unfold BGS_N0 BGS_NL at *; omega

theorem decodeHMsgCarry_encodeGoodHMsgCarry (gd : GoodDigest) {c : Nat} (hc : c < HMSG_T_MSG)
    (fb : HMsgFiber) : decodeHMsgCarry (encodeGoodHMsgCarry gd c fb) = some (gd, c) := by
  let G := fb.1.val * HMSG_T_MSG + c
  let w1Q := G / HMSG_Q2
  let w2Q : Fin HMSG_Q2 := ⟨G % HMSG_Q2, Nat.mod_lt _ (by decide)⟩
  let posHi := (gd.lf0.val / 32) + 31 * ((gd.lf1.val / 32) + 31 * (gd.lf3.val / 32))
  let v1 := posHi + HMSG_POS_ODD * (gd.rk0.val + BGS_N0 * gd.rk11.val)
  let rem54 := v1 + HMSG_M1_BASE * w1Q
  let a := encodeGoodHMsgCarry gd c fb
  have hremLim : rem54 < HMSG_M1_LIM := encode_rem54_lt gd hc fb
  have hrem54Lt : rem54 < 2 ^ 54 := lt_trans hremLim (by decide)
  have hw0 : hMsgW0 a = packHMsgW0 gd := bv256_extract_w0 _ _ _ _
  have hw1 : hMsgW1 a = packHMsgW1 gd rem54 := bv256_extract_w1 _ _ _ _
  have hw2 : hMsgW2 a = packRank5 w2Q (fun j => gd.rkM ⟨j.val, by omega⟩) := bv256_extract_w2 _ _ _ _
  have hw3 : hMsgW3 a = packRank5 fb.2 (fun j => gd.rkM ⟨j.val + 5, by omega⟩) := bv256_extract_w3 _ _ _ _
  have hremEq : hMsgRem54 a = rem54 := by
    unfold hMsgRem54; rw [hw1, packHMsgW1_toNat gd hrem54Lt]
    have h9 : (gd.leaves0 ⟨9, by decide⟩).val < 16 := (gd.leaves0 ⟨9, by decide⟩).isLt
    have h10 : (gd.leaves0 ⟨10, by decide⟩).val < 16 := (gd.leaves0 ⟨10, by decide⟩).isLt
    have h11 : gd.leaf11.val < 4 := gd.leaf11.isLt
    omega
  have hw2Lim : (hMsgW2 a).toNat < HMSG_M2_LIM := by rw [hw2]; exact packRank5_lt_lim _ _
  have hw3Lim : (hMsgW3 a).toNat < HMSG_M2_LIM := by rw [hw3]; exact packRank5_lt_lim _ _
  have hv1Lt : v1 < HMSG_M1_BASE := encode_v1_lt gd
  have hremDiv : rem54 / HMSG_M1_BASE = w1Q := by
    rw [show rem54 = v1 + HMSG_M1_BASE * w1Q from rfl,
      Nat.add_mul_div_left _ _ (by decide : 0 < HMSG_M1_BASE),
      Nat.div_eq_of_lt hv1Lt, Nat.zero_add]
  have hremMod : rem54 % HMSG_M1_BASE = v1 := by
    rw [show rem54 = v1 + HMSG_M1_BASE * w1Q from rfl,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv1Lt]
  have hw2Div : (hMsgW2 a).toNat / HMSG_NM5 = w2Q.val := by rw [hw2]; exact packRank5_div _ _
  have hGateEq : hMsgGateVal a = G := by
    unfold hMsgGateVal
    rw [hremEq, hremDiv, hw2Div]
    show (G / HMSG_Q2) * HMSG_Q2 + G % HMSG_Q2 = G
    rw [Nat.mul_comm]; exact Nat.div_add_mod G HMSG_Q2
  have hGateLim : hMsgGateVal a < HMSG_GATE_LIM := by rw [hGateEq]; exact encode_gate_lt hc fb
  have hCond : hMsgCond a := ⟨by rw [hremEq]; exact hremLim, hw2Lim, hw3Lim, hGateLim⟩
  have hCarry : hMsgGateVal a % HMSG_T_MSG = c := by
    rw [hGateEq]
    show (fb.1.val * HMSG_T_MSG + c) % HMSG_T_MSG = c
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
  have hGd : mkGoodDigestOfAns a = gd :=
    mkGoodDigestOfAns_eq_of_words a gd rem54 w1Q w2Q fb.2 hrem54Lt hremEq hremMod hw0 hw1 hw2 hw3
  change decodeHMsgCarry a = some (gd, c)
  unfold decodeHMsgCarry
  rw [if_pos hCond, hGd, hCarry]

private theorem decodeHMsgCarry_cond {a : BitVec 256} (ha : (decodeHMsgCarry a).isSome = true) :
    hMsgCond a := by
  unfold decodeHMsgCarry at ha
  by_cases hc : hMsgCond a
  · exact hc
  · rw [if_neg hc] at ha; simp at ha

/-- Extract the uniform fiber `(gate_q, q3)` from an accepted `H_msg` answer. -/
def extractHMsgCarryFiber (a : BitVec 256) (ha : (decodeHMsgCarry a).isSome = true) : HMsgFiber :=
  have hc := decodeHMsgCarry_cond ha
  (⟨hMsgGateVal a / HMSG_T_MSG, by
     have hG : hMsgGateVal a < HMSG_K_MSG * HMSG_T_MSG := hc.2.2.2
     rw [Nat.mul_comm] at hG
     exact (Nat.div_lt_iff_lt_mul (by decide : 0 < HMSG_T_MSG)).mpr hG⟩,
   ⟨(hMsgW3 a).toNat / HMSG_NM5, by
     have hw3 : (hMsgW3 a).toNat < HMSG_Q2 * HMSG_NM5 := hc.2.2.1
     rw [Nat.mul_comm] at hw3
     exact (Nat.div_lt_iff_lt_mul (by decide : 0 < HMSG_NM5)).mpr hw3⟩)

private theorem encodeGoodHMsgCarry_of_decode {a : BitVec 256} {gd : GoodDigest} {c : Nat}
    (hdec : decodeHMsgCarry a = some (gd, c)) (ha : (decodeHMsgCarry a).isSome = true) :
    encodeGoodHMsgCarry gd c (extractHMsgCarryFiber a ha) = a := by
  have hc := decodeHMsgCarry_cond ha
  have hpair : (mkGoodDigestOfAns a, hMsgGateVal a % HMSG_T_MSG) = (gd, c) := by
    have h1 : decodeHMsgCarry a = some (mkGoodDigestOfAns a, hMsgGateVal a % HMSG_T_MSG) := by
      unfold decodeHMsgCarry; rw [if_pos hc]
    exact Option.some.inj (h1.symm.trans hdec)
  have hgdEq : gd = mkGoodDigestOfAns a := (congrArg Prod.fst hpair).symm
  have hcEq : c = hMsgGateVal a % HMSG_T_MSG := (congrArg Prod.snd hpair).symm
  subst hgdEq; subst hcEq
  have hGateRec : (hMsgGateVal a / HMSG_T_MSG) * HMSG_T_MSG + hMsgGateVal a % HMSG_T_MSG = hMsgGateVal a := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
  have hw2DivLt : (hMsgW2 a).toNat / HMSG_NM5 < HMSG_Q2 := by
    have h2 : (hMsgW2 a).toNat < HMSG_Q2 * HMSG_NM5 := hc.2.1
    rw [Nat.mul_comm] at h2
    exact (Nat.div_lt_iff_lt_mul (by decide : 0 < HMSG_NM5)).mpr h2
  have hGDiv : hMsgGateVal a / HMSG_Q2 = hMsgRem54 a / HMSG_M1_BASE := by
    unfold hMsgGateVal
    rw [Nat.mul_comm, Nat.mul_add_div (by decide : 0 < HMSG_Q2),
      Nat.div_eq_of_lt hw2DivLt, Nat.add_zero]
  have hGMod : hMsgGateVal a % HMSG_Q2 = (hMsgW2 a).toNat / HMSG_NM5 := by
    unfold hMsgGateVal
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hw2DivLt]
  apply bv256_ext_words
  · rw [encodeGoodHMsgCarry, bv256_extract_w0]
    apply BitVec.eq_of_toNat_eq
    rw [packHMsgW0_toNat]
    have hw0Lt : (hMsgW0 a).toNat < 2 ^ 64 := (hMsgW0 a).isLt
    dsimp only [mkGoodDigestOfAns]
    simp only [show (0 : Nat) < 9 by decide, show (1 : Nat) < 9 by decide, show (2 : Nat) < 9 by decide,
      show (3 : Nat) < 9 by decide, show (4 : Nat) < 9 by decide, show (5 : Nat) < 9 by decide,
      show (6 : Nat) < 9 by decide, show (7 : Nat) < 9 by decide, show (8 : Nat) < 9 by decide, ↓reduceIte]
    omega
  · rw [encodeGoodHMsgCarry, bv256_extract_w1]
    dsimp only [extractHMsgCarryFiber]
    rw [hGateRec, hGDiv]
    have hv1Rec :
        (((mkGoodDigestOfAns a).lf0.val / 32) +
          31 * (((mkGoodDigestOfAns a).lf1.val / 32) + 31 * ((mkGoodDigestOfAns a).lf3.val / 32))) +
        HMSG_POS_ODD * ((mkGoodDigestOfAns a).rk0.val + BGS_N0 * (mkGoodDigestOfAns a).rk11.val) =
        hMsgRem54 a % HMSG_M1_BASE := by
      dsimp only [mkGoodDigestOfAns, hMsgRem54]
      set v1 := ((hMsgW1 a).toNat / 2 ^ 10) % HMSG_M1_BASE
      have hv1Lt : v1 < HMSG_M1_BASE := Nat.mod_lt _ (by decide)
      have hposLt : v1 % HMSG_POS_ODD < 12493 := Nat.mod_lt _ (by decide)
      have hrksLt : v1 / HMSG_POS_ODD < BGS_N0 * BGS_NL := by
        unfold HMSG_M1_BASE HMSG_POS_ODD BGS_N0 BGS_NL at hv1Lt
        unfold HMSG_POS_ODD BGS_N0 BGS_NL; omega
      unfold HMSG_POS_ODD BGS_N0 BGS_NL at *
      omega
    have hremRec :
        (((mkGoodDigestOfAns a).lf0.val / 32) +
          31 * (((mkGoodDigestOfAns a).lf1.val / 32) + 31 * ((mkGoodDigestOfAns a).lf3.val / 32))) +
        HMSG_POS_ODD * ((mkGoodDigestOfAns a).rk0.val + BGS_N0 * (mkGoodDigestOfAns a).rk11.val) +
        HMSG_M1_BASE * (hMsgRem54 a / HMSG_M1_BASE) = hMsgRem54 a := by
      rw [hv1Rec, Nat.add_comm, Nat.div_add_mod]
    rw [hremRec]
    apply BitVec.eq_of_toNat_eq
    have hremLt : hMsgRem54 a < 2 ^ 54 := lt_trans hc.1 (by decide)
    rw [packHMsgW1_toNat _ hremLt]
    dsimp only [mkGoodDigestOfAns, hMsgRem54]
    simp only [show ¬ ((9 : Nat) < 9) by decide,
      show ¬ ((10 : Nat) < 9) by decide, show ¬ ((10 : Nat) = 9) by decide, ↓reduceIte]
    have hw1Lt : (hMsgW1 a).toNat < 2 ^ 64 := (hMsgW1 a).isLt
    omega
  · rw [encodeGoodHMsgCarry, bv256_extract_w2]
    dsimp only [extractHMsgCarryFiber]
    have hq2 : (⟨((hMsgGateVal a / HMSG_T_MSG) * HMSG_T_MSG + hMsgGateVal a % HMSG_T_MSG) % HMSG_Q2,
        Nat.mod_lt _ (by decide)⟩ : Fin HMSG_Q2) =
        ⟨(hMsgW2 a).toNat / HMSG_NM5, hw2DivLt⟩ := by
      apply Fin.ext; dsimp only; rw [hGateRec, hGMod]
    rw [hq2]
    have hd2 : (fun j : Fin 5 => (mkGoodDigestOfAns a).rkM ⟨j.val, by omega⟩) = unpackRank5 (hMsgW2 a) := by
      funext j; dsimp only [mkGoodDigestOfAns]; rw [dif_pos j.isLt]
    rw [hd2]
    exact packRank5_unpackRank5 hc.2.1
  · rw [encodeGoodHMsgCarry, bv256_extract_w3]
    dsimp only [extractHMsgCarryFiber]
    have hd3 : (fun j : Fin 5 => (mkGoodDigestOfAns a).rkM ⟨j.val + 5, by omega⟩) = unpackRank5 (hMsgW3 a) := by
      funext j; dsimp only [mkGoodDigestOfAns]
      rw [dif_neg (by omega : ¬ j.val + 5 < 5)]
      simp only [Nat.add_sub_cancel]
    rw [hd3]
    exact packRank5_unpackRank5 hc.2.2.1

private theorem extractHMsgCarryFiber_encode (gd : GoodDigest) {c : Nat} (hc : c < HMSG_T_MSG)
    (fb : HMsgFiber) (ha : (decodeHMsgCarry (encodeGoodHMsgCarry gd c fb)).isSome = true) :
    extractHMsgCarryFiber (encodeGoodHMsgCarry gd c fb) ha = fb := by
  rcases fb with ⟨gateQ, q3⟩
  let G := gateQ.val * HMSG_T_MSG + c
  let w1Q := G / HMSG_Q2
  let w2Q : Fin HMSG_Q2 := ⟨G % HMSG_Q2, Nat.mod_lt _ (by decide)⟩
  let posHi := (gd.lf0.val / 32) + 31 * ((gd.lf1.val / 32) + 31 * (gd.lf3.val / 32))
  let v1 := posHi + HMSG_POS_ODD * (gd.rk0.val + BGS_N0 * gd.rk11.val)
  let rem54 := v1 + HMSG_M1_BASE * w1Q
  let a := encodeGoodHMsgCarry gd c (gateQ, q3)
  have hrem54Lt : rem54 < 2 ^ 54 := lt_trans (encode_rem54_lt gd hc (gateQ, q3)) (by decide)
  have hw1 : hMsgW1 a = packHMsgW1 gd rem54 := bv256_extract_w1 _ _ _ _
  have hw2 : hMsgW2 a = packRank5 w2Q (fun j => gd.rkM ⟨j.val, by omega⟩) := bv256_extract_w2 _ _ _ _
  have hw3 : hMsgW3 a = packRank5 q3 (fun j => gd.rkM ⟨j.val + 5, by omega⟩) := bv256_extract_w3 _ _ _ _
  have hremEq : hMsgRem54 a = rem54 := by
    unfold hMsgRem54; rw [hw1, packHMsgW1_toNat gd hrem54Lt]
    have h9 : (gd.leaves0 ⟨9, by decide⟩).val < 16 := (gd.leaves0 ⟨9, by decide⟩).isLt
    have h10 : (gd.leaves0 ⟨10, by decide⟩).val < 16 := (gd.leaves0 ⟨10, by decide⟩).isLt
    have h11 : gd.leaf11.val < 4 := gd.leaf11.isLt
    omega
  have hv1Lt : v1 < HMSG_M1_BASE := encode_v1_lt gd
  have hremDiv : rem54 / HMSG_M1_BASE = w1Q := by
    rw [show rem54 = v1 + HMSG_M1_BASE * w1Q from rfl,
      Nat.add_mul_div_left _ _ (by decide : 0 < HMSG_M1_BASE),
      Nat.div_eq_of_lt hv1Lt, Nat.zero_add]
  have hw2Div : (hMsgW2 a).toNat / HMSG_NM5 = w2Q.val := by rw [hw2]; exact packRank5_div _ _
  have hGateEq : hMsgGateVal a = G := by
    unfold hMsgGateVal; rw [hremEq, hremDiv, hw2Div]
    show (G / HMSG_Q2) * HMSG_Q2 + G % HMSG_Q2 = G
    rw [Nat.mul_comm]; exact Nat.div_add_mod G HMSG_Q2
  change extractHMsgCarryFiber a ha = (gateQ, q3)
  unfold extractHMsgCarryFiber
  refine Prod.ext ?_ ?_
  · apply Fin.ext; dsimp only
    rw [hGateEq]
    show (gateQ.val * HMSG_T_MSG + c) / HMSG_T_MSG = gateQ.val
    rw [Nat.mul_comm, Nat.mul_add_div (by decide : 0 < HMSG_T_MSG), Nat.div_eq_of_lt hc, Nat.add_zero]
  · apply Fin.ext; dsimp only
    rw [hw3]; exact packRank5_div _ _

private def decodeHMsgCarryToFun (a : BitVec 256) (ha : (decodeHMsgCarry a).isSome = true) :
    (GoodDigest × Fin HMSG_T_MSG) × HMsgFiber :=
  match h : decodeHMsgCarry a with
  | some (gd, c) => ((gd, ⟨c, decodeHMsgCarry_carry_lt h⟩), extractHMsgCarryFiber a ha)
  | none => False.elim (by rw [h] at ha; exact Bool.false_ne_true ha)

private theorem decodeHMsgCarryToFun_eq (a : BitVec 256) (gd : GoodDigest) (c : Fin HMSG_T_MSG)
    (fb : HMsgFiber) (hdec : decodeHMsgCarry a = some (gd, c.val))
    (hfb : ∀ ha, extractHMsgCarryFiber a ha = fb) (ha : (decodeHMsgCarry a).isSome = true) :
    decodeHMsgCarryToFun a ha = ((gd, c), fb) := by
  unfold decodeHMsgCarryToFun
  split
  · rename_i gd' c' h'
    rw [hdec] at h'
    rcases Prod.mk.inj (Option.some.inj h') with ⟨rfl, hc⟩
    exact Prod.ext (Prod.ext rfl (Fin.ext hc.symm)) (hfb ha)
  · rename_i h'; rw [hdec] at h'; cases h'

private theorem decodeHMsgCarryToFun_left (a : BitVec 256) (ha : (decodeHMsgCarry a).isSome = true) :
    let p := decodeHMsgCarryToFun a ha
    encodeGoodHMsgCarry p.1.1 p.1.2.val p.2 = a := by
  unfold decodeHMsgCarryToFun
  split
  · rename_i gd c h
    exact encodeGoodHMsgCarry_of_decode h ha
  · rename_i h; rw [h] at ha; exact False.elim (Bool.false_ne_true ha)

/-- Exact constructive bijection `{a // (decodeHMsgCarry a).isSome} ≃ (GoodDigest × Fin HMSG_T_MSG) × HMsgFiber`. -/
def decodeHMsgCarryEquiv :
    {a : BitVec 256 // (decodeHMsgCarry a).isSome = true} ≃ (GoodDigest × Fin HMSG_T_MSG) × HMsgFiber where
  toFun a := decodeHMsgCarryToFun a.1 a.2
  invFun p := ⟨encodeGoodHMsgCarry p.1.1 p.1.2.val p.2, by
    rw [decodeHMsgCarry_encodeGoodHMsgCarry p.1.1 p.1.2.isLt p.2]; rfl⟩
  left_inv a := Subtype.ext (decodeHMsgCarryToFun_left a.1 a.2)
  right_inv := fun ⟨⟨gd, c⟩, fb⟩ =>
    decodeHMsgCarryToFun_eq (encodeGoodHMsgCarry gd c.val fb) gd c fb
      (decodeHMsgCarry_encodeGoodHMsgCarry gd c.isLt fb)
      (extractHMsgCarryFiber_encode gd c.isLt fb) _

theorem decodeHMsgCarry_some_iff (a : BitVec 256) (gd : GoodDigest) (c : Nat) :
    decodeHMsgCarry a = some (gd, c) ↔
      c < HMSG_T_MSG ∧ ∃ fb : HMsgFiber, a = encodeGoodHMsgCarry gd c fb := by
  constructor
  · intro h
    have ha : (decodeHMsgCarry a).isSome = true := by rw [h]; rfl
    exact ⟨decodeHMsgCarry_carry_lt h, extractHMsgCarryFiber a ha, (encodeGoodHMsgCarry_of_decode h ha).symm⟩
  · rintro ⟨hc, fb, rfl⟩
    exact decodeHMsgCarry_encodeGoodHMsgCarry gd hc fb

private theorem option_get_eq_of_eq_some {α : Type*} {o : Option α} {x : α}
    (h : o = some x) (hs : o.isSome = true) : o.get hs = x :=
  Option.some.inj ((Option.some_get hs).trans h)

private theorem hmsgTarget_right_inv (targetFn : Nat → Nat) (gd : GoodDigest) (fb : HMsgFiber)
    (a : BitVec 256) (hdecT : decodeHMsgTarget targetFn a = some gd)
    (hfb : ∀ haC, extractHMsgCarryFiber a haC = fb)
    (haT : (decodeHMsgTarget targetFn a).isSome = true) :
    (let gd' := Option.get _ haT
     have hcarry : decodeHMsgCarry a = some (gd', targetFn gd'.lf3.val) :=
       (decodeHMsgTarget_some_iff targetFn a gd').mp (Option.some_get haT).symm
     (gd', extractHMsgCarryFiber a (by rw [hcarry]; rfl))) = (gd, fb) :=
  let gd' := Option.get _ haT
  have hcarry : decodeHMsgCarry a = some (gd', targetFn gd'.lf3.val) :=
    (decodeHMsgTarget_some_iff targetFn a gd').mp (Option.some_get haT).symm
  Prod.ext (option_get_eq_of_eq_some hdecT haT) (hfb (by rw [hcarry]; rfl))

/-- Exact constructive bijection for ANY fixed target-carry function `targetFn : Nat → Nat`
    (`∀ lf3 < 416, targetFn lf3 < HMSG_T_MSG`): every `GoodDigest` has exact multiplicity `HMSG_MULT`. -/
private def decodeHMsgTargetToFun (targetFn : Nat → Nat) (a : BitVec 256)
    (ha : (decodeHMsgTarget targetFn a).isSome = true) : GoodDigest × HMsgFiber :=
  match h : decodeHMsgTarget targetFn a with
  | some gd =>
    have hcarry : decodeHMsgCarry a = some (gd, targetFn gd.lf3.val) :=
      (decodeHMsgTarget_some_iff targetFn a gd).mp h
    (gd, extractHMsgCarryFiber a (by rw [hcarry]; rfl))
  | none => False.elim (by rw [h] at ha; exact Bool.false_ne_true ha)

private theorem decodeHMsgTargetToFun_left (targetFn : Nat → Nat) (a : BitVec 256)
    (ha : (decodeHMsgTarget targetFn a).isSome = true) :
    let p := decodeHMsgTargetToFun targetFn a ha
    encodeGoodHMsgCarry p.1 (targetFn p.1.lf3.val) p.2 = a := by
  unfold decodeHMsgTargetToFun
  split
  · rename_i gd h
    have hcarry : decodeHMsgCarry a = some (gd, targetFn gd.lf3.val) :=
      (decodeHMsgTarget_some_iff targetFn a gd).mp h
    exact encodeGoodHMsgCarry_of_decode hcarry (by rw [hcarry]; rfl)
  · rename_i h; rw [h] at ha; exact False.elim (Bool.false_ne_true ha)

private theorem decodeHMsgTargetToFun_eq (targetFn : Nat → Nat) (a : BitVec 256)
    (gd : GoodDigest) (fb : HMsgFiber)
    (hdec : decodeHMsgTarget targetFn a = some gd)
    (hfb : ∀ haC, extractHMsgCarryFiber a haC = fb)
    (ha : (decodeHMsgTarget targetFn a).isSome = true) :
    decodeHMsgTargetToFun targetFn a ha = (gd, fb) := by
  unfold decodeHMsgTargetToFun
  split
  · rename_i gd' h'
    rw [hdec] at h'
    cases Option.some.inj h'
    exact Prod.ext rfl (hfb (by rw [(decodeHMsgTarget_some_iff targetFn a gd).mp hdec]; rfl))
  · rename_i h'; rw [hdec] at h'; cases h'

private theorem decodeHMsgTargetToFun_fst (targetFn : Nat → Nat) (a : BitVec 256)
    (ha : (decodeHMsgTarget targetFn a).isSome = true) :
    decodeHMsgTarget targetFn a = some (decodeHMsgTargetToFun targetFn a ha).1 := by
  unfold decodeHMsgTargetToFun
  split
  · rename_i gd h; exact h
  · rename_i h; rw [h] at ha; exact False.elim (Bool.false_ne_true ha)

private def decodeHMsgTargetInvFun (targetFn : Nat → Nat)
    (ht : ∀ lf3 < htN 3, targetFn lf3 < HMSG_T_MSG) (p : GoodDigest × HMsgFiber) :
    {a : BitVec 256 // (decodeHMsgTarget targetFn a).isSome = true} :=
  ⟨encodeGoodHMsgCarry p.1 (targetFn p.1.lf3.val) p.2, by
    have hdec : decodeHMsgTarget targetFn (encodeGoodHMsgCarry p.1 (targetFn p.1.lf3.val) p.2) = some p.1 :=
      (decodeHMsgTarget_some_iff _ _ _).mpr (decodeHMsgCarry_encodeGoodHMsgCarry p.1 (ht _ p.1.lf3.isLt) p.2)
    rw [hdec]; rfl⟩

/-- Exact constructive bijection for ANY fixed target-carry function `targetFn : Nat → Nat`
    (`∀ lf3 < 416, targetFn lf3 < HMSG_T_MSG`): every `GoodDigest` has exact multiplicity `HMSG_MULT`. -/
def decodeHMsgTargetEquiv (targetFn : Nat → Nat) (ht : ∀ lf3 < htN 3, targetFn lf3 < HMSG_T_MSG) :
    {a : BitVec 256 // (decodeHMsgTarget targetFn a).isSome = true} ≃ GoodDigest × HMsgFiber where
  toFun a := decodeHMsgTargetToFun targetFn a.1 a.2
  invFun := decodeHMsgTargetInvFun targetFn ht
  left_inv a := Subtype.ext (decodeHMsgTargetToFun_left targetFn a.1 a.2)
  right_inv := fun ⟨gd, fb⟩ =>
    decodeHMsgTargetToFun_eq targetFn (encodeGoodHMsgCarry gd (targetFn gd.lf3.val) fb) gd fb
      ((decodeHMsgTarget_some_iff _ _ _).mpr (decodeHMsgCarry_encodeGoodHMsgCarry gd (ht _ gd.lf3.isLt) fb))
      (fun haC => extractHMsgCarryFiber_encode gd (ht _ gd.lf3.isLt) fb haC) _

theorem card_decodeHMsgTarget_some (targetFn : Nat → Nat)
    (ht : ∀ lf3 < htN 3, targetFn lf3 < HMSG_T_MSG) :
    (Finset.univ.filter (fun a : BitVec 256 => (decodeHMsgTarget targetFn a).isSome)).card =
      HT_INST * (2 ^ 50 * BGS_N0 * BGS_NM ^ 10 * BGS_NL) * HMSG_MULT := by
  rw [← Fintype.card_subtype]
  let i1 : Fintype GoodDigest := inferInstance
  let i2 : Fintype HMsgFiber := inferInstance
  let instP : Fintype (GoodDigest × HMsgFiber) := @instFintypeProd _ _ i1 i2
  have hprod : @Fintype.card (GoodDigest × HMsgFiber) instP =
      @Fintype.card GoodDigest i1 * @Fintype.card HMsgFiber i2 :=
    @Fintype.card_prod _ _ i1 i2
  rw [@Fintype.card_congr _ _ _ instP (decodeHMsgTargetEquiv targetFn ht), hprod, card_goodDigest, card_hMsgFiber]

theorem card_decodeHMsgTarget_fiber (targetFn : Nat → Nat)
    (ht : ∀ lf3 < htN 3, targetFn lf3 < HMSG_T_MSG) (gd : GoodDigest) :
    (Finset.univ.filter (fun a : BitVec 256 => decodeHMsgTarget targetFn a = some gd)).card = HMSG_MULT := by
  rw [← Fintype.card_subtype]
  let c := targetFn gd.lf3.val
  have hc : c < HMSG_T_MSG := ht _ gd.lf3.isLt
  let e : {a : BitVec 256 // decodeHMsgTarget targetFn a = some gd} ≃ HMsgFiber := {
    toFun := fun ⟨a, ha⟩ =>
      extractHMsgCarryFiber a (by rw [(decodeHMsgTarget_some_iff _ _ _).mp ha]; rfl)
    invFun := fun fb => ⟨encodeGoodHMsgCarry gd c fb,
      (decodeHMsgTarget_some_iff _ _ _).mpr (decodeHMsgCarry_encodeGoodHMsgCarry gd hc fb)⟩
    left_inv := fun ⟨a, ha⟩ => by
      apply Subtype.ext; dsimp only
      exact encodeGoodHMsgCarry_of_decode ((decodeHMsgTarget_some_iff _ _ _).mp ha) _
    right_inv := fun fb => extractHMsgCarryFiber_encode gd hc fb _
  }
  rw [Fintype.card_congr e, card_hMsgFiber]

theorem sum_decodeHMsgTarget_eq {α : Type*} [AddCommMonoid α]
    (targetFn : Nat → Nat) (ht : ∀ lf3 < htN 3, targetFn lf3 < HMSG_T_MSG) (g : GoodDigest → α)
    [instBV : Fintype (BitVec 256)] [instGD : Fintype GoodDigest] :
    @Finset.sum (BitVec 256) α _ (@Finset.univ (BitVec 256) instBV)
      (fun a => match decodeHMsgTarget targetFn a with | some gd => g gd | none => 0) =
    HMSG_MULT • @Finset.sum GoodDigest α _ (@Finset.univ GoodDigest instGD) g := by
  let s : Finset (BitVec 256) := (@Finset.univ (BitVec 256) instBV).filter (fun a => (decodeHMsgTarget targetFn a).isSome)
  have hfilter :
      @Finset.sum (BitVec 256) α _ (@Finset.univ (BitVec 256) instBV)
        (fun a => match decodeHMsgTarget targetFn a with | some gd => g gd | none => 0) =
      ∑ a ∈ s, match decodeHMsgTarget targetFn a with | some gd => g gd | none => 0 := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro a _
    cases h : decodeHMsgTarget targetFn a <;> simp
  rw [hfilter, ← Finset.sum_attach s]
  let iF : Fintype HMsgFiber := inferInstance
  let instP : Fintype (GoodDigest × HMsgFiber) := @instFintypeProd _ _ instGD iF
  let eqv := decodeHMsgTargetEquiv targetFn ht
  have hbij :
      ∑ a ∈ s.attach, (match decodeHMsgTarget targetFn a.1 with | some gd => g gd | none => 0) =
      @Finset.sum (GoodDigest × HMsgFiber) α _ (@Finset.univ (GoodDigest × HMsgFiber) instP) (fun p => g p.1) := by
    refine Finset.sum_bij
      (fun (a : {x // x ∈ s}) _ => eqv ⟨a.1, (Finset.mem_filter.mp a.2).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a1 _ a2 _ h => by
        have hsub := eqv.injective h
        exact Subtype.ext (congrArg (fun z : {x : BitVec 256 // (decodeHMsgTarget targetFn x).isSome = true} => z.1) hsub))
      (fun p _ => by
        let q := eqv.symm p
        have hmem : q.1 ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩
        exact ⟨⟨q.1, hmem⟩, Finset.mem_attach _ _, by simp [q]⟩)
      (fun a _ => by
        have ha : (decodeHMsgTarget targetFn a.1).isSome = true := (Finset.mem_filter.mp a.2).2
        change (match decodeHMsgTarget targetFn a.1 with | some gd => g gd | none => 0) =
          g (decodeHMsgTargetToFun targetFn a.1 ha).1
        conv_lhs => rw [decodeHMsgTargetToFun_fst targetFn a.1 ha])
  rw [hbij]
  have hprod :
      @Finset.sum (GoodDigest × HMsgFiber) α _ (@Finset.univ (GoodDigest × HMsgFiber) instP) (fun p => g p.1) =
      @Finset.sum GoodDigest α _ (@Finset.univ GoodDigest instGD)
        (fun gd => @Finset.sum HMsgFiber α _ (@Finset.univ HMsgFiber iF) (fun _ => g gd)) := by
    let _ : Fintype GoodDigest := instGD
    let _ : Fintype HMsgFiber := iF
    exact Fintype.sum_prod_type (fun p : GoodDigest × HMsgFiber => g p.1)
  rw [hprod]
  simp only [Finset.sum_const, Finset.card_univ, card_hMsgFiber]
  rw [← Finset.smul_sum]

end ShrincsGolfCandidate.M167_2832
