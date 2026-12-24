-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolf
import ShrincsGolfCandidate.S2795.Pos
import Mathlib.Tactic.Linarith
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2795
open ShrincsGolf
abbrev S_BYTES : Nat := 2790
abbrev R_BITS : Nat := 97
abbrev RVal := BitVec R_BITS
abbrev Node := BitVec 129
abbrev M_FTS : Nat := 2 ^ 26
abbrev REJ_CAP : Nat := 25
abbrev HI_A : Nat := 140
abbrev HI_1 : Nat := 155
abbrev HI_M : Nat := 70
abbrev LO_A : Nat := 120
abbrev LO_C : Nat := 121
def mHi : Nat → Nat
  | 0 => HI_A
  | _ => HI_M
theorem mHi_pos (e : Nat) : 0 < mHi e := by cases e <;> simp [mHi]
theorem mHi_le (e : Nat) : mHi e ≤ HI_A := by cases e <;> simp [mHi, HI_M, HI_A]
abbrev MERKLE_RADIX (e : Nat) : Nat := mHi e * 2 ^ LO_A
abbrev CARRY_RADIX : Nat := HI_A * 2 ^ LO_A
abbrev CHAIN_RADIX : Nat := HI_A * 2 ^ LO_C
abbrev STEP1_RADIX : Nat := HI_1 * 2 ^ LO_C
def htNodeExtra (l k : Nat) : Nat := if k + 2 ≤ htHeight l ∧ htHeight l ≤ k + 1 + htDbl l then 1 else 0
def InMerkle (e : Nat) (x : Node) : Prop := x.toNat < MERKLE_RADIX e
def InChain (x : Node) : Prop := x.toNat < CHAIN_RADIX
def InStep1 (x : Node) : Prop := x.toNat < STEP1_RADIX
instance (e : Nat) (x : Node) : Decidable (InMerkle e x) := inferInstanceAs (Decidable (x.toNat < MERKLE_RADIX e))
instance (x : Node) : Decidable (InChain x) := inferInstanceAs (Decidable (x.toNat < CHAIN_RADIX))
instance (x : Node) : Decidable (InStep1 x) := inferInstanceAs (Decidable (x.toNat < STEP1_RADIX))
theorem carryRadix_lt : CARRY_RADIX < 2 ^ 128 := by norm_num
theorem merkleRadix_le (e : Nat) : MERKLE_RADIX e ≤ CARRY_RADIX := Nat.mul_le_mul_right _ (mHi_le e)
theorem merkleRadix_lt (e : Nat) : MERKLE_RADIX e < 2 ^ 128 := lt_of_le_of_lt (merkleRadix_le e) carryRadix_lt
theorem chainRadix_lt : CHAIN_RADIX < 2 ^ 129 := by norm_num
theorem step1Radix_lt : STEP1_RADIX < 2 ^ 129 := by norm_num
def nodeLo0 (x : Node) : BitVec 64 := x.extractLsb' 0 64
def nodeLo1 (x : Node) : BitVec 64 := x.extractLsb' 64 64
def nodeHiBit (x : Node) : Nat := if x.getLsbD 128 then 1 else 0
theorem node_eq_of_parts {x y : Node}
    (h0 : nodeLo0 x = nodeLo0 y) (h1 : nodeLo1 x = nodeLo1 y)
    (h2 : nodeHiBit x = nodeHiBit y) : x = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h64 : i < 64
  · have := congrArg (fun v => v.getLsbD i) h0
    simpa [nodeLo0, h64] using this
  · by_cases h128 : i < 128
    · have := congrArg (fun v => v.getLsbD (i - 64)) h1
      simpa [nodeLo1, show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega] using this
    · have hiEq : i = 128 := by omega
      subst hiEq
      unfold nodeHiBit at h2
      cases hx : x.getLsbD 128 <;> cases hy : y.getLsbD 128 <;> simp_all
def chainNodeOf (ans : BitVec 256) : Node :=
  BitVec.ofNat 129 ((ans.extractLsb' 0 121).toNat + ((ans.extractLsb' 128 64).toNat % HI_A) * 2 ^ 121)
def step1NodeOf (ans : BitVec 256) : Node :=
  BitVec.ofNat 129 ((ans.extractLsb' 0 121).toNat + ((ans.extractLsb' 128 64).toNat % HI_1) * 2 ^ 121)
def merkleNodeOf (e : Nat) (ans : BitVec 256) : Node :=
  BitVec.ofNat 129 ((ans.extractLsb' 0 120).toNat + ((ans.extractLsb' 128 64).toNat % mHi e) * 2 ^ 120)
def seedNode (lo : BitVec 128) : Node := lo.setWidth 129
def pkRootOf (ans : BitVec 256) : PublicKey := ans.extractLsb' 0 128
def rOfAns (ans : BitVec 256) : RVal := ans.extractLsb' 0 R_BITS
def rAt (r0 : RVal) (i : Nat) : RVal := r0 + BitVec.ofNat R_BITS i
theorem chainNodeOf_toNat (ans : BitVec 256) :
    (chainNodeOf ans).toNat =
      (ans.extractLsb' 0 121).toNat + ((ans.extractLsb' 128 64).toNat % HI_A) * 2 ^ 121 := by
  unfold chainNodeOf
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have h1 := (ans.extractLsb' 0 121).isLt
  have h2 : (ans.extractLsb' 128 64).toNat % HI_A < HI_A := Nat.mod_lt _ (by decide)
  have h3 : ((ans.extractLsb' 128 64).toNat % HI_A + 1) * 2 ^ 121 ≤ HI_A * 2 ^ 121 :=
    Nat.mul_le_mul_right _ h2
  have h4 : HI_A * 2 ^ 121 < 2 ^ 129 := chainRadix_lt
  omega
theorem step1NodeOf_toNat (ans : BitVec 256) :
    (step1NodeOf ans).toNat =
      (ans.extractLsb' 0 121).toNat + ((ans.extractLsb' 128 64).toNat % HI_1) * 2 ^ 121 := by
  unfold step1NodeOf
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have h1 := (ans.extractLsb' 0 121).isLt
  have h2 : (ans.extractLsb' 128 64).toNat % HI_1 < HI_1 := Nat.mod_lt _ (by decide)
  have h3 : ((ans.extractLsb' 128 64).toNat % HI_1 + 1) * 2 ^ 121 ≤ HI_1 * 2 ^ 121 :=
    Nat.mul_le_mul_right _ h2
  have h4 : HI_1 * 2 ^ 121 < 2 ^ 129 := step1Radix_lt
  omega
theorem merkleNodeOf_toNat (e : Nat) (ans : BitVec 256) :
    (merkleNodeOf e ans).toNat =
      (ans.extractLsb' 0 120).toNat + ((ans.extractLsb' 128 64).toNat % mHi e) * 2 ^ 120 := by
  unfold merkleNodeOf
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have h1 := (ans.extractLsb' 0 120).isLt
  have h2 : (ans.extractLsb' 128 64).toNat % mHi e < mHi e := Nat.mod_lt _ (mHi_pos e)
  have h3 : ((ans.extractLsb' 128 64).toNat % mHi e + 1) * 2 ^ 120 ≤ mHi e * 2 ^ 120 :=
    Nat.mul_le_mul_right _ h2
  have h4 : mHi e * 2 ^ 120 < 2 ^ 128 := merkleRadix_lt e
  omega
theorem inChain_chainNodeOf (ans : BitVec 256) : InChain (chainNodeOf ans) := by
  unfold InChain CHAIN_RADIX; rw [chainNodeOf_toNat]
  have h1 : (ans.extractLsb' 0 121).toNat < 2 ^ 121 := (ans.extractLsb' 0 121).isLt
  have h2 : (ans.extractLsb' 128 64).toNat % HI_A < HI_A := Nat.mod_lt _ (by decide)
  have h3 : ((ans.extractLsb' 128 64).toNat % HI_A + 1) * 2 ^ 121 ≤ HI_A * 2 ^ 121 :=
    Nat.mul_le_mul_right _ h2
  change _ < HI_A * 2 ^ 121
  linarith
theorem inStep1_step1NodeOf (ans : BitVec 256) : InStep1 (step1NodeOf ans) := by
  unfold InStep1 STEP1_RADIX; rw [step1NodeOf_toNat]
  have h1 : (ans.extractLsb' 0 121).toNat < 2 ^ 121 := (ans.extractLsb' 0 121).isLt
  have h2 : (ans.extractLsb' 128 64).toNat % HI_1 < HI_1 := Nat.mod_lt _ (by decide)
  have h3 : ((ans.extractLsb' 128 64).toNat % HI_1 + 1) * 2 ^ 121 ≤ HI_1 * 2 ^ 121 :=
    Nat.mul_le_mul_right _ h2
  change _ < HI_1 * 2 ^ 121
  linarith
theorem inMerkle_merkleNodeOf (e : Nat) (ans : BitVec 256) : InMerkle e (merkleNodeOf e ans) := by
  unfold InMerkle MERKLE_RADIX; rw [merkleNodeOf_toNat]
  have h1 : (ans.extractLsb' 0 120).toNat < 2 ^ 120 := (ans.extractLsb' 0 120).isLt
  have h2 : (ans.extractLsb' 128 64).toNat % mHi e < mHi e := Nat.mod_lt _ (mHi_pos e)
  have h3 : ((ans.extractLsb' 128 64).toNat % mHi e + 1) * 2 ^ 120 ≤ mHi e * 2 ^ 120 :=
    Nat.mul_le_mul_right _ h2
  change _ < mHi e * 2 ^ 120
  linarith
theorem merkle_hiBit_zero {e : Nat} {x : Node} (hx : InMerkle e x) : nodeHiBit x = 0 := by
  unfold nodeHiBit
  have hlt : x.toNat < 2 ^ 128 := lt_trans hx (merkleRadix_lt e)
  have hbit : x.getLsbD 128 = false := by
    rw [← BitVec.testBit_toNat]
    exact Nat.testBit_lt_two_pow hlt
  rw [hbit]; rfl
abbrev TAG_CIRCUIT : Nat := 0
abbrev TAG_PRF     : Nat := 1
abbrev TAG_PRF_MSG : Nat := 2
abbrev TAG_H_MSG   : Nat := 3
abbrev TAG_H_WOTS  : Nat := 4
abbrev KIND_F_HT       : Nat := 0
abbrev KIND_WOTS_LEAF  : Nat := 1
abbrev KIND_H_HT       : Nat := 2
abbrev KIND_BGS_GUARD  : Nat := 3
abbrev KIND_BGS_LEAF   : Nat := 4
abbrev KIND_BGS_NODE   : Nat := 5
abbrev KIND_BGS_MERKLE : Nat := 6
abbrev KIND_REP        : Nat := 8
abbrev K_HIT_144 : Nat := 119837
abbrev SKIP_K : Nat := 13
abbrev START_MAX : Nat := 2
abbrev WOTS_LEAF_BLOCKS : Nat := 6
abbrev HMSG_BASE : Nat := 19 * 551 * 173 * 167 * 143
abbrev HMSG_MID : Nat := 47 ^ 6
abbrev HMSG_Q1 : Nat := 2 ^ 58 / HMSG_BASE
abbrev HMSG_Q2 : Nat := 2 ^ 64 / HMSG_MID
abbrev HMSG_Q3 : Nat := 2 ^ 54 / HMSG_MID
abbrev HMSG_T : Nat := 126811
abbrev HMSG_K : Nat := HMSG_Q1 * HMSG_Q3 / HMSG_T
abbrev AUTH_TOP_HI_RADIX : Nat := 37
theorem hmsg_constants : HMSG_K = 87823665 ∧ HMSG_Q1 * HMSG_BASE < 2 ^ 58 ∧ HMSG_Q2 * HMSG_MID < 2 ^ 64 ∧ HMSG_Q3 * HMSG_MID < 2 ^ 54 := by
  decide +kernel
abbrev N_CHAINS : Nat := 132
abbrev N_SINGLE : Nat := 6
abbrev N_MERKLE : Nat := 36
def wireMerkleExtra (j : Nat) : Nat := if j < N_SINGLE then 0 else 1
abbrev REGION0_BYTES : Nat := 2535
abbrev REGION1_BYTES : Nat := 65
abbrev REGION2_BYTES : Nat := 27
abbrev SMALL_BYTES : Nat := 163
theorem wire_bytes_sum : (1 + N_CHAINS + N_MERKLE) * 15 = REGION0_BYTES ∧ REGION0_BYTES + REGION1_BYTES + REGION2_BYTES + SMALL_BYTES = S_BYTES := by decide
abbrev KEYGEN_COMPS : Nat := 394595
abbrev VERIFY_COMPS : Nat := 2288
theorem verify_comps_le_limit : VERIFY_COMPS * 5024 ≤ 4121 * S_BYTES := by decide
theorem keygen_comps_le_budget : KEYGEN_COMPS ≤ BUDGET_KEYGEN := by decide
def skPrfOf (sk : SecretKey) : BitVec 128 := sk.extractLsb' 0 128
def skSeedOf (sk : SecretKey) : BitVec 128 := sk.extractLsb' 128 128
end ShrincsGolfCandidate.S2795
