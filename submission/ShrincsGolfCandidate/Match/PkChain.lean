-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.J8LemmaS
import ShrincsGolfCandidate.Match.NumSheet
import ShrincsGolfCandidate.Match.SkelCodec
import ShrincsGolfCandidate.Match.SaltCore
import ShrincsGolfCandidate.S2795.RedBillMass

/-!
# Task R4D: Packed Public Key (`pk = pk_sum + 5 * pk_hash`) and Abstract 3-Call Root Chain Weight (`PkChain.lean`)

Provides the abstract J8 security lemma (`pkWeight_step`, `chainAdv_goodW`, `chainAdv_survival`,
and the abstract product composition with any other `GoodW` weight such as `J8.repWeight` or
`SmWeight.mergeWeight`) for a root site computed by a 3-call chain whose target lives in
`PK_MOD = ⌊2^128 / 5⌋ = (2^128 - 1) / 5` values (or the RV64-minimal `51 * 2^120` variant),
together with the machine-checked codec and packing algebra for `pk = pk_sum + 5 * pk_hash`.

Packing and round-trip proofs are in SkelParams and SkelCodec. The numerical definitions
shared with RedPkESite live here so the transcript bound can be used independently of the plant.

## Structure
1. **R5 public-key packing & codec algebra**: `PK_R = 5`, `PK_MOD = 2^128 / 5`, `pkSumOf`,
   `pkHashOf`, `pkPack`, `pkUnpackSum`, `pkUnpackHash`, `AUTH_TOP_HI_R5 = 524`, `authTopStripR5`,
   `authTopJoinR5`, `topJoinR5`, plus exact round-trip, range, and injectivity theorems
   (including the RV64-minimal `pkHashOf51` variant).
2. **Tree constants & numeric room**: reuses `PkE.nC`, `PkE.nS`, `PkE.nM` (`alphaPk := PkE.nM`),
   `betaPk := fr 1 (2^60)`, and the circuit charge from `Match2769.c`; proves the exact
   point-mass bounds `mass_pkHashOf`, `mass_pkHashOf51`, Bernoulli tail `one_sub_betaPk_pow_le`,
   and all room inequalities required across stages 0, 1, and 2 for any guess charge
   `g ≤ fr 1 (2^187)` (covering `g = 0` when both children are already disclosed, `g = PkE.nC^2`,
   `g = PkE.nM^2`, and `g = 1 / 2^256`).
3. **2-credit consumption helper on top of `J8LemmaS`**: `step_consume2` and `consume2_room_of_cE`
   handling `M = (1 - α)^2 * M'` against target mass `≤ 3 α - α^2`.
4. **Abstract 3-call chain weight & master per-step theorem**: `PkChainSpec`, `ChainState`,
   `ChainHit`, `pend0`, `pend1`, `hit1`, `hit2`, `pkWeight`, `pkWeight_step_stage0`,
   `pkWeight_step_stage1`, `pkWeight_step_stage2`, unified **`pkWeight_step`**, disclosed-children
   corollary `pkWeight_step_disclosed` (`g = 0`), hidden-children corollary `pkWeight_step_childDisc`,
   and soundness `chainHit_of_forged_chain` / `chainHit_of_pkPack_hit` showing that `pk_sum`
   disclosure costs nothing beyond the 3-call chain weight.
5. **Adaptive `J8.GoodW` / `J8.lemmaSW_one` lift & concrete attack corollaries**: `ChainAdv`,
   `chainAdv_goodW`, `chainAdv_survival`, plus explicit forward (`0 → 1 → 2` with both children
   disclosed), reverse (`2 → 1 → 0`), and middle-out / multi-collision corollaries.
6. **Abstract product composition**: `prodWeight_step_other` and `prodWeight_step_pk`, composing
   `pkWeight` with any other `GoodW` weight (such as `J8.repWeight` and `SmWeight.mergeWeight`)
   through the scale `sv ≤ 1` so each query moves only one factor.
-/

namespace ShrincsGolfCandidate.S2769.Red.PkE
open ShrincsGolfCandidate.Bgs4.Security.WaveD.Kernel
open scoped ENNReal

/-- Guard start; chain start; first guard step; chain value; Merkle node. -/
noncomputable def nS : ℝ≥0∞ := fr 1 (2 ^ 128)
noncomputable def nP : ℝ≥0∞ := fr 1 P_F
noncomputable def n1 : ℝ≥0∞ := fr 1 STEP1_RADIX + fr 1 (2 ^ 185)
noncomputable def nC : ℝ≥0∞ := fr 1 CHAIN_RADIX + fr 1 (2 ^ 185)
noncomputable def nM : ℝ≥0∞ := fr 1 MERKLE_RADIX + fr 1 (2 ^ 184)

/-- The circuit charge uses the same sheet entry as the coverage game. -/
noncomputable def circuitCharge : ℝ≥0∞ := ENNReal.ofReal ((Match2769.c : ℚ) : ℝ)

theorem cE_eq : circuitCharge = fr (2 ^ 59 + 135) (135 * 2 ^ 179) := by
  have e : Match2769.c = ((2 ^ 59 + 135 : Nat) : ℚ) / ((135 * 2 ^ 179 : Nat) : ℚ) := rfl
  unfold circuitCharge fr
  change ENNReal.ofReal ((Match2769.c : ℚ) : ℝ) = _
  rw [e, Rat.cast_div, ENNReal.ofReal_div_of_pos (by norm_num)]
  congr 1 <;> · rw [← ENNReal.ofReal_natCast]; congr 1

end ShrincsGolfCandidate.S2769.Red.PkE

namespace ShrincsGolfCandidate.J8.PkChain

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Bgs4.Ext2899.R97
open S2769.SaltCore S2769 S2769.Red
local notation "cE" => PkE.circuitCharge
open Bgs4.Security.WaveD.Kernel (fr fr_add fr_le_fr card_fiber_mod_le)
open SpikeJ (SAdv play J)
open J8 (GoodW lemmaSW_one step_zero step_tiny_weight step_scaled)
open scoped ENNReal

/-- RV64-minimal alternative hash extraction (`51 * 2^120 < PK_MOD`, same pattern as `merkleNodeOf`). -/
abbrev PK_HI51 : Nat := 51
abbrev PK_RADIX51 : Nat := PK_HI51 * 2 ^ 120

def pkHashOf51 (ans : BitVec 256) : Nat :=
  (ans.extractLsb' 0 120).toNat + ((ans.extractLsb' 128 64).toNat % PK_HI51) * 2 ^ 120

theorem pkHashOf51_lt_radix (ans : BitVec 256) : pkHashOf51 ans < PK_RADIX51 := by
  unfold pkHashOf51 PK_RADIX51
  have h1 : (ans.extractLsb' 0 120).toNat < 2 ^ 120 := (ans.extractLsb' 0 120).isLt
  have h2 : (ans.extractLsb' 128 64).toNat % PK_HI51 + 1 ≤ PK_HI51 := Nat.mod_lt _ (by decide)
  have h3 := Nat.mul_le_mul_right (2 ^ 120) h2
  rw [Nat.succ_mul] at h3
  omega

theorem pkHashOf51_lt_pkMod (ans : BitVec 256) : pkHashOf51 ans < PK_MOD :=
  lt_of_lt_of_le (pkHashOf51_lt_radix ans) (by decide)

/-! ### 2. Tree constants (`PkE.nC`, `PkE.nS`, `PkE.nM`, `cE`), mass bounds, and numeric room -/

/-- Multiplicative credit per pending stage-0 or stage-1 call: reuses `PkE.nM`. -/
noncomputable def alphaPk : ℝ≥0∞ := PkE.nM

/-- Multiplicative damping per cached hitting stage-2 or stage-1 call: `1 / 2^60`. -/
noncomputable def betaPk : ℝ≥0∞ := fr 1 (2 ^ 60)

/-- Exact point-mass bound for `pkHashOf` (`ans mod PK_MOD`): `1 / PK_MOD + 1 / 2^256`. -/
noncomputable def nPkMod : ℝ≥0∞ := fr 1 PK_MOD + fr 1 (2 ^ 256)

/-- Exact point-mass bound for `pkHashOf51` (`51 * 2^120`): `1 / (51 * 2^120) + 1 / 2^184`. -/
noncomputable def nPk51 : ℝ≥0∞ := fr 1 PK_RADIX51 + fr 1 (2 ^ 184)

private theorem fr_mul_fr' {a b c d : ℕ} (hb : b ≠ 0) :
    fr a b * fr c d = fr (a * c) (b * d) := by
  unfold fr
  rw [← ENNReal.mul_div_mul_comm (.inl (by exact_mod_cast hb)) (.inl (ENNReal.natCast_ne_top b))]
  simp only [Nat.cast_mul]

private theorem nS_ne_top' : PkE.nS ≠ ⊤ := by
  unfold PkE.nS fr
  exact ENNReal.div_ne_top (by simp) (by positivity)

private theorem cE_ne_top' : cE ≠ ⊤ := by
  unfold PkE.circuitCharge; exact ENNReal.ofReal_ne_top

private theorem cE_le_fr127' : cE ≤ fr 1 (2 ^ 127) := by
  rw [PkE.cE_eq]
  exact fr_le_fr (by norm_num) (by norm_num) (by norm_num)

theorem alphaPk_le_fr127 : alphaPk ≤ fr 1 (2 ^ 127) := by
  unfold alphaPk PkE.nM
  rw [fr_add (by norm_num) (by norm_num)]
  exact fr_le_fr (by norm_num) (by norm_num) (by norm_num)

theorem alphaPk_le_one : alphaPk ≤ 1 :=
  alphaPk_le_fr127.trans (by
    rw [show (1 : ℝ≥0∞) = fr 1 1 by unfold fr; simp]
    exact fr_le_fr (by norm_num) (by norm_num) (by norm_num))

theorem betaPk_le_one : betaPk ≤ 1 := by
  unfold betaPk
  rw [show (1 : ℝ≥0∞) = fr 1 1 by unfold fr; simp]
  exact fr_le_fr (by norm_num) (by norm_num) (by norm_num)

theorem alphaPk_ne_top : alphaPk ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top alphaPk_le_one

theorem betaPk_ne_top : betaPk ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top betaPk_le_one

private theorem nC_le_nS' : PkE.nC ≤ PkE.nS := by
  unfold PkE.nC PkE.nS
  rw [fr_add (by norm_num) (by norm_num)]
  exact fr_le_fr (by norm_num) (by norm_num) (by norm_num)

private theorem nC_sq_le_fr256' : PkE.nC * PkE.nC ≤ fr 1 (2 ^ 256) := by
  have hmul : PkE.nS * PkE.nS = fr 1 (2 ^ 256) := by
    unfold PkE.nS
    rw [fr_mul_fr' (by positivity)]
    norm_num
  exact (mul_le_mul' nC_le_nS' nC_le_nS').trans hmul.le

private theorem card256_cast' : (Fintype.card (BitVec 256) : ℝ≥0∞) = 2 ^ 256 := by
  rw [Fintype.card_bitVec]; norm_cast

private theorem probEvent_uniform_mem_finset' (S : Finset (BitVec 256)) :
    Pr[fun y : BitVec 256 => y ∈ S | ($ᵗ BitVec 256)] = (S.card : ℝ≥0∞) / 2 ^ 256 := by
  have h : (Finset.univ.filter (fun y : BitVec 256 => y ∈ S)) = S := by
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [probEvent_uniformSample, card256_cast', h]

private theorem pr_split_prop' {β : Type} (mx : ProbComp β) (P : β → Prop) [DecidablePred P] :
    (expectedValue mx fun b => if P b then (0 : ℝ≥0∞) else 1) + Pr[P | mx] = 1 := by
  rw [← expectedValue_ite_one, ← expectedValue_add]
  have h1 : (fun b => (if P b then (0 : ℝ≥0∞) else 1) + if P b then 1 else 0) =
      fun _ => (1 : ℝ≥0∞) := by
    funext b; by_cases h : P b <;> simp [h]
  rw [h1, ev_const]

private theorem pow_le_pow_of_le_one' {x : ℝ≥0∞} (hx : x ≤ 1) {a b : ℕ} (h : a ≤ b) :
    x ^ b ≤ x ^ a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add]
  exact mul_le_of_le_one_right' (pow_le_one₀ (by simp) hx)

/-- Bernoulli tail for high cached-hit sets: `(1 - 2^-60)^(2^69) ≤ 1 / 2^512`. -/
theorem one_sub_betaPk_pow_le : (1 - betaPk) ^ (2 ^ 69) ≤ fr 1 (2 ^ 512) := by
  have hber : ∀ (b : ℝ≥0∞) (n : ℕ), 1 + (n : ℝ≥0∞) * b ≤ (1 + b) ^ n := by
    intro b n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      calc 1 + ((n + 1 : ℕ) : ℝ≥0∞) * b
          = (1 + (n : ℝ≥0∞) * b) + b := by push_cast; ring
        _ ≤ (1 + b) ^ n + b := add_le_add ih le_rfl
        _ ≤ (1 + b) ^ n + (1 + b) ^ n * b := by
            refine add_le_add le_rfl ?_
            have h1 : (1 : ℝ≥0∞) ≤ (1 + b) ^ n := one_le_pow₀ le_self_add
            calc b = 1 * b := (one_mul b).symm
              _ ≤ (1 + b) ^ n * b := mul_le_mul' h1 le_rfl
        _ = (1 + b) ^ n * (1 + b) := by ring
  have h2_le : (2 : ℝ≥0∞) ≤ (1 + betaPk) ^ (2 ^ 60) := by
    have h1 := hber betaPk (2 ^ 60)
    have hmul : ((2 ^ 60 : ℕ) : ℝ≥0∞) * betaPk = 1 := by
      unfold betaPk fr
      rw [Nat.cast_one, one_div]
      exact ENNReal.mul_inv_cancel (by positivity) (by simp)
    rw [hmul] at h1
    simpa [one_add_one_eq_two] using h1
  have hprod : (1 - betaPk) * (1 + betaPk) ≤ 1 := by
    rw [mul_add, mul_one]
    calc (1 - betaPk) + (1 - betaPk) * betaPk
        ≤ (1 - betaPk) + 1 * betaPk := add_le_add le_rfl (mul_le_mul' tsub_le_self le_rfl)
      _ = 1 := by rw [one_mul, tsub_add_cancel_of_le betaPk_le_one]
  have hpow60 : (1 - betaPk) ^ (2 ^ 60) ≤ (2 : ℝ≥0∞)⁻¹ := by
    have h1 : (1 - betaPk) ^ (2 ^ 60) * 2 ≤ 1 := by
      calc (1 - betaPk) ^ (2 ^ 60) * 2
          ≤ (1 - betaPk) ^ (2 ^ 60) * (1 + betaPk) ^ (2 ^ 60) := mul_le_mul' le_rfl h2_le
        _ = ((1 - betaPk) * (1 + betaPk)) ^ (2 ^ 60) := (mul_pow _ _ _).symm
        _ ≤ 1 ^ (2 ^ 60) := pow_le_pow_left' hprod _
        _ = 1 := one_pow _
    calc (1 - betaPk) ^ (2 ^ 60)
        = (1 - betaPk) ^ (2 ^ 60) * 2 * (2 : ℝ≥0∞)⁻¹ := by
            rw [mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
      _ ≤ 1 * (2 : ℝ≥0∞)⁻¹ := mul_le_mul' h1 le_rfl
      _ = (2 : ℝ≥0∞)⁻¹ := one_mul _
  have hexp : 2 ^ 69 = 2 ^ 60 * 512 := by norm_num
  rw [hexp, pow_mul]
  calc ((1 - betaPk) ^ (2 ^ 60)) ^ 512
      ≤ ((2 : ℝ≥0∞)⁻¹) ^ 512 := pow_le_pow_left' hpow60 512
    _ = fr 1 (2 ^ 512) := by
        unfold fr
        rw [Nat.cast_one, one_div, ← ENNReal.inv_pow, Nat.cast_pow, Nat.cast_ofNat]

/-- Point-mass bound for canonical `pkHashOf` over uniform `$ᵗ BitVec 256`. -/
theorem mass_pkHashOf (t : Nat) :
    Pr[fun y : BitVec 256 => pkHashOf y = t | ($ᵗ BitVec 256)] ≤ nPkMod := by
  refine (S2795.Red.probEvent_uniform_toNat_le 256 (fun n => n % PK_MOD = t) _
    (fun _ h => h)).trans ?_
  have hc := card_fiber_mod_le (2 ^ 256) PK_MOD t
  refine (fr_le_fr (by positivity) (by positivity) (Nat.mul_le_mul_right _ hc)).trans ?_
  unfold nPkMod
  rw [fr_add (by positivity) (by positivity)]
  apply fr_le_fr (by positivity) (by positivity)
  have hdiv : 2 ^ 256 / PK_MOD * PK_MOD ≤ 2 ^ 256 := Nat.div_mul_le_self _ _
  calc (2 ^ 256 / PK_MOD + 1) * (PK_MOD * 2 ^ 256)
      = (2 ^ 256 / PK_MOD * PK_MOD + PK_MOD) * 2 ^ 256 := by ring
    _ ≤ (2 ^ 256 + PK_MOD) * 2 ^ 256 := Nat.mul_le_mul_right _ (Nat.add_le_add_right hdiv _)
    _ = (1 * 2 ^ 256 + 1 * PK_MOD) * 2 ^ 256 := by ring

/-- Point-mass bound for the RV64-minimal `pkHashOf51` over uniform `$ᵗ BitVec 256`. -/
theorem mass_pkHashOf51 (t : Nat) :
    Pr[fun y : BitVec 256 => pkHashOf51 y = t | ($ᵗ BitVec 256)] ≤ nPk51 := by
  unfold nPk51 PK_RADIX51
  apply S2795.Red.frac_mass_le PK_HI51 (by decide) (by decide) 120 8 rfl
    (t % 2 ^ 120) (t / 2 ^ 120)
  intro x hx
  have hlo : (x.extractLsb' 0 120).toNat < 2 ^ 120 := (x.extractLsb' 0 120).isLt
  have h1 : t % 2 ^ 120 = (x.extractLsb' 0 120).toNat := by
    rw [← hx]; unfold pkHashOf51
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlo]
  have h2 : t / 2 ^ 120 = (x.extractLsb' 128 64).toNat % PK_HI51 := by
    rw [← hx]; unfold pkHashOf51
    rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlo, Nat.zero_add]
  rw [S2795.Red.toNat_extract] at h1 h2
  simp only [pow_zero, Nat.div_one] at h1
  exact ⟨h1.symm, h2.symm⟩

/-- `nPkMod ≤ nPk51`: a single upper bound `nPk51` covers both canonical `pkHashOf` and `pkHashOf51`. -/
theorem nPkMod_le_nPk51 : nPkMod ≤ nPk51 := by
  unfold nPkMod nPk51
  exact add_le_add
    (fr_le_fr (by decide) (by decide) (by decide))
    (fr_le_fr (by norm_num) (by norm_num) (by norm_num))

theorem nPk51_le_fr125 : nPk51 ≤ fr 6 (2 ^ 128) := by
  unfold nPk51 PK_RADIX51 PK_HI51
  rw [fr_add (by norm_num) (by norm_num)]
  exact fr_le_fr (by norm_num) (by norm_num) (by norm_num)

theorem alphaPk_sq_le : alphaPk * alphaPk ≤ fr 1 (2 ^ 254) := by
  refine (mul_le_mul' alphaPk_le_fr127 alphaPk_le_fr127).trans (le_of_eq ?_)
  rw [fr_mul_fr' (by positivity)]
  norm_num

theorem two_alphaPk_mul_cE_le : 2 * alphaPk * cE ≤ fr 1 (2 ^ 253) := by
  have h1 : alphaPk * cE ≤ fr 1 (2 ^ 254) := by
    refine (mul_le_mul' alphaPk_le_fr127 cE_le_fr127').trans (le_of_eq ?_)
    rw [fr_mul_fr' (by positivity)]
    norm_num
  calc 2 * alphaPk * cE
      = 2 * (alphaPk * cE) := by rw [mul_assoc]
    _ ≤ 2 * fr 1 (2 ^ 254) := mul_le_mul' le_rfl h1
    _ = fr 2 1 * fr 1 (2 ^ 254) := by unfold fr; simp
    _ = fr 2 (2 ^ 254) := by rw [fr_mul_fr' (by norm_num)]; norm_num
    _ ≤ fr 1 (2 ^ 253) := fr_le_fr (by norm_num) (by norm_num) (by norm_num)

/-- Key 3-call chain consumption inequality: `nPk51 + α^2 ≤ 3 * α` (with `5.02 / 2^128 < 5.69 / 2^128`). -/
theorem nPk51_add_alphaPk_sq_le_three_alphaPk :
    nPk51 + alphaPk * alphaPk ≤ 3 * alphaPk := by
  have h3 : 3 * alphaPk = fr 3 MERKLE_RADIX + fr 3 (2 ^ 184) := by
    unfold alphaPk PkE.nM fr
    rw [mul_add, ← mul_div_assoc, ← mul_div_assoc]
    simp
  refine (add_le_add le_rfl alphaPk_sq_le).trans ?_
  rw [h3]
  unfold nPk51 PK_RADIX51 PK_HI51 MERKLE_RADIX HI_A
  repeat rw [fr_add (by norm_num) (by norm_num)]
  exact fr_le_fr (by norm_num) (by norm_num) (by norm_num)

/-- Exact `ENNReal` identity avoiding negative subtraction for 2-credit consumption:
`(1 - x)^2 + 2 x = 1 + x^2`. -/
theorem one_sub_sq_add_two {x : ℝ≥0∞} (hx : x ≤ 1) :
    (1 - x) ^ 2 + 2 * x = 1 + x * x := by
  have hsum : (1 - x) + x = 1 := tsub_add_cancel_of_le hx
  have hsplit : (1 - x) * x + x * x = x := by
    rw [← add_mul, hsum, one_mul]
  calc (1 - x) ^ 2 + 2 * x
      = (1 - x) * (1 - x) + x + x := by rw [sq, two_mul, add_assoc]
    _ = (1 - x) * (1 - x) + ((1 - x) * x + x * x) + x := by rw [hsplit]
    _ = (1 - x) * ((1 - x) + x) + x + x * x := by ring
    _ = 1 + x * x := by rw [hsum, mul_one, hsum]

theorem two_credit_discount_le {x : ℝ≥0∞} (hx : x ≤ 1) :
    1 - (1 - x) ^ 2 ≤ 2 * x := by
  rw [tsub_le_iff_right]
  calc (1 : ℝ≥0∞) ≤ 1 + x * x := le_self_add
    _ = (1 - x) ^ 2 + 2 * x := (one_sub_sq_add_two hx).symm
    _ = 2 * x + (1 - x) ^ 2 := add_comm _ _

/-- Universal guess-charge cap `fr 1 (2^187)` covering `0`, `nC^2`, `nM^2`, and `1 / 2^256`. -/
theorem zero_le_gCap : (0 : ℝ≥0∞) ≤ fr 1 (2 ^ 187) := bot_le

theorem fr256_le_gCap : fr 1 (2 ^ 256) ≤ fr 1 (2 ^ 187) :=
  fr_le_fr (by norm_num) (by norm_num) (by norm_num)

theorem nC_sq_le_gCap : PkE.nC * PkE.nC ≤ fr 1 (2 ^ 187) :=
  nC_sq_le_fr256'.trans fr256_le_gCap

theorem nM_sq_le_gCap : PkE.nM * PkE.nM ≤ fr 1 (2 ^ 187) :=
  alphaPk_sq_le.trans (fr_le_fr (by norm_num) (by norm_num) (by norm_num))

theorem gCap_le_nS : fr 1 (2 ^ 187) ≤ PkE.nS := by
  unfold PkE.nS
  exact fr_le_fr (by norm_num) (by norm_num) (by norm_num)

/-- Tiny-weight room for high cached-hit sets (`≥ 2^69`): `g + 1 / 2^512 ≤ nS`. -/
theorem g_add_tiny_le_nS {g : ℝ≥0∞} (hg : g ≤ fr 1 (2 ^ 187)) :
    g + fr 1 (2 ^ 512) ≤ PkE.nS := by
  have h512 : fr 1 (2 ^ 512) ≤ fr 1 (2 ^ 187) := by
    refine fr_le_fr (by positivity) (by positivity) ?_
    simpa only [one_mul, mul_one] using
      Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by norm_num : 187 ≤ 512)
  refine (add_le_add hg h512).trans ?_
  unfold PkE.nS
  rw [fr_add (by norm_num) (by norm_num)]
  exact fr_le_fr (by norm_num) (by norm_num) (by norm_num)

/-- Stage-0 and Stage-1 deposit room: `g + (α + 1 / 2^187) ≤ cE`. -/
theorem g_add_alphaPk_add_acc_le_cE {g : ℝ≥0∞} (hg : g ≤ fr 1 (2 ^ 187)) :
    g + (alphaPk + fr 1 (2 ^ 187)) ≤ cE := by
  refine (add_le_add hg le_rfl).trans ?_
  rw [PkE.cE_eq]
  unfold alphaPk PkE.nM
  repeat rw [fr_add (by norm_num) (by norm_num)]
  exact fr_le_fr (by norm_num) (by norm_num) (by norm_num)

/-- Stage-2 2-credit consumption room: `g + α + 2 * α * cE ≤ cE`. -/
theorem g_add_alphaPk_add_two_mul_le_cE {g : ℝ≥0∞} (hg : g ≤ fr 1 (2 ^ 187)) :
    g + alphaPk + 2 * alphaPk * cE ≤ cE := by
  refine (add_le_add (add_le_add hg le_rfl) two_alphaPk_mul_cE_le).trans ?_
  rw [PkE.cE_eq]
  unfold alphaPk PkE.nM
  repeat rw [fr_add (by norm_num) (by norm_num)]
  exact fr_le_fr (by norm_num) (by norm_num) (by norm_num)

/-- Stage-2 non-live cache-damping room: `g + 2 * nPk51 * β ≤ cE`. -/
theorem g_add_two_nPk_beta_le_cE {g : ℝ≥0∞} (hg : g ≤ fr 1 (2 ^ 187)) :
    g + 2 * nPk51 * betaPk ≤ cE := by
  have h1 : 2 * nPk51 * betaPk ≤ fr 12 (2 ^ 188) := by
    calc 2 * nPk51 * betaPk
        ≤ 2 * fr 6 (2 ^ 128) * fr 1 (2 ^ 60) :=
          mul_le_mul' (mul_le_mul' le_rfl nPk51_le_fr125) le_rfl
      _ = fr 2 1 * fr 6 (2 ^ 128) * fr 1 (2 ^ 60) := by unfold fr; simp
      _ = fr 12 (2 ^ 188) := by
          rw [fr_mul_fr' (by norm_num), fr_mul_fr' (by positivity)]
          norm_num
  refine (add_le_add hg h1).trans ?_
  rw [PkE.cE_eq]
  rw [fr_add (by norm_num) (by norm_num)]
  exact fr_le_fr (by norm_num) (by norm_num) (by norm_num)

/-! ### 3. Two-credit consumption helper on top of `J8LemmaS` -/

/-- Two-credit consumption step helper for `J8.GoodW`:
when `M = (1 - α)^2 * M'`, `M' ≤ 1`, `s ≤ 1`, `g ≤ gs`,
`g + rRem ≤ gs + (1 - α)^2 * h`, `(1 - α)^2 ≤ q + rRem`, and `q * M' ≤ E`,
we obtain `g + s * (((1 - α)^2 * M') * (1 - h)) ≤ gs + s * E`. -/
theorem step_consume2 {g gs h α rRem M' q E s : ℝ≥0∞}
    (hM' : M' ≤ 1) (hs : s ≤ 1)
    (hg : g ≤ gs) (hga : g + rRem ≤ gs + (1 - α) ^ 2 * h)
    (hq : (1 - α) ^ 2 ≤ q + rRem) (hE : q * M' ≤ E) :
    g + s * (((1 - α) ^ 2 * M') * (1 - h)) ≤ gs + s * E := by
  set b := (1 - α) ^ 2
  have hb1 : b ≤ 1 := pow_le_one₀ (by simp) tsub_le_self
  set s' := s * M'
  have hs' : s' ≤ 1 := (mul_le_mul' hs hM').trans (by simp)
  suffices hmain : g + s' * (b * (1 - h)) ≤ gs + s' * q by
    calc g + s * ((b * M') * (1 - h))
        = g + s' * (b * (1 - h)) := by simp only [s']; ring
      _ ≤ gs + s' * q := hmain
      _ = gs + s * (q * M') := by simp only [s']; ring
      _ ≤ gs + s * E := add_le_add le_rfl (mul_le_mul' le_rfl hE)
  rcases le_total 1 h with hh1 | hh1
  · rw [tsub_eq_zero_of_le hh1, mul_zero, mul_zero, add_zero]
    exact hg.trans le_self_add
  rcases le_total (b * (1 - h)) q with hle | hle
  · exact add_le_add hg (mul_le_mul' le_rfl hle)
  · set d := b * (1 - h) - q
    have hd_add : q + d = b * (1 - h) := add_tsub_cancel_of_le hle
    have hsum : b * (1 - h) + b * h = b := by
      rw [← mul_add, tsub_add_cancel_of_le hh1, mul_one]
    have hqt : q ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
      (hle.trans ((mul_le_mul' hb1 tsub_le_self).trans (by simp)))
    have hht : b * h ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
      ((mul_le_mul' hb1 hh1).trans (by simp))
    have hgd : g + d ≤ gs := by
      refine ENNReal.le_of_add_le_add_right (ENNReal.add_ne_top.2 ⟨hqt, hht⟩) ?_
      calc g + d + (q + b * h)
          = g + (q + d) + b * h := by ring
        _ = g + (b * (1 - h) + b * h) := by rw [hd_add, add_assoc]
        _ = g + b := by rw [hsum]
        _ ≤ g + (q + rRem) := add_le_add le_rfl hq
        _ = (g + rRem) + q := by ring
        _ ≤ (gs + b * h) + q := add_le_add hga le_rfl
        _ = gs + (q + b * h) := by ring
    calc g + s' * (b * (1 - h))
        = g + s' * (q + d) := by rw [hd_add]
      _ = g + (s' * q + s' * d) := by rw [mul_add]
      _ ≤ g + (s' * q + d) := add_le_add le_rfl (add_le_add le_rfl (mul_le_of_le_one_left' hs'))
      _ = (g + d) + s' * q := by ring
      _ ≤ gs + s' * q := add_le_add hgd le_rfl

/-- Derives the 2-credit consumption budget `g + rRem ≤ gs + (1 - α)^2 * h` from
`g + rRem + 2 * α * c ≤ c` and `c ≤ gs + h`. -/
theorem consume2_room_of_cE {g gs h α rRem c : ℝ≥0∞} (hα : α ≤ 1) (hc_fin : c ≠ ⊤)
    (hroom : g + rRem + 2 * α * c ≤ c) (hch : c ≤ gs + h) :
    g + rRem ≤ gs + (1 - α) ^ 2 * h := by
  have hb1 : (1 - α) ^ 2 ≤ 1 := pow_le_one₀ (by simp) tsub_le_self
  have h1 : (1 - α) ^ 2 * c ≤ gs + (1 - α) ^ 2 * h := by
    calc (1 - α) ^ 2 * c ≤ (1 - α) ^ 2 * (gs + h) := mul_le_mul' le_rfl hch
      _ = (1 - α) ^ 2 * gs + (1 - α) ^ 2 * h := mul_add _ _ _
      _ ≤ gs + (1 - α) ^ 2 * h := add_le_add (mul_le_of_le_one_left' hb1) le_rfl
  have h2 : c ≤ (1 - α) ^ 2 * c + 2 * α * c := by
    calc c = 1 * c := (one_mul c).symm
      _ ≤ (1 + α * α) * c := mul_le_mul' le_self_add le_rfl
      _ = ((1 - α) ^ 2 + 2 * α) * c := by rw [one_sub_sq_add_two hα]
      _ = (1 - α) ^ 2 * c + 2 * α * c := add_mul _ _ _
  have h2ac_fin : 2 * α * c ≠ ⊤ :=
    ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (by norm_num) (ne_top_of_le_ne_top ENNReal.one_ne_top hα)) hc_fin
  refine ENNReal.le_of_add_le_add_right h2ac_fin ?_
  calc g + rRem + 2 * α * c ≤ c := hroom
    _ ≤ (1 - α) ^ 2 * c + 2 * α * c := h2
    _ ≤ gs + (1 - α) ^ 2 * h + 2 * α * c := add_le_add h1 le_rfl

/-! ### 4. Abstract 3-call root chain model, `ChainHit`, `pkWeight`, and `pkWeight_step` -/

/-- Specification of a 3-call root chain with fixed honest intermediate answers `honest0`,
`honest1`, and fixed target `target` under reduction `out : BitVec 256 → τ`. -/
structure PkChainSpec (τ : Type) where
  honest0 : BitVec 256
  honest1 : BitVec 256
  out : BitVec 256 → τ
  target : τ
  mass_le : Pr[fun y : BitVec 256 => out y = target | ($ᵗ BitVec 256)] ≤ nPk51

/-- Canonical R5 instantiation (`pkHashOf ans = ans.toNat % PK_MOD`). -/
def pkChainSpecMod (a0 a1 a2 : BitVec 256) : PkChainSpec Nat where
  honest0 := a0
  honest1 := a1
  out := pkHashOf
  target := pkHashOf a2
  mass_le := (mass_pkHashOf (pkHashOf a2)).trans nPkMod_le_nPk51

/-- RV64-minimal R5 instantiation (`pkHashOf51`, `51 * 2^120`). -/
def pkChainSpec51 (a0 a1 a2 : BitVec 256) : PkChainSpec Nat where
  honest0 := a0
  honest1 := a1
  out := pkHashOf51
  target := pkHashOf51 a2
  mass_le := mass_pkHashOf51 (pkHashOf51 a2)

/-- Transcript state of fresh (non-honest) queries at the three stages of the root chain:
- `s0`: stage-0 answers `y0` recorded from fresh `wireHN 3 0 0 8 0 a b` calls;
- `(dom1, val1)`: memoized partial map of fresh stage-1 `wireHRep 3 0 0 8 0 x0` calls;
- `(dom2, val2)`: memoized partial map of fresh stage-2 `wireHRep 3 0 0 8 1 x1` calls. -/
structure ChainState where
  s0 : Finset (BitVec 256)
  dom1 : Finset (BitVec 256)
  val1 : BitVec 256 → BitVec 256
  dom2 : Finset (BitVec 256)
  val2 : BitVec 256 → BitVec 256

def ChainState.init : ChainState where
  s0 := ∅
  dom1 := ∅
  val1 := fun _ => 0
  dom2 := ∅
  val2 := fun _ => 0

def ChainState.query0 (st : ChainState) (y0 : BitVec 256) : ChainState :=
  { st with s0 := insert y0 st.s0 }

def ChainState.query1 (st : ChainState) (x0 y1 : BitVec 256) : ChainState :=
  { st with dom1 := insert x0 st.dom1, val1 := Function.update st.val1 x0 y1 }

def ChainState.query2 (st : ChainState) (x1 y2 : BitVec 256) : ChainState :=
  { st with dom2 := insert x1 st.dom2, val2 := Function.update st.val2 x1 y2 }

/-- Unified query tag for the three stages of a 3-call root chain. -/
inductive ChainQuery : Type where
  | stage0
  | stage1 (x0 : BitVec 256)
  | stage2 (x1 : BitVec 256)
  deriving DecidableEq

/-- Freshness precondition for each query stage (memoization on stage-1 and stage-2 inputs). -/
def ChainState.fresh (st : ChainState) : ChainQuery → Prop
  | .stage0 => True
  | .stage1 x0 => x0 ∉ st.dom1
  | .stage2 x1 => x1 ∉ st.dom2

def ChainState.step (st : ChainState) : ChainQuery → BitVec 256 → ChainState
  | .stage0, y0 => st.query0 y0
  | .stage1 x0, y1 => st.query1 x0 y1
  | .stage2 x1, y2 => st.query2 x1 y2

/-- Disclosure state of the two top children `(p.1, p.2)` at stage 0:
`bothDisclosed` gives `stage0Guess = 0` (the actual `S2769` state from keygen / after signature 1),
`bothHidden` gives `stage0Guess = PkE.nM * PkE.nM` (both hidden Merkle children). -/
inductive ChildDisc : Type where
  | bothDisclosed
  | bothHidden
  deriving DecidableEq

noncomputable def stage0Guess : ChildDisc → ℝ≥0∞
  | .bothDisclosed => 0
  | .bothHidden => PkE.nM * PkE.nM

theorem stage0Guess_le_gCap (d : ChildDisc) : stage0Guess d ≤ fr 1 (2 ^ 187) := by
  cases d
  · exact zero_le_gCap
  · exact nM_sq_le_gCap

section WeightDefs

open scoped Classical

variable {τ : Type}

/-- Stage-0 credit bank: stage-0 answers (excluding `honest0`) whose chain has not yet reached `dom2`. -/
noncomputable def pend0 (spec : PkChainSpec τ) (st : ChainState) : Finset (BitVec 256) :=
  st.s0.filter fun x0 =>
    x0 ≠ spec.honest0 ∧ (x0 ∉ st.dom1 ∨ st.val1 x0 ∉ st.dom2)

/-- Stage-1 credit bank: stage-1 inputs (excluding `honest0`) whose answer is not `honest1`
and has not yet been queried at stage 2. -/
noncomputable def pend1 (spec : PkChainSpec τ) (st : ChainState) : Finset (BitVec 256) :=
  st.dom1.filter fun x0 =>
    x0 ≠ spec.honest0 ∧ st.val1 x0 ≠ spec.honest1 ∧ st.val1 x0 ∉ st.dom2

theorem mem_pend0 {spec : PkChainSpec τ} {st : ChainState} {x0 : BitVec 256} :
    x0 ∈ pend0 spec st ↔
      x0 ∈ st.s0 ∧ x0 ≠ spec.honest0 ∧ (x0 ∉ st.dom1 ∨ st.val1 x0 ∉ st.dom2) := by
  simp [pend0]

theorem mem_pend1 {spec : PkChainSpec τ} {st : ChainState} {x0 : BitVec 256} :
    x0 ∈ pend1 spec st ↔
      x0 ∈ st.dom1 ∧ x0 ≠ spec.honest0 ∧ st.val1 x0 ≠ spec.honest1 ∧ st.val1 x0 ∉ st.dom2 := by
  simp [pend1]

variable [DecidableEq τ]

/-- Cached hitting stage-2 inputs (excluding `spec.honest1`). -/
noncomputable def hit2 (spec : PkChainSpec τ) (st : ChainState) : Finset (BitVec 256) :=
  st.dom2.filter fun x1 => x1 ≠ spec.honest1 ∧ spec.out (st.val2 x1) = spec.target

/-- Cached stage-1 inputs (excluding `spec.honest0`) whose answer lands in `hit2 ∪ {honest1}`. -/
noncomputable def hit1 (spec : PkChainSpec τ) (st : ChainState) : Finset (BitVec 256) :=
  st.dom1.filter fun x0 =>
    x0 ≠ spec.honest0 ∧ (st.val1 x0 = spec.honest1 ∨ st.val1 x0 ∈ hit2 spec st)

/-- **3-call chain win event**: a fresh stage-0 query hits `honest0`, or a fresh stage-0 answer
reaches `hit1` (meaning a completed chain `stage0 → stage1 → honest1` or
`stage0 → stage1 → stage2 → target`). -/
def ChainHit (spec : PkChainSpec τ) (st : ChainState) : Prop :=
  spec.honest0 ∈ st.s0 ∨ ∃ x0 ∈ st.s0, x0 ∈ hit1 spec st

/-- Raw multiplicative weight `(1 - α)^(|pend0| + |pend1|) * (1 - β)^(|hit2| + |hit1|)`. -/
noncomputable def rawPkWeight (spec : PkChainSpec τ) (st : ChainState) : ℝ≥0∞ :=
  (1 - alphaPk) ^ ((pend0 spec st).card + (pend1 spec st).card) *
  (1 - betaPk) ^ ((hit2 spec st).card + (hit1 spec st).card)

/-- `GoodW` state weight for the 3-call root chain: `0` once `ChainHit` has occurred,
else `rawPkWeight`. -/
noncomputable def pkWeight (spec : PkChainSpec τ) (st : ChainState) : ℝ≥0∞ :=
  if ChainHit spec st then 0 else rawPkWeight spec st

/-- First-hit boolean flag for a fresh query `q` returning `y`. -/
noncomputable def pkFlag (spec : PkChainSpec τ) (st : ChainState) (q : ChainQuery)
    (y : BitVec 256) : Bool :=
  decide (¬ ChainHit spec st ∧ ChainHit spec (st.step q y))

theorem mem_hit2 {spec : PkChainSpec τ} {st : ChainState} {x1 : BitVec 256} :
    x1 ∈ hit2 spec st ↔ x1 ∈ st.dom2 ∧ x1 ≠ spec.honest1 ∧ spec.out (st.val2 x1) = spec.target := by
  simp [hit2]

theorem mem_hit1 {spec : PkChainSpec τ} {st : ChainState} {x0 : BitVec 256} :
    x0 ∈ hit1 spec st ↔
      x0 ∈ st.dom1 ∧ x0 ≠ spec.honest0 ∧ (st.val1 x0 = spec.honest1 ∨ st.val1 x0 ∈ hit2 spec st) := by
  simp [hit1]

theorem rawPkWeight_le_one (spec : PkChainSpec τ) (st : ChainState) :
    rawPkWeight spec st ≤ 1 := by
  unfold rawPkWeight
  exact (mul_le_mul' (pow_le_one₀ (by simp) tsub_le_self)
    (pow_le_one₀ (by simp) tsub_le_self)).trans (by simp)

theorem pkWeight_le_one (spec : PkChainSpec τ) (st : ChainState) :
    pkWeight spec st ≤ 1 := by
  unfold pkWeight
  split_ifs
  · exact bot_le
  · exact rawPkWeight_le_one spec st

theorem chainHit_init (spec : PkChainSpec τ) : ¬ ChainHit spec ChainState.init := by
  simp [ChainHit, ChainState.init]

theorem pkWeight_init (spec : PkChainSpec τ) : pkWeight spec ChainState.init = 1 := by
  have hp0 : pend0 spec ChainState.init = ∅ := by ext x; simp [mem_pend0, ChainState.init]
  have hp1 : pend1 spec ChainState.init = ∅ := by ext x; simp [mem_pend1, ChainState.init]
  have hh2 : hit2 spec ChainState.init = ∅ := by ext x; simp [mem_hit2, ChainState.init]
  have hh1 : hit1 spec ChainState.init = ∅ := by ext x; simp [mem_hit1, ChainState.init]
  unfold pkWeight rawPkWeight
  rw [if_neg (chainHit_init spec), hp0, hp1, hh2, hh1]
  simp

/-- **Soundness of `ChainHit` against any forged 3-call chain**: if a fresh stage-0 answer `y0 ∈ s0`
either equals `honest0`, or reaches `honest1` via stage 1, or reaches `target` via stage 1 and
stage 2, then `ChainHit` holds. -/
theorem chainHit_of_forged_chain (spec : PkChainSpec τ) (st : ChainState) {y0 : BitVec 256}
    (hy0 : y0 ∈ st.s0)
    (hchain : y0 = spec.honest0 ∨
      (y0 ∈ st.dom1 ∧ (st.val1 y0 = spec.honest1 ∨
        (st.val1 y0 ∈ st.dom2 ∧ spec.out (st.val2 (st.val1 y0)) = spec.target)))) :
    ChainHit spec st := by
  rcases hchain with rfl | ⟨h1, hrest⟩
  · exact .inl hy0
  · by_cases h0 : y0 = spec.honest0
    · subst h0; exact .inl hy0
    · refine .inr ⟨y0, hy0, mem_hit1.2 ⟨h1, h0, ?_⟩⟩
      rcases hrest with heq1 | ⟨h2, hout⟩
      · exact .inl heq1
      · by_cases heq1 : st.val1 y0 = spec.honest1
        · exact .inl heq1
        · exact .inr (mem_hit2.2 ⟨h2, heq1, hout⟩)

/-- **Insensitivity to `pk_sum` disclosure**: even if the adversary knows both honest top children
`(p1, p2)` and `pk_sum = pkSumOf p1 p2` and chooses any forged pair `(a, b)` with arbitrary
`pkSumOf a b` (including `pkSumOf a b = pkSumOf p1 p2`), matching the packed public key
`pkPack (pkSumOf a b) (pkHashOf r2) = pkPack (pkSumOf p1 p2) (pkHashOf a2)` forces
`ChainHit (pkChainSpecMod a0 a1 a2) st`. -/
theorem chainHit_of_pkPack_hit (p1 p2 a b : Node) (a0 a1 a2 : BitVec 256) (st : ChainState)
    {y0 : BitVec 256} (hy0 : y0 ∈ st.s0)
    (hchain : y0 = a0 ∨
      (y0 ∈ st.dom1 ∧ (st.val1 y0 = a1 ∨
        (st.val1 y0 ∈ st.dom2 ∧
          pkPack (pkSumOf a b) (pkHashOf (st.val2 (st.val1 y0))) =
            pkPack (pkSumOf p1 p2) (pkHashOf a2))))) :
    ChainHit (pkChainSpecMod a0 a1 a2) st := by
  refine chainHit_of_forged_chain (pkChainSpecMod a0 a1 a2) st hy0 ?_
  rcases hchain with rfl | ⟨h1, hrest⟩
  · exact .inl rfl
  · refine .inr ⟨h1, ?_⟩
    rcases hrest with rfl | ⟨h2, hpk⟩
    · exact .inl rfl
    · exact .inr ⟨h2, ((pkPack_eq_iff a b p1 p2 _ a2).1 hpk).2⟩

/-! #### Per-stage step theorems -/

/-- **Stage 0** (fresh `wireHN 3 0 0 8 0 a b`): deposits 1 credit `(1 - α)` into `pend0` when
`|hit1| < 2^69`, or pays `rawPkWeight ≤ 1/2^512` directly inside `PkE.nS` when `|hit1| ≥ 2^69`. -/
theorem pkWeight_step_stage0 (spec : PkChainSpec τ) {h : ℝ≥0∞} (hh : h ≠ ⊤)
    (hc : cE ≤ PkE.nS + h) (st : ChainState)
    {g : ℝ≥0∞} (hg : g ≤ fr 1 (2 ^ 187)) (sv : ℝ≥0∞) (hsv : sv ≤ 1) :
    g + sv * (pkWeight spec st * (1 - h)) ≤
      PkE.nS + sv * expectedValue ($ᵗ BitVec 256) (fun y0 =>
        if pkFlag spec st .stage0 y0 then 0
        else pkWeight spec (st.query0 y0)) := by
  by_cases hhit : ChainHit spec st
  · unfold pkWeight; rw [if_pos hhit]
    exact step_zero (hg.trans gCap_le_nS)
  have hW : pkWeight spec st = rawPkWeight spec st := by unfold pkWeight; rw [if_neg hhit]
  rw [hW]
  by_cases hbig : 2 ^ 69 ≤ (hit1 spec st).card
  · have hMsmall : rawPkWeight spec st ≤ fr 1 (2 ^ 512) := by
      unfold rawPkWeight
      calc (1 - alphaPk) ^ ((pend0 spec st).card + (pend1 spec st).card) *
              (1 - betaPk) ^ ((hit2 spec st).card + (hit1 spec st).card)
          ≤ 1 * (1 - betaPk) ^ ((hit2 spec st).card + (hit1 spec st).card) :=
            mul_le_mul' (pow_le_one₀ (by simp) tsub_le_self) le_rfl
        _ = (1 - betaPk) ^ ((hit2 spec st).card + (hit1 spec st).card) := one_mul _
        _ ≤ (1 - betaPk) ^ (2 ^ 69) :=
            pow_le_pow_of_le_one' tsub_le_self (hbig.trans (Nat.le_add_left _ _))
        _ ≤ fr 1 (2 ^ 512) := one_sub_betaPk_pow_le
    exact step_tiny_weight hsv ((add_le_add le_rfl hMsmall).trans (g_add_tiny_le_nS hg))
  · have hlt : (hit1 spec st).card < 2 ^ 69 := Nat.lt_of_not_ge hbig
    let Bad0 : Finset (BitVec 256) := insert spec.honest0 (hit1 spec st)
    have hBadCard : Bad0.card ≤ 2 ^ 69 := by
      have h1 : Bad0.card ≤ (hit1 spec st).card + 1 := Finset.card_insert_le _ _
      omega
    have hBadProb : Pr[fun y0 : BitVec 256 => y0 ∈ Bad0 | ($ᵗ BitVec 256)] ≤ fr 1 (2 ^ 187) := by
      rw [probEvent_uniform_mem_finset']
      have hle : (Bad0.card : ℝ≥0∞) / 2 ^ 256 ≤ fr (2 ^ 69) (2 ^ 256) := by
        unfold fr
        have hden : ((2 ^ 256 : ℕ) : ℝ≥0∞) = (2 : ℝ≥0∞) ^ 256 := by
          rw [Nat.cast_pow, Nat.cast_ofNat]
        rw [hden]
        exact ENNReal.div_le_div_right (by exact_mod_cast hBadCard) _
      exact hle.trans (fr_le_fr (by norm_num) (by norm_num) (by norm_num))
    have hNotBad : ∀ y0, y0 ∉ Bad0 →
        pkFlag spec st .stage0 y0 = false ∧
        (1 - alphaPk) * rawPkWeight spec st ≤ pkWeight spec (st.query0 y0) := by
      intro y0 hy0
      have hne0 : y0 ≠ spec.honest0 := fun e => hy0 (by rw [e]; exact Finset.mem_insert_self _ _)
      have hnh1 : y0 ∉ hit1 spec st := fun hm => hy0 (Finset.mem_insert_of_mem hm)
      have hHit2Eq : hit2 spec (st.query0 y0) = hit2 spec st := rfl
      have hHit1Eq : hit1 spec (st.query0 y0) = hit1 spec st := rfl
      have hPend1Eq : pend1 spec (st.query0 y0) = pend1 spec st := rfl
      have hNotHit : ¬ ChainHit spec (st.query0 y0) := by
        rintro (h0 | ⟨x0, hx0, hx1⟩)
        · rcases Finset.mem_insert.1 h0 with heq | hm
          · exact hne0 heq.symm
          · exact hhit (.inl hm)
        · rw [hHit1Eq] at hx1
          rcases Finset.mem_insert.1 hx0 with rfl | hm
          · exact hnh1 hx1
          · exact hhit (.inr ⟨x0, hm, hx1⟩)
      have hflag : pkFlag spec st .stage0 y0 = false := by
        unfold pkFlag; exact decide_eq_false fun h => hNotHit h.2
      refine ⟨hflag, ?_⟩
      unfold pkWeight
      rw [if_neg hNotHit]
      have hPend0Sub : pend0 spec (st.query0 y0) ⊆ insert y0 (pend0 spec st) := by
        intro x0 hx0
        rw [mem_pend0] at hx0
        rw [Finset.mem_insert, mem_pend0]
        rcases Finset.mem_insert.1 hx0.1 with rfl | hm
        · exact .inl rfl
        · exact .inr ⟨hm, hx0.2⟩
      have hCardLe : (pend0 spec (st.query0 y0)).card + (pend1 spec (st.query0 y0)).card ≤
          ((pend0 spec st).card + (pend1 spec st).card) + 1 := by
        rw [hPend1Eq]
        have := (Finset.card_le_card hPend0Sub).trans (Finset.card_insert_le _ _)
        omega
      unfold rawPkWeight
      rw [hHit2Eq, hHit1Eq, ← mul_assoc, ← pow_succ']
      exact mul_le_mul' (pow_le_pow_of_le_one' tsub_le_self hCardLe) le_rfl
    set E := expectedValue ($ᵗ BitVec 256) (fun y0 =>
      if pkFlag spec st .stage0 y0 then 0 else pkWeight spec (st.query0 y0))
    set qBad := expectedValue ($ᵗ BitVec 256) fun y0 => if y0 ∈ Bad0 then (0 : ℝ≥0∞) else 1
    have hE_ge : qBad * ((1 - alphaPk) * rawPkWeight spec st) ≤ E := by
      dsimp only [qBad, E]
      rw [← expectedValue_mul_const]
      refine expectedValue_mono _ fun y0 => ?_
      by_cases hy0 : y0 ∈ Bad0
      · simp [hy0]
      · obtain ⟨hfl, hwt⟩ := hNotBad y0 hy0
        simp [hy0, hfl, hwt]
    have hSplitBad : qBad + Pr[fun y0 : BitVec 256 => y0 ∈ Bad0 | ($ᵗ BitVec 256)] = 1 :=
      pr_split_prop' ($ᵗ BitVec 256) (fun y0 => y0 ∈ Bad0)
    have hqBad_le : qBad ≤ 1 := le_self_add.trans hSplitBad.le
    have h1_le : 1 ≤ qBad * (1 - alphaPk) + (alphaPk + fr 1 (2 ^ 187)) := by
      calc (1 : ℝ≥0∞)
          = qBad + Pr[fun y0 : BitVec 256 => y0 ∈ Bad0 | ($ᵗ BitVec 256)] := hSplitBad.symm
        _ ≤ qBad + fr 1 (2 ^ 187) := add_le_add le_rfl hBadProb
        _ = qBad * (1 - alphaPk) + qBad * alphaPk + fr 1 (2 ^ 187) := by
            rw [← mul_add, tsub_add_cancel_of_le alphaPk_le_one, mul_one]
        _ ≤ qBad * (1 - alphaPk) + 1 * alphaPk + fr 1 (2 ^ 187) :=
            add_le_add (add_le_add le_rfl (mul_le_mul' hqBad_le le_rfl)) le_rfl
        _ = qBad * (1 - alphaPk) + (alphaPk + fr 1 (2 ^ 187)) := by rw [one_mul, add_assoc]
    have hM_le : rawPkWeight spec st ≤ E + (alphaPk + fr 1 (2 ^ 187)) * rawPkWeight spec st := by
      calc rawPkWeight spec st
          = 1 * rawPkWeight spec st := (one_mul _).symm
        _ ≤ (qBad * (1 - alphaPk) + (alphaPk + fr 1 (2 ^ 187))) * rawPkWeight spec st :=
            mul_le_mul' h1_le le_rfl
        _ = qBad * ((1 - alphaPk) * rawPkWeight spec st) +
              (alphaPk + fr 1 (2 ^ 187)) * rawPkWeight spec st := by rw [add_mul, mul_assoc]
        _ ≤ E + (alphaPk + fr 1 (2 ^ 187)) * rawPkWeight spec st := add_le_add hE_ge le_rfl
    exact step_scaled (rawPkWeight_le_one spec st) hsv hh
      (hg.trans gCap_le_nS) ((g_add_alphaPk_add_acc_le_cE hg).trans hc) hM_le

/-- **Stage 1** (fresh `wireHRep 3 0 0 8 0 x0` with `x0 ∉ st.dom1`): deposits 1 credit `(1 - α)`
into `pend1` (unified for both pending `x0 ∈ s0` and non-pending `x0 ∉ s0`), or pays
`rawPkWeight ≤ 1/2^512` directly inside `PkE.nS` when `|hit2| ≥ 2^69`. -/
theorem pkWeight_step_stage1 (spec : PkChainSpec τ) {h : ℝ≥0∞} (hh : h ≠ ⊤)
    (hc : cE ≤ PkE.nS + h) (st : ChainState) (x0 : BitVec 256) (hfresh : x0 ∉ st.dom1)
    {g : ℝ≥0∞} (hg : g ≤ fr 1 (2 ^ 187)) (sv : ℝ≥0∞) (hsv : sv ≤ 1) :
    g + sv * (pkWeight spec st * (1 - h)) ≤
      PkE.nS + sv * expectedValue ($ᵗ BitVec 256) (fun y1 =>
        if pkFlag spec st (.stage1 x0) y1 then 0
        else pkWeight spec (st.query1 x0 y1)) := by
  by_cases hhit : ChainHit spec st
  · unfold pkWeight; rw [if_pos hhit]
    exact step_zero (hg.trans gCap_le_nS)
  have hW : pkWeight spec st = rawPkWeight spec st := by unfold pkWeight; rw [if_neg hhit]
  rw [hW]
  by_cases hbig : 2 ^ 69 ≤ (hit2 spec st).card
  · have hMsmall : rawPkWeight spec st ≤ fr 1 (2 ^ 512) := by
      unfold rawPkWeight
      calc (1 - alphaPk) ^ ((pend0 spec st).card + (pend1 spec st).card) *
              (1 - betaPk) ^ ((hit2 spec st).card + (hit1 spec st).card)
          ≤ 1 * (1 - betaPk) ^ ((hit2 spec st).card + (hit1 spec st).card) :=
            mul_le_mul' (pow_le_one₀ (by simp) tsub_le_self) le_rfl
        _ = (1 - betaPk) ^ ((hit2 spec st).card + (hit1 spec st).card) := one_mul _
        _ ≤ (1 - betaPk) ^ (2 ^ 69) :=
            pow_le_pow_of_le_one' tsub_le_self (hbig.trans (Nat.le_add_right _ _))
        _ ≤ fr 1 (2 ^ 512) := one_sub_betaPk_pow_le
    exact step_tiny_weight hsv ((add_le_add le_rfl hMsmall).trans (g_add_tiny_le_nS hg))
  · have hlt : (hit2 spec st).card < 2 ^ 69 := Nat.lt_of_not_ge hbig
    let Bad1 : Finset (BitVec 256) := insert spec.honest1 (hit2 spec st)
    have hBadCard : Bad1.card ≤ 2 ^ 69 := by
      have h1 : Bad1.card ≤ (hit2 spec st).card + 1 := Finset.card_insert_le _ _
      omega
    have hBadProb : Pr[fun y1 : BitVec 256 => y1 ∈ Bad1 | ($ᵗ BitVec 256)] ≤ fr 1 (2 ^ 187) := by
      rw [probEvent_uniform_mem_finset']
      have hle : (Bad1.card : ℝ≥0∞) / 2 ^ 256 ≤ fr (2 ^ 69) (2 ^ 256) := by
        unfold fr
        have hden : ((2 ^ 256 : ℕ) : ℝ≥0∞) = (2 : ℝ≥0∞) ^ 256 := by
          rw [Nat.cast_pow, Nat.cast_ofNat]
        rw [hden]
        exact ENNReal.div_le_div_right (by exact_mod_cast hBadCard) _
      exact hle.trans (fr_le_fr (by norm_num) (by norm_num) (by norm_num))
    have hNotBad : ∀ y1, y1 ∉ Bad1 →
        pkFlag spec st (.stage1 x0) y1 = false ∧
        (1 - alphaPk) * rawPkWeight spec st ≤ pkWeight spec (st.query1 x0 y1) := by
      intro y1 hy1
      have hne1 : y1 ≠ spec.honest1 := fun e => hy1 (by rw [e]; exact Finset.mem_insert_self _ _)
      have hnh2 : y1 ∉ hit2 spec st := fun hm => hy1 (Finset.mem_insert_of_mem hm)
      have hHit2Eq : hit2 spec (st.query1 x0 y1) = hit2 spec st := rfl
      have hHit1Eq : hit1 spec (st.query1 x0 y1) = hit1 spec st := by
        ext z
        simp only [mem_hit1, ChainState.query1, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hz, hne0, hval⟩
          · rw [Function.update_self] at hval
            exact (hval.elim hne1 hnh2).elim
          · have hzx : z ≠ x0 := fun e => hfresh (e ▸ hz)
            rw [Function.update_of_ne hzx] at hval
            exact ⟨hz, hne0, hval⟩
        · rintro ⟨hz, hne0, hval⟩
          have hzx : z ≠ x0 := fun e => hfresh (e ▸ hz)
          exact ⟨.inr hz, hne0, by rw [Function.update_of_ne hzx]; exact hval⟩
      have hNotHit : ¬ ChainHit spec (st.query1 x0 y1) := by
        unfold ChainHit
        rw [hHit1Eq]
        exact hhit
      have hflag : pkFlag spec st (.stage1 x0) y1 = false := by
        unfold pkFlag; exact decide_eq_false fun h => hNotHit h.2
      refine ⟨hflag, ?_⟩
      unfold pkWeight
      rw [if_neg hNotHit]
      have hPend0Sub : pend0 spec (st.query1 x0 y1) ⊆ pend0 spec st := by
        intro z hz
        rw [mem_pend0] at hz ⊢
        refine ⟨hz.1, hz.2.1, ?_⟩
        by_cases hzx : z = x0
        · subst hzx; exact .inl hfresh
        · rcases hz.2.2 with hnd | hv
          · exact .inl fun hm => hnd (Finset.mem_insert_of_mem hm)
          · dsimp only [ChainState.query1] at hv
            rw [Function.update_of_ne hzx] at hv
            exact .inr hv
      have hPend1Sub : pend1 spec (st.query1 x0 y1) ⊆ insert x0 (pend1 spec st) := by
        intro z hz
        rw [mem_pend1] at hz
        rw [Finset.mem_insert, mem_pend1]
        rcases Finset.mem_insert.1 hz.1 with rfl | hzd
        · exact .inl rfl
        · have hzx : z ≠ x0 := fun e => hfresh (e ▸ hzd)
          dsimp only [ChainState.query1] at hz
          rw [Function.update_of_ne hzx] at hz
          exact .inr ⟨hzd, hz.2⟩
      have hCardLe : (pend0 spec (st.query1 x0 y1)).card + (pend1 spec (st.query1 x0 y1)).card ≤
          ((pend0 spec st).card + (pend1 spec st).card) + 1 := by
        have h0 := Finset.card_le_card hPend0Sub
        have h1 := (Finset.card_le_card hPend1Sub).trans (Finset.card_insert_le _ _)
        omega
      unfold rawPkWeight
      rw [hHit2Eq, hHit1Eq, ← mul_assoc, ← pow_succ']
      exact mul_le_mul' (pow_le_pow_of_le_one' tsub_le_self hCardLe) le_rfl
    set E := expectedValue ($ᵗ BitVec 256) (fun y1 =>
      if pkFlag spec st (.stage1 x0) y1 then 0 else pkWeight spec (st.query1 x0 y1))
    set qBad := expectedValue ($ᵗ BitVec 256) fun y1 => if y1 ∈ Bad1 then (0 : ℝ≥0∞) else 1
    have hE_ge : qBad * ((1 - alphaPk) * rawPkWeight spec st) ≤ E := by
      dsimp only [qBad, E]
      rw [← expectedValue_mul_const]
      refine expectedValue_mono _ fun y1 => ?_
      by_cases hy1 : y1 ∈ Bad1
      · simp [hy1]
      · obtain ⟨hfl, hwt⟩ := hNotBad y1 hy1
        simp [hy1, hfl, hwt]
    have hSplitBad : qBad + Pr[fun y1 : BitVec 256 => y1 ∈ Bad1 | ($ᵗ BitVec 256)] = 1 :=
      pr_split_prop' ($ᵗ BitVec 256) (fun y1 => y1 ∈ Bad1)
    have hqBad_le : qBad ≤ 1 := le_self_add.trans hSplitBad.le
    have h1_le : 1 ≤ qBad * (1 - alphaPk) + (alphaPk + fr 1 (2 ^ 187)) := by
      calc (1 : ℝ≥0∞)
          = qBad + Pr[fun y1 : BitVec 256 => y1 ∈ Bad1 | ($ᵗ BitVec 256)] := hSplitBad.symm
        _ ≤ qBad + fr 1 (2 ^ 187) := add_le_add le_rfl hBadProb
        _ = qBad * (1 - alphaPk) + qBad * alphaPk + fr 1 (2 ^ 187) := by
            rw [← mul_add, tsub_add_cancel_of_le alphaPk_le_one, mul_one]
        _ ≤ qBad * (1 - alphaPk) + 1 * alphaPk + fr 1 (2 ^ 187) :=
            add_le_add (add_le_add le_rfl (mul_le_mul' hqBad_le le_rfl)) le_rfl
        _ = qBad * (1 - alphaPk) + (alphaPk + fr 1 (2 ^ 187)) := by rw [one_mul, add_assoc]
    have hM_le : rawPkWeight spec st ≤ E + (alphaPk + fr 1 (2 ^ 187)) * rawPkWeight spec st := by
      calc rawPkWeight spec st
          = 1 * rawPkWeight spec st := (one_mul _).symm
        _ ≤ (qBad * (1 - alphaPk) + (alphaPk + fr 1 (2 ^ 187))) * rawPkWeight spec st :=
            mul_le_mul' h1_le le_rfl
        _ = qBad * ((1 - alphaPk) * rawPkWeight spec st) +
              (alphaPk + fr 1 (2 ^ 187)) * rawPkWeight spec st := by rw [add_mul, mul_assoc]
        _ ≤ E + (alphaPk + fr 1 (2 ^ 187)) * rawPkWeight spec st := add_le_add hE_ge le_rfl
    exact step_scaled (rawPkWeight_le_one spec st) hsv hh
      (hg.trans gCap_le_nS) ((g_add_alphaPk_add_acc_le_cE hg).trans hc) hM_le

/-- **Stage 2** (fresh `wireHRep 3 0 0 8 1 x1` with `x1 ∉ st.dom2`):
- if `x1 = honest1`: neutral (`pkWeight` only increases);
- if `x1` is live (`pre1 ∩ s0` nonempty) OR has `≥ 2` stage-1 preimages (`pre1.card ≥ 2`):
  consumes 2 banked credits `(1 - α)^2` against `Pr[out y2 = target] ≤ nPk51 ≤ 3 α - α^2`;
- otherwise (`pre1 ∩ s0 = ∅` and `pre1.card ≤ 1`): cannot trigger `ChainHit`, and adds at most
  1 element to `hit2` and at most 1 element to `hit1` when hitting `target` (cost `≤ 2 nPk51 β`). -/
theorem pkWeight_step_stage2 (spec : PkChainSpec τ) {h : ℝ≥0∞} (hh : h ≠ ⊤)
    (hc : cE ≤ PkE.nS + h) (st : ChainState) (x1 : BitVec 256) (hfresh : x1 ∉ st.dom2)
    {g : ℝ≥0∞} (hg : g ≤ fr 1 (2 ^ 187)) (sv : ℝ≥0∞) (hsv : sv ≤ 1) :
    g + sv * (pkWeight spec st * (1 - h)) ≤
      PkE.nS + sv * expectedValue ($ᵗ BitVec 256) (fun y2 =>
        if pkFlag spec st (.stage2 x1) y2 then 0
        else pkWeight spec (st.query2 x1 y2)) := by
  by_cases hhit : ChainHit spec st
  · unfold pkWeight; rw [if_pos hhit]
    exact step_zero (hg.trans gCap_le_nS)
  have hW : pkWeight spec st = rawPkWeight spec st := by unfold pkWeight; rw [if_neg hhit]
  rw [hW]
  let pre1 : Finset (BitVec 256) :=
    st.dom1.filter fun x0 => x0 ≠ spec.honest0 ∧ st.val1 x0 = x1
  have hPend0Sub : ∀ y2, pend0 spec (st.query2 x1 y2) ⊆ pend0 spec st := by
    intro y2 x0 hx0
    rw [mem_pend0] at hx0 ⊢
    refine ⟨hx0.1, hx0.2.1, hx0.2.2.imp_right fun hnd hm => hnd (Finset.mem_insert_of_mem hm)⟩
  have hPend1Sub : ∀ y2, pend1 spec (st.query2 x1 y2) ⊆ pend1 spec st := by
    intro y2 x0 hx0
    rw [mem_pend1] at hx0 ⊢
    exact ⟨hx0.1, hx0.2.1, hx0.2.2.1, fun hm => hx0.2.2.2 (Finset.mem_insert_of_mem hm)⟩
  -- Trivial case: `x1 = spec.honest1`
  by_cases hx1 : x1 = spec.honest1
  · have hHit2Eq : ∀ y2, hit2 spec (st.query2 x1 y2) = hit2 spec st := by
      intro y2; ext z
      simp only [mem_hit2, ChainState.query2, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hz, hne, hout⟩
        · exact (hne hx1).elim
        · have hzx : z ≠ x1 := fun e => hfresh (e ▸ hz)
          rw [Function.update_of_ne hzx] at hout
          exact ⟨hz, hne, hout⟩
      · rintro ⟨hz, hne, hout⟩
        have hzx : z ≠ x1 := fun e => hfresh (e ▸ hz)
        exact ⟨.inr hz, hne, by rw [Function.update_of_ne hzx]; exact hout⟩
    have hHit1Eq : ∀ y2, hit1 spec (st.query2 x1 y2) = hit1 spec st := by
      intro y2; ext x0
      rw [mem_hit1, mem_hit1, hHit2Eq y2]; rfl
    have hGe : ∀ y2, rawPkWeight spec st ≤
        if pkFlag spec st (.stage2 x1) y2 then 0 else pkWeight spec (st.query2 x1 y2) := by
      intro y2
      have hnh : ¬ ChainHit spec (st.query2 x1 y2) := by
        unfold ChainHit; rw [hHit1Eq y2]; exact hhit
      have hfl : pkFlag spec st (.stage2 x1) y2 = false := by
        unfold pkFlag; exact decide_eq_false fun h => hnh h.2
      simp only [hfl, Bool.false_eq_true, ↓reduceIte]
      unfold pkWeight; rw [if_neg hnh]
      unfold rawPkWeight; rw [hHit2Eq y2, hHit1Eq y2]
      exact mul_le_mul' (pow_le_pow_of_le_one' tsub_le_self
        (Nat.add_le_add (Finset.card_le_card (hPend0Sub y2)) (Finset.card_le_card (hPend1Sub y2)))) le_rfl
    have hE_ge : rawPkWeight spec st ≤ expectedValue ($ᵗ BitVec 256) (fun y2 =>
        if pkFlag spec st (.stage2 x1) y2 then 0 else pkWeight spec (st.query2 x1 y2)) := by
      calc rawPkWeight spec st
          = expectedValue ($ᵗ BitVec 256) (fun _ => rawPkWeight spec st) := (ev_const _ _).symm
        _ ≤ _ := expectedValue_mono _ hGe
    exact step_scaled (o := 0) (rawPkWeight_le_one spec st) hsv hh
      (hg.trans gCap_le_nS)
      (by rw [add_zero]; exact (hg.trans gCap_le_nS).trans le_self_add)
      (by simpa using hE_ge)
  -- Main case: `x1 ≠ spec.honest1`
  have hPre1Sub : pre1 ⊆ pend1 spec st := by
    intro x0 hx0
    simp only [pre1, Finset.mem_filter] at hx0
    exact mem_pend1.2 ⟨hx0.1, hx0.2.1, hx0.2.2 ▸ hx1, hx0.2.2 ▸ hfresh⟩
  have hPend1Eq : ∀ y2, pend1 spec (st.query2 x1 y2) = pend1 spec st \ pre1 := by
    intro y2; ext x0
    simp only [mem_pend1, ChainState.query2, Finset.mem_sdiff, Finset.mem_insert,
      pre1, Finset.mem_filter]
    tauto
  have hPre0Sub : pre1 ∩ st.s0 ⊆ pend0 spec st := by
    intro x0 hx0
    rw [Finset.mem_inter] at hx0
    simp only [pre1, Finset.mem_filter] at hx0
    exact mem_pend0.2 ⟨hx0.2, hx0.1.2.1, .inr (hx0.1.2.2 ▸ hfresh)⟩
  have hPend0Eq : ∀ y2, pend0 spec (st.query2 x1 y2) = pend0 spec st \ (pre1 ∩ st.s0) := by
    intro y2; ext x0
    simp only [mem_pend0, ChainState.query2, Finset.mem_sdiff, Finset.mem_inter,
      Finset.mem_insert, pre1, Finset.mem_filter]
    by_cases hdom : x0 ∈ st.dom1
    · constructor
      · rintro ⟨hs0, hne0, hnd | hval⟩
        · exact (hnd hdom).elim
        · exact ⟨⟨hs0, hne0, .inr fun hm => hval (.inr hm)⟩, fun h => hval (.inl h.1.2.2)⟩
      · rintro ⟨⟨hs0, hne0, hnd | hval⟩, hnot⟩
        · exact (hnd hdom).elim
        · refine ⟨hs0, hne0, .inr ?_⟩
          rintro (heq | hm)
          · exact hnot ⟨⟨hdom, hne0, heq⟩, hs0⟩
          · exact hval hm
    · constructor
      · rintro ⟨hs0, hne0, _⟩
        exact ⟨⟨hs0, hne0, .inl hdom⟩, fun h => hdom h.1.1⟩
      · rintro ⟨⟨hs0, hne0, _⟩, _⟩
        exact ⟨hs0, hne0, .inl hdom⟩
  have hCard0 : ∀ y2, (pend0 spec (st.query2 x1 y2)).card + (pre1 ∩ st.s0).card =
      (pend0 spec st).card := fun y2 => by
    rw [hPend0Eq y2, Finset.card_sdiff_add_card_eq_card hPre0Sub]
  have hCard1 : ∀ y2, (pend1 spec (st.query2 x1 y2)).card + pre1.card =
      (pend1 spec st).card := fun y2 => by
    rw [hPend1Eq y2, Finset.card_sdiff_add_card_eq_card hPre1Sub]
  let Hit2 : BitVec 256 → Prop := fun y2 => spec.out y2 = spec.target
  have hHit2Prob : Pr[Hit2 | ($ᵗ BitVec 256)] ≤ nPk51 := spec.mass_le
  have hMissHit2 : ∀ y2, ¬ Hit2 y2 → hit2 spec (st.query2 x1 y2) = hit2 spec st := by
    intro y2 hy2; ext z
    simp only [mem_hit2, ChainState.query2, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hz, hne, hout⟩
      · rw [Function.update_self] at hout; exact (hy2 hout).elim
      · have hzx : z ≠ x1 := fun e => hfresh (e ▸ hz)
        rw [Function.update_of_ne hzx] at hout
        exact ⟨hz, hne, hout⟩
    · rintro ⟨hz, hne, hout⟩
      have hzx : z ≠ x1 := fun e => hfresh (e ▸ hz)
      exact ⟨.inr hz, hne, by rw [Function.update_of_ne hzx]; exact hout⟩
  have hMissHit1 : ∀ y2, ¬ Hit2 y2 → hit1 spec (st.query2 x1 y2) = hit1 spec st := by
    intro y2 hy2; ext x0
    rw [mem_hit1, mem_hit1, hMissHit2 y2 hy2]; rfl
  by_cases htwo : 2 ≤ (pre1 ∩ st.s0).card + pre1.card
  · -- Subcase 2A/2B: live chain (`pre1 ∩ s0 ≠ ∅`) OR multi-collision (`pre1.card ≥ 2`).
    have hSumGe : 2 ≤ (pend0 spec st).card + (pend1 spec st).card := by
      have c0 := hCard0 0
      have c1 := hCard1 0
      omega
    set u := (pend0 spec st).card + (pend1 spec st).card - 2
    set M' : ℝ≥0∞ := (1 - alphaPk) ^ u * (1 - betaPk) ^ ((hit2 spec st).card + (hit1 spec st).card)
    have hM'_le : M' ≤ 1 :=
      (mul_le_mul' (pow_le_one₀ (by simp) tsub_le_self)
        (pow_le_one₀ (by simp) tsub_le_self)).trans (by simp)
    have hRawFactor : rawPkWeight spec st = (1 - alphaPk) ^ 2 * M' := by
      unfold rawPkWeight
      have hexp : (pend0 spec st).card + (pend1 spec st).card = 2 + u := by omega
      rw [hexp, pow_add, mul_assoc]
    have hMissBranch : ∀ y2, ¬ Hit2 y2 →
        pkFlag spec st (.stage2 x1) y2 = false ∧
        M' ≤ pkWeight spec (st.query2 x1 y2) := by
      intro y2 hy2
      have hnh : ¬ ChainHit spec (st.query2 x1 y2) := by
        unfold ChainHit; rw [hMissHit1 y2 hy2]; exact hhit
      have hfl : pkFlag spec st (.stage2 x1) y2 = false := by
        unfold pkFlag; exact decide_eq_false fun h => hnh h.2
      refine ⟨hfl, ?_⟩
      unfold pkWeight; rw [if_neg hnh]
      unfold rawPkWeight; rw [hMissHit2 y2 hy2, hMissHit1 y2 hy2]
      have hle_u : (pend0 spec (st.query2 x1 y2)).card + (pend1 spec (st.query2 x1 y2)).card ≤ u := by
        have c0 := hCard0 y2
        have c1 := hCard1 y2
        omega
      exact mul_le_mul' (pow_le_pow_of_le_one' tsub_le_self hle_u) le_rfl
    set qMiss := expectedValue ($ᵗ BitVec 256) fun y2 => if Hit2 y2 then (0 : ℝ≥0∞) else 1
    have hSplitHit2 : qMiss + Pr[Hit2 | ($ᵗ BitVec 256)] = 1 :=
      pr_split_prop' ($ᵗ BitVec 256) Hit2
    have hq_ge : (1 - alphaPk) ^ 2 ≤ qMiss + alphaPk := by
      have h2a_fin : 2 * alphaPk ≠ ⊤ :=
        ENNReal.mul_ne_top (by norm_num) alphaPk_ne_top
      refine ENNReal.le_of_add_le_add_right h2a_fin ?_
      calc (1 - alphaPk) ^ 2 + 2 * alphaPk
          = 1 + alphaPk * alphaPk := one_sub_sq_add_two alphaPk_le_one
        _ = (qMiss + Pr[Hit2 | ($ᵗ BitVec 256)]) + alphaPk * alphaPk := by rw [hSplitHit2]
        _ ≤ (qMiss + nPk51) + alphaPk * alphaPk := add_le_add (add_le_add le_rfl hHit2Prob) le_rfl
        _ = qMiss + (nPk51 + alphaPk * alphaPk) := by rw [add_assoc]
        _ ≤ qMiss + 3 * alphaPk := add_le_add le_rfl nPk51_add_alphaPk_sq_le_three_alphaPk
        _ = qMiss + alphaPk + 2 * alphaPk := by ring
    have hE_ge : qMiss * M' ≤ expectedValue ($ᵗ BitVec 256) (fun y2 =>
        if pkFlag spec st (.stage2 x1) y2 then 0 else pkWeight spec (st.query2 x1 y2)) := by
      dsimp only [qMiss]
      rw [← expectedValue_mul_const]
      refine expectedValue_mono _ fun y2 => ?_
      by_cases hy2 : Hit2 y2
      · rw [if_pos hy2, zero_mul]; exact bot_le
      · obtain ⟨hfl, hwt⟩ := hMissBranch y2 hy2
        rw [if_neg hy2, one_mul]
        simp only [hfl, Bool.false_eq_true, ↓reduceIte, hwt]
    have hga : g + alphaPk ≤ PkE.nS + (1 - alphaPk) ^ 2 * h :=
      consume2_room_of_cE alphaPk_le_one cE_ne_top' (g_add_alphaPk_add_two_mul_le_cE hg) hc
    rw [hRawFactor]
    exact step_consume2 hM'_le hsv (hg.trans gCap_le_nS) hga hq_ge hE_ge
  · -- Subcase 2C: `pre1 ∩ s0 = ∅` AND `pre1.card ≤ 1`.
    have hDisj0 : pre1 ∩ st.s0 = ∅ := by
      by_contra hne
      obtain ⟨x0, hx0⟩ := Finset.nonempty_iff_ne_empty.2 hne
      have hx0_pre : x0 ∈ pre1 := (Finset.mem_inter.1 hx0).1
      have h1 : 1 ≤ (pre1 ∩ st.s0).card := Finset.one_le_card.2 ⟨x0, hx0⟩
      have h2 : 1 ≤ pre1.card := Finset.one_le_card.2 ⟨x0, hx0_pre⟩
      omega
    have hPre1Le : pre1.card ≤ 1 := by omega
    have hHit2Sub : ∀ y2, hit2 spec (st.query2 x1 y2) ⊆ insert x1 (hit2 spec st) := by
      intro y2 z hz
      rw [mem_hit2] at hz
      rw [Finset.mem_insert, mem_hit2]
      rcases Finset.mem_insert.1 hz.1 with rfl | hzd
      · exact .inl rfl
      · have hzx : z ≠ x1 := fun e => hfresh (e ▸ hzd)
        dsimp only [ChainState.query2] at hz
        rw [Function.update_of_ne hzx] at hz
        exact .inr ⟨hzd, hz.2⟩
    have hHit1Sub : ∀ y2, hit1 spec (st.query2 x1 y2) ⊆ hit1 spec st ∪ pre1 := by
      intro y2 x0 hx0
      rw [mem_hit1] at hx0
      rw [Finset.mem_union, mem_hit1]
      rcases hx0.2.2 with heq1 | hh2
      · exact .inl ⟨hx0.1, hx0.2.1, .inl heq1⟩
      · rcases Finset.mem_insert.1 (hHit2Sub y2 hh2) with heq | hm2
        · exact .inr (Finset.mem_filter.2 ⟨hx0.1, hx0.2.1, heq⟩)
        · exact .inl ⟨hx0.1, hx0.2.1, .inr hm2⟩
    have hNoWin : ∀ y2, pkFlag spec st (.stage2 x1) y2 = false ∧
        ¬ ChainHit spec (st.query2 x1 y2) := by
      intro y2
      have hnh : ¬ ChainHit spec (st.query2 x1 y2) := by
        rintro (h0 | ⟨x0, hx0, hx1'⟩)
        · exact hhit (.inl h0)
        · rcases Finset.mem_union.1 (hHit1Sub y2 hx1') with hm | hpre
          · exact hhit (.inr ⟨x0, hx0, hm⟩)
          · have : x0 ∈ pre1 ∩ st.s0 := Finset.mem_inter.2 ⟨hpre, hx0⟩
            rw [hDisj0] at this; exact Finset.notMem_empty _ this
      exact ⟨by unfold pkFlag; exact decide_eq_false fun h => hnh h.2, hnh⟩
    have hPoint : ∀ y2, rawPkWeight spec st ≤
        (if pkFlag spec st (.stage2 x1) y2 then 0 else pkWeight spec (st.query2 x1 y2)) +
        (if Hit2 y2 then (1 : ℝ≥0∞) else 0) * (2 * betaPk * rawPkWeight spec st) := by
      intro y2
      obtain ⟨hfl, hnh⟩ := hNoWin y2
      simp only [hfl, Bool.false_eq_true, ↓reduceIte]
      unfold pkWeight; rw [if_neg hnh]
      have hPendLe : (pend0 spec (st.query2 x1 y2)).card + (pend1 spec (st.query2 x1 y2)).card ≤
          (pend0 spec st).card + (pend1 spec st).card :=
        Nat.add_le_add (Finset.card_le_card (hPend0Sub y2)) (Finset.card_le_card (hPend1Sub y2))
      by_cases hy2 : Hit2 y2
      · rw [if_pos hy2, one_mul]
        have hHitCardLe : (hit2 spec (st.query2 x1 y2)).card + (hit1 spec (st.query2 x1 y2)).card ≤
            ((hit2 spec st).card + (hit1 spec st).card) + 2 := by
          have c2 := (Finset.card_le_card (hHit2Sub y2)).trans (Finset.card_insert_le _ _)
          have c1 := (Finset.card_le_card (hHit1Sub y2)).trans (Finset.card_union_le _ _)
          omega
        have hGe : (1 - betaPk) ^ 2 * rawPkWeight spec st ≤
            rawPkWeight spec (st.query2 x1 y2) := by
          unfold rawPkWeight
          have hpow : (1 - betaPk) ^ ((hit2 spec st).card + (hit1 spec st).card + 2) =
              (1 - betaPk) ^ 2 * (1 - betaPk) ^ ((hit2 spec st).card + (hit1 spec st).card) := by
            rw [add_comm, pow_add]
          calc (1 - betaPk) ^ 2 *
                ((1 - alphaPk) ^ ((pend0 spec st).card + (pend1 spec st).card) *
                  (1 - betaPk) ^ ((hit2 spec st).card + (hit1 spec st).card))
              = (1 - alphaPk) ^ ((pend0 spec st).card + (pend1 spec st).card) *
                  ((1 - betaPk) ^ 2 *
                    (1 - betaPk) ^ ((hit2 spec st).card + (hit1 spec st).card)) := by ring
            _ = (1 - alphaPk) ^ ((pend0 spec st).card + (pend1 spec st).card) *
                  (1 - betaPk) ^ ((hit2 spec st).card + (hit1 spec st).card + 2) := by rw [hpow]
            _ ≤ _ := mul_le_mul' (pow_le_pow_of_le_one' tsub_le_self hPendLe)
                  (pow_le_pow_of_le_one' tsub_le_self hHitCardLe)
        calc rawPkWeight spec st
            = 1 * rawPkWeight spec st := (one_mul _).symm
          _ ≤ (1 + betaPk * betaPk) * rawPkWeight spec st := mul_le_mul' le_self_add le_rfl
          _ = ((1 - betaPk) ^ 2 + 2 * betaPk) * rawPkWeight spec st := by
              rw [one_sub_sq_add_two betaPk_le_one]
          _ = (1 - betaPk) ^ 2 * rawPkWeight spec st + 2 * betaPk * rawPkWeight spec st :=
              add_mul _ _ _
          _ ≤ rawPkWeight spec (st.query2 x1 y2) + 2 * betaPk * rawPkWeight spec st :=
              add_le_add hGe le_rfl
      · rw [if_neg hy2, zero_mul, add_zero]
        unfold rawPkWeight; rw [hMissHit2 y2 hy2, hMissHit1 y2 hy2]
        exact mul_le_mul' (pow_le_pow_of_le_one' tsub_le_self hPendLe) le_rfl
    have hE_le : rawPkWeight spec st ≤
        expectedValue ($ᵗ BitVec 256) (fun y2 =>
          if pkFlag spec st (.stage2 x1) y2 then 0 else pkWeight spec (st.query2 x1 y2)) +
        (2 * nPk51 * betaPk) * rawPkWeight spec st := by
      calc rawPkWeight spec st
          = expectedValue ($ᵗ BitVec 256) (fun _ => rawPkWeight spec st) := (ev_const _ _).symm
        _ ≤ expectedValue ($ᵗ BitVec 256) (fun y2 =>
              (if pkFlag spec st (.stage2 x1) y2 then 0 else pkWeight spec (st.query2 x1 y2)) +
              (if Hit2 y2 then (1 : ℝ≥0∞) else 0) * (2 * betaPk * rawPkWeight spec st)) :=
              expectedValue_mono _ hPoint
        _ = expectedValue ($ᵗ BitVec 256) (fun y2 =>
              if pkFlag spec st (.stage2 x1) y2 then 0 else pkWeight spec (st.query2 x1 y2)) +
            Pr[Hit2 | ($ᵗ BitVec 256)] * (2 * betaPk * rawPkWeight spec st) := by
              rw [expectedValue_add, expectedValue_mul_const, ← expectedValue_ite_one]
        _ ≤ expectedValue ($ᵗ BitVec 256) (fun y2 =>
              if pkFlag spec st (.stage2 x1) y2 then 0 else pkWeight spec (st.query2 x1 y2)) +
            nPk51 * (2 * betaPk * rawPkWeight spec st) :=
              add_le_add le_rfl (mul_le_mul' hHit2Prob le_rfl)
        _ = expectedValue ($ᵗ BitVec 256) (fun y2 =>
              if pkFlag spec st (.stage2 x1) y2 then 0 else pkWeight spec (st.query2 x1 y2)) +
            (2 * nPk51 * betaPk) * rawPkWeight spec st := by ring
    exact step_scaled (rawPkWeight_le_one spec st) hsv hh
      (hg.trans gCap_le_nS) ((g_add_two_nPk_beta_le_cE hg).trans hc) hE_le

/-- **Master per-step theorem (`pkWeight_step`)**: the `repWeight_step` analogue for a site
answered by a 3-call chain with fixed root target, in the J8 `GoodW` form with linear floor
`PkE.nS = 1 / 2^128` and any survival hazard `h` satisfying `cE ≤ PkE.nS + h`.
Works for every fresh query at stage 0, 1, or 2 in arbitrary adaptive order, and for any guess
charge `g ≤ fr 1 (2^187)` (covering both disclosed children `g = 0` and hidden children
`g = PkE.nC^2`, `PkE.nM^2`, or `1 / 2^256`). -/
theorem pkWeight_step (spec : PkChainSpec τ) {h : ℝ≥0∞} (hh : h ≠ ⊤)
    (hc : cE ≤ PkE.nS + h) (st : ChainState) (q : ChainQuery) (hfresh : st.fresh q)
    {g : ℝ≥0∞} (hg : g ≤ fr 1 (2 ^ 187)) (sv : ℝ≥0∞) (hsv : sv ≤ 1) :
    g + sv * (pkWeight spec st * (1 - h)) ≤
      PkE.nS + sv * expectedValue ($ᵗ BitVec 256) (fun y =>
        if pkFlag spec st q y then 0
        else pkWeight spec (st.step q y)) := by
  cases q with
  | stage0 => exact pkWeight_step_stage0 spec hh hc st hg sv hsv
  | stage1 x0 => exact pkWeight_step_stage1 spec hh hc st x0 hfresh hg sv hsv
  | stage2 x1 => exact pkWeight_step_stage2 spec hh hc st x1 hfresh hg sv hsv

/-- Explicit corollary for the disclosed-children case (`g = 0`, e.g. after signature 1 or under
`Pub sd sw topTree` in `S2769`, where both top children and `pk_sum` are already public). -/
theorem pkWeight_step_disclosed (spec : PkChainSpec τ) {h : ℝ≥0∞} (hh : h ≠ ⊤)
    (hc : cE ≤ PkE.nS + h) (st : ChainState) (q : ChainQuery) (hfresh : st.fresh q)
    (sv : ℝ≥0∞) (hsv : sv ≤ 1) :
    (0 : ℝ≥0∞) + sv * (pkWeight spec st * (1 - h)) ≤
      PkE.nS + sv * expectedValue ($ᵗ BitVec 256) (fun y =>
        if pkFlag spec st q y then 0
        else pkWeight spec (st.step q y)) :=
  pkWeight_step spec hh hc st q hfresh zero_le_gCap sv hsv

/-- Explicit corollary for stage 0 parameterized by `ChildDisc` (both children disclosed vs
both children hidden). -/
theorem pkWeight_step_childDisc (spec : PkChainSpec τ) {h : ℝ≥0∞} (hh : h ≠ ⊤)
    (hc : cE ≤ PkE.nS + h) (st : ChainState) (d : ChildDisc) (sv : ℝ≥0∞) (hsv : sv ≤ 1) :
    stage0Guess d + sv * (pkWeight spec st * (1 - h)) ≤
      PkE.nS + sv * expectedValue ($ᵗ BitVec 256) (fun y =>
        if pkFlag spec st .stage0 y then 0
        else pkWeight spec (st.query0 y)) :=
  pkWeight_step_stage0 spec hh hc st (stage0Guess_le_gCap d) sv hsv

/-! ### 5. Adaptive 3-call chain player lift to `J8.GoodW` and `J8.lemmaSW_one` -/

/-- Adaptive player interacting with a 3-call root chain: at each step either stops or submits a
query `q` (if fresh in the current state; non-fresh/memoized queries are zero-cost no-ops) with
guess charge `g ≤ fr 1 (2^187)`. -/
inductive ChainAdv : Type where
  | done : ChainAdv
  | query (q : ChainQuery) (g : ℝ≥0∞) (hg : g ≤ fr 1 (2 ^ 187))
      (k : BitVec 256 → ChainAdv) : ChainAdv

/-- Interpret a `ChainAdv` as a `SpikeJ.SAdv`. Non-fresh queries repeat the cached answer with
`g = 0` and no state change (matching memoization in `DetSt`). -/
noncomputable def ChainAdv.toSAdv (spec : PkChainSpec τ) (st : ChainState) : ChainAdv → SAdv
  | .done => .done
  | .query q g _ k =>
      if st.fresh q then
        .node ($ᵗ BitVec 256) (fun y => pkFlag spec st q y) g
          (fun y => (k y).toSAdv spec (st.step q y))
      else
        let cached : BitVec 256 := match q with
          | .stage0 => 0
          | .stage1 x0 => st.val1 x0
          | .stage2 x1 => st.val2 x1
        .node (pure cached) (fun _ => false) 0 (fun y => (k y).toSAdv spec st)

/-- Every adaptive `ChainAdv` satisfies `J8.GoodW PkE.nS h (pkWeight spec st)`. -/
theorem chainAdv_goodW (spec : PkChainSpec τ) {h : ℝ≥0∞} (hh : h ≠ ⊤)
    (hc : cE ≤ PkE.nS + h) (A : ChainAdv) :
    ∀ st : ChainState, GoodW PkE.nS h (pkWeight spec st) (A.toSAdv spec st) := by
  induction A with
  | done =>
    intro st; exact pkWeight_le_one spec st
  | query q g hg k ih =>
    intro st
    unfold ChainAdv.toSAdv
    by_cases hfr : st.fresh q
    · rw [if_pos hfr]
      refine ⟨pkWeight_le_one spec st, hg.trans gCap_le_nS,
        fun y => pkWeight spec (st.step q y), fun y => pkWeight_le_one spec _,
        fun sv hsv => pkWeight_step spec hh hc st q hfr hg sv hsv,
        fun y => ih y (st.step q y)⟩
    · rw [if_neg hfr]
      refine ⟨pkWeight_le_one spec st, bot_le, fun _ => pkWeight spec st,
        fun _ => pkWeight_le_one spec st, fun sv hsv => ?_, fun y => ih y st⟩
      simp only [Bool.false_eq_true, ↓reduceIte, expectedValue_pure]
      exact step_scaled (o := 0) (pkWeight_le_one spec st) hsv hh bot_le (by simp) (by simp)

/-- **Survival bound for any adaptive 3-call root-chain adversary** at `ChainState.init`:
`E[1[win] + Σ g] ≤ PkE.nS * n + (1 - (1 - h)^n)`. -/
theorem chainAdv_survival (spec : PkChainSpec τ) {h : ℝ≥0∞} (hh : h ≠ ⊤)
    (hc : cE ≤ PkE.nS + h) (A : ChainAdv) (n : ℕ) :
    expectedValue (play (A.toSAdv spec ChainState.init) n) J ≤
      PkE.nS * (n : ℝ≥0∞) + (1 - (1 - h) ^ n) := by
  have hG := chainAdv_goodW spec hh hc A ChainState.init
  rw [pkWeight_init] at hG
  exact lemmaSW_one PkE.nS h nS_ne_top' _ hG n

/-! #### Concrete attack corollaries (forward disclosed, reverse pre-cache, middle-out collision) -/

/-- Forward 3-step attack (`stage0 → stage1 → stage2`) with both top children already disclosed
(`g = 0` at every step). -/
def forwardDisclosedAdv : ChainAdv :=
  .query .stage0 0 zero_le_gCap fun y0 =>
    .query (.stage1 y0) 0 zero_le_gCap fun y1 =>
      .query (.stage2 y1) 0 zero_le_gCap fun _ => .done

theorem forwardDisclosed_survival (spec : PkChainSpec τ) {h : ℝ≥0∞} (hh : h ≠ ⊤)
    (hc : cE ≤ PkE.nS + h) :
    expectedValue (play (forwardDisclosedAdv.toSAdv spec ChainState.init) 3) J ≤
      PkE.nS * (3 : ℝ≥0∞) + (1 - (1 - h) ^ 3) :=
  chainAdv_survival spec hh hc forwardDisclosedAdv 3

/-- Reverse pre-caching attack (`stage2 x1 → stage1 x0 → stage0`) with both top children disclosed. -/
def reverseAdv (x1 x0 : BitVec 256) : ChainAdv :=
  .query (.stage2 x1) 0 zero_le_gCap fun _ =>
    .query (.stage1 x0) 0 zero_le_gCap fun _ =>
      .query .stage0 0 zero_le_gCap fun _ => .done

theorem reverseAdv_survival (spec : PkChainSpec τ) (x1 x0 : BitVec 256)
    {h : ℝ≥0∞} (hh : h ≠ ⊤) (hc : cE ≤ PkE.nS + h) :
    expectedValue (play ((reverseAdv x1 x0).toSAdv spec ChainState.init) 3) J ≤
      PkE.nS * (3 : ℝ≥0∞) + (1 - (1 - h) ^ 3) :=
  chainAdv_survival spec hh hc (reverseAdv x1 x0) 3

/-- Middle-out multi-collision attack: two stage-1 queries (`x0, x0'`), then stage 2 on the first
output `y1`, then stage 0 (testing the `pre1.card ≥ 2` branch when `y1' = y1`). -/
noncomputable def middleOutAdv (x0 x0' : BitVec 256) : ChainAdv :=
  .query (.stage1 x0) (fr 1 (2 ^ 256)) fr256_le_gCap fun y1 =>
    .query (.stage1 x0') (fr 1 (2 ^ 256)) fr256_le_gCap fun _ =>
      .query (.stage2 y1) (fr 1 (2 ^ 256)) fr256_le_gCap fun _ =>
        .query .stage0 0 zero_le_gCap fun _ => .done

theorem middleOutAdv_survival (spec : PkChainSpec τ) (x0 x0' : BitVec 256)
    {h : ℝ≥0∞} (hh : h ≠ ⊤) (hc : cE ≤ PkE.nS + h) :
    expectedValue (play ((middleOutAdv x0 x0').toSAdv spec ChainState.init) 4) J ≤
      PkE.nS * (4 : ℝ≥0∞) + (1 - (1 - h) ^ 4) :=
  chainAdv_survival spec hh hc (middleOutAdv x0 x0') 4

/-! ### 6. Abstract product composition with any other `GoodW` weight (e.g. `J8.repWeight`, `SmWeight.mergeWeight`) -/

/-- A step that moves ONLY an external weight `W` (such as `J8.repWeight` or `SmWeight.mergeWeight`),
keeping `pkWeight spec cst` fixed inside the scale `sv ≤ 1`. -/
theorem prodWeight_step_other {σ β : Type} (W : σ → ℝ≥0∞) (BadOther : σ → Prop)
    (spec : PkChainSpec τ) {h g : ℝ≥0∞} (hg : g ≤ PkE.nS)
    (s : σ) (cst : ChainState) (μ : ProbComp β) (next : β → σ) (flagOther : β → Bool)
    (hflag : ∀ b, flagOther b = decide (¬ BadOther s ∧ BadOther (next b)))
    (hstepOther : ∀ sv' ≤ 1,
      g + sv' * (W s * (1 - h)) ≤
        PkE.nS + sv' * expectedValue μ (fun b => if flagOther b then 0 else W (next b)))
    (sv : ℝ≥0∞) (hsv : sv ≤ 1) :
    g + sv * ((W s * pkWeight spec cst) * (1 - h)) ≤
      PkE.nS + sv * expectedValue μ (fun b =>
        if decide (¬ (BadOther s ∨ ChainHit spec cst) ∧ (BadOther (next b) ∨ ChainHit spec cst)) then 0
        else W (next b) * pkWeight spec cst) := by
  by_cases hpk : ChainHit spec cst
  · have hzero : W s * pkWeight spec cst = 0 := by
      unfold pkWeight; rw [if_pos hpk, mul_zero]
    rw [hzero]
    exact step_zero hg
  set P := pkWeight spec cst
  have hP_le : P ≤ 1 := pkWeight_le_one spec cst
  have hsvP : sv * P ≤ 1 := (mul_le_mul' hsv hP_le).trans (by simp)
  have hstep := hstepOther (sv * P) hsvP
  have hflagEq : ∀ b,
      (if decide (¬ (BadOther s ∨ ChainHit spec cst) ∧ (BadOther (next b) ∨ ChainHit spec cst)) then (0 : ℝ≥0∞)
        else W (next b) * pkWeight spec cst) =
      (if flagOther b then 0 else W (next b)) * P := by
    intro b
    have hfl : decide (¬ (BadOther s ∨ ChainHit spec cst) ∧ (BadOther (next b) ∨ ChainHit spec cst)) =
        flagOther b := by
      rw [hflag b]
      apply decide_eq_decide.2
      simp only [hpk, or_false]
    rw [hfl]
    cases flagOther b
    · rfl
    · simp
  calc g + sv * ((W s * pkWeight spec cst) * (1 - h))
      = g + (sv * P) * (W s * (1 - h)) := by dsimp only [P]; ring
    _ ≤ PkE.nS + (sv * P) * expectedValue μ (fun b => if flagOther b then 0 else W (next b)) := hstep
    _ = PkE.nS + sv * (expectedValue μ (fun b => if flagOther b then 0 else W (next b)) * P) := by ring
    _ = PkE.nS + sv * expectedValue μ (fun b =>
          if decide (¬ (BadOther s ∨ ChainHit spec cst) ∧ (BadOther (next b) ∨ ChainHit spec cst)) then 0
          else W (next b) * pkWeight spec cst) := by
          rw [← expectedValue_mul_const]
          exact congrArg (fun x => PkE.nS + sv * x)
            (congrArg (expectedValue μ) (funext fun b => (hflagEq b).symm))

/-- A fresh root-chain query moves ONLY `pkWeight`, keeping any external weight `W`
(such as `J8.repWeight` or `SmWeight.mergeWeight`) fixed inside the scale `sv ≤ 1`. -/
theorem prodWeight_step_pk {σ : Type} (W : σ → ℝ≥0∞) (BadOther : σ → Prop)
    (hW_le : ∀ s, W s ≤ 1) (hW_zero : ∀ s, BadOther s → W s = 0)
    (spec : PkChainSpec τ) {h : ℝ≥0∞} (hh : h ≠ ⊤) (hc : cE ≤ PkE.nS + h)
    (s : σ) (cst : ChainState) (q : ChainQuery) (hfresh : cst.fresh q)
    {g : ℝ≥0∞} (hg : g ≤ fr 1 (2 ^ 187)) (sv : ℝ≥0∞) (hsv : sv ≤ 1) :
    g + sv * ((W s * pkWeight spec cst) * (1 - h)) ≤
      PkE.nS + sv * expectedValue ($ᵗ BitVec 256) (fun y =>
        if decide (¬ (BadOther s ∨ ChainHit spec cst) ∧ (BadOther s ∨ ChainHit spec (cst.step q y))) then 0
        else W s * pkWeight spec (cst.step q y)) := by
  by_cases hoth : BadOther s
  · have hzero : W s * pkWeight spec cst = 0 := by
      rw [hW_zero s hoth, zero_mul]
    rw [hzero]
    exact step_zero (hg.trans gCap_le_nS)
  set R := W s
  have hR_le : R ≤ 1 := hW_le s
  have hsvR : sv * R ≤ 1 := (mul_le_mul' hsv hR_le).trans (by simp)
  have hstep := pkWeight_step spec hh hc cst q hfresh hg (sv * R) hsvR
  have hflagEq : ∀ y,
      (if decide (¬ (BadOther s ∨ ChainHit spec cst) ∧ (BadOther s ∨ ChainHit spec (cst.step q y))) then (0 : ℝ≥0∞)
        else W s * pkWeight spec (cst.step q y)) =
      (if pkFlag spec cst q y then 0 else pkWeight spec (cst.step q y)) * R := by
    intro y
    have hfl : decide (¬ (BadOther s ∨ ChainHit spec cst) ∧ (BadOther s ∨ ChainHit spec (cst.step q y))) =
        pkFlag spec cst q y := by
      unfold pkFlag
      apply decide_eq_decide.2
      simp only [hoth, false_or]
    rw [hfl]
    cases pkFlag spec cst q y
    · simp only [Bool.false_eq_true, ↓reduceIte]; dsimp only [R]; rw [mul_comm]
    · simp
  calc g + sv * ((W s * pkWeight spec cst) * (1 - h))
      = g + (sv * R) * (pkWeight spec cst * (1 - h)) := by dsimp only [R]; ring
    _ ≤ PkE.nS + (sv * R) * expectedValue ($ᵗ BitVec 256) (fun y =>
          if pkFlag spec cst q y then 0 else pkWeight spec (cst.step q y)) := hstep
    _ = PkE.nS + sv * (expectedValue ($ᵗ BitVec 256) (fun y =>
          if pkFlag spec cst q y then 0 else pkWeight spec (cst.step q y)) * R) := by ring
    _ = PkE.nS + sv * expectedValue ($ᵗ BitVec 256) (fun y =>
          if decide (¬ (BadOther s ∨ ChainHit spec cst) ∧ (BadOther s ∨ ChainHit spec (cst.step q y))) then 0
          else W s * pkWeight spec (cst.step q y)) := by
          rw [← expectedValue_mul_const]
          exact congrArg (fun x => PkE.nS + sv * x)
            (congrArg (expectedValue ($ᵗ BitVec 256)) (funext fun y => (hflagEq y).symm))

end WeightDefs

end ShrincsGolfCandidate.J8.PkChain
