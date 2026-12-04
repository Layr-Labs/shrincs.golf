import ShrincsGolf
import ShrincsGolfCandidate.V3.Requests
import ShrincsGolfCandidate.V3.Digits

namespace ShrincsGolfCandidate.V3.BlindCore

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
set_option linter.style.haveILetI false
set_option linter.constructorNameAsVariable false

def splitWord (low high : Nat) : BitVec (high + low) ≃ BitVec low × BitVec high where
  toFun value := (value.extractLsb' 0 low, value.extractLsb' low high)
  invFun pair := pair.2 ++ pair.1
  left_inv value := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    split <;> simp_all
    omega
  right_inv pair := by
    dsimp
    apply Prod.ext
    · dsimp only
      rw [BitVec.extractLsb'_append_eq_of_add_le (by omega)]
      exact BitVec.extractLsb'_eq_self
    · dsimp only
      rw [BitVec.extractLsb'_append_eq_of_le (by omega), Nat.sub_self]
      exact BitVec.extractLsb'_eq_self

/-- Keep the full 256-bit planted answer in the table (`BitVec 0` residual high part). -/
def splitAnswer : BitVec 256 ≃ BitVec 256 × BitVec 0 := splitWord 256 0

theorem uniform_split_low (low high : Nat) :
    𝒮[(fun value : BitVec (high + low) => value.extractLsb' 0 low) <$>
        ($ᵗ BitVec (high + low))] = 𝒮[$ᵗ BitVec low] := by
  let split := splitWord low high
  have equidistributed := evalSPMF_map_bijective_uniform_cross _ split split.bijective
  have projected := congrArg (fun distribution => Prod.fst <$> distribution) equidistributed
  calc
    _ = 𝒮[Prod.fst <$> (split <$> ($ᵗ BitVec (high + low)))] := by
      simp only [Functor.map_map, split, splitWord, Equiv.coe_fn_mk]
    _ = 𝒮[Prod.fst <$> ($ᵗ (BitVec low × BitVec high))] := by
      simpa only [evalSPMF_map] using projected
    _ = _ := evalSPMF_map_fst_uniformSample_prod

noncomputable abbrev risk : ENNReal := ((2 : ENNReal) ^ 128)⁻¹
noncomputable abbrev unitRisk : ENNReal := ((2 : ENNReal) ^ 256)⁻¹
noncomputable abbrev baseUnit : ENNReal := (3 * (2 : ENNReal) ^ 256)⁻¹

/-- Exact per-query binding budget `(4 * 2^128 + 10) / (3 * 2^256)` (`tag = 0`). -/
noncomputable abbrev bindingRisk : ENNReal := ((4 * 2 ^ 128 + 10 : Nat) : ENNReal) * baseUnit

/-- Exact per-query BGS coverage budget `2 / (3 * 2^128) = (2 * 2^128) / (3 * 2^256)`. -/
noncomputable abbrev coverageRisk : ENNReal := ((2 * 2 ^ 128 : Nat) : ENNReal) * baseUnit

/-- Exact per-query WOTS-digest target collision bound `(4 * 2^128 - 4) / (3 * 2^256)`. -/
noncomputable abbrev wotsRisk : ENNReal := ((4 * 2 ^ 128 - 4 : Nat) : ENNReal) * baseUnit

theorem baseUnit_ne_zero : baseUnit ≠ 0 := by
  rw [baseUnit, ne_eq, ENNReal.inv_eq_zero]
  exact ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top (by norm_num))

theorem baseUnit_ne_top : baseUnit ≠ ⊤ := by
  rw [baseUnit, ne_eq, ENNReal.inv_eq_top]
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num))

theorem three_mul_baseUnit : (3 : ENNReal) * baseUnit = unitRisk := by
  have h3 : (3 : ENNReal) ≠ 0 := by norm_num
  have h3t : (3 : ENNReal) ≠ ⊤ := by norm_num
  have hp : (2 : ENNReal) ^ 256 ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [baseUnit, unitRisk, ENNReal.mul_inv (Or.inl h3) (Or.inr hp), ← mul_assoc,
    ENNReal.mul_inv_cancel h3 h3t, one_mul]

theorem risk_mul_risk : risk * risk = unitRisk := by
  have hn : (2 : ENNReal) ^ 128 ≠ 0 := pow_ne_zero _ (by norm_num)
  change _ = ((2 : ENNReal) ^ (128 + 128 : Nat))⁻¹
  rw [pow_add, ENNReal.mul_inv (Or.inl hn) (Or.inr hn)]

theorem nat_mul_baseUnit_eq_div (n : Nat) :
    (n : ENNReal) * baseUnit = (n : ENNReal) / (3 * (2 : ENNReal) ^ 256) := by
  rw [baseUnit, div_eq_mul_inv]

theorem risk_eq_baseUnit : risk = ((3 * 2 ^ 128 : Nat) : ENNReal) * baseUnit := by
  have h3 : (3 : ENNReal) ≠ 0 := by norm_num
  have h3t : (3 : ENNReal) ≠ ⊤ := by norm_num
  have h128 : (2 : ENNReal) ^ 128 ≠ 0 := pow_ne_zero _ (by norm_num)
  have h128t : (2 : ENNReal) ^ 128 ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat, mul_assoc,
    show (3 : ENNReal) * ((2 : ENNReal) ^ 128 * baseUnit) =
      (2 : ENNReal) ^ 128 * ((3 : ENNReal) * baseUnit) by ring,
    three_mul_baseUnit, ← risk_mul_risk, ← mul_assoc, ENNReal.mul_inv_cancel h128 h128t, one_mul]

theorem risk_le_bindingRisk : risk ≤ bindingRisk := by
  rw [risk_eq_baseUnit, bindingRisk]
  exact mul_le_mul' (by exact_mod_cast (show 3 * 2 ^ 128 ≤ 4 * 2 ^ 128 + 10 by omega)) le_rfl

theorem wotsRisk_le_bindingRisk : wotsRisk ≤ bindingRisk := by
  rw [wotsRisk, bindingRisk]
  exact mul_le_mul' (by exact_mod_cast (show 4 * 2 ^ 128 - 4 ≤ 4 * 2 ^ 128 + 10 by omega)) le_rfl

theorem coverageRisk_eq : coverageRisk = (2 : ENNReal) / (3 * (2 : ENNReal) ^ 128) := by
  have h3 : (3 : ENNReal) ≠ 0 := by norm_num
  have h128 : (2 : ENNReal) ^ 128 ≠ 0 := pow_ne_zero _ (by norm_num)
  have h128t : (2 : ENNReal) ^ 128 ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  rw [coverageRisk, baseUnit, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [show (2 : ENNReal) ^ 256 = (2 : ENNReal) ^ 128 * (2 : ENNReal) ^ 128 by
    rw [← pow_add]]
  rw [show (3 : ENNReal) * ((2 : ENNReal) ^ 128 * (2 : ENNReal) ^ 128) =
      (3 * (2 : ENNReal) ^ 128) * (2 : ENNReal) ^ 128 by ring]
  rw [ENNReal.mul_inv (Or.inl (mul_ne_zero h3 h128)) (Or.inr h128)]
  rw [show (2 : ENNReal) * (2 : ENNReal) ^ 128 * ((3 * (2 : ENNReal) ^ 128)⁻¹ * ((2 : ENNReal) ^ 128)⁻¹) =
      2 * (3 * (2 : ENNReal) ^ 128)⁻¹ * ((2 : ENNReal) ^ 128 * ((2 : ENNReal) ^ 128)⁻¹) by ring]
  rw [ENNReal.mul_inv_cancel h128 h128t, mul_one, div_eq_mul_inv]

theorem six_pow128_baseUnit :
    ((6 * 2 ^ 128 : Nat) : ENNReal) * baseUnit = ((2 : ENNReal) ^ 127)⁻¹ := by
  have h2 : (2 : ENNReal) ≠ 0 := by norm_num
  have h2t : (2 : ENNReal) ≠ ⊤ := by norm_num
  have h127 : (2 : ENNReal) ^ 127 ≠ 0 := pow_ne_zero _ h2
  have h6 : ((6 * 2 ^ 128 : Nat) : ENNReal) = 2 * ((3 * 2 ^ 128 : Nat) : ENNReal) := by
    push_cast; ring
  rw [h6, mul_assoc, ← risk_eq_baseUnit, risk]
  rw [show (128 : Nat) = 127 + 1 by decide, pow_succ, ENNReal.mul_inv (Or.inl h127) (Or.inr h2)]
  rw [mul_left_comm, ENNReal.mul_inv_cancel h2 h2t, mul_one]

theorem uniform_low_answer (target : BitVec 128) :
    Pr[fun value : BitVec 256 => value.extractLsb' 0 128 = target |
      ($ᵗ BitVec 256)] = risk := by
  rw [← probOutput_map, probOutput_def, uniform_split_low 128 128]
  change Pr[= target | ($ᵗ BitVec 128)] = risk
  norm_num [probOutput_uniformSample, risk]

theorem uniform_high_answer (target : BitVec 128) :
    Pr[fun value : BitVec 256 => value.extractLsb' 128 128 = target |
      ($ᵗ BitVec 256)] = risk := by
  let splitHigh := (splitWord 128 128).trans (Equiv.prodComm _ _)
  have he := evalSPMF_map_bijective_uniform_cross (BitVec 256) splitHigh splitHigh.bijective
  have he' := congrArg (fun distribution => Prod.fst <$> distribution) he
  have hmap :
      𝒮[(fun value : BitVec 256 => value.extractLsb' 128 128) <$> ($ᵗ BitVec 256)] =
        𝒮[$ᵗ BitVec 128] := by
    calc
      _ = 𝒮[Prod.fst <$> (splitHigh <$> ($ᵗ BitVec 256))] := by
        simp only [Functor.map_map, splitHigh, splitWord, Equiv.trans_apply,
          Equiv.prodComm_apply, Prod.swap, Equiv.coe_fn_mk]
      _ = 𝒮[Prod.fst <$> ($ᵗ (BitVec 128 × BitVec 128))] := by
        simpa only [evalSPMF_map] using he'
      _ = _ := evalSPMF_map_fst_uniformSample_prod
  rw [← probOutput_map, probOutput_def, hmap]
  change Pr[= target | ($ᵗ BitVec 128)] = risk
  norm_num [probOutput_uniformSample, risk]

/-! ### Fermat-modulus chain labels (`M = 3 * 2^127`) and root projections -/

abbrev NodeM := BitVec 127 × Fin 3

/-- Extract `(lo127, trit)` from a 256-bit oracle answer. -/
def wideProj (y : BitVec 256) : NodeM :=
  (y.extractLsb' 0 127, Requests.tritOf y)

/-- Extract the 128-bit round-0 root projection (`bit 127 := trit % 2`, `bits 0..126 := lo127`). -/
def rootProj (y : BitVec 256) : BitVec 128 :=
  BitVec.ofNat 1 ((Requests.tritOf y).val % 2) ++ y.extractLsb' 0 127

private def splitWide256 : BitVec 256 ≃ (BitVec 127 × BitVec 1) × (BitVec 64 × BitVec 64) where
  toFun y := ((y.extractLsb' 0 127, y.extractLsb' 127 1),
    (y.extractLsb' 128 64, y.extractLsb' 192 64))
  invFun p := (p.2.2 ++ p.2.1) ++ (p.1.2 ++ p.1.1)
  left_inv y := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_append]
    by_cases h1 : i < 128
    · rw [if_pos h1, BitVec.getLsbD_append]
      by_cases h2 : i < 127
      · rw [if_pos h2, BitVec.getLsbD_extractLsb']; simp [h2]
      · rw [if_neg h2, BitVec.getLsbD_extractLsb']
        have h3 : i - 127 < 1 := by omega
        have h4 : 127 + (i - 127) = i := by omega
        simp [h3, h4]
    · rw [if_neg h1, BitVec.getLsbD_append]
      by_cases h2 : i - 128 < 64
      · rw [if_pos h2, BitVec.getLsbD_extractLsb']
        have h4 : 128 + (i - 128) = i := by omega
        simp [h2, h4]
      · rw [if_neg h2, BitVec.getLsbD_extractLsb']
        have h3 : i - 128 - 64 < 64 := by omega
        have h4 : 192 + (i - 128 - 64) = i := by omega
        simp [h3, h4]
  right_inv p := by
    rcases p with ⟨⟨a, b⟩, ⟨c, d⟩⟩
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add]
      rw [BitVec.getLsbD_append, if_pos (by omega : i < 128),
          BitVec.getLsbD_append, if_pos hi]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
      rw [BitVec.getLsbD_append, if_pos (by omega : 127 + i < 128),
          BitVec.getLsbD_append, if_neg (by omega : ¬ (127 + i < 127)),
          Nat.add_sub_cancel_left]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
      rw [BitVec.getLsbD_append, if_neg (by omega : ¬ (128 + i < 128)),
          Nat.add_sub_cancel_left, BitVec.getLsbD_append, if_pos hi]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
      rw [BitVec.getLsbD_append, if_neg (by omega : ¬ (192 + i < 128)),
          BitVec.getLsbD_append, if_neg (by omega : ¬ (192 + i - 128 < 64))]
      have : 192 + i - 128 - 64 = i := by omega
      rw [this]

private theorem card_bv (n : Nat) : Fintype.card (BitVec n) = 2 ^ n := by
  let e : BitVec n ≃ Fin (2 ^ n) := ⟨BitVec.toFin, BitVec.ofFin, fun _ => rfl, fun _ => rfl⟩
  rw [Fintype.card_congr e, Fintype.card_fin]

theorem probEvent_uniform_bv256 (P : BitVec 256 → Prop) [DecidablePred P] :
    Pr[P | ($ᵗ BitVec 256)] = ((Finset.univ.filter P).card : ENNReal) * unitRisk := by
  rw [probEvent_uniformSample, card_bv 256, div_eq_mul_inv, unitRisk, Nat.cast_pow, Nat.cast_ofNat]

private theorem card_mul_unitRisk_le_baseUnit (c n : Nat) (h : 3 * c ≤ n) :
    (c : ENNReal) * unitRisk ≤ (n : ENNReal) * baseUnit := by
  rw [← three_mul_baseUnit, ← mul_assoc, ← Nat.cast_ofNat (n := 3), ← Nat.cast_mul, mul_comm c 3]
  exact mul_le_mul' (by exact_mod_cast h) le_rfl

theorem uniform_wideProj_le (target : NodeM) :
    Pr[fun y : BitVec 256 => wideProj y = target | ($ᵗ BitVec 256)] ≤
      ((2 * 2 ^ 128 + 4 : Nat) : ENNReal) * baseUnit := by
  rw [probEvent_uniform_bv256]
  apply card_mul_unitRisk_le_baseUnit
  have hbij :
      (Finset.univ.filter (fun y : BitVec 256 => wideProj y = target)).card =
      ((Finset.univ.filter (fun p : BitVec 127 × BitVec 1 => p.1 = target.1)) ×ˢ
       (Finset.univ.filter (fun q : BitVec 64 × BitVec 64 =>
         (q.1.toNat % 3 + q.2.toNat % 3) % 3 = target.2.val))).card := by
    refine Finset.card_bij (fun y _ => splitWide256 y)
      (fun y hy => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
          wideProj, Requests.tritOf, splitWide256, Prod.ext_iff, Fin.ext_iff] at hy ⊢
        exact hy)
      (fun _ _ _ _ h => splitWide256.injective h)
      (fun z hz => ⟨splitWide256.symm z, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hz ⊢
        have hs := splitWide256.apply_symm_apply z
        have h1 : (splitWide256.symm z).extractLsb' 0 127 = z.1.1 := congrArg (fun u => u.1.1) hs
        have h2 : (splitWide256.symm z).extractLsb' 128 64 = z.2.1 := congrArg (fun u => u.2.1) hs
        have h3 : (splitWide256.symm z).extractLsb' 192 64 = z.2.2 := congrArg (fun u => u.2.2) hs
        simp only [wideProj, Requests.tritOf, h1, h2, h3, Prod.ext_iff, Fin.ext_iff]
        exact hz, splitWide256.apply_symm_apply z⟩)
  rw [hbij, Finset.card_product, Digits.card_bv64_pair_trit target.2]
  have hlow : (Finset.univ.filter (fun p : BitVec 127 × BitVec 1 => p.1 = target.1)).card = 2 := by
    rw [show Finset.univ.filter (fun p : BitVec 127 × BitVec 1 => p.1 = target.1) =
        ({target.1} : Finset (BitVec 127)) ×ˢ (Finset.univ : Finset (BitVec 1)) by
      ext ⟨a, b⟩; simp [eq_comm]]
    rw [Finset.card_product, Finset.card_singleton, one_mul, Finset.card_univ, card_bv 1]; rfl
  rw [hlow]
  split_ifs <;> omega

theorem uniform_rootProj_le (target : BitVec 128) :
    Pr[fun y : BitVec 256 => rootProj y = target | ($ᵗ BitVec 256)] ≤
      ((4 * 2 ^ 128 + 4 : Nat) : ENNReal) * baseUnit := by
  rw [probEvent_uniform_bv256]
  apply card_mul_unitRisk_le_baseUnit
  let lo0 : BitVec 127 := target.extractLsb' 0 127
  let bit0 : BitVec 1 := target.extractLsb' 127 1
  have hiff (y : BitVec 256) :
      rootProj y = target ↔
        y.extractLsb' 0 127 = lo0 ∧ BitVec.ofNat 1 ((Requests.tritOf y).val % 2) = bit0 := by
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · have := congrArg (fun v : BitVec 128 => v.extractLsb' 0 127) h
        simpa only [rootProj, lo0, BitVec.extractLsb'_append_eq_of_add_le (by omega : 0 + 127 ≤ 127),
          BitVec.extractLsb'_eq_self] using this
      · have := congrArg (fun v : BitVec 128 => v.extractLsb' 127 1) h
        simpa only [rootProj, bit0, BitVec.extractLsb'_append_eq_of_le (by omega : 127 ≤ 127),
          Nat.sub_self, BitVec.extractLsb'_eq_self] using this
    · rintro ⟨h1, h2⟩
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [rootProj, BitVec.getLsbD_append]
      by_cases hlt : i < 127
      · rw [if_pos hlt, h1]
        simp only [lo0, BitVec.getLsbD_extractLsb', hlt, decide_true, Bool.true_and, Nat.zero_add]
      · rw [if_neg hlt, h2]
        have hi0 : i - 127 < 1 := by omega
        have hi1 : 127 + (i - 127) = i := by omega
        simp only [bit0, BitVec.getLsbD_extractLsb', hi0, hi1, decide_true, Bool.true_and]
  have hbij :
      (Finset.univ.filter (fun y : BitVec 256 => rootProj y = target)).card =
      ((Finset.univ.filter (fun p : BitVec 127 × BitVec 1 => p.1 = lo0)) ×ˢ
       (Finset.univ.filter (fun q : BitVec 64 × BitVec 64 =>
         BitVec.ofNat 1 (((q.1.toNat % 3 + q.2.toNat % 3) % 3) % 2) = bit0))).card := by
    refine Finset.card_bij (fun y _ => splitWide256 y)
      (fun y hy => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
          hiff, Requests.tritOf, splitWide256] at hy ⊢
        exact hy)
      (fun _ _ _ _ h => splitWide256.injective h)
      (fun z hz => ⟨splitWide256.symm z, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hz ⊢
        have hs := splitWide256.apply_symm_apply z
        have h1 : (splitWide256.symm z).extractLsb' 0 127 = z.1.1 := congrArg (fun u => u.1.1) hs
        have h2 : (splitWide256.symm z).extractLsb' 128 64 = z.2.1 := congrArg (fun u => u.2.1) hs
        have h3 : (splitWide256.symm z).extractLsb' 192 64 = z.2.2 := congrArg (fun u => u.2.2) hs
        rw [hiff]
        simp only [Requests.tritOf, h1, h2, h3]
        exact hz, splitWide256.apply_symm_apply z⟩)
  rw [hbij, Finset.card_product]
  have hlow : (Finset.univ.filter (fun p : BitVec 127 × BitVec 1 => p.1 = lo0)).card = 2 := by
    rw [show Finset.univ.filter (fun p : BitVec 127 × BitVec 1 => p.1 = lo0) =
        ({lo0} : Finset (BitVec 127)) ×ˢ (Finset.univ : Finset (BitVec 1)) by
      ext ⟨a, b⟩; simp [eq_comm]]
    rw [Finset.card_product, Finset.card_singleton, one_mul, Finset.card_univ, card_bv 1]; rfl
  rw [hlow]
  have htrit0 := Digits.card_bv64_pair_trit ⟨0, by decide⟩
  have htrit1 := Digits.card_bv64_pair_trit ⟨1, by decide⟩
  have htrit2 := Digits.card_bv64_pair_trit ⟨2, by decide⟩
  have hbit_le :
      (Finset.univ.filter (fun q : BitVec 64 × BitVec 64 =>
        BitVec.ofNat 1 (((q.1.toNat % 3 + q.2.toNat % 3) % 3) % 2) = bit0)).card ≤
        (2 ^ 128 + 2) / 3 + (2 ^ 128 - 1) / 3 := by
    have hcases : bit0 = 0#1 ∨ bit0 = 1#1 := by
      have hlt : bit0.toNat < 2 := bit0.isLt
      rcases (show bit0.toNat = 0 ∨ bit0.toNat = 1 by omega) with h | h
      · exact Or.inl (BitVec.eq_of_toNat_eq h)
      · exact Or.inr (BitVec.eq_of_toNat_eq h)
    rcases hcases with hbit | hbit
    · rw [hbit]
      have hsub :
          Finset.univ.filter (fun q : BitVec 64 × BitVec 64 =>
            BitVec.ofNat 1 (((q.1.toNat % 3 + q.2.toNat % 3) % 3) % 2) = 0#1) ⊆
          Finset.univ.filter (fun q : BitVec 64 × BitVec 64 =>
            (q.1.toNat % 3 + q.2.toNat % 3) % 3 = 0) ∪
          Finset.univ.filter (fun q : BitVec 64 × BitVec 64 =>
            (q.1.toNat % 3 + q.2.toNat % 3) % 3 = 2) := by
        intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hq ⊢
        have hq' := congrArg BitVec.toNat hq
        simp only [BitVec.toNat_ofNat] at hq'
        omega
      refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
      simp only [↓reduceIte, OfNat.ofNat_ne_zero] at htrit0 htrit2
      rw [htrit0, htrit2]
    · rw [hbit]
      have hsub :
          Finset.univ.filter (fun q : BitVec 64 × BitVec 64 =>
            BitVec.ofNat 1 (((q.1.toNat % 3 + q.2.toNat % 3) % 3) % 2) = 1#1) ⊆
          Finset.univ.filter (fun q : BitVec 64 × BitVec 64 =>
            (q.1.toNat % 3 + q.2.toNat % 3) % 3 = 1) := by
        intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        have hq' := congrArg BitVec.toNat hq
        simp only [BitVec.toNat_ofNat] at hq'
        omega
      refine (Finset.card_le_card hsub).trans ?_
      simp only [one_ne_zero, ↓reduceIte] at htrit1
      rw [htrit1]
      omega
  omega

/-- Target labels for blind verification: narrow 128-bit, Fermat chain `3 * 2^127`, or round-0 root. -/
inductive Label where
  | inl (v : BitVec 128)
  | inr (v : NodeM)
  | root (v : BitVec 128)
  deriving DecidableEq

def Label.Hit (x : Label) (value : BitVec 256) : Prop :=
  match x with
  | .inl v => value.extractLsb' 0 128 = v
  | .inr v => wideProj value = v
  | .root v => rootProj value = v

abbrev Label.Matches (x : Label) (value : BitVec 256) : Prop := x.Hit value

instance (x : Label) (v : BitVec 256) : Decidable (x.Hit v) := by
  cases x <;> unfold Label.Hit <;> infer_instance

def Label.weight : Label → Nat
  | .inl _ => 3 * 2 ^ 128
  | .inr _ => 2 * 2 ^ 128 + 4
  | .root _ => 4 * 2 ^ 128 + 4

noncomputable def Label.hitRisk (x : Label) : ENNReal :=
  (x.weight : ENNReal) * baseUnit

theorem uniform_hit_le (x : Label) :
    Pr[x.Hit | ($ᵗ BitVec 256)] ≤ x.hitRisk := by
  cases x with
  | inl v =>
    rw [Label.hitRisk, Label.weight, ← risk_eq_baseUnit]
    exact (uniform_low_answer v).le
  | inr v =>
    exact uniform_wideProj_le v
  | root v =>
    exact uniform_rootProj_le v

theorem Label.weight_le_root (x : Label) : x.weight ≤ 4 * 2 ^ 128 + 4 := by
  cases x <;> simp only [Label.weight] <;> omega

private theorem pair_risk_le (x₁ x₂ : Label) :
    x₁.hitRisk * x₂.hitRisk ≤ ((6 : Nat) : ENNReal) * baseUnit := by
  have hmul : x₁.hitRisk * x₂.hitRisk =
      ((x₁.weight * x₂.weight : Nat) : ENNReal) * (baseUnit * baseUnit) := by
    simp only [Label.hitRisk, Nat.cast_mul]; ring
  rw [hmul]
  have h1 := x₁.weight_le_root
  have h2 := x₂.weight_le_root
  have hnat : x₁.weight * x₂.weight ≤ 6 * (3 * 2 ^ 256) := by
    have hprod : x₁.weight * x₂.weight ≤ (4 * 2 ^ 128 + 4) * (4 * 2 ^ 128 + 4) :=
      Nat.mul_le_mul h1 h2
    have hconst : (4 * 2 ^ 128 + 4) * (4 * 2 ^ 128 + 4) ≤ 6 * (3 * 2 ^ 256) := by
      have h256 : (2 : Nat) ^ 256 = 2 ^ 128 * 2 ^ 128 := by rw [← pow_add]
      have hge : 16 ≤ (2 : Nat) ^ 128 := by decide
      nlinarith
    exact hprod.trans hconst
  have hcancel : ((3 * 2 ^ 256 : Nat) : ENNReal) * baseUnit = 1 := by
    rw [baseUnit, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat]
    exact ENNReal.mul_inv_cancel
      (mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num)))
      (ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top (by norm_num)))
  calc
    ((x₁.weight * x₂.weight : Nat) : ENNReal) * (baseUnit * baseUnit)
        ≤ ((6 * (3 * 2 ^ 256) : Nat) : ENNReal) * (baseUnit * baseUnit) :=
      mul_le_mul' (by exact_mod_cast hnat) le_rfl
    _ = ((6 : Nat) : ENNReal) * (((3 * 2 ^ 256 : Nat) : ENNReal) * baseUnit) * baseUnit := by
      rw [Nat.cast_mul]; ring
    _ = ((6 : Nat) : ENNReal) * baseUnit := by rw [hcancel, mul_one]

variable (D : Type)
abbrev Table := D → BitVec 256
abbrev Record := D → Option (BitVec 256)
variable {D}

/-- Silent probes of one planted label or two distinct planted labels. -/
inductive Test (D : Type) where
  | single (d : D) (x : Label)
  | pair (d₁ d₂ : D) (distinct : d₁ ≠ d₂) (x₁ x₂ : Label)

def Test.Hit (t : Test D) (st : Record D) (g : Table D) : Prop :=
  match t with
  | .single d x => st d = none ∧ x.Matches (g d)
  | .pair d₁ d₂ _ x₁ x₂ =>
    st d₁ = none ∧ st d₂ = none ∧ x₁.Matches (g d₁) ∧ x₂.Matches (g d₂)

def Test.weight : Test D → Nat
  | .single _ x => x.weight
  | .pair .. => 6

noncomputable def Test.rate (t : Test D) : ENNReal :=
  (t.weight : ENNReal) * baseUnit

theorem Test.weight_rate (t : Test D) : (t.weight : ENNReal) * baseUnit = t.rate := rfl

instance (t : Test D) (st : Record D) (g : Table D) : Decidable (t.Hit st g) := by
  cases t <;> unfold Test.Hit <;> infer_instance

abbrev Interaction (D : Type) := World + ((D →ₒ BitVec 256) + (Test D →ₒ Unit))
variable [Fintype D] [DecidableEq D] [SampleableType (Table D)]

def cost : (Interaction D).Domain → Nat
  | .inl q => hashCost q
  | .inr (.inl _) => 0
  | .inr (.inr t) => t.weight

def observe : (q : World.Domain) → ProbComp (World.Range q)
  | .inl n => query (spec := unifSpec) n
  | .inr _ => ($ᵗ BitVec 256)

def records (table : Table D) : QueryImpl (Interaction D) (StateT (Record D × Bool) ProbComp)
  | .inl q => fun (st, bad) => (fun y => (y, st, bad)) <$> observe q
  | .inr (.inl d) => fun (st, bad) => pure (table d, Function.update st d (some (table d)), bad)
  | .inr (.inr t) => fun (st, bad) => pure ((), st, bad || decide (t.Hit st table))

/-- In a speculative table, the seen entries are fixed; still-hidden
coordinates are atomically resampled without informing the program. -/
def table (seen : D → Option (BitVec 256)) (raw : Table D) : Table D := fun d => (seen d).getD (raw d)

theorem resample {α : Type} (d : D) (k : Table D → ProbComp α) :
    𝒮[do let v ← $ᵗ BitVec 256; let g ← $ᵗ Table D; k (Function.update g d v)] =
      𝒮[($ᵗ Table D) >>= k] := by
  have h := evalSPMF_uniformSample_bind_update (R := BitVec 256) d
  have he := congrArg (fun m => m >>= fun t => 𝒮[k t]) h
  simpa only [evalSPMF_bind, evalSPMF_pure, bind_assoc, pure_bind] using he

omit [Fintype D] [SampleableType (Table D)] in
theorem seen_update (seen : D → Option (BitVec 256)) (g : Table D) (d : D) (v : BitVec 256)
    (fresh : seen d = none) : table seen (Function.update g d v) = table (Function.update seen d (some v)) g := by
  funext e
  by_cases h : e = d
  · subst e; simp [table, fresh]
  · simp [table, Function.update_of_ne h]

omit [Fintype D] [DecidableEq D] in
private theorem discard_table {α : Type} (x : α) :
    𝒮[($ᵗ Table D) >>= fun _ => pure x] = 𝒮[(pure x : ProbComp α)] := by
  apply evalSPMF_ext
  intro y
  rw [probOutput_bind_const, probFailure_eq_zero, tsub_zero, one_mul]

private theorem coordinate_law (d : D) :
    𝒮[(fun g : Table D => g d) <$> ($ᵗ Table D)] = 𝒮[$ᵗ BitVec 256] := by
  rw [map_eq_bind_pure_comp, ← resample d]
  simp only [Function.comp_def, Function.update_self]
  exact (evalSPMF_bind_congr' _ discard_table).trans (by rw [bind_pure])

theorem coordinate_hit (d : D) (x : Label) :
    Pr[fun g : Table D => x.Matches (g d) | ($ᵗ Table D)] ≤ x.hitRisk := by
  change Pr[x.Hit ∘ (fun g : Table D => g d) | ($ᵗ Table D)] ≤ x.hitRisk
  rw [← probEvent_map, probEvent_def, coordinate_law d, ← probEvent_def]
  exact uniform_hit_le x

theorem coordinate_pair_law (d₁ d₂ : D) (hne : d₁ ≠ d₂) :
    𝒮[(fun g : Table D => (g d₁, g d₂)) <$> ($ᵗ Table D)] =
      𝒮[(do let v ← $ᵗ BitVec 256
            let w ← $ᵗ BitVec 256
            pure (v, w))] := by
  rw [map_eq_bind_pure_comp, ← resample d₁]
  simp only [Function.comp_def, Function.update_self, Function.update_of_ne hne.symm]
  apply evalSPMF_bind_congr' _
  intro v
  rw [← resample d₂]
  simp only [Function.update_self]
  exact evalSPMF_bind_congr' _ (fun w => discard_table (v, w))

theorem coordinate_pair (d₁ d₂ : D) (hne : d₁ ≠ d₂) (x₁ x₂ : Label) :
    Pr[fun g : Table D => x₁.Matches (g d₁) ∧ x₂.Matches (g d₂) | ($ᵗ Table D)] ≤
      ((6 : Nat) : ENNReal) * baseUnit := by
  classical
  let event := fun z : BitVec 256 × BitVec 256 => x₁.Hit z.1 ∧ x₂.Hit z.2
  change Pr[event ∘ (fun g : Table D => (g d₁, g d₂)) | ($ᵗ Table D)] ≤ _
  rw [← probEvent_map, probEvent_def, coordinate_pair_law d₁ d₂ hne, ← probEvent_def,
    probEvent_bind_eq_expectedValue]
  have step (v : BitVec 256) :
      Pr[event | (($ᵗ BitVec 256) >>= fun w => pure (v, w))] =
        if x₁.Hit v then Pr[x₂.Hit | ($ᵗ BitVec 256)] else 0 := by
    rw [← show (fun w : BitVec 256 => (v, w)) <$> ($ᵗ BitVec 256) =
        (($ᵗ BitVec 256) >>= fun w => pure (v, w)) by simp only [map_eq_bind_pure_comp, Function.comp_def],
      probEvent_map]
    by_cases h : x₁.Hit v
    · simp only [event, Function.comp_def, h, true_and, if_true]
    · simp [event, h, Function.comp_def]
  calc
    _ = Pr[x₁.Hit | ($ᵗ BitVec 256)] * Pr[x₂.Hit | ($ᵗ BitVec 256)] := by
      simp only [step, expectedValue, probEvent_eq_tsum_ite, ← ENNReal.tsum_mul_right]
      apply tsum_congr
      intro v
      by_cases hv : x₁.Hit v
      · simp only [hv, if_true]
      · simp only [hv, if_false, mul_zero, zero_mul]
    _ ≤ x₁.hitRisk * x₂.hitRisk := mul_le_mul' (uniform_hit_le x₁) (uniform_hit_le x₂)
    _ ≤ ((6 : Nat) : ENNReal) * baseUnit := pair_risk_le x₁ x₂

theorem Test.charge (t : Test D) (st : Record D) :
    Pr[fun g : Table D => t.Hit st (table st g) | ($ᵗ Table D)] ≤ t.rate := by
  cases t with
  | single d x =>
    cases hd : st d with
    | none =>
      simpa only [Test.Hit, Test.rate, Test.weight, Label.hitRisk, hd, table, Option.getD_none,
        true_and] using coordinate_hit d x
    | some v => simp [Test.Hit, Test.rate, hd]
  | pair d₁ d₂ hne x₁ x₂ =>
    cases h₁ : st d₁ <;> cases h₂ : st d₂
    · simpa only [Test.Hit, Test.rate, Test.weight, h₁, h₂, table, Option.getD_none,
        true_and] using coordinate_pair d₁ d₂ hne x₁ x₂
    · simp [Test.Hit, Test.rate, h₁, h₂]
    · simp [Test.Hit, Test.rate, h₁, h₂]
    · simp [Test.Hit, Test.rate, h₁, h₂]

/-- Output projection width for an addressed site. -/
inductive Width where
  | narrow
  | wide
  | root
  deriving DecidableEq

/-- A target can be an undisclosed label (at narrow/wide/root width) or a fixed 128-bit value. -/
abbrev Target (D : Type) := (D × Width) ⊕ BitVec 128

def resolveTarget {D : Type} (g : Table D) : Target D → Label
  | .inl (d, .narrow) => .inl ((g d).extractLsb' 0 128)
  | .inl (d, .wide) => .inr (wideProj (g d))
  | .inl (d, .root) => .root (rootProj (g d))
  | .inr v => .inl v

def Target.weight : Target D → Nat
  | .inl (_, .narrow) => 3 * 2 ^ 128
  | .inl (_, .wide) => 2 * 2 ^ 128 + 4
  | .inl (_, .root) => 4 * 2 ^ 128 + 4
  | .inr _ => 3 * 2 ^ 128

omit [Fintype D] [DecidableEq D] [SampleableType (Table D)] in
theorem Target.weight_rate (g : Table D) (t : Target D) :
    (t.weight : ENNReal) * baseUnit = (resolveTarget g t).hitRisk := by
  rcases t with ⟨d, w⟩ | x
  · cases w <;> rfl
  · rfl

abbrev Blind (D : Type) := Interaction D + ((Query × Target D) →ₒ BitVec 256)

/-- At a fresh residual public query, test the random answer against the site's
planted label at the target width. The observer receives the full answer. -/
def monitor (g : Table D) : QueryImpl (Blind D) (StateT (Record D × Bool) ProbComp)
  | .inl q => records g q
  | .inr (_, d) => fun (st, bad) => (fun y : BitVec 256 => (y, st, bad || decide ((resolveTarget g d).Hit y))) <$> ($ᵗ BitVec 256)

/-- Sum the probe weights along the execution that produces the returned value. -/
def billed {α : Type} (g : Table D) (p : OracleComp (Blind D) α) : ProbComp (α × Nat) :=
  OracleComp.construct (fun a => pure (a, 0)) (fun q _ tail =>
    match q with
    | .inl (.inl q) => observe q >>= tail
    | .inl (.inr (.inl d)) => tail (g d)
    | .inl (.inr (.inr t)) => (fun z => (z.1, z.2 + t.weight)) <$> tail ()
    | .inr (_, t) => do
        let y ← $ᵗ BitVec 256
        (fun z => (z.1, z.2 + t.weight)) <$> tail y) p

/-- The answers visible to the program when the binding observer is erased. -/
def answer (g : Table D) : QueryImpl (Blind D) ProbComp
  | .inl (.inl q) => observe q
  | .inl (.inr (.inl d)) => pure (g d)
  | .inl (.inr (.inr _)) => pure ()
  | .inr _ => $ᵗ BitVec 256

omit [Fintype D] [SampleableType (Table D)] in
private theorem monitor_answer (g : Table D) (q : (Blind D).Domain) (s : Record D × Bool) :
    Prod.fst <$> (monitor g q).run s = answer g q := by
  rcases s with ⟨seen, flag⟩
  rcases q with ((w | (d | p)) | ⟨q, target⟩)
  · cases w <;> simp [monitor, records, StateT.run, answer]
  · simp [monitor, records, StateT.run, answer]
  · simp [monitor, records, StateT.run, answer]
  · simp [monitor, StateT.run, answer]

omit [Fintype D] [SampleableType (Table D)] in
theorem monitor_projection {α : Type} (g : Table D) (p : OracleComp (Blind D) α)
    (s : Record D × Bool) :
    Prod.fst <$> (simulateQ (monitor g) p).run s = simulateQ (answer g) p := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure x => simp
  | query_bind q k ih =>
    rw [run_simulateQ_query_bind, map_bind, simulateQ_bind, simulateQ_spec_query]
    simp only [ih]
    have step := congrArg (fun p : ProbComp ((Blind D).Range q) =>
      p >>= fun x => simulateQ (answer g) (k x)) (monitor_answer g q s)
    rw [bind_map_left] at step
    exact step

omit [Fintype D] [DecidableEq D] [SampleableType (Table D)] in
theorem answer_support {α : Type} (g : Table D) (p : OracleComp (Blind D) α) :
    support (simulateQ (answer g) p) ⊆ support p := by
  intro z hz
  induction p using OracleComp.inductionOn with
  | pure x => simpa only [simulateQ_pure, mem_support_pure_iff] using hz
  | query_bind q k ih =>
    rw [simulateQ_bind, simulateQ_spec_query, mem_support_bind_iff] at hz
    rw [mem_support_bind_iff]
    obtain ⟨x, _, tail⟩ := hz
    exact ⟨x, by simp, ih x tail⟩

omit [Fintype D] [DecidableEq D] [SampleableType (Table D)] in
theorem billed_projection {α : Type} (g : Table D) (p : OracleComp (Blind D) α) :
    Prod.fst <$> billed g p = simulateQ (answer g) p := by
  induction p using OracleComp.inductionOn with
  | pure x => simp [billed, construct_pure]
  | query_bind q k ih =>
    rw [simulateQ_bind, simulateQ_spec_query]
    rcases q with ((w | (d | p)) | ⟨r, t⟩)
    · change Prod.fst <$> (observe w >>= fun u => billed g (k u)) = _
      simp only [answer, map_bind, ih]
      rfl
    · change Prod.fst <$> billed g (k (g d)) = _
      simpa only [answer, pure_bind] using ih (g d)
    · change Prod.fst <$> ((fun z : α × Nat => (z.1, z.2 + p.weight)) <$> billed g (k ())) = _
      simp only [answer, pure_bind, Functor.map_map]
      exact ih ()
    · change Prod.fst <$> (($ᵗ BitVec 256) >>= fun u =>
        (fun z : α × Nat => (z.1, z.2 + t.weight)) <$> billed g (k u)) = _
      simp only [answer, map_bind, Functor.map_map]
      exact bind_congr fun u => ih u

omit [Fintype D] [DecidableEq D] [SampleableType (Table D)] in
theorem billed_bind {α β : Type} (g : Table D) (p : OracleComp (Blind D) α)
    (k : α → OracleComp (Blind D) β) :
    billed g (p >>= k) = billed g p >>= fun a =>
      (fun z : β × Nat => (z.1, z.2 + a.2)) <$> billed g (k a.1) := by
  have next {γ : Type} (q' : (Blind D).Domain) (f' : (Blind D).Range q' → OracleComp (Blind D) γ) :
      billed g ((liftM ((Blind D).query q') : OracleComp (Blind D) _) >>= f') =
        match q', f' with
        | .inl (.inl w), f' => observe w >>= fun u => billed g (f' u)
        | .inl (.inr (.inl d)), f' => billed g (f' (g d))
        | .inl (.inr (.inr t)), f' => (fun z => (z.1, z.2 + t.weight)) <$> billed g (f' ())
        | .inr (_, t), f' => ($ᵗ BitVec 256) >>= fun u => (fun z => (z.1, z.2 + t.weight)) <$> billed g (f' u) := by
    rcases q' with ((w | (d | p)) | ⟨r, t⟩) <;> rfl
  induction p using OracleComp.inductionOn with
  | pure x =>
    simp only [pure_bind]
    change billed g (k x) = (pure (x, 0) : ProbComp _) >>= _
    simp only [pure_bind, Nat.add_zero]
    exact (id_map _).symm
  | query_bind q f ih =>
    rw [bind_assoc]
    rw [next, next]
    rcases q with ((w | (d | p)) | ⟨r, t⟩)
    · simp only [bind_assoc, ih]
    · exact ih (g d)
    · simp only [ih, map_bind, bind_map_left, Functor.map_map, Nat.add_assoc]
    · simp only [ih, bind_assoc, map_bind, bind_map_left, Functor.map_map, Nat.add_assoc]

noncomputable def invoice {α : Type} (out : α × Nat) : ENNReal := (out.2 : ENNReal) * baseUnit

theorem invoice_add {α : Type} (out : α × Nat) (weight : Nat) :
    invoice (out.1, out.2 + weight) = (weight : ENNReal) * baseUnit + invoice out := by
  simp only [invoice, Nat.cast_add, add_mul, add_comm]

omit [Fintype D] [DecidableEq D] [SampleableType (Table D)] in
theorem billed_pure {α : Type} (g : Table D) (x : α) :
    billed g (pure x) = pure (x, 0) := rfl

omit [Fintype D] [DecidableEq D] [SampleableType (Table D)] in
theorem billed_map {α β : Type} (g : Table D) (p : OracleComp (Blind D) α) (f : α → β) :
    billed g (f <$> p) = (fun z => (f z.1, z.2)) <$> billed g p := by
  simp only [map_eq_pure_bind, billed_bind, billed_pure, pure_bind, Nat.zero_add]

private theorem expectedValue_congr {α : Type} {p q : ProbComp α}
    (law : ∀ x, Pr[= x | p] = Pr[= x | q]) (f : α → ENNReal) :
    expectedValue p f = expectedValue q f := by
  simp only [expectedValue, law]

private theorem expectedValue_bind {α β : Type} (p : ProbComp α) (q : α → ProbComp β)
    (f : β → ENNReal) :
    expectedValue (p >>= q) f = expectedValue p (fun x => expectedValue (q x) f) := by
  simp only [expectedValue, probOutput_bind_eq_tsum, ← ENNReal.tsum_mul_left,
    ← ENNReal.tsum_mul_right, mul_assoc]
  exact ENNReal.tsum_comm

private theorem expectedValue_pure {α : Type} (x : α) (f : α → ENNReal) :
    expectedValue (pure x : ProbComp α) f = f x := by
  letI : DecidableEq α := Classical.decEq α
  simp [expectedValue, probOutput_pure, eq_comm]

private theorem expectedValue_map {α β : Type} (p : ProbComp α) (f : α → β)
    (g : β → ENNReal) :
    expectedValue (f <$> p) g = expectedValue p (fun x => g (f x)) := by
  simp only [map_eq_pure_bind, expectedValue_bind, expectedValue_pure]

private theorem expectedValue_add {α : Type} (p : ProbComp α) (f g : α → ENNReal) :
    expectedValue p (fun x => f x + g x) = expectedValue p f + expectedValue p g := by
  simp only [expectedValue, mul_add, ENNReal.tsum_add]

private theorem expectedValue_const {α : Type} {p : ProbComp α} (c : ENNReal) :
    expectedValue p (fun _ => c) = c := by
  have total : (∑' x : α, Pr[= x | p]) = 1 := by simp
  rw [expectedValue, ENNReal.tsum_mul_right, total, one_mul]

private theorem same_mean {α : Type} {p q : ProbComp α} (e : 𝒮[p] = 𝒮[q]) (f : α → ENNReal) :
    expectedValue p f = expectedValue q f := expectedValue_congr (evalSPMF_ext_iff.mp e) f

private theorem fresh_step {α : Type} (target : Label) (k : BitVec 256 → Bool → ProbComp α) (ev : α → Prop) :
    Pr[ev | (($ᵗ BitVec 256) >>= fun y => k y (decide (target.Hit y)))] ≤
      target.hitRisk + Pr[ev | (($ᵗ BitVec 256) >>= fun y => k y false)] := by
  classical
  refine le_trans ?_ (add_le_add (uniform_hit_le target) le_rfl)
  rw [probEvent_bind_eq_tsum, probEvent_bind_eq_tsum, probEvent_eq_tsum_ite, ← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro y
  by_cases hit : target.Hit y
  · simp only [hit, if_true, decide_true]
    exact (mul_le_of_le_one_right zero_le probEvent_le_one).trans le_self_add
  · simp only [hit, if_false, decide_false, zero_add]; exact le_rfl

/-- Bound the probability of any successful hidden guess by the expected number
of hidden-input probes and fresh public output tests on this blind run. -/
theorem charged {α : Type} (p : OracleComp (Blind D) α) (st : Record D) :
    Pr[fun z => z.2.2 = true | (($ᵗ Table D) >>= fun g => (simulateQ (monitor (table st g)) p).run (st, false))] ≤
      expectedValue (($ᵗ Table D) >>= fun g => billed (table st g) p) invoice := by
  classical
  induction p using OracleComp.inductionOn generalizing st with
  | pure a =>
    change _ ≤ expectedValue (($ᵗ Table D) >>= fun _ => pure (a, 0)) invoice
    simp
  | query_bind q k ih =>
    simp only [simulateQ_query_bind, StateT.run_bind]
    cases q with
    | inl op =>
      cases op with
      | inl q =>
        change Pr[(fun z : α × Record D × Bool => z.2.2 = true) | (($ᵗ Table D) >>= fun g =>
          ((fun y => (y, st, false)) <$> observe q) >>= fun s => (simulateQ (monitor (table st g)) (k s.1)).run s.2)] ≤
          expectedValue (($ᵗ Table D) >>= fun g => observe q >>= fun y => billed (table st g) (k y)) invoice
        simp only [bind_map_left]
        rw [probEvent_bind_bind_swap, probEvent_bind_eq_expectedValue,
          same_mean (evalSPMF_bind_bind_swap _ _ _) invoice, expectedValue_bind]
        exact expectedValue_mono _ fun y => ih y st
      | inr q =>
        cases q with
        | inl d =>
          change Pr[(fun z : α × Record D × Bool => z.2.2 = true) | (($ᵗ Table D) >>= fun g =>
            pure (table st g d, Function.update st d (some (table st g d)), false) >>=
              fun s => (simulateQ (monitor (table st g)) (k s.1)).run s.2)] ≤
            expectedValue (($ᵗ Table D) >>= fun g => billed (table st g) (k (table st g d))) invoice
          simp only [pure_bind]
          cases hd : st d with
          | some v =>
            have hv (g : Table D) : table st g d = v := by simp [table, hd]
            have hu : Function.update st d (some v) = st := by funext e; by_cases he : e = d <;> simp [he, hd, Function.update_of_ne]
            simp only [hv, hu]
            exact ih v st
          | none =>
            let K := fun g : Table D => (simulateQ (monitor (table st g)) (k (table st g d))).run
              (Function.update st d (some (table st g d)), false)
            let L := fun g : Table D => billed (table st g) (k (table st g d))
            change Pr[(fun z => z.2.2 = true) | (($ᵗ Table D) >>= K)] ≤ expectedValue (($ᵗ Table D) >>= L) invoice
            rw [probEvent_def, ← resample d K, ← probEvent_def, ← same_mean (resample d L) invoice,
              probEvent_bind_eq_expectedValue, expectedValue_bind]
            apply expectedValue_mono
            intro v
            have hv (g : Table D) : table st (Function.update g d v) d = v := by simp [table, hd]
            simp only [K, L, hv, seen_update _ _ _ _ hd]
            exact ih v (Function.update st d (some v))
        | inr probe =>
          let miss (g : Table D) := (simulateQ (monitor (table st g)) (k ())).run (st, false)
          change Pr[(fun z : α × Record D × Bool => z.2.2 = true) | (($ᵗ Table D) >>= fun g =>
            pure ((), st, false || decide (probe.Hit st (table st g))) >>=
              fun s => (simulateQ (monitor (table st g)) (k s.1)).run s.2)] ≤
            expectedValue (($ᵗ Table D) >>= fun g => (fun z : α × Nat => (z.1, z.2 + probe.weight)) <$> billed (table st g) (k ())) invoice
          simp only [pure_bind, Bool.false_or]
          rw [← map_bind, expectedValue_map]
          simp only [invoice_add, Test.weight_rate, expectedValue_add, expectedValue_const]
          calc
            _ ≤ Pr[fun g : Table D => probe.Hit st (table st g) | ($ᵗ Table D)] +
                Pr[(fun z => z.2.2 = true) | (($ᵗ Table D) >>= miss)] := by
              rw [probEvent_bind_eq_tsum, probEvent_bind_eq_tsum, probEvent_eq_tsum_ite, ← ENNReal.tsum_add]
              apply ENNReal.tsum_le_tsum
              intro g
              by_cases hit : probe.Hit st (table st g)
              · simp only [hit, if_true, decide_true]
                exact (mul_le_of_le_one_right zero_le probEvent_le_one).trans le_self_add
              · simp only [hit, if_false, decide_false, zero_add, miss]
                exact le_rfl
            _ ≤ _ := add_le_add (Test.charge probe st) (ih () st)
    | inr test =>
      obtain ⟨request, d⟩ := test
      let rest (g : Table D) (y : BitVec 256) (b : Bool) := (simulateQ (monitor (table st g)) (k y)).run (st, b)
      let rate := (d.weight : ENNReal) * baseUnit
      let ev := fun z : α × Record D × Bool => z.2.2 = true
      change Pr[ev | (($ᵗ Table D) >>= fun g =>
        ((fun y : BitVec 256 => (y, st, false || decide ((resolveTarget (table st g) d).Hit y))) <$> ($ᵗ BitVec 256)) >>=
          fun s => (simulateQ (monitor (table st g)) (k s.1)).run s.2)] ≤
        expectedValue (($ᵗ Table D) >>= fun g => ($ᵗ BitVec 256) >>= fun y =>
          (fun z : α × Nat => (z.1, z.2 + d.weight)) <$> billed (table st g) (k y)) invoice
      simp only [bind_map_left, Bool.false_or]
      rw [probEvent_bind_eq_expectedValue, same_mean (evalSPMF_bind_bind_swap _ _ _) invoice, expectedValue_bind]
      calc
        _ ≤ expectedValue ($ᵗ Table D) (fun g => rate + Pr[ev | (($ᵗ BitVec 256) >>= fun y => rest g y false)]) := by
          apply expectedValue_mono
          intro g
          rw [show rate = (resolveTarget (table st g) d).hitRisk from d.weight_rate _]
          exact fresh_step (resolveTarget (table st g) d) (rest g) ev
        _ = rate + expectedValue ($ᵗ BitVec 256) (fun y => Pr[ev | (($ᵗ Table D) >>= fun g => rest g y false)]) := by
          rw [expectedValue_add, expectedValue_const, ← probEvent_bind_eq_expectedValue,
            probEvent_bind_bind_swap, probEvent_bind_eq_expectedValue]
        _ ≤ rate + expectedValue ($ᵗ BitVec 256) (fun y => expectedValue (($ᵗ Table D) >>= fun g => billed (table st g) (k y)) invoice) :=
          add_le_add le_rfl (expectedValue_mono _ (fun y => ih y st))
        _ = _ := by
          conv_rhs => arg 2; ext y; rw [← map_bind, expectedValue_map]; simp only [invoice_add, expectedValue_add, expectedValue_const]
          rw [expectedValue_add, expectedValue_const]

theorem from_empty {α : Type} (p : OracleComp (Blind D) α) :
    Pr[fun z => z.2.2 = true | (($ᵗ Table D) >>= fun g => (simulateQ (monitor g) p).run (fun _ => none, false))] ≤
      expectedValue (($ᵗ Table D) >>= fun g => billed g p) invoice := charged p (fun _ => none)

def probe {D : Type} (t : Test D) : OracleComp (Blind D) Unit :=
  (Blind D).query (.inl (.inr (.inr t)))

def labelTest {D : Type} (d : D) (x : Label) : Test D := .single d x

def guess {D : Type} (d : D) (value : Label) : OracleComp (Blind D) Unit :=
  probe (labelTest d value)

theorem labelTest_hit {D : Type} (d : D) (x : Label) (st : Record D) (g : Table D) :
    (labelTest d x).Hit st g ↔ (st d).isNone = true ∧ x.Matches (g d) := by
  cases hs : st d <;> simp [labelTest, Test.Hit, hs]

def test {D : Type} (q : Query) (target : Target D) : OracleComp (Blind D) (BitVec 256) :=
  (Blind D).query (.inr (q, target))

/-- Use a fixed residual hash for reasoning about agreement before a flag is set. -/
def fixedMonitor {D : Type} [DecidableEq D] (g : Table D) (residual : Hash) :
    QueryImpl (Blind D) (StateT (Record D × Bool) ProbComp)
  | .inl (.inl (.inr q)) => fun st => pure (residual q, st)
  | .inl q => records g q
  | .inr (q, target) => fun (st, bad) =>
    let y := residual q
    pure (y, st, bad || decide ((resolveTarget g target).Hit y))

end ShrincsGolfCandidate.V3.BlindCore
