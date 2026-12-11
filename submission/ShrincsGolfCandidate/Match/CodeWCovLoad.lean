import ShrincsGolfCandidate.Match.NumSec
import ShrincsGolfCandidate.Match.CodeWLaw
import ShrincsGolfCandidate.Match.CodeWHalf
import ShrincsGolfCandidate.Match.SkelCodec
/-! # Load weights at the numbers of `NumSec.lean` (2,760), weighted middle code. Copy of `CovLoad.lean` (`CodeWCovLoad.lean`)

Positions and digests are those of the scheme (`SkelCodec.lean`), no longer the copy in `CodeWKey.lean`. -/
set_option exponentiation.threshold 100000000
set_option maxRecDepth 100000

namespace ShrincsGolfCandidate.KeyW
export ShrincsGolfCandidate.S2795 (LIFETIME EARLY_CAP)
export ShrincsGolfCandidate.CodeW (Choice roundL roundN owner)
export ShrincsGolfCandidate.S2769 (htN htDeep htHeight htBitOffset HMSG_MULT shallow leafIdx HTPos htPosEquiv htTree lw lwTot pickLeaf
  pickLeaf_lt wgt Z_POS GoodDigest GoodDigest.pos GoodDigest.ch GoodDigest.owner HTPos.leafAt HTPos.nat HTPos.sh HTPos.uLog HTPos.U HTPos.slot
  HTPos.lf0 HTPos.lf1 HTPos.lf2 HTPos.lf3 HTPos.mk HTPos.mk.injEq GoodDigest.mk GoodDigest.mk.injEq)
/-- Leaves, deep leaves and shallow leaves of layers 1 and 3. -/
abbrev n1 : Nat := htN 1
abbrev n3 : Nat := htN 3
abbrev d1 : Nat := htDeep 1
abbrev d3 : Nat := htDeep 3
abbrev s1 : Nat := n1 - d1
abbrev s3 : Nat := n3 - d3
/-- The scheme has the numbers of `NumSec.lean`. -/
theorem key_nums : ∀ l < 4, htN l = Match2769.N l ∧ htDeep l = Match2769.deep l := by decide
end ShrincsGolfCandidate.KeyW

namespace ShrincsGolfCandidate.KeyW.Sheet

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist ShrincsGolfCandidate.CodeW
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail
open scoped BigOperators ENNReal

export Match2769 (Z1 Z3 Z npos acc c q B Zm Zw Y ex1 ex2 ex_ok pe wy sh far last muLo muHi off D kap path shift Bs price half)
export ShrincsGolfCandidate.CodeW.Sheet (own slot LD s3 sm at2 Mt Mf fr fire cdv expsum)
-- Path and pair tables of the joint split (`CodeWSheetSplit.lean`, `PWK.table_split_all`).
export ShrincsGolfCandidate.CodeW.SheetSplit (Pu Hc Lc)

/-- `NumSec.lean` reads the weighted tables with the reader of `S2795.Sheet`; both readers and tables are the same. -/
theorem tab_eq : ShrincsGolfCandidate.S2795.Sheet.at2 = at2 ∧ ShrincsGolfCandidate.S2795.Sheet.own = own ∧ Match2769.Mt = Mt ∧ Match2769.Mf = Mf ∧
    Match2769.Pu = Pu ∧ Match2769.Hc = Hc ∧ Match2769.Lc = Lc := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
/-- Sheet and scheme agree. -/
theorem sheet_params : Z = Z_POS ∧ LD = LIFETIME + EARLY_CAP := by decide +kernel
theorem sheet_acc : acc = (Z_POS * (2 ^ 52 * 255 ^ 15) * HMSG_MULT : Nat) / 2 ^ 256 := by decide +kernel

end ShrincsGolfCandidate.KeyW.Sheet

namespace ShrincsGolfCandidate.KeyW.Security

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist ShrincsGolfCandidate.CodeW
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail
open scoped BigOperators ENNReal

export ShrincsGolfCandidate.CodeW.Security (ofQ Salt TableFacts ofQ_nat ofQ_mono ofQ_pow ofQ_mul ofQ_add twoTier_avg ofQ_pow_inv thE)

end ShrincsGolfCandidate.KeyW.Security

namespace ShrincsGolfCandidate.KeyW.Cen

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist ShrincsGolfCandidate.CodeW
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail
open ShrincsGolfCandidate.KeyW.Security
open scoped BigOperators ENNReal

export ShrincsGolfCandidate.CodeW.Cen (peak expsum_le binom_le cdv_le lst_ofFn lst sum_layer qtop qmul qone mC_ofQ qzero qsum qnat mL_ofQ qmono qadd acc_le mB_nonneg s3_eq mB get_ofFn avg_mono class_split mean_le gam pay hiB sm_eq gam_one qpow covR_nonneg covR_far covR covR_nil covR_le cross_le sum_le_one ndL cross_nonneg covT cross covR_zero sqD ndL_nil ndL_nonneg qle covT_sq fr_nums ld covDir_fr sqD_nonneg covT_nonneg)
export ShrincsGolfCandidate.CodeW.Cen (mC mL mC_mono mC_add mC_mul mC_mul' mC_const mL_mono at1 at1_cons Law ev_const ev_mul ev_sum oth oth2 oth_eq oth2_comm max_le_centred_real ev_max_le_shift ev_max_le_centred_ofReal opened_mono coveredD_mono not_coveredD_empty coveredD_congr covDir_nonneg covDir_le_one covDir_mono covDir_empty Wds pathEquiv covDir_eq card_path pathCov_nonneg sq_mean split_path choice_lt tri two owner_succ owner_tri owner_two F5 five five_inj fiveEquiv share opn opn_card mem_opn ful mem_ful ful_card use use_card levels owner_lt covered_use covDir_le)
export Match2769 (wy mt dg m2X)

/-- `ex` bounds the exponential. -/
theorem ex_le {k y : Nat} (hk : k < 3) (hy : y < 3) (hY : 0 < Sheet.Y y) :
    Real.exp (-(((Sheet.LD - 128 : Nat) : ℝ) * ((Sheet.slot k : ℝ) / Sheet.Y y))) ≤ (Sheet.ex2 k y : ℝ) / 2 ^ 160 := by
  obtain ⟨h1, h2⟩ := Sheet.ex_ok k hk y hy
  revert h1 h2
  generalize Sheet.ex1 k y = x1
  generalize Sheet.ex2 k y = x2
  generalize Sheet.slot k = s
  generalize Sheet.Y y = Y at *
  generalize Sheet.LD - 128 = m
  intro h1 h2
  have hY' : (0 : ℝ) < Y := by exact_mod_cast hY
  have a : (x1 : ℝ) / 2 ^ 80 ≤ (m : ℝ) * ((s : ℝ) / Y) := by
    have : (x1 : ℝ) * Y ≤ m * s * 2 ^ 80 := by exact_mod_cast h1
    rw [div_le_iff₀ (by positivity), ← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ hY']; exact this
  have b : (2 : ℝ) ^ 160 * (Nat.factorial 89 * 2 ^ (80 * 89) : Nat) ≤ x2 * Sheet.expsum x1 := by
    have := (Nat.cast_le (α := ℝ)).mpr h2
    rwa [Nat.cast_mul, Nat.cast_mul x2, Nat.cast_pow, Nat.cast_ofNat] at this
  have c := expsum_le x1
  have hF : (0 : ℝ) < (Nat.factorial 89 * 2 ^ (80 * 89) : Nat) := by
    rw [Nat.cast_pos]; exact Nat.mul_pos (Nat.factorial_pos _) (Nat.pow_pos (by decide))
  generalize ((Nat.factorial 89 * 2 ^ (80 * 89) : Nat) : ℝ) = F at *
  have d : (2 : ℝ) ^ 160 ≤ x2 * Real.exp ((x1 : ℝ) / 2 ^ 80) := by
    have := b.trans (mul_le_mul_of_nonneg_left c (Nat.cast_nonneg x2))
    rw [mul_left_comm, mul_comm F] at this
    exact le_of_mul_le_mul_right this hF
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by
    have : (0 : ℝ) < x2 := by
      rcases Nat.eq_zero_or_pos x2 with h | h
      · rw [h] at d; norm_num at d
      · exact_mod_cast h
    positivity), inv_div]
  rw [div_le_iff₀ (by
      rcases Nat.eq_zero_or_pos x2 with h | h
      · rw [h] at d; norm_num at d
      · exact_mod_cast h), mul_comm]
  exact d.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr a) (Nat.cast_nonneg _))

/-- One end of the interval, in the units of `pe`. -/
theorem pe_le {k y j : Nat} (hk : k < 3) (hy : y < 3) (hY : 0 < Sheet.Y y) :
    (Sheet.LD : ℝ) ^ j / (j.factorial : ℝ) * (((Sheet.slot k : ℝ) / Sheet.Y y) ^ j *
      Real.exp (-(((Sheet.LD - 128 : Nat) : ℝ) * ((Sheet.slot k : ℝ) / Sheet.Y y)))) ≤ (Sheet.pe y k j : ℝ) / 2 ^ 120 := by
  have h := ex_le hk hy hY
  have hc := cdv_le (a := (Sheet.LD * Sheet.slot k) ^ j * Sheet.ex2 k y) (b := Nat.factorial j * Sheet.Y y ^ j * 2 ^ 40)
    (by positivity)
  unfold Sheet.pe
  generalize Sheet.cdv ((Sheet.LD * Sheet.slot k) ^ j * Sheet.ex2 k y) (Nat.factorial j * Sheet.Y y ^ j * 2 ^ 40) = R at *
  generalize Real.exp _ = E at *
  generalize Sheet.ex2 k y = x at *
  generalize Sheet.slot k = s at *
  generalize Sheet.LD = n at *
  generalize Sheet.Y y = Y at *
  have hY' : (0 : ℝ) < Y := by exact_mod_cast hY
  have hf : (0 : ℝ) < j.factorial := by positivity
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ hc
  push_cast
  calc (n : ℝ) ^ j / j.factorial * ((s / Y) ^ j * E) * 2 ^ 120 ≤ (n : ℝ) ^ j / j.factorial * ((s / Y) ^ j * (x / 2 ^ 160)) * 2 ^ 120 := by gcongr
    _ = _ := by rw [div_pow, mul_pow]; field_simp; ring

theorem Y_facts : ∀ y < 3, 0 < Sheet.Y y ∧ Sheet.Y y ≤ Sheet.Z ∧ 36 < Sheet.Y y := fun y hy =>
  have h := (Match2769.ends 0 (by decide)).2.2 y hy
  ⟨by have := h.1; omega, h.2.1, h.1⟩
theorem slot_facts : ∀ k < 3, 0 < Sheet.slot k ∧ Sheet.slot k ≤ 36 := by decide

/-- Loss of `peak_slack` in the weak tier. -/
def slk (y : Nat) : ℚ := if y = 2 then 501 / 500 else 1
theorem slk_one (y : Nat) : 1 ≤ slk y := by unfold slk; split_ifs <;> norm_num

/-- **Peak of the load**: in place of `ends'` of the 2,790 proof, which is false for the weak tier. -/
theorem peak_all {k y j V : Nat} (hk : k < 3) (hy : y < 3) (h1 : Sheet.Y y ≤ V) (h2 : V ≤ Sheet.Z) :
    ((Sheet.slot k : ℝ) / V) ^ j * Real.exp (-(((Sheet.LD - 128 : Nat) : ℝ) * ((Sheet.slot k : ℝ) / V))) ≤ (slk y : ℝ) *
      max (((Sheet.slot k : ℝ) / Sheet.Z) ^ j * Real.exp (-(((Sheet.LD - 128 : Nat) : ℝ) * ((Sheet.slot k : ℝ) / Sheet.Z))))
        (((Sheet.slot k : ℝ) / Sheet.Y y) ^ j * Real.exp (-(((Sheet.LD - 128 : Nat) : ℝ) * ((Sheet.slot k : ℝ) / Sheet.Y y)))) := by
  have hY := (Y_facts y hy).1
  have hZ := hY.trans_le (Y_facts y hy).2.1
  have hs := (slot_facts k hk).1
  have he := Match2769.ends_weak k hk y hy
  have hst : y < 2 → _ := (Match2769.ends k hk).2.1 y
  have h1s : (1 : ℝ) ≤ (slk y : ℝ) := by exact_mod_cast slk_one y
  have h2s : y = 2 → (slk y : ℝ) = 501 / 500 := fun h => by unfold slk; rw [if_pos h]; norm_num
  generalize (slk y : ℝ) = f at *
  generalize Sheet.slot k = s at *
  generalize Sheet.Y y = Y at *
  generalize Sheet.Z = Z at *
  generalize Sheet.LD - 128 = m at *
  have hZ' : (0 : ℝ) < Z := by exact_mod_cast hZ
  have hY' : (0 : ℝ) < Y := by exact_mod_cast hY
  have hV : (0 : ℝ) < V := by exact_mod_cast hY.trans_le h1
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have a1 : (s : ℝ) / Z ≤ s / V := div_le_div_of_nonneg_left hs0.le hV (by exact_mod_cast h2)
  have a2 : (s : ℝ) / V ≤ s / Y := div_le_div_of_nonneg_left hs0.le hY' (by exact_mod_cast h1)
  have out : ((j : ℝ) ≤ m * (s / Z) ∨ (m : ℝ) * (s / Y) ≤ j) → _ := fun h =>
    (peak (m := (m : ℝ)) j (Nat.cast_nonneg _) (by positivity) a1 a2 h).trans (le_mul_of_one_le_left (by positivity) h1s)
  rcases Nat.lt_or_ge (m * s / Z) j with h | h
  · by_cases hc : m * s ≤ j * Y
    · exact out (.inr (by rw [← mul_div_assoc, div_le_iff₀ hY']; exact_mod_cast hc))
    · have hn : ¬ m * s ≤ (m * s / Z + 1) * Y := fun h' => hc (h'.trans (Nat.mul_le_mul_right _ h))
      obtain ⟨b1, b2⟩ := he.resolve_right hn
      have hj : j = m * s / Z + 1 := by
        by_contra hne
        exact hc (b1.trans (Nat.mul_le_mul_right _ (by omega)))
      have y2 : y = 2 := by
        by_contra hne
        exact hn (hst (by omega))
      rw [h2s y2]
      have l1 : (m : ℝ) * (s / Z) ≤ j := by
        rw [← mul_div_assoc, div_le_iff₀ hZ', hj]
        exact_mod_cast ((Nat.div_lt_iff_lt_mul hZ).mp (Nat.lt_succ_self (m * s / Z))).le
      refine (Match2769.peak_slack (m := (m : ℝ)) j (by positivity) a1 a2 l1 ?_).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
      rw [← hj] at b2
      have b3 : ((((Z : ℚ) / Y - 1) * ((j : ℚ) - (m * s : Nat) / (Z : ℚ)) : ℚ) : ℝ) ≤ ((1 / 501 : ℚ) : ℝ) := by exact_mod_cast b2
      push_cast at b3
      have e1 : (s : ℝ) / Y / (s / Z) = Z / Y := by field_simp
      rw [e1, ← mul_div_assoc]; exact b3
  · exact out (.inl (by rw [← mul_div_assoc, le_div_iff₀ hZ']; exact_mod_cast (Nat.mul_le_mul_right _ h).trans (Nat.div_mul_le_self _ _)))

/-- Binomial mass against bounds `A`, `B` at the two ends. -/
theorem load_gen {k y j V : Nat} (hk : k < 3) (hy : y < 3) (hj : j ≤ 128) (h1 : Sheet.Y y ≤ V) (h2 : V ≤ Sheet.Z) {A B : ℝ}
    (p0 : (Sheet.LD : ℝ) ^ j / (j.factorial : ℝ) * (((Sheet.slot k : ℝ) / Sheet.Z) ^ j *
      Real.exp (-(((Sheet.LD - 128 : Nat) : ℝ) * ((Sheet.slot k : ℝ) / Sheet.Z)))) ≤ A)
    (p1 : (Sheet.LD : ℝ) ^ j / (j.factorial : ℝ) * (((Sheet.slot k : ℝ) / Sheet.Y y) ^ j *
      Real.exp (-(((Sheet.LD - 128 : Nat) : ℝ) * ((Sheet.slot k : ℝ) / Sheet.Y y)))) ≤ B) :
    (Sheet.LD.choose j : ℝ) * ((Sheet.slot k : ℝ) / V) ^ j * (1 - (Sheet.slot k : ℝ) / V) ^ (Sheet.LD - j) ≤ (slk y : ℝ) * max A B := by
  obtain ⟨hY, -, h36⟩ := Y_facts y hy
  have hV : (0 : ℝ) < V := by exact_mod_cast hY.trans_le h1
  have hp1 : (Sheet.slot k : ℝ) / V ≤ 1 := by
    rw [div_le_one hV]; exact_mod_cast (slot_facts k hk).2.trans (h36.le.trans h1)
  have h1s : (0 : ℝ) ≤ (slk y : ℝ) := by exact_mod_cast zero_le_one.trans (slk_one y)
  refine (binom_le (by positivity) hp1 hj (by decide +kernel)).trans ((mul_le_mul_of_nonneg_left (peak_all hk hy h1 h2) (by positivity)).trans ?_)
  rw [mul_left_comm, mul_max_of_nonneg _ _ (by positivity)]
  exact mul_le_mul_of_nonneg_left (max_le_max p0 p1) h1s

/-- **Load weight** in real numbers. -/
theorem load_le {k y j V : Nat} (hk : k < 3) (hy : y < 3) (hj : j ≤ 128) (h1 : Sheet.Y y ≤ V) (h2 : V ≤ Sheet.Z) :
    (Sheet.LD.choose j : ℝ) * ((Sheet.slot k : ℝ) / V) ^ j * (1 - (Sheet.slot k : ℝ) / V) ^ (Sheet.LD - j) ≤ (Sheet.wy y k j : ℝ) / 2 ^ 120 := by
  have p0 := pe_le (j := j) hk (by decide : 0 < 3) (Y_facts 0 (by decide)).1
  have p1 := pe_le (j := j) hk hy (Y_facts y hy).1
  refine (load_gen hk hy hj h1 h2 p0 p1).trans ?_
  rw [max_div_div_right (by positivity), ← mul_div_assoc, ← Nat.cast_max]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  unfold slk Sheet.wy
  split_ifs with h
  · subst h
    refine le_trans (le_of_eq ?_) (cdv_le (by decide : 0 < 500))
    push_cast; ring
  · rw [Rat.cast_one, one_mul]

/-- **Load weight** for `Law.le_loads`. -/
theorem load_enn {k y j V : Nat} (hk : k < 3) (hy : y < 3) (hj : j ≤ 128) (h1 : Sheet.Y y ≤ V) (h2 : V ≤ Sheet.Z) {r o : ℝ≥0∞}
    (hr' : r = ENNReal.ofReal ((Sheet.slot k : ℝ) / V) ∨ r = 0) (hro : r + o = 1) (h0 : 0 < j) :
    (Sheet.LD.choose j : ℝ≥0∞) * r ^ j * o ^ (Sheet.LD - j) ≤
      ENNReal.ofReal ((Sheet.wy y k j : ℝ) / 2 ^ 120) := by
  rcases hr' with h | h
  · have hp : (Sheet.slot k : ℝ) / V ≤ 1 := by
      have a : ENNReal.ofReal ((Sheet.slot k : ℝ) / V) ≤ ENNReal.ofReal 1 := by rw [← h, ENNReal.ofReal_one, ← hro]; exact le_self_add
      exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp a
    have h3 : (0 : ℝ) ≤ (Sheet.slot k : ℝ) / V := by positivity
    have ho : o = ENNReal.ofReal (1 - (Sheet.slot k : ℝ) / V) := by
      have : r + o = r + ENNReal.ofReal (1 - (Sheet.slot k : ℝ) / V) := by
        rw [hro, h, ← ENNReal.ofReal_add h3 (by linarith), add_sub_cancel, ENNReal.ofReal_one]
      exact (ENNReal.add_right_inj (by rw [h]; exact ENNReal.ofReal_ne_top)).mp this
    rw [h, ho, ← ENNReal.ofReal_pow h3, ← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (load_le hk hy hj h1 h2)
  · rw [h, zero_pow (by omega), mul_zero, zero_mul]; exact zero_le

end ShrincsGolfCandidate.KeyW.Cen
