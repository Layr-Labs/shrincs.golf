-- Modified from Yukon 51500e80 for the memory-limited Lean build.
import ShrincsGolfCandidate.Match.CodeWCovFire

-- Check the large numeric proofs one at a time to bound peak memory.
set_option Elab.async false

/-! Coverage at a window's own tape length. This is the cap-dependent part of
CodeWCovLoad, Game, Value, Second and Fire, shared by all nine rows. The
position law, joint centering lemma and universal load tables are unchanged.
Data and Checks are supplied locally, never as global instances. -/

set_option maxRecDepth 100000
set_option exponentiation.threshold 100000000

namespace Match92
open Match2769
open ShrincsGolfCandidate.S2795.Sheet (slot expsum cdv sm s3 fr at2 own)

class Data where
  cap : Nat
  exps : List (Nat × Nat)
  crossNum : Nat
  secondNum : Nat
  fireNum : Nat

variable [d : Data]

def NW := d.cap
def LD := ShrincsGolfCandidate.S2795.LIFETIME + NW
def fire : ℚ := d.fireNum / 10^6 / 2^127
def ex1 (k y : Nat) : Nat := (d.exps.getD (3*k+y) (0,0)).1
def ex2 (k y : Nat) : Nat := (d.exps.getD (3*k+y) (0,0)).2
def pe (y k j : Nat) : Nat := cdv ((LD*slot k)^j * ex2 k y) (Nat.factorial j * Y y^j * 2^40)
/-- `Sheet.pw`, and for the weak tier `CenSplit.wy` with the factor of `peak_slack`. -/
def wy (y k j : Nat) : Nat := if y = 2 then cdv (501 * max (pe 0 k j) (pe 2 k j)) 500 else max (pe 0 k j) (pe y k j)
def last (y : Nat) : ℚ := (LD*36 : Nat)^129 / ((Nat.factorial 129 * Y y^129 : Nat) : ℚ)
def muLo : ℚ := s3 fun k => sh 1 k * (sm 28 fun i => wy 1 k (i+1) * at2 Mt k (i+1) : Nat) / 2^320
def muHi : ℚ := s3 (fun k => sh 1 k * ((sm 36 fun i => wy 1 k (i+29) * at2 Mt k (i+29)) + far (wy 1) (fun _ => 1) k : Nat) / 2^320) + last 1
def off : ℚ := s3 fun k => sh 1 k * (slot k/Zm) * (sm 28 fun i => wy 1 k (i+1) * at2 Pu k (i+1) : Nat) / 2^440 / (own k * 2^44)
def path : ℚ := s3 fun k => sh 1 k * (sm 28 fun i => wy 1 k (i+1) * (at2 Hc k (i+1) * 2^33 + kap k * at2 Lc k (i+1)) : Nat) / 2^293
def heavyM : ℚ := s3 fun k => sh 1 k * (sm 28 fun i => wy 1 k (i+1) * at2 Hc k (i+1) : Nat) / 2^260
def shift : ℚ := acc*(muLo - heavyM) - c + D
def Bs : ℚ := c + (acc^2*(off + muLo^2/10^6) + shift^2)/(4*D) + acc*path + acc*muHi
def wE (y k j : Nat) : ℚ := (((LD*slot k)^j * ex2 k y : Nat) : ℚ) / ((Nat.factorial j * Y y^j * 2^160 : Nat) : ℚ)
def wF (k j : Nat) : ℚ := 501/500 * max (wE 0 k j) (wE 2 k j)
def fireK (k : Nat) : ℚ := (List.range 128).foldl (fun s i => s + wF k (i+1) * gB k (i+1)) 0
def xK (k : Nat) : ℚ := (List.range 128).foldl (fun s i => s + wF k (i+1) * xB k (i+1)) 0
def xM : ℚ := d.crossNum/2^176
def mt (y : Nat) : ℚ := s3 fun k => sh y k * ((((sm 64 fun i => wy y k (i+1) * at2 Mt k (i+1) * 1) + far (wy y) (fun _ => 1) k : Nat) : ℚ)/2^320)
def dg (y : Nat) : ℚ := s3 fun k => sh y k * (slot k/Y y * ((((sm 64 fun i => wy y k (i+1) * at2 Mt k (i+1) * fr (i+1)) + far (wy y) fr k : Nat) : ℚ)/2^365))
def m2X (y : Nat) (x : ℚ) : ℚ := (1 + 1/10^6) * (mt y + fire/acc)^2 + 2*last y + (dg y + x)
def m2C : ℚ := d.secondNum/100/2^168

class Checks : Prop where
  ex_ok : ∀ k < 3, ∀ y < 3, ex1 k y * Y y ≤ (LD-128)*slot k*2^80 ∧ 2^160 * (Nat.factorial 89 * 2^(80*89)) ≤ ex2 k y * expsum (ex1 k y)
  ends : ∀ k < 3, LD*slot k/Z = LD*slot k/Zm ∧ (∀ y < 2, (LD-128)*slot k ≤ ((LD-128)*slot k/Z + 1) * Y y) ∧ ∀ y < 3, 36 < Y y ∧ Y y ≤ Z ∧
    (1 + 1/10^9 : ℚ) * (36/Y y) ≤ 1/10^9
  ends_weak : ∀ k < 3, ∀ y < 3, (LD-128)*slot k ≤ ((LD-128)*slot k/Z + 2) * Y y ∧
    ((Z : ℚ)/Y y - 1) * ((((LD-128)*slot k/Z + 1 : Nat) : ℚ) - ((LD-128)*slot k : Nat)/(Z : ℚ)) ≤ 1/501 ∨ (LD-128)*slot k ≤ ((LD-128)*slot k/Z + 1) * Y y
  joint_main : heavyM ≤ muLo ∧ 2*shift + acc*heavyM ≤ 4*D
  fire_num : acc * ((s3 fun k => sh 2 k * fireK k) + last 2) ≤ fire
  x_num : (s3 fun k => sh 2 k * (slot k/Y 2 * xK k)) ≤ xM
  m2C_nums : m2X 1 xM ≤ m2C ∧ m2X 2 xM ≤ 5*m2C
  weak_num : c + acc*(mt 2 + last 2 + fire/acc) ≤ 3*c
  mu_lt : acc * muLo < c
  shift_nonneg : 0 ≤ shift

end Match92

namespace ShrincsGolfCandidate.Win92
variable [d : Match92.Data] [chk : Match92.Checks]

export KeyW (LIFETIME Choice roundL roundN owner htN htDeep htHeight htBitOffset HMSG_MULT
  shallow leafIdx HTPos htPosEquiv htTree lw lwTot pickLeaf pickLeaf_lt wgt Z_POS GoodDigest
  n1 n3 d1 d3 s1 s3)

namespace Sheet
export KeyW.Sheet (Z1 Z3 Z npos acc c q B Zm Zw Y sh far D kap price own slot s3 sm at2 Mt Mf fr
  cdv expsum Pu Hc Lc tab_eq sheet_acc)
export Match92 (ex1 ex2 pe wy last muLo muHi off path shift Bs LD fire)
end Sheet

namespace Security
export KeyW.Security (ofQ Salt TableFacts ofQ_nat ofQ_mono ofQ_pow ofQ_mul ofQ_add twoTier_avg ofQ_pow_inv thE)
end Security

namespace Cen
open ShrincsGolfCandidate.KeyW.Security (histAt covL covDL HalfBad RootBad histAt_mono covL_mono IsKey cE leafOf alive pLeaf FailLaw halfCost)

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist ShrincsGolfCandidate.CodeW
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail
open ShrincsGolfCandidate.Win92.Security
open scoped BigOperators ENNReal

export ShrincsGolfCandidate.CodeW.Cen (peak expsum_le binom_le cdv_le lst_ofFn lst sum_layer qtop qmul qone mC_ofQ qzero qsum qnat mL_ofQ qmono qadd acc_le mB_nonneg s3_eq mB get_ofFn avg_mono class_split mean_le gam pay hiB sm_eq gam_one qpow covR_nonneg covR_far covR covR_nil covR_le cross_le sum_le_one ndL cross_nonneg covT cross covR_zero sqD ndL_nil ndL_nonneg qle covT_sq fr_nums ld covDir_fr sqD_nonneg covT_nonneg)
export ShrincsGolfCandidate.CodeW.Cen (mC mL mC_mono mC_add mC_mul mC_mul' mC_const mL_mono at1 at1_cons Law ev_const ev_mul ev_sum oth oth2 oth_eq oth2_comm max_le_centred_real ev_max_le_shift ev_max_le_centred_ofReal opened_mono coveredD_mono not_coveredD_empty coveredD_congr covDir_nonneg covDir_le_one covDir_mono covDir_empty Wds pathEquiv covDir_eq card_path pathCov_nonneg sq_mean split_path choice_lt tri two owner_succ owner_tri owner_two F5 five five_inj fiveEquiv share opn opn_card mem_opn ful mem_ful ful_card use use_card levels owner_lt covered_use covDir_le)
export Match92 (wy mt dg m2X)

/-- `ex` bounds the exponential. -/
theorem ex_le {k y : Nat} (hk : k < 3) (hy : y < 3) (hY : 0 < Sheet.Y y) :
    Real.exp (-(((Sheet.LD - 128 : Nat) : ℝ) * ((Sheet.slot k : ℝ) / Sheet.Y y))) ≤ (Sheet.ex2 k y : ℝ) / 2 ^ 160 := by
  obtain ⟨h1, h2⟩ := chk.ex_ok k hk y hy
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

export KeyW.Cen (Y_facts slot_facts slk slk_one chs histAt_eq rr gdEquiv rr_sum law sh_lt
  own_sh slot_sh card_class rr_le sum_class wgt_le rr_cases sh_nonneg nd cov_le Ycov_le
  far_eq gam_oth ev_max_le_joint top s3_nonneg Zw_le nd_eq)
/-- **Peak of the load**: in place of `ends'` of the 2,790 proof, which is false for the weak tier. -/
theorem peak_all {k y j V : Nat} (hk : k < 3) (hy : y < 3) (h1 : Sheet.Y y ≤ V) (h2 : V ≤ Sheet.Z) :
    ((Sheet.slot k : ℝ) / V) ^ j * Real.exp (-(((Sheet.LD - 128 : Nat) : ℝ) * ((Sheet.slot k : ℝ) / V))) ≤ (slk y : ℝ) *
      max (((Sheet.slot k : ℝ) / Sheet.Z) ^ j * Real.exp (-(((Sheet.LD - 128 : Nat) : ℝ) * ((Sheet.slot k : ℝ) / Sheet.Z))))
        (((Sheet.slot k : ℝ) / Sheet.Y y) ^ j * Real.exp (-(((Sheet.LD - 128 : Nat) : ℝ) * ((Sheet.slot k : ℝ) / Sheet.Y y)))) := by
  have hY := (Y_facts y hy).1
  have hZ := hY.trans_le (Y_facts y hy).2.1
  have hs := (slot_facts k hk).1
  have he := chk.ends_weak k hk y hy
  have hst : y < 2 → _ := (chk.ends k hk).2.1 y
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
  refine (binom_le (by positivity) hp1 hj (Nat.le_trans (by decide : 128 ≤ LIFETIME) (Nat.le_add_right _ _))).trans ((mul_le_mul_of_nonneg_left (peak_all hk hy h1 h2) (by positivity)).trans ?_)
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

end Cen
namespace Security
open ShrincsGolfCandidate.KeyW.Security (histAt covL covDL HalfBad RootBad histAt_mono covL_mono IsKey cE leafOf alive pLeaf FailLaw halfCost)

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist ShrincsGolfCandidate.CodeW
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail
open scoped BigOperators ENNReal

/-- Signed digests, with the allowance for early ones. -/
noncomputable def tape (P : Prm Salt GoodDigest) : ProbComp (List GoodDigest) := sampleList P.dist (LIFETIME + Match92.NW)

/-- What the digest game needs at weight `M`: value `B` per query and second moment `m₂` of the coverage. -/
def WFacts (M : Nat) (B m₂ : ℝ≥0∞) : Prop :=
  ∀ (S : Finset HTPos) (P : Prm Salt GoodDigest), IsKey S P → M ≤ wgt S →
    MaxFormHyp P covL LIFETIME Match92.NW cE B ∧ Cov2Hyp P covL LIFETIME Match92.NW m₂

/-- **Firewall**: coverage that is not direct, down to the weight of the weak tier. -/
def FireFact : Prop := ∀ (S : Finset HTPos) (P : Prm Salt GoodDigest), IsKey S P → Sheet.Zw ≤ wgt S →
  ofQ Sheet.acc * expectedValue (tape P) (fun t => Pr[fun g => covL t g ∧ ¬ covDL t g | P.dist]) ≤ ofQ Sheet.fire

end Security
namespace Cen
open ShrincsGolfCandidate.KeyW.Security (histAt covL covDL HalfBad RootBad histAt_mono covL_mono IsKey cE leafOf alive pLeaf FailLaw halfCost)

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist ShrincsGolfCandidate.CodeW
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail
open ShrincsGolfCandidate.Win92.Security
open scoped BigOperators ENNReal
variable {S : Finset HTPos} {P : Prm Salt GoodDigest} {y : Nat}
/-- **Mean at one position**, from means `B` per load. -/
theorem ev_loads (hP : IsKey S P) (hy : y < 3) (hS : Sheet.Y y ≤ wgt S) (p : HTPos) (h : List Choice → ℚ) (h0 : ∀ l, 0 ≤ h l) (hn : h [] = 0)
    {K : Nat} (hK : K ≤ 128) (hz : ∀ l, K < l.length → h l = 0) (B : Nat → ℚ)
    (hB : ∀ i < K, umean (Fin (i + 1) → Choice) (fun H => h (List.ofFn H)) ≤ B (i + 1)) :
    expectedValue (tape P) (fun t => ofQ (h (chs p t))) ≤ ofQ (∑ i ∈ Finset.range K, (wy y p.sh (i + 1) : ℚ) / 2 ^ 120 * B (i + 1)) := by
  have L := law hP ((Y_facts y hy).1.trans_le hS)
  have hb0 : ∀ i < K, 0 ≤ B (i + 1) := fun i hi => (umean_nonneg fun H => h0 _).trans (hB i hi)
  have hr := L.add_oth p
  refine (L.le_loads p Sheet.LD K (fun l => ofQ (h l)) (by rw [hn, qzero]) (fun l hl => by rw [hz l hl, qzero])
    (fun j => ofQ ((wy y p.sh j : ℚ) / 2 ^ 120)) fun i hi => ?_).trans ?_
  · refine (load_enn (sh_lt p) hy (by omega) hS (wgt_le S) (rr_cases S p) hr (Nat.succ_pos i)).trans (le_of_eq ?_)
    unfold ofQ; congr 1; push_cast; rfl
  · rw [qsum _ _ fun i hi => mul_nonneg (by positivity) (hb0 i (Finset.mem_range.mp hi))]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [mL_ofQ _ _ h0, ← qmul (by positivity)]
    exact qmono (mul_le_mul_of_nonneg_left (hB i (Finset.mem_range.mp hi)) (by positivity))

omit chk in
/-- Loads above 128. -/
theorem ev_last (hP : IsKey S P) (hy : y < 3) (hS : Sheet.Y y ≤ wgt S) (p : HTPos) :
    expectedValue (tape P) (fun t => if 129 ≤ (chs p t).length then (1 : ℝ≥0∞) else 0) ≤ ofQ (Sheet.last y) := by
  have L := law hP ((Y_facts y hy).1.trans_le hS)
  refine (L.ge_load p Sheet.LD 129).trans ?_
  have hY : (0 : ℚ) < Sheet.Y y := by exact_mod_cast (Y_facts y hy).1
  have h36 : Sheet.slot p.sh ≤ 36 := (by decide : ∀ k < 3, Sheet.slot k ≤ 36) _ (sh_lt p)
  have hc : ((Sheet.LD.choose 129 : Nat) : ℚ) ≤ (Sheet.LD : ℚ) ^ 129 / (Nat.factorial 129 : Nat) := Nat.choose_le_pow_div 129 Sheet.LD
  have hr : rr S p ≤ ofQ (36 / Sheet.Y y) := (rr_le hy hS p).trans (qmono (div_le_div_of_nonneg_right (by exact_mod_cast h36) hY.le))
  have hp : ∀ (n : Nat) (a : ℚ), 0 ≤ a → ofQ (a ^ n) = ofQ a ^ n := fun n a ha => by
    unfold ofQ; rw [Rat.cast_pow, ENNReal.ofReal_pow (by exact_mod_cast ha)]
  calc _ ≤ ofQ ((Sheet.LD : ℚ) ^ 129 / (Nat.factorial 129 : Nat)) * ofQ (36 / Sheet.Y y) ^ 129 :=
        mul_le_mul' ((qnat _).symm.le.trans (qmono hc)) (pow_le_pow_left' hr _)
    _ = ofQ (Sheet.last y) := by
        rw [← hp _ _ (by positivity), ← qmul (by positivity)]
        unfold Sheet.last
        generalize Sheet.LD = n
        generalize Nat.factorial 129 = f
        generalize Sheet.Y y = Y
        generalize 129 = e
        congr 1
        rw [div_pow, div_mul_div_comm]; push_cast; rw [mul_pow]

omit chk in
/-- **First moment** over all positions. -/
theorem ev_all (hy : y < 3) (hS : Sheet.Y y ≤ wgt S) (f : HTPos → List GoodDigest → ℝ≥0∞) (X : Nat → ℚ) (hX : ∀ k < 3, 0 ≤ X k)
    (h : ∀ p, expectedValue (tape P) (f p) ≤ ofQ (X p.sh)) :
    expectedValue (tape P) (fun t => ∑ p, rr S p * f p t) ≤ ofQ (Sheet.s3 fun k => Sheet.sh y k * X k) := by
  rw [ev_sum]; simp only [ev_mul]
  refine (Finset.sum_le_sum fun p _ => mul_le_mul' le_rfl (h p)).trans ((sum_class hy hS fun k => ofQ (X k)).trans (le_of_eq ?_))
  rw [← s3_eq, qsum _ _ fun k hk => mul_nonneg (sh_nonneg y k) (hX k (Finset.mem_range.mp hk))]
  exact Finset.sum_congr rfl fun k _ => (qmul (sh_nonneg y k) _).symm

omit chk in
/-- **Diagonal** of the second moment over all positions. -/
theorem ev_diag (hy : y < 3) (hS : Sheet.Y y ≤ wgt S) (f : HTPos → List GoodDigest → ℝ≥0∞) (X : Nat → ℚ) (hX : ∀ k < 3, 0 ≤ X k)
    (h : ∀ p, expectedValue (tape P) (f p) ≤ ofQ (X p.sh)) :
    ∑ p, rr S p ^ 2 * expectedValue (tape P) (f p) ≤ ofQ (Sheet.s3 fun k => Sheet.sh y k * (Sheet.slot k / Sheet.Y y * X k)) := by
  have e : ∀ p, rr S p ^ 2 * expectedValue (tape P) (f p) ≤ rr S p * ofQ (Sheet.slot p.sh / Sheet.Y y * X p.sh) := fun p => by
    rw [sq, mul_assoc, qmul (by positivity)]
    exact mul_le_mul' le_rfl (mul_le_mul' (rr_le hy hS p) (h p))
  refine (Finset.sum_le_sum fun p _ => e p).trans ((sum_class hy hS fun k => ofQ (Sheet.slot k / Sheet.Y y * X k)).trans (le_of_eq ?_))
  rw [← s3_eq, qsum _ _ fun k hk => mul_nonneg (sh_nonneg y k) (mul_nonneg (by positivity) (hX k (Finset.mem_range.mp hk)))]
  exact Finset.sum_congr rfl fun k _ => (qmul (sh_nonneg y k) _).symm

/-- Table sum over loads 1 to 28. -/
def lo (y : Nat) (T : List (List Nat)) (k : Nat) : Nat := Sheet.sm 28 fun i => wy y k (i + 1) * Sheet.at2 T k (i + 1)

omit chk in
theorem lo_eq (y k : Nat) (T : List (List Nat)) (c : ℚ) :
    ∑ i ∈ Finset.range 28, (wy y k (i + 1) : ℚ) / 2 ^ 120 * (Sheet.at2 T k (i + 1) * c) = lo y T k / 2 ^ 120 * c := by
  unfold lo; rw [sm_eq, Nat.cast_sum, Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.cast_mul]; ring

omit chk in
theorem hi_eq (y k : Nat) : (∑ i ∈ Finset.range 128, (wy y k (i + 1) : ℚ) / 2 ^ 120 * hiB k (i + 1) : ℚ) =
    (((Sheet.sm 36 fun i => wy y k (i + 29) * Sheet.at2 Sheet.Mt k (i + 29)) + Sheet.far (wy y) (fun _ => 1) k : Nat) : ℚ) / 2 ^ 320 := by
  have e := far_eq (wy y) k (fun _ => 1) 28 (by decide) (fun i => (wy y k i : ℚ) / 2 ^ 120 * hiB k i * 2 ^ 320)
    (fun i h1 h2 => by simp only [hiB, mB]; rw [if_neg (by omega), if_pos (by omega)]; push_cast; ring)
    (fun i h => by simp only [hiB, mB]; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; push_cast; ring)
    (fun i h => by simp only [hiB, mB]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]; push_cast; ring)
    (fun i h => by simp only [hiB, mB]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; push_cast; ring)
  have z : ∑ i ∈ Finset.range 28, (wy y k (i + 1) : ℚ) / 2 ^ 120 * hiB k (i + 1) * 2 ^ 320 = 0 :=
    Finset.sum_eq_zero fun i hi => by
      have := Finset.mem_range.mp hi
      unfold hiB; rw [if_pos (by omega), mul_zero, zero_mul]
  rw [z, zero_add, ← Finset.sum_mul] at e
  rw [eq_div_iff (by positivity), e]
  simp only [mul_one]

theorem value_nums : 0 < Sheet.acc ∧ 0 ≤ Sheet.c ∧ Sheet.acc * Sheet.muLo < Sheet.c ∧ 0 ≤ Sheet.shift ∧ 0 < Sheet.D ∧ 0 ≤ Sheet.fire ∧
    (1 + 1 / 10 ^ 9 : ℚ) ^ (2 * 28) ≤ 1 + 1 / 10 ^ 6 ∧ (1 + 1 / 10 ^ 9 : ℚ) ^ (2 * 128) ≤ 1 + 1 / 10 ^ 6 ∧
    ∀ y < 3, (1 + 1 / 10 ^ 9 : ℚ) * (36 / Sheet.Y y) ≤ 1 / 10 ^ 9 := by
  obtain ⟨ha, hc, _, _, hD, _, h1, h2, h3⟩ := KeyW.Cen.value_nums
  exact ⟨ha, hc, chk.mu_lt, chk.shift_nonneg, hD, by unfold Sheet.fire; positivity, h1, h2, h3⟩
def muLo' : ℚ := Sheet.s3 fun k => Sheet.sh 1 k * (lo 1 Sheet.Mt k / 2 ^ 120 * (1 / 2 ^ 200))
def varD : ℚ := Sheet.s3 fun k => Sheet.sh 1 k * (Sheet.slot k / Sheet.Y 1 *
  ((lo 1 Sheet.Lc k / 2 ^ 285 + lo 1 Sheet.Pu k / 2 ^ 440) / (Sheet.own k * 2 ^ 44 : Nat)))
def heavy : ℚ := Sheet.s3 fun k => Sheet.sh 1 k * (lo 1 Sheet.Hc k / 2 ^ 260)

omit chk in
theorem muLo_eq : muLo' = Sheet.muLo := by
  unfold muLo' Sheet.muLo
  congr 1; funext k
  change _ = Sheet.sh 1 k * (lo 1 Sheet.Mt k : ℚ) / 2 ^ 320
  ring

omit chk in
theorem heavy_eq : heavy = Match92.heavyM := by
  unfold heavy Match92.heavyM
  congr 1; funext k
  change _ = Sheet.sh 1 k * (lo 1 Sheet.Hc k : ℚ) / 2 ^ 260
  ring

theorem value_le : Sheet.c + (Sheet.acc ^ 2 * (varD + Sheet.muLo ^ 2 / 10 ^ 6) + Sheet.shift ^ 2) / (4 * (Sheet.c - Sheet.acc * (Sheet.muLo - heavy) + Sheet.shift)) +
    Sheet.acc * heavy + Sheet.acc * (Sheet.muHi + Sheet.fire / Sheet.acc) ≤ Sheet.Bs + Sheet.fire := by
  obtain ⟨ha, -, -, -, hD, -⟩ := value_nums
  have e1 : Sheet.c - Sheet.acc * (Sheet.muLo - heavy) + Sheet.shift = Sheet.D := by unfold Sheet.shift; rw [heavy_eq]; ring
  have e2 : Sheet.off = Sheet.s3 fun k => Sheet.sh 1 k * (Sheet.slot k / Sheet.Y 1 / (Sheet.own k * 2 ^ 44 : Nat)) * lo 1 Sheet.Pu k / 2 ^ 440 := by
    unfold Sheet.off
    congr 1; funext k
    change Sheet.sh 1 k * (Sheet.slot k / Sheet.Y 1) * (lo 1 Sheet.Pu k : ℚ) / 2 ^ 440 / (Sheet.own k * 2 ^ 44) = _
    push_cast; ring
  have e3 : Sheet.path = Sheet.s3 fun k => Sheet.sh 1 k * (lo 1 Sheet.Hc k * 2 ^ 33 + Sheet.kap k * lo 1 Sheet.Lc k) / 2 ^ 293 := by
    unfold Sheet.path
    congr 1; funext k
    congr 2
    obtain ⟨t1, -, -, -, -, t4, t5⟩ := Sheet.tab_eq
    unfold lo; rw [t1, t4, t5, sm_eq, sm_eq, sm_eq]; push_cast
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ((wy 1 k (i + 1) : Nat) : ℚ) * _ = _
    ring
  have hp : ∀ k < 3, _ := fun k hk => pay Sheet.acc Sheet.D (Sheet.sh 1 k) (Sheet.slot k / Sheet.Y 1 / (Sheet.own k * 2 ^ 44 : Nat)) (Sheet.kap k)
    (lo 1 Sheet.Lc k) (lo 1 Sheet.Hc k) (lo 1 Sheet.Pu k) ha.le hD (sh_nonneg 1 k) (Nat.cast_nonneg _) (by
      refine le_trans (le_of_eq ?_) (Sheet.price k hk)
      change _ = Sheet.acc * (Sheet.slot k / Sheet.Y 1) / (Sheet.own k * 2 ^ 44)
      push_cast; ring)
  have e4 : varD = Sheet.s3 fun k => Sheet.sh 1 k * (Sheet.slot k / Sheet.Y 1 / (Sheet.own k * 2 ^ 44 : Nat) *
      (lo 1 Sheet.Lc k / 2 ^ 285 + lo 1 Sheet.Pu k / 2 ^ 440)) := by
    unfold varD; congr 1; funext k; ring
  have key : Sheet.acc ^ 2 * varD / (4 * Sheet.D) + Sheet.acc * heavy ≤ Sheet.acc ^ 2 * Sheet.off / (4 * Sheet.D) + Sheet.acc * Sheet.path := by
    rw [e4, e2, e3]
    unfold heavy Sheet.s3
    have a0 := hp 0 (by decide)
    have a1 := hp 1 (by decide)
    have a2 := hp 2 (by decide)
    simp only [mul_add, add_div] at a0 a1 a2 ⊢
    linarith
  rw [e1]
  have e5 : Sheet.acc * (Sheet.fire / Sheet.acc) = Sheet.fire := mul_div_cancel₀ _ ha.ne'
  unfold Sheet.Bs
  rw [mul_add Sheet.acc Sheet.muHi, e5]
  generalize Sheet.off = o at *
  generalize Sheet.path = w at *
  generalize Sheet.muHi = hh at *
  generalize Sheet.muLo = mm at *
  generalize Sheet.shift = ss at *
  generalize varD = vv at *
  generalize heavy = hv at *
  generalize Sheet.acc = a at *
  generalize Sheet.D = D at *
  have x1 : (a ^ 2 * (vv + mm ^ 2 / 10 ^ 6) + ss ^ 2) / (4 * D) = a ^ 2 * vv / (4 * D) + (a ^ 2 * (mm ^ 2 / 10 ^ 6) + ss ^ 2) / (4 * D) := by ring
  have x2 : (a ^ 2 * (o + mm ^ 2 / 10 ^ 6) + ss ^ 2) / (4 * D) = a ^ 2 * o / (4 * D) + (a ^ 2 * (mm ^ 2 / 10 ^ 6) + ss ^ 2) / (4 * D) := by ring
  rw [x1, x2]; linarith

omit chk in
theorem last_nonneg (y : Nat) : 0 ≤ Sheet.last y := by unfold Sheet.last; positivity

omit chk in
theorem ev_top (hP : IsKey S P) (hy : y < 3) (hS : Sheet.Y y ≤ wgt S) : expectedValue (tape P) (top S) ≤ ofQ (Sheet.last y) := by
  unfold top
  rw [ev_sum]; simp only [ev_mul]
  refine (Finset.sum_le_sum fun p _ => mul_le_mul' le_rfl (ev_last hP hy hS p)).trans (le_of_eq ?_)
  rw [← Finset.sum_mul, rr_sum ((Y_facts y hy).1.trans_le hS), one_mul]

/-- Loads 29 to 128, over all positions. -/
theorem ev_hi (hT : TableFacts) (hP : IsKey S P) (hy : y < 3) (hS : Sheet.Y y ≤ wgt S) :
    expectedValue (tape P) (fun t => ∑ p, rr S p * ofQ (covR 28 p.sh (chs p t))) ≤ ofQ (Sheet.s3 fun k => Sheet.sh y k *
      ((((Sheet.sm 36 fun i => wy y k (i + 29) * Sheet.at2 Sheet.Mt k (i + 29)) + Sheet.far (wy y) (fun _ => 1) k : Nat) : ℚ) / 2 ^ 320)) := by
  refine ev_all hy hS _ _ (fun k _ => by positivity) fun p => ?_
  rw [← hi_eq]
  refine ev_loads hP hy hS p _ (covR_nonneg 28 _) (covR_nil _ _) le_rfl (covR_far 28 _) (hiB p.sh) fun i hi => ?_
  unfold hiB
  split_ifs with h
  · refine le_of_eq ((umean_congr fun H => ?_).trans (umean_const _ 0))
    unfold covR; rw [List.length_ofFn, if_neg (by omega)]
  · exact (umean_mono fun H => covR_le _ _ _).trans (mean_le hT (sh_lt p) hi)

theorem fire_div (hF : FireFact) (hP : IsKey S P) (hS : Sheet.Zw ≤ wgt S) : expectedValue (tape P) (nd P) ≤ ofQ (Sheet.fire / Sheet.acc) := by
  have ha := value_nums.1
  have h := hF S P hP hS
  have e : ofQ Sheet.fire = ofQ Sheet.acc * ofQ (Sheet.fire / Sheet.acc) := by rw [← qmul ha.le, mul_div_cancel₀ _ ha.ne']
  rw [e] at h
  have h0 : ofQ Sheet.acc ≠ 0 := by unfold ofQ; exact (ENNReal.ofReal_pos.mpr (by exact_mod_cast ha)).ne'
  exact (ENNReal.mul_le_mul_iff_right h0 (qtop _)).mp h

/-- **`strong_value`.** -/
theorem strong_value_proof (hT : TableFacts) (hF : FireFact) (S : Finset HTPos) (P : Prm Salt GoodDigest) (hP : IsKey S P) (hM : Sheet.Zm ≤ wgt S) :
    MaxFormHyp P covL LIFETIME Match92.NW cE (ofQ (Sheet.Bs + Sheet.fire)) := by
  have hy : 1 < 3 := by decide
  have hS : Sheet.Y 1 ≤ wgt S := hM
  have hW : 0 < wgt S := (Y_facts 1 hy).1.trans_le hS
  have L := law hP hW
  obtain ⟨ha, hc, hac, hs, hD, hf, hg, -⟩ := value_nums
  choose! LT HV h0 hsp hz hm using fun k (hk : k < 3) => class_split hT hk
  have hzero : ∀ k < 3, LT k [] = 0 ∧ HV k [] = 0 := fun k hk => by
    have h1 := hsp k hk [] (by simp)
    rw [show lst [] = ∅ by ext c; simp, covDir_empty] at h1
    have h2 := h0 k hk []
    constructor <;> linarith [h2.1, h2.2]
  have hle : ∀ k < 3, ∀ l, LT k l ≤ covDir (Sheet.own k) (lst l) := fun k hk l => by
    rcases Nat.lt_or_ge 28 l.length with h | h
    · rw [(hz k hk l h).1]; exact covDir_nonneg _ _
    · rw [hsp k hk l h]; linarith [(h0 k hk l).2]
  -- mean of the light part
  have m1 : expectedValue (tape P) (fun t => ∑ p, rr S p * ofQ (LT p.sh (chs p t))) ≤ ofQ Sheet.muLo := by
    rw [← muLo_eq]
    refine ev_all hy hS _ (fun k => lo 1 Sheet.Mt k / 2 ^ 120 * (1 / 2 ^ 200)) (fun k _ => by positivity) fun p => ?_
    rw [← lo_eq]
    refine ev_loads hP hy hS p _ (fun l => (h0 _ (sh_lt p) l).1) (hzero _ (sh_lt p)).1 (by decide) (fun l hl => (hz _ (sh_lt p) l hl).1)
      (fun i => Sheet.at2 Sheet.Mt p.sh i * (1 / 2 ^ 200)) fun i hi => ?_
    refine (umean_mono fun H => hle _ (sh_lt p) _).trans ((mean_le hT (sh_lt p) (by omega)).trans (le_of_eq ?_))
    unfold mB; rw [if_pos (by omega)]; ring
  -- diagonal of its second moment
  have m2 : ∑ p, rr S p ^ 2 * expectedValue (tape P) (fun t => ofQ (LT p.sh (chs p t)) ^ 2) ≤ ofQ varD := by
    refine ev_diag hy hS _ (fun k => (lo 1 Sheet.Lc k / 2 ^ 285 + lo 1 Sheet.Pu k / 2 ^ 440) / (Sheet.own k * 2 ^ 44 : Nat)) (fun k _ => by positivity) fun p => ?_
    simp only [qpow (h0 _ (sh_lt p) _).1]
    refine (ev_loads hP hy hS p (fun l => LT p.sh l ^ 2) (fun l => sq_nonneg _) (by rw [(hzero _ (sh_lt p)).1]; norm_num) (K := 28) (by decide)
      (fun l hl => by rw [(hz _ (sh_lt p) l hl).1]; norm_num)
      (fun i => (Sheet.at2 Sheet.Lc p.sh i / 2 ^ 165 + Sheet.at2 Sheet.Pu p.sh i / 2 ^ 320) / (Sheet.own p.sh * 2 ^ 44 : Nat))
      fun i hi => (hm _ (sh_lt p) (i + 1) (by omega)).2).trans (le_of_eq (congrArg ofQ ?_))
    have e1 := lo_eq 1 p.sh Sheet.Lc (1 / 2 ^ 165 / (Sheet.own p.sh * 2 ^ 44 : Nat))
    have e2 := lo_eq 1 p.sh Sheet.Pu (1 / 2 ^ 320 / (Sheet.own p.sh * 2 ^ 44 : Nat))
    have e3 : (lo 1 Sheet.Lc p.sh / 2 ^ 285 + lo 1 Sheet.Pu p.sh / 2 ^ 440 : ℚ) / (Sheet.own p.sh * 2 ^ 44 : Nat) =
        lo 1 Sheet.Lc p.sh / 2 ^ 120 * (1 / 2 ^ 165 / (Sheet.own p.sh * 2 ^ 44 : Nat)) +
        lo 1 Sheet.Pu p.sh / 2 ^ 120 * (1 / 2 ^ 320 / (Sheet.own p.sh * 2 ^ 44 : Nat)) := by ring
    rw [e3, ← e1, ← e2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  -- heavy paths
  have m3 : expectedValue (tape P) (fun t => ∑ p, rr S p * ofQ (HV p.sh (chs p t))) ≤ ofQ heavy := by
    refine ev_all hy hS _ (fun k => lo 1 Sheet.Hc k / 2 ^ 260) (fun k _ => by positivity) fun p => ?_
    have e : (lo 1 Sheet.Hc p.sh / 2 ^ 260 : ℚ) = lo 1 Sheet.Hc p.sh / 2 ^ 120 * (1 / 2 ^ 140) := by ring
    rw [e, ← lo_eq]
    exact ev_loads hP hy hS p _ (fun l => (h0 _ (sh_lt p) l).2) (hzero _ (sh_lt p)).2 (by decide) (fun l hl => (hz _ (sh_lt p) l hl).2)
      (fun i => Sheet.at2 Sheet.Hc p.sh i * (1 / 2 ^ 140)) fun i hi => ((hm _ (sh_lt p) (i + 1) (by omega)).1).trans (le_of_eq (by ring))
  -- joint mean of the light and the heavy part: LT + HV = covDir at loads ≤ 28
  have hle2 : ∀ k < 3, ∀ l, LT k l + HV k l ≤ covDir (Sheet.own k) (lst l) := fun k hk l => by
    rcases Nat.lt_or_ge 28 l.length with h | h
    · rw [(hz k hk l h).1, (hz k hk l h).2, add_zero]; exact covDir_nonneg _ _
    · exact le_of_eq (hsp k hk l h).symm
  have mJ0 : expectedValue (tape P) (fun t => ∑ p, rr S p * ofQ (LT p.sh (chs p t) + HV p.sh (chs p t))) ≤ ofQ Sheet.muLo := by
    rw [← muLo_eq]
    refine ev_all hy hS _ (fun k => lo 1 Sheet.Mt k / 2 ^ 120 * (1 / 2 ^ 200)) (fun k _ => by positivity) fun p => ?_
    rw [← lo_eq]
    refine ev_loads hP hy hS p (fun l => LT p.sh l + HV p.sh l) (fun l => add_nonneg (h0 _ (sh_lt p) l).1 (h0 _ (sh_lt p) l).2)
      (by simp only [(hzero _ (sh_lt p)).1, (hzero _ (sh_lt p)).2, add_zero]) (by decide)
      (fun l hl => by simp only [(hz _ (sh_lt p) l hl).1, (hz _ (sh_lt p) l hl).2, add_zero])
      (fun i => Sheet.at2 Sheet.Mt p.sh i * (1 / 2 ^ 200)) fun i hi => ?_
    refine (umean_mono fun H => hle2 _ (sh_lt p) _).trans ((mean_le hT (sh_lt p) (by omega)).trans (le_of_eq ?_))
    unfold mB; rw [if_pos (by omega)]; ring
  have mJ : expectedValue (tape P) (fun t => ∑ p, rr S p * ofQ (LT p.sh (chs p t))) +
      expectedValue (tape P) (fun t => ∑ p, rr S p * ofQ (HV p.sh (chs p t))) ≤ ofQ Sheet.muLo := by
    have e : ∀ t, (∑ p, rr S p * ofQ (LT p.sh (chs p t))) + (∑ p, rr S p * ofQ (HV p.sh (chs p t))) =
        ∑ p, rr S p * ofQ (LT p.sh (chs p t) + HV p.sh (chs p t)) := fun t => by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun p _ => ?_
      rw [qadd (h0 _ (sh_lt p) _).1 (h0 _ (sh_lt p) _).2, mul_add]
    have h := (expectedValue_mono (tape P) (fun t => (e t).le)).trans mJ0
    rw [expectedValue_add] at h; exact h
  have hmu0 : 0 ≤ Sheet.muLo := by rw [← muLo_eq]; exact s3_nonneg 1 fun k => by positivity
  have hv0 : 0 ≤ varD := s3_nonneg 1 fun k => by positivity
  have hh0 : 0 ≤ heavy := s3_nonneg 1 fun k => by positivity
  have hH : expectedValue (tape P) (fun t => ∑ p, rr S p * ofQ (covR 28 p.sh (chs p t))) + expectedValue (tape P) (top S) ≤ ofQ Sheet.muHi ∧ 0 ≤ Sheet.muHi := by
    have e : Sheet.muHi = (Sheet.s3 fun k => Sheet.sh 1 k *
      ((((Sheet.sm 36 fun i => wy 1 k (i + 29) * Sheet.at2 Sheet.Mt k (i + 29)) + Sheet.far (wy 1) (fun _ => 1) k : Nat) : ℚ) / 2 ^ 320)) + Sheet.last 1 := by
      unfold Sheet.muHi; congr 2; funext k; exact mul_div_assoc _ _ _
    have h1 : 0 ≤ Sheet.s3 fun k => Sheet.sh 1 k *
        ((((Sheet.sm 36 fun i => wy 1 k (i + 29) * Sheet.at2 Sheet.Mt k (i + 29)) + Sheet.far (wy 1) (fun _ => 1) k : Nat) : ℚ) / 2 ^ 320) := by
      exact s3_nonneg 1 fun k => by positivity
    rw [e]
    exact ⟨by rw [qadd h1 (last_nonneg 1)]; exact add_le_add (ev_hi hT hP hy hS) (ev_top hP hy hS), add_nonneg h1 (last_nonneg 1)⟩
  -- second moment of the light part
  have m4 : expectedValue (tape P) (fun t => (∑ p, rr S p * ofQ (LT p.sh (chs p t))) ^ 2) ≤
      expectedValue (tape P) (fun t => ∑ p, rr S p * ofQ (LT p.sh (chs p t))) ^ 2 + ofQ (varD + Sheet.muLo ^ 2 / 10 ^ 6) := by
    refine (L.second gam_one (gam_oth hy hS) Sheet.LD 28 (fun p l => ofQ (LT p.sh l)) fun p l hl => by rw [(hz _ (sh_lt p) l hl).1, qzero]).trans ?_
    have hk : gam ^ (2 * 28) ≤ 1 + ofQ (1 / 10 ^ 6) := by
      unfold gam; rw [qpow (by norm_num), ← qone, ← qadd (by norm_num) (by norm_num)]; exact qmono hg
    refine (add_le_add m2 (mul_le_mul' hk le_rfl)).trans ?_
    rw [add_mul, one_mul, qadd hv0 (by positivity), add_left_comm]
    refine add_le_add le_rfl (add_le_add le_rfl ?_)
    rw [show Sheet.muLo ^ 2 / 10 ^ 6 = 1 / 10 ^ 6 * Sheet.muLo ^ 2 by ring, qmul (by norm_num), ← qpow hmu0]
    exact mul_le_mul' le_rfl (pow_le_pow_left' m1 2)
  unfold MaxFormHyp
  change expectedValue (tape P) _ ≤ _
  have hpt : ∀ t, max cE (Ycov P covL t) ≤ max (ENNReal.ofReal (Sheet.c : ℝ)) (ENNReal.ofReal (Sheet.acc : ℝ) * cov P covL t) := fun t =>
    max_le_max le_rfl (Ycov_le hP t)
  refine (expectedValue_mono _ hpt).trans ?_
  have hsplit : ∀ t, cov P covL t ≤ (∑ p, rr S p * ofQ (LT p.sh (chs p t))) +
      ((∑ p, rr S p * ofQ (HV p.sh (chs p t))) + ((∑ p, rr S p * ofQ (covR 28 p.sh (chs p t))) + top S t) + nd P t) := fun t => by
    refine (cov_le hP hW t).trans ?_
    rw [← add_assoc]
    refine add_le_add ?_ le_rfl
    unfold top
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [← mul_add, ← mul_add, ← mul_add, ← own_sh]
    refine mul_le_mul' le_rfl ?_
    generalize chs p t = l
    rcases Nat.lt_or_ge 28 l.length with h | h
    · rcases Nat.lt_or_ge 128 l.length with h' | h'
      · rw [if_pos (show 129 ≤ l.length from h')]
        exact ((qmono (covDir_le_one _ _)).trans_eq qone).trans (le_add_self.trans (le_add_self.trans le_add_self))
      · have : covR 28 p.sh l = covDir (Sheet.own p.sh) (lst l) := if_pos ⟨h, h'⟩
        rw [this]; exact le_self_add.trans (le_add_self.trans le_add_self)
    · rw [hsp _ (sh_lt p) l h, qadd (h0 _ (sh_lt p) l).1 (h0 _ (sh_lt p) l).2]
      exact add_le_add le_rfl le_self_add
  have hfa : 0 ≤ Sheet.fire / Sheet.acc := div_nonneg hf ha.le
  have hsplit' : ∀ t, cov P covL t ≤ (∑ p, rr S p * ofQ (LT p.sh (chs p t))) +
      ((∑ p, rr S p * ofQ (HV p.sh (chs p t))) + (((∑ p, rr S p * ofQ (covR 28 p.sh (chs p t))) + top S t) + nd P t)) := fun t =>
    (hsplit t).trans_eq (by rw [add_assoc])
  obtain ⟨hhm, hq0⟩ := chk.joint_main
  rw [← heavy_eq] at hhm hq0
  have e1 : Sheet.c - Sheet.acc * (Sheet.muLo - heavy) + Sheet.shift = Sheet.D := by unfold Sheet.shift; rw [heavy_eq]; ring
  have hq : 2 * Sheet.shift + Sheet.acc * heavy ≤ 4 * (Sheet.c - Sheet.acc * (Sheet.muLo - heavy) + Sheet.shift) := by
    rw [e1]; exact hq0
  have main := ev_max_le_joint (tape P) (cR := (Sheet.c : ℝ)) (aR := (Sheet.acc : ℝ)) (muR := (Sheet.muLo : ℝ)) (hR := (heavy : ℝ))
    (vR := ((varD + Sheet.muLo ^ 2 / 10 ^ 6 : ℚ) : ℝ)) (muHiR := ((Sheet.muHi + Sheet.fire / Sheet.acc : ℚ) : ℝ)) (s := (Sheet.shift : ℝ))
    (by exact_mod_cast ha.le) (by exact_mod_cast hh0) (by exact_mod_cast hhm) (by exact_mod_cast hac)
    (by exact_mod_cast (by positivity : 0 ≤ varD + Sheet.muLo ^ 2 / 10 ^ 6))
    (by exact_mod_cast add_nonneg hH.2 hfa) (by exact_mod_cast hs) (by exact_mod_cast hq) (cov P covL) _ _ _ hsplit' mJ m4 m3 (by
      change _ ≤ ofQ _
      rw [expectedValue_add, expectedValue_add, qadd hH.2 hfa]
      exact add_le_add hH.1 (fire_div hF hP (Zw_le.trans hM)))
  refine main.trans (ENNReal.ofReal_le_ofReal ?_)
  exact_mod_cast value_le

omit chk in
theorem all_eq (y k : Nat) (g : Nat → Nat) (c : ℚ) : (∑ i ∈ Finset.range 128, (wy y k (i + 1) : ℚ) / 2 ^ 120 * (mB k (i + 1) * (g (ld (i + 1)) * c)) : ℚ) =
    (((Sheet.sm 64 fun i => wy y k (i + 1) * Sheet.at2 Sheet.Mt k (i + 1) * g (i + 1)) + Sheet.far (wy y) g k : Nat) : ℚ) / 2 ^ 320 * c := by
  have e := far_eq (wy y) k g 0 (by decide) (fun i => (wy y k i : ℚ) / 2 ^ 120 * (mB k i * g (ld i)) * 2 ^ 320)
    (fun i _ h => by simp only [mB, ld]; rw [if_pos (by omega), if_pos (by omega)]; push_cast; ring)
    (fun i h => by simp only [mB, ld]; rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega)]; push_cast; ring)
    (fun i h => by simp only [mB, ld]; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]; push_cast; ring)
    (fun i h => by simp only [mB, ld]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; push_cast; ring)
  rw [Finset.sum_range_zero, zero_add, ← Finset.sum_mul] at e
  have e' := (eq_div_iff (by positivity : (2 : ℚ) ^ 320 ≠ 0)).mpr e
  refine Eq.trans ?_ (congrArg (· * c) e')
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem ev_mt (hT : TableFacts) (hP : IsKey S P) (hy : y < 3) (hS : Sheet.Y y ≤ wgt S) :
    expectedValue (tape P) (fun t => ∑ p, rr S p * ofQ (covR 0 p.sh (chs p t))) ≤ ofQ (mt y) := by
  refine ev_all hy hS _ _ (fun k _ => by positivity) fun p => ?_
  have e := (all_eq y p.sh (fun _ => 1) 1).trans (mul_one _)
  rw [Sheet.tab_eq.1, Sheet.tab_eq.2.2.1, ← e]
  refine ev_loads hP hy hS p _ (covR_nonneg 0 _) (covR_nil _ _) le_rfl (covR_far 0 _) (fun i => mB p.sh i * ((1 : Nat) * 1)) fun i hi => ?_
  rw [Nat.cast_one, mul_one, mul_one]
  exact (umean_mono fun H => covR_le _ _ _).trans (mean_le hT (sh_lt p) hi)

theorem ev_dg (hT : TableFacts) (hP : IsKey S P) (hy : y < 3) (hS : Sheet.Y y ≤ wgt S) :
    ∑ p, rr S p ^ 2 * expectedValue (tape P) (fun t => ofQ (sqD p.sh (chs p t))) ≤ ofQ (dg y) := by
  refine ev_diag hy hS _ _ (fun k _ => by positivity) fun p => ?_
  have e := all_eq y p.sh Sheet.fr (1 / 2 ^ 45)
  have e2 : ∀ A : ℚ, A / 2 ^ 365 = A / 2 ^ 320 * (1 / 2 ^ 45) := fun A => by ring
  rw [Sheet.tab_eq.1, Sheet.tab_eq.2.2.1, e2, ← e]
  refine ev_loads hP hy hS p (sqD p.sh) (sqD_nonneg _) (by unfold sqD; rw [covR_nil, zero_mul]) le_rfl
    (fun l hl => by unfold sqD; rw [covR_far 0 _ l hl, zero_mul]) (fun i => mB p.sh i * (Sheet.fr (ld i) * (1 / 2 ^ 45))) fun i hi => ?_
  have hf : Sheet.fr (i + 1) ≤ Sheet.fr (ld (i + 1)) := by
    unfold ld; split_ifs with h1 h2 h3
    exacts [le_rfl, fr_nums.2.1 _ h2, fr_nums.2.2.1 _ h3, fr_nums.2.2.2 _ hi]
  have hm := (umean_mono fun H : Fin (i + 1) → Choice => covR_le 0 p.sh (List.ofFn H)).trans (mean_le hT (sh_lt p) hi)
  unfold sqD
  simp only [List.length_ofFn]
  rw [umean_mul_right, div_eq_mul_one_div]
  exact mul_le_mul hm (mul_le_mul_of_nonneg_right (by exact_mod_cast hf) (by positivity)) (by positivity) (mB_nonneg _ _)

/-- What coverage that is not direct adds to the second moment, over all positions. -/
noncomputable def crossSum (S : Finset HTPos) (P : Prm Salt GoodDigest) : ℝ≥0∞ := ∑ p, rr S p ^ 2 * expectedValue (tape P) (fun t => ofQ (cross p.sh (chs p t)))

/-- **Second moment**, given a bound `x` for the part that is not direct. -/
theorem second_core (hT : TableFacts) (hF : FireFact) (hP : IsKey S P) (hy : y < 3) (hS : Sheet.Y y ≤ wgt S) (hw : Sheet.Zw ≤ wgt S) {x : ℚ}
    (hx0 : 0 ≤ x) (hx : crossSum S P ≤ ofQ x) : Cov2Hyp P covL LIFETIME Match92.NW (ofQ (m2X y x)) := by
  have hW := (Y_facts y hy).1.trans_le hS
  have L := law hP hW
  obtain ⟨ha, -, -, -, -, hf, -, hg, -⟩ := value_nums
  have hfa : 0 ≤ Sheet.fire / Sheet.acc := div_nonneg hf ha.le
  have hmt : 0 ≤ mt y := s3_nonneg y fun k => by positivity
  have hdg : 0 ≤ dg y := s3_nonneg y fun k => by positivity
  set A : List GoodDigest → ℝ≥0∞ := fun t => ∑ p, rr S p * ofQ (covT p.sh (chs p t)) with hA
  -- mean
  have m1 : expectedValue (tape P) A ≤ ofQ (mt y + Sheet.fire / Sheet.acc) := by
    rw [qadd hmt hfa]
    refine le_trans ?_ (add_le_add (ev_mt hT hP hy hS) (fire_div hF hP hw))
    rw [← expectedValue_add]
    refine expectedValue_mono _ fun t => ?_
    rw [nd_eq hP hW, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [← mul_add, ← qadd (covR_nonneg _ _ _) (ndL_nonneg _ _), ← own_sh]
    refine mul_le_mul' le_rfl (qmono ?_)
    unfold covT; split_ifs with h
    · rw [covR_zero _ _ h]
    · exact add_nonneg (covR_nonneg _ _ _) (ndL_nonneg _ _)
  -- second moment at loads up to 128
  have m2 : expectedValue (tape P) (fun t => A t ^ 2) ≤ ofQ (dg y + x) + ofQ ((1 + 1 / 10 ^ 6) * (mt y + Sheet.fire / Sheet.acc) ^ 2) := by
    refine (L.second gam_one (gam_oth hy hS) Sheet.LD 128 (fun p l => ofQ (covT p.sh l)) fun p l hl => by
      unfold covT; rw [if_neg (not_le.mpr hl), qzero]).trans (add_le_add ?_ ?_)
    · rw [qadd hdg hx0]
      refine le_trans ?_ (add_le_add (ev_dg hT hP hy hS) hx)
      unfold crossSum
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun p _ => ?_
      rw [← mul_add, ← expectedValue_add]
      refine mul_le_mul' le_rfl (expectedValue_mono _ fun t => ?_)
      rw [qpow (covT_nonneg _ _), ← qadd (sqD_nonneg _ _) (cross_nonneg _ _)]
      exact qmono (covT_sq (sh_lt p) _)
    · rw [qmul (by norm_num), ← qpow (add_nonneg hmt hfa)]
      refine mul_le_mul' ?_ (pow_le_pow_left' m1 2)
      unfold gam; rw [qpow (by norm_num)]; exact qmono hg
  -- loads above 128
  have hpt : ∀ t, cov P covL t ^ 2 ≤ A t ^ 2 + (top S t + top S t) := fun t => by
    have h1 : cov P covL t ≤ A t + top S t := by
      refine (cov_le hP hW t).trans ?_
      rw [nd_eq hP hW, hA]
      unfold top
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun p _ => ?_
      rw [← mul_add, ← mul_add, ← own_sh, ← qadd (covDir_nonneg _ _) (ndL_nonneg _ _)]
      refine mul_le_mul' le_rfl ?_
      generalize chs p t = l
      unfold covT
      rcases Nat.lt_or_ge 128 l.length with h | h
      · rw [if_neg (not_le.mpr h), if_pos (show 129 ≤ l.length from h), qzero, zero_add, ← qone]
        exact qmono (sum_le_one _ _)
      · rw [if_pos h]; exact le_self_add
    have h2 : cov P covL t ≤ 1 := by
      unfold cov; exact (expectedValue_mono _ fun g => ind_le_one _).trans_eq (ev_const _ 1)
    have h3 : A t ≤ 1 := by
      rw [← rr_sum hW]
      refine Finset.sum_le_sum fun p _ => mul_le_of_le_one_right zero_le ?_
      rw [← qone]; refine qmono ?_
      unfold covT; split_ifs; exacts [sum_le_one _ _, zero_le_one]
    calc cov P covL t ^ 2 = cov P covL t * cov P covL t := sq _
      _ ≤ (A t + top S t) * cov P covL t := mul_le_mul' h1 le_rfl
      _ = A t * cov P covL t + top S t * cov P covL t := add_mul _ _ _
      _ ≤ A t * (A t + top S t) + top S t * 1 := add_le_add (mul_le_mul' le_rfl h1) (mul_le_mul' le_rfl h2)
      _ = A t ^ 2 + (A t * top S t + top S t) := by ring
      _ ≤ _ := add_le_add le_rfl (add_le_add (mul_le_of_le_one_left zero_le h3) le_rfl)
  have m3 := ev_top hP hy hS
  have hl := last_nonneg y
  unfold Cov2Hyp
  change expectedValue (tape P) _ ≤ _
  refine (expectedValue_mono _ hpt).trans ?_
  rw [expectedValue_add, expectedValue_add]
  refine (add_le_add m2 (add_le_add m3 m3)).trans (le_of_eq ?_)
  have hsq : 0 ≤ (1 + 1 / 10 ^ 6 : ℚ) * (mt y + Sheet.fire / Sheet.acc) ^ 2 := by positivity
  rw [← qadd hl hl, ← qadd (add_nonneg hdg hx0) hsq, ← qadd (add_nonneg (add_nonneg hdg hx0) hsq) (add_nonneg hl hl)]
  congr 1; unfold m2X; ring

/-- **Value in the weak tier.** -/
theorem weak_value (hT : TableFacts) (hF : FireFact) (hP : IsKey S P) (hM : Sheet.Zw ≤ wgt S) : MaxFormHyp P covL LIFETIME Match92.NW cE (ofQ (3 * Sheet.c)) := by
  have hy : 2 < 3 := by decide
  have hS : Sheet.Y 2 ≤ wgt S := hM
  have hW := (Y_facts 2 hy).1.trans_le hS
  obtain ⟨ha, hc, -, -, -, hf, -⟩ := value_nums
  have hfa : 0 ≤ Sheet.fire / Sheet.acc := div_nonneg hf ha.le
  have hmt : 0 ≤ mt 2 := s3_nonneg 2 fun k => by positivity
  unfold MaxFormHyp
  change expectedValue (tape P) _ ≤ _
  have hpt : ∀ t, max cE (Ycov P covL t) ≤ cE + ofQ Sheet.acc * ((∑ p, rr S p * ofQ (covR 0 p.sh (chs p t))) + top S t + nd P t) := fun t => by
    refine max_le le_self_add ((Ycov_le hP t).trans (le_trans (mul_le_mul' le_rfl ((cov_le hP hW t).trans (add_le_add ?_ le_rfl))) le_add_self))
    unfold top
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [← mul_add, ← own_sh]
    refine mul_le_mul' le_rfl ?_
    generalize chs p t = l
    rcases Nat.lt_or_ge 128 l.length with h | h
    · rw [if_pos (show 129 ≤ l.length from h)]; exact ((qmono (covDir_le_one _ _)).trans_eq qone).trans le_add_self
    · rw [covR_zero _ _ h]; exact le_self_add
  refine (expectedValue_mono _ hpt).trans ?_
  rw [expectedValue_add, ev_const, ev_mul, expectedValue_add, expectedValue_add]
  refine qle chk.weak_num ?_
  have hs := add_nonneg hmt (last_nonneg 2)
  rw [qadd hc (mul_nonneg ha.le (add_nonneg hs hfa)), qmul ha.le, qadd hs hfa, qadd hmt (last_nonneg 2)]
  exact add_le_add le_rfl (mul_le_mul' le_rfl (add_le_add (add_le_add (ev_mt hT hP hy hS) (ev_top hP hy hS)) (fire_div hF hP hM)))

end Cen
namespace Fire
open ShrincsGolfCandidate.KeyW.Security (histAt covL covDL HalfBad RootBad histAt_mono covL_mono IsKey cE leafOf alive pLeaf FailLaw halfCost)

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist ShrincsGolfCandidate.CodeW
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail
open ShrincsGolfCandidate.Win92.Security
open ShrincsGolfCandidate.Win92.Cen
open scoped BigOperators ENNReal

export ShrincsGolfCandidate.CodeW.Fire (gap gB gap_tab mN tN tN_nonneg f4b F4 f4_le pb_eq gapL_nil foldl_sum gapL_nonneg gapL gap_nonneg gap_le_one)
export Match92 (wE wF fireK)

omit chk in
theorem wF_nonneg (k j : Nat) : 0 ≤ wF k j := mul_nonneg (by norm_num) (le_max_of_le_left (by unfold wE; positivity))

theorem wE_le {k y j : Nat} (hk : k < 3) (hy : y < 3) (hY : 0 < Sheet.Y y) :
    (Sheet.LD : ℝ) ^ j / (j.factorial : ℝ) * (((Sheet.slot k : ℝ) / Sheet.Y y) ^ j *
      Real.exp (-(((Sheet.LD - 128 : Nat) : ℝ) * ((Sheet.slot k : ℝ) / Sheet.Y y)))) ≤ ((wE y k j : ℚ) : ℝ) := by
  have h := ex_le hk hy hY
  unfold wE
  generalize Real.exp _ = E at *
  generalize Sheet.ex2 k y = x at *
  generalize Sheet.slot k = s at *
  generalize Sheet.LD = n at *
  generalize Sheet.Y y = Y at *
  have hY' : (0 : ℝ) < Y := by exact_mod_cast hY
  have hf : (0 : ℝ) < j.factorial := by positivity
  push_cast
  calc (n : ℝ) ^ j / j.factorial * ((s / Y) ^ j * E) ≤ (n : ℝ) ^ j / j.factorial * ((s / Y) ^ j * (x / 2 ^ 160)) := by gcongr
    _ = _ := by rw [div_pow, mul_pow]; field_simp; norm_num

theorem loadF {k j V : Nat} (hk : k < 3) (hj : j ≤ 128) (h1 : Sheet.Y 2 ≤ V) (h2 : V ≤ Sheet.Z) :
    (Sheet.LD.choose j : ℝ) * ((Sheet.slot k : ℝ) / V) ^ j * (1 - (Sheet.slot k : ℝ) / V) ^ (Sheet.LD - j) ≤ ((wF k j : ℚ) : ℝ) := by
  have p0 := wE_le (j := j) hk (by decide : 0 < 3) (Y_facts 0 (by decide)).1
  have p1 := wE_le (j := j) hk (by decide : 2 < 3) (Y_facts 2 (by decide)).1
  refine (load_gen hk (by decide) hj h1 h2 p0 p1).trans (le_of_eq ?_)
  unfold wF slk
  rw [if_pos rfl, ← Rat.cast_max, ← Rat.cast_mul]

theorem loadF_enn {k j V : Nat} (hk : k < 3) (hj : j ≤ 128) (h1 : Sheet.Y 2 ≤ V) (h2 : V ≤ Sheet.Z) {r o : ℝ≥0∞}
    (hr' : r = ENNReal.ofReal ((Sheet.slot k : ℝ) / V) ∨ r = 0) (hro : r + o = 1) (h0 : 0 < j) :
    (Sheet.LD.choose j : ℝ≥0∞) * r ^ j * o ^ (Sheet.LD - j) ≤ ofQ (wF k j) := by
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
    exact ENNReal.ofReal_le_ofReal (loadF hk hj h1 h2)
  · rw [h, zero_pow (by omega), mul_zero, zero_mul]; exact zero_le

variable {S : Finset HTPos} {P : Prm Salt GoodDigest}

/-- **Mean at one position**, from means `B` per load. -/
theorem ev_loadF (hP : IsKey S P) (hS : Sheet.Y 2 ≤ wgt S) (p : HTPos) (h : List Choice → ℚ) (h0 : ∀ l, 0 ≤ h l) (hn : h [] = 0)
    (hz : ∀ l, 128 < l.length → h l = 0) (B : Nat → ℚ) (hB : ∀ i < 128, umean (Fin (i + 1) → Choice) (fun H => h (List.ofFn H)) ≤ B (i + 1)) :
    expectedValue (tape P) (fun t => ofQ (h (chs p t))) ≤ ofQ (∑ i ∈ Finset.range 128, wF p.sh (i + 1) * B (i + 1)) := by
  have L := law hP ((Y_facts 2 (by decide)).1.trans_le hS)
  have hb0 : ∀ i < 128, 0 ≤ B (i + 1) := fun i hi => (umean_nonneg fun H => h0 _).trans (hB i hi)
  have hr := L.add_oth p
  refine (L.le_loads p Sheet.LD 128 (fun l => ofQ (h l)) (by rw [hn, qzero]) (fun l hl => by rw [hz l hl, qzero]) (fun j => ofQ (wF p.sh j)) fun i hi =>
    loadF_enn (sh_lt p) (by omega) hS (wgt_le S) (rr_cases S p) hr (Nat.succ_pos i)).trans ?_
  rw [qsum _ _ fun i hi => mul_nonneg (wF_nonneg _ _) (hb0 i (Finset.mem_range.mp hi))]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [mL_ofQ _ _ h0, ← qmul (wF_nonneg _ _)]
  exact qmono (mul_le_mul_of_nonneg_left (hB i (Finset.mem_range.mp hi)) (wF_nonneg _ _))

export KeyW.Fire (nd_le)
/-- **`FireFact`** from the mean table. -/
theorem fireFact_of (hm : ∀ k < 3, ∀ q ≤ 64, MeanLe (Sheet.own k) q (Sheet.at2 Sheet.Mt k q / 2 ^ 200))
    (hf : ∀ k < 3, ∀ i < 3, MeanLe (Sheet.own k) ([80, 96, 128].getD i 0) (Sheet.at2 Sheet.Mf k i / 2 ^ 200)) : FireFact := by
  intro S P hP hw
  have hS : Sheet.Y 2 ≤ wgt S := hw
  have hy : 2 < 3 := by decide
  have hpos := (Y_facts 2 hy).1.trans_le hS
  have own : ∀ k < 3, Sheet.own k = 2 ^ (4 + k) := by decide
  have hM : ∀ k < 3, ∀ q ≤ 104, avgSig q (covDir (2 ^ (4 + k))) ≤ (mN k q : ℚ) / 2 ^ 200 := fun k hk q hq => by
    rw [← own k hk]; unfold mN
    split_ifs with h1 h2 h3
    · exact hm k hk q h1
    · exact (avg_mono _ h2).trans (hf k hk 0 (by decide))
    · exact (avg_mono _ h3).trans (hf k hk 1 (by decide))
    · exact (avg_mono _ (show q ≤ 128 by omega)).trans (hf k hk 2 (by decide))
  have hB0 : ∀ k i, 0 ≤ gB k i := fun k i => by unfold gB; split_ifs; exacts [tN_nonneg _ _, zero_le_one]
  have hK : ∀ k, 0 ≤ fireK k := fun k => by
    unfold fireK; rw [foldl_sum]; exact Finset.sum_nonneg fun i _ => mul_nonneg (wF_nonneg _ _) (hB0 _ _)
  have one : ∀ p : HTPos, expectedValue (tape P) (fun t => ofQ (gapL p.sh (chs p t))) ≤ ofQ (fireK p.sh) := fun p => by
    unfold fireK; rw [foldl_sum]
    refine ev_loadF hP hS p _ (gapL_nonneg _) (gapL_nil _) (fun l hl => by unfold gapL; rw [if_neg (by omega)]) _ fun i hi => ?_
    refine le_trans (le_of_eq (umean_congr fun H => ?_)) (gap_tab (q := i + 1) (sh_lt p) (hM _ (sh_lt p)))
    unfold gapL; rw [List.length_ofFn, if_pos (by omega), lst_ofFn, own _ (sh_lt p)]
  have all := ev_all (P := P) hy hS (fun p t => ofQ (gapL p.sh (chs p t))) fireK (fun k _ => hK k) one
  have tail : expectedValue (tape P) (fun t => ∑ p, rr S p * if 129 ≤ (chs p t).length then 1 else 0) ≤ ofQ (Sheet.last 2) := by
    rw [ev_sum]; simp only [ev_mul]
    refine (Finset.sum_le_sum fun p _ => mul_le_mul' le_rfl (ev_last hP hy hS p)).trans (le_of_eq ?_)
    rw [← Finset.sum_mul, rr_sum hpos, one_mul]
  have h1 : expectedValue (tape P) (nd P) ≤ ofQ ((Sheet.s3 fun k => Sheet.sh 2 k * fireK k) + Sheet.last 2) := by
    have h3 : 0 ≤ Sheet.s3 fun k => Sheet.sh 2 k * fireK k :=
      add_nonneg (add_nonneg (mul_nonneg (sh_nonneg 2 0) (hK 0)) (mul_nonneg (sh_nonneg 2 1) (hK 1))) (mul_nonneg (sh_nonneg 2 2) (hK 2))
    have h4 : 0 ≤ Sheet.last 2 := by unfold Sheet.last; positivity
    rw [qadd h3 h4]
    refine le_trans ?_ (add_le_add all tail)
    rw [← expectedValue_add]
    refine expectedValue_mono _ fun t => ?_
    rw [nd_le hP hpos, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [← mul_add]
    refine mul_le_mul' le_rfl ?_
    unfold gapL
    by_cases h : (chs p t).length ≤ 128
    · rw [if_pos h, own_sh]; exact le_self_add
    · rw [if_pos (show 129 ≤ (chs p t).length by omega)]; exact ((qmono (gap_le_one _ _)).trans_eq qone).trans le_add_self
  have ha : 0 ≤ Sheet.acc := by unfold Sheet.acc; positivity
  refine (mul_le_mul' le_rfl h1).trans ?_
  rw [← qmul ha]
  exact qmono chk.fire_num

end Fire
namespace Cross
open ShrincsGolfCandidate.KeyW.Security (histAt covL covDL HalfBad RootBad histAt_mono covL_mono IsKey cE leafOf alive pLeaf FailLaw halfCost)

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist ShrincsGolfCandidate.CodeW
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail
open ShrincsGolfCandidate.Win92.Security
open ShrincsGolfCandidate.Win92.Cen
open scoped BigOperators ENNReal

export ShrincsGolfCandidate.CodeW.Cross (cT cT_nonneg sum_true cross_nil cross_pt ndL_gap cross_mean)
export Match2769 (xB)
export Match92 (xK xM m2C)

omit chk in
theorem xM_nonneg : 0 ≤ xM := by unfold xM; positivity

theorem crossSum_le (hT : TableFacts) {S : Finset HTPos} {P : Prm Salt GoodDigest} (hP : IsKey S P) (hw : Sheet.Zw ≤ wgt S) : crossSum S P ≤ ofQ (Match92.xM) := by
  have hS : Sheet.Y 2 ≤ wgt S := hw
  have hB : ∀ k < 3, ∀ i < 128, 0 ≤ xB k (i + 1) := fun k hk i hi => (umean_nonneg fun H => cross_nonneg k _).trans (cross_mean hT hk (by omega))
  refine qle chk.x_num (ev_diag (by decide) hS (fun p t => ofQ (cross p.sh (chs p t))) xK (fun k hk => ?_) fun p => ?_)
  · unfold xK; rw [Fire.foldl_sum]
    exact Finset.sum_nonneg fun i hi => mul_nonneg (Fire.wF_nonneg _ _) (hB k hk i (Finset.mem_range.mp hi))
  · unfold xK; rw [Fire.foldl_sum]
    exact Fire.ev_loadF hP hS p (cross p.sh) (cross_nonneg _) (cross_nil _) (fun l hl => by unfold cross; rw [if_neg (by omega)]) _
      fun i hi => cross_mean hT (sh_lt p) (by omega)

theorem strong_second_cross (hT : TableFacts) (hF : FireFact) (S : Finset HTPos) (P : Prm Salt GoodDigest) (hP : IsKey S P) (hM : Sheet.Zm ≤ wgt S) :
    Cov2Hyp P covL LIFETIME Match92.NW (ofQ m2C) :=
  qle chk.m2C_nums.1 (second_core hT hF hP (y := 1) (by decide) hM (Zw_le.trans hM) xM_nonneg (crossSum_le hT hP (Zw_le.trans hM)))

theorem weak_facts_cross (hT : TableFacts) (hF : FireFact) : WFacts Sheet.Zw (ofQ (3 * Sheet.c)) (ofQ (5 * m2C)) := fun S P hP hM =>
  ⟨weak_value hT hF hP hM, qle chk.m2C_nums.2 (second_core hT hF hP (y := 2) (by decide) hM hM xM_nonneg (crossSum_le hT hP hM))⟩

end Cross
end ShrincsGolfCandidate.Win92
