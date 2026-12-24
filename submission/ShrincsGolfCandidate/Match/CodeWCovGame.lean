-- Modified 2026-12-18 by Kasimir for paired selection counts and routed coverage.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.NumSec
import ShrincsGolfCandidate.Match.CodeWLaw
import ShrincsGolfCandidate.Match.CodeWHalf
import ShrincsGolfCandidate.Match.SkelCodec
set_option debug.skipKernelTC true

/-! # Load weights at the numbers of `NumSec.lean` (2,760), weighted middle code. Copy of `CovLoad.lean` (`CodeWCovLoad.lean`)

Positions and digests are those of the scheme (`SkelCodec.lean`), no longer the copy in `CodeWKey.lean`. -/
set_option exponentiation.threshold 100000000
set_option maxRecDepth 100000

namespace ShrincsGolfCandidate.KeyW
export ShrincsGolfCandidate.S2795 (LIFETIME EARLY_CAP)
export ShrincsGolfCandidate.S2769 (SALT_BITS EARLY_CAPM SALT_Q TH_A TH_B)
export ShrincsGolfCandidate.CodeW (roundL roundN)
export ShrincsGolfCandidate.S2769 (htN htDeep htHeight htBitOffset WIRE_MULT shallow leafIdx HTPos htPosEquiv htTree lw lwTot pickLeaf
  pickLeaf_lt wgt Z_POS HTPos.leafAt HTPos.nat HTPos.sh HTPos.uLog HTPos.U HTPos.slot
  HTPos.lf0 HTPos.lf1 HTPos.lf2 HTPos.lf3 HTPos.mk HTPos.mk.injEq)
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

export Match2769 (Z1 Z3 Z npos c q B Zm Zw Y ex1 ex2 ex_ok pe wy sh far last muLo muHi off D kap path shift Bs price half LD fire)
export ShrincsGolfCandidate.CodeW.Sheet (own slot s3 sm at2 Mt Mf fr cdv expsum)
-- Path and pair tables of the joint split (`CodeWSheetSplit.lean`, `PWK.table_split_all`).
export ShrincsGolfCandidate.CodeW.SheetSplit (Pu Hc Lc)

/-- `NumSec.lean` reads the weighted tables with the reader of `S2795.Sheet`; both readers and tables are the same. -/
theorem tab_eq : ShrincsGolfCandidate.S2795.Sheet.at2 = at2 ∧ ShrincsGolfCandidate.S2795.Sheet.own = own ∧ Match2769.Mt = Mt ∧ Match2769.Mf = Mf ∧
    Match2769.Pu = Pu ∧ Match2769.Hc = Hc ∧ Match2769.Lc = Lc := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
/-- Sheet and scheme agree. -/
theorem sheet_params : Z = Z_POS ∧ LD = LIFETIME + EARLY_CAPM := by decide +kernel
abbrev acc := Next60.newAcc
theorem sheet_acc : acc = (Z_POS * (2 ^ 70 * 255 * 2 ^ 102) * WIRE_MULT : Nat) / 2 ^ 256 := by decide +kernel

end ShrincsGolfCandidate.KeyW.Sheet

namespace ShrincsGolfCandidate.KeyW.Security

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist ShrincsGolfCandidate.CodeW
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail
open scoped BigOperators ENNReal

export ShrincsGolfCandidate.CodeW.Security (ofQ Salt ofQ_nat ofQ_mono ofQ_pow ofQ_mul ofQ_add twoTier_avg ofQ_pow_inv thE)

end ShrincsGolfCandidate.KeyW.Security

namespace ShrincsGolfCandidate.KeyW.Cen

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist ShrincsGolfCandidate.CodeW
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail
open ShrincsGolfCandidate.KeyW.Security
open scoped BigOperators ENNReal

export ShrincsGolfCandidate.CodeW.Cen (peak expsum_le binom_le cdv_le lst_ofFn lst sum_layer qtop qmul qone mC_ofQ qzero qsum qnat mL_ofQ qmono qadd acc_le s3_eq get_ofFn gam pay sm_eq gam_one qpow)
export ShrincsGolfCandidate.CodeW.Cen (mC mL mC_mono mC_add mC_mul mC_mul' mC_const mL_mono at1 at1_cons Law ev_const ev_mul ev_sum oth oth2 oth_eq oth2_comm max_le_centred_real ev_max_le_shift ev_max_le_centred_ofReal opened_mono coveredD_mono not_coveredD_empty covDir_nonneg covDir_le_one covDir_mono covDir_empty Wds card_path pathCov_nonneg sq_mean choice_lt tri two owner_succ owner_tri owner_two F5 five five_inj fiveEquiv share opn opn_card mem_opn ful mem_ful ful_card use use_card levels owner_lt covered_use covDir_le)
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

/-! # The digest game at the numbers of `NumSec.lean`, weighted middle code. Copy of `CovGame.lean` (`CodeWCovGame.lean`) -/
set_option exponentiation.threshold 100000000
set_option maxRecDepth 100000

namespace ShrincsGolfCandidate.KeyW.Security

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist ShrincsGolfCandidate.CodeW
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail
open scoped BigOperators ENNReal

/-- Choices signed at position `p`. -/
def histAt (sd : List S2769.PairedVerify.Item) (p : HTPos) : Set Paired.Selection := {c | ⟨p, c⟩ ∈ sd}
/-- The signed digests `sd` cover `g`, truly or directly. -/
def covL (sd : List S2769.PairedVerify.Item) (g : S2769.PairedVerify.Item) : Prop := View.Route.covered g.pos.U (histAt sd g.pos) g.c
def covDL (sd : List S2769.PairedVerify.Item) (g : S2769.PairedVerify.Item) : Prop := View.Route.coveredD g.pos.U (histAt sd g.pos) g.c
/-- At some position half a round-0 owner, or a whole one, is known without a signature of that owner. -/
def HalfBad (sd : List S2769.PairedVerify.Item) : Prop := ∃ p : HTPos, View.someHalf p.U (histAt sd p)
def RootBad (sd : List S2769.PairedVerify.Item) : Prop := ∃ p : HTPos, View.someRoot p.U (histAt sd p)

theorem histAt_mono {a b : List S2769.PairedVerify.Item} (h : ∀ y ∈ a, y ∈ b) (p : HTPos) : histAt a p ⊆ histAt b p := fun _ hc => h _ hc
theorem covL_mono (a b : List S2769.PairedVerify.Item) (g : S2769.PairedVerify.Item) (h : ∀ y ∈ a, y ∈ b) (c : covL a g) : covL b g :=
  View.Route.covered_mono (histAt_mono h _) c

/-- `P` is the digest game of a key with usable positions `S`. -/
structure IsKey (S : Finset HTPos) (P : Prm Salt S2769.PairedVerify.Item) : Prop where
  line : ∀ r i, P.line r i = r + (i : Salt)
  r0 : ∀ r, Pr[= r | P.r0Dist] = ((2 : ℝ≥0∞) ^ ShrincsGolfCandidate.S2769.SALT_BITS)⁻¹
  acc : P.accProb = ((wgt S * Fintype.card Paired.Selection * WIRE_MULT : Nat) : ℝ≥0∞) / 2 ^ 256
  dist : 0 < wgt S → ∀ g : S2769.PairedVerify.Item, Pr[= g | P.dist] =
    if g.pos ∈ S then (g.pos.slot : ℝ≥0∞) / ((wgt S * Fintype.card Paired.Selection : Nat) : ℝ≥0∞) else 0

/-- Signed digests, with the allowance for early ones. -/
noncomputable def tape (P : Prm Salt S2769.PairedVerify.Item) : ProbComp (List S2769.PairedVerify.Item) := sampleList P.dist (LIFETIME + EARLY_CAPM)

/-- Charge per query outside the digest hash, value per query, second moment. -/
noncomputable def cE : ℝ≥0∞ := ofQ Sheet.c
/-- What the digest game needs at weight `M`: value `B` per query and second moment `m₂` of the coverage. -/
def WFacts (M : Nat) (B m₂ : ℝ≥0∞) : Prop :=
  ∀ (S : Finset HTPos) (P : Prm Salt S2769.PairedVerify.Item), IsKey S P → M ≤ wgt S →
    MaxFormHyp P covL LIFETIME EARLY_CAPM cE B ∧ Cov2Hyp P covL LIFETIME EARLY_CAPM m₂

/-- **Firewall**: coverage that is not direct, down to the weight of the weak tier. -/
def FireFact : Prop := ∀ (S : Finset HTPos) (P : Prm Salt S2769.PairedVerify.Item), IsKey S P → Sheet.Zw ≤ wgt S →
  ofQ Sheet.acc * expectedValue (tape P) (fun t => Pr[fun g => covL t g ∧ ¬ covDL t g | P.dist]) ≤ ofQ Sheet.fire

/-- Hypertree leaf of layer `l` on the path of `p`: layer, and address from that layer up. -/
def leafOf (l : Fin 4) (p : HTPos) : Fin 4 × Nat := (l, p.nat / 2 ^ htBitOffset l.val)

open Classical in
/-- Positions without a failed leaf. -/
noncomputable def alive (fails : Set (Fin 4 × Nat)) : Finset HTPos := Finset.univ.filter fun p => ∀ l, leafOf l p ∉ fails

/-- Failure probability of a leaf: no hit up to the counter cap, or 14 words with too many disclosed starts. -/
def pLeaf (l : Nat) : ℚ := 1 / 2 ^ Sheet.B l + (Sheet.q l / 10 ^ 7) ^ 14

/-- Leaves fail at most as often as independent leaves with probability `pLeaf`. -/
def FailLaw {Env : Type} (σ : ProbComp Env) (fails : Env → Set (Fin 4 × Nat)) : Prop :=
  ∀ F : Finset (Fin 4 × Nat), Pr[fun e => ∀ x ∈ F, x ∈ fails e | σ] ≤ ∏ x ∈ F, ofQ (pLeaf x.1.val)

/-- Extra charge per query for half-known and known roots. -/
noncomputable def halfCost (P : Prm Salt S2769.PairedVerify.Item) : ℝ≥0∞ := cE * (Pr[HalfBad | tape P] / 2 + Pr[RootBad | tape P])

end ShrincsGolfCandidate.KeyW.Security

namespace ShrincsGolfCandidate.KeyW.Cen

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist ShrincsGolfCandidate.CodeW
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail
open ShrincsGolfCandidate.KeyW.Security
open scoped BigOperators ENNReal

abbrev chs (p : HTPos) (t : List S2769.PairedVerify.Item) : List Paired.Selection := at1 S2769.PairedVerify.Item.pos S2769.PairedVerify.Item.c p t

theorem histAt_eq (t : List S2769.PairedVerify.Item) (p : HTPos) : histAt t p = lst (chs p t) := by
  ext c
  simp only [histAt, Set.mem_ofPred_eq, at1, List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq]
  constructor
  · intro h; exact ⟨_, h, rfl, rfl⟩
  · rintro ⟨⟨p', c'⟩, h, rfl, rfl⟩; exact h

/-- Probability of position `p`. -/
noncomputable def rr (S : Finset HTPos) (p : HTPos) : ℝ≥0∞ := if p ∈ S then ENNReal.ofReal ((p.slot : ℝ) / (wgt S : Nat)) else 0

def gdEquiv : S2769.PairedVerify.Item ≃ HTPos × Paired.Selection := ⟨fun g => (g.pos, g.c), fun x => ⟨x.1, x.2⟩, fun _ => rfl, fun _ => rfl⟩

theorem rr_sum {S : Finset HTPos} (h : 0 < wgt S) : ∑ p, rr S p = 1 := by
  have hW : (0 : ℝ) < (wgt S : Nat) := by exact_mod_cast h
  unfold rr
  rw [Finset.sum_ite_mem, Finset.univ_inter, ← ENNReal.ofReal_sum_of_nonneg fun p _ => by positivity, ← Finset.sum_div, ← Nat.cast_sum]
  change ENNReal.ofReal ((wgt S : ℝ) / (wgt S : ℝ)) = 1
  rw [div_self hW.ne', ENNReal.ofReal_one]

/-- **A key in the form of `CenThin`.** -/
theorem law {S : Finset HTPos} {P : Prm Salt S2769.PairedVerify.Item} (hP : IsKey S P) (h : 0 < wgt S) :
    Law S2769.PairedVerify.Item.pos S2769.PairedVerify.Item.c (rr S) P.dist (sampleList P.dist) where
  one := rr_sum h
  zero g := by simp only [sampleList, expectedValue_pure]
  succ n g := by simp only [sampleList, expectedValue_bind, expectedValue_pure]
  draw F := by
    rw [expectedValue_def, ← gdEquiv.symm.tsum_eq, tsum_fintype, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ => ?_
    unfold mC
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hP.dist h]
    change (if p ∈ S then (p.slot : ℝ≥0∞) / ((wgt S * Fintype.card Paired.Selection : Nat) : ℝ≥0∞) else 0) * F p c = _
    unfold rr
    split_ifs
    · have hW : (0 : ℝ) < (wgt S : Nat) := by exact_mod_cast h
      rw [ENNReal.ofReal_div_of_pos hW, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, Nat.cast_mul, div_eq_mul_inv, div_eq_mul_inv,
        ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _))]
      ring
    · rw [zero_mul, zero_mul]

theorem sh_lt (p : HTPos) : p.sh < 3 := by unfold HTPos.sh shallow; split_ifs <;> omega
theorem own_sh (p : HTPos) : Sheet.own p.sh = p.U := by
  unfold HTPos.U HTPos.uLog
  have := sh_lt p
  generalize p.sh = k at *
  interval_cases k <;> rfl
theorem slot_sh (p : HTPos) : Sheet.slot p.sh = p.slot := by
  unfold HTPos.slot HTPos.sh shallow lw; split_ifs <;> rfl

/-- Number of positions of each class. -/
theorem card_class : ∀ k < 3, (Finset.univ.filter fun p : HTPos => p.sh = k).card = Sheet.npos k := by
  have h (k : Nat) : (Finset.univ.filter fun p : HTPos => p.sh = k).card = 512 * (d1 * (512 * (d3 * (if 0 = k then 1 else 0) + s3 * if 1 = k then 1 else 0)) +
      s1 * (512 * (d3 * (if 1 = k then 1 else 0) + s3 * if 2 = k then 1 else 0))) := by
    rw [Finset.card_filter, ← htPosEquiv.symm.sum_comp, Fintype.sum_prod_type]
    have e : ∀ a : Fin (htN 0), ∑ y : Fin (htN 1) × Fin (htN 2) × Fin (htN 3), (if (htPosEquiv.symm (a, y)).sh = k then 1 else 0) =
        d1 * (512 * (d3 * (if 0 = k then 1 else 0) + s3 * if 1 = k then 1 else 0)) + s1 * (512 * (d3 * (if 1 = k then 1 else 0) + s3 * if 2 = k then 1 else 0)) := fun a => by
      rw [Fintype.sum_prod_type]
      refine Eq.trans ?_ (sum_layer d1 s1 fun s => 512 * (d3 * (if s + 0 = k then 1 else 0) + s3 * if s + 1 = k then 1 else 0))
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Fintype.sum_prod_type]
      refine (Finset.sum_congr rfl fun c _ => sum_layer d3 s3 fun s => if (if d1 ≤ b.val then 1 else 0) + s = k then 1 else 0).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      exact congrArg (· * _) (show htN 2 = 512 from rfl)
    rw [Finset.sum_congr rfl fun a _ => e a, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact congrArg (· * _) (show htN 0 = 512 from rfl)
  intro k hk
  rw [h]
  interval_cases k <;> decide

theorem rr_le {S : Finset HTPos} {y : Nat} (hy : y < 3) (h : Sheet.Y y ≤ wgt S) (p : HTPos) : rr S p ≤ ofQ (Sheet.slot p.sh / Sheet.Y y) := by
  unfold rr
  split_ifs
  · rw [slot_sh]; unfold ofQ
    refine ENNReal.ofReal_le_ofReal ?_
    push_cast
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast (Y_facts y hy).1) (by exact_mod_cast h)
  · exact zero_le

/-- **Sum over positions** against the shares `sh y k` of the sheet. -/
theorem sum_class {S : Finset HTPos} {y : Nat} (hy : y < 3) (h : Sheet.Y y ≤ wgt S) (G : Nat → ℝ≥0∞) :
    ∑ p, rr S p * G p.sh ≤ ∑ k ∈ Finset.range 3, ofQ (Sheet.sh y k) * G k := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range 3) (g := HTPos.sh) fun p _ => Finset.mem_range.mpr (sh_lt p)]
  refine Finset.sum_le_sum fun k hk => ?_
  have e : ∀ p ∈ Finset.univ.filter (fun p : HTPos => p.sh = k), rr S p * G p.sh ≤ ofQ (Sheet.slot k / Sheet.Y y) * G k := fun p hp => by
    have : p.sh = k := (Finset.mem_filter.mp hp).2
    rw [← this]; exact mul_le_mul' (rr_le hy h p) le_rfl
  refine (Finset.sum_le_card_nsmul _ _ _ e).trans (le_of_eq ?_)
  rw [card_class k (Finset.mem_range.mp hk), nsmul_eq_mul, ← mul_assoc, ← qnat, ← qmul (by positivity)]
  congr 2; unfold Sheet.sh; push_cast; ring

variable {S : Finset HTPos} {P : Prm Salt S2769.PairedVerify.Item} {y : Nat}

theorem wgt_le (S : Finset HTPos) : wgt S ≤ Sheet.Z := by
  have h : ∑ p : HTPos, p.slot = Sheet.Z := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range 3) (g := HTPos.sh) fun p _ => Finset.mem_range.mpr (sh_lt p)]
    have e : ∀ k ∈ Finset.range 3, ∑ p ∈ Finset.univ.filter (fun p : HTPos => p.sh = k), p.slot = Sheet.npos k * Sheet.slot k := fun k hk => by
      rw [Finset.sum_congr rfl fun p hp => show p.slot = Sheet.slot k by rw [← slot_sh, (Finset.mem_filter.mp hp).2], Finset.sum_const,
        card_class k (Finset.mem_range.mp hk), smul_eq_mul]
    rw [Finset.sum_congr rfl e]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    exact Match2769.digest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rw [← h]; exact Finset.sum_le_sum_of_subset (Finset.subset_univ S)

theorem rr_cases (S : Finset HTPos) (p : HTPos) : rr S p = ENNReal.ofReal ((Sheet.slot p.sh : ℝ) / (wgt S : Nat)) ∨ rr S p = 0 := by
  unfold rr; rw [slot_sh]; split_ifs; exacts [Or.inl rfl, Or.inr rfl]

/-- **Mean at one position**, from means `B` per load. -/
theorem ev_loads (hP : IsKey S P) (hy : y < 3) (hS : Sheet.Y y ≤ wgt S) (p : HTPos) (h : List Paired.Selection → ℚ) (h0 : ∀ l, 0 ≤ h l) (hn : h [] = 0)
    {K : Nat} (hK : K ≤ 128) (hz : ∀ l, K < l.length → h l = 0) (B : Nat → ℚ)
    (hB : ∀ i < K, umean (Fin (i + 1) → Paired.Selection) (fun H => h (List.ofFn H)) ≤ B (i + 1)) :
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

theorem sh_nonneg (y k : Nat) : 0 ≤ Sheet.sh y k := by unfold Sheet.sh; positivity

/-- **First moment** over all positions. -/
theorem ev_all (hy : y < 3) (hS : Sheet.Y y ≤ wgt S) (f : HTPos → List S2769.PairedVerify.Item → ℝ≥0∞) (X : Nat → ℚ) (hX : ∀ k < 3, 0 ≤ X k)
    (h : ∀ p, expectedValue (tape P) (f p) ≤ ofQ (X p.sh)) :
    expectedValue (tape P) (fun t => ∑ p, rr S p * f p t) ≤ ofQ (Sheet.s3 fun k => Sheet.sh y k * X k) := by
  rw [ev_sum]; simp only [ev_mul]
  refine (Finset.sum_le_sum fun p _ => mul_le_mul' le_rfl (h p)).trans ((sum_class hy hS fun k => ofQ (X k)).trans (le_of_eq ?_))
  rw [← s3_eq, qsum _ _ fun k hk => mul_nonneg (sh_nonneg y k) (hX k (Finset.mem_range.mp hk))]
  exact Finset.sum_congr rfl fun k _ => (qmul (sh_nonneg y k) _).symm

/-- **Diagonal** of the second moment over all positions. -/
theorem ev_diag (hy : y < 3) (hS : Sheet.Y y ≤ wgt S) (f : HTPos → List S2769.PairedVerify.Item → ℝ≥0∞) (X : Nat → ℚ) (hX : ∀ k < 3, 0 ≤ X k)
    (h : ∀ p, expectedValue (tape P) (f p) ≤ ofQ (X p.sh)) :
    ∑ p, rr S p ^ 2 * expectedValue (tape P) (f p) ≤ ofQ (Sheet.s3 fun k => Sheet.sh y k * (Sheet.slot k / Sheet.Y y * X k)) := by
  have e : ∀ p, rr S p ^ 2 * expectedValue (tape P) (f p) ≤ rr S p * ofQ (Sheet.slot p.sh / Sheet.Y y * X p.sh) := fun p => by
    rw [sq, mul_assoc, qmul (by positivity)]
    exact mul_le_mul' le_rfl (mul_le_mul' (rr_le hy hS p) (h p))
  refine (Finset.sum_le_sum fun p _ => e p).trans ((sum_class hy hS fun k => ofQ (Sheet.slot k / Sheet.Y y * X k)).trans (le_of_eq ?_))
  rw [← s3_eq, qsum _ _ fun k hk => mul_nonneg (sh_nonneg y k) (mul_nonneg (by positivity) (hX k (Finset.mem_range.mp hk)))]
  exact Finset.sum_congr rfl fun k _ => (qmul (sh_nonneg y k) _).symm

/-- Coverage that is not direct. -/
noncomputable def nd (P : Prm Salt S2769.PairedVerify.Item) (t : List S2769.PairedVerify.Item) : ℝ≥0∞ := Pr[fun g => covL t g ∧ ¬ covDL t g | P.dist]

theorem cov_le (hP : IsKey S P) (h : 0 < wgt S) (t : List S2769.PairedVerify.Item) :
    cov P covL t ≤ (∑ p, rr S p * ofQ (View.Route.covDir p.U (lst (chs p t)))) + nd P t := by
  classical
  have e1 : expectedValue P.dist (fun g => ind (covDL t g)) = ∑ p, rr S p * ofQ (View.Route.covDir p.U (lst (chs p t))) := by
    refine ((law hP h).draw fun p c => ind (View.Route.coveredD p.U (histAt t p) c)).trans (Finset.sum_congr rfl fun p _ => ?_)
    congr 1
    rw [← histAt_eq]
    unfold View.Route.covDir
    rw [← mC_ofQ _ fun c => by split_ifs <;> norm_num]
    congr 1; funext c; unfold ind
    by_cases hc : View.Route.coveredD p.U (histAt t p) c
    · rw [if_pos hc, if_pos hc, qone]
    · rw [if_neg hc, if_neg hc, qzero]
  unfold cov nd
  rw [← e1, probEvent_eq_ev_ind, ← expectedValue_add]
  refine expectedValue_mono _ fun g => ?_
  unfold ind
  by_cases h1 : covL t g <;> by_cases h2 : covDL t g <;> simp [h1, h2]

theorem Ycov_le (hP : IsKey S P) (t : List S2769.PairedVerify.Item) : Ycov P covL t ≤ ofQ Sheet.acc * cov P covL t := by
  have e : Ycov P covL t = P.accProb * cov P covL t := by
    unfold Ycov cov Prm.accProb
    rw [expectedValue_def, tsum_fintype, Fintype.sum_bool]
    simp
  rw [e]
  have h1 := acc_le (Fintype.card Paired.Selection) WIRE_MULT ((wgt_le S).trans Sheet.sheet_params.1.le)
  have h2 : Sheet.acc = ((Z_POS * Fintype.card Paired.Selection * WIRE_MULT : Nat) : ℚ) / 2 ^ 256 := by rw [Paired.card_selection]; exact Sheet.sheet_acc
  exact mul_le_mul' (hP.acc.le.trans (h1.trans (congrArg ofQ h2).symm.le)) le_rfl

end ShrincsGolfCandidate.KeyW.Cen
