-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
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
export ShrincsGolfCandidate.S2769 (SALT_BITS EARLY_CAPM SALT_Q TH_A TH_B)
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
end ShrincsGolfCandidate.KeyW

namespace ShrincsGolfCandidate.KeyW.Sheet

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist ShrincsGolfCandidate.CodeW
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail
open scoped BigOperators ENNReal

export Match2769 (Z1 Z3 Z npos acc c q B Zm Zw Y ex1 ex2 ex_ok pe wy sh far last muLo muHi off D kap path shift Bs price half LD fire)
export ShrincsGolfCandidate.CodeW.Sheet (own slot s3 sm at2 Mt Mf fr cdv expsum)
-- Path and pair tables of the joint split (`CodeWSheetSplit.lean`, `PWK.table_split_all`).
export ShrincsGolfCandidate.CodeW.SheetSplit (Pu Hc Lc)

/-- Sheet and scheme agree. -/
theorem sheet_params : Z = Z_POS ∧ LD = LIFETIME + EARLY_CAPM := by decide +kernel
theorem sheet_acc : acc = (Z_POS * (2 ^ 70 * 255 ^ 13) * HMSG_MULT : Nat) / 2 ^ 256 := by decide +kernel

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

theorem Y_facts : ∀ y < 3, 0 < Sheet.Y y ∧ Sheet.Y y ≤ Sheet.Z ∧ 36 < Sheet.Y y := fun y hy =>
  have h := (Match2769.ends 0 (by decide)).2.2 y hy
  ⟨by have := h.1; omega, h.2.1, h.1⟩
theorem slot_facts : ∀ k < 3, 0 < Sheet.slot k ∧ Sheet.slot k ≤ 36 := by decide

/-- Loss of `peak_slack` in the weak tier. -/
def slk (y : Nat) : ℚ := if y = 2 then 501 / 500 else 1
theorem slk_one (y : Nat) : 1 ≤ slk y := by unfold slk; split_ifs <;> norm_num

end ShrincsGolfCandidate.KeyW.Cen

/-! # The digest game at the numbers of `NumSec.lean`, weighted middle code. Copy of `CovGame.lean` (`CodeWCovGame.lean`) -/
set_option exponentiation.threshold 100000000
set_option maxRecDepth 100000

namespace ShrincsGolfCandidate.KeyW.Security

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist ShrincsGolfCandidate.CodeW
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail
open scoped BigOperators ENNReal

/-- Choices signed at position `p`. -/
def histAt (sd : List GoodDigest) (p : HTPos) : Set Choice := {c | ⟨p, c⟩ ∈ sd}
/-- The signed digests `sd` cover `g`, truly or directly. -/
def covL (sd : List GoodDigest) (g : GoodDigest) : Prop := covered g.pos.U (histAt sd g.pos) g.ch
def covDL (sd : List GoodDigest) (g : GoodDigest) : Prop := coveredD g.pos.U (histAt sd g.pos) g.ch
/-- `P` is the digest game of a key with usable positions `S`. -/
structure IsKey (S : Finset HTPos) (P : Prm Salt GoodDigest) : Prop where
  line : ∀ r i, P.line r i = r + (i : Salt)
  r0 : ∀ r, Pr[= r | P.r0Dist] = ((2 : ℝ≥0∞) ^ ShrincsGolfCandidate.S2769.SALT_BITS)⁻¹
  acc : P.accProb = ((wgt S * Fintype.card Choice * HMSG_MULT : Nat) : ℝ≥0∞) / 2 ^ 256
  dist : 0 < wgt S → ∀ g : GoodDigest, Pr[= g | P.dist] =
    if g.pos ∈ S then (g.pos.slot : ℝ≥0∞) / ((wgt S * Fintype.card Choice : Nat) : ℝ≥0∞) else 0

/-- Signed digests, with the allowance for early ones. -/
noncomputable def tape (P : Prm Salt GoodDigest) : ProbComp (List GoodDigest) := sampleList P.dist (LIFETIME + EARLY_CAPM)

/-- Charge per query outside the digest hash, value per query, second moment. -/
noncomputable def cE : ℝ≥0∞ := ofQ Sheet.c
end ShrincsGolfCandidate.KeyW.Security

namespace ShrincsGolfCandidate.KeyW.Cen

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist ShrincsGolfCandidate.CodeW
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail
open ShrincsGolfCandidate.KeyW.Security
open scoped BigOperators ENNReal

abbrev chs (p : HTPos) (t : List GoodDigest) : List Choice := at1 GoodDigest.pos GoodDigest.ch p t

theorem histAt_eq (t : List GoodDigest) (p : HTPos) : histAt t p = lst (chs p t) := by
  ext c
  simp only [histAt, Set.mem_ofPred_eq, at1, List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq]
  constructor
  · intro h; exact ⟨_, h, rfl, rfl⟩
  · rintro ⟨⟨p', c'⟩, h, rfl, rfl⟩; exact h

/-- Probability of position `p`. -/
noncomputable def rr (S : Finset HTPos) (p : HTPos) : ℝ≥0∞ := if p ∈ S then ENNReal.ofReal ((p.slot : ℝ) / (wgt S : Nat)) else 0

def gdEquiv : GoodDigest ≃ HTPos × Choice := ⟨fun g => (g.pos, g.ch), fun x => ⟨x.1, x.2⟩, fun _ => rfl, fun _ => rfl⟩

theorem rr_sum {S : Finset HTPos} (h : 0 < wgt S) : ∑ p, rr S p = 1 := by
  have hW : (0 : ℝ) < (wgt S : Nat) := by exact_mod_cast h
  unfold rr
  rw [Finset.sum_ite_mem, Finset.univ_inter, ← ENNReal.ofReal_sum_of_nonneg fun p _ => by positivity, ← Finset.sum_div, ← Nat.cast_sum]
  change ENNReal.ofReal ((wgt S : ℝ) / (wgt S : ℝ)) = 1
  rw [div_self hW.ne', ENNReal.ofReal_one]

/-- **A key in the form of `CenThin`.** -/
theorem law {S : Finset HTPos} {P : Prm Salt GoodDigest} (hP : IsKey S P) (h : 0 < wgt S) :
    Law GoodDigest.pos GoodDigest.ch (rr S) P.dist (sampleList P.dist) where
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
    change (if p ∈ S then (p.slot : ℝ≥0∞) / ((wgt S * Fintype.card Choice : Nat) : ℝ≥0∞) else 0) * F p c = _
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

variable {S : Finset HTPos} {P : Prm Salt GoodDigest} {y : Nat}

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

theorem sh_nonneg (y k : Nat) : 0 ≤ Sheet.sh y k := by unfold Sheet.sh; positivity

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

/-- Coverage that is not direct. -/
noncomputable def nd (P : Prm Salt GoodDigest) (t : List GoodDigest) : ℝ≥0∞ := Pr[fun g => covL t g ∧ ¬ covDL t g | P.dist]

end ShrincsGolfCandidate.KeyW.Cen
