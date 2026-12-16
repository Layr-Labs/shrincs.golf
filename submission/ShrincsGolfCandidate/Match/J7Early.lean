-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.NumSec
import ShrincsGolfCandidate.Match.SurvJensen
import ShrincsGolfCandidate.Match.CodeWCovTail
import ShrincsGolfCandidate.Match.RedPkJKey
import ShrincsGolfCandidate.Match.J4Cert
import ShrincsGolfCandidate.S2795.Closing

/-! The Chernoff and Taylor estimates use only a rate, a cap and a
budget interval. They are independent of the coverage table. -/
namespace ShrincsGolfCandidate.KeyW.Security
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Bgs4.Ext2899.EarlyTail
open S2795.Security (ofQ ofQ_add)
open scoped ENNReal

/-- `1 + w ≥ e^{w/(1+w)}` for `w ≥ 0`. -/
theorem exp_div_le_one_add {w : ℝ} (hw : 0 ≤ w) : Real.exp (w / (1 + w)) ≤ 1 + w := by
  have hpos : 0 < 1 + w := by linarith
  have h := Real.add_one_le_exp (-(w / (1 + w)))
  have e1 : -(w / (1 + w)) + 1 = (1 + w)⁻¹ := by field_simp; ring
  rw [e1, Real.exp_neg] at h
  exact (inv_le_inv₀ hpos (Real.exp_pos _)).mp h

/-- Tail ratio of the early hits at cap `N`, weight `w = 2^-k`, if `Q q ≤ X` and `X w - (N+1) w/(1+w) ≤ -255`. -/
theorem cap_ratio_le_w (Q N k : ℕ) (q : ℝ≥0∞) (hq : q ≠ ⊤) {X : ℚ} (hX : 0 ≤ X) (hQq : (Q : ℝ≥0∞) * q ≤ ofQ X)
    (hnum : X * (1 / 2 ^ k) - (N + 1) * ((1 / 2 ^ k) / (1 + 1 / 2 ^ k)) ≤ -255) :
    (1 + ENNReal.ofReal (1 / 2 ^ k) * q) ^ Q / (1 + ENNReal.ofReal (1 / 2 ^ k)) ^ (N + 1) ≤
      ENNReal.ofReal (Real.exp (-255)) := by
  set w : ℝ := 1 / 2 ^ k with hw
  have hw0 : 0 ≤ w := by positivity
  set qr := q.toReal with hqr
  have hq' : q = ENNReal.ofReal qr := (ENNReal.ofReal_toReal hq).symm
  have hqr0 : 0 ≤ qr := ENNReal.toReal_nonneg
  have hQqr : (Q : ℝ) * qr ≤ (X : ℝ) := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hQq
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by exact_mod_cast hX)] at h
    exact h
  have hnum' : (X : ℝ) * w - (N + 1) * (w / (1 + w)) ≤ -255 := by
    have := (Rat.cast_le (K := ℝ)).mpr hnum
    push_cast at this; rw [hw]; exact this
  have hnumE : (1 + ENNReal.ofReal w * q) ^ Q = ENNReal.ofReal ((1 + w * qr) ^ Q) := by
    rw [hq', ← ENNReal.ofReal_mul hw0, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add (by norm_num) (by positivity), ← ENNReal.ofReal_pow (by positivity)]
  have hnum_le : (1 + w * qr) ^ Q ≤ Real.exp (X * w) := by
    calc (1 + w * qr) ^ Q ≤ Real.exp (w * qr) ^ Q := by
          refine pow_le_pow_left₀ (by positivity) ?_ Q
          linarith [Real.add_one_le_exp (w * qr)]
      _ = Real.exp (Q * (w * qr)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (X * w) := by
          apply Real.exp_le_exp.mpr
          have : (Q : ℝ) * (w * qr) = (Q * qr) * w := by ring
          rw [this]; exact mul_le_mul_of_nonneg_right hQqr hw0
  have hden : (1 + ENNReal.ofReal w) ^ (N + 1) = ENNReal.ofReal ((1 + w) ^ (N + 1)) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) hw0, ← ENNReal.ofReal_pow (by positivity)]
  have hden_ge : Real.exp ((N + 1 : ℕ) * (w / (1 + w))) ≤ (1 + w) ^ (N + 1) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (exp_div_le_one_add hw0) _
  have hdpos : 0 < (1 + w) ^ (N + 1) := by positivity
  rw [hnumE, hden, ← ENNReal.ofReal_div_of_pos hdpos]
  apply ENNReal.ofReal_le_ofReal
  calc (1 + w * qr) ^ Q / (1 + w) ^ (N + 1)
      ≤ Real.exp (X * w) / Real.exp ((N + 1 : ℕ) * (w / (1 + w))) :=
        div_le_div₀ (Real.exp_pos _).le hnum_le (Real.exp_pos _) hden_ge
    _ = Real.exp (X * w - (N + 1 : ℕ) * (w / (1 + w))) := by rw [Real.exp_sub]
    _ ≤ Real.exp (-255) := by
        apply Real.exp_le_exp.mpr; push_cast; exact hnum'

/-- Tail of the early hits at the cap `N` of a window. -/
theorem tail_cap_le_w {α : Type} {mx : ProbComp α} {K : α → ℕ} {Q N k : ℕ} {q : ℝ≥0∞} {X : ℚ}
    (h : FMHyp mx K Q q) (hq : q ≠ ⊤) (hX : 0 ≤ X) (hQq : (Q : ℝ≥0∞) * q ≤ ofQ X)
    (hnum : X * (1 / 2 ^ k) - (N + 1) * ((1 / 2 ^ k) / (1 + 1 / 2 ^ k)) ≤ -255) :
    Pr[fun x => N < K x | mx] ≤ ofQ (1 / 2 ^ 367) := by
  refine ((tail_le_of_FM h (ENNReal.ofReal (1 / 2 ^ k)) ENNReal.ofReal_ne_top N).trans
    (cap_ratio_le_w Q N k q hq hX hQq hnum)).trans ?_
  unfold ofQ; apply ENNReal.ofReal_le_ofReal; push_cast; exact exp_neg255_le

theorem ofQ_add_le {x y : ℝ≥0∞} {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : x ≤ ofQ a) (hy : y ≤ ofQ b) : x + y ≤ ofQ (a + b) := by
  rw [ofQ_add ha hb]; exact add_le_add hx hy

/-- Taylor lower bound of `e^-y` of order `n` (`MatchSurv.exp_neg_ge`). -/
def LqN (n : ℕ) (y : ℚ) : ℚ :=
  ((∑ m ∈ Finset.range n, y ^ m / (m.factorial : ℚ)) + y ^ n * (n + 1) / ((n.factorial : ℚ) * n))⁻¹

theorem LqN_le {n : ℕ} (hn : 0 < n) {y : ℚ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : ((LqN n y : ℚ) : ℝ) ≤ Real.exp (-(y : ℝ)) := by
  have h := MatchSurv.exp_neg_ge (y := (y : ℝ)) (by exact_mod_cast h0) (by exact_mod_cast h1) hn
  have e : ((LqN n y : ℚ) : ℝ) = ((∑ m ∈ Finset.range n, (y : ℝ) ^ m / m.factorial) + (y : ℝ) ^ n * (n + 1) / (n.factorial * n))⁻¹ := by
    unfold LqN; push_cast; rfl
  rw [e]; exact h

end ShrincsGolfCandidate.KeyW.Security

namespace ShrincsGolfCandidate.J7
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Bgs4.Ext2899.R97 S2795.Cost
open S2769 S2769.Red
open S2795.Security (ofQ ofQ_mono)
open scoped ENNReal

theorem cov_mono {G D : Type} (P : Prm G D) (covered : List D → D → Prop)
    (hmono : ∀ (l1 l2 : List D) (g : D), (∀ y ∈ l1, y ∈ l2) → covered l1 g → covered l2 g)
    {l1 l2 : List D} (hsub : ∀ y ∈ l1, y ∈ l2) :
    cov P covered l1 ≤ cov P covered l2 := by
  unfold cov
  refine expectedValue_mono _ fun g => ?_
  by_cases h : covered l1 g
  · rw [ind_of h, ind_of (hmono l1 l2 g hsub h)]
  · rw [ind_of_not h]; exact bot_le

/-- `Cov2Hyp` is monotone in the early-cap length `N`: any bound at `N₂` holds at every `N₁ ≤ N₂`. -/
theorem cov2Hyp_mono {G D : Type} [DecidableEq G] (P : Prm G D) (covered : List D → D → Prop)
    (hmono : ∀ (l1 l2 : List D) (g : D), (∀ y ∈ l1, y ∈ l2) → covered l1 g → covered l2 g)
    {L N1 N2 : ℕ} (hN : N1 ≤ N2) {m : ℝ≥0∞}
    (hC2 : Cov2Hyp P covered L N2 m) :
    Cov2Hyp P covered L N1 m := by
  unfold Cov2Hyp at hC2 ⊢
  have hlen : L + N2 = (L + N1) + (N2 - N1) := by omega
  rw [hlen, ← ev_cat P (L + N1) (N2 - N1) (fun t => cov P covered t ^ 2)] at hC2
  refine le_trans ?_ hC2
  refine expectedValue_mono _ fun t1 => ?_
  rw [← ev_const (sampleList P.dist (N2 - N1)) (cov P covered t1 ^ 2)]
  refine expectedValue_mono _ fun t2 => ?_
  exact pow_le_pow_left' (cov_mono P covered hmono fun y hy => List.mem_append_left t2 hy) 2

/-- Universal trivial `Cov2Hyp` bound `1` valid for any tape length. -/
theorem cov2Hyp_one {G D : Type} (P : Prm G D) (covered : List D → D → Prop) (L N : ℕ) :
    Cov2Hyp P covered L N 1 := by
  unfold Cov2Hyp
  have h1 : ∀ t : List D, cov P covered t ^ 2 ≤ (1 : ℝ≥0∞) := fun t => by
    have hc : cov P covered t ≤ 1 := by
      unfold cov
      exact (expectedValue_mono _ fun _ => ind_le_one _).trans_eq (ev_const _ 1)
    calc cov P covered t ^ 2 ≤ (1 : ℝ≥0∞) ^ 2 := pow_le_pow_left' hc 2
      _ = 1 := one_pow 2
  exact (expectedValue_mono _ h1).trans_eq (ev_const _ 1)

/-- The numerators at the nine caps of the 91-bit row. Outside the table
use the full-cap bound up to the last cap and the probability bound beyond. -/
def secondNum : ℕ → ℕ
  | 1024 | 611382492 => 129
  | 2056437386 => 132
  | 5333738689 => 138
  | 12148001999 => 151
  | 23265933138 => 178
  | 39128479546 => 238
  | 55336026449 => 351
  | _ => Match2769.MN

def m2Cap (cap : ℕ) : ℚ :=
  if cap ≤ EARLY_CAPM then Match2769.m2C else 1

def m2Cap92 (cap : ℕ) : ℚ :=
  if cap ≤ EARLY_CAPM then secondNum cap / 100 / 2^168 else 1

theorem m2Cap92_nonneg (cap : ℕ) : 0 ≤ m2Cap92 cap := by
  unfold m2Cap92
  split <;> positivity

theorem m2Cap92_le (cap : ℕ) : m2Cap92 cap ≤ m2Cap cap := by
  have hn : secondNum cap ≤ Match2769.MN := by
    unfold secondNum
    split <;> decide
  unfold m2Cap92 m2Cap Match2769.m2C
  split <;> first | exact le_rfl | gcongr

theorem full_cap : m2Cap92 EARLY_CAPM = 589 / 100 / 2^168 := by decide +kernel

/-- Only the digest distribution enters the moment. The reference line
and the actual private stride may have different seed distributions. -/
def Moment (cap : ℕ) (weight : ℕ) (factor : ℝ≥0∞) : Prop :=
  ∀ {S : Finset HTPos} {P : J4.Params}, PkJ.DigestLaw S P → weight ≤ wgt S →
    Cov2Hyp P J3.rowCovered ShrincsGolf.LIFETIME cap (factor * ofQ (m2Cap92 cap))

structure Moments (cap : ℕ) : Prop where
  strong : Moment cap Match2769.Zm 1
  weak : Moment cap Match2769.Zw 5

theorem Moments.mono {a b : ℕ} (h : Moments b) (hab : a ≤ b)
    (hm : m2Cap92 b ≤ m2Cap92 a) : Moments a := by
  have step {M k} (p : Moment b M k) : Moment a M k := by
    intro S P hp hs
    exact (cov2Hyp_mono P J3.rowCovered J3.rowCovered_mono hab (p hp hs)).trans
      (mul_le_mul' le_rfl (ofQ_mono hm))
  exact ⟨step h.strong, step h.weak⟩

/-- Missing entries within the cap use monotonicity of the tape length. -/
theorem Moments.fallback (full : Moments EARLY_CAPM) {cap : ℕ}
    (h : secondNum cap = Match2769.MN) : Moments cap := by
  by_cases hc : cap ≤ EARLY_CAPM
  · apply full.mono hc
    rw [full_cap, m2Cap92, if_pos hc, h]
    exact le_rfl
  · have step {M : ℕ} {k : ℝ≥0∞} (hk : 1 ≤ k) : Moment cap M k := by
      intro S P _ _
      rw [m2Cap92, if_neg hc, show ofQ 1 = 1 by simp [ofQ], mul_one]
      exact (cov2Hyp_one P J3.rowCovered ShrincsGolf.LIFETIME cap).trans hk
    exact ⟨step le_rfl, step (by norm_num)⟩

section
variable {cap : ℕ} (moments : Moments cap)
include moments

theorem strong_cov2Hyp_cap92 {S : Finset HTPos} {P : J4.Params}
    (hp : PkJ.DigestLaw S P) (hs : Match2769.Zm ≤ wgt S) :
    Cov2Hyp P J3.rowCovered ShrincsGolf.LIFETIME cap (ofQ (m2Cap92 cap)) := by
  simpa only [one_mul] using moments.strong hp hs

theorem weak_cov2Hyp_cap92 {S : Finset HTPos} {P : J4.Params}
    (hp : PkJ.DigestLaw S P) (hs : Match2769.Zw ≤ wgt S) :
    Cov2Hyp P J3.rowCovered ShrincsGolf.LIFETIME cap (5 * ofQ (m2Cap92 cap)) :=
  moments.weak hp hs

end
end ShrincsGolfCandidate.J7
