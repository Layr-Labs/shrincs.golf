-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.S2795.Pos
import ShrincsGolfCandidate.Bgs4.Ext2899.DetFMBridge2899

/-!
# Cost of the detached digest game, and the early-hit tail for 97-bit salts (`Cost.lean`)

Port of sections 1 and 2 of `MaxFormClosure.lean` of the 2,803 entry. Complete.
-/

namespace ShrincsGolfCandidate.S2795.Cost

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail
open scoped BigOperators ENNReal

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 1000
set_option linter.unusedSectionVars false

/-! ### 1. Generic `R97` Refined Cost (`runO`, `detGameO`, `detBadH`, `r97Cost`) -/

section RefinedCost

variable {G Msg D : Type} [DecidableEq G] [DecidableEq Msg]

/-- `R97.run`, also returning the number of executed `other` steps. -/
def runO (P : Prm G D) : Adv G Msg D → Nat → Nat → St G Msg D → ProbComp (St G Msg D × Nat)
  | .done, _, _, s => pure (s, 0)
  | .hq r m k, rem, srem, s =>
      match rem with
      | 0 => pure (s, 0)
      | rem' + 1 => hqStep P r m s >>= fun p => runO P (k p.1) rem' srem p.2
  | .sign m k, rem, srem, s =>
      match rem, srem with
      | rem' + 1, srem' + 1 => signStep P m s >>= fun p => runO P (k p.1) rem' srem' p.2
      | _, _ => pure (s, 0)
  | .other k, rem, srem, s =>
      match rem with
      | 0 => pure (s, 0)
      | rem' + 1 => otherStep P s >>= fun s' => runO P k rem' srem s' >>= fun p => pure (p.1, p.2 + 1)

theorem runO_fst (P : Prm G D) :
    ∀ (adv : Adv G Msg D) (rem srem : Nat) (s : St G Msg D),
      (runO P adv rem srem s >>= fun p => pure p.1) = run P adv rem srem s := by
  intro adv
  induction adv with
  | done => intro rem srem s; simp [runO, run]
  | hq r m k ih =>
    intro rem srem s
    cases rem with
    | zero => simp [runO, run]
    | succ rem =>
      simp only [runO, run, bind_assoc]
      congr 1; funext p; exact ih p.1 rem srem p.2
  | sign m k ih =>
    intro rem srem s
    cases rem with
    | zero => simp [runO, run]
    | succ rem =>
      cases srem with
      | zero => simp [runO, run]
      | succ srem =>
        simp only [runO, run, bind_assoc]
        congr 1; funext p; exact ih p.1 rem srem p.2
  | other k ih =>
    intro rem srem s
    cases rem with
    | zero => simp [runO, run]
    | succ rem =>
      simp only [runO, run, bind_assoc, pure_bind]
      congr 1; funext s'; exact ih rem srem s'

def detGameO (P : Prm G D) (adv : Adv G Msg D) (Q L : Nat) : ProbComp (Core G Msg D × Nat) :=
  runO P adv Q L (initSt [] []) >>= fun p => pure (p.1.core, p.2)

theorem detGame_eq_detGameO (P : Prm G D) (adv : Adv G Msg D) (Q L : Nat) :
    detGame P adv Q L = detGameO P adv Q L >>= fun p => pure p.1 := by
  unfold detGame detGameO
  rw [← runO_fst P adv Q L (initSt [] [])]
  simp only [bind_assoc, pure_bind]

/-- The `H_msg`-only bad event of the detached game. -/
def detBadH (covered : List D → D → Prop) (c : Core G Msg D) : Prop :=
  ∃ e ∈ advSeen c, ¬ isHonestSig c e.1 e.2.1 e.2.2 ∧ covered c.sd e.2.2

/-- Total cost seam: `Pr[detBadH] + cc · E[#other]`. -/
noncomputable def r97Cost (P : Prm G D) (covered : List D → D → Prop) (cc : ℝ≥0∞)
    (adv : Adv G Msg D) (Q L : Nat) : ℝ≥0∞ :=
  Pr[detBadH covered | detGame P adv Q L] +
    cc * expectedValue (detGameO P adv Q L) (fun p => (p.2 : ℝ≥0∞))

theorem detBadH_imp (covered : List D → D → Prop)
    (hmono : ∀ (l1 l2 : List D) (g : D), (∀ y ∈ l1, y ∈ l2) → covered l1 g → covered l2 g)
    {base0 early0 : List D} {srem : Nat} {s : St G Msg D} (hI : Inv base0 early0 srem s)
    (hK : s.core.early.length ≤ early0.length) (hbad : detBadH covered s.core) :
    (∃ e ∈ s.core.tag3, covered (base0 ++ early0) e.2.2) ∨
      ∃ k, k < s.core.early.length ∧ Xk covered base0 early0 k := by
  let s' : St G Msg D := ⟨{ s.core with otherBad := false }, s.bRest, s.eRest⟩
  have hI' : Inv base0 early0 srem s' :=
    ⟨⟨hI.core.hsd, hI.core.hmst, hI.core.hrev⟩, hI.hbase, hI.hsrem, hI.hrest, hI.hval⟩
  rcases detBad_imp covered hmono hI' hK (Or.inr hbad) with h | h | h
  · exact absurd h (by simp [s'])
  · exact Or.inl h
  · exact Or.inr h

end RefinedCost

/-! ### 2. `R = 97` Early-Hit Chernoff Tail (`N = 2^31 + 2^20`, `w = 1/2048`, `Q·q ≤ 2^31`) -/

theorem exp_w_le_r97 : Real.exp (1 / 2048 - (1 / 2048) ^ 2 / 2) ≤ 1 + 1 / 2048 := by
  set x : ℝ := 1 / 2048 - (1 / 2048) ^ 2 / 2 with hx
  have hx0 : 0 ≤ x := by rw [hx]; norm_num
  have hx1 : |x| ≤ 1 := by rw [abs_of_nonneg hx0, hx]; norm_num
  have hb := Real.exp_bound hx1 (n := 3) (by norm_num)
  have hb' := (abs_sub_le_iff.mp hb).1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, abs_of_nonneg hx0] at hb'
  norm_num at hb'
  rw [hx]; norm_num; linarith

theorem cap_ratio_le_r97 (Q : ℕ) (q : ℝ≥0∞) (hq : q ≠ ⊤) (hQq : (Q : ℝ≥0∞) * q ≤ 2 ^ 31) :
    (1 + ENNReal.ofReal (1 / 2048) * q) ^ Q / (1 + ENNReal.ofReal (1 / 2048)) ^ (EARLY_CAP + 1) ≤
      ENNReal.ofReal (Real.exp (-255)) := by
  set qr := q.toReal with hqr
  have hq' : q = ENNReal.ofReal qr := (ENNReal.ofReal_toReal hq).symm
  have hqr0 : 0 ≤ qr := ENNReal.toReal_nonneg
  have hQqr : (Q : ℝ) * qr ≤ 2 ^ 31 := by
    have h := ENNReal.toReal_mono (by norm_num) hQq
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h
    simpa using h
  set n : ℕ := EARLY_CAP + 1 with hn
  have hnum : (1 + ENNReal.ofReal (1 / 2048) * q) ^ Q = ENNReal.ofReal ((1 + qr / 2048) ^ Q) := by
    rw [hq', ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add (by norm_num) (by positivity), ← ENNReal.ofReal_pow (by positivity)]
    congr 2; ring
  have hnum_le : (1 + qr / 2048) ^ Q ≤ Real.exp (2 ^ 20) := by
    calc (1 + qr / 2048) ^ Q ≤ Real.exp (qr / 2048) ^ Q := by
          refine pow_le_pow_left₀ (by positivity) ?_ Q
          linarith [Real.add_one_le_exp (qr / 2048)]
      _ = Real.exp (Q * (qr / 2048)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (2 ^ 20) := by apply Real.exp_le_exp.mpr; nlinarith
  have hden : (1 + ENNReal.ofReal (1 / 2048)) ^ n = ENNReal.ofReal ((1 + 1 / 2048) ^ n) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_pow (by norm_num)]
  have hden_ge : Real.exp (n * (1 / 2048 - (1 / 2048) ^ 2 / 2)) ≤ (1 + 1 / 2048) ^ n := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le exp_w_le_r97 n
  have hdpos : 0 < ((1 : ℝ) + 1 / 2048) ^ n := by positivity
  rw [hnum, hden, ← ENNReal.ofReal_div_of_pos hdpos]
  apply ENNReal.ofReal_le_ofReal
  calc (1 + qr / 2048) ^ Q / (1 + 1 / 2048) ^ n
      ≤ Real.exp (2 ^ 20) / Real.exp (n * (1 / 2048 - (1 / 2048) ^ 2 / 2)) :=
        div_le_div₀ (Real.exp_pos _).le hnum_le (Real.exp_pos _) hden_ge
    _ = Real.exp (2 ^ 20 - n * (1 / 2048 - (1 / 2048) ^ 2 / 2)) := by rw [Real.exp_sub]
    _ ≤ Real.exp (-255) := by
        apply Real.exp_le_exp.mpr
        rw [hn]; unfold EARLY_CAP; push_cast; norm_num

theorem tail_cap_le_r97 {α : Type} {mx : ProbComp α} {K : α → ℕ} {Q : ℕ} {q : ℝ≥0∞}
    (h : FMHyp mx K Q q) (hq : q ≠ ⊤) (hQq : (Q : ℝ≥0∞) * q ≤ 2 ^ 31) :
    Pr[fun x => EARLY_CAP < K x | mx] ≤ ENNReal.ofReal (Real.exp (-255)) :=
  (tail_le_of_FM h (ENNReal.ofReal (1 / 2048)) ENNReal.ofReal_ne_top EARLY_CAP).trans
    (cap_ratio_le_r97 Q q hq hQq)

/-- `DetFMHyp` at `G = ZMod (2^97)` (`R = 97`), `Msg = Message`, `Q ≤ 2^127`:
    rate `q = (2 - p) / 2^97 ≤ 2^-96`, `Q · q ≤ 2^31`. -/
theorem detFMHyp_r97 {D : Type} (P : Prm (ZMod (2 ^ 97)) D)
    (hline : ∀ r i, P.line r i = r + (i : ZMod (2 ^ 97)))
    (hr0 : ∀ r, Pr[= r | P.r0Dist] = ((2 : ℝ≥0∞) ^ 97)⁻¹)
    (adv : Adv (ZMod (2 ^ 97)) ShrincsGolf.Message D) (Q L : ℕ) (hQ : Q ≤ 2 ^ 127) :
    DetFMHyp P adv Q L ((2 - P.accProb) / 2 ^ 97) ∧
      (2 - P.accProb) / 2 ^ 97 ≠ ⊤ ∧
      (2 - P.accProb) / 2 ^ 97 ≤ ((2 : ℝ≥0∞) ^ 96)⁻¹ ∧
      (Q : ℝ≥0∞) * ((2 - P.accProb) / 2 ^ 97) ≤ 2 ^ 31 := by
  have hcardN : Fintype.card (ZMod (2 ^ 97)) = 2 ^ 97 := ZMod.card _
  have hcard : (Fintype.card (ZMod (2 ^ 97)) : ℝ≥0∞) = 2 ^ 97 := by
    rw [hcardN, Nat.cast_pow, Nat.cast_ofNat]
  have hq_le : (2 - P.accProb) / (2 : ℝ≥0∞) ^ 97 ≤ ((2 : ℝ≥0∞) ^ 96)⁻¹ := by
    calc (2 - P.accProb) / (2 : ℝ≥0∞) ^ 97
        ≤ 2 / (2 : ℝ≥0∞) ^ 97 := ENNReal.div_le_div_right tsub_le_self _
      _ = ((2 : ℝ≥0∞) ^ 96)⁻¹ := by
          rw [show (2 : ℝ≥0∞) ^ 97 = 2 * 2 ^ 96 by rw [← pow_succ'],
            ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
            mul_comm ((2 : ℝ≥0∞)⁻¹), mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
  have hq_top : (2 - P.accProb) / (2 : ℝ≥0∞) ^ 97 ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp) hq_le
  have hQq : (Q : ℝ≥0∞) * ((2 - P.accProb) / (2 : ℝ≥0∞) ^ 97) ≤ 2 ^ 31 := by
    calc (Q : ℝ≥0∞) * ((2 - P.accProb) / (2 : ℝ≥0∞) ^ 97)
        ≤ (2 : ℝ≥0∞) ^ 127 * ((2 : ℝ≥0∞) ^ 96)⁻¹ := mul_le_mul' (by exact_mod_cast hQ) hq_le
      _ = 2 ^ 31 := by
          rw [show (2 : ℝ≥0∞) ^ 127 = 2 ^ 31 * 2 ^ 96 by rw [← pow_add],
            mul_assoc, ENNReal.mul_inv_cancel (by positivity) (by simp), mul_one]
  refine ⟨?_, hq_top, hq_le, hQq⟩
  have hFM := detFMHyp_of_adaptiveEarlyHit P (1 : ZMod (2 ^ 97))
    (fun r i => by simpa using hline r i)
    (fun r => by rw [hr0 r, hcard]) adv Q L
  rwa [hcard] at hFM

end ShrincsGolfCandidate.S2795.Cost
