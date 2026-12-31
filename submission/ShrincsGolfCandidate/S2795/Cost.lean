import ShrincsGolfCandidate.S2795.Pos
import ShrincsGolfCandidate.Bgs4.Ext2899.DetFMBridge2899
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2795.Cost
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail
open scoped BigOperators ENNReal
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 1000
set_option linter.unusedSectionVars false
section RefinedCost
variable {G Msg D : Type} [DecidableEq G] [DecidableEq Msg]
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
noncomputable def phiH (covered : List D → D → Prop) (C : List D) (c : Core G Msg D) : ℝ≥0∞ :=
  (c.tag3.map fun e => ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind (covered C e.2.2)).sum
def detBadH (covered : List D → D → Prop) (c : Core G Msg D) : Prop :=
  ∃ e ∈ advSeen c, ¬ isHonestSig c e.1 e.2.1 e.2.2 ∧ covered c.sd e.2.2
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
theorem exp_w_le_r97 : Real.exp (1 / 2048 - (1 / 2048) ^ 2 / 2) ≤ 1 + 1 / 2048 := by
  set x : ℝ := 1 / 2048 - (1 / 2048) ^ 2 / 2 with hx
  have hx0 : 0 ≤ x := by rw [hx]; norm_num
  have hx1 : |x| ≤ 1 := by rw [abs_of_nonneg hx0, hx]; norm_num
  have hb := Real.exp_bound hx1 (n := 3) (by norm_num)
  have hb' := (abs_sub_le_iff.mp hb).1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, abs_of_nonneg hx0] at hb'
  norm_num at hb'
  rw [hx]; norm_num; linarith
end ShrincsGolfCandidate.S2795.Cost
