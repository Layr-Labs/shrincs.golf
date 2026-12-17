import ShrincsGolfCandidate.Match.PkRootWeight
import ShrincsGolfCandidate.Match.SmHistory

namespace ShrincsGolfCandidate.J3
open ShrincsGolf S2769 S2769.Red
variable (w : Plant) (raw : CtrTab)

/-- An auditable family of terminal events on the recorded checks. A flag is evaluated exactly
when the new check is consed; signs, digest calls and repeated queries preserve the list. -/
noncomputable def checkFlag (B : List Check → Prop) (st : DetSt) (q : Query) (y : BitVec 256) : Bool := by
  classical exact decide (¬ B st.checks ∧ B ((st.sd, st.sw (wordsOf w.vals w.sr raw), q, y) :: st.checks))

end ShrincsGolfCandidate.J3

/-! The three root domains on the detached player's concrete check list. -/
namespace ShrincsGolfCandidate.J8
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open S2769 S2769.Scheme S2769.Red S2769.SaltCore
open S2769.Security (cE)
open Shared (checkMemo checkMemo_none)
open J3 (checkFlag)
open J4 (baseGuess)
open scoped ENNReal
open Classical

theorem pk_record_checks (w : Plant) (raw : CtrTab) (st : DetSt) (q : Query)
    (hmsg : hMsgFrameM q = none) (hmemo : checkMemo st q = none) (y : BitVec 256) :
    (st.record (wordsOf w.vals w.sr raw) q y).checks =
      (st.sd, st.sw (wordsOf w.vals w.sr raw), q, y) :: st.checks := by
  unfold DetSt.record
  rw [hmsg]
  dsimp only
  rw [if_neg (checkMemo_none hmemo)]

/-- Projecting away checks from other domains leaves the full root history intact. -/
theorem chainStateOf_filter (keep : Check → Bool)
    (hk : ∀ ch k, rootStage ch.2.2.1 = some k → keep ch = true) (xs : List Check) :
    chainStateOf (xs.filter keep) = chainStateOf xs := by
  induction xs with
  | nil => rfl
  | cons ch xs ih =>
    cases hs : rootStage ch.2.2.1 with
    | none => cases he : keep ch <;> simp [he, chainStateOf, hs, ih]
    | some k => simp [hk ch k hs, chainStateOf, hs, ih]

theorem rootWeight_step_record (w : Plant) (raw : CtrTab) {h : ℝ≥0∞}
    (hh : h ≠ ⊤) (hc : cE ≤ PkE.nS + h) (st : DetSt) (q : Query)
    (hmsg : hMsgFrameM q = none) (hmemo : checkMemo st q = none)
    {k : PkChain.ChainQuery} (hs : rootStage q = some k)
    (sv : ℝ≥0∞) (hsv : sv ≤ 1) :
    baseGuess w q + sv * (rootWeight w st.checks * (1 - h)) ≤
      PkE.nS + sv * expectedValue ($ᵗ BitVec 256) (fun y =>
        if checkFlag w raw (RootHit w) st q y then 0
        else rootWeight w (st.record (wordsOf w.vals w.sr raw) q y).checks) := by
  rw [(rootStage_price w raw hs).1]
  have H := PkChain.pkWeight_step (rootSpec w) hh hc (chainStateOf st.checks)
    k (root_fresh hs (checkMemo_none hmemo)) PkChain.zero_le_gCap sv hsv
  simpa only [pk_record_checks w raw st q hmsg hmemo, checkFlag, RootHit, rootWeight,
    chainStateOf, hs, PkChain.pkFlag, decide_eq_true_eq] using H

/-- All other factors may be carried unchanged through a root query. -/
theorem rootProduct_step (w : Plant) (raw : CtrTab) {h : ℝ≥0∞}
    (hh : h ≠ ⊤) (hc : cE ≤ PkE.nS + h) (st : DetSt) (q : Query)
    (hmsg : hMsgFrameM q = none) (hmemo : checkMemo st q = none)
    {k : PkChain.ChainQuery} (hs : rootStage q = some k)
    {g : ℝ≥0∞} (hg : g ≤ baseGuess w q)
    (W : List Check → ℝ≥0∞) (B : List Check → Prop)
    (hw : ∀ xs, W xs ≤ 1) (hz : ∀ xs, B xs → W xs = 0)
    (he : ∀ y, let xs := (st.record (wordsOf w.vals w.sr raw) q y).checks
               B xs = B st.checks ∧ W xs = W st.checks)
    (sv : ℝ≥0∞) (hsv : sv ≤ 1) :
    g + sv * ((W st.checks * rootWeight w st.checks) * (1 - h)) ≤
      PkE.nS + sv * expectedValue ($ᵗ BitVec 256) (fun y =>
        let xs := (st.record (wordsOf w.vals w.sr raw) q y).checks
        if checkFlag w raw (fun cs => B cs ∨ RootHit w cs) st q y then 0
        else W xs * rootWeight w xs) := by
  have H := PkChain.prodWeight_step_pk W B hw hz (rootSpec w) hh hc st.checks
    (chainStateOf st.checks) k (root_fresh hs (checkMemo_none hmemo))
    (hg.trans ((rootStage_price w raw hs).1.le.trans PkChain.zero_le_gCap)) sv hsv
  simp only [pk_record_checks w raw st q hmsg hmemo] at he
  simpa only [pk_record_checks w raw st q hmsg hmemo, checkFlag, RootHit, rootWeight,
    chainStateOf, hs, fun y => (he y).1, fun y => (he y).2, decide_eq_true_eq] using H

/-- The root branch of the J8 combined step preserves all ordinary output checks. -/
theorem outputPkWeight_step_root (w : Plant) (raw : CtrTab) {h : ℝ≥0∞}
    (hh : h ≠ ⊤) (hc : cE ≤ PkE.nS + h) (st : DetSt) (q : Query)
    (hmsg : hMsgFrameM q = none) (hmemo : checkMemo st q = none)
    {k : PkChain.ChainQuery} (hs : rootStage q = some k)
    (sv : ℝ≥0∞) (hsv : sv ≤ 1) :
    baseGuess w q + sv * (outputPkWeight w raw st.checks * (1 - h)) ≤
      PkE.nS + sv * expectedValue ($ᵗ BitVec 256) (fun y =>
        if checkFlag w raw (outputOrPkChecks w raw) st q y then 0
        else outputPkWeight w raw (st.record (wordsOf w.vals w.sr raw) q y).checks) := by
  refine rootProduct_step w raw hh hc st q hmsg hmemo hs le_rfl (outputWeight w raw)
    (J3.outputChecks w raw) (outputWeight_le_one w raw)
    (fun xs hx => by rw [outputWeight, if_pos hx]) ?_ sv hsv
  intro y
  rw [pk_record_checks w raw st q hmsg hmemo]
  exact rootStage_stable w raw _ _ _ hs y

/-- Lift the non-root transition to the recorded product. The non-root proof
only needs to handle calls outside the three root domains. -/
theorem outputPkWeight_step_record (w : Plant) (raw : CtrTab) {h : ℝ≥0∞}
    (hh : h ≠ ⊤) (hc : cE ≤ PkE.nS + h) (st : DetSt) (q : Query)
    (hmsg : hMsgFrameM q = none) (hmemo : checkMemo st q = none)
    (other : rootStage q = none → ∀ sv ≤ 1,
      baseGuess w q + sv * (outputWeight w raw st.checks * (1 - h)) ≤
        PkE.nS + sv * expectedValue ($ᵗ BitVec 256) (fun y =>
          if checkFlag w raw (J3.outputChecks w raw) st q y then 0
          else outputWeight w raw (st.record (wordsOf w.vals w.sr raw) q y).checks))
    (sv : ℝ≥0∞) (hsv : sv ≤ 1) :
    baseGuess w q + sv * (outputPkWeight w raw st.checks * (1 - h)) ≤
      PkE.nS + sv * expectedValue ($ᵗ BitVec 256) (fun y =>
        if checkFlag w raw (outputOrPkChecks w raw) st q y then 0
        else outputPkWeight w raw (st.record (wordsOf w.vals w.sr raw) q y).checks) := by
  cases hs : rootStage q with
  | some _ => exact outputPkWeight_step_root w raw hh hc st q hmsg hmemo hs sv hsv
  | none =>
    have ho := other hs
    simp only [pk_record_checks w raw st q hmsg hmemo] at ho ⊢
    exact outputPkWeight_step_cons w raw st.checks st.sd (st.sw (wordsOf w.vals w.sr raw)) q
      (checkMemo_none hmemo) hh hc (J4.baseGuess_le_nS w q) ho sv hsv

end ShrincsGolfCandidate.J8
