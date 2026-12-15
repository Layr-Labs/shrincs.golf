import ShrincsGolfCandidate.Match.J4Guess

namespace ShrincsGolfCandidate.J8
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open S2769.SaltCore S2769 S2769.Scheme S2769.Red
open S2769.Security (cE)
open J4 (baseGuess baseGuess_seen baseGuess_le_nS outBound output_le_outBound
  baseGuess_add_outBound_le_cE)
open scoped ENNReal
open Shared (checkMemo)
open J3 (checkFlag outputChecks)
open Classical

/-- Single-call leaves and the three-stage root use the same hazard. -/
theorem outputPkWeight_step (w : Plant) (raw : CtrTab) {h : ℝ≥0∞}
    (hh : h ≠ ⊤) (hc : cE ≤ PkE.nS + h) (st : DetSt) (q : Query)
    (hd : hMsgFrameM q = none) (hm : checkMemo st q = none)
    (sv : ℝ≥0∞) (hsv : sv ≤ 1) :
    baseGuess w q + sv * (outputPkWeight w raw st.checks * (1 - h)) ≤
      PkE.nS + sv * expectedValue ($ᵗ BitVec 256) (fun y =>
        if checkFlag w raw (outputOrPkChecks w raw) st q y then 0
        else outputPkWeight w raw (st.record (wordsOf w.vals w.sr raw) q y).checks) := by
  refine outputPkWeight_step_record w raw hh hc st q hd hm ?_ sv hsv
  intro _ s hs
  by_cases old : outputChecks w raw st.checks
  · rw [outputWeight, if_pos old]
    exact step_zero (baseGuess_le_nS w q)
  rw [outputWeight, if_neg old]
  refine step_scaled le_rfl hs hh (baseGuess_le_nS w q)
    ((baseGuess_add_outBound_le_cE w q).trans hc) ?_
  rw [mul_one]
  refine (pr_split_prop ($ᵗ BitVec 256) (J3.Output w raw q)).symm.le.trans
    (add_le_add (expectedValue_mono _ ?_) (output_le_outBound w raw q))
  intro y
  rw [pk_record_checks w raw st q hd hm y]
  by_cases hy : J3.Output w raw q y
  · rw [if_pos hy]; exact bot_le
  have hn : ¬ outputChecks w raw ((st.sd, st.sw (wordsOf w.vals w.sr raw),q,y)::st.checks) := by
    rintro ⟨ch,hc,hit⟩
    rcases List.mem_cons.mp hc with rfl|hc
    · exact hy hit
    · exact old ⟨ch,hc,hit⟩
  simp [checkFlag, outputWeight, hy, hn]

end ShrincsGolfCandidate.J8
