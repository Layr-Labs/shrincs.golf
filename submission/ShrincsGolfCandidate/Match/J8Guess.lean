import ShrincsGolfCandidate.Match.J4Guess

namespace ShrincsGolfCandidate.J8
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open S2769.SaltCore S2769 S2769.Scheme S2769.Red
open S2769.Security (cE)
open J4 (baseGuess baseGuess_seen baseGuess_le_nS outBound output_le_outBound
  baseGuess_add_outBound_le_cE)
open scoped ENNReal

def guessChecks (w : Plant) (checks : List Check) : Prop :=
  ∃ ch ∈ checks, J3.Guess w ch

theorem struck_split_j8 (w : Plant) (raw : CtrTab) (st : DetSt) :
    Struck w raw st ↔ J3.outputChecks w raw st.checks ∨ guessChecks w st.checks :=
  J3.struck_split w raw st

theorem mergeFrameR1_spec {q : Query} {k : MergeKeyR1} (hf : mergeFrameR1 q = some k)
    (w : Plant) (sd : List GoodDigest) (sw : Words) (y : BitVec 256) :
    baseGuess w q = PkE.nC ∧ (J3.Guess w (sd, sw, q, y) ↔
      MergeHiddenMatch (k.truth w) k.input (k.disc sd)) := by
  unfold mergeFrameR1 at hf
  split at hf
  · rename_i p r o x a b e
    split at hf
    · cases hf
      constructor
      · simp only [baseGuess, e]
      · simp only [J3.Guess, e]
        exact MergeKeyR1.match_iff
          ⟨p, r, ⟨child r.val o.val x.val, Red.child_lt o.isLt x.isLt⟩, smGroup r.val o.val x.val, a, b⟩
          sd sw w (.bgsMerge p r o x) rfl
    · cases hf
  · cases hf

/-- R1 price at the current digest history `sd` with exactly the earlier checks.
The signing words can be omitted by `MergeKeyR1.disclosed_iff`. -/
noncomputable def baseGuessR1 (w : Plant) (earlier : List Check) (sd : List GoodDigest)
    (q : Query) : ℝ≥0∞ :=
  match mergeFrameR1 q with
  | some k => k.charge earlier sd
  | none => baseGuess w q

theorem baseGuessR1_seen {sd : List GoodDigest} {sw : Words} {w0 w : Plant}
    (h : Seen sd sw w0 w) (earlier : List Check) (sd' : List GoodDigest) (q : Query) :
    baseGuessR1 w earlier sd' q = baseGuessR1 w0 earlier sd' q := by
  unfold baseGuessR1
  rw [baseGuess_seen h q]

theorem baseGuessR1_le_baseGuess (w : Plant) (earlier : List Check) (sd : List GoodDigest)
    (q : Query) : baseGuessR1 w earlier sd q ≤ baseGuess w q := by
  unfold baseGuessR1
  cases hf : mergeFrameR1 q with
  | none => exact le_rfl
  | some k =>
    rw [(mergeFrameR1_spec hf w sd (fun _ => none) 0).1]
    exact k.charge_le earlier sd

theorem baseGuessR1_add_outBound_le_cE (w : Plant) (earlier : List Check)
    (sd : List GoodDigest) (q : Query) :
    baseGuessR1 w earlier sd q + outBound w q ≤ cE :=
  (add_le_add (baseGuessR1_le_baseGuess w earlier sd q) le_rfl).trans
    (J4.baseGuess_add_outBound_le_cE w q)

theorem baseGuessR1_le_nS (w : Plant) (earlier : List Check) (sd : List GoodDigest)
    (q : Query) : baseGuessR1 w earlier sd q ≤ PkE.nS :=
  (baseGuessR1_le_baseGuess w earlier sd q).trans (J4.baseGuess_le_nS w q)

/-- Sum of R1 prices in the reverse chronological order of `DetSt.checks`. -/
noncomputable def guessSumR1 (w : Plant) : List Check → ℝ≥0∞
  | [] => 0
  | ch :: earlier => baseGuessR1 w earlier ch.1 ch.2.2.1 + guessSumR1 w earlier

theorem guessSumR1_seen {sd : List GoodDigest} {sw : Words} {w0 w : Plant}
    (h : Seen sd sw w0 w) (checks : List Check) :
    guessSumR1 w checks = guessSumR1 w0 checks := by
  induction checks with
  | nil => rfl
  | cons ch l ih => rw [guessSumR1, guessSumR1, baseGuessR1_seen h, ih]

noncomputable def priceR1 (w : Plant) (st : DetSt) (q : Query) : ℝ≥0∞ :=
  baseGuessR1 w st.checks st.sd q

end ShrincsGolfCandidate.J8
