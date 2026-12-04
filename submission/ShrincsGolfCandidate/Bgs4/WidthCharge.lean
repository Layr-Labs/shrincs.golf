import ShrincsGolfCandidate.Bgs4.WidthTranslate
import ShrincsGolfCandidate.Bgs4.WidthCodecOracle
import ShrincsGolfCandidate.Bgs4.WidthQueryCredit

namespace ShrincsGolfCandidate.Bgs4.WidthTranslate
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Security Security.FiniteTable

theorem sign_credit (h : Hash) (sk : SecretKey) (m : Message) :
    1 + calls h (post WidthPublic.reconstruct m (evalWithAnswerFn h (WidthFull.projectedProgram .sign (sk,m)))) ≤
      calls h (WidthPublic.programs .sign (sk,m)) := by
  change 1+calls h (post WidthPublic.reconstruct m (evalWithAnswerFn h (WidthProjected.sign (sk,m)))) ≤
    calls h (WidthPublic.sign (sk,m))
  cases hs : evalWithAnswerFn h (WidthProjected.sign (sk,m)) with
  | none => exact WidthQueryCredit.sign_pos h sk m
  | some w =>
    have hl := WidthQueryCredit.sign h sk m w hs
    have hr := WidthPublic.reconstruct_calls h m w
    change 1+calls h (WidthPublic.reconstruct m w) ≤ _
    omega

theorem verify_cost (h : Hash) (m : Message) (pk : PublicKey) (w : Long) :
    calls h (WidthFull.projectedProgram .verify (m,pk,w)) ≤ 2441 :=
  (WidthPublic.calls_le_blocks h (WidthProjected.verify (m,pk,w))).trans (WidthProjected.verify_blocks h _)

end ShrincsGolfCandidate.Bgs4.WidthTranslate
