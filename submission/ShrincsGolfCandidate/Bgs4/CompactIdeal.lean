import ShrincsGolfCandidate.Bgs4.CompactWire
import ShrincsGolfCandidate.Bgs4.CompactProjection
import ShrincsGolfCandidate.Bgs4.Compact.Completeness

namespace ShrincsGolfCandidate.Bgs4.CompactIdeal
open ShrincsGolf OracleComp OracleSpec
open Scheme Security.FiniteTable
open scoped BigOperators

abbrev sizes : Sizes := ⟨2981⟩

/-- The public signing oracle packs successful signatures. The verifier expands
the submitted bytes once before running the original verification circuit. -/
def programs : Programs sizes :=
  CompactProjection.projected (L := bgs4Sizes) idealProgram CompactWire.pack CompactWire.expand

theorem ideal_secure (base : IdealSecure (sizes := bgs4Sizes) idealProgram) :
    IdealSecure programs :=
  CompactProjection.secure _ _ _ CompactWire.pack_expand base

theorem sign_output (h : Hash) (input : SecretKey × Message) :
    evalWithAnswerFn h (programs .sign input) =
      (evalWithAnswerFn h (signIdeal input)).map CompactWire.pack :=
  CompactProjection.eval_sign .. 

theorem sign_calls (h : Hash) (input : SecretKey × Message) :
    calls h (programs .sign input) = calls h (signIdeal input) :=
  calls_map h _ _

theorem verify_output (h : Hash) (msg : Message) (pk : PublicKey) (sig : CompactWire.Short) :
    evalWithAnswerFn h (programs .verify (msg,pk,sig)) =
      evalWithAnswerFn h (verifyIdeal (msg,pk,CompactWire.expand sig)) := rfl

abbrev GoodFits :=
  ∀ (p : ParsedSig), Encodable p → p.ctrFts.toNat < 2^25 →
    (∑ l, (p.ctrsHt l).toNat / CompactPath.width l) ≤ 12 → CompactWire.FitsRaw (encodeSig p)

open private evalWithAnswerFn_keygenIdeal_exists from ShrincsGolfCandidate.Bgs4.Budgets

theorem completeness_of_outputs (layout : Layout) (image : Program → Riscv.Image) (fits : GoodFits)
    (output : ∀ (h : Hash) (p : Program) (input : Input sizes p),
      (evalWithAnswerFn h ((Submission.mk sizes layout image).run p input)).output =
        evalWithAnswerFn h (programs p input)) :
    (Submission.mk sizes layout image).Completeness := by
  apply CompactBudget.completeness
  intro h sk msg good
  obtain ⟨p,enc,digest,sum,signed⟩ := good
  obtain ⟨pk,key⟩ := evalWithAnswerFn_keygenIdeal_exists h sk
  have kg := output h .keygen sk
  change _ = evalWithAnswerFn h (keygenIdeal sk) at kg
  rw [key] at kg
  have sg := output h .sign (sk,msg)
  rw [sign_output,signed,Option.map_some] at sg
  simp only [Submission.honest,evalWithAnswerFn_bind,kg,sg,evalWithAnswerFn_pure]
  change (evalWithAnswerFn h ((Submission.mk sizes layout image).run .verify
    (msg,pk,CompactWire.pack (encodeSig p)))).output.isSome = true
  have vf := output h .verify (msg,pk,CompactWire.pack (encodeSig p))
  rw [verify_output,CompactWire.expand_pack_of_fit _ (fits p enc digest sum),
    honest_correct h sk msg pk (encodeSig p) key signed] at vf
  exact congrArg Option.isSome vf

end ShrincsGolfCandidate.Bgs4.CompactIdeal
#print axioms ShrincsGolfCandidate.Bgs4.CompactIdeal.ideal_secure
#print axioms ShrincsGolfCandidate.Bgs4.CompactIdeal.completeness_of_outputs
