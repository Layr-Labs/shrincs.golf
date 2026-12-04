import ShrincsGolfCandidate.Wct5.BipIdealPrograms
import ShrincsGolfCandidate.Wct5.BipFilteredBudget
import ShrincsGolfCandidate.Wct5.BipMoment
import ShrincsGolfCandidate.Wct5.Machine.Images

namespace ShrincsGolfCandidate.Wct5.BipAssemble
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Wct5
open Scheme Security.FiniteTable Machine.Images BipIdeal
set_option backward.isDefEq.respectTransparency false

/-- Key generation reads and returns the same fixed-size objects at both wire sizes. -/
theorem keygen_same (sk : SecretKey) : bipSubmission.run .keygen sk = submission.run .keygen sk := rfl

theorem assemble
    (secure : IdealSecure programs)
    (out : ∀ (h : Hash) (p : Program) (x : Input bipSubmission.sizes p),
      (evalWithAnswerFn h (bipSubmission.run p x)).output = evalWithAnswerFn h (programs p x))
    (raw : ∀ (h : Hash) (p : Program) (x : Input bipSubmission.sizes p),
      calls h (programs p x) ≤ calls h (bipSubmission.run p x))
    (kb : ∀ (h : Hash) sk, (evalWithAnswerFn h (bipSubmission.run .keygen sk)).compressions =
      compBlocks h (keygenIdeal sk))
    (sb : ∀ (h : Hash) x, (evalWithAnswerFn h (bipSubmission.run .sign x)).compressions =
      compBlocks h (signIdeal x))
    (vb : bipSubmission.VerificationCompressionLimit)
    (cycles : bipSubmission.VerificationCycles 684600)
    (term : bipSubmission.Termination) : ShrincsGolf.Certificate bipSubmission 684600 := by
  have key (h : Hash) (sk : SecretKey) : ∃ pk, evalWithAnswerFn h (keygenIdeal sk) = some pk := by
    unfold keygenIdeal
    rw [evalWithAnswerFn_bind]
    rcases evalWithAnswerFn h (treehashM false (skSeedOf sk) 4 0 none none (htHeight 4) 0) with ⟨r,a,s⟩
    exact ⟨r.extractLsb' 0 128,rfl⟩
  refine ⟨bip_admission,?_,?_,cycles,by decide,vb,security_of_ideal secure out raw,term⟩
  · apply BipFilteredBudget.completeness
    rintro h sk msg ⟨p,_,_,small,signed⟩
    obtain ⟨pk,keyed⟩ := key h sk
    have accepted := honest_correct h sk msg pk (encodeSig p) keyed signed
    have fits := fits_of_accepted h msg pk _ p (decodeSig_encodeSig p) accepted small
    obtain ⟨short,pack⟩ := Option.isSome_iff_exists.mp ((BipWire.pack_isSome_iff _).mpr fits)
    have unpack := BipWire.expand_pack pack
    have kg := (out h .keygen sk).trans keyed
    have sg := out h .sign (sk,msg)
    have vr := out h .verify (msg,pk,short)
    rw [eval_sign,signed] at sg
    change _ = BipWire.pack (encodeSig p) at sg
    rw [pack] at sg
    rw [verify_def,unpack] at vr
    change _ = evalWithAnswerFn h (verifyIdeal (msg,pk,encodeSig p)) at vr
    rw [accepted] at vr
    simp only [Submission.honest,evalWithAnswerFn_bind,kg,sg,vr,evalWithAnswerFn_pure]
    rfl
  · apply BipFilteredBudget.compressionBudgets_of_run_counts
    · intro h sk
      obtain ⟨pk,keyed⟩ := key h sk
      rw [(out h .keygen sk).trans keyed]
      rfl
    · exact fun h sk => (kb h sk).trans (compBlocks_keygenIdeal h sk)
    · exact fun h sk msg => sb h (sk,msg)

end ShrincsGolfCandidate.Wct5.BipAssemble
