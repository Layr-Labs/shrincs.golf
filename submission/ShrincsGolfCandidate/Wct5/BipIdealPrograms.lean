import ShrincsGolfCandidate.Wct5.BipWire
import ShrincsGolfCandidate.Wct5.BipHonest
import ShrincsGolfCandidate.Wct5.Security.BipPrograms

namespace ShrincsGolfCandidate.Wct5.BipIdeal
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Wct5 Scheme Security.FiniteTable
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 24000

def sizes : Sizes := ⟨3423⟩

def programs : Programs sizes :=
  PartialWire.BipPrograms idealProgram BipWire.pack BipWire.expand

@[simp] theorem eval_sign (h : Hash) (sk : SecretKey) (m : Message) :
    evalWithAnswerFn h (programs .sign (sk,m)) =
      (evalWithAnswerFn h (signIdeal (sk,m))).bind BipWire.pack := by
  change evalWithAnswerFn h (_ <$> signIdeal (sk,m)) = _
  rw [map_eq_pure_bind,evalWithAnswerFn_bind,evalWithAnswerFn_pure]

@[simp] theorem calls_sign (h : Hash) (sk : SecretKey) (m : Message) :
    calls h (programs .sign (sk,m)) = calls h (signIdeal (sk,m)) := calls_map ..

theorem verify_def (m : Message) (pk : PublicKey) (s : BipWire.Short) :
    programs .verify (m,pk,s) = match BipWire.expand s with
      | none => pure none
      | some w => verifyIdeal (m,pk,w) := by
  unfold programs
  rw [PartialWire.BipPrograms.eq_3]
  cases BipWire.expand s <;> rfl

theorem fits_of_accepted (h : Hash) (msg : Message) (pk : PublicKey) (w : BipWire.Old)
    (p : ParsedSig) (dec : decodeSig w=some p)
    (accept : evalWithAnswerFn h (verifyIdeal (msg,pk,w))=some ())
    (small : (∑ i : Fin 5,(p.ctrsHt i).toNat/65536)≤142) : BipWire.Fits w := by
  obtain ⟨z0,z1⟩ := BipHonest.accepted_zero h msg pk w p dec accept
  unfold decodeSig at dec
  injection dec with hp
  subst p
  dsimp only at z0 z1 small
  refine ⟨?_,?_,?_⟩
  · simpa only [BitVec.getLsbD_extractLsb',HI_BITS,OFF_HI,show decide (69<116)=true from rfl,Bool.true_and] using z0
  · simpa only [BitVec.getLsbD_extractLsb',HI_BITS,OFF_HI,show decide (81<116)=true from rfl,Bool.true_and] using z1
  · exact small

end ShrincsGolfCandidate.Wct5.BipIdeal
