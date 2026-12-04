import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointPublicRun
import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointAccepted

namespace ShrincsGolfCandidate.Sparse2928.JointSecurity
open ShrincsGolf OracleComp OracleSpec V3.Requests V3.SparseBlindGame PublicSign PublicVerify
open V3.SecFinish (queryTrace)
variable {I : Type}
set_option maxHeartbeats 450000
set_option maxRecDepth 9000

/-- An arbitrary public hash computation has the literal planted response and a single
trace of registered inputs whenever its executed monitor remains clear. -/
theorem clear_hybrid {α : Type} (l : LowerWords) (u : UpperWords) (base : Hash) (key : Node)
    (past : I→SampleTape.Fields) (hist : List UpperSecurity.Issued) (p : M α) (s : State Site) (bad : Bool)
    (out : (α×State Site)×(V3.BlindCore.Record Site×Bool))
    (valid : Coherent registered (jointLow l u) (seedResidual key l u base) s)
    (sync : Synchronized past hist s.seen)
    (ran : out∈support ((simulateQ (V3.BlindCore.fixedMonitor (jointLow l u) (seedResidual key l u base))
      (publicHash (jointHigh l u) p s)).run (s.seen,bad))) (clear : out.2.2=false) :
    out.1.1=run (hybrid key l u base) p ∧
      KnownCalls (hybrid key l u base) (jointLow l u) past hist (queryTrace (hybrid key l u base) p) := by
  rw [as_reference]
  obtain ⟨answer,_,_,known⟩:=clear_hash_run (jointLow l u) (jointHigh l u) (seedResidual key l u base)
    past hist p s valid sync bad out ran clear
  exact ⟨answer,known⟩

private noncomputable def parsed (m : Message) (pk : PublicKey) : Option Wire.Decoded→M (Option Unit)
  | none=>pure none
  | some p=>verifyDecoded m pk p

theorem parse_program (m : Message) (pk : PublicKey) (s : Wire.Signature) (p : Wire.Decoded)
    (dp : Wire.decodeNodes s=some p) : verify m pk s=verifyDecoded m pk p :=
  congrArg (parsed m pk) dp

theorem parse_accepted (h : Hash) (m : Message) (pk : PublicKey) (sig : Wire.Signature)
    (accepted : run h (verify m pk sig)=some ()) : ∃ p,Wire.decodeNodes sig=some p := by
  cases dp:Wire.decodeNodes sig with
  | some p=>exact ⟨p,rfl⟩
  | none=>
    have e : verify m pk sig=(_:M (Option Unit)):=congrArg (parsed m pk) dp
    have impossible : (none : Option Unit)=some ():=(congrArg (run h) e).symm.trans accepted
    cases impossible

/-- A clear, successful run of the actual byte verifier gives canonical row openings, all
60 genuine forest wires, and the registered disclosure condition billed by the finite bound. -/
theorem monitored_facts (l : LowerWords) (u : UpperWords) (base : Hash) (sk : SecretKey)
    (past : I→SampleTape.Fields) (hist : List UpperSecurity.Issued) (m : Message) (sig : Wire.Signature)
    (h : Hash) (hh : h=hybrid (Frames.seed sk) l u base) (pk : PublicKey) (key : pk=run h (PublicKeygen.keygen sk))
    (s : State Site) (bad : Bool) (out : (Option Unit×State Site)×(V3.BlindCore.Record Site×Bool))
    (valid : Coherent registered (jointLow l u) (seedResidual (Frames.seed sk) l u base) s)
    (sync : Synchronized past hist s.seen)
    (ran : out∈support ((simulateQ (V3.BlindCore.fixedMonitor (jointLow l u) (seedResidual (Frames.seed sk) l u base))
      (publicHash (jointHigh l u) (verify m pk sig) s)).run (s.seen,bad)))
    (clear : out.2.2=false) (yes : out.1.1=some ())
    (recorded : UpperSecurity.Recorded (UpperSecurity.signedTable h sk) hist)
    (word : ∀q∈queryTrace h (verify m pk sig),¬UpperSecurity.WordThreat h sk q) :
    ∃p,Wire.decodeNodes sig=some p ∧ ∃t,SampleTape.decode (h (UpperSecurity.msgQuery m p))=some t ∧
      ActualRows h sk t p ∧ ActualLower h sk t p ∧ SampleTape.registeredRoute past t := by
  obtain ⟨value,known⟩:=clear_hybrid l u base (Frames.seed sk) past hist (verify m pk sig) s bad out valid sync ran clear
  rw [←hh] at value known
  have accepted:=value.symm.trans yes
  obtain ⟨p,dp⟩:=parse_accepted h m pk sig accepted
  have eqn:=parse_program m pk sig p dp
  rw [eqn] at accepted known word
  refine ⟨p,dp,?_⟩
  rw [key] at accepted known word
  exact accepted_facts l u base sk hist past m p h hh (upper_clear h l u past hist _ known) recorded word
    (lower_clear h l u past hist _ known) accepted

/-- The exact old-wire alternative from one successful monitored acceptance. -/
theorem facts_replay (h : Hash) (sk : SecretKey) (m oldM : Message) (s oldS : Wire.Signature)
    (p p' : Wire.Decoded) (parsedNow : Wire.decodeNodes s=some p) (parsedOld : Wire.decodeNodes oldS=some p')
    (i : Nat) (inPrefix : i≤p'.forest.toNat)
    (sameAddress : UpperSecurity.msgQuery m p=_root_.Sparse2928.digestQ i p'.nonce oldM)
    (issued : run h (sign sk oldM)=some oldS) (past : I→SampleTape.Fields)
    (facts : ∃t,SampleTape.decode (h (UpperSecurity.msgQuery m p))=some t ∧
      ActualRows h sk t p ∧ ActualLower h sk t p ∧ SampleTape.registeredRoute past t) : m=oldM ∧ s=oldS := by
  obtain ⟨t,dec,rows,fore,_⟩:=facts
  exact replay_from_facts h sk m oldM s oldS p p' parsedNow parsedOld t i inPrefix sameAddress issued dec rows fore

end ShrincsGolfCandidate.Sparse2928.JointSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.JointSecurity.monitored_facts
#print axioms ShrincsGolfCandidate.Sparse2928.JointSecurity.facts_replay
