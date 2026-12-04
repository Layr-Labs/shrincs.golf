import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignOwnerModel
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignRowTransitions
namespace ShrincsGolfCandidate.Sparse2928.SignOwnersRow
open ShrincsGolf OracleComp ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests PublicVerify PublicSign VerifyForestRows
def cost (r:Fin 11):Nat:=(SignOwnerConfig.count r).val*SignOwnerMeaning.price r
noncomputable def value (h:Hash) (sk:SecretKey) (co:DigestGate.Coordinates) (r:Fin 11) (src:Table):Table×List Label:=
  if a:r.val<10 then
    evalWithAnswerFn h (owners sk r (SampleTape.middleRow (SampleTape.expand co) ⟨r.val,a⟩) (SignOwnerConfig.count r).val (some src))
  else evalWithAnswerFn h (owners sk r (SampleTape.terminalRow (SampleTape.expand co)) (SignOwnerConfig.count r).val none)
def Contract:Prop:=∀ (h:Hash) (off:Nat) (s:MachineState) (sk:SecretKey) (co:DigestGate.Coordinates) (r:Fin 11) (src:Table),
  SignOwnerConfig.Base s sk co r src →
  s.getMem (SignRowConfig.slot 24)=0xffdffc → s.getMem (SignRowConfig.slot 32)=0xffdfd0 → s.getMem (SignRowConfig.slot 40)=0xffdfa4 →
  let result:=value h sk co r src
  ∃ t k c,Trace Images.signImage (fun _=>h) off s k c (cost r) (cost r) t ∧
    k≤160000*(SignOwnerConfig.count r).val ∧ c≤160000*(SignOwnerConfig.count r).val ∧
    SignRowAdvance.Input t r ∧ (∀ j:Fin 256,j.val<(SignOwnerConfig.count r).val→SignRowTransitions.openWord t j (result.1 j.val)) ∧
    result.2.length=depth r.val+1 ∧ SignGuardReduce.Slots s t (SignGuardIdeal.slice r True result.2) ∧
    (∀ a,SignOwnerConfig.lasting a→t.getMem a=s.getMem a)
end ShrincsGolfCandidate.Sparse2928.SignOwnersRow
