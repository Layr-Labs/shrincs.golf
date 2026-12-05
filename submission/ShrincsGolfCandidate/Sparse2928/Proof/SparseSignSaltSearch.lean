import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignSalt
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignDigestAgreement
namespace ShrincsGolfCandidate.Sparse2928.SignSalt
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3
open Rv RvCommon Requests OracleComp
noncomputable def saltSearch (sk : SecretKey) (m : Message) :
    OracleComp HashSpec (Option (Nat × SampleTape.Fields)) := do
  let seed ← Spec.queryH (_root_.Sparse2928.saltQ (sk.extractLsb' 0 128) m)
  SignDigestSearch.publicSearch m (_root_.Sparse2928.nonceOf seed) (_root_.Sparse2928.trialCount none) 0

theorem fixed (h : Hash) (i : Nat) (s : MachineState) (sk : SecretKey) (m : Message) (ready : Pre s sk m) :
    let prog:=saltSearch sk m
    ∃ out k c t, SignDigestSearch.publicResult out=evalWithAnswerFn h prog ∧
      Trace Images.signImage (fun _=>h) i s k c (Spec.hashCalls h prog) (Spec.hashCalls h prog) t ∧
      k≤8650*Spec.hashCalls h prog ∧ c≤8650*Spec.hashCalls h prog ∧
      Spec.hashCalls h prog≤1+2^25 ∧ SignDigestSearch.Post t out ∧
      ∃ v,Frame s v ∧ SignDigestSearch.Frame v t := by
  intro prog
  obtain ⟨k1,c1,v,hash,ka,ca,atLoop,regs,src,zero,cz,table,fr⟩:=issue (fun _=>h) i s sk m ready
  let seed:=h (_root_.Sparse2928.saltQ (sk.extractLsb' 0 128) m)
  let follow:=SignDigestSearch.publicSearch m (_root_.Sparse2928.nonceOf seed) (_root_.Sparse2928.trialCount none) 0
  obtain ⟨out,k2,c2,t,result,path,kb,cb,bound,frame,done⟩:=SignDigestSearch.physical h m (_root_.Sparse2928.nonceOf seed) v atLoop regs src table zero cz (i+1)
  have count : Spec.hashCalls h prog=1+Spec.hashCalls h follow := by
    unfold prog saltSearch;rw [Spec.hashCalls_bind];rfl
  have ev:evalWithAnswerFn h prog=evalWithAnswerFn h follow :=by
    unfold prog saltSearch;rw [evalWithAnswerFn_bind];rfl
  change k2≤8650*Spec.hashCalls h follow at kb
  change c2≤8650*Spec.hashCalls h follow at cb
  change Spec.hashCalls h follow≤2^25 at bound
  rw [count,ev]
  exact ⟨out,_,_,t,result,hash.trans path,by omega,by omega,by omega,done,v,fr,frame⟩
end ShrincsGolfCandidate.Sparse2928.SignSalt
#print axioms ShrincsGolfCandidate.Sparse2928.SignSalt.fixed
