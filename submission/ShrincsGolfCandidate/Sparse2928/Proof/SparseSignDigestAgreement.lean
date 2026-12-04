import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignDigestSearch
namespace ShrincsGolfCandidate.Sparse2928.SignDigestSearch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3
open Rv RvCommon Requests OracleComp SignDigestCommon SignDecodeDivWord
noncomputable def publicResult := Option.map (fun (z : Nat×DigestGate.Coordinates)=> (z.1,SampleTape.expand z.2))
noncomputable def publicSearch (m : Message) (r : BitVec 128) (fuel start : Nat) :=
  PublicSign.search (fun c=>_root_.Sparse2928.digestQ c r m) SampleTape.decode fuel start

theorem fixed (h : Hash) (m : Message) (r : BitVec 128) (fuel i n : Nat) :
    let v:=scan (fun _=>h) m r i n fuel
    evalWithAnswerFn h (publicSearch m r fuel n)=publicResult v.1 ∧ Spec.hashCalls h (publicSearch m r fuel n)=v.2 := by
  induction fuel generalizing n i with
  | zero => exact ⟨rfl,rfl⟩
  | succ fuel ih =>
    let q:=_root_.Sparse2928.digestQ n r m
    have eq : publicSearch m r (fuel+1) n=Spec.queryH q >>= (fun a=>match SampleTape.decode a with
      | some value=>pure (some (n,value)) | none=>publicSearch m r fuel (n+1)) := by
      unfold publicSearch;rw [PublicSign.search];congr 1;funext a;cases SampleTape.decode a <;> rfl
    dsimp only
    rw [eq,evalWithAnswerFn_bind,Spec.hashCalls_bind,Spec.hashCalls_queryH]
    have qeval:evalWithAnswerFn h (Spec.queryH q)=h q :=rfl
    rw [qeval]
    cases hit:DigestGate.read (h q) with
    | none =>
      have hd:SampleTape.decode (h q)=none := by simp [SampleTape.decode,hit]
      have out : scan (fun _ => h) m r i n (fuel+1)=
          ((scan (fun _ => h) m r (i+1) (n+1) fuel).1,(scan (fun _ => h) m r (i+1) (n+1) fuel).2+1) := by
        rw [scan];change (match DigestGate.read (h q) with | some c => _ | none=>_)=_;rw [hit]
      rw [hd,out]
      obtain ⟨value,count⟩:=ih (i+1) (n+1)
      exact ⟨value,by dsimp only;omega⟩
    | some c =>
      have hd:SampleTape.decode (h q)=some (SampleTape.expand c) := by simp [SampleTape.decode,hit]
      have out : scan (fun _ => h) m r i n (fuel+1)=(some (n,c),1) := by
        rw [scan];change (match DigestGate.read (h q) with | some c => _ | none=>_)=_;rw [hit]
      rw [hd,out];exact ⟨rfl,rfl⟩

theorem physical (h : Hash) (m : Message) (r : BitVec 128) (s : MachineState) (pc:s.pc=0x28d0)
    (regs:Registers s) (src:Sources s m r) (table:SignDecodeData.Present s)
    (ctr:s.getReg .x11=0) (cmem:SignDigestTail.counter s 0) (i : Nat) :
    let search:=publicSearch m r (_root_.Sparse2928.trialCount none) 0
    ∃ out k cost t, publicResult out=evalWithAnswerFn h search ∧
      Trace Images.signImage (fun _=>h) i s k cost (Spec.hashCalls h search) (Spec.hashCalls h search) t ∧
      k≤8650*Spec.hashCalls h search ∧ cost≤8650*Spec.hashCalls h search ∧
      Spec.hashCalls h search≤2^25 ∧ Frame s t ∧ Post t out := by
  intro search
  obtain ⟨k,c,t,path,kb,cb,qb,frame,post⟩:=driver (fun _=>h) m r (2^25) i 0 s (by decide) (by decide) pc regs src table ctr cmem
  obtain ⟨value,count⟩:=fixed h m r (2^25) i 0
  change evalWithAnswerFn h search=_ at value
  change Spec.hashCalls h search=_ at count
  rw [← count] at path kb cb qb
  exact ⟨_,k,c,t,value.symm,path,kb,cb,qb,frame,post⟩
end ShrincsGolfCandidate.Sparse2928.SignDigestSearch
#print axioms ShrincsGolfCandidate.Sparse2928.SignDigestSearch.physical
