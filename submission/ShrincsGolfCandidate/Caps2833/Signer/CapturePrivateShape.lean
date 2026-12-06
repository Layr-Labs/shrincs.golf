import ShrincsGolfCandidate.Caps2833.Signer.CapturePrivateStart
import ShrincsGolfCandidate.Caps2833.Signer.CaptureShape

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.Private
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.Caps2833.Verify ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.Chain ChainModel
open private first_stored from ShrincsGolfCandidate.Caps2833.Signer.CapturePrivateSetup
open private first_header from ShrincsGolfCandidate.Caps2833.Signer.SignLeafPrivate
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

theorem captured_shape (s : MachineState) (pc:s.pc=0x2410#64) (i : Fin 23552)
    (l lf tree : Nat) (ch : Fin 23) (n v : Nat) (w : CaptureWork s l lf tree ch) (src : SeedLoad.Source s i)
    (cap : (s.getWord32 (SeedLoad.capAddr s)).zeroExtend 64=BitVec.ofNat 64 n)
    (positive : 0<n) (small : n<70) (bound : v<Logical.ChainSize)
    (value : (s.getMem (SeedLoad.addr i),s.getMem (SeedLoad.addr i+8),s.getMem (SeedLoad.addr i+16))=nodeOf v) :
    SimRun signImage s (chainProgram l tree lf ch n 0 v) (36+30*n) (fun t ans fee=>
      t.pc=0x23c0#64 ∧ (t.getReg .x10,t.getReg .x12,t.getReg .x11)=nodeOf ans.last ∧
      ans.last<Logical.ChainSize ∧ SavingFrame t (.ofNat 64 tree) ∧ RegsPreserved clobbered (startCapture s) t ∧
      (∀ a,Outside a→¬region ch 1 n a→t.getMem a=(startCapture s).getMem a) ∧
      stored t ch 0 ans.path ∧ ans.path.length=n+1 ∧ (∀x∈ans.path,x<Logical.ChainSize) ∧ fee=⟨36+30*n,45+171*n,n,n⟩) := by
  obtain ⟨initialPart,inv,cell⟩:=start_chain s pc i l lf tree ch n v w src cap positive small bound value
  have body:=capture_shape l tree lf ch n 0 v (startCapture s) inv ch.isLt (by omega) bound
  apply (SimRun.steps_then initialPart body).conseq (by omega)
  rintro t ans fee ⟨_,⟨⟨loc,node,frame,keep,out,tail,rfl⟩,head,size,len,ranges⟩,_,rfl⟩ _
  refine ⟨loc,node,size,frame,keep,out,?_,len,ranges,by simp [ExecCost.add]⟩
  have first:=first_stored _ _ ch n v small cell out
  cases eq:ans.path with
  | nil=>simp [eq] at head
  | cons a xs=>simp [eq] at head;subst a;exact ⟨first,by simpa [eq] using tail⟩

#check captured_shape
end ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.Private
