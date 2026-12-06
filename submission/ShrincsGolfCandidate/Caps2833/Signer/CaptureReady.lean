import ShrincsGolfCandidate.Caps2833.Signer.SignLeafLeafReady
import ShrincsGolfCandidate.Caps2833.Signer.CaptureDigit

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.LeafBegin
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open private affected from ShrincsGolfCandidate.Caps2833.Signer.SignLeafLeafReady
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

theorem capture_ready (s:MachineState) (r:Bool) (k:Fin 4) (lf tree:Nat) (sel:Word)
    (a:Inputs s r k) (p:s.getReg .x17=0#64) (lfv:s.getReg .x13=.ofNat 64 lf)
    (tr:s.getReg .x14=.ofNat 64 tree) (si:s.getReg .x15=sel) (chosen:sel=.ofNat 64 lf)
    (factor:s.getReg .x7=22193#64) (head:s.getReg .x8=.ofNat 64 (256*k.val+4096*lf)) :
    Private.Capturing (ready s r k) k.val lf tree (Pool.base r k lf) (params r k.val).len (capSrc r k) ∧
    (ready s r k).getReg .x30=0#64 :=by
  let t:=picked s r k
  have keep(q:Reg)(h:q∉affected):t.getReg q=s.getReg q:=unchanged s r k q h
  have sp:t.getReg .x2=Chain.sp:=(keep _ (by decide)).trans a.stack
  have leafAt:t.getReg .x13=.ofNat 64 lf:=(keep _ (by decide)).trans lfv
  have selection:t.getReg .x15=sel:=(keep _ (by decide)).trans si
  have atHead:t.getReg .x8=.ofNat 64 (256*k.val+4096*lf):=(keep _ (by decide)).trans head
  have off:(b238c (b235c t)).getReg .x8=.ofNat 64 (24+256*k.val+4096*lf):=by
    change t.getReg .x8+BitVec.ofNat 64 24=_
    rw [atHead,←BitVec.ofNat_add];apply congrArg (BitVec.ofNat 64);omega
  have endsp:(b238c (b235c t)).getReg .x31=Chain.sp+480#64:=congrArg (·+480#64) sp
  have output:(b238c (b235c t)).getReg .x23=DigitStore.src:=congrArg (·+32#64) sp
  refine ⟨⟨sp,endsp,?_,rfl,rfl,rfl,(keep _ (by decide)).trans factor,rfl,off,(keep _ (by decide)).trans tr,
    leaf_pool s r k lf a lfv,rfl,rfl,(keep _ (by decide)).trans p,output,(keep _ (by decide)).trans a.length,
    src t r k ((keep _ (by decide)).trans a.route) ((keep _ (by decide)).trans a.layerId)⟩,rfl⟩
  simpa only [if_pos chosen] using capture_mark t _ _ leafAt selection

#check capture_ready
end ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.LeafBegin
