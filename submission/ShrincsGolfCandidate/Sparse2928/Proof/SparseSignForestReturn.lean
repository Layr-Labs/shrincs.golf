import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignControllerState
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignHtReturn
namespace ShrincsGolfCandidate.Sparse2928.SignForestReturn
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests
set_option maxHeartbeats 800000
set_option maxRecDepth 16000
shrincs_block read:=pathRun {} Images.signImage 0x2074 7 0x2058 (pin SymState.init .x2 0xffa9c0)
shrincs_block restore:=pathRun {} Images.signImage 0x20c4 20 0x2074 (pin (pin SymState.init .x2 0xffa9c0) .x13 0xffe0d8)
shrincs_block ret:=pathRun {} Images.signImage 0x293c 1 0x20c4 (pin SymState.init .x1 0x293c)
shrincs_block enter:=pathRun {} Images.signImage 0x295c 8 0x293c (pin SymState.init .x2 0xffdee0)

structure Input (s:MachineState) (pos:Position) (root:Node):Prop where
  pc:s.pc=0x2058
  sp:s.getReg .x2=0xffa9c0
  dst:s.getMem 0xffa9d0=0xffe0d8
  ra:s.getMem 0xffded8=0x293c
  position:s.getMem 0xffdf98=BitVec.ofNat 64 pos.val
  lo:s.getMem 0xffc498=root.1
  hi:s.getMem 0xffc4a0=root.2
  zero:s.getMem 0xffc4a8=0

structure Output (s t:MachineState) (pos:Position) (root:Node):Prop where
  header:SignController.Header t pos 0
  lo:t.getMem 0xffe0d8=root.1
  hi:t.getMem 0xffe0e0=root.2
  top:t.getMem 0xffe0e8=0
  frame(a:Word):SignHtReturn.outside a→t.getMem a=s.getMem a

theorem run (s:MachineState) (pos:Position) (root:Node) (h:Input s pos root):
    ∃ t, Steps Images.signImage s 36 36 t ∧ Output s t pos root:=by
  let u:=read.res.toState s
  have p:=path_steps read (s:=s) trivial (pin_entry (init_entry s h.pc) h.sp)
  have dst:u.getReg .x13=0xffe0d8:=h.dst
  let v:=restore.res.toState u
  have q:=path_steps restore (s:=u) trivial (pin_entry (pin_entry (init_entry u (by rfl)) (by rfl)) dst)
  have ra:v.getReg .x1=0x293c:=h.ra
  let w:=ret.res.toState v
  have z:=path_steps ret (s:=v) trivial (pin_entry (init_entry v (by rfl)) ra)
  have e:=path_steps enter (s:=w) trivial (pin_entry (init_entry w (by rfl)) (by rfl))
  refine ⟨_,((p.trans q).trans z).trans e,⟨rfl,rfl,rfl,rfl,?_,rfl,rfl,rfl⟩,h.lo,h.hi,h.zero,?_⟩
  · change s.getMem 0xffdf98 = BitVec.ofNat 64 (pos.val / 1)
    simpa only [Nat.div_one] using h.position
  · intro a bound;exact result_frame_outside_constants restore.res u 0xffe0d8 0xffe0f0 a bound (by decide +kernel)
end ShrincsGolfCandidate.Sparse2928.SignForestReturn
#print axioms ShrincsGolfCandidate.Sparse2928.SignForestReturn.run
