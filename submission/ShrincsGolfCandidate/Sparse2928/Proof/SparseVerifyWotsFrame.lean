import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyWotsHighStart
import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyWotsExit
import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyWotsRequest
namespace ShrincsGolfCandidate.Sparse2928.VerifyWotsFrame
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon
open VerifyWotsDigitStep VerifyWotsBodies VerifyWotsLoops VerifyWotsExit

set_option maxHeartbeats 1600000
set_option maxRecDepth 15000

theorem trans {s t u:MachineState} (h : Saved s t) (i:Saved t u) : Saved s u :=
  fun r hr => (i r hr).trans (h r hr)

theorem lo (s : MachineState) (l : Fin 4) : Saved s ((VerifyWotsStart.prog l).toState s) := by
  intro r h;simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases l <;> rfl

theorem hi (s : MachineState) (l : Fin 4) : Saved s ((VerifyWotsHighStart.highProg l).toState s) := by
  intro r h;simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases l <;> rfl

theorem loop {s t:MachineState} {mode:Bool} (h:∀ r,keeps mode r→t.getReg r=s.getReg r) :
    Saved s t := by
  intro r hr;apply h;cases mode <;> cases r <;> simp [keeps] at *

theorem check {s t:MachineState} (h:∀ r:Reg, r≠.x14→t.getReg r=s.getReg r) : Saved s t := by
  intro r hr;apply h;cases r <;> first | decide | contradiction

theorem request (s : MachineState) (a : BitVec 256) :
    let t:=VerifyWotsBlocks.request.res.toState s
    let u:=writeHash t a
    Saved s u ∧ u.getReg .x1=s.getReg .x1 ∧ u.getMem 0xffea50 = a.extractLsb' 0 64 ∧
      u.getMem 0xffea58 = a.extractLsb' 64 64 ∧
      ∀ addr : Word, addr.toNat < 0xffea10 ∨ 0xffea70≤addr.toNat → u.getMem addr=s.getMem addr := by
  intro t u
  have lo := writeHash_words t a 0xffea50 rfl 0xffea50
  have hi := writeHash_words t a 0xffea50 rfl 0xffea58
  refine ⟨?_,rfl,lo,hi,?_⟩
  · intro r hr;rw [writeHash_reg];cases r <;> first | rfl | contradiction
  · intro addr h
    have bounds : addr.toNat < (0xffea50:Word).toNat ∨ (0xffea50:Word).toNat+24<addr.toNat := by
      change addr.toNat<0xffea50 ∨ 0xffea50+24<addr.toNat;omega
    exact (writeHash_frame_outside t a addr 0xffea50 rfl (by decide) bounds).trans
      (result_frame_outside_constants VerifyWotsBlocks.request.res s 0xffea10 0xffea70 addr h (by decide +kernel))

end ShrincsGolfCandidate.Sparse2928.VerifyWotsFrame
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyWotsFrame.request
