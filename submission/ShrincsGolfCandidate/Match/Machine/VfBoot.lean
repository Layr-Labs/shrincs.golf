import ShrincsGolfCandidate.Match.Machine.Rod

namespace ShrincsGolfCandidate.S2769.Machine.Rodec

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

/-- One-instruction verifier entry: `jal ra, unpack_sig` with all tables already in memory. -/
theorem vf_rodec (s : MachineState) (hpc : s.pc = 0x1000#64) (hsp : s.getReg .x2 = BitVec.ofNat 64 RO_R0) (hin : VfTabsAt s) :
    ∃ t, Steps verifyImage s 1 1 t ∧ t.pc = VF_PC_unpack_sig ∧
      t.getReg .x1 = 0x1004#64 ∧ t.getReg .x2 = BitVec.ofNat 64 RO_R0 ∧ VfTabsAt t ∧
      (∀ a : Word, t.getMem a = s.getMem a) ∧
      RegsPreserved [.x1] s t := by
  have hfC : fetch verifyImage s = some (.base (.JAL .x1 0x9cc#21)) := by
    rw [CodeAt.fetch_at codeAt_VF_vf_start 0 0x1cd000ef#32 rfl s (by rw [hpc]; decide)]; rfl
  have h1 := Steps.of_jal_ra hfC
  set t := (s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 0x9cc#21) with ht
  have hr : RegsPreserved [.x1] s t := fun r hr => by
    rw [ht, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm (by simpa using hr))]
  have hm : ∀ a, t.getMem a = s.getMem a := fun a => by
    rw [ht, MachineState.getMem_setPC, MachineState.getMem_setReg]
  refine ⟨t, h1, ?_, ?_, (hr .x2 (by decide)).trans hsp, hin.of_getMem_eq fun a _ => hm a, hm, hr⟩
  · change s.pc + signExtend21 0x9cc#21 = VF_PC_unpack_sig
    rw [hpc]; decide
  · rw [ht, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc]; decide

end ShrincsGolfCandidate.S2769.Machine.Rodec
