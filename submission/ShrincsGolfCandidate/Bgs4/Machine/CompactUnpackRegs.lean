import ShrincsGolfCandidate.Bgs4.Machine.CompactUnpackModel
namespace ShrincsGolfCandidate.Bgs4.Machine.CompactCodec
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv Base CompactBlocks
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
theorem vr1_x12 (s : MachineState) : (vr1.res.toState s).getReg .x12 = s.getReg .x12 - amount4 (s.getReg .x12) := by rfl
theorem vr1_x13 (s : MachineState) : (vr1.res.toState s).getReg .x13 = bar4 (s.getReg .x12) := by rfl
theorem vr2_x12 (s : MachineState) : (vr2.res.toState s).getReg .x12 = s.getReg .x12 - amount3 (s.getReg .x12) := by rfl
theorem vr2_x13 (s : MachineState) : (vr2.res.toState s).getReg .x13 = bar3 (s.getReg .x12) := by rfl
theorem vr2_x19 (s : MachineState) : (vr2.res.toState s).getReg .x19 = (s.getReg .x13 + 18446744073709551615) - bar3 (s.getReg .x12) := by rfl
theorem vr3_x12 (s : MachineState) : (vr3.res.toState s).getReg .x12 = s.getReg .x12 - amount2 (s.getReg .x12) := by rfl
theorem vr3_x13 (s : MachineState) : (vr3.res.toState s).getReg .x13 = (bar2 (s.getReg .x12) + 18446744073709551615) - (s.getReg .x12 - amount2 (s.getReg .x12)) := by rfl
theorem vr3_x20 (s : MachineState) : (vr3.res.toState s).getReg .x20 = (s.getReg .x13 + 18446744073709551615) - bar2 (s.getReg .x12) := by rfl
theorem vr3_x19 (s : MachineState) : (vr3.res.toState s).getReg .x19 = s.getReg .x19 := by rfl

theorem vr0_keep_x2 (s : MachineState) : (vr0.res.toState s).getReg .x2=s.getReg .x2 := by rfl
theorem vr0_mem (s : MachineState) (a : Word) : (vr0.res.toState s).getMem a=s.getMem a := rfl
theorem vr0_valid (s : MachineState) : ∀ o ∈ vr0.res.st.obl, o.holds s := by
  simp [vr0.res,Oblig.holds,Addr.eval]
theorem vr0_pc (s : MachineState) : (vr0.res.toState s).pc = 0x1c40 := rfl
theorem vr1_keep_x2 (s : MachineState) : (vr1.res.toState s).getReg .x2=s.getReg .x2 := by rfl
theorem vr1_keep_x10 (s : MachineState) : (vr1.res.toState s).getReg .x10=s.getReg .x10 := by rfl
theorem vr1_keep_x11 (s : MachineState) : (vr1.res.toState s).getReg .x11=s.getReg .x11 := by rfl
theorem vr1_mem (s : MachineState) (a : Word) : (vr1.res.toState s).getMem a=s.getMem a := rfl
theorem vr1_valid (s : MachineState) : ∀ o ∈ vr1.res.st.obl, o.holds s := by
  simp [vr1.res,Oblig.holds,Addr.eval]
theorem vr1_pc (s : MachineState) : (vr1.res.toState s).pc = 0x1c48 := rfl
theorem vr2_keep_x2 (s : MachineState) : (vr2.res.toState s).getReg .x2=s.getReg .x2 := by rfl
theorem vr2_keep_x10 (s : MachineState) : (vr2.res.toState s).getReg .x10=s.getReg .x10 := by rfl
theorem vr2_keep_x11 (s : MachineState) : (vr2.res.toState s).getReg .x11=s.getReg .x11 := by rfl
theorem vr2_mem (s : MachineState) (a : Word) : (vr2.res.toState s).getMem a=s.getMem a := rfl
theorem vr2_valid (s : MachineState) : ∀ o ∈ vr2.res.st.obl, o.holds s := by
  simp [vr2.res,Oblig.holds,Addr.eval]
theorem vr2_pc (s : MachineState) : (vr2.res.toState s).pc = 0x1c54 := rfl
theorem vr3_keep_x2 (s : MachineState) : (vr3.res.toState s).getReg .x2=s.getReg .x2 := by rfl
theorem vr3_keep_x10 (s : MachineState) : (vr3.res.toState s).getReg .x10=s.getReg .x10 := by rfl
theorem vr3_keep_x11 (s : MachineState) : (vr3.res.toState s).getReg .x11=s.getReg .x11 := by rfl
theorem vr3_mem (s : MachineState) (a : Word) : (vr3.res.toState s).getMem a=s.getMem a := rfl
theorem vr3_valid (s : MachineState) : ∀ o ∈ vr3.res.st.obl, o.holds s := by
  simp [vr3.res,Oblig.holds,Addr.eval]
theorem vr3_pc (s : MachineState) : (vr3.res.toState s).pc = 0x1c68 := rfl
theorem vr4_keep_x2 (s : MachineState) : (vr4.res.toState s).getReg .x2=s.getReg .x2 := by rfl
theorem vr4_valid (s : MachineState) : ∀ o ∈ vr4.res.st.obl, o.holds s := by
  simp [vr4.res,Oblig.holds,Addr.eval]
theorem vr4_pc (s : MachineState) : (vr4.res.toState s).pc = 0x100c := rfl

end ShrincsGolfCandidate.Bgs4.Machine.CompactCodec
