import ShrincsGolfCandidate.Sparse2928.Proof.Sparse2928Images
import ShrincsGolfCandidate.V3.RvCommon
namespace ShrincsGolfCandidate.Sparse2928.VerifyDecodeBlocks
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3
open Rv RvCommon
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000

shrincs_block gate3 := symRunAux {} (Images.verifyCode.drop 112) 0x11c0 1 (pin SymState.init .x2 0xffea00)
theorem gate3_steps (s : MachineState) (pc : s.pc=0x11c0) (h2 : s.getReg .x2=0xffea00) :
  Steps Images.verifyImage s gate3.res.steps gate3.res.cycles (gate3.res.toState s) :=
  block_steps gate3 (codeAt_drop Images.verifyImage 0x11c0 112 rfl (by decide)) trivial (pin_entry (init_entry s pc) h2)

shrincs_block setup := symRunAux {} (Images.verifyCode.drop 113) 0x11c4 7 gate3.res.st
theorem setup_steps (s : MachineState) (pc : (gate3.res.toState s).pc=0x11c4) :
  Steps Images.verifyImage (gate3.res.toState s) setup.res.steps setup.res.cycles (setup.res.toState s) := by
  have h := (symRunAux_sound {} Images.verifyImage s _ _ _ _ _ setup
    (codeAt_drop Images.verifyImage 0x11c4 113 rfl (by decide)) (by simp [setup.res])).1
  have link : gate3.res.toState s=gate3.res.st.toState s 0x11c4 := by
    change gate3.res.st.toState s (gate3.res.toState s).pc=_
    rw [pc]
  exact link ▸ h

shrincs_block greater3 := symRunAux {} (Images.verifyCode.drop 120) 0x11e0 1 setup.res.st
theorem greater3_steps (s : MachineState) (pc : (setup.res.toState s).pc=0x11e0) :
  Steps Images.verifyImage (setup.res.toState s) greater3.res.steps greater3.res.cycles (greater3.res.toState s) := by
  have h := (symRunAux_sound {} Images.verifyImage s _ _ _ _ _ greater3
    (codeAt_drop Images.verifyImage 0x11e0 120 rfl (by decide)) (by simp [greater3.res])).1
  have link : setup.res.toState s=setup.res.st.toState s 0x11e0 := by
    change setup.res.st.toState s (setup.res.toState s).pc=_
    rw [pc]
  exact link ▸ h

shrincs_block load2 := symRunAux {} (Images.verifyCode.drop 121) 0x11e4 6 greater3.res.st
theorem load2_steps (s : MachineState) (pc : (greater3.res.toState s).pc=0x11e4) :
  Steps Images.verifyImage (greater3.res.toState s) load2.res.steps load2.res.cycles (load2.res.toState s) := by
  have h := (symRunAux_sound {} Images.verifyImage s _ _ _ _ _ load2
    (codeAt_drop Images.verifyImage 0x11e4 121 rfl (by decide)) (by simp [load2.res])).1
  have link : greater3.res.toState s=greater3.res.st.toState s 0x11e4 := by
    change greater3.res.st.toState s (greater3.res.toState s).pc=_
    rw [pc]
  exact link ▸ h

shrincs_block guard2 := symRunAux {} (Images.verifyCode.drop 119) 0x11dc 1 load2.res.st
theorem guard2_steps (s : MachineState) (pc : (load2.res.toState s).pc=0x11dc) :
  Steps Images.verifyImage (load2.res.toState s) guard2.res.steps guard2.res.cycles (guard2.res.toState s) := by
  have h := (symRunAux_sound {} Images.verifyImage s _ _ _ _ _ guard2
    (codeAt_drop Images.verifyImage 0x11dc 119 rfl (by decide)) (by simp [guard2.res])).1
  have link : load2.res.toState s=load2.res.st.toState s 0x11dc := by
    change load2.res.st.toState s (load2.res.toState s).pc=_
    rw [pc]
  exact link ▸ h

shrincs_block greater2 := symRunAux {} (Images.verifyCode.drop 120) 0x11e0 1 guard2.res.st
theorem greater2_steps (s : MachineState) (pc : (guard2.res.toState s).pc=0x11e0) :
  Steps Images.verifyImage (guard2.res.toState s) greater2.res.steps greater2.res.cycles (greater2.res.toState s) := by
  have h := (symRunAux_sound {} Images.verifyImage s _ _ _ _ _ greater2
    (codeAt_drop Images.verifyImage 0x11e0 120 rfl (by decide)) (by simp [greater2.res])).1
  have link : guard2.res.toState s=guard2.res.st.toState s 0x11e0 := by
    change guard2.res.st.toState s (guard2.res.toState s).pc=_
    rw [pc]
  exact link ▸ h

shrincs_block load1 := symRunAux {} (Images.verifyCode.drop 121) 0x11e4 6 greater2.res.st
theorem load1_steps (s : MachineState) (pc : (greater2.res.toState s).pc=0x11e4) :
  Steps Images.verifyImage (greater2.res.toState s) load1.res.steps load1.res.cycles (load1.res.toState s) := by
  have h := (symRunAux_sound {} Images.verifyImage s _ _ _ _ _ load1
    (codeAt_drop Images.verifyImage 0x11e4 121 rfl (by decide)) (by simp [load1.res])).1
  have link : greater2.res.toState s=greater2.res.st.toState s 0x11e4 := by
    change greater2.res.st.toState s (greater2.res.toState s).pc=_
    rw [pc]
  exact link ▸ h

shrincs_block guard1 := symRunAux {} (Images.verifyCode.drop 119) 0x11dc 1 load1.res.st
theorem guard1_steps (s : MachineState) (pc : (load1.res.toState s).pc=0x11dc) :
  Steps Images.verifyImage (load1.res.toState s) guard1.res.steps guard1.res.cycles (guard1.res.toState s) := by
  have h := (symRunAux_sound {} Images.verifyImage s _ _ _ _ _ guard1
    (codeAt_drop Images.verifyImage 0x11dc 119 rfl (by decide)) (by simp [guard1.res])).1
  have link : load1.res.toState s=load1.res.st.toState s 0x11dc := by
    change load1.res.st.toState s (load1.res.toState s).pc=_
    rw [pc]
  exact link ▸ h

shrincs_block greater1 := symRunAux {} (Images.verifyCode.drop 120) 0x11e0 1 guard1.res.st
theorem greater1_steps (s : MachineState) (pc : (guard1.res.toState s).pc=0x11e0) :
  Steps Images.verifyImage (guard1.res.toState s) greater1.res.steps greater1.res.cycles (greater1.res.toState s) := by
  have h := (symRunAux_sound {} Images.verifyImage s _ _ _ _ _ greater1
    (codeAt_drop Images.verifyImage 0x11e0 120 rfl (by decide)) (by simp [greater1.res])).1
  have link : guard1.res.toState s=guard1.res.st.toState s 0x11e0 := by
    change guard1.res.st.toState s (guard1.res.toState s).pc=_
    rw [pc]
  exact link ▸ h

shrincs_block load0 := symRunAux {} (Images.verifyCode.drop 121) 0x11e4 6 greater1.res.st
theorem load0_steps (s : MachineState) (pc : (greater1.res.toState s).pc=0x11e4) :
  Steps Images.verifyImage (greater1.res.toState s) load0.res.steps load0.res.cycles (load0.res.toState s) := by
  have h := (symRunAux_sound {} Images.verifyImage s _ _ _ _ _ load0
    (codeAt_drop Images.verifyImage 0x11e4 121 rfl (by decide)) (by simp [load0.res])).1
  have link : greater1.res.toState s=greater1.res.st.toState s 0x11e4 := by
    change greater1.res.st.toState s (greater1.res.toState s).pc=_
    rw [pc]
  exact link ▸ h

shrincs_block guard0 := symRunAux {} (Images.verifyCode.drop 119) 0x11dc 1 load0.res.st
theorem guard0_steps (s : MachineState) (pc : (load0.res.toState s).pc=0x11dc) :
  Steps Images.verifyImage (load0.res.toState s) guard0.res.steps guard0.res.cycles (guard0.res.toState s) := by
  have h := (symRunAux_sound {} Images.verifyImage s _ _ _ _ _ guard0
    (codeAt_drop Images.verifyImage 0x11dc 119 rfl (by decide)) (by simp [guard0.res])).1
  have link : load0.res.toState s=load0.res.st.toState s 0x11dc := by
    change load0.res.st.toState s (load0.res.toState s).pc=_
    rw [pc]
  exact link ▸ h

shrincs_block loadDigest := symRunAux {} (Images.verifyCode.drop 8) 0x1020 104 (pin (pin SymState.init .x2 0xffea70) .x10 0xffeae8)
theorem loadDigest_steps (s : MachineState) (pc : s.pc=0x1020) (h2 : s.getReg .x2=0xffea70) (h10 : s.getReg .x10=0xffeae8) :
  Steps Images.verifyImage s loadDigest.res.steps loadDigest.res.cycles (loadDigest.res.toState s) :=
  block_steps loadDigest (codeAt_drop Images.verifyImage 0x1020 8 rfl (by decide)) trivial (pin_entry (pin_entry (init_entry s pc) h2) h10)

end ShrincsGolfCandidate.Sparse2928.VerifyDecodeBlocks
