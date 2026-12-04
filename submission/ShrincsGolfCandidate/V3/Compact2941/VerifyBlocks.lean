import ShrincsGolfCandidate.V3.Compact2941.VerifyImage
import ShrincsGolfCandidate.V3.RvCommon

namespace ShrincsGolfCandidate.V3.Compact2941.VerifyBlocks
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv RvCommon
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

shrincs_block init4 := symRunAux {} (VerifyImage.code.drop 1078) 0x20d8 3 SymState.init
theorem init4_steps (s : MachineState) (pc : s.pc = 0x20d8)  :
    Steps VerifyImage.image s init4.res.steps init4.res.cycles (init4.res.toState s) :=
  block_steps init4 (codeAt_drop VerifyImage.image 0x20d8 1078 rfl (by decide)) trivial (init_entry s pc)

shrincs_block cmp4 := symRunAux {} (VerifyImage.code.drop 1081) 0x20e4 1 SymState.init
theorem cmp4_steps (s : MachineState) (pc : s.pc = 0x20e4)  :
    Steps VerifyImage.image s cmp4.res.steps cmp4.res.cycles (cmp4.res.toState s) :=
  block_steps cmp4 (codeAt_drop VerifyImage.image 0x20e4 1081 rfl (by decide)) trivial (init_entry s pc)

shrincs_block iter4 := symRunAux {} (VerifyImage.code.drop 1082) 0x20e8 7 SymState.init
theorem iter4_steps (s : MachineState) (pc : s.pc = 0x20e8)  :
    Steps VerifyImage.image s iter4.res.steps iter4.res.cycles (iter4.res.toState s) :=
  block_steps iter4 (codeAt_drop VerifyImage.image 0x20e8 1082 rfl (by decide)) trivial (init_entry s pc)

shrincs_block exit4 := symRunAux {} (VerifyImage.code.drop 1089) 0x2104 1 SymState.init
theorem exit4_steps (s : MachineState) (pc : s.pc = 0x2104)  :
    Steps VerifyImage.image s exit4.res.steps exit4.res.cycles (exit4.res.toState s) :=
  block_steps exit4 (codeAt_drop VerifyImage.image 0x2104 1089 rfl (by decide)) trivial (init_entry s pc)

shrincs_block init3 := symRunAux {} (VerifyImage.code.drop 1090) 0x2108 3 SymState.init
theorem init3_steps (s : MachineState) (pc : s.pc = 0x2108)  :
    Steps VerifyImage.image s init3.res.steps init3.res.cycles (init3.res.toState s) :=
  block_steps init3 (codeAt_drop VerifyImage.image 0x2108 1090 rfl (by decide)) trivial (init_entry s pc)

shrincs_block cmp3 := symRunAux {} (VerifyImage.code.drop 1093) 0x2114 1 SymState.init
theorem cmp3_steps (s : MachineState) (pc : s.pc = 0x2114)  :
    Steps VerifyImage.image s cmp3.res.steps cmp3.res.cycles (cmp3.res.toState s) :=
  block_steps cmp3 (codeAt_drop VerifyImage.image 0x2114 1093 rfl (by decide)) trivial (init_entry s pc)

shrincs_block iter3 := symRunAux {} (VerifyImage.code.drop 1094) 0x2118 7 SymState.init
theorem iter3_steps (s : MachineState) (pc : s.pc = 0x2118)  :
    Steps VerifyImage.image s iter3.res.steps iter3.res.cycles (iter3.res.toState s) :=
  block_steps iter3 (codeAt_drop VerifyImage.image 0x2118 1094 rfl (by decide)) trivial (init_entry s pc)

shrincs_block exit3 := symRunAux {} (VerifyImage.code.drop 1101) 0x2134 1 SymState.init
theorem exit3_steps (s : MachineState) (pc : s.pc = 0x2134)  :
    Steps VerifyImage.image s exit3.res.steps exit3.res.cycles (exit3.res.toState s) :=
  block_steps exit3 (codeAt_drop VerifyImage.image 0x2134 1101 rfl (by decide)) trivial (init_entry s pc)

shrincs_block init2 := symRunAux {} (VerifyImage.code.drop 1102) 0x2138 3 SymState.init
theorem init2_steps (s : MachineState) (pc : s.pc = 0x2138)  :
    Steps VerifyImage.image s init2.res.steps init2.res.cycles (init2.res.toState s) :=
  block_steps init2 (codeAt_drop VerifyImage.image 0x2138 1102 rfl (by decide)) trivial (init_entry s pc)

shrincs_block cmp2 := symRunAux {} (VerifyImage.code.drop 1105) 0x2144 1 SymState.init
theorem cmp2_steps (s : MachineState) (pc : s.pc = 0x2144)  :
    Steps VerifyImage.image s cmp2.res.steps cmp2.res.cycles (cmp2.res.toState s) :=
  block_steps cmp2 (codeAt_drop VerifyImage.image 0x2144 1105 rfl (by decide)) trivial (init_entry s pc)

shrincs_block iter2 := symRunAux {} (VerifyImage.code.drop 1106) 0x2148 7 SymState.init
theorem iter2_steps (s : MachineState) (pc : s.pc = 0x2148)  :
    Steps VerifyImage.image s iter2.res.steps iter2.res.cycles (iter2.res.toState s) :=
  block_steps iter2 (codeAt_drop VerifyImage.image 0x2148 1106 rfl (by decide)) trivial (init_entry s pc)

shrincs_block exit2 := symRunAux {} (VerifyImage.code.drop 1113) 0x2164 1 SymState.init
theorem exit2_steps (s : MachineState) (pc : s.pc = 0x2164)  :
    Steps VerifyImage.image s exit2.res.steps exit2.res.cycles (exit2.res.toState s) :=
  block_steps exit2 (codeAt_drop VerifyImage.image 0x2164 1113 rfl (by decide)) trivial (init_entry s pc)


end ShrincsGolfCandidate.V3.Compact2941.VerifyBlocks
