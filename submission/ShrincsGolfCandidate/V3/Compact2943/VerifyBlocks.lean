import ShrincsGolfCandidate.V3.Compact2943.VerifyImage
import ShrincsGolfCandidate.V3.RvCommon

namespace ShrincsGolfCandidate.V3.Compact2943.VerifyBlocks
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv RvCommon
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

shrincs_block entry := symRunAux {} (VerifyImage.code.drop 0) 0x1000 1 SymState.init
theorem entry_steps (s : MachineState) (pc : s.pc = 0x1000)  :
    Steps VerifyImage.image s entry.res.steps entry.res.cycles (entry.res.toState s) :=
  block_steps entry (codeAt_drop VerifyImage.image 0x1000 0 rfl (by decide)) trivial (init_entry s pc)

shrincs_block initial := symRunAux {} (VerifyImage.code.drop 987) 0x1f6c 22 SymState.init
theorem initial_steps (s : MachineState) (pc : s.pc = 0x1f6c)  :
    Steps VerifyImage.image s initial.res.steps initial.res.cycles (initial.res.toState s) :=
  block_steps initial (codeAt_drop VerifyImage.image 0x1f6c 987 rfl (by decide)) trivial (init_entry s pc)

shrincs_block init4 := symRunAux {} (VerifyImage.code.drop 1009) 0x1fc4 3 SymState.init
theorem init4_steps (s : MachineState) (pc : s.pc = 0x1fc4)  :
    Steps VerifyImage.image s init4.res.steps init4.res.cycles (init4.res.toState s) :=
  block_steps init4 (codeAt_drop VerifyImage.image 0x1fc4 1009 rfl (by decide)) trivial (init_entry s pc)

shrincs_block cmp4 := symRunAux {} (VerifyImage.code.drop 1012) 0x1fd0 1 SymState.init
theorem cmp4_steps (s : MachineState) (pc : s.pc = 0x1fd0)  :
    Steps VerifyImage.image s cmp4.res.steps cmp4.res.cycles (cmp4.res.toState s) :=
  block_steps cmp4 (codeAt_drop VerifyImage.image 0x1fd0 1012 rfl (by decide)) trivial (init_entry s pc)

shrincs_block iter4 := symRunAux {} (VerifyImage.code.drop 1013) 0x1fd4 7 SymState.init
theorem iter4_steps (s : MachineState) (pc : s.pc = 0x1fd4)  :
    Steps VerifyImage.image s iter4.res.steps iter4.res.cycles (iter4.res.toState s) :=
  block_steps iter4 (codeAt_drop VerifyImage.image 0x1fd4 1013 rfl (by decide)) trivial (init_entry s pc)

shrincs_block exit4 := symRunAux {} (VerifyImage.code.drop 1020) 0x1ff0 1 SymState.init
theorem exit4_steps (s : MachineState) (pc : s.pc = 0x1ff0)  :
    Steps VerifyImage.image s exit4.res.steps exit4.res.cycles (exit4.res.toState s) :=
  block_steps exit4 (codeAt_drop VerifyImage.image 0x1ff0 1020 rfl (by decide)) trivial (init_entry s pc)

shrincs_block init3 := symRunAux {} (VerifyImage.code.drop 1021) 0x1ff4 3 SymState.init
theorem init3_steps (s : MachineState) (pc : s.pc = 0x1ff4)  :
    Steps VerifyImage.image s init3.res.steps init3.res.cycles (init3.res.toState s) :=
  block_steps init3 (codeAt_drop VerifyImage.image 0x1ff4 1021 rfl (by decide)) trivial (init_entry s pc)

shrincs_block cmp3 := symRunAux {} (VerifyImage.code.drop 1024) 0x2000 1 SymState.init
theorem cmp3_steps (s : MachineState) (pc : s.pc = 0x2000)  :
    Steps VerifyImage.image s cmp3.res.steps cmp3.res.cycles (cmp3.res.toState s) :=
  block_steps cmp3 (codeAt_drop VerifyImage.image 0x2000 1024 rfl (by decide)) trivial (init_entry s pc)

shrincs_block iter3 := symRunAux {} (VerifyImage.code.drop 1025) 0x2004 7 SymState.init
theorem iter3_steps (s : MachineState) (pc : s.pc = 0x2004)  :
    Steps VerifyImage.image s iter3.res.steps iter3.res.cycles (iter3.res.toState s) :=
  block_steps iter3 (codeAt_drop VerifyImage.image 0x2004 1025 rfl (by decide)) trivial (init_entry s pc)

shrincs_block exit3 := symRunAux {} (VerifyImage.code.drop 1032) 0x2020 1 SymState.init
theorem exit3_steps (s : MachineState) (pc : s.pc = 0x2020)  :
    Steps VerifyImage.image s exit3.res.steps exit3.res.cycles (exit3.res.toState s) :=
  block_steps exit3 (codeAt_drop VerifyImage.image 0x2020 1032 rfl (by decide)) trivial (init_entry s pc)

shrincs_block init2 := symRunAux {} (VerifyImage.code.drop 1033) 0x2024 3 SymState.init
theorem init2_steps (s : MachineState) (pc : s.pc = 0x2024)  :
    Steps VerifyImage.image s init2.res.steps init2.res.cycles (init2.res.toState s) :=
  block_steps init2 (codeAt_drop VerifyImage.image 0x2024 1033 rfl (by decide)) trivial (init_entry s pc)

shrincs_block cmp2 := symRunAux {} (VerifyImage.code.drop 1036) 0x2030 1 SymState.init
theorem cmp2_steps (s : MachineState) (pc : s.pc = 0x2030)  :
    Steps VerifyImage.image s cmp2.res.steps cmp2.res.cycles (cmp2.res.toState s) :=
  block_steps cmp2 (codeAt_drop VerifyImage.image 0x2030 1036 rfl (by decide)) trivial (init_entry s pc)

shrincs_block iter2 := symRunAux {} (VerifyImage.code.drop 1037) 0x2034 7 SymState.init
theorem iter2_steps (s : MachineState) (pc : s.pc = 0x2034)  :
    Steps VerifyImage.image s iter2.res.steps iter2.res.cycles (iter2.res.toState s) :=
  block_steps iter2 (codeAt_drop VerifyImage.image 0x2034 1037 rfl (by decide)) trivial (init_entry s pc)

shrincs_block exit2 := symRunAux {} (VerifyImage.code.drop 1044) 0x2050 1 SymState.init
theorem exit2_steps (s : MachineState) (pc : s.pc = 0x2050)  :
    Steps VerifyImage.image s exit2.res.steps exit2.res.cycles (exit2.res.toState s) :=
  block_steps exit2 (codeAt_drop VerifyImage.image 0x2050 1044 rfl (by decide)) trivial (init_entry s pc)

shrincs_block raw := symRunAux {} (VerifyImage.code.drop 1045) 0x2054 42 SymState.init
theorem raw_steps (s : MachineState) (pc : s.pc = 0x2054)  :
    Steps VerifyImage.image s raw.res.steps raw.res.cycles (raw.res.toState s) :=
  block_steps raw (codeAt_drop VerifyImage.image 0x2054 1045 rfl (by decide)) trivial (init_entry s pc)

shrincs_block packet := symRunAux {} (VerifyImage.code.drop 1087) 0x20fc 32 SymState.init
theorem packet_steps (s : MachineState) (pc : s.pc = 0x20fc)  :
    Steps VerifyImage.image s packet.res.steps packet.res.cycles (packet.res.toState s) :=
  block_steps packet (codeAt_drop VerifyImage.image 0x20fc 1087 rfl (by decide)) trivial (init_entry s pc)

shrincs_block tryOffset := symRunAux {} (VerifyImage.code.drop 1119) 0x217c 1 SymState.init
theorem tryOffset_steps (s : MachineState) (pc : s.pc = 0x217c)  :
    Steps VerifyImage.image s tryOffset.res.steps tryOffset.res.cycles (tryOffset.res.toState s) :=
  block_steps tryOffset (codeAt_drop VerifyImage.image 0x217c 1119 rfl (by decide)) trivial (init_entry s pc)

shrincs_block msgQuery := symRunAux {} (VerifyImage.code.drop 1120) 0x2180 8 (pin SymState.init .x26 8192)
theorem msgQuery_steps (s : MachineState) (pc : s.pc = 0x2180) (h26 : s.getReg .x26 = 8192) :
    Steps VerifyImage.image s msgQuery.res.steps msgQuery.res.cycles (msgQuery.res.toState s) :=
  block_steps msgQuery (codeAt_drop VerifyImage.image 0x2180 1120 rfl (by decide)) trivial (pin_entry (init_entry s pc) h26)

shrincs_block answer := symRunAux {} (VerifyImage.code.drop 1129) 0x21a4 19 (pin (pin (pin (pin SymState.init .x12 8736) .x28 152000) .x29 3407010204160000) .x30 1404722793600000)
theorem answer_steps (s : MachineState) (pc : s.pc = 0x21a4) (h12 : s.getReg .x12 = 8736) (h28 : s.getReg .x28 = 152000) (h29 : s.getReg .x29 = 3407010204160000) (h30 : s.getReg .x30 = 1404722793600000) :
    Steps VerifyImage.image s answer.res.steps answer.res.cycles (answer.res.toState s) :=
  block_steps answer (codeAt_drop VerifyImage.image 0x21a4 1129 rfl (by decide)) trivial (pin_entry (pin_entry (pin_entry (pin_entry (init_entry s pc) h12) h28) h29) h30)

shrincs_block retry := symRunAux {} (VerifyImage.code.drop 1148) 0x21f0 2 SymState.init
theorem retry_steps (s : MachineState) (pc : s.pc = 0x21f0)  :
    Steps VerifyImage.image s retry.res.steps retry.res.cycles (retry.res.toState s) :=
  block_steps retry (codeAt_drop VerifyImage.image 0x21f0 1148 rfl (by decide)) trivial (init_entry s pc)

shrincs_block store := symRunAux {} (VerifyImage.code.drop 1150) 0x21f8 67 (pin SymState.init .x26 8192)
theorem store_steps (s : MachineState) (pc : s.pc = 0x21f8) (h26 : s.getReg .x26 = 8192) :
    Steps VerifyImage.image s store.res.steps store.res.cycles (store.res.toState s) :=
  block_steps store (codeAt_drop VerifyImage.image 0x21f8 1150 rfl (by decide)) trivial (pin_entry (init_entry s pc) h26)

shrincs_block invalid := symRunAux {} (VerifyImage.code.drop 1217) 0x2304 1 SymState.init
theorem invalid_steps (s : MachineState) (pc : s.pc = 0x2304)  :
    Steps VerifyImage.image s invalid.res.steps invalid.res.cycles (invalid.res.toState s) :=
  block_steps invalid (codeAt_drop VerifyImage.image 0x2304 1217 rfl (by decide)) trivial (init_entry s pc)

end ShrincsGolfCandidate.V3.Compact2943.VerifyBlocks
