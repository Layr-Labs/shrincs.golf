import ShrincsGolfCandidate.ShrincsSignEntry

/-! Recursive FORS dispatch in the signing image at every reachable stack depth. -/
namespace ShrincsGolfCandidate.ShrincsSignForsDescent
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

def nodeStack (depth : Fin 13) : Nat := 16776128-208*depth.val

def entry (depth height : Fin 13) : SymState :=
  let regs := RegFile.init.set .x2 (.c (BitVec.ofNat 64 (nodeStack depth)))
  { SymState.init with regs := regs.set .x12 (.c (BitVec.ofNat 64 height.val)) }

shrincs_block firstPrologue := pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry 0 0)
-- Each case of `prologue` is executed once; `prologue` only looks the results up.
shrincs_block prologue_run_0_0 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨0, by decide⟩ ⟨0, by decide⟩)
shrincs_block prologue_run_0_1 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨0, by decide⟩ ⟨1, by decide⟩)
shrincs_block prologue_run_0_2 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨0, by decide⟩ ⟨2, by decide⟩)
shrincs_block prologue_run_0_3 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨0, by decide⟩ ⟨3, by decide⟩)
shrincs_block prologue_run_0_4 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨0, by decide⟩ ⟨4, by decide⟩)
shrincs_block prologue_run_0_5 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨0, by decide⟩ ⟨5, by decide⟩)
shrincs_block prologue_run_0_6 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨0, by decide⟩ ⟨6, by decide⟩)
shrincs_block prologue_run_0_7 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨0, by decide⟩ ⟨7, by decide⟩)
shrincs_block prologue_run_0_8 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨0, by decide⟩ ⟨8, by decide⟩)
shrincs_block prologue_run_0_9 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨0, by decide⟩ ⟨9, by decide⟩)
shrincs_block prologue_run_0_10 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨0, by decide⟩ ⟨10, by decide⟩)
shrincs_block prologue_run_0_11 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨0, by decide⟩ ⟨11, by decide⟩)
shrincs_block prologue_run_0_12 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨0, by decide⟩ ⟨12, by decide⟩)
shrincs_block prologue_run_1_0 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨1, by decide⟩ ⟨0, by decide⟩)
shrincs_block prologue_run_1_1 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨1, by decide⟩ ⟨1, by decide⟩)
shrincs_block prologue_run_1_2 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨1, by decide⟩ ⟨2, by decide⟩)
shrincs_block prologue_run_1_3 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨1, by decide⟩ ⟨3, by decide⟩)
shrincs_block prologue_run_1_4 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨1, by decide⟩ ⟨4, by decide⟩)
shrincs_block prologue_run_1_5 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨1, by decide⟩ ⟨5, by decide⟩)
shrincs_block prologue_run_1_6 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨1, by decide⟩ ⟨6, by decide⟩)
shrincs_block prologue_run_1_7 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨1, by decide⟩ ⟨7, by decide⟩)
shrincs_block prologue_run_1_8 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨1, by decide⟩ ⟨8, by decide⟩)
shrincs_block prologue_run_1_9 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨1, by decide⟩ ⟨9, by decide⟩)
shrincs_block prologue_run_1_10 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨1, by decide⟩ ⟨10, by decide⟩)
shrincs_block prologue_run_1_11 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨1, by decide⟩ ⟨11, by decide⟩)
shrincs_block prologue_run_1_12 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨1, by decide⟩ ⟨12, by decide⟩)
shrincs_block prologue_run_2_0 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨2, by decide⟩ ⟨0, by decide⟩)
shrincs_block prologue_run_2_1 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨2, by decide⟩ ⟨1, by decide⟩)
shrincs_block prologue_run_2_2 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨2, by decide⟩ ⟨2, by decide⟩)
shrincs_block prologue_run_2_3 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨2, by decide⟩ ⟨3, by decide⟩)
shrincs_block prologue_run_2_4 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨2, by decide⟩ ⟨4, by decide⟩)
shrincs_block prologue_run_2_5 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨2, by decide⟩ ⟨5, by decide⟩)
shrincs_block prologue_run_2_6 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨2, by decide⟩ ⟨6, by decide⟩)
shrincs_block prologue_run_2_7 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨2, by decide⟩ ⟨7, by decide⟩)
shrincs_block prologue_run_2_8 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨2, by decide⟩ ⟨8, by decide⟩)
shrincs_block prologue_run_2_9 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨2, by decide⟩ ⟨9, by decide⟩)
shrincs_block prologue_run_2_10 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨2, by decide⟩ ⟨10, by decide⟩)
shrincs_block prologue_run_2_11 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨2, by decide⟩ ⟨11, by decide⟩)
shrincs_block prologue_run_2_12 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨2, by decide⟩ ⟨12, by decide⟩)
shrincs_block prologue_run_3_0 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨3, by decide⟩ ⟨0, by decide⟩)
shrincs_block prologue_run_3_1 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨3, by decide⟩ ⟨1, by decide⟩)
shrincs_block prologue_run_3_2 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨3, by decide⟩ ⟨2, by decide⟩)
shrincs_block prologue_run_3_3 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨3, by decide⟩ ⟨3, by decide⟩)
shrincs_block prologue_run_3_4 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨3, by decide⟩ ⟨4, by decide⟩)
shrincs_block prologue_run_3_5 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨3, by decide⟩ ⟨5, by decide⟩)
shrincs_block prologue_run_3_6 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨3, by decide⟩ ⟨6, by decide⟩)
shrincs_block prologue_run_3_7 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨3, by decide⟩ ⟨7, by decide⟩)
shrincs_block prologue_run_3_8 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨3, by decide⟩ ⟨8, by decide⟩)
shrincs_block prologue_run_3_9 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨3, by decide⟩ ⟨9, by decide⟩)
shrincs_block prologue_run_3_10 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨3, by decide⟩ ⟨10, by decide⟩)
shrincs_block prologue_run_3_11 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨3, by decide⟩ ⟨11, by decide⟩)
shrincs_block prologue_run_3_12 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨3, by decide⟩ ⟨12, by decide⟩)
shrincs_block prologue_run_4_0 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨4, by decide⟩ ⟨0, by decide⟩)
shrincs_block prologue_run_4_1 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨4, by decide⟩ ⟨1, by decide⟩)
shrincs_block prologue_run_4_2 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨4, by decide⟩ ⟨2, by decide⟩)
shrincs_block prologue_run_4_3 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨4, by decide⟩ ⟨3, by decide⟩)
shrincs_block prologue_run_4_4 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨4, by decide⟩ ⟨4, by decide⟩)
shrincs_block prologue_run_4_5 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨4, by decide⟩ ⟨5, by decide⟩)
shrincs_block prologue_run_4_6 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨4, by decide⟩ ⟨6, by decide⟩)
shrincs_block prologue_run_4_7 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨4, by decide⟩ ⟨7, by decide⟩)
shrincs_block prologue_run_4_8 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨4, by decide⟩ ⟨8, by decide⟩)
shrincs_block prologue_run_4_9 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨4, by decide⟩ ⟨9, by decide⟩)
shrincs_block prologue_run_4_10 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨4, by decide⟩ ⟨10, by decide⟩)
shrincs_block prologue_run_4_11 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨4, by decide⟩ ⟨11, by decide⟩)
shrincs_block prologue_run_4_12 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨4, by decide⟩ ⟨12, by decide⟩)
shrincs_block prologue_run_5_0 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨5, by decide⟩ ⟨0, by decide⟩)
shrincs_block prologue_run_5_1 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨5, by decide⟩ ⟨1, by decide⟩)
shrincs_block prologue_run_5_2 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨5, by decide⟩ ⟨2, by decide⟩)
shrincs_block prologue_run_5_3 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨5, by decide⟩ ⟨3, by decide⟩)
shrincs_block prologue_run_5_4 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨5, by decide⟩ ⟨4, by decide⟩)
shrincs_block prologue_run_5_5 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨5, by decide⟩ ⟨5, by decide⟩)
shrincs_block prologue_run_5_6 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨5, by decide⟩ ⟨6, by decide⟩)
shrincs_block prologue_run_5_7 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨5, by decide⟩ ⟨7, by decide⟩)
shrincs_block prologue_run_5_8 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨5, by decide⟩ ⟨8, by decide⟩)
shrincs_block prologue_run_5_9 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨5, by decide⟩ ⟨9, by decide⟩)
shrincs_block prologue_run_5_10 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨5, by decide⟩ ⟨10, by decide⟩)
shrincs_block prologue_run_5_11 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨5, by decide⟩ ⟨11, by decide⟩)
shrincs_block prologue_run_5_12 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨5, by decide⟩ ⟨12, by decide⟩)
shrincs_block prologue_run_6_0 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨6, by decide⟩ ⟨0, by decide⟩)
shrincs_block prologue_run_6_1 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨6, by decide⟩ ⟨1, by decide⟩)
shrincs_block prologue_run_6_2 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨6, by decide⟩ ⟨2, by decide⟩)
shrincs_block prologue_run_6_3 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨6, by decide⟩ ⟨3, by decide⟩)
shrincs_block prologue_run_6_4 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨6, by decide⟩ ⟨4, by decide⟩)
shrincs_block prologue_run_6_5 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨6, by decide⟩ ⟨5, by decide⟩)
shrincs_block prologue_run_6_6 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨6, by decide⟩ ⟨6, by decide⟩)
shrincs_block prologue_run_6_7 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨6, by decide⟩ ⟨7, by decide⟩)
shrincs_block prologue_run_6_8 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨6, by decide⟩ ⟨8, by decide⟩)
shrincs_block prologue_run_6_9 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨6, by decide⟩ ⟨9, by decide⟩)
shrincs_block prologue_run_6_10 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨6, by decide⟩ ⟨10, by decide⟩)
shrincs_block prologue_run_6_11 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨6, by decide⟩ ⟨11, by decide⟩)
shrincs_block prologue_run_6_12 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨6, by decide⟩ ⟨12, by decide⟩)
shrincs_block prologue_run_7_0 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨7, by decide⟩ ⟨0, by decide⟩)
shrincs_block prologue_run_7_1 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨7, by decide⟩ ⟨1, by decide⟩)
shrincs_block prologue_run_7_2 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨7, by decide⟩ ⟨2, by decide⟩)
shrincs_block prologue_run_7_3 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨7, by decide⟩ ⟨3, by decide⟩)
shrincs_block prologue_run_7_4 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨7, by decide⟩ ⟨4, by decide⟩)
shrincs_block prologue_run_7_5 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨7, by decide⟩ ⟨5, by decide⟩)
shrincs_block prologue_run_7_6 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨7, by decide⟩ ⟨6, by decide⟩)
shrincs_block prologue_run_7_7 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨7, by decide⟩ ⟨7, by decide⟩)
shrincs_block prologue_run_7_8 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨7, by decide⟩ ⟨8, by decide⟩)
shrincs_block prologue_run_7_9 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨7, by decide⟩ ⟨9, by decide⟩)
shrincs_block prologue_run_7_10 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨7, by decide⟩ ⟨10, by decide⟩)
shrincs_block prologue_run_7_11 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨7, by decide⟩ ⟨11, by decide⟩)
shrincs_block prologue_run_7_12 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨7, by decide⟩ ⟨12, by decide⟩)
shrincs_block prologue_run_8_0 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨8, by decide⟩ ⟨0, by decide⟩)
shrincs_block prologue_run_8_1 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨8, by decide⟩ ⟨1, by decide⟩)
shrincs_block prologue_run_8_2 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨8, by decide⟩ ⟨2, by decide⟩)
shrincs_block prologue_run_8_3 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨8, by decide⟩ ⟨3, by decide⟩)
shrincs_block prologue_run_8_4 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨8, by decide⟩ ⟨4, by decide⟩)
shrincs_block prologue_run_8_5 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨8, by decide⟩ ⟨5, by decide⟩)
shrincs_block prologue_run_8_6 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨8, by decide⟩ ⟨6, by decide⟩)
shrincs_block prologue_run_8_7 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨8, by decide⟩ ⟨7, by decide⟩)
shrincs_block prologue_run_8_8 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨8, by decide⟩ ⟨8, by decide⟩)
shrincs_block prologue_run_8_9 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨8, by decide⟩ ⟨9, by decide⟩)
shrincs_block prologue_run_8_10 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨8, by decide⟩ ⟨10, by decide⟩)
shrincs_block prologue_run_8_11 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨8, by decide⟩ ⟨11, by decide⟩)
shrincs_block prologue_run_8_12 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨8, by decide⟩ ⟨12, by decide⟩)
shrincs_block prologue_run_9_0 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨9, by decide⟩ ⟨0, by decide⟩)
shrincs_block prologue_run_9_1 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨9, by decide⟩ ⟨1, by decide⟩)
shrincs_block prologue_run_9_2 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨9, by decide⟩ ⟨2, by decide⟩)
shrincs_block prologue_run_9_3 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨9, by decide⟩ ⟨3, by decide⟩)
shrincs_block prologue_run_9_4 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨9, by decide⟩ ⟨4, by decide⟩)
shrincs_block prologue_run_9_5 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨9, by decide⟩ ⟨5, by decide⟩)
shrincs_block prologue_run_9_6 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨9, by decide⟩ ⟨6, by decide⟩)
shrincs_block prologue_run_9_7 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨9, by decide⟩ ⟨7, by decide⟩)
shrincs_block prologue_run_9_8 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨9, by decide⟩ ⟨8, by decide⟩)
shrincs_block prologue_run_9_9 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨9, by decide⟩ ⟨9, by decide⟩)
shrincs_block prologue_run_9_10 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨9, by decide⟩ ⟨10, by decide⟩)
shrincs_block prologue_run_9_11 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨9, by decide⟩ ⟨11, by decide⟩)
shrincs_block prologue_run_9_12 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨9, by decide⟩ ⟨12, by decide⟩)
shrincs_block prologue_run_10_0 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨10, by decide⟩ ⟨0, by decide⟩)
shrincs_block prologue_run_10_1 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨10, by decide⟩ ⟨1, by decide⟩)
shrincs_block prologue_run_10_2 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨10, by decide⟩ ⟨2, by decide⟩)
shrincs_block prologue_run_10_3 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨10, by decide⟩ ⟨3, by decide⟩)
shrincs_block prologue_run_10_4 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨10, by decide⟩ ⟨4, by decide⟩)
shrincs_block prologue_run_10_5 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨10, by decide⟩ ⟨5, by decide⟩)
shrincs_block prologue_run_10_6 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨10, by decide⟩ ⟨6, by decide⟩)
shrincs_block prologue_run_10_7 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨10, by decide⟩ ⟨7, by decide⟩)
shrincs_block prologue_run_10_8 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨10, by decide⟩ ⟨8, by decide⟩)
shrincs_block prologue_run_10_9 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨10, by decide⟩ ⟨9, by decide⟩)
shrincs_block prologue_run_10_10 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨10, by decide⟩ ⟨10, by decide⟩)
shrincs_block prologue_run_10_11 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨10, by decide⟩ ⟨11, by decide⟩)
shrincs_block prologue_run_10_12 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨10, by decide⟩ ⟨12, by decide⟩)
shrincs_block prologue_run_11_0 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨11, by decide⟩ ⟨0, by decide⟩)
shrincs_block prologue_run_11_1 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨11, by decide⟩ ⟨1, by decide⟩)
shrincs_block prologue_run_11_2 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨11, by decide⟩ ⟨2, by decide⟩)
shrincs_block prologue_run_11_3 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨11, by decide⟩ ⟨3, by decide⟩)
shrincs_block prologue_run_11_4 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨11, by decide⟩ ⟨4, by decide⟩)
shrincs_block prologue_run_11_5 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨11, by decide⟩ ⟨5, by decide⟩)
shrincs_block prologue_run_11_6 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨11, by decide⟩ ⟨6, by decide⟩)
shrincs_block prologue_run_11_7 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨11, by decide⟩ ⟨7, by decide⟩)
shrincs_block prologue_run_11_8 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨11, by decide⟩ ⟨8, by decide⟩)
shrincs_block prologue_run_11_9 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨11, by decide⟩ ⟨9, by decide⟩)
shrincs_block prologue_run_11_10 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨11, by decide⟩ ⟨10, by decide⟩)
shrincs_block prologue_run_11_11 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨11, by decide⟩ ⟨11, by decide⟩)
shrincs_block prologue_run_11_12 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨11, by decide⟩ ⟨12, by decide⟩)
shrincs_block prologue_run_12_0 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨12, by decide⟩ ⟨0, by decide⟩)
shrincs_block prologue_run_12_1 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨12, by decide⟩ ⟨1, by decide⟩)
shrincs_block prologue_run_12_2 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨12, by decide⟩ ⟨2, by decide⟩)
shrincs_block prologue_run_12_3 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨12, by decide⟩ ⟨3, by decide⟩)
shrincs_block prologue_run_12_4 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨12, by decide⟩ ⟨4, by decide⟩)
shrincs_block prologue_run_12_5 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨12, by decide⟩ ⟨5, by decide⟩)
shrincs_block prologue_run_12_6 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨12, by decide⟩ ⟨6, by decide⟩)
shrincs_block prologue_run_12_7 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨12, by decide⟩ ⟨7, by decide⟩)
shrincs_block prologue_run_12_8 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨12, by decide⟩ ⟨8, by decide⟩)
shrincs_block prologue_run_12_9 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨12, by decide⟩ ⟨9, by decide⟩)
shrincs_block prologue_run_12_10 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨12, by decide⟩ ⟨10, by decide⟩)
shrincs_block prologue_run_12_11 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨12, by decide⟩ ⟨11, by decide⟩)
shrincs_block prologue_run_12_12 :=
  pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry ⟨12, by decide⟩ ⟨12, by decide⟩)

def prologue_results : List Result := [
  prologue_run_0_0.res,
  prologue_run_0_1.res,
  prologue_run_0_2.res,
  prologue_run_0_3.res,
  prologue_run_0_4.res,
  prologue_run_0_5.res,
  prologue_run_0_6.res,
  prologue_run_0_7.res,
  prologue_run_0_8.res,
  prologue_run_0_9.res,
  prologue_run_0_10.res,
  prologue_run_0_11.res,
  prologue_run_0_12.res,
  prologue_run_1_0.res,
  prologue_run_1_1.res,
  prologue_run_1_2.res,
  prologue_run_1_3.res,
  prologue_run_1_4.res,
  prologue_run_1_5.res,
  prologue_run_1_6.res,
  prologue_run_1_7.res,
  prologue_run_1_8.res,
  prologue_run_1_9.res,
  prologue_run_1_10.res,
  prologue_run_1_11.res,
  prologue_run_1_12.res,
  prologue_run_2_0.res,
  prologue_run_2_1.res,
  prologue_run_2_2.res,
  prologue_run_2_3.res,
  prologue_run_2_4.res,
  prologue_run_2_5.res,
  prologue_run_2_6.res,
  prologue_run_2_7.res,
  prologue_run_2_8.res,
  prologue_run_2_9.res,
  prologue_run_2_10.res,
  prologue_run_2_11.res,
  prologue_run_2_12.res,
  prologue_run_3_0.res,
  prologue_run_3_1.res,
  prologue_run_3_2.res,
  prologue_run_3_3.res,
  prologue_run_3_4.res,
  prologue_run_3_5.res,
  prologue_run_3_6.res,
  prologue_run_3_7.res,
  prologue_run_3_8.res,
  prologue_run_3_9.res,
  prologue_run_3_10.res,
  prologue_run_3_11.res,
  prologue_run_3_12.res,
  prologue_run_4_0.res,
  prologue_run_4_1.res,
  prologue_run_4_2.res,
  prologue_run_4_3.res,
  prologue_run_4_4.res,
  prologue_run_4_5.res,
  prologue_run_4_6.res,
  prologue_run_4_7.res,
  prologue_run_4_8.res,
  prologue_run_4_9.res,
  prologue_run_4_10.res,
  prologue_run_4_11.res,
  prologue_run_4_12.res,
  prologue_run_5_0.res,
  prologue_run_5_1.res,
  prologue_run_5_2.res,
  prologue_run_5_3.res,
  prologue_run_5_4.res,
  prologue_run_5_5.res,
  prologue_run_5_6.res,
  prologue_run_5_7.res,
  prologue_run_5_8.res,
  prologue_run_5_9.res,
  prologue_run_5_10.res,
  prologue_run_5_11.res,
  prologue_run_5_12.res,
  prologue_run_6_0.res,
  prologue_run_6_1.res,
  prologue_run_6_2.res,
  prologue_run_6_3.res,
  prologue_run_6_4.res,
  prologue_run_6_5.res,
  prologue_run_6_6.res,
  prologue_run_6_7.res,
  prologue_run_6_8.res,
  prologue_run_6_9.res,
  prologue_run_6_10.res,
  prologue_run_6_11.res,
  prologue_run_6_12.res,
  prologue_run_7_0.res,
  prologue_run_7_1.res,
  prologue_run_7_2.res,
  prologue_run_7_3.res,
  prologue_run_7_4.res,
  prologue_run_7_5.res,
  prologue_run_7_6.res,
  prologue_run_7_7.res,
  prologue_run_7_8.res,
  prologue_run_7_9.res,
  prologue_run_7_10.res,
  prologue_run_7_11.res,
  prologue_run_7_12.res,
  prologue_run_8_0.res,
  prologue_run_8_1.res,
  prologue_run_8_2.res,
  prologue_run_8_3.res,
  prologue_run_8_4.res,
  prologue_run_8_5.res,
  prologue_run_8_6.res,
  prologue_run_8_7.res,
  prologue_run_8_8.res,
  prologue_run_8_9.res,
  prologue_run_8_10.res,
  prologue_run_8_11.res,
  prologue_run_8_12.res,
  prologue_run_9_0.res,
  prologue_run_9_1.res,
  prologue_run_9_2.res,
  prologue_run_9_3.res,
  prologue_run_9_4.res,
  prologue_run_9_5.res,
  prologue_run_9_6.res,
  prologue_run_9_7.res,
  prologue_run_9_8.res,
  prologue_run_9_9.res,
  prologue_run_9_10.res,
  prologue_run_9_11.res,
  prologue_run_9_12.res,
  prologue_run_10_0.res,
  prologue_run_10_1.res,
  prologue_run_10_2.res,
  prologue_run_10_3.res,
  prologue_run_10_4.res,
  prologue_run_10_5.res,
  prologue_run_10_6.res,
  prologue_run_10_7.res,
  prologue_run_10_8.res,
  prologue_run_10_9.res,
  prologue_run_10_10.res,
  prologue_run_10_11.res,
  prologue_run_10_12.res,
  prologue_run_11_0.res,
  prologue_run_11_1.res,
  prologue_run_11_2.res,
  prologue_run_11_3.res,
  prologue_run_11_4.res,
  prologue_run_11_5.res,
  prologue_run_11_6.res,
  prologue_run_11_7.res,
  prologue_run_11_8.res,
  prologue_run_11_9.res,
  prologue_run_11_10.res,
  prologue_run_11_11.res,
  prologue_run_11_12.res,
  prologue_run_12_0.res,
  prologue_run_12_1.res,
  prologue_run_12_2.res,
  prologue_run_12_3.res,
  prologue_run_12_4.res,
  prologue_run_12_5.res,
  prologue_run_12_6.res,
  prologue_run_12_7.res,
  prologue_run_12_8.res,
  prologue_run_12_9.res,
  prologue_run_12_10.res,
  prologue_run_12_11.res,
  prologue_run_12_12.res]

def prologue (depth height : Fin 13) : Result :=
  prologue_results.getD (13 * depth.val + height.val) firstPrologue.res

theorem prologue_computed (depth height : Fin 13) :
    pathRun {} ShrincsMachine.signImage 7320 20 7268 (entry depth height) =
      some (prologue depth height) := by
  fin_cases depth <;> fin_cases height
  · exact prologue_run_0_0
  · exact prologue_run_0_1
  · exact prologue_run_0_2
  · exact prologue_run_0_3
  · exact prologue_run_0_4
  · exact prologue_run_0_5
  · exact prologue_run_0_6
  · exact prologue_run_0_7
  · exact prologue_run_0_8
  · exact prologue_run_0_9
  · exact prologue_run_0_10
  · exact prologue_run_0_11
  · exact prologue_run_0_12
  · exact prologue_run_1_0
  · exact prologue_run_1_1
  · exact prologue_run_1_2
  · exact prologue_run_1_3
  · exact prologue_run_1_4
  · exact prologue_run_1_5
  · exact prologue_run_1_6
  · exact prologue_run_1_7
  · exact prologue_run_1_8
  · exact prologue_run_1_9
  · exact prologue_run_1_10
  · exact prologue_run_1_11
  · exact prologue_run_1_12
  · exact prologue_run_2_0
  · exact prologue_run_2_1
  · exact prologue_run_2_2
  · exact prologue_run_2_3
  · exact prologue_run_2_4
  · exact prologue_run_2_5
  · exact prologue_run_2_6
  · exact prologue_run_2_7
  · exact prologue_run_2_8
  · exact prologue_run_2_9
  · exact prologue_run_2_10
  · exact prologue_run_2_11
  · exact prologue_run_2_12
  · exact prologue_run_3_0
  · exact prologue_run_3_1
  · exact prologue_run_3_2
  · exact prologue_run_3_3
  · exact prologue_run_3_4
  · exact prologue_run_3_5
  · exact prologue_run_3_6
  · exact prologue_run_3_7
  · exact prologue_run_3_8
  · exact prologue_run_3_9
  · exact prologue_run_3_10
  · exact prologue_run_3_11
  · exact prologue_run_3_12
  · exact prologue_run_4_0
  · exact prologue_run_4_1
  · exact prologue_run_4_2
  · exact prologue_run_4_3
  · exact prologue_run_4_4
  · exact prologue_run_4_5
  · exact prologue_run_4_6
  · exact prologue_run_4_7
  · exact prologue_run_4_8
  · exact prologue_run_4_9
  · exact prologue_run_4_10
  · exact prologue_run_4_11
  · exact prologue_run_4_12
  · exact prologue_run_5_0
  · exact prologue_run_5_1
  · exact prologue_run_5_2
  · exact prologue_run_5_3
  · exact prologue_run_5_4
  · exact prologue_run_5_5
  · exact prologue_run_5_6
  · exact prologue_run_5_7
  · exact prologue_run_5_8
  · exact prologue_run_5_9
  · exact prologue_run_5_10
  · exact prologue_run_5_11
  · exact prologue_run_5_12
  · exact prologue_run_6_0
  · exact prologue_run_6_1
  · exact prologue_run_6_2
  · exact prologue_run_6_3
  · exact prologue_run_6_4
  · exact prologue_run_6_5
  · exact prologue_run_6_6
  · exact prologue_run_6_7
  · exact prologue_run_6_8
  · exact prologue_run_6_9
  · exact prologue_run_6_10
  · exact prologue_run_6_11
  · exact prologue_run_6_12
  · exact prologue_run_7_0
  · exact prologue_run_7_1
  · exact prologue_run_7_2
  · exact prologue_run_7_3
  · exact prologue_run_7_4
  · exact prologue_run_7_5
  · exact prologue_run_7_6
  · exact prologue_run_7_7
  · exact prologue_run_7_8
  · exact prologue_run_7_9
  · exact prologue_run_7_10
  · exact prologue_run_7_11
  · exact prologue_run_7_12
  · exact prologue_run_8_0
  · exact prologue_run_8_1
  · exact prologue_run_8_2
  · exact prologue_run_8_3
  · exact prologue_run_8_4
  · exact prologue_run_8_5
  · exact prologue_run_8_6
  · exact prologue_run_8_7
  · exact prologue_run_8_8
  · exact prologue_run_8_9
  · exact prologue_run_8_10
  · exact prologue_run_8_11
  · exact prologue_run_8_12
  · exact prologue_run_9_0
  · exact prologue_run_9_1
  · exact prologue_run_9_2
  · exact prologue_run_9_3
  · exact prologue_run_9_4
  · exact prologue_run_9_5
  · exact prologue_run_9_6
  · exact prologue_run_9_7
  · exact prologue_run_9_8
  · exact prologue_run_9_9
  · exact prologue_run_9_10
  · exact prologue_run_9_11
  · exact prologue_run_9_12
  · exact prologue_run_10_0
  · exact prologue_run_10_1
  · exact prologue_run_10_2
  · exact prologue_run_10_3
  · exact prologue_run_10_4
  · exact prologue_run_10_5
  · exact prologue_run_10_6
  · exact prologue_run_10_7
  · exact prologue_run_10_8
  · exact prologue_run_10_9
  · exact prologue_run_10_10
  · exact prologue_run_10_11
  · exact prologue_run_10_12
  · exact prologue_run_11_0
  · exact prologue_run_11_1
  · exact prologue_run_11_2
  · exact prologue_run_11_3
  · exact prologue_run_11_4
  · exact prologue_run_11_5
  · exact prologue_run_11_6
  · exact prologue_run_11_7
  · exact prologue_run_11_8
  · exact prologue_run_11_9
  · exact prologue_run_11_10
  · exact prologue_run_11_11
  · exact prologue_run_11_12
  · exact prologue_run_12_0
  · exact prologue_run_12_1
  · exact prologue_run_12_2
  · exact prologue_run_12_3
  · exact prologue_run_12_4
  · exact prologue_run_12_5
  · exact prologue_run_12_6
  · exact prologue_run_12_7
  · exact prologue_run_12_8
  · exact prologue_run_12_9
  · exact prologue_run_12_10
  · exact prologue_run_12_11
  · exact prologue_run_12_12

theorem prologue_steps (s : MachineState) (depth height : Fin 13) :
    Steps ShrincsMachine.signImage ((entry depth height).toState s 7268) 13 13
      ((prologue depth height).toState s) := by
  have h := (pathRun_sound {} ShrincsMachine.signImage 7320 s _ _ _ _
    (prologue_computed depth height) ((Oblig.all_iff s (prologue depth height).st.obl).mp
      (by fin_cases depth <;> fin_cases height <;> exact True.intro))).1
  have counts : (prologue depth height).steps = 13 ∧ (prologue depth height).cycles = 13 := by
    fin_cases depth <;> fin_cases height <;> exact ⟨rfl,rfl⟩
  exact h.of_eq counts.1 counts.2

shrincs_block firstLeft := pathRun {} ShrincsMachine.signImage 7268 20 7320 (prologue 0 1).st

def left (depth : Fin 13) (height : Fin 12) : Result :=
  (pathRun {} ShrincsMachine.signImage 7268 20 7320
    (prologue depth ⟨height.val+1,by omega⟩).st).getD firstLeft.res

theorem left_computed (depth : Fin 13) (height : Fin 12) :
    pathRun {} ShrincsMachine.signImage 7268 20 7320
      (prologue depth ⟨height.val+1,by omega⟩).st = some (left depth height) := by
  fin_cases depth <;> fin_cases height <;> rfl

theorem left_steps (s : MachineState) (depth : Fin 13) (height : Fin 12) :
    Steps ShrincsMachine.signImage ((prologue depth ⟨height.val+1,by omega⟩).toState s)
      10 10 ((left depth height).toState s) := by
  have h := (pathRun_sound {} ShrincsMachine.signImage 7268 s _ _ _ _
    (left_computed depth height) ((Oblig.all_iff s (left depth height).st.obl).mp
      (by fin_cases depth <;> fin_cases height <;> exact True.intro))).1
  have counts : (left depth height).steps = 10 ∧ (left depth height).cycles = 10 := by
    fin_cases depth <;> fin_cases height <;> exact ⟨rfl,rfl⟩
  have hp : (prologue depth ⟨height.val+1,by omega⟩).pc = .c 7320 := by
    fin_cases depth <;> fin_cases height <;> rfl
  simpa only [Result.toState, hp, E.eval] using h.of_eq counts.1 counts.2

theorem descent_steps (s : MachineState) (depth : Fin 13) (height : Fin 12) :
    Steps ShrincsMachine.signImage ((entry depth ⟨height.val+1,by omega⟩).toState s 7268)
      23 23 ((left depth height).toState s) :=
  (prologue_steps s depth ⟨height.val+1,by omega⟩).trans (left_steps s depth height)

theorem child_arguments (s : MachineState) (depth : Fin 13) (height : Fin 12) :
    ((left depth height).toState s).pc = 7268 ∧
    ((left depth height).toState s).getReg .x10 = s.getReg .x10 ∧
    ((left depth height).toState s).getReg .x11 = s.getReg .x11 ∧
    ((left depth height).toState s).getReg .x12 = BitVec.ofNat 64 height.val ∧
    ((left depth height).toState s).getReg .x13 = ((s.getReg .x13).setWidth 32 <<< 1).signExtend 64 ∧
    ((left depth height).toState s).getReg .x2 = BitVec.ofNat 64 (nodeStack depth-208) ∧
    ((left depth height).toState s).getReg .x1 = 7360 ∧
    ((left depth height).toState s).getReg .x20 = BitVec.ofNat 64 height.val := by
  fin_cases depth <;> fin_cases height <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end ShrincsGolfCandidate.ShrincsSignForsDescent
#print axioms ShrincsGolfCandidate.ShrincsSignForsDescent.descent_steps
