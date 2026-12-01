import ShrincsGolfCandidate.ShrincsSignEntry

/-! Store a FORS authentication node and advance the signing height loop. -/
namespace ShrincsGolfCandidate.ShrincsSignForsSiblingStore
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

def pointer (tree : Fin 10) (height : Fin 13) : Nat := 263+224*tree.val+16*height.val

def entry (tree : Fin 10) (height : Fin 13) : SymState :=
  let regs := RegFile.init.set .x18 (.c (BitVec.ofNat 64 height.val))
  let regs := regs.set .x20 (.c (BitVec.ofNat 64 (pointer tree height)))
  { SymState.init with regs := regs.set .x23 (.c 13) }

def stop (height : Fin 13) : Word := if height.val < 12 then 7268 else 5600

def count (height : Fin 13) : Nat := if height.val < 12 then 40 else 33

shrincs_block first := pathRun {} ShrincsMachine.signImage 7268 60 5468 (entry 0 0)

-- Each case of `frame` is executed once; `frame` only looks the results up.
shrincs_block frame_run_0_0 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨0, by decide⟩) 60 5468 (entry ⟨0, by decide⟩ ⟨0, by decide⟩)
shrincs_block frame_run_0_1 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨1, by decide⟩) 60 5468 (entry ⟨0, by decide⟩ ⟨1, by decide⟩)
shrincs_block frame_run_0_2 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨2, by decide⟩) 60 5468 (entry ⟨0, by decide⟩ ⟨2, by decide⟩)
shrincs_block frame_run_0_3 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨3, by decide⟩) 60 5468 (entry ⟨0, by decide⟩ ⟨3, by decide⟩)
shrincs_block frame_run_0_4 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨4, by decide⟩) 60 5468 (entry ⟨0, by decide⟩ ⟨4, by decide⟩)
shrincs_block frame_run_0_5 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨5, by decide⟩) 60 5468 (entry ⟨0, by decide⟩ ⟨5, by decide⟩)
shrincs_block frame_run_0_6 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨6, by decide⟩) 60 5468 (entry ⟨0, by decide⟩ ⟨6, by decide⟩)
shrincs_block frame_run_0_7 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨7, by decide⟩) 60 5468 (entry ⟨0, by decide⟩ ⟨7, by decide⟩)
shrincs_block frame_run_0_8 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨8, by decide⟩) 60 5468 (entry ⟨0, by decide⟩ ⟨8, by decide⟩)
shrincs_block frame_run_0_9 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨9, by decide⟩) 60 5468 (entry ⟨0, by decide⟩ ⟨9, by decide⟩)
shrincs_block frame_run_0_10 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨10, by decide⟩) 60 5468 (entry ⟨0, by decide⟩ ⟨10, by decide⟩)
shrincs_block frame_run_0_11 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨11, by decide⟩) 60 5468 (entry ⟨0, by decide⟩ ⟨11, by decide⟩)
shrincs_block frame_run_0_12 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨12, by decide⟩) 60 5468 (entry ⟨0, by decide⟩ ⟨12, by decide⟩)
shrincs_block frame_run_1_0 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨0, by decide⟩) 60 5468 (entry ⟨1, by decide⟩ ⟨0, by decide⟩)
shrincs_block frame_run_1_1 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨1, by decide⟩) 60 5468 (entry ⟨1, by decide⟩ ⟨1, by decide⟩)
shrincs_block frame_run_1_2 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨2, by decide⟩) 60 5468 (entry ⟨1, by decide⟩ ⟨2, by decide⟩)
shrincs_block frame_run_1_3 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨3, by decide⟩) 60 5468 (entry ⟨1, by decide⟩ ⟨3, by decide⟩)
shrincs_block frame_run_1_4 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨4, by decide⟩) 60 5468 (entry ⟨1, by decide⟩ ⟨4, by decide⟩)
shrincs_block frame_run_1_5 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨5, by decide⟩) 60 5468 (entry ⟨1, by decide⟩ ⟨5, by decide⟩)
shrincs_block frame_run_1_6 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨6, by decide⟩) 60 5468 (entry ⟨1, by decide⟩ ⟨6, by decide⟩)
shrincs_block frame_run_1_7 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨7, by decide⟩) 60 5468 (entry ⟨1, by decide⟩ ⟨7, by decide⟩)
shrincs_block frame_run_1_8 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨8, by decide⟩) 60 5468 (entry ⟨1, by decide⟩ ⟨8, by decide⟩)
shrincs_block frame_run_1_9 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨9, by decide⟩) 60 5468 (entry ⟨1, by decide⟩ ⟨9, by decide⟩)
shrincs_block frame_run_1_10 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨10, by decide⟩) 60 5468 (entry ⟨1, by decide⟩ ⟨10, by decide⟩)
shrincs_block frame_run_1_11 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨11, by decide⟩) 60 5468 (entry ⟨1, by decide⟩ ⟨11, by decide⟩)
shrincs_block frame_run_1_12 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨12, by decide⟩) 60 5468 (entry ⟨1, by decide⟩ ⟨12, by decide⟩)
shrincs_block frame_run_2_0 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨0, by decide⟩) 60 5468 (entry ⟨2, by decide⟩ ⟨0, by decide⟩)
shrincs_block frame_run_2_1 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨1, by decide⟩) 60 5468 (entry ⟨2, by decide⟩ ⟨1, by decide⟩)
shrincs_block frame_run_2_2 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨2, by decide⟩) 60 5468 (entry ⟨2, by decide⟩ ⟨2, by decide⟩)
shrincs_block frame_run_2_3 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨3, by decide⟩) 60 5468 (entry ⟨2, by decide⟩ ⟨3, by decide⟩)
shrincs_block frame_run_2_4 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨4, by decide⟩) 60 5468 (entry ⟨2, by decide⟩ ⟨4, by decide⟩)
shrincs_block frame_run_2_5 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨5, by decide⟩) 60 5468 (entry ⟨2, by decide⟩ ⟨5, by decide⟩)
shrincs_block frame_run_2_6 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨6, by decide⟩) 60 5468 (entry ⟨2, by decide⟩ ⟨6, by decide⟩)
shrincs_block frame_run_2_7 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨7, by decide⟩) 60 5468 (entry ⟨2, by decide⟩ ⟨7, by decide⟩)
shrincs_block frame_run_2_8 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨8, by decide⟩) 60 5468 (entry ⟨2, by decide⟩ ⟨8, by decide⟩)
shrincs_block frame_run_2_9 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨9, by decide⟩) 60 5468 (entry ⟨2, by decide⟩ ⟨9, by decide⟩)
shrincs_block frame_run_2_10 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨10, by decide⟩) 60 5468 (entry ⟨2, by decide⟩ ⟨10, by decide⟩)
shrincs_block frame_run_2_11 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨11, by decide⟩) 60 5468 (entry ⟨2, by decide⟩ ⟨11, by decide⟩)
shrincs_block frame_run_2_12 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨12, by decide⟩) 60 5468 (entry ⟨2, by decide⟩ ⟨12, by decide⟩)
shrincs_block frame_run_3_0 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨0, by decide⟩) 60 5468 (entry ⟨3, by decide⟩ ⟨0, by decide⟩)
shrincs_block frame_run_3_1 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨1, by decide⟩) 60 5468 (entry ⟨3, by decide⟩ ⟨1, by decide⟩)
shrincs_block frame_run_3_2 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨2, by decide⟩) 60 5468 (entry ⟨3, by decide⟩ ⟨2, by decide⟩)
shrincs_block frame_run_3_3 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨3, by decide⟩) 60 5468 (entry ⟨3, by decide⟩ ⟨3, by decide⟩)
shrincs_block frame_run_3_4 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨4, by decide⟩) 60 5468 (entry ⟨3, by decide⟩ ⟨4, by decide⟩)
shrincs_block frame_run_3_5 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨5, by decide⟩) 60 5468 (entry ⟨3, by decide⟩ ⟨5, by decide⟩)
shrincs_block frame_run_3_6 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨6, by decide⟩) 60 5468 (entry ⟨3, by decide⟩ ⟨6, by decide⟩)
shrincs_block frame_run_3_7 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨7, by decide⟩) 60 5468 (entry ⟨3, by decide⟩ ⟨7, by decide⟩)
shrincs_block frame_run_3_8 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨8, by decide⟩) 60 5468 (entry ⟨3, by decide⟩ ⟨8, by decide⟩)
shrincs_block frame_run_3_9 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨9, by decide⟩) 60 5468 (entry ⟨3, by decide⟩ ⟨9, by decide⟩)
shrincs_block frame_run_3_10 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨10, by decide⟩) 60 5468 (entry ⟨3, by decide⟩ ⟨10, by decide⟩)
shrincs_block frame_run_3_11 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨11, by decide⟩) 60 5468 (entry ⟨3, by decide⟩ ⟨11, by decide⟩)
shrincs_block frame_run_3_12 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨12, by decide⟩) 60 5468 (entry ⟨3, by decide⟩ ⟨12, by decide⟩)
shrincs_block frame_run_4_0 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨0, by decide⟩) 60 5468 (entry ⟨4, by decide⟩ ⟨0, by decide⟩)
shrincs_block frame_run_4_1 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨1, by decide⟩) 60 5468 (entry ⟨4, by decide⟩ ⟨1, by decide⟩)
shrincs_block frame_run_4_2 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨2, by decide⟩) 60 5468 (entry ⟨4, by decide⟩ ⟨2, by decide⟩)
shrincs_block frame_run_4_3 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨3, by decide⟩) 60 5468 (entry ⟨4, by decide⟩ ⟨3, by decide⟩)
shrincs_block frame_run_4_4 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨4, by decide⟩) 60 5468 (entry ⟨4, by decide⟩ ⟨4, by decide⟩)
shrincs_block frame_run_4_5 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨5, by decide⟩) 60 5468 (entry ⟨4, by decide⟩ ⟨5, by decide⟩)
shrincs_block frame_run_4_6 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨6, by decide⟩) 60 5468 (entry ⟨4, by decide⟩ ⟨6, by decide⟩)
shrincs_block frame_run_4_7 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨7, by decide⟩) 60 5468 (entry ⟨4, by decide⟩ ⟨7, by decide⟩)
shrincs_block frame_run_4_8 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨8, by decide⟩) 60 5468 (entry ⟨4, by decide⟩ ⟨8, by decide⟩)
shrincs_block frame_run_4_9 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨9, by decide⟩) 60 5468 (entry ⟨4, by decide⟩ ⟨9, by decide⟩)
shrincs_block frame_run_4_10 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨10, by decide⟩) 60 5468 (entry ⟨4, by decide⟩ ⟨10, by decide⟩)
shrincs_block frame_run_4_11 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨11, by decide⟩) 60 5468 (entry ⟨4, by decide⟩ ⟨11, by decide⟩)
shrincs_block frame_run_4_12 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨12, by decide⟩) 60 5468 (entry ⟨4, by decide⟩ ⟨12, by decide⟩)
shrincs_block frame_run_5_0 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨0, by decide⟩) 60 5468 (entry ⟨5, by decide⟩ ⟨0, by decide⟩)
shrincs_block frame_run_5_1 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨1, by decide⟩) 60 5468 (entry ⟨5, by decide⟩ ⟨1, by decide⟩)
shrincs_block frame_run_5_2 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨2, by decide⟩) 60 5468 (entry ⟨5, by decide⟩ ⟨2, by decide⟩)
shrincs_block frame_run_5_3 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨3, by decide⟩) 60 5468 (entry ⟨5, by decide⟩ ⟨3, by decide⟩)
shrincs_block frame_run_5_4 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨4, by decide⟩) 60 5468 (entry ⟨5, by decide⟩ ⟨4, by decide⟩)
shrincs_block frame_run_5_5 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨5, by decide⟩) 60 5468 (entry ⟨5, by decide⟩ ⟨5, by decide⟩)
shrincs_block frame_run_5_6 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨6, by decide⟩) 60 5468 (entry ⟨5, by decide⟩ ⟨6, by decide⟩)
shrincs_block frame_run_5_7 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨7, by decide⟩) 60 5468 (entry ⟨5, by decide⟩ ⟨7, by decide⟩)
shrincs_block frame_run_5_8 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨8, by decide⟩) 60 5468 (entry ⟨5, by decide⟩ ⟨8, by decide⟩)
shrincs_block frame_run_5_9 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨9, by decide⟩) 60 5468 (entry ⟨5, by decide⟩ ⟨9, by decide⟩)
shrincs_block frame_run_5_10 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨10, by decide⟩) 60 5468 (entry ⟨5, by decide⟩ ⟨10, by decide⟩)
shrincs_block frame_run_5_11 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨11, by decide⟩) 60 5468 (entry ⟨5, by decide⟩ ⟨11, by decide⟩)
shrincs_block frame_run_5_12 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨12, by decide⟩) 60 5468 (entry ⟨5, by decide⟩ ⟨12, by decide⟩)
shrincs_block frame_run_6_0 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨0, by decide⟩) 60 5468 (entry ⟨6, by decide⟩ ⟨0, by decide⟩)
shrincs_block frame_run_6_1 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨1, by decide⟩) 60 5468 (entry ⟨6, by decide⟩ ⟨1, by decide⟩)
shrincs_block frame_run_6_2 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨2, by decide⟩) 60 5468 (entry ⟨6, by decide⟩ ⟨2, by decide⟩)
shrincs_block frame_run_6_3 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨3, by decide⟩) 60 5468 (entry ⟨6, by decide⟩ ⟨3, by decide⟩)
shrincs_block frame_run_6_4 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨4, by decide⟩) 60 5468 (entry ⟨6, by decide⟩ ⟨4, by decide⟩)
shrincs_block frame_run_6_5 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨5, by decide⟩) 60 5468 (entry ⟨6, by decide⟩ ⟨5, by decide⟩)
shrincs_block frame_run_6_6 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨6, by decide⟩) 60 5468 (entry ⟨6, by decide⟩ ⟨6, by decide⟩)
shrincs_block frame_run_6_7 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨7, by decide⟩) 60 5468 (entry ⟨6, by decide⟩ ⟨7, by decide⟩)
shrincs_block frame_run_6_8 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨8, by decide⟩) 60 5468 (entry ⟨6, by decide⟩ ⟨8, by decide⟩)
shrincs_block frame_run_6_9 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨9, by decide⟩) 60 5468 (entry ⟨6, by decide⟩ ⟨9, by decide⟩)
shrincs_block frame_run_6_10 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨10, by decide⟩) 60 5468 (entry ⟨6, by decide⟩ ⟨10, by decide⟩)
shrincs_block frame_run_6_11 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨11, by decide⟩) 60 5468 (entry ⟨6, by decide⟩ ⟨11, by decide⟩)
shrincs_block frame_run_6_12 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨12, by decide⟩) 60 5468 (entry ⟨6, by decide⟩ ⟨12, by decide⟩)
shrincs_block frame_run_7_0 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨0, by decide⟩) 60 5468 (entry ⟨7, by decide⟩ ⟨0, by decide⟩)
shrincs_block frame_run_7_1 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨1, by decide⟩) 60 5468 (entry ⟨7, by decide⟩ ⟨1, by decide⟩)
shrincs_block frame_run_7_2 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨2, by decide⟩) 60 5468 (entry ⟨7, by decide⟩ ⟨2, by decide⟩)
shrincs_block frame_run_7_3 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨3, by decide⟩) 60 5468 (entry ⟨7, by decide⟩ ⟨3, by decide⟩)
shrincs_block frame_run_7_4 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨4, by decide⟩) 60 5468 (entry ⟨7, by decide⟩ ⟨4, by decide⟩)
shrincs_block frame_run_7_5 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨5, by decide⟩) 60 5468 (entry ⟨7, by decide⟩ ⟨5, by decide⟩)
shrincs_block frame_run_7_6 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨6, by decide⟩) 60 5468 (entry ⟨7, by decide⟩ ⟨6, by decide⟩)
shrincs_block frame_run_7_7 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨7, by decide⟩) 60 5468 (entry ⟨7, by decide⟩ ⟨7, by decide⟩)
shrincs_block frame_run_7_8 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨8, by decide⟩) 60 5468 (entry ⟨7, by decide⟩ ⟨8, by decide⟩)
shrincs_block frame_run_7_9 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨9, by decide⟩) 60 5468 (entry ⟨7, by decide⟩ ⟨9, by decide⟩)
shrincs_block frame_run_7_10 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨10, by decide⟩) 60 5468 (entry ⟨7, by decide⟩ ⟨10, by decide⟩)
shrincs_block frame_run_7_11 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨11, by decide⟩) 60 5468 (entry ⟨7, by decide⟩ ⟨11, by decide⟩)
shrincs_block frame_run_7_12 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨12, by decide⟩) 60 5468 (entry ⟨7, by decide⟩ ⟨12, by decide⟩)
shrincs_block frame_run_8_0 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨0, by decide⟩) 60 5468 (entry ⟨8, by decide⟩ ⟨0, by decide⟩)
shrincs_block frame_run_8_1 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨1, by decide⟩) 60 5468 (entry ⟨8, by decide⟩ ⟨1, by decide⟩)
shrincs_block frame_run_8_2 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨2, by decide⟩) 60 5468 (entry ⟨8, by decide⟩ ⟨2, by decide⟩)
shrincs_block frame_run_8_3 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨3, by decide⟩) 60 5468 (entry ⟨8, by decide⟩ ⟨3, by decide⟩)
shrincs_block frame_run_8_4 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨4, by decide⟩) 60 5468 (entry ⟨8, by decide⟩ ⟨4, by decide⟩)
shrincs_block frame_run_8_5 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨5, by decide⟩) 60 5468 (entry ⟨8, by decide⟩ ⟨5, by decide⟩)
shrincs_block frame_run_8_6 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨6, by decide⟩) 60 5468 (entry ⟨8, by decide⟩ ⟨6, by decide⟩)
shrincs_block frame_run_8_7 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨7, by decide⟩) 60 5468 (entry ⟨8, by decide⟩ ⟨7, by decide⟩)
shrincs_block frame_run_8_8 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨8, by decide⟩) 60 5468 (entry ⟨8, by decide⟩ ⟨8, by decide⟩)
shrincs_block frame_run_8_9 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨9, by decide⟩) 60 5468 (entry ⟨8, by decide⟩ ⟨9, by decide⟩)
shrincs_block frame_run_8_10 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨10, by decide⟩) 60 5468 (entry ⟨8, by decide⟩ ⟨10, by decide⟩)
shrincs_block frame_run_8_11 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨11, by decide⟩) 60 5468 (entry ⟨8, by decide⟩ ⟨11, by decide⟩)
shrincs_block frame_run_8_12 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨12, by decide⟩) 60 5468 (entry ⟨8, by decide⟩ ⟨12, by decide⟩)
shrincs_block frame_run_9_0 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨0, by decide⟩) 60 5468 (entry ⟨9, by decide⟩ ⟨0, by decide⟩)
shrincs_block frame_run_9_1 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨1, by decide⟩) 60 5468 (entry ⟨9, by decide⟩ ⟨1, by decide⟩)
shrincs_block frame_run_9_2 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨2, by decide⟩) 60 5468 (entry ⟨9, by decide⟩ ⟨2, by decide⟩)
shrincs_block frame_run_9_3 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨3, by decide⟩) 60 5468 (entry ⟨9, by decide⟩ ⟨3, by decide⟩)
shrincs_block frame_run_9_4 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨4, by decide⟩) 60 5468 (entry ⟨9, by decide⟩ ⟨4, by decide⟩)
shrincs_block frame_run_9_5 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨5, by decide⟩) 60 5468 (entry ⟨9, by decide⟩ ⟨5, by decide⟩)
shrincs_block frame_run_9_6 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨6, by decide⟩) 60 5468 (entry ⟨9, by decide⟩ ⟨6, by decide⟩)
shrincs_block frame_run_9_7 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨7, by decide⟩) 60 5468 (entry ⟨9, by decide⟩ ⟨7, by decide⟩)
shrincs_block frame_run_9_8 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨8, by decide⟩) 60 5468 (entry ⟨9, by decide⟩ ⟨8, by decide⟩)
shrincs_block frame_run_9_9 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨9, by decide⟩) 60 5468 (entry ⟨9, by decide⟩ ⟨9, by decide⟩)
shrincs_block frame_run_9_10 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨10, by decide⟩) 60 5468 (entry ⟨9, by decide⟩ ⟨10, by decide⟩)
shrincs_block frame_run_9_11 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨11, by decide⟩) 60 5468 (entry ⟨9, by decide⟩ ⟨11, by decide⟩)
shrincs_block frame_run_9_12 :=
  pathRun {} ShrincsMachine.signImage (stop ⟨12, by decide⟩) 60 5468 (entry ⟨9, by decide⟩ ⟨12, by decide⟩)

def frame_results : List Result := [
  frame_run_0_0.res,
  frame_run_0_1.res,
  frame_run_0_2.res,
  frame_run_0_3.res,
  frame_run_0_4.res,
  frame_run_0_5.res,
  frame_run_0_6.res,
  frame_run_0_7.res,
  frame_run_0_8.res,
  frame_run_0_9.res,
  frame_run_0_10.res,
  frame_run_0_11.res,
  frame_run_0_12.res,
  frame_run_1_0.res,
  frame_run_1_1.res,
  frame_run_1_2.res,
  frame_run_1_3.res,
  frame_run_1_4.res,
  frame_run_1_5.res,
  frame_run_1_6.res,
  frame_run_1_7.res,
  frame_run_1_8.res,
  frame_run_1_9.res,
  frame_run_1_10.res,
  frame_run_1_11.res,
  frame_run_1_12.res,
  frame_run_2_0.res,
  frame_run_2_1.res,
  frame_run_2_2.res,
  frame_run_2_3.res,
  frame_run_2_4.res,
  frame_run_2_5.res,
  frame_run_2_6.res,
  frame_run_2_7.res,
  frame_run_2_8.res,
  frame_run_2_9.res,
  frame_run_2_10.res,
  frame_run_2_11.res,
  frame_run_2_12.res,
  frame_run_3_0.res,
  frame_run_3_1.res,
  frame_run_3_2.res,
  frame_run_3_3.res,
  frame_run_3_4.res,
  frame_run_3_5.res,
  frame_run_3_6.res,
  frame_run_3_7.res,
  frame_run_3_8.res,
  frame_run_3_9.res,
  frame_run_3_10.res,
  frame_run_3_11.res,
  frame_run_3_12.res,
  frame_run_4_0.res,
  frame_run_4_1.res,
  frame_run_4_2.res,
  frame_run_4_3.res,
  frame_run_4_4.res,
  frame_run_4_5.res,
  frame_run_4_6.res,
  frame_run_4_7.res,
  frame_run_4_8.res,
  frame_run_4_9.res,
  frame_run_4_10.res,
  frame_run_4_11.res,
  frame_run_4_12.res,
  frame_run_5_0.res,
  frame_run_5_1.res,
  frame_run_5_2.res,
  frame_run_5_3.res,
  frame_run_5_4.res,
  frame_run_5_5.res,
  frame_run_5_6.res,
  frame_run_5_7.res,
  frame_run_5_8.res,
  frame_run_5_9.res,
  frame_run_5_10.res,
  frame_run_5_11.res,
  frame_run_5_12.res,
  frame_run_6_0.res,
  frame_run_6_1.res,
  frame_run_6_2.res,
  frame_run_6_3.res,
  frame_run_6_4.res,
  frame_run_6_5.res,
  frame_run_6_6.res,
  frame_run_6_7.res,
  frame_run_6_8.res,
  frame_run_6_9.res,
  frame_run_6_10.res,
  frame_run_6_11.res,
  frame_run_6_12.res,
  frame_run_7_0.res,
  frame_run_7_1.res,
  frame_run_7_2.res,
  frame_run_7_3.res,
  frame_run_7_4.res,
  frame_run_7_5.res,
  frame_run_7_6.res,
  frame_run_7_7.res,
  frame_run_7_8.res,
  frame_run_7_9.res,
  frame_run_7_10.res,
  frame_run_7_11.res,
  frame_run_7_12.res,
  frame_run_8_0.res,
  frame_run_8_1.res,
  frame_run_8_2.res,
  frame_run_8_3.res,
  frame_run_8_4.res,
  frame_run_8_5.res,
  frame_run_8_6.res,
  frame_run_8_7.res,
  frame_run_8_8.res,
  frame_run_8_9.res,
  frame_run_8_10.res,
  frame_run_8_11.res,
  frame_run_8_12.res,
  frame_run_9_0.res,
  frame_run_9_1.res,
  frame_run_9_2.res,
  frame_run_9_3.res,
  frame_run_9_4.res,
  frame_run_9_5.res,
  frame_run_9_6.res,
  frame_run_9_7.res,
  frame_run_9_8.res,
  frame_run_9_9.res,
  frame_run_9_10.res,
  frame_run_9_11.res,
  frame_run_9_12.res]

def frame (tree : Fin 10) (height : Fin 13) : Result :=
  frame_results.getD (13 * tree.val + height.val) first.res

theorem computed (tree : Fin 10) (height : Fin 13) :
    pathRun {} ShrincsMachine.signImage (stop height) 60 5468 (entry tree height) =
      some (frame tree height) := by
  fin_cases tree <;> fin_cases height
  · exact frame_run_0_0
  · exact frame_run_0_1
  · exact frame_run_0_2
  · exact frame_run_0_3
  · exact frame_run_0_4
  · exact frame_run_0_5
  · exact frame_run_0_6
  · exact frame_run_0_7
  · exact frame_run_0_8
  · exact frame_run_0_9
  · exact frame_run_0_10
  · exact frame_run_0_11
  · exact frame_run_0_12
  · exact frame_run_1_0
  · exact frame_run_1_1
  · exact frame_run_1_2
  · exact frame_run_1_3
  · exact frame_run_1_4
  · exact frame_run_1_5
  · exact frame_run_1_6
  · exact frame_run_1_7
  · exact frame_run_1_8
  · exact frame_run_1_9
  · exact frame_run_1_10
  · exact frame_run_1_11
  · exact frame_run_1_12
  · exact frame_run_2_0
  · exact frame_run_2_1
  · exact frame_run_2_2
  · exact frame_run_2_3
  · exact frame_run_2_4
  · exact frame_run_2_5
  · exact frame_run_2_6
  · exact frame_run_2_7
  · exact frame_run_2_8
  · exact frame_run_2_9
  · exact frame_run_2_10
  · exact frame_run_2_11
  · exact frame_run_2_12
  · exact frame_run_3_0
  · exact frame_run_3_1
  · exact frame_run_3_2
  · exact frame_run_3_3
  · exact frame_run_3_4
  · exact frame_run_3_5
  · exact frame_run_3_6
  · exact frame_run_3_7
  · exact frame_run_3_8
  · exact frame_run_3_9
  · exact frame_run_3_10
  · exact frame_run_3_11
  · exact frame_run_3_12
  · exact frame_run_4_0
  · exact frame_run_4_1
  · exact frame_run_4_2
  · exact frame_run_4_3
  · exact frame_run_4_4
  · exact frame_run_4_5
  · exact frame_run_4_6
  · exact frame_run_4_7
  · exact frame_run_4_8
  · exact frame_run_4_9
  · exact frame_run_4_10
  · exact frame_run_4_11
  · exact frame_run_4_12
  · exact frame_run_5_0
  · exact frame_run_5_1
  · exact frame_run_5_2
  · exact frame_run_5_3
  · exact frame_run_5_4
  · exact frame_run_5_5
  · exact frame_run_5_6
  · exact frame_run_5_7
  · exact frame_run_5_8
  · exact frame_run_5_9
  · exact frame_run_5_10
  · exact frame_run_5_11
  · exact frame_run_5_12
  · exact frame_run_6_0
  · exact frame_run_6_1
  · exact frame_run_6_2
  · exact frame_run_6_3
  · exact frame_run_6_4
  · exact frame_run_6_5
  · exact frame_run_6_6
  · exact frame_run_6_7
  · exact frame_run_6_8
  · exact frame_run_6_9
  · exact frame_run_6_10
  · exact frame_run_6_11
  · exact frame_run_6_12
  · exact frame_run_7_0
  · exact frame_run_7_1
  · exact frame_run_7_2
  · exact frame_run_7_3
  · exact frame_run_7_4
  · exact frame_run_7_5
  · exact frame_run_7_6
  · exact frame_run_7_7
  · exact frame_run_7_8
  · exact frame_run_7_9
  · exact frame_run_7_10
  · exact frame_run_7_11
  · exact frame_run_7_12
  · exact frame_run_8_0
  · exact frame_run_8_1
  · exact frame_run_8_2
  · exact frame_run_8_3
  · exact frame_run_8_4
  · exact frame_run_8_5
  · exact frame_run_8_6
  · exact frame_run_8_7
  · exact frame_run_8_8
  · exact frame_run_8_9
  · exact frame_run_8_10
  · exact frame_run_8_11
  · exact frame_run_8_12
  · exact frame_run_9_0
  · exact frame_run_9_1
  · exact frame_run_9_2
  · exact frame_run_9_3
  · exact frame_run_9_4
  · exact frame_run_9_5
  · exact frame_run_9_6
  · exact frame_run_9_7
  · exact frame_run_9_8
  · exact frame_run_9_9
  · exact frame_run_9_10
  · exact frame_run_9_11
  · exact frame_run_9_12

theorem steps (tree : Fin 10) (height : Fin 13) (s : MachineState) :
    Steps ShrincsMachine.signImage ((entry tree height).toState s 5468)
      (count height) (count height) ((frame tree height).toState s) := by
  have h := (pathRun_sound {} ShrincsMachine.signImage (stop height) s _ _ _ _
    (computed tree height) ((Oblig.all_iff s (frame tree height).st.obl).mp
      (by fin_cases tree <;> fin_cases height <;> exact True.intro))).1
  have counts : (frame tree height).steps = count height ∧
      (frame tree height).cycles = count height := by
    fin_cases tree <;> fin_cases height <;> exact ⟨rfl,rfl⟩
  exact h.of_eq counts.1 counts.2

theorem pc (tree : Fin 10) (height : Fin 13) (s : MachineState) :
    ((frame tree height).toState s).pc = stop height := by
  fin_cases tree <;> fin_cases height <;> rfl

theorem next_height (tree : Fin 10) (height : Fin 13) (s : MachineState) :
    ((frame tree height).toState s).getReg .x18 = BitVec.ofNat 64 (height.val+1) := by
  fin_cases tree <;> fin_cases height <;> rfl

theorem next_pointer (tree : Fin 10) (height : Fin 13) (s : MachineState) :
    ((frame tree height).toState s).getReg .x20 = BitVec.ofNat 64 (pointer tree height+16) := by
  fin_cases tree <;> fin_cases height <;> rfl

theorem stack (tree : Fin 10) (height : Fin 13) (s : MachineState) :
    ((frame tree height).toState s).getReg .x2 = s.getReg .x2 := by
  fin_cases tree <;> fin_cases height <;> rfl

theorem next_arguments (tree : Fin 10) (height : Fin 12) (s : MachineState) :
    ((frame tree ⟨height.val,by omega⟩).toState s).getReg .x12 = BitVec.ofNat 64 (height.val+1) ∧
    ((frame tree ⟨height.val,by omega⟩).toState s).getReg .x1 = 5468 := by
  fin_cases tree <;> fin_cases height <;> exact ⟨rfl,rfl⟩

theorem limit (tree : Fin 10) (height : Fin 13) (s : MachineState) :
    ((frame tree height).toState s).getReg .x23 = 13 := by
  fin_cases tree <;> fin_cases height <;> rfl

theorem return_address (tree : Fin 10) (height : Fin 13) (s : MachineState)
    (hr : s.getReg .x1 = 5468) :
    ((frame tree height).toState s).getReg .x1 = 5468 := by
  fin_cases tree <;> fin_cases height <;> first | rfl | exact hr

theorem entry_eq (tree : Fin 10) (height : Fin 13) (s : MachineState)
    (hp : s.pc = 5468) (hc : s.getReg .x18 = BitVec.ofNat 64 height.val)
    (hi : s.getReg .x20 = BitVec.ofNat 64 (pointer tree height))
    (hl : s.getReg .x23 = 13) :
    (entry tree height).toState s 5468 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r; cases r <;> first | exact hc.symm | exact hi.symm | exact hl.symm | rfl
  · exact hp.symm

end ShrincsGolfCandidate.ShrincsSignForsSiblingStore
#print axioms ShrincsGolfCandidate.ShrincsSignForsSiblingStore.steps
