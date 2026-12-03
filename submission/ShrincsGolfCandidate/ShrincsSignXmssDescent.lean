import ShrincsGolfCandidate.ShrincsSignEntry

/-! Recursive XMSS dispatch in the signing image, for each reachable stack depth. -/
namespace ShrincsGolfCandidate.ShrincsSignXmssDescent
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

private theorem checked_steps (image : Image) (stop pc : Word) (fuel : Nat)
    (state : SymState) (res : Result) (s : MachineState)
    (computed : pathRun {} image stop fuel pc state = some res) (valid : res.obligs s) :
    Steps image (state.toState s pc) res.steps res.cycles (res.toState s) :=
  (pathRun_sound {} image stop s fuel pc state res computed ((Oblig.all_iff s res.st.obl).mp valid)).1

def stack (depth : Fin 10) : Nat := 16776128-720*depth.val

def entry (depth height : Fin 10) : SymState :=
  let regs := RegFile.init.set .x2 (.c (BitVec.ofNat 64 (stack depth)))
  { SymState.init with regs := regs.set .x12 (.c (BitVec.ofNat 64 height.val)) }

shrincs_block firstPrologue := pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry 0 0)
-- Each case of `prologue` is executed once; `prologue` only looks the results up.
shrincs_block prologue_run_0_0 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨0, by decide⟩ ⟨0, by decide⟩)
shrincs_block prologue_run_0_1 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨0, by decide⟩ ⟨1, by decide⟩)
shrincs_block prologue_run_0_2 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨0, by decide⟩ ⟨2, by decide⟩)
shrincs_block prologue_run_0_3 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨0, by decide⟩ ⟨3, by decide⟩)
shrincs_block prologue_run_0_4 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨0, by decide⟩ ⟨4, by decide⟩)
shrincs_block prologue_run_0_5 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨0, by decide⟩ ⟨5, by decide⟩)
shrincs_block prologue_run_0_6 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨0, by decide⟩ ⟨6, by decide⟩)
shrincs_block prologue_run_0_7 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨0, by decide⟩ ⟨7, by decide⟩)
shrincs_block prologue_run_0_8 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨0, by decide⟩ ⟨8, by decide⟩)
shrincs_block prologue_run_0_9 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨0, by decide⟩ ⟨9, by decide⟩)
shrincs_block prologue_run_1_0 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨1, by decide⟩ ⟨0, by decide⟩)
shrincs_block prologue_run_1_1 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨1, by decide⟩ ⟨1, by decide⟩)
shrincs_block prologue_run_1_2 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨1, by decide⟩ ⟨2, by decide⟩)
shrincs_block prologue_run_1_3 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨1, by decide⟩ ⟨3, by decide⟩)
shrincs_block prologue_run_1_4 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨1, by decide⟩ ⟨4, by decide⟩)
shrincs_block prologue_run_1_5 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨1, by decide⟩ ⟨5, by decide⟩)
shrincs_block prologue_run_1_6 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨1, by decide⟩ ⟨6, by decide⟩)
shrincs_block prologue_run_1_7 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨1, by decide⟩ ⟨7, by decide⟩)
shrincs_block prologue_run_1_8 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨1, by decide⟩ ⟨8, by decide⟩)
shrincs_block prologue_run_1_9 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨1, by decide⟩ ⟨9, by decide⟩)
shrincs_block prologue_run_2_0 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨2, by decide⟩ ⟨0, by decide⟩)
shrincs_block prologue_run_2_1 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨2, by decide⟩ ⟨1, by decide⟩)
shrincs_block prologue_run_2_2 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨2, by decide⟩ ⟨2, by decide⟩)
shrincs_block prologue_run_2_3 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨2, by decide⟩ ⟨3, by decide⟩)
shrincs_block prologue_run_2_4 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨2, by decide⟩ ⟨4, by decide⟩)
shrincs_block prologue_run_2_5 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨2, by decide⟩ ⟨5, by decide⟩)
shrincs_block prologue_run_2_6 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨2, by decide⟩ ⟨6, by decide⟩)
shrincs_block prologue_run_2_7 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨2, by decide⟩ ⟨7, by decide⟩)
shrincs_block prologue_run_2_8 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨2, by decide⟩ ⟨8, by decide⟩)
shrincs_block prologue_run_2_9 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨2, by decide⟩ ⟨9, by decide⟩)
shrincs_block prologue_run_3_0 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨3, by decide⟩ ⟨0, by decide⟩)
shrincs_block prologue_run_3_1 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨3, by decide⟩ ⟨1, by decide⟩)
shrincs_block prologue_run_3_2 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨3, by decide⟩ ⟨2, by decide⟩)
shrincs_block prologue_run_3_3 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨3, by decide⟩ ⟨3, by decide⟩)
shrincs_block prologue_run_3_4 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨3, by decide⟩ ⟨4, by decide⟩)
shrincs_block prologue_run_3_5 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨3, by decide⟩ ⟨5, by decide⟩)
shrincs_block prologue_run_3_6 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨3, by decide⟩ ⟨6, by decide⟩)
shrincs_block prologue_run_3_7 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨3, by decide⟩ ⟨7, by decide⟩)
shrincs_block prologue_run_3_8 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨3, by decide⟩ ⟨8, by decide⟩)
shrincs_block prologue_run_3_9 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨3, by decide⟩ ⟨9, by decide⟩)
shrincs_block prologue_run_4_0 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨4, by decide⟩ ⟨0, by decide⟩)
shrincs_block prologue_run_4_1 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨4, by decide⟩ ⟨1, by decide⟩)
shrincs_block prologue_run_4_2 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨4, by decide⟩ ⟨2, by decide⟩)
shrincs_block prologue_run_4_3 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨4, by decide⟩ ⟨3, by decide⟩)
shrincs_block prologue_run_4_4 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨4, by decide⟩ ⟨4, by decide⟩)
shrincs_block prologue_run_4_5 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨4, by decide⟩ ⟨5, by decide⟩)
shrincs_block prologue_run_4_6 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨4, by decide⟩ ⟨6, by decide⟩)
shrincs_block prologue_run_4_7 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨4, by decide⟩ ⟨7, by decide⟩)
shrincs_block prologue_run_4_8 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨4, by decide⟩ ⟨8, by decide⟩)
shrincs_block prologue_run_4_9 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨4, by decide⟩ ⟨9, by decide⟩)
shrincs_block prologue_run_5_0 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨5, by decide⟩ ⟨0, by decide⟩)
shrincs_block prologue_run_5_1 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨5, by decide⟩ ⟨1, by decide⟩)
shrincs_block prologue_run_5_2 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨5, by decide⟩ ⟨2, by decide⟩)
shrincs_block prologue_run_5_3 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨5, by decide⟩ ⟨3, by decide⟩)
shrincs_block prologue_run_5_4 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨5, by decide⟩ ⟨4, by decide⟩)
shrincs_block prologue_run_5_5 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨5, by decide⟩ ⟨5, by decide⟩)
shrincs_block prologue_run_5_6 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨5, by decide⟩ ⟨6, by decide⟩)
shrincs_block prologue_run_5_7 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨5, by decide⟩ ⟨7, by decide⟩)
shrincs_block prologue_run_5_8 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨5, by decide⟩ ⟨8, by decide⟩)
shrincs_block prologue_run_5_9 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨5, by decide⟩ ⟨9, by decide⟩)
shrincs_block prologue_run_6_0 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨6, by decide⟩ ⟨0, by decide⟩)
shrincs_block prologue_run_6_1 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨6, by decide⟩ ⟨1, by decide⟩)
shrincs_block prologue_run_6_2 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨6, by decide⟩ ⟨2, by decide⟩)
shrincs_block prologue_run_6_3 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨6, by decide⟩ ⟨3, by decide⟩)
shrincs_block prologue_run_6_4 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨6, by decide⟩ ⟨4, by decide⟩)
shrincs_block prologue_run_6_5 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨6, by decide⟩ ⟨5, by decide⟩)
shrincs_block prologue_run_6_6 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨6, by decide⟩ ⟨6, by decide⟩)
shrincs_block prologue_run_6_7 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨6, by decide⟩ ⟨7, by decide⟩)
shrincs_block prologue_run_6_8 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨6, by decide⟩ ⟨8, by decide⟩)
shrincs_block prologue_run_6_9 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨6, by decide⟩ ⟨9, by decide⟩)
shrincs_block prologue_run_7_0 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨7, by decide⟩ ⟨0, by decide⟩)
shrincs_block prologue_run_7_1 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨7, by decide⟩ ⟨1, by decide⟩)
shrincs_block prologue_run_7_2 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨7, by decide⟩ ⟨2, by decide⟩)
shrincs_block prologue_run_7_3 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨7, by decide⟩ ⟨3, by decide⟩)
shrincs_block prologue_run_7_4 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨7, by decide⟩ ⟨4, by decide⟩)
shrincs_block prologue_run_7_5 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨7, by decide⟩ ⟨5, by decide⟩)
shrincs_block prologue_run_7_6 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨7, by decide⟩ ⟨6, by decide⟩)
shrincs_block prologue_run_7_7 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨7, by decide⟩ ⟨7, by decide⟩)
shrincs_block prologue_run_7_8 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨7, by decide⟩ ⟨8, by decide⟩)
shrincs_block prologue_run_7_9 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨7, by decide⟩ ⟨9, by decide⟩)
shrincs_block prologue_run_8_0 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨8, by decide⟩ ⟨0, by decide⟩)
shrincs_block prologue_run_8_1 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨8, by decide⟩ ⟨1, by decide⟩)
shrincs_block prologue_run_8_2 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨8, by decide⟩ ⟨2, by decide⟩)
shrincs_block prologue_run_8_3 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨8, by decide⟩ ⟨3, by decide⟩)
shrincs_block prologue_run_8_4 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨8, by decide⟩ ⟨4, by decide⟩)
shrincs_block prologue_run_8_5 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨8, by decide⟩ ⟨5, by decide⟩)
shrincs_block prologue_run_8_6 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨8, by decide⟩ ⟨6, by decide⟩)
shrincs_block prologue_run_8_7 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨8, by decide⟩ ⟨7, by decide⟩)
shrincs_block prologue_run_8_8 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨8, by decide⟩ ⟨8, by decide⟩)
shrincs_block prologue_run_8_9 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨8, by decide⟩ ⟨9, by decide⟩)
shrincs_block prologue_run_9_0 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨9, by decide⟩ ⟨0, by decide⟩)
shrincs_block prologue_run_9_1 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨9, by decide⟩ ⟨1, by decide⟩)
shrincs_block prologue_run_9_2 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨9, by decide⟩ ⟨2, by decide⟩)
shrincs_block prologue_run_9_3 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨9, by decide⟩ ⟨3, by decide⟩)
shrincs_block prologue_run_9_4 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨9, by decide⟩ ⟨4, by decide⟩)
shrincs_block prologue_run_9_5 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨9, by decide⟩ ⟨5, by decide⟩)
shrincs_block prologue_run_9_6 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨9, by decide⟩ ⟨6, by decide⟩)
shrincs_block prologue_run_9_7 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨9, by decide⟩ ⟨7, by decide⟩)
shrincs_block prologue_run_9_8 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨9, by decide⟩ ⟨8, by decide⟩)
shrincs_block prologue_run_9_9 :=
  pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry ⟨9, by decide⟩ ⟨9, by decide⟩)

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
  prologue_run_9_0.res,
  prologue_run_9_1.res,
  prologue_run_9_2.res,
  prologue_run_9_3.res,
  prologue_run_9_4.res,
  prologue_run_9_5.res,
  prologue_run_9_6.res,
  prologue_run_9_7.res,
  prologue_run_9_8.res,
  prologue_run_9_9.res]

def prologue (depth height : Fin 10) : Result :=
  prologue_results.getD (10 * depth.val + height.val) firstPrologue.res

theorem prologue_computed (depth height : Fin 10) :
    pathRun {} ShrincsMachine.signImage 8568 20 8512 (entry depth height) = some (prologue depth height) := by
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

theorem prologue_steps (s : MachineState) (depth height : Fin 10) :
    Steps ShrincsMachine.signImage ((entry depth height).toState s 8512) 14 14
      ((prologue depth height).toState s) := by
  fin_cases depth <;> fin_cases height
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 0 0) (prologue 0 0) s (prologue_computed 0 0) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 0 1) (prologue 0 1) s (prologue_computed 0 1) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 0 2) (prologue 0 2) s (prologue_computed 0 2) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 0 3) (prologue 0 3) s (prologue_computed 0 3) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 0 4) (prologue 0 4) s (prologue_computed 0 4) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 0 5) (prologue 0 5) s (prologue_computed 0 5) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 0 6) (prologue 0 6) s (prologue_computed 0 6) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 0 7) (prologue 0 7) s (prologue_computed 0 7) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 0 8) (prologue 0 8) s (prologue_computed 0 8) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 0 9) (prologue 0 9) s (prologue_computed 0 9) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 1 0) (prologue 1 0) s (prologue_computed 1 0) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 1 1) (prologue 1 1) s (prologue_computed 1 1) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 1 2) (prologue 1 2) s (prologue_computed 1 2) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 1 3) (prologue 1 3) s (prologue_computed 1 3) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 1 4) (prologue 1 4) s (prologue_computed 1 4) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 1 5) (prologue 1 5) s (prologue_computed 1 5) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 1 6) (prologue 1 6) s (prologue_computed 1 6) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 1 7) (prologue 1 7) s (prologue_computed 1 7) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 1 8) (prologue 1 8) s (prologue_computed 1 8) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 1 9) (prologue 1 9) s (prologue_computed 1 9) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 2 0) (prologue 2 0) s (prologue_computed 2 0) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 2 1) (prologue 2 1) s (prologue_computed 2 1) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 2 2) (prologue 2 2) s (prologue_computed 2 2) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 2 3) (prologue 2 3) s (prologue_computed 2 3) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 2 4) (prologue 2 4) s (prologue_computed 2 4) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 2 5) (prologue 2 5) s (prologue_computed 2 5) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 2 6) (prologue 2 6) s (prologue_computed 2 6) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 2 7) (prologue 2 7) s (prologue_computed 2 7) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 2 8) (prologue 2 8) s (prologue_computed 2 8) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 2 9) (prologue 2 9) s (prologue_computed 2 9) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 3 0) (prologue 3 0) s (prologue_computed 3 0) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 3 1) (prologue 3 1) s (prologue_computed 3 1) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 3 2) (prologue 3 2) s (prologue_computed 3 2) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 3 3) (prologue 3 3) s (prologue_computed 3 3) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 3 4) (prologue 3 4) s (prologue_computed 3 4) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 3 5) (prologue 3 5) s (prologue_computed 3 5) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 3 6) (prologue 3 6) s (prologue_computed 3 6) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 3 7) (prologue 3 7) s (prologue_computed 3 7) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 3 8) (prologue 3 8) s (prologue_computed 3 8) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 3 9) (prologue 3 9) s (prologue_computed 3 9) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 4 0) (prologue 4 0) s (prologue_computed 4 0) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 4 1) (prologue 4 1) s (prologue_computed 4 1) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 4 2) (prologue 4 2) s (prologue_computed 4 2) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 4 3) (prologue 4 3) s (prologue_computed 4 3) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 4 4) (prologue 4 4) s (prologue_computed 4 4) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 4 5) (prologue 4 5) s (prologue_computed 4 5) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 4 6) (prologue 4 6) s (prologue_computed 4 6) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 4 7) (prologue 4 7) s (prologue_computed 4 7) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 4 8) (prologue 4 8) s (prologue_computed 4 8) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 4 9) (prologue 4 9) s (prologue_computed 4 9) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 5 0) (prologue 5 0) s (prologue_computed 5 0) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 5 1) (prologue 5 1) s (prologue_computed 5 1) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 5 2) (prologue 5 2) s (prologue_computed 5 2) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 5 3) (prologue 5 3) s (prologue_computed 5 3) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 5 4) (prologue 5 4) s (prologue_computed 5 4) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 5 5) (prologue 5 5) s (prologue_computed 5 5) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 5 6) (prologue 5 6) s (prologue_computed 5 6) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 5 7) (prologue 5 7) s (prologue_computed 5 7) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 5 8) (prologue 5 8) s (prologue_computed 5 8) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 5 9) (prologue 5 9) s (prologue_computed 5 9) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 6 0) (prologue 6 0) s (prologue_computed 6 0) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 6 1) (prologue 6 1) s (prologue_computed 6 1) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 6 2) (prologue 6 2) s (prologue_computed 6 2) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 6 3) (prologue 6 3) s (prologue_computed 6 3) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 6 4) (prologue 6 4) s (prologue_computed 6 4) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 6 5) (prologue 6 5) s (prologue_computed 6 5) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 6 6) (prologue 6 6) s (prologue_computed 6 6) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 6 7) (prologue 6 7) s (prologue_computed 6 7) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 6 8) (prologue 6 8) s (prologue_computed 6 8) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 6 9) (prologue 6 9) s (prologue_computed 6 9) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 7 0) (prologue 7 0) s (prologue_computed 7 0) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 7 1) (prologue 7 1) s (prologue_computed 7 1) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 7 2) (prologue 7 2) s (prologue_computed 7 2) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 7 3) (prologue 7 3) s (prologue_computed 7 3) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 7 4) (prologue 7 4) s (prologue_computed 7 4) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 7 5) (prologue 7 5) s (prologue_computed 7 5) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 7 6) (prologue 7 6) s (prologue_computed 7 6) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 7 7) (prologue 7 7) s (prologue_computed 7 7) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 7 8) (prologue 7 8) s (prologue_computed 7 8) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 7 9) (prologue 7 9) s (prologue_computed 7 9) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 8 0) (prologue 8 0) s (prologue_computed 8 0) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 8 1) (prologue 8 1) s (prologue_computed 8 1) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 8 2) (prologue 8 2) s (prologue_computed 8 2) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 8 3) (prologue 8 3) s (prologue_computed 8 3) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 8 4) (prologue 8 4) s (prologue_computed 8 4) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 8 5) (prologue 8 5) s (prologue_computed 8 5) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 8 6) (prologue 8 6) s (prologue_computed 8 6) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 8 7) (prologue 8 7) s (prologue_computed 8 7) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 8 8) (prologue 8 8) s (prologue_computed 8 8) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 8 9) (prologue 8 9) s (prologue_computed 8 9) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 9 0) (prologue 9 0) s (prologue_computed 9 0) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 9 1) (prologue 9 1) s (prologue_computed 9 1) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 9 2) (prologue 9 2) s (prologue_computed 9 2) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 9 3) (prologue 9 3) s (prologue_computed 9 3) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 9 4) (prologue 9 4) s (prologue_computed 9 4) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 9 5) (prologue 9 5) s (prologue_computed 9 5) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 9 6) (prologue 9 6) s (prologue_computed 9 6) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 9 7) (prologue 9 7) s (prologue_computed 9 7) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 9 8) (prologue 9 8) s (prologue_computed 9 8) True.intro
  · exact checked_steps ShrincsMachine.signImage 8568 8512 20 (entry 9 9) (prologue 9 9) s (prologue_computed 9 9) True.intro

shrincs_block firstLeft := pathRun {} ShrincsMachine.signImage 8512 20 8568 (prologue 0 1).st
def left (depth : Fin 10) (height : Fin 9) : Result :=
  (pathRun {} ShrincsMachine.signImage 8512 20 8568
    (prologue depth ⟨height.val+1,by omega⟩).st).getD firstLeft.res

theorem left_computed (depth : Fin 10) (height : Fin 9) :
    pathRun {} ShrincsMachine.signImage 8512 20 8568
      (prologue depth ⟨height.val+1,by omega⟩).st = some (left depth height) := by
  fin_cases depth <;> fin_cases height <;> rfl

theorem left_steps (s : MachineState) (depth : Fin 10) (height : Fin 9) :
    Steps ShrincsMachine.signImage ((prologue depth ⟨height.val+1,by omega⟩).toState s)
      10 10 ((left depth height).toState s) := by
  fin_cases depth <;> fin_cases height
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 0 1).st (left 0 0) s (left_computed 0 0) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 0 2).st (left 0 1) s (left_computed 0 1) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 0 3).st (left 0 2) s (left_computed 0 2) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 0 4).st (left 0 3) s (left_computed 0 3) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 0 5).st (left 0 4) s (left_computed 0 4) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 0 6).st (left 0 5) s (left_computed 0 5) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 0 7).st (left 0 6) s (left_computed 0 6) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 0 8).st (left 0 7) s (left_computed 0 7) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 0 9).st (left 0 8) s (left_computed 0 8) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 1 1).st (left 1 0) s (left_computed 1 0) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 1 2).st (left 1 1) s (left_computed 1 1) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 1 3).st (left 1 2) s (left_computed 1 2) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 1 4).st (left 1 3) s (left_computed 1 3) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 1 5).st (left 1 4) s (left_computed 1 4) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 1 6).st (left 1 5) s (left_computed 1 5) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 1 7).st (left 1 6) s (left_computed 1 6) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 1 8).st (left 1 7) s (left_computed 1 7) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 1 9).st (left 1 8) s (left_computed 1 8) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 2 1).st (left 2 0) s (left_computed 2 0) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 2 2).st (left 2 1) s (left_computed 2 1) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 2 3).st (left 2 2) s (left_computed 2 2) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 2 4).st (left 2 3) s (left_computed 2 3) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 2 5).st (left 2 4) s (left_computed 2 4) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 2 6).st (left 2 5) s (left_computed 2 5) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 2 7).st (left 2 6) s (left_computed 2 6) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 2 8).st (left 2 7) s (left_computed 2 7) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 2 9).st (left 2 8) s (left_computed 2 8) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 3 1).st (left 3 0) s (left_computed 3 0) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 3 2).st (left 3 1) s (left_computed 3 1) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 3 3).st (left 3 2) s (left_computed 3 2) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 3 4).st (left 3 3) s (left_computed 3 3) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 3 5).st (left 3 4) s (left_computed 3 4) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 3 6).st (left 3 5) s (left_computed 3 5) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 3 7).st (left 3 6) s (left_computed 3 6) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 3 8).st (left 3 7) s (left_computed 3 7) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 3 9).st (left 3 8) s (left_computed 3 8) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 4 1).st (left 4 0) s (left_computed 4 0) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 4 2).st (left 4 1) s (left_computed 4 1) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 4 3).st (left 4 2) s (left_computed 4 2) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 4 4).st (left 4 3) s (left_computed 4 3) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 4 5).st (left 4 4) s (left_computed 4 4) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 4 6).st (left 4 5) s (left_computed 4 5) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 4 7).st (left 4 6) s (left_computed 4 6) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 4 8).st (left 4 7) s (left_computed 4 7) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 4 9).st (left 4 8) s (left_computed 4 8) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 5 1).st (left 5 0) s (left_computed 5 0) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 5 2).st (left 5 1) s (left_computed 5 1) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 5 3).st (left 5 2) s (left_computed 5 2) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 5 4).st (left 5 3) s (left_computed 5 3) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 5 5).st (left 5 4) s (left_computed 5 4) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 5 6).st (left 5 5) s (left_computed 5 5) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 5 7).st (left 5 6) s (left_computed 5 6) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 5 8).st (left 5 7) s (left_computed 5 7) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 5 9).st (left 5 8) s (left_computed 5 8) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 6 1).st (left 6 0) s (left_computed 6 0) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 6 2).st (left 6 1) s (left_computed 6 1) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 6 3).st (left 6 2) s (left_computed 6 2) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 6 4).st (left 6 3) s (left_computed 6 3) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 6 5).st (left 6 4) s (left_computed 6 4) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 6 6).st (left 6 5) s (left_computed 6 5) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 6 7).st (left 6 6) s (left_computed 6 6) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 6 8).st (left 6 7) s (left_computed 6 7) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 6 9).st (left 6 8) s (left_computed 6 8) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 7 1).st (left 7 0) s (left_computed 7 0) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 7 2).st (left 7 1) s (left_computed 7 1) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 7 3).st (left 7 2) s (left_computed 7 2) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 7 4).st (left 7 3) s (left_computed 7 3) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 7 5).st (left 7 4) s (left_computed 7 4) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 7 6).st (left 7 5) s (left_computed 7 5) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 7 7).st (left 7 6) s (left_computed 7 6) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 7 8).st (left 7 7) s (left_computed 7 7) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 7 9).st (left 7 8) s (left_computed 7 8) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 8 1).st (left 8 0) s (left_computed 8 0) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 8 2).st (left 8 1) s (left_computed 8 1) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 8 3).st (left 8 2) s (left_computed 8 2) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 8 4).st (left 8 3) s (left_computed 8 3) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 8 5).st (left 8 4) s (left_computed 8 4) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 8 6).st (left 8 5) s (left_computed 8 5) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 8 7).st (left 8 6) s (left_computed 8 6) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 8 8).st (left 8 7) s (left_computed 8 7) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 8 9).st (left 8 8) s (left_computed 8 8) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 9 1).st (left 9 0) s (left_computed 9 0) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 9 2).st (left 9 1) s (left_computed 9 1) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 9 3).st (left 9 2) s (left_computed 9 2) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 9 4).st (left 9 3) s (left_computed 9 3) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 9 5).st (left 9 4) s (left_computed 9 4) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 9 6).st (left 9 5) s (left_computed 9 5) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 9 7).st (left 9 6) s (left_computed 9 6) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 9 8).st (left 9 7) s (left_computed 9 7) True.intro
  · exact checked_steps ShrincsMachine.signImage 8512 8568 20 (prologue 9 9).st (left 9 8) s (left_computed 9 8) True.intro

theorem descent_steps (s : MachineState) (depth : Fin 10) (height : Fin 9) :
    Steps ShrincsMachine.signImage ((entry depth ⟨height.val+1,by omega⟩).toState s 8512)
      24 24 ((left depth height).toState s) :=
  (prologue_steps s depth ⟨height.val+1,by omega⟩).trans (left_steps s depth height)

theorem child_arguments (s : MachineState) (depth : Fin 10) (height : Fin 9) :
    ((left depth height).toState s).getReg .x10 = s.getReg .x10 ∧
    ((left depth height).toState s).getReg .x11 = s.getReg .x11 ∧
    ((left depth height).toState s).getReg .x12 = BitVec.ofNat 64 height.val ∧
    ((left depth height).toState s).getReg .x13 = ((s.getReg .x13).setWidth 32 <<< 1).signExtend 64 ∧
    ((left depth height).toState s).getReg .x2 = BitVec.ofNat 64 (stack depth-720) ∧
    ((left depth height).toState s).getReg .x1 = 8608 := by
  fin_cases depth <;> fin_cases height <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end ShrincsGolfCandidate.ShrincsSignXmssDescent
#print axioms ShrincsGolfCandidate.ShrincsSignXmssDescent.descent_steps
#print axioms ShrincsGolfCandidate.ShrincsSignXmssDescent.child_arguments
