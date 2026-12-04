import ShrincsGolfCandidate.Wct5.Machine.GridSignBlocks
import ShrincsGolfCandidate.Wct5.Machine.BipSignWords

namespace ShrincsGolfCandidate.Wct5.Machine.BipSignFrame
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Rv Images GridSignBlocks BipSignWords

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

abbrev front (s : MachineState) := frontState (entryState s)
abbrev startup (s : MachineState) := initState (front s)

structure Loaded (s t : MachineState) : Prop where
  mem : ∀ u, t.getMem u = s.getMem u
  a : t.getReg .x9 = A s
  b : t.getReg .x18 = B s
  c : t.getReg .x19 = C s
  base : t.getReg .x27 = 4096#64

theorem front_steps (s : MachineState) (hp : s.pc=0x1400#64) :
    Steps signImage s (entrySym.res.steps+frontSym.res.steps) (entrySym.res.cycles+frontSym.res.cycles)
      (front s) := (entrySteps s hp).trans (frontSteps (entryState s) rfl)

theorem front_pc (s : MachineState) :
    (front s).pc = if blocked (A s) then 0x10bc#64 else 0x1b34#64 := by rfl

theorem startup_words (s : MachineState) :
    Loaded s (startup s) ∧ (startup s).pc=0x1b88#64 ∧
    (startup s).getReg .x20 = packedAges (B s) (C s) ∧
    (startup s).getReg .x21 = (0:Word)-1 ∧ (startup s).getReg .x22=1 ∧ (startup s).getReg .x23=0 :=
  ⟨⟨fun _ => rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩

theorem keep_loaded {s t u : MachineState} (l : Loaded s t)
    (hr : Helpers.RegsPreserved [.x5,.x6,.x7,.x10,.x11,.x12,.x20,.x21,.x22,.x23] t u)
    (hm : ∀ a, u.getMem a=t.getMem a) : Loaded s u :=
  ⟨fun a => (hm a).trans (l.mem a),(hr _ (by decide)).trans l.a,
   (hr _ (by decide)).trans l.b,(hr _ (by decide)).trans l.c,(hr _ (by decide)).trans l.base⟩

theorem reject_result (s : MachineState) :
    fetch signImage (rejectState s)=some (.base .ECALL) ∧ (rejectState s).getReg .x5=1#64 ∧
    (rejectState s).getReg .x10=1#64 := ⟨rejectFetch _ rfl,rfl,rfl⟩

theorem write_result (s t : MachineState) (l : Loaded s t) (r : Word) (hr : t.getReg .x23 = r) :
    fetch signImage (writeState t)=some (.base .ECALL) ∧
    (writeState t).getReg .x5=1#64 ∧ (writeState t).getReg .x10=0#64 ∧ Written s (writeState t) r := by
  refine ⟨successFetch _ rfl,rfl,rfl,?_⟩
  intro addr
  simp [writeState,SymState.toState_getMem,writeSym.res,memEval,Addr.eval,E.eval,BinOp.eval,
    l.a,l.b,l.c,l.base,hr,l.mem,output1,output2,output3,A,B,C]
end ShrincsGolfCandidate.Wct5.Machine.BipSignFrame
