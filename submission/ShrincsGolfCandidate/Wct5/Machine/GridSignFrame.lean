import ShrincsGolfCandidate.Wct5.Machine.GridSignBlocks
import ShrincsGolfCandidate.Wct5.Machine.GridSignInputs
import ShrincsGolfCandidate.Wct5.Machine.PackBuffer

namespace ShrincsGolfCandidate.Wct5.Machine.GridSignFrame
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Rv Images GridSignBlocks

set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

abbrev A (s : MachineState) := s.getMem 0xdb8#64
abbrev B (s : MachineState) := s.getMem 0xdc0#64
abbrev C (s : MachineState) := s.getMem 0xdc8#64
abbrev front (s : MachineState) := frontState (entryState s)
abbrev startup (s : MachineState) := initState (front s)
abbrev fhi (s : MachineState) := GridSignInputs.fhi (A s)
abbrev todo (s : MachineState) := GridSignInputs.todo (A s) (B s) (C s)

theorem front_steps (s : MachineState) (hp : s.pc = 0x12c0#64) :
    Steps signImage s (entrySym.res.steps+frontSym.res.steps) (entrySym.res.cycles+frontSym.res.cycles)
      (front s) := (entrySteps s hp).trans (frontSteps (entryState s) rfl)

theorem front_pc (s : MachineState) :
    (front s).pc = if fhi s < 696 then 0x18f0#64 else 0x1a00#64 := by
  change (if !(BitVec.ult (GridWords.take (A s) 36 12) 696#64) then 0x1a00#64 else 0x18f0#64) = _
  rw [GridSignInputs.fhi_word]
  simp [BitVec.ult_eq_decide, BitVec.toNat_ofNat,Nat.mod_eq_of_lt (GridSignInputs.fhi_bound _)]
  have h : GridSignInputs.fhi (A s) < 18446744073709551616 := GridSignInputs.fhi_bound _
  split <;> simp_all [fhi,Nat.mod_eq_of_lt h]

structure Loaded (s t : MachineState) : Prop where
  mem : ∀ u, t.getMem u = s.getMem u
  a : t.getReg .x8 = A s
  b : t.getReg .x9 = B s
  c : t.getReg .x18 = C s
  f : t.getReg .x19 = BitVec.ofNat 64 (fhi s)
  mul : t.getReg .x15 = 696#64
  initialWord : t.getReg .x24 = GridWords.take (A s) 0 36
  zero : t.getReg .x25 = 0
  base : t.getReg .x27 = 4096#64

theorem startup_words (s : MachineState) :
    Loaded s (startup s) ∧ (startup s).pc = 0x1944#64 ∧
    (startup s).getReg .x20 = GridSignInputs.packed (B s) (C s) ∧
    (startup s).getReg .x21 = (0:Word)-1 ∧ (startup s).getReg .x22 = 1 ∧
    (startup s).getReg .x23 = 0 := by
  constructor
  · exact ⟨fun _ => rfl,rfl,rfl,rfl,GridSignInputs.fhi_word _,rfl,rfl,rfl,rfl⟩
  · exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem keep_loaded {s t u : MachineState} (l : Loaded s t)
    (hr : Helpers.RegsPreserved [.x5,.x6,.x7,.x10,.x11,.x12,.x20,.x21,.x22,.x23] t u)
    (hm : ∀ a, u.getMem a = t.getMem a) : Loaded s u :=
  ⟨fun a => (hm a).trans (l.mem a),
   (hr _ (by decide)).trans l.a,(hr _ (by decide)).trans l.b,(hr _ (by decide)).trans l.c,
   (hr _ (by decide)).trans l.f,(hr _ (by decide)).trans l.mul,(hr _ (by decide)).trans l.initialWord,
   (hr _ (by decide)).trans l.zero,(hr _ (by decide)).trans l.base⟩

theorem reject_result (s : MachineState) :
    fetch signImage (rejectState s) = some (.base .ECALL) ∧
    (rejectState s).getReg .x5 = 1#64 ∧ (rejectState s).getReg .x10 = 1#64 := by
  have hp : (rejectState s).pc = 0x1a08#64 := rfl
  have h : CodeAt signImage 0x1a08#64 [0x00000073#32] :=
    Helpers.CodeAt.of_take (by decide) (by decide) (by decide) rfl
  exact ⟨(CodeAt.fetch h _ hp).trans rfl,rfl,rfl⟩

theorem write_result (s t : MachineState) (l : Loaded s t)
    (hr : t.getReg .x23 = BitVec.ofNat 64 (CounterGrid.rank (todo s).reverse)) :
    fetch signImage (writeState t) = some (.base .ECALL) ∧
    (writeState t).getReg .x5 = 1#64 ∧ (writeState t).getReg .x10 = 0#64 ∧
    PackBuffer.PackedMemory s (writeState t) := by
  have hp : (writeState t).pc = 0x19fc#64 := rfl
  have h : CodeAt signImage 0x19fc#64 [0x00000073#32] :=
    Helpers.CodeAt.of_take (by decide) (by decide) (by decide) rfl
  refine ⟨(CodeAt.fetch h _ hp).trans rfl,rfl,rfl,?_⟩
  intro addr
  simp only [writeState,SymState.toState_getMem,writeSym.res,memEval,Addr.eval,E.eval,BinOp.eval,
    l.a,l.b,l.c,l.f,l.mul,l.initialWord,l.zero,l.base,hr,l.mem, GridSignInputs.combined,
    GridWords.sign0,GridWords.sign1,GridWords.sign2,GridWords.field,GridWords.take,
    A,B,C,fhi,todo]
  simp [memEval,Addr.eval,E.eval,BinOp.eval,l.a,l.b,l.c,l.f,l.mul,l.initialWord,l.zero,l.base,hr,l.mem,
    GridWords.take,A,B,C,fhi,todo]

end ShrincsGolfCandidate.Wct5.Machine.GridSignFrame
