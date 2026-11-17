import ShrincsGolfCandidate.ShrincsMachine
import ShrincsGolfCandidate.ShrincsRvTactic
import ShrincsGolfCandidate.ShrincsRvBytes

/-!
# One compiled raw-HASH slice

The keygen image's `tweak` helper inlines `raw` at PC 0x14f0. This instance
uses a 16-byte value, hence a 42-byte payload (public seed, compact address,
and value) and one 64-byte raw query. The entry stack pointer is fixed here
at 0x10000; payload bytes and the domain register remain symbolic.
-/

namespace ShrincsGolfCandidate.ShrincsHashSlice

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv OracleComp OracleSpec

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def entry : SymState :=
  { SymState.init with regs :=
    (RegFile.init.set .x2 (.c 0x10000)).set .x12 (.c 16) }

shrincs_block prepare :=
  pathRun {} ShrincsMachine.keygenImage 0x1598 1000 0x14f0 entry

def returnEntry : SymState :=
  { SymState.init with regs := RegFile.init.set .x2 (.c 0x10000) }

shrincs_block copyAnswer :=
  pathRun {} ShrincsMachine.keygenImage 0x1598 1000 0x1578 returnEntry

theorem prepare_steps (s : MachineState) :
    Steps ShrincsMachine.keygenImage (entry.toState s 0x14f0)
      prepare.res.steps prepare.res.cycles (prepare.res.toState s) :=
  (pathRun_sound {} ShrincsMachine.keygenImage 0x1598 s _ _ _ _
    prepare (by simp [prepare.res, Oblig.holds])).1

theorem copyAnswer_steps (s : MachineState) :
    Steps ShrincsMachine.keygenImage (returnEntry.toState s 0x1578)
      copyAnswer.res.steps copyAnswer.res.cycles (copyAnswer.res.toState s) :=
  (pathRun_sound {} ShrincsMachine.keygenImage 0x1598 s _ _ _ _
    copyAnswer (by simp [copyAnswer.res, Oblig.holds])).1

theorem prepare_cost : prepare.res.steps = 424 ∧ prepare.res.cycles = 424 := by
  constructor <;> rfl

theorem copyAnswer_cost : copyAnswer.res.steps = 163 ∧ copyAnswer.res.cycles = 163 := by
  constructor <;> rfl

/-- The raw request consists of the low domain byte, the four-byte
little-endian payload length, 42 symbolic payload bytes, then zero padding. -/
def frameByte (s : MachineState) (i : Nat) : Byte :=
  if i = 0 then (s.getReg .x13).truncate 8
  else if i = 1 then 42
  else if i < 5 then 0
  else if i < 47 then s.getByte (BitVec.ofNat 64 (0x1002e + i - 5))
  else 0

theorem prepare_byte (s : MachineState) (i : Fin 64) :
    (prepare.res.toState s).getByte (BitVec.ofNat 64 (0x10298 + i.val)) =
      frameByte s i.val := by
  fin_cases i <;>
    simp only [frameByte, MachineState.getByte, Result.toState_getMem] <;>
    norm_num [prepare.res, memEval, Addr.eval, E.eval, BinOp.eval, UnOp.eval,
      StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset] <;>
    unfold extractByte replaceByte
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    interval_cases j <;> simp

theorem copyAnswer_byte (s : MachineState) (i : Fin 32) :
    (copyAnswer.res.toState s).getByte (BitVec.ofNat 64 (0x1000e + i.val)) =
      s.getByte (BitVec.ofNat 64 (0x10278 + i.val)) := by
  fin_cases i <;>
    simp only [MachineState.getByte, Result.toState_getMem] <;>
    norm_num [copyAnswer.res, memEval, Addr.eval, E.eval, BinOp.eval, UnOp.eval,
      StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset] <;>
    unfold extractByte replaceByte
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    interval_cases j <;> simp

def framedQuery (s : MachineState) : Query :=
  ⟨0, BitVec.ofNat 512
    (∑ i ∈ Finset.range 64, (frameByte s i).toNat * 2 ^ (8 * i))⟩

theorem prepare_query (s : MachineState) :
    hashInput (prepare.res.toState s) = framedQuery s := by
  have h10 : (prepare.res.toState s).getReg .x10 = 0x10298 := rfl
  have h11 : (prepare.res.toState s).getReg .x11 = 64 := rfl
  unfold hashInput
  rw [h10, h11]
  change (⟨0, readBuffer (prepare.res.toState s) 0x10298 64⟩ : Query) = framedQuery s
  unfold framedQuery
  apply congrArg (fun bytes : BitVec 512 => (⟨0, bytes⟩ : Query))
  unfold readBuffer
  apply congrArg (BitVec.ofNat 512)
  apply Finset.sum_congr rfl
  intro i hi
  rw [prepare_byte s ⟨i, Finset.mem_range.mp hi⟩]

theorem copyAnswer_buffer (s : MachineState) :
    readBuffer (copyAnswer.res.toState s) 0x1000e 32 =
      readBuffer s 0x10278 32 := by
  unfold readBuffer
  apply congrArg (BitVec.ofNat 256)
  apply Finset.sum_congr rfl
  intro i hi
  rw [copyAnswer_byte s ⟨i, Finset.mem_range.mp hi⟩]

end ShrincsGolfCandidate.ShrincsHashSlice

#print axioms ShrincsGolfCandidate.ShrincsHashSlice.prepare_steps
#print axioms ShrincsGolfCandidate.ShrincsHashSlice.copyAnswer_steps
#print axioms ShrincsGolfCandidate.ShrincsHashSlice.prepare_query
#print axioms ShrincsGolfCandidate.ShrincsHashSlice.copyAnswer_buffer
