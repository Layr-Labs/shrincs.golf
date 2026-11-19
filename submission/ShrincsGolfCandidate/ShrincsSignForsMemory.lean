import ShrincsGolfCandidate.ShrincsSignForsLeaf
import ShrincsGolfCandidate.ShrincsKeygenMemoryFrames

/-! Signing FORS leaf calls preserve their caller's memory and restore its frame. -/
namespace ShrincsGolfCandidate.ShrincsSignForsMemory
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignForsLeaf
open ShrincsKeygenMemoryFrames (preserves)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

theorem secret_frame (depth : Fin 13) (s : MachineState) (addr : Word)
    (ha : stack depth+208 ≤ addr.toNat) :
    ((secretFrame depth).toState s).getMem addr = s.getMem addr := by
  apply preserves (stack depth+208) _ _ s addr ha
  fin_cases depth <;> shrincs_eval

theorem leaf_frame (depth : Fin 13) (s : MachineState) (addr : Word)
    (ha : stack depth+136 ≤ addr.toNat) :
    ((leafFrame depth).toState s).getMem addr = s.getMem addr := by
  apply preserves (stack depth+136) _ _ s addr ha
  fin_cases depth <;> shrincs_eval

theorem return_frame (depth : Fin 13) (s : MachineState) (addr : Word)
    (ha : stack depth+136 ≤ addr.toNat) :
    ((returnFrame depth).toState s).getMem addr = s.getMem addr := by
  apply preserves (stack depth+136) _ _ s addr ha
  fin_cases depth <;> shrincs_eval

theorem hash_saved (depth : Fin 13) (s : MachineState) (a : BitVec 256) (addr : Word)
    (ha : stack depth+136 ≤ addr.toNat)
    (hout : s.getReg .x12 = BitVec.ofNat 64 (stack depth-680)) :
    (writeHash s a).getMem addr = s.getMem addr := by
  have ne (w : Word) (hw : w.toNat < stack depth+136) : addr ≠ w := by
    intro he
    subst addr
    omega
  simp only [writeHash, MachineState.writeWords, MachineState.getMem_setPC, hout]
  have h0 : addr ≠ BitVec.ofNat 64 (stack depth-680) := ne _ (by fin_cases depth <;> decide)
  have h1 : addr ≠ BitVec.ofNat 64 (stack depth-680) + 8 := ne _ (by fin_cases depth <;> decide)
  have h2 : addr ≠ BitVec.ofNat 64 (stack depth-680) + 8 + 8 := ne _ (by fin_cases depth <;> decide)
  have h3 : addr ≠ BitVec.ofNat 64 (stack depth-680) + 8 + 8 + 8 := ne _ (by fin_cases depth <;> decide)
  simp only [MachineState.getMem_setMem_ne h3, MachineState.getMem_setMem_ne h2,
    MachineState.getMem_setMem_ne h1, MachineState.getMem_setMem_ne h0]

theorem first_saved (hash : Hash) (depth : Fin 13) (s : MachineState) (addr : Word)
    (ha : stack depth+208 ≤ addr.toNat) :
    (afterFirst hash depth s).getMem addr = s.getMem addr :=
  (hash_saved depth _ _ addr (by omega) (by fin_cases depth <;> rfl)).trans
    (secret_frame depth s addr ha)

theorem second_saved (hash : Hash) (depth : Fin 13) (s : MachineState) (addr : Word)
    (ha : stack depth+208 ≤ addr.toNat) :
    (afterSecond hash depth s).getMem addr = s.getMem addr :=
  (hash_saved depth _ _ addr (by omega) (by fin_cases depth <;> rfl)).trans
    ((leaf_frame depth _ addr (by omega)).trans (first_saved hash depth s addr ha))

theorem epilogue_memory (s : MachineState) (addr : Word) :
    (epilogue.res.toState s).getMem addr = s.getMem addr := rfl

theorem ancestor (hash : Hash) (depth : Fin 13) (s : MachineState) (addr : Word)
    (ha : stack depth+208 ≤ addr.toNat) :
    (result hash depth s).getMem addr = s.getMem addr :=
  (epilogue_memory _ addr).trans
    ((return_frame depth _ addr (by omega)).trans (second_saved hash depth s addr ha))

theorem epilogue_register (s : MachineState) (base : Word) (hsp : s.getReg .x2 = base) (i : Fin 9) :
    (epilogue.res.toState s).getReg (savedReg i) = s.getMem (base+BitVec.ofNat 64 (136+8*i.val)) := by
  have hsp' : s.regs .x2 = base := hsp
  fin_cases i <;> simp [Result.toState, SymState.toState, epilogue.res, savedReg,
    RegFile.get, E.eval, BinOp.eval, memEval, hsp', MachineState.getReg]

theorem epilogue_return_stack (s : MachineState) (base : Word) (hsp : s.getReg .x2 = base) :
    (epilogue.res.toState s).getReg .x2 = base+208#64 := by
  change s.getReg .x2+208#64 = _
  rw [hsp]

theorem epilogue_return_pc (s : MachineState) (base : Word) (hsp : s.getReg .x2 = base) :
    (epilogue.res.toState s).pc = s.getMem (base+200) &&& 18446744073709551614#64 := by
  simp [Result.toState, SymState.toState, epilogue.res, E.eval, BinOp.eval, memEval, hsp]

end ShrincsGolfCandidate.ShrincsSignForsMemory
#print axioms ShrincsGolfCandidate.ShrincsSignForsMemory.ancestor
