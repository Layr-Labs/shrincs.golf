import ShrincsGolfCandidate.ShrincsSignForsPair
import ShrincsGolfCandidate.ShrincsSignForsMemory

/-! Parent hashing preserves and restores the saved FORS caller frame. -/
namespace ShrincsGolfCandidate.ShrincsSignForsPairCaller
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignForsLeaf (stack savedReg)
open ShrincsSignForsPair
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

theorem frame_saved (depth : Fin 13) (s : MachineState) (addr : Word)
    (ha : stack depth+136 ≤ addr.toNat) :
    ((frame depth).toState s).getMem addr = s.getMem addr := by
  apply ShrincsKeygenMemoryFrames.preserves (stack depth+136) _ _ s addr ha
  fin_cases depth <;> shrincs_eval

theorem returned_saved (hash : Hash) (depth : Fin 13) (s : MachineState) (addr : Word)
    (ha : stack depth+136 ≤ addr.toNat) :
    (returned hash depth s).getMem addr = s.getMem addr :=
  (ShrincsSignForsMemory.return_frame depth _ addr ha).trans
    ((ShrincsSignForsMemory.hash_saved depth _ _ addr ha (by fin_cases depth <;> rfl)).trans
      (frame_saved depth s addr ha))

theorem result_saved (hash : Hash) (depth : Fin 13) (s : MachineState) (addr : Word)
    (ha : stack depth+136 ≤ addr.toNat) :
    (result hash depth s).getMem addr = s.getMem addr :=
  (ShrincsSignForsMemory.epilogue_memory _ addr).trans (returned_saved hash depth s addr ha)

theorem restored_register (hash : Hash) (depth : Fin 13) (s : MachineState) (i : Fin 9) :
    (result hash depth s).getReg (savedReg i) =
      s.getMem (BitVec.ofNat 64 (stack depth+136+8*i.val)) := by
  rw [result, ShrincsSignForsMemory.epilogue_register _ _ (returned_stack hash depth s) i,
    ← BitVec.ofNat_add, ← Nat.add_assoc]
  exact returned_saved hash depth s _ (by fin_cases depth <;> fin_cases i <;> decide)

theorem return_pc (hash : Hash) (depth : Fin 13) (s : MachineState) :
    (result hash depth s).pc =
      s.getMem (BitVec.ofNat 64 (stack depth+200)) &&& 18446744073709551614#64 := by
  rw [result, ShrincsSignForsMemory.epilogue_return_pc _ _ (returned_stack hash depth s)]
  have ha : BitVec.ofNat 64 (stack depth) + 200 = BitVec.ofNat 64 (stack depth+200) := by
    rw [BitVec.ofNat_add]
    rfl
  rw [ha, returned_saved hash depth s _ (by fin_cases depth <;> decide)]

theorem return_stack (hash : Hash) (depth : Fin 13) (s : MachineState) :
    (result hash depth s).getReg .x2 = BitVec.ofNat 64 (stack depth+208) := by
  change (returned hash depth s).getReg .x2 + 208#64 = _
  rw [returned_stack, BitVec.ofNat_add]

def passthroughReg (i : Fin 4) : Reg :=
  match i.val with
  | 0 => .x24
  | 1 => .x25
  | 2 => .x26
  | _ => .x27

theorem leaf_untouched (hash : Hash) (depth : Fin 13) (s : MachineState) (i : Fin 4) :
    (ShrincsSignForsLeaf.result hash depth s).getReg (passthroughReg i) =
      s.getReg (passthroughReg i) := by
  fin_cases depth <;> fin_cases i <;> rfl

theorem untouched (hash : Hash) (depth : Fin 13) (s : MachineState) (i : Fin 4) :
    (result hash depth s).getReg (passthroughReg i) = s.getReg (passthroughReg i) := by
  fin_cases depth <;> fin_cases i <;> rfl

end ShrincsGolfCandidate.ShrincsSignForsPairCaller
#print axioms ShrincsGolfCandidate.ShrincsSignForsPairCaller.restored_register
