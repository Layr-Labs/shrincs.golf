import ShrincsGolfCandidate.ShrincsSignForsSecretContext
/-! Tree, keypair, and counter values survive the first signing FORS hash. -/
namespace ShrincsGolfCandidate.ShrincsSignForsFirstValues
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignForsLeaf (stack secretFrame afterFirst firstAnswer)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

theorem hash_reg (s : MachineState) (a : BitVec 256) (r : Reg) :
    (writeHash s a).getReg r = s.getReg r := rfl

theorem tree (hash : Hash) (depth : Fin 13) (s : MachineState) :
    (afterFirst hash depth s).getReg .x18 = s.getReg .x10 := by
  rw [afterFirst, hash_reg]
  fin_cases depth <;> rfl

theorem leaf (hash : Hash) (depth : Fin 13) (s : MachineState) :
    (afterFirst hash depth s).getReg .x9 = s.getReg .x11 := by
  rw [afterFirst, hash_reg]
  fin_cases depth <;> rfl

theorem counter (hash : Hash) (depth : Fin 13) (s : MachineState) :
    (afterFirst hash depth s).getReg .x8 = s.getReg .x13 := by
  rw [afterFirst, hash_reg]
  fin_cases depth <;> rfl

end ShrincsGolfCandidate.ShrincsSignForsFirstValues
#print axioms ShrincsGolfCandidate.ShrincsSignForsFirstValues.tree
#print axioms ShrincsGolfCandidate.ShrincsSignForsFirstValues.counter
