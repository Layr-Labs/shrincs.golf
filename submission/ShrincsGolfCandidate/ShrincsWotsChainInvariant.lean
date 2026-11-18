import ShrincsGolfCandidate.ShrincsWotsChainStep

/-! The register invariant needed to repeat WOTS chain iterations. -/
namespace ShrincsGolfCandidate.ShrincsWotsChainInvariant
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsWotsChainStep
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 200000

structure Invariant (i : Nat) (s : MachineState) : Prop where
  stack : s.getReg .x2 = 16776288
  digit : s.getReg .x20 = BitVec.ofNat 64 i
  limit : s.getReg .x24 = 15

theorem start_eq (s : MachineState) (i : Fin 15) (hs : Invariant i.val s)
    (hp : s.pc = 5624) : start s i = s := by
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> first | exact hs.stack.symm | exact hs.digit.symm | exact hs.limit.symm | rfl
  · exact hp.symm

theorem next_invariant (s : MachineState) (i : Fin 15) (a : BitVec 256) :
    Invariant (i.val+1) (next s i a) := by
  constructor
  · fin_cases i <;> rfl
  · exact next_digit s i a
  · fin_cases i <;> rfl

end ShrincsGolfCandidate.ShrincsWotsChainInvariant
#print axioms ShrincsGolfCandidate.ShrincsWotsChainInvariant.next_invariant
