import ShrincsGolfCandidate.ShrincsSignForsSiblingArguments
import ShrincsGolfCandidate.ShrincsSignXmssSiblingPreserved
/-! The signer passes the selected XMSS leaf’s sibling index into each subsequent subtree call. -/
namespace ShrincsGolfCandidate.ShrincsSignXmssSiblingArguments
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignForsSiblingArguments (siblingIndex sibling_word sibling_xor)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

theorem sibling_bound (selected height : Nat) (hs : selected < 2^9) (hh : height < 9) :
    siblingIndex selected height < 2^(9-height) := by
  rw [siblingIndex, sibling_xor]
  apply Nat.xor_lt_two_pow
  · apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos height)).2
    rwa [← Nat.pow_add, Nat.sub_add_cancel (by omega : height ≤ 9)]
  · exact Nat.one_lt_two_pow (by omega)

theorem next_arguments (j : Fin 5) (level : Fin 8) (s : MachineState) :
    let out := (ShrincsSignXmssSiblingStore.frame j ⟨level.val,by omega⟩).toState s
    out.getReg .x10 = s.getReg .x18 ∧ out.getReg .x11 = s.getReg .x8 ∧
    out.getReg .x13 = ((s.getReg .x9).setWidth 32 >>> (level.val+1)).signExtend 64 ^^^ 1 := by
  fin_cases j <;> fin_cases level <;> exact ⟨rfl,rfl,rfl⟩

theorem next_call (hash : Hash) (j : Fin 5) (level : Fin 8) (s : MachineState)
    (selected : Nat) (hs : selected < 2^17) (hsel : s.getReg .x9 = BitVec.ofNat 64 selected) :
    let out := ShrincsSignXmssSiblingIteration.result hash j ⟨level.val,by omega⟩ s
    out.getReg .x10 = s.getReg .x18 ∧ out.getReg .x11 = s.getReg .x8 ∧
    out.getReg .x13 = BitVec.ofNat 64 (siblingIndex selected (level.val+1)) := by
  let h : Fin 9 := ⟨level.val,by omega⟩
  let t := ShrincsSignXmssSiblingIteration.called hash h s
  have ha := next_arguments j level t
  have hLayer : t.getReg .x18 = s.getReg .x18 := ShrincsSignXmssSiblingPreserved.tree hash h s 2
  have hTree : t.getReg .x8 = s.getReg .x8 := ShrincsSignXmssSiblingPreserved.tree hash h s 0
  have hLeaf : t.getReg .x9 = s.getReg .x9 := ShrincsSignXmssSiblingPreserved.tree hash h s 1
  refine ⟨ha.1.trans hLayer,ha.2.1.trans hTree,ha.2.2.trans ?_⟩
  rw [hLeaf, hsel]
  exact sibling_word selected (level.val+1) (Nat.lt_of_lt_of_le hs (by decide)) (by omega)
end ShrincsGolfCandidate.ShrincsSignXmssSiblingArguments
#print axioms ShrincsGolfCandidate.ShrincsSignXmssSiblingArguments.next_call
