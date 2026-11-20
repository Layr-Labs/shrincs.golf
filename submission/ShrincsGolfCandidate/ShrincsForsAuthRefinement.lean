import ShrincsGolfCandidate.ShrincsAuthClimbReference

/-! The compiled FORS authentication routine recovers the canonical root
from all thirteen loaded sibling nodes. -/
namespace ShrincsGolfCandidate.ShrincsForsAuthRefinement
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsForsAuthStep (currentNode)
open ShrincsForsAuthRoot (inputNode)
open ShrincsForsAuthInvariant (Invariant)
open ShrincsForsAuthParameters (Parameters)
set_option backward.isDefEq.respectTransparency false

theorem thirteen_root (hash : Hash) (s : MachineState) (base : Nat)
    (tree : BitVec 36) (leaf : BitVec 9) (index : BitVec 17)
    (h : Invariant base 0 s) (hb : base+208 ≤ 6000)
    (hp : Parameters s tree leaf) (hi : s.getReg .x14 = index.setWidth 64) :
    ShrincsBytes.unpack (currentNode (evalWithAnswerFn hash (ShrincsForsAuthCost.walk 13 s)).state) =
      PerfectMerkleTree.climb
        (SLHDSA.forsNodeHash (ShrincsWotsSecurity.rawPrimitives hash) ShrincsMachine.publicSeed
          (ShrincsBoundedAddress.address 0 tree 3 leaf 0 0))
        index.toNat (ShrincsBytes.unpack (currentNode s))
        (List.ofFn fun i : Fin 13 => ShrincsBytes.unpack (inputNode s base i.val)) := by
  rw [ShrincsForsAuthRoot.thirteen_root hash s base tree leaf index h hb hp hi,
    ShrincsAuthClimbReference.fors_climb,
    ShrincsAuthClimbReference.fors_recovery hash tree leaf _ 13 (by decide),
    ShrincsAuthClimbReference.path_eq_ofFn]
  simp only [Nat.zero_add]

end ShrincsGolfCandidate.ShrincsForsAuthRefinement
#print axioms ShrincsGolfCandidate.ShrincsForsAuthRefinement.thirteen_root
