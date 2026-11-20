import ShrincsGolfCandidate.ShrincsXmssAuthRoot
import ShrincsGolfCandidate.ShrincsAuthClimbReference

/-! The compiled XMSS authentication call recovers the canonical root from
the nine sibling nodes stored in the submitted signature. -/
namespace ShrincsGolfCandidate.ShrincsXmssAuthRefinement
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsForsAuthStep (currentNode)
open ShrincsForsAuthRoot (inputNode)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

theorem climb_eq (layer : BitVec 3) (tree : BitVec 36) (siblings : Nat → Bytes 16)
    (n level : Nat) (index : BitVec 17) (value : Bytes 16) :
    ShrincsXmssAuthRoot.climb layer tree siblings n level index value =
      ShrincsAuthClimbReference.climb layer tree 2 0 siblings n level index value := by
  induction n generalizing level index value with
  | zero => rfl
  | succ n ih =>
      simp only [ShrincsXmssAuthRoot.climb, ShrincsAuthClimbReference.climb]
      apply bind_congr
      intro answer
      exact ih _ _ _

theorem returned_root (hash : Hash) (s : MachineState) (base : Nat)
    (layer : BitVec 3) (tree : BitVec 36) (leaf : BitVec 9)
    (hb : base+704 ≤ 6000) (hs : s.getReg .x27 = BitVec.ofNat 64 base)
    (hl : s.getReg .x18 = layer.setWidth 64) (ht : s.getReg .x8 = tree.setWidth 64)
    (hk : s.getReg .x9 = leaf.setWidth 64) :
    ShrincsBytes.unpack (currentNode (ShrincsXmssAuthExecution.returned hash s)) =
      PerfectMerkleTree.climb
        (SLHDSA.xmssNodeHash (ShrincsWotsSecurity.rawPrimitives hash) ShrincsMachine.publicSeed
          (ShrincsBoundedAddress.address layer tree 0 0 0 0))
        leaf.toNat (ShrincsBytes.unpack (currentNode s))
        (List.ofFn fun i : Fin 9 => ShrincsBytes.unpack (inputNode s (base+560) i.val)) := by
  rw [ShrincsXmssAuthRoot.returned_root hash s base layer tree leaf hb hs hl ht hk,
    climb_eq, ShrincsAuthClimbReference.xmss_recovery hash layer tree _ 9 (by decide),
    ShrincsAuthClimbReference.path_eq_ofFn,
    BitVec.toNat_setWidth_of_le (by decide : 9 ≤ 17)]
  simp only [Nat.zero_add]

end ShrincsGolfCandidate.ShrincsXmssAuthRefinement
#print axioms ShrincsGolfCandidate.ShrincsXmssAuthRefinement.returned_root
