import ShrincsGolfCandidate.ShrincsSignForsSignatureStoreValues
import ShrincsGolfCandidate.ShrincsSignForsTreeRefinement
import ShrincsGolfCandidate.ShrincsSignForsSelectedRefinement
import ShrincsGolfCandidate.ShrincsSignForsSiblingIteration
/-! FORS signature slots contain the proved secret and authentication-node values. -/
namespace ShrincsGolfCandidate.ShrincsSignForsSignatureValues
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignForsSignatureStoreValues
open ShrincsSignChainResult (seed)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

def nodeAt (s : MachineState) (addr : Nat) : ShrincsSha2.Node :=
  ShrincsBytes.unpack (s.getMem (BitVec.ofNat 64 (addr+8)) ++ s.getMem (BitVec.ofNat 64 addr))

theorem auth_store (tree : Fin 10) (height : Fin 13) (s : MachineState) :
    nodeAt ((ShrincsSignForsSiblingStore.frame tree height).toState s)
      (256+224*tree.val+16*height.val) = ShrincsBytes.unpack (s.getReg .x11 ++ s.getReg .x10) := by
  have h0 := auth_word tree height s ⟨0,by decide⟩
  have h1 := auth_word tree height s ⟨1,by decide⟩
  simp only [Fin.val_mk, Nat.mul_zero, Nat.mul_one, Nat.add_zero, valueReg,
    if_pos (show 0 = 0 from rfl), if_neg (show ¬ (1 = 0) by decide)] at h0 h1
  exact congrArg (fun v : Bytes 16 => ShrincsBytes.unpack v) (congrArg₂ BitVec.append h1 h0)

theorem secret_store (tree : Fin 10) (s : MachineState) :
    nodeAt ((ShrincsSignForsSecretStore.frame tree).toState s) (240+224*tree.val) =
      ShrincsBytes.unpack (s.getReg .x11 ++ s.getReg .x10) := by
  have h0 := secret_word tree s ⟨0,by decide⟩
  have h1 := secret_word tree s ⟨1,by decide⟩
  simp only [Fin.val_mk, Nat.mul_zero, Nat.mul_one, Nat.add_zero, valueReg,
    if_pos (show 0 = 0 from rfl), if_neg (show ¬ (1 = 0) by decide)] at h0 h1
  exact congrArg (fun v : Bytes 16 => ShrincsBytes.unpack v) (congrArg₂ BitVec.append h1 h0)

theorem auth_node (hash : Hash) (j : Fin 10) (height : Fin 13) (s : MachineState)
    (tree : BitVec 36) (leaf : BitVec 9)
    (htree : s.getReg .x10 = tree.setWidth 64) (hleaf : s.getReg .x11 = leaf.setWidth 64)
    (i : Nat) (hi : i < 2^(17-height.val)) (hs : s.getReg .x13 = BitVec.ofNat 64 i) :
    nodeAt (ShrincsSignForsSiblingIteration.result hash j height s) (256+224*j.val+16*height.val) =
      ShrincsSignForsTreeRefinement.reference hash (seed s) tree leaf height.val i :=
  (auth_store j height _).trans
    (ShrincsSignForsTreeRefinement.tree_node hash height.val 0
      (by have := height.isLt; dsimp; omega) s tree leaf htree hleaf i hi hs)

theorem selected_node (hash : Hash) (j : Fin 10) (s : MachineState)
    (tree : BitVec 36) (leaf : BitVec 9) (index : BitVec 17)
    (htree : s.getReg .x8 = tree.setWidth 64) (hleaf : s.getReg .x9 = leaf.setWidth 64)
    (hi : s.getReg .x27 = index.setWidth 64) :
    nodeAt ((ShrincsSignForsSecretStore.frame j).toState
      (ShrincsSignForsSecret.returned s (ShrincsSignForsSelectedRefinement.answer hash s)))
      (240+224*j.val) =
      (ShrincsWotsSecurity.rawPrimitives hash).PRF ShrincsMachine.publicSeed (seed s)
        (ShrincsBoundedAddress.address 0 tree 6 leaf 0 index) :=
  (secret_store j _).trans
    (ShrincsSignForsSelectedRefinement.returned_secret hash s tree leaf index htree hleaf hi)
end ShrincsGolfCandidate.ShrincsSignForsSignatureValues
#print axioms ShrincsGolfCandidate.ShrincsSignForsSignatureValues.auth_node
#print axioms ShrincsGolfCandidate.ShrincsSignForsSignatureValues.selected_node
