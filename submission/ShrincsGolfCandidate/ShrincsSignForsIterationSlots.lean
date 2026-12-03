import ShrincsGolfCandidate.ShrincsSignForsGenerationMemory
import ShrincsGolfCandidate.ShrincsSignForsSignatureValues
import ShrincsGolfCandidate.ShrincsForsDecodedIndices
import ShrincsGolfCandidate.ShrincsSignatureMemory
/-! The selected secret and all previously written signature nodes after a FORS iteration. -/
namespace ShrincsGolfCandidate.ShrincsSignForsIterationSlots
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64
open ShrincsSignForsSigningIteration (path hashed result path_carry)
open ShrincsSignForsSignatureValues (nodeAt selected_node)
open ShrincsSignForsGenerationMemory (path_seed iteration_outside)
open ShrincsSignChainResult (seed)
open ShrincsSignForsTreeIndices (baseAddress)
open ShrincsSignatureMemory (forsTree)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

def messageDigest (a : BitVec 256) : List SLHDSA.Byte :=
  (SLHDSA.splitDigest ShrincsSha2.params (ShrincsBytes.unpack (a.extractLsb' 0 184))).md.toList

theorem selected (hash : Hash) (j : Fin 8) (s : MachineState)
    (tree : BitVec 36) (leaf : BitVec 9) (index : BitVec 19)
    (ht : s.getReg .x8 = tree.setWidth 64) (hl : s.getReg .x9 = leaf.setWidth 64)
    (hi : s.getReg .x27 = index.setWidth 64) :
    (forsTree (result hash j s) j).sk = SLHDSA.forsSkGenCore (ShrincsWotsSecurity.rawPrimitives hash).core
      (seed s) ShrincsMachine.publicSeed (baseAddress tree leaf) index.toNat := by
  have value := selected_node hash j (path hash j s) tree leaf index
    ((path_carry hash j s 0).trans ht) ((path_carry hash j s 1).trans hl)
    ((path_carry hash j s 8).trans hi)
  rw [path_seed] at value
  have he : SLHDSA.forsSkAdrs (baseAddress tree leaf) index.toNat =
      ShrincsBoundedAddress.address19 0 tree 6 leaf 0 index := by
    simp [baseAddress, SLHDSA.forsSkAdrs, SLHDSA.Adrs.setTypeAndClear, SLHDSA.Adrs.setKeyPairAddress,
      SLHDSA.Adrs.getKeyPairAddress, SLHDSA.Adrs.setTreeIndex,
      ShrincsBoundedAddress.address, ShrincsBoundedAddress.address19, SLHDSA.AddrType.toCode]
  rw [SLHDSA.forsSkGenCore, he]
  exact value

theorem signature_secret (hash : Hash) (j : Fin 8) (s : MachineState)
    (tree : BitVec 36) (leaf : BitVec 9) (a : BitVec 256)
    (ht : s.getReg .x8 = tree.setWidth 64) (hl : s.getReg .x9 = leaf.setWidth 64)
    (hi : s.getReg .x27 = (ShrincsForsDecodedIndices.globalBits a j).setWidth 64) :
    (forsTree (result hash j s) j).sk =
      ((SLHDSA.forsSign (ShrincsWotsSecurity.rawPrimitives hash) (messageDigest a) (seed s)
        ShrincsMachine.publicSeed (baseAddress tree leaf))[j.val]'j.isLt).sk := by
  rw [SLHDSA.forsSign_eq_ofFn, Vector.getElem_ofFn]
  have h := selected hash j s tree leaf (ShrincsForsDecodedIndices.globalBits a j) ht hl hi
  rw [ShrincsForsDecodedIndices.global_spec] at h
  exact h

theorem auth_after_secret (hash : Hash) (j : Fin 8) (s : MachineState) :
    (forsTree (result hash j s) j).auth = (forsTree (path hash j s) j).auth := by
  apply Vector.ext
  intro k hk
  change k < 16 at hk
  simp only [forsTree, Vector.getElem_ofFn, ShrincsForsAuthRoot.inputNode]
  have mem (base : Nat) (hb : 256+272*j.val ≤ base) (hsmall : base < 6000) :
      (result hash j s).getMem (BitVec.ofNat 64 base) = (path hash j s).getMem (BitVec.ofNat 64 base) := by
    have hnat : (BitVec.ofNat 64 base).toNat = base := Nat.mod_eq_of_lt (by omega)
    exact (ShrincsSignForsStoreMemory.secret_frame j _ _ (hnat.trans_lt hsmall)
      (Or.inr (by rw [hnat]; omega))).trans
      (ShrincsSignForsStoreMemory.prf_returned _ _ _ (hnat.trans_lt hsmall))
  have hj := j.isLt
  rw [mem (256+272*j.val+16*k+8) (by omega) (by omega),
    mem (256+272*j.val+16*k) (by omega) (by omega)]

theorem signature_ext (a b : SLHDSA.ForsTreeSigCore ShrincsSha2.params ShrincsSha2.primitives.core)
    (hs : a.sk = b.sk) (ha : a.auth = b.auth) : a = b := by
  cases a
  cases b
  cases hs
  cases ha
  rfl

theorem prior_tree (hash : Hash) (j k : Fin 8) (hk : k.val < j.val) (s : MachineState) :
    forsTree (result hash j s) k = forsTree s k := by
  have mem (base : Nat) (hb : base < 240+272*j.val) :
      (result hash j s).getMem (BitVec.ofNat 64 base) = s.getMem (BitVec.ofNat 64 base) := by
    have hj := j.isLt
    have hnat : (BitVec.ofNat 64 base).toNat = base := Nat.mod_eq_of_lt (by omega)
    apply iteration_outside hash j s _ (by rw [hnat]; omega)
    exact Or.inl (hnat.trans_lt hb)
  apply signature_ext
  · simp only [forsTree, ShrincsForsAuthRoot.inputNode, Nat.mul_zero, Nat.add_zero]
    rw [mem (240+272*k.val+8) (by omega), mem (240+272*k.val) (by omega)]
  · apply Vector.ext
    intro i hi
    change i < 16 at hi
    simp only [forsTree, Vector.getElem_ofFn, ShrincsForsAuthRoot.inputNode]
    rw [mem (256+272*k.val+16*i+8) (by omega), mem (256+272*k.val+16*i) (by omega)]

theorem iteration_seed (hash : Hash) (j : Fin 8) (s : MachineState) :
    seed (result hash j s) = seed s := by
  unfold seed
  rw [iteration_outside hash j s 136#64 (by decide) (Or.inl (by change 136 < _; omega)),
    iteration_outside hash j s 128#64 (by decide) (Or.inl (by change 128 < _; omega))]

end ShrincsGolfCandidate.ShrincsSignForsIterationSlots
#print axioms ShrincsGolfCandidate.ShrincsSignForsIterationSlots.signature_secret
#print axioms ShrincsGolfCandidate.ShrincsSignForsIterationSlots.prior_tree
