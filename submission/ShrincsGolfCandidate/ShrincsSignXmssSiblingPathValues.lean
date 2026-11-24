import ShrincsGolfCandidate.ShrincsSignXmssSiblingArguments
import ShrincsGolfCandidate.ShrincsSignXmssSiblingValues
import ShrincsGolfCandidate.ShrincsSignForsSiblingReference
import ShrincsGolfCandidate.ShrincsSignatureMemory
/-! All nine XMSS sibling nodes stored by the compiled signer equal the reference authentication path. -/
namespace ShrincsGolfCandidate.ShrincsSignXmssSiblingPathValues
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignForsSiblingArguments (siblingIndex)
open ShrincsSignForsSiblingReference (auth_get)
open ShrincsSignForsSignatureValues (nodeAt)
open ShrincsSignChainResult (seed)
open ShrincsSignTreeRefinement (reference)
open ShrincsSignXmssSiblingValues (slot)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

structure Context (layer : BitVec 3) (tree : BitVec 36) (selected : Nat) (s : MachineState) : Prop where
  layerReg : s.getReg .x18 = layer.setWidth 64
  treeReg : s.getReg .x8 = tree.setWidth 64
  selectedReg : s.getReg .x9 = BitVec.ofNat 64 selected

structure Arguments (layer : BitVec 3) (tree : BitVec 36) (selected level : Nat) (s : MachineState) : Prop where
  layerReg : s.getReg .x10 = layer.setWidth 64
  treeReg : s.getReg .x11 = tree.setWidth 64
  siblingReg : s.getReg .x13 = BitVec.ofNat 64 (siblingIndex selected level)

theorem iteration_context (hash : Hash) (j : Fin 5) (level : Fin 9) (s : MachineState)
    (layer : BitVec 3) (tree : BitVec 36) (selected : Nat) (hs : Context layer tree selected s) :
    Context layer tree selected (ShrincsSignXmssSiblingIteration.result hash j level s) :=
  ⟨(ShrincsSignXmssSiblingPreserved.iteration hash j level s 2).trans hs.layerReg,
   (ShrincsSignXmssSiblingPreserved.iteration hash j level s 0).trans hs.treeReg,
   (ShrincsSignXmssSiblingPreserved.iteration hash j level s 1).trans hs.selectedReg⟩

theorem iteration_seed (hash : Hash) (j : Fin 5) (level : Fin 9) (s : MachineState) :
    seed (ShrincsSignXmssSiblingIteration.result hash j level s) = seed s := by
  unfold seed
  rw [ShrincsSignXmssSiblingValues.outside hash j level s 136#64 (by decide) (Or.inl (by unfold slot; dsimp; omega)),
    ShrincsSignXmssSiblingValues.outside hash j level s 128#64 (by decide) (Or.inl (by unfold slot; dsimp; omega))]

theorem prior_slot (hash : Hash) (j : Fin 5) (level : Fin 9) (s : MachineState)
    (k : Nat) (hk : k < level.val) :
    nodeAt (ShrincsSignXmssSiblingIteration.result hash j level s) (slot j k) = nodeAt s (slot j k) := by
  have hj := j.isLt
  have hl := level.isLt
  have mem (b : Nat) (hb : b < 3040+704*j.val+16*level.val) :
      (ShrincsSignXmssSiblingIteration.result hash j level s).getMem (BitVec.ofNat 64 b) =
        s.getMem (BitVec.ofNat 64 b) := by
    have hn : (BitVec.ofNat 64 b).toNat = b := Nat.mod_eq_of_lt (by omega)
    exact ShrincsSignXmssSiblingValues.outside hash j level s (BitVec.ofNat 64 b)
      (by rw [hn]; omega) (Or.inl (hn.trans_lt hb))
  exact congrArg ShrincsBytes.unpack (congrArg₂ BitVec.append
    (mem (slot j k+8) (by unfold slot; omega)) (mem (slot j k) (by unfold slot; omega)))

def Prefix (hash : Hash) (j : Fin 5) (sk : ShrincsSha2.Node) (layer : BitVec 3) (tree : BitVec 36)
    (selected level : Nat) (s : MachineState) : Prop :=
  ∀ k, k < level → nodeAt s (slot j k) = reference hash sk layer tree k (siblingIndex selected k)

theorem prefix_iteration (hash : Hash) (j : Fin 5) (sk : ShrincsSha2.Node) (layer : BitVec 3)
    (tree : BitVec 36) (selected : Nat) (hsel : selected < 2^9) (level : Fin 9) (s : MachineState)
    (hsk : seed s = sk) (ha : Arguments layer tree selected level.val s)
    (hp : Prefix hash j sk layer tree selected level.val s) :
    Prefix hash j sk layer tree selected (level.val+1) (ShrincsSignXmssSiblingIteration.result hash j level s) := by
  intro k hk
  by_cases h : k < level.val
  · exact (prior_slot hash j level s k h).trans (hp k h)
  · have he : k = level.val := by omega
    subst k
    have hv := ShrincsSignXmssSiblingValues.value hash j level s layer tree ha.layerReg ha.treeReg
      _ (ShrincsSignXmssSiblingArguments.sibling_bound selected level.val hsel level.isLt) ha.siblingReg
    rwa [hsk] at hv

theorem prefix_loop (hash : Hash) (j : Fin 5) (sk : ShrincsSha2.Node) (layer : BitVec 3)
    (tree : BitVec 36) (selected : Nat) (hsel : selected < 2^9) (n i : Nat) (hn : i+n ≤ 9)
    (s : MachineState) (hsk : seed s = sk) (hc : Context layer tree selected s)
    (ha : i < 9 → Arguments layer tree selected i s) (hp : Prefix hash j sk layer tree selected i s) :
    Prefix hash j sk layer tree selected (i+n) (ShrincsSignXmssSiblingLoop.run hash j n i s) := by
  induction n generalizing i s with
  | zero => simpa only [Nat.add_zero,ShrincsSignXmssSiblingLoop.run] using hp
  | succ n ih =>
    have hi : i < 9 := by omega
    let level : Fin 9 := ⟨i,hi⟩
    let t := ShrincsSignXmssSiblingIteration.result hash j level s
    have next : i+1 < 9 → Arguments layer tree selected (i+1) t := by
      intro hn'
      have h := ShrincsSignXmssSiblingArguments.next_call hash j ⟨i,by omega⟩ s selected (by omega) hc.selectedReg
      exact ⟨h.1.trans hc.layerReg,h.2.1.trans hc.treeReg,h.2.2⟩
    have done := ih (i+1) (by omega) t ((iteration_seed hash j level s).trans hsk)
      (iteration_context hash j level s layer tree selected hc) next
      (prefix_iteration hash j sk layer tree selected hsel level s hsk (ha hi) hp)
    rw [ShrincsSignXmssSiblingLoop.run, dif_pos hi]
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using done

theorem path_nodes (hash : Hash) (j : Fin 5) (layer : BitVec 3) (tree : BitVec 36)
    (selected : Nat) (hsel : selected < 2^9) (s : MachineState)
    (hc : Context layer tree selected s) (ha : Arguments layer tree selected 0 s) (k : Fin 9) :
    nodeAt (ShrincsSignXmssSiblingLoop.run hash j 9 0 s) (slot j k.val) =
      reference hash (seed s) layer tree k.val (siblingIndex selected k.val) :=
  prefix_loop hash j (seed s) layer tree selected hsel 9 0 (by decide) s rfl hc (fun _ => ha)
    (fun _ h => (Nat.not_lt_zero _ h).elim) k.val k.isLt

theorem signature_auth (hash : Hash) (j : Fin 5) (layer : BitVec 3) (tree : BitVec 36)
    (selected : Nat) (hsel : selected < 2^9) (s : MachineState) (msg : ShrincsSha2.Node)
    (hc : Context layer tree selected s) (ha : Arguments layer tree selected 0 s) :
    (ShrincsSignatureMemory.xmss (ShrincsSignXmssSiblingLoop.run hash j 9 0 s) j).auth =
      (SLHDSA.xmssSign (ShrincsWotsSecurity.rawPrimitives hash) msg (seed s) ShrincsMachine.publicSeed
        (ShrincsSignTreeIndices.baseAddress layer tree) selected).auth := by
  rw [SLHDSA.xmssSign_eq_pair]
  apply Vector.ext
  intro k hk
  simp only [ShrincsSignatureMemory.xmss, Vector.getElem_ofFn]
  exact (path_nodes hash j layer tree selected hsel s hc ha ⟨k,hk⟩).trans (auth_get _ _ selected 9 k hk).symm

end ShrincsGolfCandidate.ShrincsSignXmssSiblingPathValues
#print axioms ShrincsGolfCandidate.ShrincsSignXmssSiblingPathValues.signature_auth
