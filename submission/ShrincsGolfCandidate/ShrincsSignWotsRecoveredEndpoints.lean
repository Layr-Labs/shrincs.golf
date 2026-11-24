import ShrincsGolfCandidate.ShrincsSignWotsRecoveryFrames
import ShrincsGolfCandidate.ShrincsSignWotsRecoveryElementValues
/-! The signer’s 35 stored endpoint words agree with the reference WOTS public-key recovery. -/
namespace ShrincsGolfCandidate.ShrincsSignWotsRecoveredEndpoints
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignWotsRecoveryInvariant (Invariant)
open ShrincsSignWotsRecoveryElementValues (signatureNode expected)
open ShrincsWotsRecoveredEndpoints (node digitValue)
open ShrincsSignWotsRecoveryIteration (result)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

theorem previous (hash : Hash) (s : MachineState) (i j : Fin 35) (hd : digitValue s i ≤ 15) (hji : j.val < i.val) :
    node (result hash s i hd) j = node s j := by
  have h (off : Nat) (hoff : off = 16776424+16*j.val ∨ off = 16776432+16*j.val) :
      (result hash s i hd).getMem (BitVec.ofNat 64 off) = s.getMem (BitVec.ofNat 64 off) := by
    apply ShrincsSignWotsRecoveryFrames.iteration
    · right; simp only [BitVec.toNat_ofNat]; have := j.isLt; omega
    · simp only [BitVec.toNat_ofNat]; have := j.isLt; omega
  exact congrArg₂ BitVec.append (h _ (Or.inr rfl)) (h _ (Or.inl rfl))

theorem sig_preserved (hash : Hash) (s : MachineState) (i j : Fin 35) (hd : digitValue s i ≤ 15)
    (hb : (s.getReg .x21).toNat+560 ≤ 6000) : signatureNode (result hash s i hd) j = signatureNode s j := by
  have h (off : Nat) (hoff : off < 560) : (result hash s i hd).getMem (s.getReg .x21 + BitVec.ofNat 64 off) =
      s.getMem (s.getReg .x21 + BitVec.ofNat 64 off) := by
    have ha : (s.getReg .x21 + BitVec.ofNat 64 off).toNat < 6000 := by simp only [BitVec.toNat_add,BitVec.toNat_ofNat]; omega
    exact ShrincsSignWotsRecoveryFrames.iteration hash s i hd _ (Or.inl ha) (by omega)
  unfold signatureNode
  rw [ShrincsSignWotsRecoveryInvariant.pointer]
  exact congrArg₂ BitVec.append (h _ (by have := j.isLt; omega)) (h _ (by have := j.isLt; omega))

structure Values (hash : Hash) (source : MachineState) (layer : BitVec 3) (tree : BitVec 36) (leaf : BitVec 9)
    (n : Nat) (s : MachineState) : Prop where
  machine : Invariant n s
  layerReg : s.getReg .x18 = layer.setWidth 64
  treeReg : s.getReg .x8 = tree.setWidth 64
  leafReg : s.getReg .x9 = leaf.setWidth 64
  signatures : ∀ j, signatureNode s j = signatureNode source j
  digits : ∀ j, digitValue s j = digitValue source j
  nodes : ∀ j : Fin 35, j.val < n → ShrincsBytes.unpack (node s j) = expected hash source layer tree leaf j

theorem next_values (hash : Hash) (source : MachineState) (layer : BitVec 3) (tree : BitVec 36) (leaf : BitVec 9)
    (s : MachineState) (i : Fin 35) (hs : Values hash source layer tree leaf i.val s) :
    Values hash source layer tree leaf (i.val+1) (result hash s i (hs.machine.digits i)) := by
  have reg := ShrincsSignWotsLoopPreserved.recovery_iteration hash s i (hs.machine.digits i) hs.machine
  refine ⟨ShrincsSignWotsRecoveryInvariant.next hash s i _ hs.machine,(reg 2).trans hs.layerReg,(reg 0).trans hs.treeReg,
    (reg 1).trans hs.leafReg,fun j => (sig_preserved hash s i j _ hs.machine.pointer).trans (hs.signatures j),
    fun j => (congrArg BitVec.toNat (ShrincsSignWotsRecoveryInvariant.bytes hash s i _ j)).trans (hs.digits j), ?_⟩
  intro j hj
  by_cases he : j.val = i.val
  · have hj' : j = i := Fin.ext he
    subst j
    rw [ShrincsSignWotsRecoveryElementValues.iteration hash s i _ layer tree leaf hs.layerReg hs.treeReg hs.leafReg]
    unfold expected
    rw [hs.signatures,hs.digits]
  · rw [previous hash s i j _ (by omega)]
    exact hs.nodes j (by omega)

theorem loop (hash : Hash) (source : MachineState) (layer : BitVec 3) (tree : BitVec 36) (leaf : BitVec 9)
    (n i : Nat) (s : MachineState) (hb : i+n ≤ 35) (h : Values hash source layer tree leaf i s) :
    Values hash source layer tree leaf (i+n) (ShrincsSignWotsRecoveryLoop.run hash n i s).state := by
  induction n generalizing i s with
  | zero => simpa only [ShrincsSignWotsRecoveryLoop.run,Nat.add_zero] using h
  | succ n ih =>
    have hi : i < 35 := by omega
    let j : Fin 35 := ⟨i,hi⟩
    have hd := h.machine.digits ⟨i,hi⟩
    simp only [ShrincsSignWotsRecoveryLoop.run,dif_pos hi,dif_pos hd]
    simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (i+1) _ (by omega) (next_values hash source layer tree leaf s j h)

def signature (s : MachineState) : Vector ShrincsSha2.Node 35 := Vector.ofFn fun i => ShrincsBytes.unpack (signatureNode s i)

private def view (s : MachineState) := s.setReg .x27 (s.getReg .x21)

private theorem same_signature (s : MachineState) : ShrincsWotsRecoveredEndpoints.signature (view s) = signature s := by
  apply congrArg Vector.ofFn
  funext i
  rfl

theorem reference_endpoints (hash : Hash) (s : MachineState) (inv : Invariant 0 s) (layer : BitVec 3) (tree : BitVec 36)
    (leaf : BitVec 9) (hl : s.getReg .x18 = layer.setWidth 64) (ht : s.getReg .x8 = tree.setWidth 64)
    (hk : s.getReg .x9 = leaf.setWidth 64) (message : ShrincsSha2.Node)
    (hd : ∀ i : Fin 35, digitValue s i = SLHDSA.chainStepsCore ShrincsSha2.primitives.core message i.val) (i : Fin 35) :
    ShrincsBytes.unpack (node (ShrincsSignWotsRecoveryLoop.run hash 35 0 s).state i) =
      (SLHDSA.wotsPkFromSigTops (ShrincsWotsSecurity.rawPrimitives hash) (signature s) message ShrincsMachine.publicSeed
        (ShrincsBoundedAddress.address layer tree 0 leaf 0 0)).get i := by
  have init : Values hash s layer tree leaf 0 s := ⟨inv,hl,ht,hk,fun _ => rfl,fun _ => rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  have hm := (loop hash s layer tree leaf 35 0 s (by decide) init).nodes i i.isLt
  have hr := ShrincsWotsRecoveredEndpoints.expected_reference hash (view s) layer tree leaf message i (hd i)
  rw [same_signature] at hr
  exact hm.trans hr
end ShrincsGolfCandidate.ShrincsSignWotsRecoveredEndpoints
#print axioms ShrincsGolfCandidate.ShrincsSignWotsRecoveredEndpoints.reference_endpoints
