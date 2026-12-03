import ShrincsGolfCandidate.ShrincsForsAuthCanonical

/-! The authentication routine returns the canonical root for its caller's input buffer. -/
namespace ShrincsGolfCandidate.ShrincsForsAuthResult
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsForsAuthStep ShrincsForsAuthRoot ShrincsForsAuthCanonical
open ShrincsForsAuthSetup ShrincsForsAuthExit ShrincsForsAuthCaller
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 200000

private theorem setup_writes : ShrincsForsAuthInputMemory.stackWrites setup.res.st.mem = true := by
  shrincs_eval

theorem setup_input (s : MachineState) (addr : Word) (ha : addr.toNat < 6000) :
    (setup.res.toState s).getMem addr = s.getMem addr :=
  ShrincsForsAuthInputMemory.preserves_input setup.res setup_writes s addr ha

theorem setup_node (s : MachineState) : currentNode (setup.res.toState s) = currentNode s := rfl

theorem setup_sibling (s : MachineState) (base : Nat) (level : Fin 16)
    (hb : base+256 ≤ 6000) : inputNode (setup.res.toState s) base level.val = inputNode s base level.val := by
  have hl := level.isLt
  unfold inputNode
  rw [setup_input s _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
    setup_input s _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)]

structure Arguments (s : MachineState) (base : Nat) (tree : BitVec 36)
    (leaf : BitVec 9) (index : BitVec 19) : Prop where
  pointer : s.getReg .x12 = BitVec.ofNat 64 base
  layer : s.getReg .x15 = 0
  treeField : s.getReg .x16 = tree.setWidth 64
  typeField : s.getReg .x17 = 3
  leafField : s.getReg .x7 = leaf.setWidth 64
  indexField : s.getReg .x14 = index.setWidth 64

theorem completed_root (hash : Hash) (s : MachineState) (base : Nat)
    (tree : BitVec 36) (leaf : BitVec 9) (index : BitVec 19)
    (h : Arguments s base tree leaf index) (hb : base+256 ≤ 6000) :
    currentNode (completed hash s) = evalWithAnswerFn hash
      (PerfectMerkleTree.climbM (hashNode tree leaf) index.toNat (currentNode s)
        (List.ofFn fun i : Fin 16 => inputNode s base i.val)) := by
  have hs := saved_arguments s
  have hp : ShrincsForsAuthParameters.Parameters (setup.res.toState s) tree leaf :=
    ⟨hs.2.1.trans h.layer, hs.2.2.1.trans h.treeField,
      (by rw [hs.2.2.2.1, h.typeField]; rfl),
      (by rw [hs.2.2.2.2, h.leafField]; exact BitVec.setWidth_setWidth_of_le leaf (by decide))⟩
  have hi : (setup.res.toState s).getReg .x14 = index.setWidth 64 := h.indexField
  have hr := machine_root hash (setup.res.toState s) base tree leaf index
    (ShrincsForsAuthInvariant.setup_invariant base s h.pointer) hb hp hi
  rw [setup_node] at hr
  have hf : (fun i : Fin 16 => inputNode (setup.res.toState s) base i.val) =
      (fun i : Fin 16 => inputNode s base i.val) := by
    funext i
    exact setup_sibling s base i hb
  rw [hf] at hr
  exact hr

theorem returned_root (hash : Hash) (s : MachineState) (base : Nat)
    (tree : BitVec 36) (leaf : BitVec 9) (index : BitVec 19)
    (h : Arguments s base tree leaf index) (hb : base+256 ≤ 6000) :
    currentNode (epilogue.res.toState (completed hash s)) = evalWithAnswerFn hash
      (PerfectMerkleTree.climbM (hashNode tree leaf) index.toNat (currentNode s)
        (List.ofFn fun i : Fin 16 => inputNode s base i.val)) := by
  have he : currentNode (epilogue.res.toState (completed hash s)) = currentNode (completed hash s) := by
    unfold currentNode
    rw [(preserved_node _).1, (preserved_node _).2]
  rw [he]
  exact completed_root hash s base tree leaf index h hb

private theorem exit_writes : ShrincsForsAuthInputMemory.stackWrites epilogue.res.st.mem = true := by
  shrincs_eval

theorem returned_input (hash : Hash) (s : MachineState) (addr : Word)
    (ha : addr.toNat < 6000) :
    (epilogue.res.toState (completed hash s)).getMem addr = s.getMem addr := by
  rw [ShrincsForsAuthInputMemory.preserves_input epilogue.res exit_writes _ addr ha]
  unfold completed
  rw [ShrincsForsAuthInputMemory.walk_input, setup_input s addr ha]
  exact ha

theorem call_arguments (s : MachineState) (base : Nat) (tree : BitVec 36)
    (leaf : BitVec 9) (index : BitVec 19)
    (hb : s.getReg .x18 + 16 = BitVec.ofNat 64 base)
    (ht : s.getReg .x8 = tree.setWidth 64)
    (hl : s.getReg .x9 = leaf.setWidth 64)
    (hi : s.getReg .x19 = index.setWidth 64) :
    Arguments (ShrincsForsAuthEntry.callAuth.res.toState s) base tree leaf index := by
  exact ⟨hb, rfl, ht, rfl, hl, hi⟩

theorem call_root (hash : Hash) (s : MachineState) (base : Nat)
    (tree : BitVec 36) (leaf : BitVec 9) (index : BitVec 19)
    (hb : s.getReg .x18 + 16 = BitVec.ofNat 64 base) (hsize : base+256 ≤ 6000)
    (ht : s.getReg .x8 = tree.setWidth 64) (hl : s.getReg .x9 = leaf.setWidth 64)
    (hi : s.getReg .x19 = index.setWidth 64) :
    currentNode (epilogue.res.toState (completed hash (ShrincsForsAuthEntry.callAuth.res.toState s))) =
      evalWithAnswerFn hash (PerfectMerkleTree.climbM (hashNode tree leaf) index.toNat
        (currentNode s) (List.ofFn fun i : Fin 16 => inputNode s base i.val)) := by
  exact returned_root hash (ShrincsForsAuthEntry.callAuth.res.toState s) base tree leaf index
    (call_arguments s base tree leaf index hb ht hl hi) hsize

end ShrincsGolfCandidate.ShrincsForsAuthResult
#print axioms ShrincsGolfCandidate.ShrincsForsAuthResult.returned_root

#print axioms ShrincsGolfCandidate.ShrincsForsAuthResult.call_root
#print axioms ShrincsGolfCandidate.ShrincsForsAuthResult.returned_input
