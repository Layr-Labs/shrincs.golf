import ShrincsGolfCandidate.ShrincsForsAuthSiblings

/-! The compiled authentication loop computes the ordered sequence of typed node hashes. -/
namespace ShrincsGolfCandidate.ShrincsForsAuthRoot
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsForsAuthStep ShrincsForsAuthParameters ShrincsForsAuthInvariant
open ShrincsForsAuthIteration ShrincsForsAuthCost
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 100000

def inputNode (input : MachineState) (base level : Nat) : Bytes 16 :=
  input.getMem (BitVec.ofNat 64 (base + 16*level + 8)) ++
    input.getMem (BitVec.ofNat 64 (base + 16*level))

def nodeRequest (tree : BitVec 36) (leaf : BitVec 9) (level : Nat)
    (index : BitVec 17) (node sibling : Bytes 16) : ShrincsRawOracle.TypedRequest :=
  .publicHash (.thash ShrincsMachine.publicSeed
    (ShrincsRawOracle.addressBytes (ShrincsForsNodeAddress.nodeAddress tree leaf
      (BitVec.ofNat 6 (level+1)) (index >>> 1)))
    (if index.setWidth 64 &&& 1 = 0 then
      [ShrincsBytes.unpack node, ShrincsBytes.unpack sibling]
     else [ShrincsBytes.unpack sibling, ShrincsBytes.unpack node]))

def climb (tree : BitVec 36) (leaf : BitVec 9) (siblings : Nat → Bytes 16) :
    Nat → Nat → BitVec 17 → Bytes 16 → OracleComp HashSpec (Bytes 16)
  | 0, _, _, node => pure node
  | n+1, level, index, node => do
      let answer ← OracleSpec.query (spec := HashSpec)
        (ShrincsRawOracle.request (nodeRequest tree leaf level index node (siblings level)))
      climb tree leaf siblings n (level+1) (index >>> 1) (answer.extractLsb' 0 128)

theorem sibling_eq (s input : MachineState) (base level : Nat)
    (h : Invariant base level s) (hl : level < 13) (hb : base + 208 ≤ 6000)
    (hm : ∀ a : Word, a.toNat < 6000 → s.getMem a = input.getMem a) :
    siblingNode s = inputNode input base level := by
  unfold siblingNode inputNode
  rw [ShrincsForsAuthBounds.sibling_address s base ⟨level, hl⟩ h.path h.position]
  have ha : BitVec.ofNat 64 (base + 16*level) + 8 =
      BitVec.ofNat 64 (base + 16*level + 8) := by
    change BitVec.ofNat 64 (base + 16*level) + BitVec.ofNat 64 8 = _
    rw [← BitVec.ofNat_add]
  rw [ha, hm _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
    hm _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)]

theorem query_for_level (s input : MachineState) (base level : Nat)
    (tree : BitVec 36) (leaf : BitVec 9) (index : BitVec 17)
    (h : Invariant base level s) (hl : level < 13) (hb : base+208 ≤ 6000)
    (hp : Parameters s tree leaf) (hi : s.getReg .x14 = index.setWidth 64)
    (hm : ∀ a : Word, a.toNat < 6000 → s.getMem a = input.getMem a) :
    ShrincsForsAuthHashFrame.pairQuery (ShrincsForsAuthSelect.selected s) =
      ShrincsRawOracle.request (nodeRequest tree leaf level index (currentNode s)
        (inputNode input base level)) := by
  have hh : s.getReg .x23 = (BitVec.ofNat 6 (level+1)).setWidth 64 := by
    rw [h.height]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth_of_le (by decide : 6 ≤ 64), BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [query_eq s tree leaf _ _ (step_context s tree leaf _ index hp hh hi)]
  simp only [typedRequest, children, nodeRequest, hi, sibling_eq s input base level h hl hb hm]

theorem walk_root (hash : Hash) (n : Nat) (s input : MachineState) (base level : Nat)
    (tree : BitVec 36) (leaf : BitVec 9) (index : BitVec 17)
    (hlen : level+n ≤ 13) (h : Invariant base level s) (hb : base+208 ≤ 6000)
    (hp : Parameters s tree leaf) (hi : s.getReg .x14 = index.setWidth 64)
    (hm : ∀ a : Word, a.toNat < 6000 → s.getMem a = input.getMem a) :
    currentNode (evalWithAnswerFn hash (walk n s)).state =
      evalWithAnswerFn hash (climb tree leaf (inputNode input base) n level index (currentNode s)) := by
  induction n generalizing s level index with
  | zero => rfl
  | succ n ih =>
    have hq := query_for_level s input base level tree leaf index h (by omega) hb hp hi hm
    simp (config := { zeta := false, zetaDelta := false }) only [walk, climb, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    rw [hq]
    let answer := evalWithAnswerFn hash (OracleSpec.query (spec := HashSpec)
      (ShrincsRawOracle.request (nodeRequest tree leaf level index (currentNode s)
        (inputNode input base level))))
    have hn := next_invariant base level s answer (by omega) h
    have hm' : ∀ a : Word, a.toNat < 6000 →
        (afterIteration s answer).getMem a = input.getMem a := by
      intro a ha
      rw [ShrincsForsAuthInputMemory.iteration_input s answer a ha, hm a ha]
    have hr := ih (afterIteration s answer) (level+1) (index >>> 1) (by omega) hn
      (parameters_next s answer tree leaf hp) (index_after s answer index hi) hm'
    have hv : currentNode (afterIteration s answer) = answer.extractLsb' 0 128 :=
      iteration_node s answer
    rw [hv] at hr
    exact hr

theorem thirteen_root (hash : Hash) (s : MachineState) (base : Nat)
    (tree : BitVec 36) (leaf : BitVec 9) (index : BitVec 17)
    (h : Invariant base 0 s) (hb : base+208 ≤ 6000)
    (hp : Parameters s tree leaf) (hi : s.getReg .x14 = index.setWidth 64) :
    currentNode (evalWithAnswerFn hash (walk 13 s)).state =
      evalWithAnswerFn hash (climb tree leaf (inputNode s base) 13 0 index (currentNode s)) :=
  walk_root hash 13 s s base 0 tree leaf index (by decide) h hb hp hi (fun _ _ => rfl)

end ShrincsGolfCandidate.ShrincsForsAuthRoot
#print axioms ShrincsGolfCandidate.ShrincsForsAuthRoot.query_for_level

#print axioms ShrincsGolfCandidate.ShrincsForsAuthRoot.thirteen_root
