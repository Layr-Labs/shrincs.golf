import ShrincsGolfCandidate.ShrincsForsAuthContext

/-! Typed FORS hash semantics for a complete compiled authentication iteration. -/
namespace ShrincsGolfCandidate.ShrincsForsAuthStep
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsForsAuthSelect ShrincsForsAuthMemory ShrincsForsAuthIteration
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def currentNode (s : MachineState) : Bytes 16 := s.getReg .x11 ++ s.getReg .x10

def siblingNode (s : MachineState) : Bytes 16 :=
  s.getMem (siblingAddress s + 8) ++ s.getMem (siblingAddress s)

def children (s : MachineState) : List ShrincsSha2.Node :=
  if s.getReg .x14 &&& 1 = 0 then
    [ShrincsBytes.unpack (currentNode s), ShrincsBytes.unpack (siblingNode s)]
  else [ShrincsBytes.unpack (siblingNode s), ShrincsBytes.unpack (currentNode s)]

structure Context (s : MachineState) (tree : BitVec 36) (leaf : BitVec 9)
    (height : BitVec 6) (index : BitVec 19) : Prop where
  layer : s.getMem 16776120#64 = 0
  treeField : s.getMem 16776128#64 = tree.setWidth 64
  typeField : ((s.getMem 16776136#64).setWidth 32).setWidth 64 = 3
  leafField : (s.getMem 16776136#64 >>> 32) = leaf.setWidth 64
  heightField : s.getReg .x23 = height.setWidth 64
  parentField : ((s.getReg .x14).setWidth 32 >>> 1).signExtend 64 = index.setWidth 64

def typedRequest (s : MachineState) (tree : BitVec 36) (leaf : BitVec 9)
    (height : BitVec 6) (index : BitVec 19) : ShrincsRawOracle.TypedRequest :=
  .publicHash (.thash ShrincsMachine.publicSeed
    (ShrincsRawOracle.addressBytes (ShrincsForsNodeAddress.nodeAddress tree leaf height index))
    (children s))

theorem query_eq (s : MachineState) (tree : BitVec 36) (leaf : BitVec 9)
    (height : BitVec 6) (index : BitVec 19) (h : Context s tree leaf height index) :
    ShrincsForsAuthHashFrame.pairQuery (selected s) =
      ShrincsRawOracle.request (typedRequest s tree leaf height index) := by
  have hp := selected_bytes s
  by_cases hb : s.getReg .x14 &&& 1 = 0
  · simp only [hb, if_true] at hp
    simpa only [typedRequest, children, hb, if_true] using
      ShrincsForsAuthContext.selected_query s tree leaf height index (currentNode s) (siblingNode s)
        h.layer h.treeField h.typeField h.leafField h.heightField h.parentField hp
  · simp only [hb, if_false] at hp
    simpa only [typedRequest, children, hb, if_false] using
      ShrincsForsAuthContext.selected_query s tree leaf height index (siblingNode s) (currentNode s)
        h.layer h.treeField h.typeField h.leafField h.heightField h.parentField hp

theorem execute_typed (s : MachineState) (tree : BitVec 36) (leaf : BitVec 9)
    (height : BitVec 6) (index : BitVec 19) (h : Context s tree leaf height index)
    (hbound : (siblingAddress s).toNat ≤ 5984)
    (halign : (siblingAddress s).toNat % 8 = 0) (fuel : Nat) :
    execute ShrincsMachine.verifyImage (fuel + 253 + cost s)
      (ShrincsForsAuthLoad.entry.toState s 5216) = (do
      let answer ← OracleSpec.query (spec := HashSpec)
        (ShrincsRawOracle.request (typedRequest s tree leaf height index))
      (fun r : Execution => r.charge (cost s + 552) 1) <$>
        execute ShrincsMachine.verifyImage fuel (afterIteration s answer)) := by
  rw [execute_iteration s hbound halign fuel, query_eq s tree leaf height index h]

theorem node_after (s : MachineState) (answer : BitVec 256) :
    ShrincsBytes.unpack (currentNode (afterIteration s answer)) =
      ShrincsBytes.unpack (answer.extractLsb' 0 128) := by
  unfold currentNode
  rw [iteration_node]

theorem parent_word (index : BitVec 17) :
    ((index.setWidth 64 |>.setWidth 32) >>> 1).signExtend 64 =
      (index >>> 1).setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  interval_cases j <;> simp [BitVec.getElem_signExtend]

theorem parent_word19 (index : BitVec 19) :
    ((index.setWidth 64 |>.setWidth 32) >>> 1).signExtend 64 =
      (index >>> 1).setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  interval_cases j <;> simp [BitVec.getElem_signExtend]

theorem index_after (s : MachineState) (answer : BitVec 256) (index : BitVec 19)
    (hi : s.getReg .x14 = index.setWidth 64) :
    (afterIteration s answer).getReg .x14 = (index >>> 1).setWidth 64 := by
  rw [iteration_index, hi, parent_word19]

end ShrincsGolfCandidate.ShrincsForsAuthStep
#print axioms ShrincsGolfCandidate.ShrincsForsAuthStep.execute_typed
#print axioms ShrincsGolfCandidate.ShrincsForsAuthStep.node_after

#print axioms ShrincsGolfCandidate.ShrincsForsAuthStep.index_after
