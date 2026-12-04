import ShrincsGolfCandidate.ShrincsForsAuthParameters
import ShrincsGolfCandidate.ShrincsSignAuthRoutine
import ShrincsGolfCandidate.ShrincsBoundedAddress

/-! The signer's shared authentication helper accepts every bounded protocol
address, including FORS and every XMSS layer. -/
namespace ShrincsGolfCandidate.ShrincsSignAuthBoundedContext
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignAuthHashFrame ShrincsSignAuthSelect ShrincsSignAuthIteration
open ShrincsForsAuthStep (currentNode)
open ShrincsSignAuthMemory (siblingAddress)
open ShrincsBoundedAddress (address addressBits address19 addressBits19)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

theorem packed_address (s : MachineState) (layer : BitVec 3) (tree : BitVec 36)
    (kind : BitVec 3) (leaf : BitVec 9) (height : BitVec 6) (index : BitVec 17)
    (hz : s.getMem 16775960#64 = layer.setWidth 64)
    (ht : s.getMem 16775968#64 = tree.setWidth 64)
    (hy : ((s.getMem 16775976#64).setWidth 32).setWidth 64 = kind.setWidth 64)
    (hl : (s.getMem 16775976#64 >>> 32) = leaf.setWidth 64)
    (hh : s.getReg .x23 = height.setWidth 64)
    (hi : s.getMem 16775952#64 = index.setWidth 64) :
    packedAddress s = addressBits layer tree kind leaf height index := by
  unfold packedAddress word32
  rw [hz, ht, hy, hl, hh, hi]
  unfold addressBits
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
  interval_cases j <;>
    simp [BitVec.getElem_signExtend, Bool.or_comm, Bool.or_left_comm, Bool.or_assoc]

theorem typed_query (s : MachineState) (layer : BitVec 3) (tree : BitVec 36)
    (kind : BitVec 3) (leaf : BitVec 9) (height : BitVec 6) (index : BitVec 17)
    (left right : Bytes 16)
    (hz : s.getMem 16775960#64 = layer.setWidth 64)
    (ht : s.getMem 16775968#64 = tree.setWidth 64)
    (hy : ((s.getMem 16775976#64).setWidth 32).setWidth 64 = kind.setWidth 64)
    (hl : (s.getMem 16775976#64 >>> 32) = leaf.setWidth 64)
    (hh : s.getReg .x23 = height.setWidth 64)
    (hi : s.getMem 16775952#64 = index.setWidth 64)
    (hp : pairBytes s = right ++ left) :
    pairQuery s = ShrincsRawOracle.request (.publicHash (.thash ShrincsMachine.publicSeed
      (ShrincsRawOracle.addressBytes (address layer tree kind leaf height index))
      [ShrincsBytes.unpack left, ShrincsBytes.unpack right])) := by
  rw [ShrincsBoundedAddress.pair_request]
  unfold pairQuery
  rw [hp, packed_address s layer tree kind leaf height index hz ht hy hl hh hi]

structure Parameters (s : MachineState) (layer : BitVec 3) (tree : BitVec 36)
    (kind : BitVec 3) (leaf : BitVec 9) : Prop where
  layerField : s.getMem 16775960#64 = layer.setWidth 64
  treeField : s.getMem 16775968#64 = tree.setWidth 64
  typeField : ((s.getMem 16775976#64).setWidth 32).setWidth 64 = kind.setWidth 64
  leafField : (s.getMem 16775976#64 >>> 32) = leaf.setWidth 64

theorem parameters_next (s : MachineState) (answer : BitVec 256) (layer : BitVec 3)
    (tree : BitVec 36) (kind : BitVec 3) (leaf : BitVec 9)
    (h : Parameters s layer tree kind leaf) :
    Parameters (afterIteration s answer) layer tree kind leaf := by
  have h1 := ShrincsSignAuthSaved.iteration_saved s answer ⟨1, by decide⟩
  have h2 := ShrincsSignAuthSaved.iteration_saved s answer ⟨2, by decide⟩
  have h3 := ShrincsSignAuthSaved.iteration_saved s answer ⟨3, by decide⟩
  have h4 := ShrincsSignAuthSaved.iteration_saved s answer ⟨4, by decide⟩
  change (afterIteration s answer).getMem 16775960#64 = s.getMem 16775960#64 at h1
  change (afterIteration s answer).getMem 16775968#64 = s.getMem 16775968#64 at h2
  change (afterIteration s answer).getMem 16775976#64 = s.getMem 16775976#64 at h3
  replace h3 := congrArg (fun w : BitVec 64 => (w.setWidth 32).setWidth 64) h3
  change (afterIteration s answer).getMem 16775976#64 = s.getMem 16775976#64 at h4
  replace h4 := congrArg (fun w : BitVec 64 => w >>> 32) h4
  exact ⟨h1.trans h.layerField, h2.trans h.treeField, h3.trans h.typeField, h4.trans h.leafField⟩

theorem selected_height (s : MachineState) : (selected s).getReg .x23 = s.getReg .x23 := by
  unfold selected
  split <;> rfl

theorem selected_parent (s : MachineState) :
    (selected s).getMem 16775952#64 = ((s.getReg .x14).setWidth 32 >>> 1).signExtend 64 := by
  by_cases hb : s.getReg .x14 &&& 1 = 0
  · rw [selected, if_pos hb]
    exact Result.toState_getMem_of_read ShrincsSignAuthPayload.evenPayload.res s
      (show readMem {} ⟨none, 16775952⟩ ShrincsSignAuthPayload.evenPayload.res.st.mem =
        some (ShrincsSignAuthLoad.parentExpr.res, []) from rfl) (by simp [Oblig.all])
  · rw [selected, if_neg hb]
    exact Result.toState_getMem_of_read ShrincsSignAuthPayload.oddPayload.res s
      (show readMem {} ⟨none, 16775952⟩ ShrincsSignAuthPayload.oddPayload.res.st.mem =
        some (ShrincsSignAuthLoad.parentExpr.res, []) from rfl) (by simp [Oblig.all])

def siblingNode (s : MachineState) : Bytes 16 :=
  s.getMem (siblingAddress s + 8) ++ s.getMem (siblingAddress s)

def children (s : MachineState) : List ShrincsSha2.Node :=
  if s.getReg .x14 &&& 1 = 0 then [ShrincsBytes.unpack (currentNode s), ShrincsBytes.unpack (siblingNode s)]
  else [ShrincsBytes.unpack (siblingNode s), ShrincsBytes.unpack (currentNode s)]

theorem selected_query (s : MachineState) (layer : BitVec 3) (tree : BitVec 36)
    (kind : BitVec 3) (leaf : BitVec 9) (height : BitVec 6) (index : BitVec 17)
    (left right : Bytes 16) (h : Parameters s layer tree kind leaf)
    (hh : s.getReg .x23 = height.setWidth 64)
    (hi : ((s.getReg .x14).setWidth 32 >>> 1).signExtend 64 = index.setWidth 64)
    (hp : pairBytes (selected s) = right ++ left) :
    pairQuery (selected s) = ShrincsRawOracle.request (.publicHash (.thash ShrincsMachine.publicSeed
      (ShrincsRawOracle.addressBytes (address layer tree kind leaf height index))
      [ShrincsBytes.unpack left, ShrincsBytes.unpack right])) := by
  have h1 := ShrincsSignAuthSaved.selected_saved s ⟨1, by decide⟩
  have h2 := ShrincsSignAuthSaved.selected_saved s ⟨2, by decide⟩
  have h3 := ShrincsSignAuthSaved.selected_saved s ⟨3, by decide⟩
  have h4 := ShrincsSignAuthSaved.selected_saved s ⟨4, by decide⟩
  change (selected s).getMem 16775960#64 = s.getMem 16775960#64 at h1
  change (selected s).getMem 16775968#64 = s.getMem 16775968#64 at h2
  change (selected s).getMem 16775976#64 = s.getMem 16775976#64 at h3
  replace h3 := congrArg (fun w : BitVec 64 => (w.setWidth 32).setWidth 64) h3
  change (selected s).getMem 16775976#64 = s.getMem 16775976#64 at h4
  replace h4 := congrArg (fun w : BitVec 64 => w >>> 32) h4
  exact typed_query (selected s) layer tree kind leaf height index left right
    (h1.trans h.layerField) (h2.trans h.treeField) (h3.trans h.typeField) (h4.trans h.leafField)
    ((selected_height s).trans hh)
    ((selected_parent s).trans hi) hp

def typedRequest (s : MachineState) (layer : BitVec 3) (tree : BitVec 36)
    (kind : BitVec 3) (leaf : BitVec 9) (height : BitVec 6)
    (index : BitVec 17) : ShrincsRawOracle.TypedRequest :=
  .publicHash (.thash ShrincsMachine.publicSeed
    (ShrincsRawOracle.addressBytes (address layer tree kind leaf height index))
    (children s))

theorem query_eq (s : MachineState) (layer : BitVec 3) (tree : BitVec 36)
    (kind : BitVec 3) (leaf : BitVec 9) (height : BitVec 6) (index : BitVec 17)
    (h : Parameters s layer tree kind leaf)
    (hh : s.getReg .x23 = height.setWidth 64)
    (hi : s.getReg .x14 = index.setWidth 64) :
    pairQuery (selected s) =
      ShrincsRawOracle.request (typedRequest s layer tree kind leaf height (index >>> 1)) := by
  have hp := selected_bytes s
  have hi' : ((s.getReg .x14).setWidth 32 >>> 1).signExtend 64 =
      (index >>> 1).setWidth 64 := by rw [hi, ShrincsForsAuthStep.parent_word]
  by_cases hb : s.getReg .x14 &&& 1 = 0
  · simp only [hb, if_true] at hp
    simpa only [typedRequest, children, hb, if_true] using
      selected_query s layer tree kind leaf height (index >>> 1) (currentNode s) (siblingNode s)
        h hh hi' hp
  · simp only [hb, if_false] at hp
    simpa only [typedRequest, children, hb, if_false] using
      selected_query s layer tree kind leaf height (index >>> 1) (siblingNode s) (currentNode s)
        h hh hi' hp

theorem packed_address19 (s : MachineState) (layer : BitVec 3) (tree : BitVec 36)
    (kind : BitVec 3) (leaf : BitVec 9) (height : BitVec 6) (index : BitVec 19)
    (hz : s.getMem 16775856#64 = layer.setWidth 64)
    (ht : s.getMem 16775864#64 = tree.setWidth 64)
    (hy : s.getMem 16775872#64 = kind.setWidth 64)
    (hl : s.getMem 16775880#64 = leaf.setWidth 64)
    (hh : s.getReg .x23 = height.setWidth 64)
    (hi : s.getMem 16775952#64 = index.setWidth 64) :
    packedAddress s = addressBits19 layer tree kind leaf height index := by
  unfold packedAddress word32
  rw [hz, ht, hy, hl, hh, hi]
  unfold addressBits19
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
  interval_cases j <;>
    simp [BitVec.getElem_signExtend, Bool.or_comm, Bool.or_left_comm, Bool.or_assoc]

theorem typed_query19 (s : MachineState) (layer : BitVec 3) (tree : BitVec 36)
    (kind : BitVec 3) (leaf : BitVec 9) (height : BitVec 6) (index : BitVec 19)
    (left right : Bytes 16)
    (hz : s.getMem 16775856#64 = layer.setWidth 64)
    (ht : s.getMem 16775864#64 = tree.setWidth 64)
    (hy : s.getMem 16775872#64 = kind.setWidth 64)
    (hl : s.getMem 16775880#64 = leaf.setWidth 64)
    (hh : s.getReg .x23 = height.setWidth 64)
    (hi : s.getMem 16775952#64 = index.setWidth 64)
    (hp : pairBytes s = right ++ left) :
    pairQuery s = ShrincsRawOracle.request (.publicHash (.thash ShrincsMachine.publicSeed
      (ShrincsRawOracle.addressBytes (address19 layer tree kind leaf height index))
      [ShrincsBytes.unpack left, ShrincsBytes.unpack right])) := by
  rw [ShrincsBoundedAddress.pair_request19]
  unfold pairQuery
  rw [hp, packed_address19 s layer tree kind leaf height index hz ht hy hl hh hi]

theorem selected_query19 (s : MachineState) (layer : BitVec 3) (tree : BitVec 36)
    (kind : BitVec 3) (leaf : BitVec 9) (height : BitVec 6) (index : BitVec 19)
    (left right : Bytes 16) (h : Parameters s layer tree kind leaf)
    (hh : s.getReg .x23 = height.setWidth 64)
    (hi : ((s.getReg .x14).setWidth 32 >>> 1).signExtend 64 = index.setWidth 64)
    (hp : pairBytes (selected s) = right ++ left) :
    pairQuery (selected s) = ShrincsRawOracle.request (.publicHash (.thash ShrincsMachine.publicSeed
      (ShrincsRawOracle.addressBytes (address19 layer tree kind leaf height index))
      [ShrincsBytes.unpack left, ShrincsBytes.unpack right])) := by
  have h1 := ShrincsSignAuthSaved.selected_saved s ⟨1, by decide⟩
  have h2 := ShrincsSignAuthSaved.selected_saved s ⟨2, by decide⟩
  have h3 := ShrincsSignAuthSaved.selected_saved s ⟨3, by decide⟩
  have h4 := ShrincsSignAuthSaved.selected_saved s ⟨4, by decide⟩
  change (selected s).getMem 16775856#64 = s.getMem 16775856#64 at h1
  change (selected s).getMem 16775864#64 = s.getMem 16775864#64 at h2
  change (selected s).getMem 16775872#64 = s.getMem 16775872#64 at h3
  change (selected s).getMem 16775880#64 = s.getMem 16775880#64 at h4
  exact typed_query19 (selected s) layer tree kind leaf height index left right
    (h1.trans h.layerField) (h2.trans h.treeField) (h3.trans h.typeField) (h4.trans h.leafField)
    ((selected_height s).trans hh)
    ((selected_parent s).trans hi) hp

def typedRequest19 (s : MachineState) (layer : BitVec 3) (tree : BitVec 36)
    (kind : BitVec 3) (leaf : BitVec 9) (height : BitVec 6)
    (index : BitVec 19) : ShrincsRawOracle.TypedRequest :=
  .publicHash (.thash ShrincsMachine.publicSeed
    (ShrincsRawOracle.addressBytes (address19 layer tree kind leaf height index))
    (children s))

theorem query_eq19 (s : MachineState) (layer : BitVec 3) (tree : BitVec 36)
    (kind : BitVec 3) (leaf : BitVec 9) (height : BitVec 6) (index : BitVec 19)
    (h : Parameters s layer tree kind leaf)
    (hh : s.getReg .x23 = height.setWidth 64)
    (hi : s.getReg .x14 = index.setWidth 64) :
    pairQuery (selected s) =
      ShrincsRawOracle.request (typedRequest19 s layer tree kind leaf height (index >>> 1)) := by
  have hp := selected_bytes s
  have hi' : ((s.getReg .x14).setWidth 32 >>> 1).signExtend 64 =
      (index >>> 1).setWidth 64 := by rw [hi, ShrincsForsAuthStep.parent_word19]
  by_cases hb : s.getReg .x14 &&& 1 = 0
  · simp only [hb, if_true] at hp
    simpa only [typedRequest19, children, hb, if_true] using
      selected_query19 s layer tree kind leaf height (index >>> 1) (currentNode s) (siblingNode s)
        h hh hi' hp
  · simp only [hb, if_false] at hp
    simpa only [typedRequest19, children, hb, if_false] using
      selected_query19 s layer tree kind leaf height (index >>> 1) (siblingNode s) (currentNode s)
        h hh hi' hp

end ShrincsGolfCandidate.ShrincsSignAuthBoundedContext
#print axioms ShrincsGolfCandidate.ShrincsSignAuthBoundedContext.query_eq
