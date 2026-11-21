import ShrincsGolfCandidate.ShrincsSignWotsEndpoints
import ShrincsGolfCandidate.ShrincsSignCompressQuery
import ShrincsGolfCandidate.ShrincsKeygenCompressPayload

/-! The signing compression payload consists of the35 reference WOTS endpoints in order. -/
namespace ShrincsGolfCandidate.ShrincsSignCompressPayload
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignSecretHelper (stack)
open ShrincsSignWotsEndpoints (node)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def payload (depth : Fin 10) (s : MachineState) : Bytes 560 :=
  ShrincsKeygenCompressFrame.payload (ShrincsRvRelocate.view (ShrincsSignCompressQuery.relocate depth) s)

theorem viewed_node (depth : Fin 10) (s : MachineState) (i : Fin 35) :
    ShrincsKeygenWotsEndpoints.node (ShrincsRvRelocate.view (ShrincsSignCompressQuery.relocate depth) s) i =
      node depth s i := by
  have h0 : ShrincsSignCompressQuery.relocate depth (BitVec.ofNat 64 (16770040+16*i.val)) =
      BitVec.ofNat 64 (stack depth+32+16*i.val) := by fin_cases depth <;> fin_cases i <;> rfl
  have h1 : ShrincsSignCompressQuery.relocate depth (BitVec.ofNat 64 (16770048+16*i.val)) =
      BitVec.ofNat 64 (stack depth+40+16*i.val) := by fin_cases depth <;> fin_cases i <;> rfl
  simp only [ShrincsKeygenWotsEndpoints.node, node, ShrincsRvRelocate.view_mem, h0, h1]

theorem payload_nodes (depth : Fin 10) (s : MachineState) :
    (List.ofFn fun i : Fin 35 => ShrincsBytes.unpack (node depth s i)).flatMap Vector.toList =
      (ShrincsBytes.unpack (payload depth s)).toList := by
  have hn := congrArg (fun f : Fin 35 → ShrincsSha2.Node => (List.ofFn f).flatMap Vector.toList)
    (funext fun i => congrArg ShrincsBytes.unpack (viewed_node depth s i))
  exact hn.symm.trans (ShrincsKeygenCompressPayload.payload_nodes
    (ShrincsRvRelocate.view (ShrincsSignCompressQuery.relocate depth) s))

theorem call_node (depth : Fin 10) (s : MachineState) (i : Fin 35) :
    node depth ((ShrincsSignLeafExecution.callCompress depth).toState s) i = node depth s i := by
  have h (off : Nat) (hoff : off = stack depth+32+16*i.val ∨ off = stack depth+40+16*i.val) :
      ((ShrincsSignLeafExecution.callCompress depth).toState s).getMem (BitVec.ofNat 64 off) =
        s.getMem (BitVec.ofNat 64 off) := by
    apply ShrincsSignEndpointFrames.compress_call
    have hb : stack depth ≤ 16775408 := Nat.sub_le _ _
    have hi := i.isLt
    simp only [ShrincsSignEndpointFrames.Region, BitVec.toNat_ofNat]
    omega
  exact congrArg₂ (fun hi lo : Word => hi ++ lo) (h _ (Or.inr rfl)) (h _ (Or.inl rfl))

theorem call_payload (depth : Fin 10) (s : MachineState) :
    payload depth ((ShrincsSignLeafExecution.callCompress depth).toState s) = payload depth s := by
  have hn := congrArg (fun f : Fin 35 → ShrincsSha2.Node => (List.ofFn f).flatMap Vector.toList)
    (funext fun i => congrArg ShrincsBytes.unpack (call_node depth s i))
  have h := (payload_nodes depth ((ShrincsSignLeafExecution.callCompress depth).toState s)).symm.trans
    (hn.trans (payload_nodes depth s))
  have hp := congrArg ShrincsBytes.pack (Vector.toList_inj.mp h)
  simpa only [ShrincsBytes.pack_unpack] using hp

private theorem ofFn_get {α : Type} {n : Nat} (v : Vector α n) :
    List.ofFn (fun i : Fin n => v.get i) = v.toList := by
  have h : Vector.ofFn (fun i : Fin n => v.get i) = v := Vector.ofFn_getElem
  exact Vector.toList_ofFn.symm.trans (congrArg Vector.toList h)

theorem reference_nodes (hash : Hash) (depth : Fin 10) (s : MachineState)
    (layer : BitVec 3) (tree : BitVec 36) (leaf : BitVec 9)
    (hlayer : s.getReg .x10 = layer.setWidth 64) (htree : s.getReg .x11 = tree.setWidth 64)
    (hleaf : s.getReg .x13 = leaf.setWidth 64) :
    (List.ofFn fun i : Fin 35 => ShrincsBytes.unpack (node depth (ShrincsSignLeafChains.result hash depth s) i)) =
      (SLHDSA.wotsPkGenTops (ShrincsWotsSecurity.rawPrimitives hash) (ShrincsSignChainResult.seed s)
        ShrincsMachine.publicSeed (ShrincsBoundedAddress.address layer tree 0 leaf 0 0)).toList :=
  (congrArg List.ofFn (funext (ShrincsSignWotsEndpoints.reference_endpoints hash depth s layer tree leaf
    hlayer htree hleaf))).trans (ofFn_get _)

theorem reference_payload (hash : Hash) (depth : Fin 10) (s : MachineState)
    (layer : BitVec 3) (tree : BitVec 36) (leaf : BitVec 9)
    (hlayer : s.getReg .x10 = layer.setWidth 64) (htree : s.getReg .x11 = tree.setWidth 64)
    (hleaf : s.getReg .x13 = leaf.setWidth 64) :
    (SLHDSA.wotsPkGenTops (ShrincsWotsSecurity.rawPrimitives hash) (ShrincsSignChainResult.seed s)
      ShrincsMachine.publicSeed (ShrincsBoundedAddress.address layer tree 0 leaf 0 0)).toList.flatMap Vector.toList =
        (ShrincsBytes.unpack (payload depth (ShrincsSignLeafChains.result hash depth s))).toList :=
  (congrArg (fun ns : List ShrincsSha2.Node => ns.flatMap Vector.toList)
    (reference_nodes hash depth s layer tree leaf hlayer htree hleaf)).symm.trans (payload_nodes depth _)

end ShrincsGolfCandidate.ShrincsSignCompressPayload
#print axioms ShrincsGolfCandidate.ShrincsSignCompressPayload.reference_payload
#print axioms ShrincsGolfCandidate.ShrincsSignCompressPayload.call_payload
