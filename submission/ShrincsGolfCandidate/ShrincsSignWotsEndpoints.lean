import ShrincsGolfCandidate.ShrincsSignChainResult
import ShrincsGolfCandidate.ShrincsSignEndpointMemory
import ShrincsGolfCandidate.ShrincsSignInputLeaves

/-! Every stored WOTS endpoint in signing equals the functional public-key endpoint. -/
namespace ShrincsGolfCandidate.ShrincsSignWotsEndpoints
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignSecretHelper (stack)
open ShrincsSignChainResult (seed)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def node (depth : Fin 10) (s : MachineState) (i : Fin 35) : Bytes 16 :=
  s.getMem (BitVec.ofNat 64 (stack depth+40+16*i.val)) ++
    s.getMem (BitVec.ofNat 64 (stack depth+32+16*i.val))

def expected (hash : Hash) (sk : ShrincsSha2.Node) (layer : BitVec 3) (tree : BitVec 36)
    (leaf : BitVec 9) (i : Fin 35) : ShrincsSha2.Node :=
  SLHDSA.chain (ShrincsWotsSecurity.rawPrimitives hash) ShrincsMachine.publicSeed
    (ShrincsBoundedAddress.address layer tree 0 leaf (BitVec.ofNat 6 i.val) 0)
    ((ShrincsWotsSecurity.rawPrimitives hash).PRF ShrincsMachine.publicSeed sk
      (ShrincsBoundedAddress.address layer tree 5 leaf (BitVec.ofNat 6 i.val) 0)) 0 15

theorem stored_node (depth : Fin 10) (s : MachineState) (i : Fin 35)
    (hptr : s.getReg .x12 = BitVec.ofNat 64 (ShrincsSignEndpoint.address depth i)) :
    node depth (ShrincsSignEndpoint.storeEndpoint.res.toState s) i = s.getReg .x11 ++ s.getReg .x10 := by
  have hl := ShrincsSignEndpointValues.stored_low s
  have hh := ShrincsSignEndpointValues.stored_high s
  change (ShrincsSignEndpoint.storeEndpoint.res.toState s).getMem (s.getReg .x12+8#64) = s.getReg .x11 at hh
  rw [hptr] at hl hh
  have ha : BitVec.ofNat 64 (ShrincsSignEndpoint.address depth i)+8#64 =
      BitVec.ofNat 64 (stack depth+40+16*i.val) := by
    rw [← BitVec.ofNat_add]
    congr 1
    unfold ShrincsSignEndpoint.address ShrincsSignChainHelper.stack stack
    omega
  rw [ha] at hh
  exact congrArg₂ (fun hi lo : Word => hi ++ lo) hh hl

theorem endpoint_node (depth : Fin 10) (s : MachineState) (i : Fin 35)
    (hi : s.getReg .x19 = BitVec.ofNat 64 i.val)
    (hb : s.getReg .x22 = BitVec.ofNat 64 (stack depth+32)) :
    node depth (ShrincsSignEndpoint.result s) i = ShrincsSignChainRefinement.node s :=
  stored_node depth (ShrincsSignEndpoint.pointer.res.toState s) i
    (ShrincsSignEndpoint.pointer_value s depth i hi hb)

theorem next_endpoint (hash : Hash) (depth : Fin 10) (s : MachineState) (i : Fin 35)
    (layer : BitVec 3) (tree : BitVec 36) (leaf : BitVec 9)
    (hs : ShrincsSignIteration.Invariant depth i.val s)
    (hlayer : s.getReg .x18 = layer.setWidth 64) (htree : s.getReg .x9 = tree.setWidth 64)
    (hleaf : s.getReg .x8 = leaf.setWidth 64) (hkind : s.getReg .x20 = 5) :
    ShrincsBytes.unpack (node depth (ShrincsSignIteration.result hash depth s) i) =
      expected hash (seed s) layer tree leaf i := by
  have hc : s.getReg .x19 = (BitVec.ofNat 6 i.val).setWidth 64 := by
    rw [hs.counter]
    fin_cases i <;> rfl
  have he := endpoint_node depth (ShrincsSignChainExecution.result hash depth s) i
    ((ShrincsSignIteration.chain_counter hash depth s).trans hs.counter)
    ((ShrincsSignIteration.chain_endpoints hash depth s).trans hs.endpoints)
  exact (congrArg ShrincsBytes.unpack he).trans (ShrincsSignChainResult.endpoint hash depth s
    layer tree leaf (BitVec.ofNat 6 i.val) hlayer htree hleaf hc hkind)

theorem next_previous (hash : Hash) (depth : Fin 10) (s : MachineState) (i j : Fin 35)
    (hs : ShrincsSignIteration.Invariant depth i.val s) (hji : j.val < i.val) :
    node depth (ShrincsSignIteration.result hash depth s) j = node depth s j := by
  have h (off : Nat) (hoff : off = stack depth+32+16*j.val ∨ off = stack depth+40+16*j.val) :
      (ShrincsSignIteration.result hash depth s).getMem (BitVec.ofNat 64 off) = s.getMem (BitVec.ofNat 64 off) := by
    have hb : stack depth ≤ 16775408 := Nat.sub_le _ _
    apply ShrincsSignEndpointMemory.iteration_prefix hash depth s i hs
    · simp only [BitVec.toNat_ofNat]
      have := j.isLt
      omega
    · simp only [BitVec.toNat_ofNat]
      have := j.isLt
      omega
  exact congrArg₂ (fun hi lo : Word => hi ++ lo) (h _ (Or.inr rfl)) (h _ (Or.inl rfl))

structure Values (hash : Hash) (depth : Fin 10) (sk : ShrincsSha2.Node)
    (layer : BitVec 3) (tree : BitVec 36) (leaf : BitVec 9) (n : Nat) (s : MachineState) : Prop where
  machine : ShrincsSignIteration.Invariant depth n s
  layerReg : s.getReg .x18 = layer.setWidth 64
  treeReg : s.getReg .x9 = tree.setWidth 64
  leafReg : s.getReg .x8 = leaf.setWidth 64
  kindReg : s.getReg .x20 = 5
  seedValue : seed s = sk
  nodes : ∀ i : Fin 35, i.val < n → ShrincsBytes.unpack (node depth s i) = expected hash sk layer tree leaf i

theorem next_values (hash : Hash) (depth : Fin 10) (sk : ShrincsSha2.Node)
    (layer : BitVec 3) (tree : BitVec 36) (leaf : BitVec 9)
    (s : MachineState) (i : Fin 35) (hs : Values hash depth sk layer tree leaf i.val s) :
    Values hash depth sk layer tree leaf (i.val+1) (ShrincsSignIteration.result hash depth s) := by
  refine ⟨ShrincsSignIteration.next_invariant hash depth s i hs.machine, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hp := ShrincsSignIteration.preserved hash depth s (⟨2, by decide⟩ : Fin 8) (by decide)
    change (ShrincsSignIteration.result hash depth s).getReg .x18 = s.getReg .x18 at hp
    exact hp.trans hs.layerReg
  · have hp := ShrincsSignIteration.preserved hash depth s (⟨1, by decide⟩ : Fin 8) (by decide)
    change (ShrincsSignIteration.result hash depth s).getReg .x9 = s.getReg .x9 at hp
    exact hp.trans hs.treeReg
  · have hp := ShrincsSignIteration.preserved hash depth s (⟨0, by decide⟩ : Fin 8) (by decide)
    change (ShrincsSignIteration.result hash depth s).getReg .x8 = s.getReg .x8 at hp
    exact hp.trans hs.leafReg
  · have hp := ShrincsSignIteration.preserved hash depth s (⟨4, by decide⟩ : Fin 8) (by decide)
    change (ShrincsSignIteration.result hash depth s).getReg .x20 = s.getReg .x20 at hp
    exact hp.trans hs.kindReg
  · have h0 := ShrincsSignInputLeaves.iteration hash depth s i hs.machine 128#64 (by decide)
    have h1 := ShrincsSignInputLeaves.iteration hash depth s i hs.machine 136#64 (by decide)
    exact (congrArg ShrincsBytes.unpack (congrArg₂ (fun hi lo : Word => hi ++ lo) h1 h0)).trans hs.seedValue
  · intro j hj
    by_cases he : j.val = i.val
    · have hj' : j = i := Fin.ext he
      subst j
      rw [next_endpoint hash depth s i layer tree leaf hs.machine hs.layerReg hs.treeReg hs.leafReg hs.kindReg,
        hs.seedValue]
    · rw [next_previous hash depth s i j hs.machine (by omega)]
      exact hs.nodes j (by omega)

theorem loop_values (hash : Hash) (depth : Fin 10) (sk : ShrincsSha2.Node)
    (layer : BitVec 3) (tree : BitVec 36) (leaf : BitVec 9)
    (n i : Nat) (s : MachineState) (hn : i+n ≤ 35) (hs : Values hash depth sk layer tree leaf i s) :
    Values hash depth sk layer tree leaf (i+n) (ShrincsSignOuterLoop.run hash depth n i s) := by
  induction n generalizing i s with
  | zero => simpa only [ShrincsSignOuterLoop.run, Nat.add_zero] using hs
  | succ n ih =>
    have hi : i < 35 := by omega
    rw [ShrincsSignOuterLoop.run, if_pos hi]
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      ih (i+1) _ (by omega) (next_values hash depth sk layer tree leaf s ⟨i, hi⟩ hs)

theorem initial_values (hash : Hash) (depth : Fin 10) (s : MachineState)
    (layer : BitVec 3) (tree : BitVec 36) (leaf : BitVec 9)
    (hlayer : s.getReg .x10 = layer.setWidth 64) (htree : s.getReg .x11 = tree.setWidth 64)
    (hleaf : s.getReg .x13 = leaf.setWidth 64) :
    Values hash depth (seed s) layer tree leaf 0 ((ShrincsSignLeafEntry.setup depth).toState s) := by
  have h := ShrincsSignLeafEntry.initialized s depth
  refine ⟨ShrincsSignLeafChains.initialized s depth, h.1.trans hlayer, h.2.1.trans htree,
    h.2.2.1.trans hleaf, h.2.2.2.2.1, ?_, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  have h0 := ShrincsSignInputFrames.leaf_setup depth s 128#64 (by decide)
  have h1 := ShrincsSignInputFrames.leaf_setup depth s 136#64 (by decide)
  exact congrArg ShrincsBytes.unpack (congrArg₂ (fun hi lo : Word => hi ++ lo) h1 h0)

theorem all_endpoints (hash : Hash) (depth : Fin 10) (s : MachineState)
    (layer : BitVec 3) (tree : BitVec 36) (leaf : BitVec 9)
    (hlayer : s.getReg .x10 = layer.setWidth 64) (htree : s.getReg .x11 = tree.setWidth 64)
    (hleaf : s.getReg .x13 = leaf.setWidth 64) (i : Fin 35) :
    ShrincsBytes.unpack (node depth (ShrincsSignLeafChains.result hash depth s) i) =
      expected hash (seed s) layer tree leaf i :=
  (loop_values hash depth (seed s) layer tree leaf 35 0 _ (by decide)
    (initial_values hash depth s layer tree leaf hlayer htree hleaf)).nodes i i.isLt

private theorem get_ofFn {α : Type} {n : Nat} (f : Fin n → α) (i : Fin n) :
    (Vector.ofFn f).get i = f i := by
  change (Vector.ofFn f)[i.val] = _
  exact Vector.getElem_ofFn i.isLt

theorem expected_reference (hash : Hash) (sk : ShrincsSha2.Node)
    (layer : BitVec 3) (tree : BitVec 36) (leaf : BitVec 9) (i : Fin 35) :
    expected hash sk layer tree leaf i =
      (SLHDSA.wotsPkGenTops (ShrincsWotsSecurity.rawPrimitives hash) sk ShrincsMachine.publicSeed
        (ShrincsBoundedAddress.address layer tree 0 leaf 0 0)).get i := by
  rw [SLHDSA.wotsPkGenTops_eq_ofFn, get_ofFn]
  have hm : i.val % 64 = i.val := Nat.mod_eq_of_lt (by have := i.isLt; omega)
  have ha : SLHDSA.wotsChainAdrs (ShrincsBoundedAddress.address layer tree 0 leaf 0 0) i.val =
      ShrincsBoundedAddress.address layer tree 0 leaf (BitVec.ofNat 6 i.val) 0 := by
    simp [SLHDSA.wotsChainAdrs, SLHDSA.Adrs.setTypeAndClear, SLHDSA.Adrs.setKeyPairAddress,
      SLHDSA.Adrs.getKeyPairAddress, SLHDSA.Adrs.setChainAddress, ShrincsBoundedAddress.address, SLHDSA.AddrType.toCode, hm]
  have hb : SLHDSA.wotsSkAdrs (ShrincsBoundedAddress.address layer tree 0 leaf 0 0) i.val =
      ShrincsBoundedAddress.address layer tree 5 leaf (BitVec.ofNat 6 i.val) 0 := by
    simp [SLHDSA.wotsSkAdrs, SLHDSA.Adrs.setTypeAndClear, SLHDSA.Adrs.setKeyPairAddress,
      SLHDSA.Adrs.getKeyPairAddress, SLHDSA.Adrs.setChainAddress, ShrincsBoundedAddress.address, SLHDSA.AddrType.toCode, hm]
  rw [ha, hb]
  rfl

theorem reference_endpoints (hash : Hash) (depth : Fin 10) (s : MachineState)
    (layer : BitVec 3) (tree : BitVec 36) (leaf : BitVec 9)
    (hlayer : s.getReg .x10 = layer.setWidth 64) (htree : s.getReg .x11 = tree.setWidth 64)
    (hleaf : s.getReg .x13 = leaf.setWidth 64) (i : Fin 35) :
    ShrincsBytes.unpack (node depth (ShrincsSignLeafChains.result hash depth s) i) =
      (SLHDSA.wotsPkGenTops (ShrincsWotsSecurity.rawPrimitives hash) (seed s) ShrincsMachine.publicSeed
        (ShrincsBoundedAddress.address layer tree 0 leaf 0 0)).get i :=
  (all_endpoints hash depth s layer tree leaf hlayer htree hleaf i).trans
    (expected_reference hash (seed s) layer tree leaf i)

end ShrincsGolfCandidate.ShrincsSignWotsEndpoints
#print axioms ShrincsGolfCandidate.ShrincsSignWotsEndpoints.reference_endpoints
