import ShrincsGolfCandidate.ShrincsWotsLoadRefinement
import ShrincsGolfCandidate.ShrincsWotsEndpointMemory
import ShrincsGolfCandidate.ShrincsLayerRegisters
import ShrincsGolfCandidate.ShrincsWotsDigitRefinement

/-! Every endpoint stored by the verifier's WOTS loop is the corresponding
reference chain recovery from the original signature node and digit. -/
namespace ShrincsGolfCandidate.ShrincsWotsRecoveredEndpoints
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsWotsOuterInvariant (Invariant)
open ShrincsWotsLoadRefinement (signatureNode)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def node (s : MachineState) (i : Fin 35) : Bytes 16 :=
  s.getMem (BitVec.ofNat 64 (16776432+16*i.val)) ++
    s.getMem (BitVec.ofNat 64 (16776424+16*i.val))

def digitValue (s : MachineState) (i : Fin 35) : Nat :=
  (s.getByte (BitVec.ofNat 64 (16776344+i.val))).toNat

def expected (hash : Hash) (source : MachineState) (layer : BitVec 3)
    (tree : BitVec 36) (leaf : BitVec 9) (i : Fin 35) : ShrincsSha2.Node :=
  SLHDSA.chain (ShrincsWotsSecurity.rawPrimitives hash) ShrincsMachine.publicSeed
    (ShrincsBoundedAddress.address layer tree 0 leaf (BitVec.ofNat 6 i.val) 0)
    (ShrincsBytes.unpack (signatureNode source i)) (digitValue source i)
    (15-digitValue source i)

private theorem stored_node (s : MachineState) (i : Fin 35) :
    node ((ShrincsWotsEndpoint.result i).toState s) i =
      ShrincsWotsChainRefinement.node s :=
  congrArg₂ BitVec.append (ShrincsWotsEndpoint.stored_high s i)
    (ShrincsWotsEndpoint.stored_low s i)

theorem next_endpoint (hash : Hash) (s : MachineState) (i : Fin 35)
    (hd : digitValue s i ≤ 15) (layer : BitVec 3) (tree : BitVec 36) (leaf : BitVec 9)
    (hl : s.getReg .x18 = layer.setWidth 64) (ht : s.getReg .x8 = tree.setWidth 64)
    (hk : s.getReg .x9 = leaf.setWidth 64) :
    ShrincsBytes.unpack (node (ShrincsWotsIteration.next hash s i hd) i) =
      expected hash s layer tree leaf i :=
  (congrArg ShrincsBytes.unpack (stored_node (ShrincsWotsIteration.trace hash s i hd).state i)).trans
    (ShrincsWotsLoadRefinement.recovered_node hash s i hd layer tree leaf hl ht hk)

theorem next_previous (hash : Hash) (s : MachineState) (i j : Fin 35)
    (hd : digitValue s i ≤ 15) (hji : j.val < i.val) :
    node (ShrincsWotsIteration.next hash s i hd) j = node s j := by
  have h (off : Nat) (hoff : off = 16776424+16*j.val ∨ off = 16776432+16*j.val) :
      (ShrincsWotsIteration.next hash s i hd).getMem (BitVec.ofNat 64 off) =
        s.getMem (BitVec.ofNat 64 off) := by
    apply ShrincsWotsEndpointMemory.iteration_prefix hash s i hd
    · simp only [BitVec.toNat_ofNat]
      have := j.isLt
      omega
    · simp only [BitVec.toNat_ofNat]
      have := j.isLt
      omega
  exact congrArg₂ BitVec.append (h _ (Or.inr rfl)) (h _ (Or.inl rfl))

theorem chain_position (hash : Hash) (n i : Nat) (s : MachineState) (r : Reg)
    (hr : r = .x8 ∨ r = .x9) :
    (ShrincsWotsChainLoop.run hash n i s).state.getReg r = s.getReg r := by
  induction n generalizing i s with
  | zero => rfl
  | succ n ih =>
    by_cases hi : i < 15
    · simp only [ShrincsWotsChainLoop.run, dif_pos hi]
      apply (ih (i+1) _).trans
      rcases hr with rfl | rfl
      · exact ShrincsWotsChainState.next_tree s ⟨i, hi⟩ _
      · exact ShrincsWotsChainState.next_leaf s ⟨i, hi⟩ _
    · simp only [ShrincsWotsChainLoop.run, dif_neg hi]

theorem next_position (hash : Hash) (s : MachineState) (i : Fin 35)
    (hd : digitValue s i ≤ 15) (r : Reg) (hr : r = .x8 ∨ r = .x9) :
    (ShrincsWotsIteration.next hash s i hd).getReg r = s.getReg r := by
  have he (t : MachineState) :
      ((ShrincsWotsEndpoint.result i).toState t).getReg r = t.getReg r := by
    rcases hr with rfl | rfl <;> fin_cases i <;> rfl
  have hb (t : MachineState) (d : Fin 16) :
      (ShrincsWotsChainExecution.branchState t d).getReg r = t.getReg r := by
    rcases hr with rfl | rfl <;> fin_cases d <;> rfl
  have hl : (ShrincsWotsLoadedChain.loaded s i).getReg r = s.getReg r := by
    rcases hr with rfl | rfl <;> fin_cases i <;> rfl
  rw [ShrincsWotsIteration.next, he, ShrincsWotsIteration.trace,
    ShrincsWotsChainExecution.body, chain_position hash _ _ _ r hr, hb, hl]

theorem next_signature (hash : Hash) (s : MachineState) (i j : Fin 35)
    (hd : digitValue s i ≤ 15) (hb : (s.getReg .x27).toNat+560 ≤ 6000) :
    signatureNode (ShrincsWotsIteration.next hash s i hd) j = signatureNode s j := by
  have hm (off : Nat) (hoff : off < 560) :
      (ShrincsWotsIteration.next hash s i hd).getMem
          (s.getReg .x27 + BitVec.ofNat 64 off) =
        s.getMem (s.getReg .x27 + BitVec.ofNat 64 off) := by
    apply ShrincsWotsInputMemory.iteration_input hash s i hd
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  unfold signatureNode
  rw [ShrincsWotsSignaturePointer.iteration_pointer]
  exact congrArg₂ BitVec.append (hm _ (by have := j.isLt; omega))
    (hm _ (by have := j.isLt; omega))

theorem next_digit (hash : Hash) (s : MachineState) (i j : Fin 35)
    (hd : digitValue s i ≤ 15) :
    digitValue (ShrincsWotsIteration.next hash s i hd) j = digitValue s j :=
  congrArg BitVec.toNat (ShrincsWotsDigitMemory.bytes_preserved s _
    (ShrincsWotsDigitMemory.iteration_preserved hash s i hd) j)

structure Values (hash : Hash) (source : MachineState) (layer : BitVec 3)
    (tree : BitVec 36) (leaf : BitVec 9) (n : Nat) (s : MachineState) : Prop where
  machine : Invariant n s
  layerReg : s.getReg .x18 = layer.setWidth 64
  treeReg : s.getReg .x8 = tree.setWidth 64
  leafReg : s.getReg .x9 = leaf.setWidth 64
  signatures : ∀ j, signatureNode s j = signatureNode source j
  digits : ∀ j, digitValue s j = digitValue source j
  nodes : ∀ j : Fin 35, j.val < n →
    ShrincsBytes.unpack (node s j) = expected hash source layer tree leaf j

theorem next_values (hash : Hash) (source : MachineState) (layer : BitVec 3)
    (tree : BitVec 36) (leaf : BitVec 9) (s : MachineState) (i : Fin 35)
    (hs : Values hash source layer tree leaf i.val s) :
    Values hash source layer tree leaf (i.val+1)
      (ShrincsWotsIteration.next hash s i (hs.machine.digits i)) := by
  refine ⟨ShrincsWotsOuterInvariant.next_invariant hash s i hs.machine,
    (ShrincsLayerRegisters.iteration_layer hash s i _).trans hs.layerReg,
    (next_position hash s i _ .x8 (Or.inl rfl)).trans hs.treeReg,
    (next_position hash s i _ .x9 (Or.inr rfl)).trans hs.leafReg,
    fun j => (next_signature hash s i j _ hs.machine.signatureBound).trans (hs.signatures j),
    fun j => (next_digit hash s i j _).trans (hs.digits j), ?_⟩
  intro j hj
  by_cases he : j.val = i.val
  · have hj' : j = i := Fin.ext he
    subst j
    rw [next_endpoint hash s i _ layer tree leaf hs.layerReg hs.treeReg hs.leafReg]
    unfold expected
    rw [hs.signatures, hs.digits]
  · rw [next_previous hash s i j _ (by omega)]
    exact hs.nodes j (by omega)

theorem loop_values (hash : Hash) (source : MachineState) (layer : BitVec 3)
    (tree : BitVec 36) (leaf : BitVec 9) (n i : Nat) (s : MachineState)
    (hn : i+n ≤ 35) (hs : Values hash source layer tree leaf i s) :
    Values hash source layer tree leaf (i+n)
      (ShrincsWotsOuterLoop.run hash n i s hs.machine).state := by
  induction n generalizing i s with
  | zero => simpa only [ShrincsWotsOuterLoop.run, Nat.add_zero] using hs
  | succ n ih =>
    have hi : i < 35 := by omega
    rw [ShrincsWotsOuterLoop.run, dif_pos hi]
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      ih (i+1) _ (by omega) (next_values hash source layer tree leaf s ⟨i, hi⟩ hs)

theorem all_endpoints (hash : Hash) (s : MachineState) (hs : Invariant 0 s)
    (layer : BitVec 3) (tree : BitVec 36) (leaf : BitVec 9)
    (hl : s.getReg .x18 = layer.setWidth 64) (ht : s.getReg .x8 = tree.setWidth 64)
    (hk : s.getReg .x9 = leaf.setWidth 64) (j : Fin 35) :
    ShrincsBytes.unpack (node (ShrincsWotsOuterLoop.run hash 35 0 s hs).state j) =
      expected hash s layer tree leaf j := by
  have initial : Values hash s layer tree leaf 0 s :=
    ⟨hs, hl, ht, hk, fun _ => rfl, fun _ => rfl, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  exact (loop_values hash s layer tree leaf 35 0 s (by decide) initial).nodes j j.isLt

def signature (s : MachineState) : Vector ShrincsSha2.Node 35 :=
  Vector.ofFn fun i => ShrincsBytes.unpack (signatureNode s i)

theorem expected_reference (hash : Hash) (s : MachineState) (layer : BitVec 3)
    (tree : BitVec 36) (leaf : BitVec 9) (message : ShrincsSha2.Node) (i : Fin 35)
    (hd : digitValue s i = SLHDSA.chainStepsCore ShrincsSha2.primitives.core message i.val) :
    expected hash s layer tree leaf i =
      (SLHDSA.wotsPkFromSigTops (ShrincsWotsSecurity.rawPrimitives hash) (signature s)
        message ShrincsMachine.publicSeed
        (ShrincsBoundedAddress.address layer tree 0 leaf 0 0)).get i := by
  rw [SLHDSA.wotsPkFromSigTops_eq_ofFn]
  simp only [Vector.get, Vector.toArray_ofFn, Array.getElem_ofFn, Fin.val_cast]
  have hm : i.val % 64 = i.val := Nat.mod_eq_of_lt (by have := i.isLt; omega)
  have ha : SLHDSA.wotsChainAdrs (ShrincsBoundedAddress.address layer tree 0 leaf 0 0) i.val =
      ShrincsBoundedAddress.address layer tree 0 leaf (BitVec.ofNat 6 i.val) 0 := by
    simp [SLHDSA.wotsChainAdrs, SLHDSA.Adrs.setTypeAndClear, SLHDSA.Adrs.setKeyPairAddress,
      SLHDSA.Adrs.getKeyPairAddress, SLHDSA.Adrs.setChainAddress,
      ShrincsBoundedAddress.address, SLHDSA.AddrType.toCode, hm]
  have hsteps : SLHDSA.chainStepsCore (ShrincsWotsSecurity.rawPrimitives hash).core message i.val =
      SLHDSA.chainStepsCore ShrincsSha2.primitives.core message i.val := by
    unfold SLHDSA.chainStepsCore SLHDSA.chainLengthsCore SLHDSA.wotsMsgDigitsCore
    rfl
  unfold expected
  have hv : ShrincsBytes.unpack (signatureNode s i) = (signature s)[i.val] := by
    simp only [signature, Vector.getElem_ofFn]
  have hc : digitValue s i = SLHDSA.chainStepsCore (ShrincsWotsSecurity.rawPrimitives hash).core message i.val :=
    hd.trans hsteps.symm
  have hn : 15-digitValue s i = ShrincsSha2.params.w-1-
      SLHDSA.chainStepsCore (ShrincsWotsSecurity.rawPrimitives hash).core message i.val := by
    rw [hc]
    rfl
  have hresult := congrArg₂ (fun (adrs : SLHDSA.Adrs) (args : ShrincsSha2.Node × Nat × Nat) =>
      SLHDSA.chain (ShrincsWotsSecurity.rawPrimitives hash) ShrincsMachine.publicSeed adrs
        args.1 args.2.1 args.2.2) ha.symm
    (congrArg₂ Prod.mk hv (congrArg₂ Prod.mk hc hn))
  exact hresult

/-- All thirty-five endpoints at every compiled hypertree layer equal the
reference WOTS recovery on the loaded signature and the incoming message. -/
theorem layer_endpoints (hash : Hash) (s : MachineState) (layer : Fin 5)
    (tree : BitVec 36) (leaf : BitVec 9)
    (ht : s.getReg .x8 = tree.setWidth 64) (hk : s.getReg .x9 = leaf.setWidth 64)
    (i : Fin 35) :
    ShrincsBytes.unpack (node (ShrincsLayerChains.trace hash s layer).state i) =
      (SLHDSA.wotsPkFromSigTops (ShrincsWotsSecurity.rawPrimitives hash)
        (signature (ShrincsLayerChains.prepared s layer))
        (ShrincsBytes.unpack (ShrincsWotsChecksumRefinement.message s))
        ShrincsMachine.publicSeed
        (ShrincsBoundedAddress.address (BitVec.ofNat 3 layer.val) tree 0 leaf 0 0)).get i := by
  have hl : (ShrincsLayerChains.prepared s layer).getReg .x18 =
      (BitVec.ofNat 3 layer.val).setWidth 64 := by
    rw [ShrincsLayerChains.prepared, (ShrincsLayerPrepare.parameters s layer).2.1]
    fin_cases layer <;> rfl
  have ht' : (ShrincsLayerChains.prepared s layer).getReg .x8 = tree.setWidth 64 := by
    fin_cases layer <;> exact ht
  have hk' : (ShrincsLayerChains.prepared s layer).getReg .x9 = leaf.setWidth 64 := by
    fin_cases layer <;> exact hk
  exact (all_endpoints hash _ (ShrincsLayerPrepare.outer_invariant s layer)
    (BitVec.ofNat 3 layer.val) tree leaf hl ht' hk' i).trans
      (expected_reference hash _ _ tree leaf _ i (ShrincsWotsDigitRefinement.layer_steps s layer i))

end ShrincsGolfCandidate.ShrincsWotsRecoveredEndpoints
#print axioms ShrincsGolfCandidate.ShrincsWotsRecoveredEndpoints.all_endpoints
#print axioms ShrincsGolfCandidate.ShrincsWotsRecoveredEndpoints.layer_endpoints
