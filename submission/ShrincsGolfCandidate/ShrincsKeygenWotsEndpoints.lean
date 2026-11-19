import ShrincsGolfCandidate.ShrincsKeygenChainResult
import ShrincsGolfCandidate.ShrincsKeygenProtectedMemory

/-! All thirty-five key-generation endpoints match the reference WOTS public key. -/
namespace ShrincsGolfCandidate.ShrincsKeygenWotsEndpoints
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

def seed (s : MachineState) : ShrincsSha2.Node :=
  ShrincsBytes.unpack (s.getMem 136#64 ++ s.getMem 128#64)
def node (s : MachineState) (i : Fin 35) : Bytes 16 :=
  s.getMem (BitVec.ofNat 64 (16770048+16*i.val)) ++
    s.getMem (BitVec.ofNat 64 (16770040+16*i.val))
def expected (hash : Hash) (sk : ShrincsSha2.Node) (leaf : BitVec 9) (i : Fin 35) : ShrincsSha2.Node :=
  SLHDSA.chain (ShrincsWotsSecurity.rawPrimitives hash) ShrincsMachine.publicSeed
    (ShrincsKeygenEncoding.address 0 leaf (BitVec.ofNat 6 i.val) 0)
    ((ShrincsWotsSecurity.rawPrimitives hash).PRF ShrincsMachine.publicSeed sk
      (ShrincsKeygenEncoding.address 5 leaf (BitVec.ofNat 6 i.val) 0)) 0 15

theorem chain_leaf (hash : Hash) (n i : Nat) (s : MachineState) :
    (ShrincsKeygenChainLoop.run hash n i s).getReg .x8 = s.getReg .x8 := by
  induction n generalizing i s with
  | zero => rfl
  | succ n ih =>
    by_cases hi : i < 15
    · rw [ShrincsKeygenChainLoop.run, dif_pos hi]
      exact (ih (i+1) _).trans (ShrincsKeygenChainState.next_leaf s ⟨i, hi⟩ _)
    · rw [ShrincsKeygenChainLoop.run, dif_neg hi]

theorem result_leaf (hash : Hash) (s : MachineState) :
    (ShrincsKeygenChainExecution.result hash s).getReg .x8 = s.getReg .x8 := by
  exact (chain_leaf hash 15 0 _).trans (ShrincsKeygenChainResult.start_leaf hash s)

theorem next_leaf (hash : Hash) (s : MachineState) (i : Fin 35) :
    (ShrincsKeygenIteration.next hash s i).getReg .x8 = s.getReg .x8 := by
  have he (t : MachineState) :
      ((ShrincsKeygenEndpoint.result i).toState t).getReg .x8 = t.getReg .x8 := by
    fin_cases i <;> rfl
  exact (he _).trans (result_leaf hash s)

theorem next_seed (hash : Hash) (s : MachineState) (i : Fin 35) :
    seed (ShrincsKeygenIteration.next hash s i) = seed s := by
  unfold seed
  rw [ShrincsKeygenProtectedMemory.iteration_input hash s i 136#64 (by decide),
    ShrincsKeygenProtectedMemory.iteration_input hash s i 128#64 (by decide)]

private theorem stored_node (s : MachineState) (i : Fin 35) :
    node ((ShrincsKeygenEndpoint.result i).toState s) i = s.getReg .x11 ++ s.getReg .x10 :=
  congrArg₂ BitVec.append (ShrincsKeygenEndpoint.stored_high s i) (ShrincsKeygenEndpoint.stored_low s i)

theorem next_endpoint (hash : Hash) (s : MachineState) (i : Fin 35) (leaf : BitVec 9)
    (hs : ShrincsKeygenIteration.Invariant i.val s) (hl : s.getReg .x8 = leaf.setWidth 64) :
    ShrincsBytes.unpack (node (ShrincsKeygenIteration.next hash s i) i) =
      expected hash (seed s) leaf i := by
  have hc : s.getReg .x9 = (BitVec.ofNat 6 i.val).setWidth 64 := by
    rw [hs.counter]
    fin_cases i <;> rfl
  exact (congrArg ShrincsBytes.unpack (stored_node (ShrincsKeygenChainExecution.result hash s) i)).trans
    (ShrincsKeygenChainResult.endpoint hash s leaf (BitVec.ofNat 6 i.val) hs.layer hl hc hs.kind)

theorem next_previous (hash : Hash) (s : MachineState) (i j : Fin 35) (hji : j.val < i.val) :
    node (ShrincsKeygenIteration.next hash s i) j = node s j := by
  have h (off : Nat) (hoff : off = 16770040+16*j.val ∨ off = 16770048+16*j.val) :
      (ShrincsKeygenIteration.next hash s i).getMem (BitVec.ofNat 64 off) = s.getMem (BitVec.ofNat 64 off) := by
    apply ShrincsKeygenProtectedMemory.iteration_prefix hash s i
    · simp only [BitVec.toNat_ofNat]
      have := j.isLt
      omega
    · simp only [BitVec.toNat_ofNat]
      have := j.isLt
      omega
  exact congrArg₂ BitVec.append (h _ (Or.inr rfl)) (h _ (Or.inl rfl))

structure Values (hash : Hash) (sk : ShrincsSha2.Node) (leaf : BitVec 9) (n : Nat)
    (s : MachineState) : Prop where
  machine : ShrincsKeygenIteration.Invariant n s
  leafReg : s.getReg .x8 = leaf.setWidth 64
  seedValue : seed s = sk
  nodes : ∀ i : Fin 35, i.val < n → ShrincsBytes.unpack (node s i) = expected hash sk leaf i

theorem next_values (hash : Hash) (sk : ShrincsSha2.Node) (leaf : BitVec 9)
    (s : MachineState) (i : Fin 35) (hs : Values hash sk leaf i.val s) :
    Values hash sk leaf (i.val+1) (ShrincsKeygenIteration.next hash s i) := by
  refine ⟨ShrincsKeygenIteration.next_invariant hash s i hs.machine,
    (next_leaf hash s i).trans hs.leafReg, (next_seed hash s i).trans hs.seedValue, ?_⟩
  intro j hj
  by_cases he : j.val = i.val
  · have hj' : j = i := Fin.ext he
    subst j
    rw [next_endpoint hash s i leaf hs.machine hs.leafReg, hs.seedValue]
  · rw [next_previous hash s i j (by omega)]
    exact hs.nodes j (by omega)

theorem loop_values (hash : Hash) (sk : ShrincsSha2.Node) (leaf : BitVec 9)
    (n i : Nat) (s : MachineState) (hn : i+n ≤ 35) (hs : Values hash sk leaf i s) :
    Values hash sk leaf (i+n) (ShrincsKeygenOuterLoop.run hash n i s) := by
  induction n generalizing i s with
  | zero => simpa only [ShrincsKeygenOuterLoop.run, Nat.add_zero] using hs
  | succ n ih =>
    have hi : i < 35 := by omega
    rw [ShrincsKeygenOuterLoop.run, dif_pos hi]
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      ih (i+1) _ (by omega) (next_values hash sk leaf s ⟨i, hi⟩ hs)

theorem initial_values (hash : Hash) (s : MachineState) (leaf : BitVec 9)
    (hl : s.getReg .x11 = leaf.setWidth 64) :
    Values hash (seed s) leaf 0 (ShrincsKeygenLeafExecution.setup.res.toState s) := by
  refine ⟨ShrincsKeygenLeafExecution.initialized s, ?_, ?_, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  · exact hl
  · unfold seed
    rw [ShrincsKeygenMemoryRegions.setup s 136#64 (by decide),
      ShrincsKeygenMemoryRegions.setup s 128#64 (by decide)]

theorem all_endpoints (hash : Hash) (s : MachineState) (leaf : BitVec 9)
    (hl : s.getReg .x11 = leaf.setWidth 64) (i : Fin 35) :
    ShrincsBytes.unpack (node (ShrincsKeygenLeafExecution.chains hash s) i) =
      expected hash (seed s) leaf i :=
  (loop_values hash (seed s) leaf 35 0 _ (by decide) (initial_values hash s leaf hl)).nodes i i.isLt

private theorem get_ofFn {α : Type} {n : Nat} (f : Fin n → α) (i : Fin n) :
    (Vector.ofFn f).get i = f i := by
  change (Vector.ofFn f)[i.val] = _
  exact Vector.getElem_ofFn i.isLt

theorem expected_reference (hash : Hash) (sk : ShrincsSha2.Node) (leaf : BitVec 9) (i : Fin 35) :
    expected hash sk leaf i =
      (SLHDSA.wotsPkGenTops (ShrincsWotsSecurity.rawPrimitives hash) sk ShrincsMachine.publicSeed
        (ShrincsKeygenEncoding.address 0 leaf 0 0)).get i := by
  rw [SLHDSA.wotsPkGenTops_eq_ofFn, get_ofFn]
  have hm : i.val % 64 = i.val := Nat.mod_eq_of_lt (by have := i.isLt; omega)
  have ha : SLHDSA.wotsChainAdrs (ShrincsKeygenEncoding.address 0 leaf 0 0) i.val =
      ShrincsKeygenEncoding.address 0 leaf (BitVec.ofNat 6 i.val) 0 := by
    simp [SLHDSA.wotsChainAdrs, SLHDSA.Adrs.setTypeAndClear, SLHDSA.Adrs.setKeyPairAddress,
      SLHDSA.Adrs.getKeyPairAddress, SLHDSA.Adrs.setChainAddress, ShrincsKeygenEncoding.address, SLHDSA.AddrType.toCode, hm]
  have hb : SLHDSA.wotsSkAdrs (ShrincsKeygenEncoding.address 0 leaf 0 0) i.val =
      ShrincsKeygenEncoding.address 5 leaf (BitVec.ofNat 6 i.val) 0 := by
    simp [SLHDSA.wotsSkAdrs, SLHDSA.Adrs.setTypeAndClear, SLHDSA.Adrs.setKeyPairAddress,
      SLHDSA.Adrs.getKeyPairAddress, SLHDSA.Adrs.setChainAddress, ShrincsKeygenEncoding.address, SLHDSA.AddrType.toCode, hm]
  rw [ha, hb]
  rfl

/-- Every stored WOTS chain endpoint is the corresponding reference endpoint. -/
theorem reference_endpoints (hash : Hash) (s : MachineState) (leaf : BitVec 9)
    (hl : s.getReg .x11 = leaf.setWidth 64) (i : Fin 35) :
    ShrincsBytes.unpack (node (ShrincsKeygenLeafExecution.chains hash s) i) =
      (SLHDSA.wotsPkGenTops (ShrincsWotsSecurity.rawPrimitives hash) (seed s) ShrincsMachine.publicSeed
        (ShrincsKeygenEncoding.address 0 leaf 0 0)).get i :=
  (all_endpoints hash s leaf hl i).trans (expected_reference hash (seed s) leaf i)

end ShrincsGolfCandidate.ShrincsKeygenWotsEndpoints
#print axioms ShrincsGolfCandidate.ShrincsKeygenWotsEndpoints.reference_endpoints
