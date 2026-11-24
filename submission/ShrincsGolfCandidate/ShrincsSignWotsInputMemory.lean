import ShrincsGolfCandidate.ShrincsSignForsStoreMemory
import ShrincsGolfCandidate.ShrincsSignWotsInvariant
/-! WOTS signing preserves input and signature words outside the current element. -/
namespace ShrincsGolfCandidate.ShrincsSignWotsInputMemory
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsForsAuthInputMemory (preserves_input)
open ShrincsSignForsStoreMemory (hash_saved)
set_option maxHeartbeats 2000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem secret (s : MachineState) (a : BitVec 256) (addr : Word) (ha : addr.toNat < 6000) :
    (ShrincsSignWotsSecret.returned s a).getMem addr = s.getMem addr :=
  (preserves_input ShrincsSignWotsSecret.returnFrame.res (by shrincs_eval) _ addr ha).trans
    ((hash_saved _ a addr ha rfl).trans (preserves_input ShrincsSignWotsSecret.frame.res (by shrincs_eval) s addr ha))

theorem chain_hash (s : MachineState) (a : BitVec 256) (addr : Word) (ha : addr.toNat < 6000) :
    (ShrincsSignWotsChainHash.returned s a).getMem addr = s.getMem addr :=
  (preserves_input ShrincsSignWotsChainHash.returnFrame.res (by shrincs_eval) _ addr ha).trans
    ((hash_saved _ a addr ha rfl).trans (preserves_input ShrincsSignWotsChainHash.frame.res (by shrincs_eval) s addr ha))

theorem select (s : MachineState) (i : Fin 35) (addr : Word) (ha : addr.toNat < 6000) :
    ((ShrincsSignWotsSelect.frame i).toState s).getMem addr = s.getMem addr := by
  apply preserves_input _ _ s addr ha
  fin_cases i <;> shrincs_eval

theorem advance (s : MachineState) (addr : Word) (ha : addr.toNat < 6000) (hsp : s.getReg .x2 = 16776128) :
    (ShrincsSignWotsChainStep.advance.res.toState s).getMem addr = s.getMem addr := by
  apply Result.toState_getMem_frame
  intro p hp heq
  have hm : p.1 ∈ ([⟨some (.reg .x2),976⟩,⟨some (.reg .x2),968⟩] : List Addr) := List.mem_map.mpr ⟨p,hp,rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  have hn := congrArg BitVec.toNat heq
  rcases hm with h|h <;> rw [h] at hn <;> simp only [Addr.eval,E.eval,hsp] at hn
  · change addr.toNat = 16777104 at hn
    omega
  · change addr.toNat = 16777096 at hn
    omega

theorem loop (hash : Hash) (n : Nat) (s : MachineState) (addr : Word) (ha : addr.toNat < 6000) :
    (ShrincsSignWotsChainLoop.run hash n s).getMem addr = s.getMem addr := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => exact (ih _).trans ((advance _ addr ha (ShrincsSignWotsChainHash.returned_stack s _)).trans (chain_hash s _ addr ha))

theorem body (hash : Hash) (s : MachineState) (d : Fin 16) (addr : Word) (ha : addr.toNat < 6000) :
    (ShrincsSignWotsChainBody.result hash s d).getMem addr = s.getMem addr := by
  unfold ShrincsSignWotsChainBody.result
  split
  · rfl
  · exact loop hash d.val (ShrincsSignWotsChainBody.initCounter.res.toState s) addr ha

theorem chain (hash : Hash) (s : MachineState) (i : Fin 35)
    (hd : (s.getByte (BitVec.ofNat 64 (16776424+i.val))).toNat ≤ 15) (addr : Word) (ha : addr.toNat < 6000) :
    (ShrincsSignWotsIteration.chain hash s i hd).getMem addr = s.getMem addr :=
  (body hash _ _ addr ha).trans ((select _ i addr ha).trans (secret s _ addr ha))

theorem store (s : MachineState) (i : Fin 35) (addr : Word) (base : Nat)
    (hbase : s.getReg .x21 = BitVec.ofNat 64 base) (hbound : base+560 ≤ 6000)
    (hslot : addr.toNat < base+16*i.val ∨ base+16*i.val+16 ≤ addr.toNat) :
    ((ShrincsSignWotsStore.frame i).toState s).getMem addr = s.getMem addr := by
  apply Result.toState_getMem_frame
  intro p hp heq
  have keys : (ShrincsSignWotsStore.frame i).st.mem.map Prod.fst =
    [⟨some (.reg .x21),BitVec.ofNat 64 (16*i.val+8)⟩,⟨some (.reg .x21),BitVec.ofNat 64 (16*i.val)⟩] := by
    fin_cases i <;> rfl
  have hm := keys ▸ List.mem_map.mpr ⟨p,hp,rfl⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  have hn := congrArg BitVec.toNat heq
  have hi := i.isLt
  rcases hm with h|h <;> rw [h] at hn <;>
    simp only [Addr.eval,E.eval,hbase,BitVec.toNat_add,BitVec.toNat_ofNat] at hn <;> norm_num only at hn <;> omega

theorem iteration (hash : Hash) (s : MachineState) (i : Fin 35)
    (hd : (s.getByte (BitVec.ofNat 64 (16776424+i.val))).toNat ≤ 15)
    (hs : ShrincsSignWotsInvariant.Invariant i.val s) (base : Nat) (hbase : s.getReg .x21 = BitVec.ofNat 64 base)
    (hbound : base+560 ≤ 6000) (addr : Word) (ha : addr.toNat < 6000)
    (hslot : addr.toNat < base+16*i.val ∨ base+16*i.val+16 ≤ addr.toNat) :
    (ShrincsSignWotsIteration.result hash s i hd).getMem addr = s.getMem addr :=
  (store _ i addr base ((ShrincsSignWotsIteration.chain_pointer hash s i hd hs.counter hs.base).trans hbase) hbound hslot).trans
    (chain hash s i hd addr ha)
end ShrincsGolfCandidate.ShrincsSignWotsInputMemory
#print axioms ShrincsGolfCandidate.ShrincsSignWotsInputMemory.iteration
