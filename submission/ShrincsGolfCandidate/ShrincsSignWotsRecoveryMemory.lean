import ShrincsGolfCandidate.ShrincsSignWotsRecoveryLoaded
import ShrincsGolfCandidate.ShrincsSignWotsRecoveryStore
import ShrincsGolfCandidate.ShrincsForsRootsFrame

/-! WOTS hashing preserves the caller's saved data and the digit buffer. -/
namespace ShrincsGolfCandidate.ShrincsSignWotsRecoveryMemory
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def Protected (a : Nat) : Prop :=
  (16776128 ≤ a ∧ a < 16776424) ∨ 16777112 ≤ a
instance (a : Nat) : Decidable (Protected a) := inferInstanceAs (Decidable (_ ∨ _))

def writesAway (r : Result) : Bool :=
  r.st.mem.all fun p => match p.1.base with
    | none => decide (¬ Protected p.1.off.toNat)
    | some _ => false

theorem preserves (r : Result) (h : writesAway r = true)
    (s : MachineState) (addr : Word) (ha : Protected addr.toNat) :
    (r.toState s).getMem addr = s.getMem addr := by
  apply Result.toState_getMem_frame
  intro p hp heq
  have hb := (List.all_eq_true.mp h) p hp
  cases hbase : p.1.base with
  | none =>
    simp only [hbase, decide_eq_true_eq] at hb
    have he : addr.toNat = p.1.off.toNat := by
      simpa only [Addr.eval, hbase] using congrArg BitVec.toNat heq
    exact hb (he ▸ ha)
  | some b => simp only [hbase, Bool.false_eq_true] at hb



theorem chain_frame (s : MachineState) (addr : Word) (ha : Protected addr.toNat) :
    (ShrincsSignWotsRecoveryChainHash.frame.res.toState s).getMem addr = s.getMem addr :=
  preserves _ (by shrincs_eval) s addr ha

theorem chain_return (s : MachineState) (addr : Word) (ha : Protected addr.toNat) :
    (ShrincsSignWotsRecoveryChainHash.returnFrame.res.toState s).getMem addr = s.getMem addr :=
  preserves _ (by shrincs_eval) s addr ha

theorem hash_memory (s : MachineState) (a : BitVec 256) (addr : Word)
    (ha : Protected addr.toNat) (hout : s.getReg .x12 = 16775448) :
    (writeHash s a).getMem addr = s.getMem addr := by
  have hbound : 16776128 ≤ addr.toNat := by rcases ha with h|h <;> omega
  have ne (w : Word) (hw : w.toNat < 16776128) : addr ≠ w := by
    intro he; subst addr; omega
  simp only [writeHash, MachineState.writeWords, MachineState.getMem_setPC, hout]
  have h0 : addr ≠ (16775448 : Word) := ne _ (by decide)
  have h1 : addr ≠ (16775448 : Word)+8 := ne _ (by decide)
  have h2 : addr ≠ (16775448 : Word)+8+8 := ne _ (by decide)
  have h3 : addr ≠ (16775448 : Word)+8+8+8 := ne _ (by decide)
  simp only [MachineState.getMem, MachineState.setMem, beq_iff_eq, h0, h1, h2, h3, if_false]


theorem chain_hash (s : MachineState) (a : BitVec 256) (addr : Word) (ha : Protected addr.toNat) :
    (ShrincsSignWotsRecoveryChainHash.returned s a).getMem addr = s.getMem addr :=
  (chain_return _ addr ha).trans ((hash_memory _ a addr ha rfl).trans (chain_frame s addr ha))

theorem load (s : MachineState) (i : Fin 35) (addr : Word) (ha : Protected addr.toNat) :
    ((ShrincsSignWotsRecoveryLoad.result i).toState s).getMem addr = s.getMem addr := by
  apply preserves _ _ s addr ha
  fin_cases i <;> shrincs_eval

theorem advance (s : MachineState) (addr : Word) (ha : Protected addr.toNat)
    (hsp : s.getReg .x2 = 16776128) :
    (ShrincsSignWotsRecoveryChainStep.advance.res.toState s).getMem addr = s.getMem addr := by
  apply Result.toState_getMem_frame
  intro p hp heq
  have hm : p.1 ∈ ([⟨some (.reg .x2),976⟩,⟨some (.reg .x2),968⟩] : List Addr) :=
    List.mem_map.mpr ⟨p,hp,rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  have hn := congrArg BitVec.toNat heq
  rcases hm with h|h <;> rw [h] at hn
  all_goals simp only [Addr.eval, E.eval, hsp] at hn
  · change addr.toNat = 16777104 at hn
    rcases ha with ha|ha <;> omega
  · change addr.toNat = 16777096 at hn
    rcases ha with ha|ha <;> omega

theorem step (s : MachineState) (a : BitVec 256) (addr : Word) (ha : Protected addr.toNat) :
    (ShrincsSignWotsRecoveryChainStep.next s a).getMem addr = s.getMem addr :=
  (advance _ addr ha (ShrincsSignWotsRecoveryChainHash.returned_stack s a)).trans
    (chain_hash s a addr ha)

theorem loop (hash : Hash) (n : Nat) (s : MachineState) (addr : Word) (ha : Protected addr.toNat) :
    (ShrincsSignWotsRecoveryChainLoop.run hash n s).getMem addr = s.getMem addr := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => exact (ih _).trans (step s _ addr ha)


theorem branch (s : MachineState) (d : Fin 16) (addr : Word) :
    ((ShrincsSignWotsRecoveryChainBody.branch d).toState s).getMem addr = s.getMem addr := by
  fin_cases d <;> rfl

theorem body (hash : Hash) (s : MachineState) (d : Fin 16) (addr : Word) (ha : Protected addr.toNat) :
    (ShrincsSignWotsRecoveryChainBody.result hash s d).getMem addr = s.getMem addr := by
  unfold ShrincsSignWotsRecoveryChainBody.result
  split
  · exact branch s d addr
  · exact (loop hash (15-d.val) ((ShrincsSignWotsRecoveryChainBody.branch d).toState s) addr ha).trans
      (branch s d addr)

theorem loaded (hash : Hash) (s : MachineState) (i : Fin 35)
    (hd : (s.getByte (BitVec.ofNat 64 (16776344+i.val))).toNat ≤ 15)
    (addr : Word) (ha : Protected addr.toNat) :
    (ShrincsSignWotsRecoveryLoaded.result hash s i hd).getMem addr = s.getMem addr :=
  (body hash _ _ addr ha).trans (load s i addr ha)

theorem store (s : MachineState) (i : Fin 35) (addr : Word) (ha : Protected addr.toNat) :
    ((ShrincsSignWotsRecoveryStore.result i).toState s).getMem addr = s.getMem addr := by
  apply preserves _ _ s addr ha
  fin_cases i <;> shrincs_eval

theorem bytes (s t : MachineState) (h : ∀ addr : Word, Protected addr.toNat → t.getMem addr = s.getMem addr)
    (i : Fin 35) : t.getByte (BitVec.ofNat 64 (16776344+i.val)) =
      s.getByte (BitVec.ofNat 64 (16776344+i.val)) := by
  unfold MachineState.getByte
  rw [h _ (by fin_cases i <;> decide)]

end ShrincsGolfCandidate.ShrincsSignWotsRecoveryMemory
#print axioms ShrincsGolfCandidate.ShrincsSignWotsRecoveryMemory.loaded
#print axioms ShrincsGolfCandidate.ShrincsSignWotsRecoveryMemory.store
