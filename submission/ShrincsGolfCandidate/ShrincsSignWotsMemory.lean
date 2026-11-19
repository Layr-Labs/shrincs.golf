import ShrincsGolfCandidate.ShrincsSignWotsSelect
import ShrincsGolfCandidate.ShrincsSignWotsChainLoop

/-! WOTS hashing preserves the caller's saved data and the digit buffer. -/
namespace ShrincsGolfCandidate.ShrincsSignWotsMemory
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def Protected (a : Nat) : Prop :=
  (16776128 ≤ a ∧ a < 16776344) ∨ (16776424 ≤ a ∧ a < 16777064) ∨ 16777112 ≤ a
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

theorem secret_frame (s : MachineState) (addr : Word) (ha : Protected addr.toNat) :
    (ShrincsSignWotsSecret.frame.res.toState s).getMem addr = s.getMem addr :=
  preserves _ (by shrincs_eval) s addr ha

theorem secret_return (s : MachineState) (addr : Word) (ha : Protected addr.toNat) :
    (ShrincsSignWotsSecret.returnFrame.res.toState s).getMem addr = s.getMem addr :=
  preserves _ (by shrincs_eval) s addr ha

theorem chain_frame (s : MachineState) (addr : Word) (ha : Protected addr.toNat) :
    (ShrincsSignWotsChainHash.frame.res.toState s).getMem addr = s.getMem addr :=
  preserves _ (by shrincs_eval) s addr ha

theorem chain_return (s : MachineState) (addr : Word) (ha : Protected addr.toNat) :
    (ShrincsSignWotsChainHash.returnFrame.res.toState s).getMem addr = s.getMem addr :=
  preserves _ (by shrincs_eval) s addr ha

theorem hash_memory (s : MachineState) (a : BitVec 256) (addr : Word)
    (ha : Protected addr.toNat) (hout : s.getReg .x12 = 16775448) :
    (writeHash s a).getMem addr = s.getMem addr := by
  have hbound : 16776128 ≤ addr.toNat := by rcases ha with h|h|h <;> omega
  have ne (w : Word) (hw : w.toNat < 16776128) : addr ≠ w := by
    intro he; subst addr; omega
  simp only [writeHash, MachineState.writeWords, MachineState.getMem_setPC, hout]
  have h0 : addr ≠ (16775448 : Word) := ne _ (by decide)
  have h1 : addr ≠ (16775448 : Word)+8 := ne _ (by decide)
  have h2 : addr ≠ (16775448 : Word)+8+8 := ne _ (by decide)
  have h3 : addr ≠ (16775448 : Word)+8+8+8 := ne _ (by decide)
  simp only [MachineState.getMem, MachineState.setMem, beq_iff_eq, h0, h1, h2, h3, if_false]

theorem secret (s : MachineState) (a : BitVec 256) (addr : Word) (ha : Protected addr.toNat) :
    (ShrincsSignWotsSecret.returned s a).getMem addr = s.getMem addr :=
  (secret_return _ addr ha).trans ((hash_memory _ a addr ha rfl).trans (secret_frame s addr ha))

theorem chain_hash (s : MachineState) (a : BitVec 256) (addr : Word) (ha : Protected addr.toNat) :
    (ShrincsSignWotsChainHash.returned s a).getMem addr = s.getMem addr :=
  (chain_return _ addr ha).trans ((hash_memory _ a addr ha rfl).trans (chain_frame s addr ha))

theorem select (s : MachineState) (i : Fin 35) (addr : Word) (ha : Protected addr.toNat) :
    ((ShrincsSignWotsSelect.frame i).toState s).getMem addr = s.getMem addr := by
  apply preserves _ _ s addr ha
  fin_cases i <;> shrincs_eval

theorem advance (s : MachineState) (addr : Word) (ha : Protected addr.toNat)
    (hsp : s.getReg .x2 = 16776128) :
    (ShrincsSignWotsChainStep.advance.res.toState s).getMem addr = s.getMem addr := by
  apply Result.toState_getMem_frame
  intro p hp heq
  have hm : p.1 ∈ ([⟨some (.reg .x2),976⟩,⟨some (.reg .x2),968⟩] : List Addr) :=
    List.mem_map.mpr ⟨p,hp,rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  have hn := congrArg BitVec.toNat heq
  rcases hm with h|h <;> rw [h] at hn
  all_goals simp only [Addr.eval, E.eval, hsp] at hn
  · change addr.toNat = 16777104 at hn
    rcases ha with ha|ha|ha <;> omega
  · change addr.toNat = 16777096 at hn
    rcases ha with ha|ha|ha <;> omega

theorem step (s : MachineState) (a : BitVec 256) (addr : Word) (ha : Protected addr.toNat) :
    (ShrincsSignWotsChainStep.next s a).getMem addr = s.getMem addr :=
  (advance _ addr ha (ShrincsSignWotsChainHash.returned_stack s a)).trans
    (chain_hash s a addr ha)

theorem loop (hash : Hash) (n : Nat) (s : MachineState) (addr : Word) (ha : Protected addr.toNat) :
    (ShrincsSignWotsChainLoop.run hash n s).getMem addr = s.getMem addr := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => exact (ih _).trans (step s _ addr ha)

theorem secret_digit (s : MachineState) (a : BitVec 256) (i : Fin 35) :
    (ShrincsSignWotsSecret.returned s a).getByte (BitVec.ofNat 64 (16776424+i.val)) =
      s.getByte (BitVec.ofNat 64 (16776424+i.val)) := by
  unfold MachineState.getByte
  rw [secret _ _ _ (by fin_cases i <;> decide)]

end ShrincsGolfCandidate.ShrincsSignWotsMemory
#print axioms ShrincsGolfCandidate.ShrincsSignWotsMemory.loop
#print axioms ShrincsGolfCandidate.ShrincsSignWotsMemory.secret_digit
