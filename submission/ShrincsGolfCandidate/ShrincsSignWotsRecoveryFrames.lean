import ShrincsGolfCandidate.ShrincsSignWotsRecoveryLoop
import ShrincsGolfCandidate.ShrincsSignWotsInputMemory
/-! Recovering WOTS endpoints preserves the signature and every earlier endpoint. -/
namespace ShrincsGolfCandidate.ShrincsSignWotsRecoveryFrames
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignWotsRecoveryChainHash (frame returnFrame)
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

def Saved (a : Nat) : Prop := a < 6000 ∨ (16776424 ≤ a ∧ a < 16776984)
instance (a : Nat) : Decidable (Saved a) := inferInstanceAs (Decidable (_ ∨ _))

def writesAway (r : Result) : Bool := r.st.mem.all fun p => match p.1.base with
  | none => decide (¬Saved p.1.off.toNat)
  | some _ => false

private theorem preserves (r : Result) (hw : writesAway r = true) (s : MachineState) (addr : Word) (ha : Saved addr.toNat) :
    (r.toState s).getMem addr = s.getMem addr := by
  apply Result.toState_getMem_frame
  intro p hp heq
  have h := (List.all_eq_true.mp hw) p hp
  cases hb : p.1.base with
  | none =>
    simp only [hb,decide_eq_true_eq] at h
    have he : addr.toNat = p.1.off.toNat := by simpa only [Addr.eval,hb] using congrArg BitVec.toNat heq
    exact h (he ▸ ha)
  | some b => simp [hb] at h

private theorem hash_words (s : MachineState) (a : BitVec 256) (addr : Word) (ha : Saved addr.toNat)
    (hout : s.getReg .x12 = 16775448) : (writeHash s a).getMem addr = s.getMem addr := by
  rcases ha with hl | hh
  · exact ShrincsSignForsStoreMemory.hash_saved s a addr hl hout
  · have hn (w : Word) (hw : w.toNat < 16776424) : addr ≠ w := by intro h; subst addr; omega
    simp only [writeHash, MachineState.writeWords, MachineState.getMem_setPC,hout]
    change (((s.setMem 16775448#64 (a.extractLsb' 0 64)).setMem 16775456#64 (a.extractLsb' 64 64)).setMem
      16775464#64 (a.extractLsb' 128 64) |>.setMem 16775472#64 (a.extractLsb' 192 64)).getMem addr = _
    simp only [MachineState.getMem_setMem_ne (hn 16775472#64 (by decide)),MachineState.getMem_setMem_ne (hn 16775464#64 (by decide)),
      MachineState.getMem_setMem_ne (hn 16775456#64 (by decide)),MachineState.getMem_setMem_ne (hn 16775448#64 (by decide))]

private theorem returned (s : MachineState) (a : BitVec 256) (addr : Word) (ha : Saved addr.toNat) :
    (ShrincsSignWotsRecoveryChainHash.returned s a).getMem addr = s.getMem addr :=
  (preserves returnFrame.res (by shrincs_eval) _ addr ha).trans ((hash_words _ a addr ha rfl).trans (preserves frame.res (by shrincs_eval) s addr ha))

private theorem advance (s : MachineState) (addr : Word) (ha : Saved addr.toNat) (hsp : s.getReg .x2 = 16776128) :
    (ShrincsSignWotsRecoveryChainStep.advance.res.toState s).getMem addr = s.getMem addr := by
  apply Result.toState_getMem_frame
  intro p hp heq
  have hm : p.1 ∈ ([⟨some (.reg .x2),976⟩,⟨some (.reg .x2),968⟩] : List Addr) := List.mem_map.mpr ⟨p,hp,rfl⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  have hn := congrArg BitVec.toNat heq
  rcases hm with h|h <;> rw [h] at hn <;> simp only [Addr.eval,E.eval,hsp] at hn
  · change addr.toNat = 16777104 at hn
    rcases ha with h|h <;> omega
  · change addr.toNat = 16777096 at hn
    rcases ha with h|h <;> omega

private theorem loop (hash : Hash) (n : Nat) (s : MachineState) (addr : Word) (ha : Saved addr.toNat) :
    (ShrincsSignWotsRecoveryChainLoop.run hash n s).getMem addr = s.getMem addr := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => exact (ih _).trans ((advance _ addr ha (ShrincsSignWotsRecoveryChainHash.returned_stack s _)).trans (returned s _ addr ha))

private theorem loaded (hash : Hash) (s : MachineState) (i : Fin 35)
    (hd : (s.getByte (BitVec.ofNat 64 (16776344+i.val))).toNat ≤ 15) (addr : Word) (ha : Saved addr.toNat) :
    (ShrincsSignWotsRecoveryLoaded.result hash s i hd).getMem addr = s.getMem addr := by
  let t := ShrincsSignWotsRecoveryLoaded.loaded s i
  let d := ShrincsSignWotsRecoveryLoaded.digit s i hd
  have hl : t.getMem addr = s.getMem addr := by
    apply preserves _ _ s addr ha
    fin_cases i <;> shrincs_eval
  have hb := ShrincsSignWotsRecoveryMemory.branch t d addr
  unfold ShrincsSignWotsRecoveryLoaded.result ShrincsSignWotsRecoveryChainBody.result
  split
  · exact hb.trans hl
  · exact (loop hash (15-d.val) _ addr ha).trans (hb.trans hl)

theorem iteration (hash : Hash) (s : MachineState) (i : Fin 35)
    (hd : (s.getByte (BitVec.ofNat 64 (16776344+i.val))).toNat ≤ 15) (addr : Word)
    (ha : Saved addr.toNat) (hb : addr.toNat < 16776424+16*i.val) :
    (ShrincsSignWotsRecoveryIteration.result hash s i hd).getMem addr = s.getMem addr := by
  refine Eq.trans ?_ (loaded hash s i hd addr ha)
  apply Result.toState_getMem_frame
  intro p hp heq
  have hw : (ShrincsSignWotsRecoveryStore.result i).st.mem.map Prod.fst =
      [⟨none,BitVec.ofNat 64 (16776432+16*i.val)⟩,⟨none,BitVec.ofNat 64 (16776424+16*i.val)⟩] := by fin_cases i <;> rfl
  have hm := hw ▸ List.mem_map.mpr ⟨p,hp,rfl⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  have hn := congrArg BitVec.toNat heq
  have hi := i.isLt
  rcases hm with h|h <;> rw [h] at hn <;> simp only [Addr.eval,BitVec.toNat_ofNat] at hn <;> omega
end ShrincsGolfCandidate.ShrincsSignWotsRecoveryFrames
#print axioms ShrincsGolfCandidate.ShrincsSignWotsRecoveryFrames.iteration
