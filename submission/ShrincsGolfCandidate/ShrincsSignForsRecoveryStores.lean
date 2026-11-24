import ShrincsGolfCandidate.ShrincsSignForsRecovery
import ShrincsGolfCandidate.ShrincsSignAuthHighMemory
import ShrincsGolfCandidate.ShrincsSignAuthInputMemory
import ShrincsGolfCandidate.ShrincsSignForsSignatureStoreValues
import ShrincsGolfCandidate.ShrincsSignForsStoreMemory
import ShrincsGolfCandidate.ShrincsForsRecoveredRoots
/-! Root-array words and preservation of signatures, indices, and preceding roots. -/
namespace ShrincsGolfCandidate.ShrincsSignForsRecoveryStores
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignForsRecoveryIteration (start trace root next)
open ShrincsSignForsSignatureStoreValues (storedExpr valueReg storedExpr_eval)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

theorem word (j : Fin 10) (s : MachineState) (i : Fin 2) :
    ((ShrincsSignForsRecoveryStore.frame j).toState s).getMem (BitVec.ofNat 64 (16776424+16*j.val+8*i.val)) =
      s.getReg (valueReg i) := by
  have h : readMem {} ⟨none, BitVec.ofNat 64 (16776424+16*j.val+8*i.val)⟩
      (ShrincsSignForsRecoveryStore.frame j).st.mem =
      some (storedExpr (BitVec.ofNat 64 (16776424+16*j.val+8*i.val)) (valueReg i), []) := by
    fin_cases j <;> fin_cases i <;> shrincs_kernel_rfl
  exact (Result.toState_getMem_of_read _ s h (by simp [Oblig.all])).trans (storedExpr_eval s _ _)

theorem stored (hash : Hash) (j : Fin 10) (s : MachineState) :
    ShrincsForsRecoveredRoots.node (next hash s j) j = ShrincsForsAuthStep.currentNode (root hash s j) := by
  have h0 := word j (root hash s j) ⟨0,by decide⟩
  have h1 := word j (root hash s j) ⟨1,by decide⟩
  simp only [Fin.val_mk, Nat.mul_zero, Nat.mul_one, Nat.add_zero, valueReg,
    if_pos (show 0 = 0 from rfl), if_neg (show ¬1 = 0 by decide)] at h0 h1
  exact congrArg₂ BitVec.append h1 h0

def protectedWord (j : Fin 10) (p : Word) : Prop := p.toNat < 6000 ∨
    (16776208 ≤ p.toNat ∧ p.toNat < 16776248) ∨
    (16776424 ≤ p.toNat ∧ p.toNat < 16776424+16*j.val)

def safeWrites (j : Fin 10) (r : Result) : Bool := r.st.mem.all fun w =>
  match w.1.base with
  | none => decide (6000 ≤ w.1.off.toNat ∧
      (w.1.off.toNat < 16776208 ∨ 16776248 ≤ w.1.off.toNat) ∧
      (w.1.off.toNat < 16776424 ∨ 16776424+16*j.val ≤ w.1.off.toNat))
  | some _ => false

theorem safe_frame (j : Fin 10) (r : Result) (hw : safeWrites j r = true) (s : MachineState) (p : Word)
    (hp : protectedWord j p) : (r.toState s).getMem p = s.getMem p := by
  apply Result.toState_getMem_frame
  intro w hmem heq
  have h := List.all_eq_true.mp hw w hmem
  cases he : w.1.base with
  | none =>
    simp only [he, decide_eq_true_eq] at h
    have e : p = w.1.off := by simpa only [Addr.eval, he] using heq
    unfold protectedWord at hp
    rw [e] at hp
    omega
  | some b => simp [he] at h

theorem start_mem (hash : Hash) (s : MachineState) (j : Fin 10) (p : Word) (hp : protectedWord j p) :
    (start hash s j).getMem p = s.getMem p := by
  let f := ShrincsSignForsRecoveryLeaf.frame j
  let a := ShrincsSignForsRecoveryIteration.answer hash s j
  have hr : safeWrites j ShrincsSignForsRecoveryLeaf.returnFrame.res = true := by fin_cases j <;> shrincs_eval
  have hf : safeWrites j f = true := by dsimp only [f]; fin_cases j <;> shrincs_eval
  have hout : (f.toState s).getReg .x12 = 16775448 := by fin_cases j <;> rfl
  have hm : (writeHash (f.toState s) a).getMem p = (f.toState s).getMem p := by
    have hne (w : Word) (hlo : 6000 ≤ w.toNat) (hhi : w.toNat < 16776208) : p ≠ w := by
      intro he; subst p; unfold protectedWord at hp; omega
    simp (disch := first | exact hne _ (by decide) (by decide)) only [writeHash, hout, MachineState.writeWords,
      MachineState.getMem_setPC, MachineState.getMem_setMem_ne]
  exact (safe_frame j _ hr _ p hp).trans (hm.trans (safe_frame j f hf s p hp))

theorem next_mem (hash : Hash) (s : MachineState) (j : Fin 10) (p : Word) (hp : protectedWord j p) :
    (next hash s j).getMem p = s.getMem p := by
  have hs : safeWrites j (ShrincsSignForsRecoveryStore.frame j) = true := by fin_cases j <;> shrincs_eval
  apply (safe_frame j _ hs _ _ hp).trans
  rw [root, ShrincsSignAuthHighMemory.epilogue]
  apply Eq.trans _ (start_mem hash s j p hp)
  change (evalWithAnswerFn hash (ShrincsSignAuthCost.walk 13
    (ShrincsSignAuthSetup.setup.res.toState (start hash s j)))).state.getMem p = _
  by_cases hl : p.toNat < 6000
  · exact (ShrincsSignAuthInputMemory.walk_input hash 13 _ p hl).trans
      (ShrincsForsAuthInputMemory.preserves_input _ (by shrincs_eval) _ p hl)
  · have hh : 16776128 ≤ p.toNat := by unfold protectedWord at hp; omega
    exact (ShrincsSignAuthHighMemory.walk hash 13 _ p hh).trans (ShrincsSignAuthHighMemory.setup _ p hh)

end ShrincsGolfCandidate.ShrincsSignForsRecoveryStores
#print axioms ShrincsGolfCandidate.ShrincsSignForsRecoveryStores.stored
#print axioms ShrincsGolfCandidate.ShrincsSignForsRecoveryStores.next_mem
