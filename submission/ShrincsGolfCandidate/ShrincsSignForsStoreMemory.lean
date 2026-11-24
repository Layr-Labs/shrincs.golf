import ShrincsGolfCandidate.ShrincsSignForsInputFrames
import ShrincsGolfCandidate.ShrincsSignForsSiblingIteration
import ShrincsGolfCandidate.ShrincsSignForsSecret
import ShrincsGolfCandidate.ShrincsSignForsSecretStore
/-! FORS stores preserve all other input and signature words. -/
namespace ShrincsGolfCandidate.ShrincsSignForsStoreMemory
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

def writesWithin (base : Nat) (ws : SymMem) : Bool := ws.all fun p =>
  match p.1.base with
  | none => decide (6000 ≤ p.1.off.toNat ∨ (base ≤ p.1.off.toNat ∧ p.1.off.toNat < base+16))
  | some _ => false

theorem preserves_outside (r : Result) (base : Nat) (hw : writesWithin base r.st.mem = true)
    (s : MachineState) (addr : Word) (ha : addr.toNat < 6000)
    (hb : addr.toNat < base ∨ base+16 ≤ addr.toNat) :
    (r.toState s).getMem addr = s.getMem addr := by
  apply Result.toState_getMem_frame
  intro p hp heq
  have h := List.all_eq_true.mp hw p hp
  cases he : p.1.base with
  | none =>
    simp only [he, decide_eq_true_eq] at h
    have he' : addr = p.1.off := by simpa only [Addr.eval, he] using heq
    rw [he'] at ha hb
    omega
  | some b => simp [he] at h

theorem auth_frame (tree : Fin 10) (height : Fin 13) (s : MachineState) (addr : Word)
    (ha : addr.toNat < 6000)
    (hb : addr.toNat < 256+224*tree.val+16*height.val ∨
      256+224*tree.val+16*height.val+16 ≤ addr.toNat) :
    ((ShrincsSignForsSiblingStore.frame tree height).toState s).getMem addr = s.getMem addr := by
  apply preserves_outside _ _ _ s addr ha hb
  fin_cases tree <;> fin_cases height <;> shrincs_eval

theorem auth_iteration (hash : Hash) (tree : Fin 10) (height : Fin 13) (s : MachineState) (addr : Word)
    (ha : addr.toNat < 6000)
    (hb : addr.toNat < 256+224*tree.val+16*height.val ∨
      256+224*tree.val+16*height.val+16 ≤ addr.toNat) :
    (ShrincsSignForsSiblingIteration.result hash tree height s).getMem addr = s.getMem addr :=
  (auth_frame tree height _ addr ha hb).trans
    (ShrincsSignForsInputFrames.tree hash height.val 0 s addr ha)

theorem secret_frame (tree : Fin 10) (s : MachineState) (addr : Word)
    (ha : addr.toNat < 6000)
    (hb : addr.toNat < 240+224*tree.val ∨ 240+224*tree.val+16 ≤ addr.toNat) :
    ((ShrincsSignForsSecretStore.frame tree).toState s).getMem addr = s.getMem addr := by
  apply preserves_outside _ _ _ s addr ha hb
  fin_cases tree <;> shrincs_eval

theorem prf_frame (s : MachineState) (addr : Word) (ha : addr.toNat < 6000) :
    (ShrincsSignForsSecret.frame.res.toState s).getMem addr = s.getMem addr := by
  apply ShrincsForsAuthInputMemory.preserves_input _ _ s addr ha
  shrincs_eval

theorem prf_return_frame (s : MachineState) (addr : Word) (ha : addr.toNat < 6000) :
    (ShrincsSignForsSecret.returnFrame.res.toState s).getMem addr = s.getMem addr := by
  apply ShrincsForsAuthInputMemory.preserves_input _ _ s addr ha
  shrincs_eval

theorem hash_saved (s : MachineState) (a : BitVec 256) (addr : Word) (ha : addr.toNat < 6000)
    (hout : s.getReg .x12 = 16775448) :
    (writeHash s a).getMem addr = s.getMem addr := by
  have ne (w : Word) (hw : 6000 ≤ w.toNat) : addr ≠ w := by
    intro he
    subst addr
    omega
  simp only [writeHash, MachineState.writeWords, MachineState.getMem_setPC, hout]
  change (((s.setMem 16775448#64 (a.extractLsb' 0 64)).setMem 16775456#64
    (a.extractLsb' 64 64)).setMem 16775464#64 (a.extractLsb' 128 64) |>.setMem
    16775472#64 (a.extractLsb' 192 64)).getMem addr = s.getMem addr
  rw [MachineState.getMem_setMem_ne (ne 16775472#64 (by decide)),
    MachineState.getMem_setMem_ne (ne 16775464#64 (by decide)),
    MachineState.getMem_setMem_ne (ne 16775456#64 (by decide)),
    MachineState.getMem_setMem_ne (ne 16775448#64 (by decide))]

theorem prf_returned (s : MachineState) (a : BitVec 256) (addr : Word) (ha : addr.toNat < 6000) :
    (ShrincsSignForsSecret.returned s a).getMem addr = s.getMem addr :=
  (prf_return_frame _ addr ha).trans
    ((hash_saved _ a addr ha rfl).trans (prf_frame s addr ha))
end ShrincsGolfCandidate.ShrincsSignForsStoreMemory
#print axioms ShrincsGolfCandidate.ShrincsSignForsStoreMemory.auth_iteration
#print axioms ShrincsGolfCandidate.ShrincsSignForsStoreMemory.prf_returned
