import ShrincsGolfCandidate.ShrincsSignForsGeneration
import ShrincsGolfCandidate.ShrincsSignAuthHighMemory

/-! The main return address survives digest hashing and FORS generation. -/
namespace ShrincsGolfCandidate.ShrincsSignPrefixReturn
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem frame (r : Result) (hr : readMem {} ⟨none,16777208⟩ r.st.mem = some (.ld (.c 16777208),[]))
    (s : MachineState) : (r.toState s).getMem 16777208 = s.getMem 16777208 :=
  Result.toState_getMem_of_read r s hr (by simp [Oblig.all])

theorem hash_memory (s : MachineState) (a : BitVec 256) (out : Word) (ho : s.getReg .x12 = out)
    (h0 : (16777208 : Word) ≠ out) (h1 : (16777208 : Word) ≠ out+8)
    (h2 : (16777208 : Word) ≠ out+8+8) (h3 : (16777208 : Word) ≠ out+8+8+8) :
    (writeHash s a).getMem 16777208 = s.getMem 16777208 := by
  simp only [writeHash, MachineState.writeWords, MachineState.getMem_setPC, ho]
  simp only [MachineState.getMem, MachineState.setMem, beq_iff_eq, h0,h1,h2,h3,if_false]

theorem randomizer (hash : Hash) (s : MachineState) :
    (ShrincsSignRandomizerFrame.result hash s).getMem 16777208 = s.getMem 16777208 :=
  (hash_memory (ShrincsSignRandomizerFrame.prepare.res.toState s) _ 16776344 rfl
    (by decide) (by decide) (by decide) (by decide)).trans
    (frame ShrincsSignRandomizerFrame.prepare.res (by rfl) s)

theorem digest (hash : Hash) (s : MachineState) :
    (ShrincsSignDigestFrame.result hash s).getMem 16777208 = s.getMem 16777208 :=
  (hash_memory (ShrincsSignDigestFrame.prepare.res.toState s) _ 16776208 rfl
    (by decide) (by decide) (by decide) (by decide)).trans
    (frame ShrincsSignDigestFrame.prepare.res (by rfl) s)

theorem message (hash : Hash) (s : MachineState) :
    (ShrincsSignMessageHashExecution.result hash s).getMem 16777208 = 4104 :=
  (digest hash _).trans ((randomizer hash _).trans (ShrincsSignRootExecution.saved_return hash s))

theorem fors_entry (hash : Hash) (s : MachineState) :
    (ShrincsSignForsEntry.result hash s).getMem 16777208 = 4104 :=
  (frame ShrincsSignForsEntry.prepare.res (by rfl) _).trans (message hash s)

theorem sibling_store (tree : Fin 10) (height : Fin 13) (s : MachineState) :
    ((ShrincsSignForsSiblingStore.frame tree height).toState s).getMem 16777208 = s.getMem 16777208 := by
  apply frame
  fin_cases tree <;> fin_cases height <;> rfl

theorem sibling_iteration (hash : Hash) (tree : Fin 10) (height : Fin 13) (s : MachineState) :
    (ShrincsSignForsSiblingIteration.result hash tree height s).getMem 16777208 = s.getMem 16777208 :=
  (sibling_store tree height _).trans
    ((ShrincsSignForsSiblingIteration.called_restores hash height s).memory 16777208 (by decide))

theorem sibling_loop (hash : Hash) (tree : Fin 10) (n h : Nat) (s : MachineState) :
    (ShrincsSignForsSiblingLoop.run hash tree n h s).getMem 16777208 = s.getMem 16777208 := by
  induction n generalizing h s with
  | zero => rfl
  | succ n ih =>
    rw [ShrincsSignForsSiblingLoop.run]
    split
    · rename_i hh
      exact (ih (h+1) _).trans (sibling_iteration hash tree ⟨h,hh⟩ s)
    · rfl

theorem secret (s : MachineState) (a : BitVec 256) :
    (ShrincsSignForsSecret.returned s a).getMem 16777208 = s.getMem 16777208 :=
  (frame ShrincsSignForsSecret.returnFrame.res (by rfl) _).trans
    ((hash_memory (ShrincsSignForsSecret.frame.res.toState s) a 16775448 rfl
      (by decide) (by decide) (by decide) (by decide)).trans
      (frame ShrincsSignForsSecret.frame.res (by rfl) s))

theorem secret_store (tree : Fin 10) (s : MachineState) :
    ((ShrincsSignForsSecretStore.frame tree).toState s).getMem 16777208 = s.getMem 16777208 := by
  apply frame
  fin_cases tree <;> rfl

theorem iteration (hash : Hash) (tree : Fin 10) (s : MachineState) :
    (ShrincsSignForsSigningIteration.result hash tree s).getMem 16777208 = s.getMem 16777208 :=
  (secret_store tree _).trans ((secret _ _).trans (sibling_loop hash tree 13 0 s))

theorem loop (hash : Hash) (n i : Nat) (s : MachineState) :
    (ShrincsSignForsSigningLoop.run hash n i s).getMem 16777208 = s.getMem 16777208 := by
  induction n generalizing i s with
  | zero => rfl
  | succ n ih =>
    rw [ShrincsSignForsSigningLoop.run]
    split
    · rename_i hi
      exact (ih (i+1) _).trans (iteration hash ⟨i,hi⟩ s)
    · rfl

theorem generated (hash : Hash) (s : MachineState) :
    (ShrincsSignForsGeneration.result hash s).getMem 16777208 = 4104 :=
  (loop hash 10 0 _).trans (fors_entry hash s)

end ShrincsGolfCandidate.ShrincsSignPrefixReturn
#print axioms ShrincsGolfCandidate.ShrincsSignPrefixReturn.generated
