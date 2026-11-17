import ShrincsGolfCandidate.ShrincsForsLeafData
import ShrincsGolfCandidate.ShrincsVerifyDigest

/-!
# Signature data at the first FORS hash

Startup and digest decoding write stack buffers. The first FORS secret's input
words remain intact, and agree with the canonical signature decoder.
-/
namespace ShrincsGolfCandidate.ShrincsForsLeafContext
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 200000

def decoded (s : MachineState) (a : BitVec 256) : MachineState :=
  ShrincsVerifyDigest.decodeDigest.res.toState (ShrincsVerifyDigest.afterDigest s a)

shrincs_expr prepared0 :=
  ((readMem {} ⟨none, 240⟩ ShrincsVerifyEntry.prepare.res.st.mem).getD (.c 0, [])).1

shrincs_expr prepared1 :=
  ((readMem {} ⟨none, 248⟩ ShrincsVerifyEntry.prepare.res.st.mem).getD (.c 0, [])).1

shrincs_expr decoded0 :=
  ((readMem {} ⟨none, 240⟩ ShrincsVerifyDigest.decodeDigest.res.st.mem).getD (.c 0, [])).1

shrincs_expr decoded1 :=
  ((readMem {} ⟨none, 248⟩ ShrincsVerifyDigest.decodeDigest.res.st.mem).getD (.c 0, [])).1

private theorem prepared_word (s : MachineState) (i : Fin 2) :
    (ShrincsVerifyEntry.prepare.res.toState s).getMem (BitVec.ofNat 64 (240 + 8*i.val)) =
      s.getMem (BitVec.ofNat 64 (240 + 8*i.val)) := by
  have hc : readMem {} ⟨none, BitVec.ofNat 64 (240 + 8*i.val)⟩ ShrincsVerifyEntry.prepare.res.st.mem =
      some (.ld (.c (BitVec.ofNat 64 (240 + 8*i.val))), []) := by
    fin_cases i
    · exact congrArg (fun e => some (e, ([] : List Oblig))) prepared0
    · exact congrArg (fun e => some (e, ([] : List Oblig))) prepared1
  exact Result.toState_getMem_of_read ShrincsVerifyEntry.prepare.res s hc (by simp [Oblig.all])

private theorem after_word (s : MachineState) (a : BitVec 256) (i : Fin 2) :
    (ShrincsVerifyDigest.afterDigest s a).getMem (BitVec.ofNat 64 (240 + 8*i.val)) =
      s.getMem (BitVec.ofNat 64 (240 + 8*i.val)) := by
  change ((((ShrincsVerifyEntry.prepare.res.toState s).setMem 16776304#64
    (a.extractLsb' 0 64)).setMem 16776312#64 (a.extractLsb' 64 64)).setMem
    16776320#64 (a.extractLsb' 128 64) |>.setMem
    16776328#64 (a.extractLsb' 192 64)).getMem _ = _
  have hp := prepared_word s i
  fin_cases i <;> simpa (disch := decide) only [MachineState.getMem_setMem_ne] using hp

theorem decoded_word (s : MachineState) (a : BitVec 256) (i : Fin 2) :
    (decoded s a).getMem (BitVec.ofNat 64 (240 + 8*i.val)) =
      s.getMem (BitVec.ofNat 64 (240 + 8*i.val)) := by
  have hc : readMem {} ⟨none, BitVec.ofNat 64 (240 + 8*i.val)⟩
      ShrincsVerifyDigest.decodeDigest.res.st.mem =
      some (.ld (.c (BitVec.ofNat 64 (240 + 8*i.val))), []) := by
    fin_cases i
    · exact congrArg (fun e => some (e, ([] : List Oblig))) decoded0
    · exact congrArg (fun e => some (e, ([] : List Oblig))) decoded1
  have h := Result.toState_getMem_of_read ShrincsVerifyDigest.decodeDigest.res (ShrincsVerifyDigest.afterDigest s a) hc
    (by simp [Oblig.all])
  change (decoded s a).getMem _ = (ShrincsVerifyDigest.afterDigest s a).getMem _ at h
  exact h.trans (after_word s a i)

theorem loaded_word (message : Message) (pk : PublicKey) (sig : Bytes 5776) (i : Fin 2) :
    (ShrincsLoadedInputs.loaded message pk sig).getMem (BitVec.ofNat 64 (240 + 8*i.val)) =
      sig.extractLsb' (128 + 64*i.val) 64 := by
  rw [ShrincsLoadedInputs.loaded_memory]
  have h := ShrincsLoading.written_value sig (i.val + 2)
    ((initialMachine.writeBytesAsWords 192#64 (bytes message)).writeBytesAsWords 160#64 (bytes pk)) 224 (by omega) (by decide)
  simpa [Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

theorem secret_words (message : Message) (pk : PublicKey) (sig : Bytes 5776) (a : BitVec 256) :
    (decoded (ShrincsLoadedInputs.loaded message pk sig) a).getMem 248#64 ++
      (decoded (ShrincsLoadedInputs.loaded message pk sig) a).getMem 240#64 =
        sig.extractLsb' 128 128 := by
  have h0 : (decoded (ShrincsLoadedInputs.loaded message pk sig) a).getMem 240#64 =
      sig.extractLsb' 128 64 := (decoded_word _ a ⟨0, by decide⟩).trans
        (loaded_word message pk sig ⟨0, by decide⟩)
  have h1 : (decoded (ShrincsLoadedInputs.loaded message pk sig) a).getMem 248#64 =
      sig.extractLsb' 192 64 := (decoded_word _ a ⟨1, by decide⟩).trans
        (loaded_word message pk sig ⟨1, by decide⟩)
  rw [h0, h1, BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)]

end ShrincsGolfCandidate.ShrincsForsLeafContext

#print axioms ShrincsGolfCandidate.ShrincsForsLeafContext.secret_words
