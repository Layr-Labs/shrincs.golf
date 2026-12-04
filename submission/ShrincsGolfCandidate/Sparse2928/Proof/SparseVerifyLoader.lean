/- The loader at the start of the verifier: from the transmitted 2,926-byte signature in memory
   it rebuilds the internal 2,928-byte wire and hands over to the original program. -/
import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyWireEntry
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSaltWire
namespace ShrincsGolfCandidate.Sparse2928.VerifyLoader
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon
set_option maxHeartbeats 800000
set_option maxRecDepth 14000
set_option exponentiation.threshold 30000

/-- Writing a byte buffer changes only the memory. -/
theorem writeBytes_shape (s : MachineState) (addr : Word) (data : List Byte) :
    s.writeBytesAsWords addr data = { s with mem := (s.writeBytesAsWords addr data).mem } := by
  cases data with
  | nil => rw [MachineState.writeBytesAsWords_nil]
  | cons b bs =>
    rw [MachineState.writeBytesAsWords.eq_2]
    exact writeBytes_shape _ _ _
termination_by data.length
decreasing_by simp only [List.length_drop, List.length_cons]; omega

/-- The machine before the signature is written: embedded data, message and public key. -/
abbrev base (m : Message) (pk : PublicKey) : MachineState := VerifyWireEntry.withKey m pk

/-- The memory image of a signature buffer written at offset 80. -/
abbrev signed (m : Message) (pk : PublicKey) {n : Nat} (w : Bytes n) : MachineState :=
  (base m pk).writeBytesAsWords (BitVec.ofNat 64 80) (bytes w)

private theorem word_at {n : Nat} (m : Message) (pk : PublicKey) (w : Bytes n) (a : Nat) (ha : a < 2^64)
    (small : 80 + 8 * n < 2^64) :
    (signed m pk w).getMem (BitVec.ofNat 64 a) =
      if 80 ≤ a ∧ (a - 80) % 8 = 0 ∧ a - 80 < n then w.extractLsb' (8 * (a - 80)) 64
      else (base m pk).getMem (BitVec.ofNat 64 a) := by
  have h := written_chunk (bytes w) (base m pk) 80 a (by rw [bytes_length]; exact small) ha
  rw [bytes_length] at h
  rw [h]
  split
  · rw [bytes_chunk]
  · rfl

/-- The memory that the loader leaves is the memory image of the rebuilt internal wire. -/
theorem widened_memory (m : Message) (pk : PublicKey) (w : Wire.Public) (a : Word) :
    (signed m pk (Wire.widen w)).getMem a =
      if a = 3000 then (signed m pk w).getMem 3000 ||| (((signed m pk w).getMem 88 >>> 48) <<< 48)
      else if a = 88 then ((signed m pk w).getMem 88 <<< 16) >>> 16
      else (signed m pk w).getMem a := by
  have last : (signed m pk w).getMem 3000 = w.extractLsb' 23360 64 :=
    (word_at m pk w 3000 (by decide) (by decide)).trans (if_pos (by decide))
  have nonce : (signed m pk w).getMem 88 = w.extractLsb' 64 64 :=
    (word_at m pk w 88 (by decide) (by decide)).trans (if_pos (by decide))
  obtain ⟨n, hn, rfl⟩ : ∃ n, n < 2^64 ∧ a = BitVec.ofNat 64 n :=
    ⟨a.toNat, a.isLt, BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt a.isLt])⟩
  have key (k : Nat) (hk : k < 2^64) : BitVec.ofNat 64 n = BitVec.ofNat 64 k ↔ n = k := by
    constructor
    · intro e
      have := congrArg BitVec.toNat e
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hk] at this
    · rintro rfl; rfl
  rw [word_at m pk (Wire.widen w) n hn (by decide)]
  by_cases h3000 : n = 3000
  · subst n
    have e : (BitVec.ofNat 64 3000 : Word) = 3000 := rfl
    rw [if_pos (by decide), if_pos e, last, nonce]
    exact Wire.widen_last_word w
  · have ne3000 : ¬ (BitVec.ofNat 64 n : Word) = 3000 := fun e => h3000 ((key 3000 (by decide)).mp e)
    rw [if_neg ne3000]
    by_cases h88 : n = 88
    · subst n
      have e : (BitVec.ofNat 64 88 : Word) = 88 := rfl
      rw [if_pos (by decide), if_pos e, nonce]
      exact Wire.widen_nonce_word w
    · have ne88 : ¬ (BitVec.ofNat 64 n : Word) = 88 := fun e => h88 ((key 88 (by decide)).mp e)
      rw [if_neg ne88, word_at m pk w n hn (by decide)]
      by_cases inside : 80 ≤ n ∧ (n - 80) % 8 = 0 ∧ n - 80 < 2926
      · rw [if_pos ⟨inside.1, inside.2.1, by omega⟩, if_pos inside]
        exact Wire.widen_other_word w (n - 80) inside.2.1 inside.2.2 (by omega) (by omega)
      · rw [if_neg inside, if_neg (fun h => inside ⟨h.1, h.2.1, by omega⟩)]

/-- The loader on a machine whose registers are all zero except the stack pointer: it is the
    hand-over state of any machine with the rebuilt memory and otherwise equal fields. Stated for
    abstract machines so that no signature bytes are unfolded. -/
theorem bridge (P I : MachineState)
    (regsP : P.regs = fun _ => 0) (regsI : I.regs = fun _ => 0)
    (code : P.code = I.code) (c1 : P.committed = I.committed) (c2 : P.publicValues = I.publicValues)
    (c3 : P.privateInput = I.privateInput) (c4 : P.inputBufBase = I.inputBufBase)
    (mem : ∀ a, I.getMem a = if a = 3000 then P.getMem 3000 ||| ((P.getMem 88 >>> 48) <<< 48)
        else if a = 88 then (P.getMem 88 <<< 16) >>> 16 else P.getMem a) :
    VerifyGuard.loader.res.toState (P.setReg .x2 0xfffe00) =
      ((I.setReg .x2 0xfffe00).setReg .x10 48).setPC 0x272c := by
  have hP := congrFun regsP
  have hI := congrFun regsI
  apply MachineState.ext'
  · funext r
    cases r <;> first
      | rfl
      | (show (0 : Word) = I.regs _; rw [hI])
      | (show P.regs _ = I.regs _; rw [hP, hI])
  · funext a
    show (if a = 3000 then P.getMem 3000 ||| ((P.getMem 88 >>> 48) <<< 48)
        else if a = 88 then (P.getMem 88 <<< 16) >>> 16 else P.getMem a) = I.getMem a
    exact (mem a).symm
  · exact code
  · rfl
  · exact c1
  · exact c2
  · exact c3
  · exact c4

theorem initial_shape (sub : Submission) (m : Message) (pk : PublicKey) (w : Bytes sub.sizes.signature)
    (img : sub.image .verify = Images.verifyImage) (lay : sub.layout = Images.layout) :
    initialState sub .verify (m,pk,w) = (signed m pk w).setReg .x2 0xfffe00 := by
  unfold initialState
  simp only [inputBuffers, List.foldl, img, lay]
  rfl

/-- From the contract's initial state on a transmitted signature, the loader reaches the state
    in which the original program starts on the internal wire. -/
theorem loaded_public (m : Message) (pk : PublicKey) (w : Wire.Public) :
    Steps Images.verifyImage (initialState Images.publicSubmission .verify (m,pk,w))
      VerifyGuard.loader.res.steps VerifyGuard.loader.res.cycles
      (VerifyWireEntry.loaded m pk (Wire.widen w)) := by
  have run := VerifyGuard.loader_steps (initialState Images.publicSubmission .verify (m,pk,w))
    (initialState_pc _ _ _)
  have x := writeBytes_shape (base m pk) (BitVec.ofNat 64 80) (bytes w)
  have y := writeBytes_shape (base m pk) (BitVec.ofNat 64 80) (bytes (Wire.widen w))
  have b0 := writeBytes_shape (VerifyWireEntry.withMsg m) 32 (bytes pk)
  have b1 := writeBytes_shape VerifyDecodeData.embedded 48 (bytes m)
  have b2 := writeBytes_shape initialMachine 0xfffe00 Images.verifyData
  have zero : (base m pk).regs = fun _ => 0 :=
    (congrArg MachineState.regs b0).trans ((congrArg MachineState.regs b1).trans (congrArg MachineState.regs b2))
  have same := bridge (signed m pk w) (signed m pk (Wire.widen w))
    ((congrArg MachineState.regs x).trans zero) ((congrArg MachineState.regs y).trans zero)
    ((congrArg MachineState.code x).trans (congrArg MachineState.code y).symm)
    ((congrArg MachineState.committed x).trans (congrArg MachineState.committed y).symm)
    ((congrArg MachineState.publicValues x).trans (congrArg MachineState.publicValues y).symm)
    ((congrArg MachineState.privateInput x).trans (congrArg MachineState.privateInput y).symm)
    ((congrArg MachineState.inputBufBase x).trans (congrArg MachineState.inputBufBase y).symm)
    (widened_memory m pk w)
  have begin : initialState Images.publicSubmission .verify (m,pk,w) = (signed m pk w).setReg .x2 0xfffe00 :=
    initial_shape Images.publicSubmission m pk w rfl rfl
  rw [begin] at run
  have run2 : Steps Images.verifyImage ((signed m pk w).setReg .x2 0xfffe00) VerifyGuard.loader.res.steps
      VerifyGuard.loader.res.cycles (VerifyGuard.loader.res.toState ((signed m pk w).setReg .x2 0xfffe00)) := run
  rw [same] at run2
  have target : VerifyWireEntry.loaded m pk (Wire.widen w) =
      (((signed m pk (Wire.widen w)).setReg .x2 0xfffe00).setReg .x10 48).setPC 0x272c := by
    change ((initialState Images.submission .verify (m,pk,Wire.widen w)).setReg .x10 48).setPC 0x272c = _
    rw [initial_shape Images.submission m pk (Wire.widen w) rfl rfl]
    rfl
  rw [begin, target]
  exact run2

theorem loader_cost : VerifyGuard.loader.res.steps = 15 ∧ VerifyGuard.loader.res.cycles = 15 := by
  decide +kernel

end ShrincsGolfCandidate.Sparse2928.VerifyLoader
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyLoader.loaded_public
