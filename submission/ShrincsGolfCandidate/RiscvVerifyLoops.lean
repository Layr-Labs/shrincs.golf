import ShrincsGolfCandidate.RiscvKeygenProof

/-!
# RV64I Verify Proof — Part 1: Input Bridges, Header Bridges, `verify_fors_loop`, `verify_wots_loop`

Establishes:
1. `OutsideVerifyScratch`: memory frame preserved throughout `verify`, keeping `msg`, `pk`, and
   all `4414` bytes of `sigBytes` untouched.
2. `initialState_verify`: maps `initialState submission .verify (msg, pk, sigBytes)` to
   `sig := decodeSig sigBytes` in memory.
3. `verify_fail_runs`: 2-step jump target at `v_fail` (`0x13b8`) halting with `a0 = 1`.
4. `verify_fors_loop`: `verifyPhase2[0..40]` (9 FORS trees) refining `Spec.verifyForsLoop`.
5. `verify_wots_loop`: `verifyPhase4[0..32]` (21 WOTS chains) refining `Spec.verifyWotsLoop`
   with exact step/cycle count parameterized by remaining chain steps (`621` when `wotsDigitSum d = 830`).
-/

namespace ShrincsGolfCandidate.RiscvVerifyLoops

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
  ShrincsGolfCandidate.Params ShrincsGolfCandidate.Queries ShrincsGolfCandidate.Spec
  ShrincsGolfCandidate.SpecCounts ShrincsGolfCandidate.RiscvAsm
  ShrincsGolfCandidate.RiscvHoare ShrincsGolfCandidate.RiscvStep
  ShrincsGolfCandidate.RiscvSubs1 ShrincsGolfCandidate.RiscvSubs2
  ShrincsGolfCandidate.RiscvPrograms ShrincsGolfCandidate.RiscvKeygenProof

/-! ### 1. Frame Predicate and Input State Lemmas -/

/-- Memory outside verify's scratch (`0x2000..0x2600`) and tiny 16B stack frame (`MEMORY_BYTES - 64..MEMORY_BYTES`). -/
abbrev OutsideVerifyScratch (a : Nat) : Prop :=
  Outside 0x2000 0x2600 a ∧ Outside (MEMORY_BYTES - 64) MEMORY_BYTES a

/-- Shorthand for the 64-byte query stored in `QBUF1` (`0x2000..0x2038`). -/
abbrev qbuf1Query (s : MachineState) : Query :=
  query1 (s.getMem 0x2000#64) (s.getMem 0x2008#64) (s.getMem 0x2010#64) (s.getMem 0x2018#64)
    (s.getMem 0x2020#64) (s.getMem 0x2028#64) (s.getMem 0x2030#64) (s.getMem 0x2038#64)

/-- Pack the 5 16-bit WOTS counters from the tail words at `4480` and `4488` into a 128-bit word. -/
def wctrPackOfWords (w550 w551 : Word) : Node :=
  mkNode ((w550 >>> 32) ||| (w551 <<< 32)) (w551 >>> 32)

/-- Memory invariant on `msg`, `pk`, and `sig := decodeSig sigBytes` held throughout `verify`. -/
structure VerifyInputsMem (msg : Message) (pk : PublicKey) (sigBytes : Bytes SIG_BYTES)
    (s : MachineState) : Prop where
  msg0 : s.getMem 32#64 = wordOf256 msg 0
  msg1 : s.getMem 40#64 = wordOf256 msg 1
  msg2 : s.getMem 48#64 = wordOf256 msg 2
  msg3 : s.getMem 56#64 = wordOf256 msg 3
  pk0  : s.getMem 64#64 = nodeLo pk
  pk1  : s.getMem 72#64 = nodeHi pk
  sigWord : ∀ w : Nat, w < 550 →
    s.getMem (BitVec.ofNat 64 (80 + 8 * w)) = sigBytes.extractLsb' (64 * w) 64
  tail0 : s.getMem 4480#64 = sigBytes.extractLsb' (64 * 550) 64
  tail1 : (s.getMem 4488#64).extractLsb' 0 48 = sigBytes.extractLsb' (64 * 551) 48

theorem VerifyInputsMem.of_memAgree {msg : Message} {pk : PublicKey} {sigBytes : Bytes SIG_BYTES}
    {s s' : MachineState} (h : VerifyInputsMem msg pk sigBytes s)
    (hag : MemAgree OutsideVerifyScratch s s') :
    VerifyInputsMem msg pk sigBytes s' := by
  have hlt : ∀ a : Nat, a < 4500 → OutsideVerifyScratch a := fun a ha =>
    ⟨by dsimp [Outside]; omega, by dsimp [Outside, MEMORY_BYTES]; omega⟩
  have heq : ∀ a : Nat, a < 4500 → s'.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a ha =>
    hag (BitVec.ofNat 64 a) (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hlt a ha)
  exact {
    msg0 := (heq 32 (by decide)).trans h.msg0
    msg1 := (heq 40 (by decide)).trans h.msg1
    msg2 := (heq 48 (by decide)).trans h.msg2
    msg3 := (heq 56 (by decide)).trans h.msg3
    pk0  := (heq 64 (by decide)).trans h.pk0
    pk1  := (heq 72 (by decide)).trans h.pk1
    sigWord := fun w hw => (heq (80 + 8 * w) (by omega)).trans (h.sigWord w hw)
    tail0 := (heq 4480 (by decide)).trans h.tail0
    tail1 := by rw [heq 4488 (by decide)]; exact h.tail1
  }

theorem VerifyInputsMem.sig_r {msg : Message} {pk : PublicKey} {sigBytes : Bytes SIG_BYTES}
    {s : MachineState} (h : VerifyInputsMem msg pk sigBytes s) :
    s.getMem 80#64 = nodeLo (decodeSig sigBytes).r ∧
    s.getMem 88#64 = nodeHi (decodeSig sigBytes).r := by
  have h0 := h.sigWord 0 (by decide)
  have h1 := h.sigWord 1 (by decide)
  simp only [decodeSig, readNodeAtWord, nodeLo_mkNode, nodeHi_mkNode]
  exact ⟨h0, h1⟩

theorem VerifyInputsMem.sig_forsSk {msg : Message} {pk : PublicKey} {sigBytes : Bytes SIG_BYTES}
    {s : MachineState} (h : VerifyInputsMem msg pk sigBytes s) (t : Fin FORS_TREES) :
    s.getMem (BitVec.ofNat 64 (96 + 224 * t.val)) = nodeLo ((decodeSig sigBytes).forsSk t) ∧
    s.getMem (BitVec.ofNat 64 (96 + 224 * t.val + 8)) = nodeHi ((decodeSig sigBytes).forsSk t) := by
  have ht := t.isLt; dsimp [FORS_TREES] at ht
  have h0 := h.sigWord (2 + 28 * t.val) (by omega)
  have h1 := h.sigWord (2 + 28 * t.val + 1) (by omega)
  simp only [decodeSig, readNodeAtWord, nodeLo_mkNode, nodeHi_mkNode]
  exact ⟨by simpa [show 80 + 8 * (2 + 28 * t.val) = 96 + 224 * t.val by omega] using h0,
         by simpa [show 80 + 8 * (2 + 28 * t.val + 1) = 96 + 224 * t.val + 8 by omega] using h1⟩

theorem VerifyInputsMem.sig_forsAuth {msg : Message} {pk : PublicKey} {sigBytes : Bytes SIG_BYTES}
    {s : MachineState} (h : VerifyInputsMem msg pk sigBytes s) (t : Fin FORS_TREES) (i : Fin FORS_HEIGHT) :
    s.getMem (BitVec.ofNat 64 (96 + 224 * t.val + 16 + 16 * i.val)) = nodeLo ((decodeSig sigBytes).forsAuth t i) ∧
    s.getMem (BitVec.ofNat 64 (96 + 224 * t.val + 16 + 16 * i.val + 8)) = nodeHi ((decodeSig sigBytes).forsAuth t i) := by
  have ht := t.isLt; have hi := i.isLt; dsimp [FORS_TREES, FORS_HEIGHT] at ht hi
  have h0 := h.sigWord (2 + 28 * t.val + 2 + 2 * i.val) (by omega)
  have h1 := h.sigWord (2 + 28 * t.val + 2 + 2 * i.val + 1) (by omega)
  simp only [decodeSig, readNodeAtWord, nodeLo_mkNode, nodeHi_mkNode]
  exact ⟨by simpa [show 80 + 8 * (2 + 28 * t.val + 2 + 2 * i.val) = 96 + 224 * t.val + 16 + 16 * i.val by omega] using h0,
         by simpa [show 80 + 8 * (2 + 28 * t.val + 2 + 2 * i.val + 1) = 96 + 224 * t.val + 16 + 16 * i.val + 8 by omega] using h1⟩

theorem VerifyInputsMem.sig_wotsSig {msg : Message} {pk : PublicKey} {sigBytes : Bytes SIG_BYTES}
    {s : MachineState} (h : VerifyInputsMem msg pk sigBytes s) (l : Fin HT_LAYERS) (j : Fin WOTS_LEN) :
    s.getMem (BitVec.ofNat 64 (2112 + 480 * l.val + 16 * j.val)) = nodeLo ((decodeSig sigBytes).wotsSig l j) ∧
    s.getMem (BitVec.ofNat 64 (2112 + 480 * l.val + 16 * j.val + 8)) = nodeHi ((decodeSig sigBytes).wotsSig l j) := by
  have hl := l.isLt; have hj := j.isLt; dsimp [HT_LAYERS, WOTS_LEN] at hl hj
  have h0 := h.sigWord (254 + 60 * l.val + 2 * j.val) (by omega)
  have h1 := h.sigWord (254 + 60 * l.val + 2 * j.val + 1) (by omega)
  simp only [decodeSig, readNodeAtWord, nodeLo_mkNode, nodeHi_mkNode]
  exact ⟨by simpa [show 80 + 8 * (254 + 60 * l.val + 2 * j.val) = 2112 + 480 * l.val + 16 * j.val by omega] using h0,
         by simpa [show 80 + 8 * (254 + 60 * l.val + 2 * j.val + 1) = 2112 + 480 * l.val + 16 * j.val + 8 by omega] using h1⟩

theorem VerifyInputsMem.sig_htAuth {msg : Message} {pk : PublicKey} {sigBytes : Bytes SIG_BYTES}
    {s : MachineState} (h : VerifyInputsMem msg pk sigBytes s) (l : Fin HT_LAYERS) (i : Fin (layerHp l.val)) :
    s.getMem (BitVec.ofNat 64 (2112 + 480 * l.val + 336 + 16 * i.val)) = nodeLo ((decodeSig sigBytes).htAuth l i) ∧
    s.getMem (BitVec.ofNat 64 (2112 + 480 * l.val + 336 + 16 * i.val + 8)) = nodeHi ((decodeSig sigBytes).htAuth l i) := by
  have hl := l.isLt; have hi := i.isLt; dsimp [HT_LAYERS] at hl
  have hhp : layerHp l.val ≤ 9 := by unfold layerHp; split_ifs <;> omega
  have h0 := h.sigWord (254 + 60 * l.val + 42 + 2 * i.val) (by unfold layerHp at hi; split_ifs at hi <;> omega)
  have h1 := h.sigWord (254 + 60 * l.val + 42 + 2 * i.val + 1) (by unfold layerHp at hi; split_ifs at hi <;> omega)
  simp only [decodeSig, readNodeAtWord, nodeLo_mkNode, nodeHi_mkNode]
  exact ⟨by simpa [show 80 + 8 * (254 + 60 * l.val + 42 + 2 * i.val) = 2112 + 480 * l.val + 336 + 16 * i.val by omega] using h0,
         by simpa [show 80 + 8 * (254 + 60 * l.val + 42 + 2 * i.val + 1) = 2112 + 480 * l.val + 336 + 16 * i.val + 8 by omega] using h1⟩

theorem VerifyInputsMem.gCtr_hdr {msg : Message} {pk : PublicKey} {sigBytes : Bytes SIG_BYTES}
    {s : MachineState} (h : VerifyInputsMem msg pk sigBytes s) :
    ((s.getMem 4480#64 <<< 32) ||| BitVec.ofNat 64 4) = hdr0 4 0 0 (decodeSig sigBytes).gCtr.toNat := by
  rw [h.tail0, hdr0_eq_or 4 0 0 (decodeSig sigBytes).gCtr.toNat (by decide) (by decide) (by decide) (decodeSig sigBytes).gCtr.isLt]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [decodeSig, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and, Nat.zero_testBit, Bool.and_false, Bool.or_false]
  by_cases h32 : i < 32
  · simp [h32]
  · have h4 : (4 : Nat).testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 4 < 2 ^ 32) (Nat.pow_le_pow_right (by decide) (by omega)))
    simp only [h32, h4, show i - 32 < 64 by omega, decide_true, Bool.true_and, Bool.false_or,
      BitVec.getLsbD, BitVec.extractLsb'_toNat, show 64 * 550 + (i - 32) = 8 * 4400 + (i - 32) by omega]
    rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    simp [show i - 32 < 32 by omega, show 35200 + (i - 32) = 8 * 4400 + (i - 32) by omega]

theorem wctrPack_extract {msg : Message} {pk : PublicKey} {sigBytes : Bytes SIG_BYTES}
    {s : MachineState} (h : VerifyInputsMem msg pk sigBytes s) (l : Fin HT_LAYERS) :
    ((nodeLo (wctrPackOfWords (s.getMem 4480#64) (s.getMem 4488#64) >>> (16 * l.val))) <<< 48) >>> 48 =
      BitVec.ofNat 64 ((decodeSig sigBytes).wctr l).toNat := by
  have hl := l.isLt; dsimp [HT_LAYERS] at hl
  have h550 := h.tail0
  have h551 := h.tail1
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [wctrPackOfWords, decodeSig, nodeLo, mkNode, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNat,
    hi, decide_true, Bool.true_and, Nat.zero_add]
  by_cases h16 : i < 16
  · simp only [show 48 + i < 64 by omega, show 48 + i - 48 = i by omega,
      show ¬ (48 + i < 48) by omega, show i < 64 by omega, decide_true, Bool.true_and]
    rw [BitVec.getLsbD_append]
    change _ = (sigBytes.extractLsb' (8 * (4404 + 2 * l.val)) 16).getLsbD i
    rw [BitVec.getLsbD_extractLsb', decide_eq_true h16, Bool.true_and]
    rcases (show l.val = 0 ∨ l.val = 1 ∨ l.val = 2 ∨ l.val = 3 ∨ l.val = 4 by omega) with
      h0 | h1 | h2 | h3 | h4
    · simp only [h0, Nat.mul_zero, Nat.zero_add, show i < 64 by omega, ↓reduceIte,
        BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
        show 32 + i < 64 by omega, show i < 32 by omega, h550, BitVec.getLsbD_extractLsb',
        decide_true, Bool.true_and, Bool.not_true, Bool.false_and, Bool.or_false]
      exact congrArg sigBytes.getLsbD (by omega)
    · simp only [h1, show 16 * 1 + i < 64 by omega, ↓reduceIte,
        BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
        show 32 + (16 * 1 + i) < 64 by omega, show 16 * 1 + i < 32 by omega, h550,
        BitVec.getLsbD_extractLsb', decide_true, Bool.true_and, Bool.not_true, Bool.false_and, Bool.or_false]
      exact congrArg sigBytes.getLsbD (by omega)
    · have hbit := congrArg (fun x : BitVec 48 => x.getLsbD i) h551
      simp only [BitVec.getLsbD_extractLsb', show i < 48 by omega, decide_true, Bool.true_and, Nat.zero_add] at hbit
      simp only [h2, show 16 * 2 + i < 64 by omega, ↓reduceIte,
        BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
        show ¬ (16 * 2 + i < 32) by omega, show 16 * 2 + i - 32 = i by omega,
        BitVec.getLsbD_of_ge (s.getMem 4480#64) (32 + (16 * 2 + i)) (by omega),
        decide_false, decide_true, Bool.not_false, Bool.true_and, Bool.false_or, hbit]
    · have hbit := congrArg (fun x : BitVec 48 => x.getLsbD (16 + i)) h551
      simp only [BitVec.getLsbD_extractLsb', show 16 + i < 48 by omega, decide_true, Bool.true_and, Nat.zero_add] at hbit
      simp only [h3, show 16 * 3 + i < 64 by omega, ↓reduceIte,
        BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
        show ¬ (16 * 3 + i < 32) by omega, show 16 * 3 + i - 32 = 16 + i by omega, show 16 + i < 64 by omega,
        BitVec.getLsbD_of_ge (s.getMem 4480#64) (32 + (16 * 3 + i)) (by omega),
        decide_false, decide_true, Bool.false_and, Bool.not_false, Bool.true_and, Bool.false_or, hbit]
      exact congrArg sigBytes.getLsbD (by omega)
    · have hbit := congrArg (fun x : BitVec 48 => x.getLsbD (32 + i)) h551
      simp only [BitVec.getLsbD_extractLsb', show 32 + i < 48 by omega, decide_true, Bool.true_and, Nat.zero_add] at hbit
      simp only [h4, show ¬ (16 * 4 + i < 64) by omega, ↓reduceIte,
        BitVec.getLsbD_ushiftRight, show 16 * 4 + i - 64 = i by omega,
        show 32 + i < 64 by omega, decide_true, Bool.true_and, hbit]
      exact congrArg sigBytes.getLsbD (by omega)
  · simp only [show ¬ (48 + i < 64) by omega, decide_false, Bool.false_and, BitVec.extractLsb'_toNat]
    rw [Nat.testBit_mod_two_pow]
    simp [h16]

theorem initialState_verify (msg : Message) (pk : PublicKey) (sigBytes : Bytes SIG_BYTES) :
    let s0 := initialState submission .verify (msg, pk, sigBytes)
    s0.pc = 0x1000#64 ∧
    s0.getReg rSp = BitVec.ofNat 64 MEMORY_BYTES ∧
    VerifyInputsMem msg pk sigBytes s0 := by
  dsimp only [initialState, submission, candidateLayout, candidateSizes, inputBuffers, List.foldl]
  rw [dataBase_verify]
  have hnil : Riscv.initialMachine.writeBytesAsWords (BitVec.ofNat 64 MEMORY_BYTES) verifyImage.data =
      Riscv.initialMachine := by simp [verifyImage, assemble]
  rw [hnil]
  set sA := Riscv.initialMachine.writeBytesAsWords 32#64 (bytes msg)
  set sB := sA.writeBytesAsWords 64#64 (bytes pk)
  set sC := sB.writeBytesAsWords 80#64 (bytes sigBytes)
  have hlen_msg : (bytes msg).length = 32 := by simp [bytes]
  have hlen_pk  : (bytes pk).length = 16 := by simp [bytes]
  have hlen_sig : (bytes sigBytes).length = SIG_BYTES := by simp [bytes]
  have hC_out : ∀ a : Nat, a < 80 → sC.getMem (BitVec.ofNat 64 a) = sB.getMem (BitVec.ofNat 64 a) := fun a ha =>
    writeBytesAsWords_getMem_out sB 80 (bytes sigBytes) (BitVec.ofNat 64 a)
      (by rw [hlen_sig]; dsimp [SIG_BYTES]; decide)
      (Or.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))
  have hB_out : ∀ a : Nat, a < 64 → sB.getMem (BitVec.ofNat 64 a) = sA.getMem (BitVec.ofNat 64 a) := fun a ha =>
    writeBytesAsWords_getMem_out sA 64 (bytes pk) (BitVec.ofNat 64 a)
      (by rw [hlen_pk]; decide)
      (Or.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))
  refine ⟨by simp [sC, sB, sA, Riscv.initialMachine], by simp [MachineState.getReg_setReg_eq], ?_⟩
  refine {
    msg0 := by
      simp only [MachineState.getMem_setReg]; rw [hC_out 32 (by decide), hB_out 32 (by decide)]
      simpa [wordOf256] using writeBytesAsWords_bytes_full Riscv.initialMachine 32 msg 0 (by decide) (by decide)
    msg1 := by
      simp only [MachineState.getMem_setReg]; rw [hC_out 40 (by decide), hB_out 40 (by decide)]
      simpa [wordOf256] using writeBytesAsWords_bytes_full Riscv.initialMachine 32 msg 1 (by decide) (by decide)
    msg2 := by
      simp only [MachineState.getMem_setReg]; rw [hC_out 48 (by decide), hB_out 48 (by decide)]
      simpa [wordOf256] using writeBytesAsWords_bytes_full Riscv.initialMachine 32 msg 2 (by decide) (by decide)
    msg3 := by
      simp only [MachineState.getMem_setReg]; rw [hC_out 56 (by decide), hB_out 56 (by decide)]
      simpa [wordOf256] using writeBytesAsWords_bytes_full Riscv.initialMachine 32 msg 3 (by decide) (by decide)
    pk0 := by
      simp only [MachineState.getMem_setReg]; rw [hC_out 64 (by decide)]
      simpa [nodeLo] using writeBytesAsWords_bytes_full sA 64 pk 0 (by decide) (by decide)
    pk1 := by
      simp only [MachineState.getMem_setReg]; rw [hC_out 72 (by decide)]
      simpa [nodeHi] using writeBytesAsWords_bytes_full sA 64 pk 1 (by decide) (by decide)
    sigWord := fun w hw => by
      simp only [MachineState.getMem_setReg]
      exact writeBytesAsWords_bytes_full sB 80 sigBytes w (by dsimp [SIG_BYTES]; omega) (by dsimp [SIG_BYTES]; omega)
    tail0 := by
      simp only [MachineState.getMem_setReg]
      simpa using writeBytesAsWords_bytes_full sB 80 sigBytes 550 (by dsimp [SIG_BYTES]; decide) (by dsimp [SIG_BYTES]; decide)
    tail1 := by
      simp only [MachineState.getMem_setReg]
      simpa using writeBytesAsWords_bytes_partial sB 80 sigBytes 551 6
        (by dsimp [SIG_BYTES]; decide) (by dsimp [SIG_BYTES]; decide) (by decide) (by dsimp [SIG_BYTES]; decide)
  }

/-! ### 2. Bitwise / Header / Arithmetic Bridges for `verify` -/

theorem hdr0_forsLeaf_eq (t leaf0 idx : Nat) (ht : t < FORS_TREES) (hl0 : leaf0 < 512) (hidx : idx < 8192) :
    (((BitVec.ofNat 64 (t * 512 + leaf0) <<< 16) ||| (BitVec.ofNat 64 idx <<< 32)) ||| BitVec.ofNat 64 6) =
      hdr0 6 0 (t * 512 + leaf0) idx := by
  dsimp [FORS_TREES] at ht
  rw [hdr0_eq_or 6 0 (t * 512 + leaf0) idx (by decide) (by decide) (by omega) (by omega)]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
    hi, decide_true, Bool.true_and, Nat.zero_testBit, Bool.and_false, Bool.or_false]
  cases ((6 : Nat).testBit i) <;>
    cases (!decide (i < 16) && (decide (i - 16 < 64) && (t * 512 + leaf0).testBit (i - 16))) <;>
    cases (!decide (i < 32) && (decide (i - 32 < 64) && idx.testBit (i - 32))) <;> rfl

theorem qForsNode_hdr_bridge (tree0 leaf0 t : Nat) (ht0 : tree0 < 2 ^ 64) (hl0 : leaf0 < 512) (ht : t < FORS_TREES) :
    ∀ (lvl ix : Nat) (l r : Node), 1 ≤ lvl → lvl < 64 → ix < 2 ^ 32 →
      query1 ((((BitVec.ofNat 64 (t * 512 + leaf0) <<< 16) ||| BitVec.ofNat 64 7) |||
        (BitVec.ofNat 64 lvl <<< 8)) ||| (BitVec.ofNat 64 ix <<< 32))
        (BitVec.ofNat 64 tree0) (nodeLo l) (nodeHi l) (nodeLo r) (nodeHi r) 0#64 0#64 =
      qForsNode tree0 leaf0 t lvl ix l r := by
  dsimp [FORS_TREES] at ht
  intro lvl ix l r _ hlvl hix
  unfold qForsNode
  congr 1
  rw [hdr0_eq_or 7 lvl (t * 512 + leaf0) ix (by decide) (by omega) (by omega) hix]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
    hi, decide_true, Bool.true_and]
  cases ((7 : Nat).testBit i) <;>
    cases (!decide (i < 8) && (decide (i - 8 < 64) && lvl.testBit (i - 8))) <;>
    cases (!decide (i < 16) && (decide (i - 16 < 64) && (t * 512 + leaf0).testBit (i - 16))) <;>
    cases (!decide (i < 32) && (decide (i - 32 < 64) && ix.testBit (i - 32))) <;> rfl

theorem hdr0_forsCompress_eq (leaf0 : Nat) (hl0 : leaf0 < 512) :
    ((BitVec.ofNat 64 leaf0 <<< 16) ||| BitVec.ofNat 64 8) = hdr0 8 0 leaf0 0 := by
  rw [hdr0_eq_or 8 0 leaf0 0 (by decide) (by decide) (by omega) (by decide)]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
    hi, decide_true, Bool.true_and, Nat.zero_testBit, Bool.and_false, Bool.or_false]
  cases ((8 : Nat).testBit i) <;>
    cases (!decide (i < 16) && (decide (i - 16 < 64) && leaf0.testBit (i - 16))) <;> rfl

theorem hdr0_wotsDigest_eq (l leaf wctr : Nat) (hl : l < 256) (hleaf : leaf < 65536) (hw : wctr < 2 ^ 32) :
    ((((BitVec.ofNat 64 l <<< 8) ||| (BitVec.ofNat 64 leaf <<< 16)) ||| (BitVec.ofNat 64 wctr <<< 32)) |||
      BitVec.ofNat 64 5) = hdr0 5 l leaf wctr := by
  rw [hdr0_eq_or 5 l leaf wctr (by decide) hl hleaf hw]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
    hi, decide_true, Bool.true_and]
  cases ((5 : Nat).testBit i) <;>
    cases (!decide (i < 8) && (decide (i - 8 < 64) && l.testBit (i - 8))) <;>
    cases (!decide (i < 16) && (decide (i - 16 < 64) && leaf.testBit (i - 16))) <;>
    cases (!decide (i < 32) && (decide (i - 32 < 64) && wctr.testBit (i - 32))) <;> rfl

theorem hdr0_wotsChain_base_eq (l leaf j : Nat) (hl : l < 256) (hleaf : leaf < 65536) (hj : j < WOTS_LEN) :
    ((((BitVec.ofNat 64 l <<< 8) ||| (BitVec.ofNat 64 leaf <<< 16)) ||| (BitVec.ofNat 64 j <<< 40)) |||
      BitVec.ofNat 64 9) = hdr0 9 l leaf (j * 256) := by
  dsimp [WOTS_LEN] at hj
  have h1 := hdr0_ll_wotsChain_or l leaf j hl hleaf (by omega)
  rw [← h1]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
    hi, decide_true, Bool.true_and]
  cases ((9 : Nat).testBit i) <;>
    cases (!decide (i < 8) && (decide (i - 8 < 64) && l.testBit (i - 8))) <;>
    cases (!decide (i < 16) && (decide (i - 16 < 64) && leaf.testBit (i - 16))) <;>
    cases (!decide (i < 40) && (decide (i - 40 < 64) && j.testBit (i - 40))) <;> rfl

theorem qXmssNode_hdr_or_bridge (l tree : Nat) (hl : l < 256) (_ht : tree < 2 ^ 64) :
    ∀ (lvl ix : Nat) (lt rt : Node), 1 ≤ lvl → lvl < 64 → ix < 2 ^ 32 →
      query1 ((((BitVec.ofNat 64 l <<< 8) ||| BitVec.ofNat 64 11) ||| (BitVec.ofNat 64 lvl <<< 16)) |||
        (BitVec.ofNat 64 ix <<< 32))
        (BitVec.ofNat 64 tree) (nodeLo lt) (nodeHi lt) (nodeLo rt) (nodeHi rt) 0#64 0#64 =
      qXmssNode l tree lvl ix lt rt := by
  intro lvl ix lt rt _ hlvl hix
  unfold qXmssNode
  congr 1
  rw [hdr0_eq_or 11 l lvl ix (by decide) hl (by omega) hix]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
    hi, decide_true, Bool.true_and]
  cases ((11 : Nat).testBit i) <;>
    cases (!decide (i < 8) && (decide (i - 8 < 64) && l.testBit (i - 8))) <;>
    cases (!decide (i < 16) && (decide (i - 16 < 64) && lvl.testBit (i - 16))) <;>
    cases (!decide (i < 32) && (decide (i - 32 < 64) && ix.testBit (i - 32))) <;> rfl

/-- Total remaining WOTS chain steps from index `j` to `20`. -/
def wotsRemSteps (d : Node) (j : Nat) : Nat :=
  ∑ k : Fin WOTS_LEN, if j ≤ k.val then wotsMaxDigit k.val - wotsDigit d k.val else 0

theorem wotsRemSteps_zero_of_target (d : Node) (h : wotsDigitSum d = WOTS_TARGET) :
    wotsRemSteps d 0 = 621 := by
  unfold wotsRemSteps
  have h0 : ∀ k : Fin WOTS_LEN, (if 0 ≤ k.val then wotsMaxDigit k.val - wotsDigit d k.val else 0) =
      wotsMaxDigit k.val - wotsDigit d k.val := fun k => if_pos (Nat.zero_le _)
  simp only [h0]
  have hle : ∀ k ∈ (Finset.univ : Finset (Fin WOTS_LEN)), wotsDigit d k.val ≤ wotsMaxDigit k.val :=
    fun k _ => wotsDigit_le_max d k.val
  have hadd : (∑ k : Fin WOTS_LEN, (wotsMaxDigit k.val - wotsDigit d k.val)) +
      (∑ k : Fin WOTS_LEN, wotsDigit d k.val) = ∑ k : Fin WOTS_LEN, wotsMaxDigit k.val := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => Nat.sub_add_cancel (wotsDigit_le_max d k.val)
  have hmax_sum : (∑ k : Fin WOTS_LEN, wotsMaxDigit k.val) = 1451 := by decide
  change _ + wotsDigitSum d = 1451 at hadd
  rw [h] at hadd
  dsimp [WOTS_TARGET] at hadd
  omega

theorem wotsRemSteps_step (d : Node) (j : Nat) (hj : j < WOTS_LEN) :
    wotsRemSteps d j = (wotsMaxDigit j - wotsDigit d j) + wotsRemSteps d (j + 1) := by
  unfold wotsRemSteps
  have hsplit : ∀ k : Fin WOTS_LEN,
      (if j ≤ k.val then wotsMaxDigit k.val - wotsDigit d k.val else 0) =
      (if k = ⟨j, hj⟩ then wotsMaxDigit j - wotsDigit d j else 0) +
      (if j + 1 ≤ k.val then wotsMaxDigit k.val - wotsDigit d k.val else 0) := by
    intro k
    by_cases heq : k = ⟨j, hj⟩
    · subst heq; simp
    · have hne : k.val ≠ j := fun h => heq (Fin.ext h)
      by_cases hlt : j ≤ k.val
      · have hge : j + 1 ≤ k.val := by omega
        simp [heq, hlt, hge]
      · have hnge : ¬ (j + 1 ≤ k.val) := by omega
        simp [heq, hlt, hnge]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

theorem wotsRemSteps_21 (d : Node) : wotsRemSteps d WOTS_LEN = 0 := by
  unfold wotsRemSteps
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [if_neg (by omega)]

/-! ### 3. `verify_fail_runs` (`v_fail` at `0x1324 + 4*37 = 0x13b8`) -/

theorem verify_fail_runs {s : MachineState} (hpc : s.pc = BitVec.ofNat 64 (0x1324 + 4 * 37)) :
    RunsP verifyImage s (pure false)
      (fun ok s' =>
        fetch verifyImage s' = some (.base .ECALL) ∧
        s'.getReg .x5 = 1#64 ∧
        (s'.getReg .x10 = 0#64 ↔ ok = true))
      2 2 := by
  refine RunsP.step_alu codeAt_verify_p5 (k := 37) rfl hpc (by decide) trivial (by decide) rfl ?_
  set s38 := execInstrBr s (.ADDI rT0 rZero (imm12 1))
  have hs38_pc : s38.pc = BitVec.ofNat 64 (0x1324 + 4 * 38) := by
    simp only [s38, execInstrBr, hpc, pc_setPC, bv64_add_4_mul 0x1324 37 (by decide)]
  refine RunsP.step_alu codeAt_verify_p5 (k := 38) rfl hs38_pc (by decide) trivial (by decide) rfl ?_
  set s39 := execInstrBr s38 (.ADDI rA0 rZero (imm12 1))
  have hs39_pc : s39.pc = BitVec.ofNat 64 (0x1324 + 4 * 39) := by
    simp only [s39, execInstrBr, hs38_pc, pc_setPC, bv64_add_4_mul 0x1324 38 (by decide)]
  refine RunsP.ret ⟨?_, ?_, ?_⟩
  · exact fetch_of_codeAt_opt codeAt_verify_p5 (k := 39) rfl hs39_pc (by decide)
  · simp only [s39, s38, execInstrBr, MachineState.getReg_setPC,
      reg_ne_get (show rA0 ≠ rT0 by decide), reg_eq_get (show rT0 ≠ .x0 by decide),
      getReg_x0, bv64_zero_imm12 1 (by decide)]
  · simp only [s39, execInstrBr, MachineState.getReg_setPC,
      reg_eq_get (show rA0 ≠ .x0 by decide), getReg_x0, bv64_zero_imm12 1 (by decide)]
    decide

/-! ### 4. `verify_fors_loop` (`verifyPhase2[0..40]`, base `0x10e0`) -/

def VF_FORS_ITER_STEPS : Nat := 24 + 6 + 11 + (9 + 22 * FORS_HEIGHT) + 6
def VF_FORS_ITER_CYCS  : Nat := 24 + (5 + ORACLE_QUERY_RISCV_CYCLES) + 11 + (9 + (21 + ORACLE_QUERY_RISCV_CYCLES) * FORS_HEIGHT) + 6

set_option maxHeartbeats 1200000 in
theorem verify_fors_loop (msg : Message) (pk : PublicKey) (sigBytes : Bytes SIG_BYTES)
    (dig : BitVec 256) (tree0 leaf0 : Nat) (ht0 : tree0 < 2 ^ 64) (hl0 : leaf0 < 512) :
    ∀ (rem t : Nat) (_hrem : 0 < rem) (_hsum : t + rem = FORS_TREES)
      (roots : Fin FORS_TREES → Node) (s : MachineState),
      s.pc = BitVec.ofNat 64 (0x10e0 + 4 * 0) →
      s.getReg rGp = BitVec.ofNat 64 GP_BASE →
      s.getReg rS2 = BitVec.ofNat 64 (96 + 224 * t) →
      s.getReg rS3 = BitVec.ofNat 64 tree0 →
      s.getReg rS4 = BitVec.ofNat 64 leaf0 →
      s.getReg rS5 = BitVec.ofNat 64 t →
      s.getReg rS6 = BitVec.ofNat 64 (0x2410 + 16 * t) →
      s.getReg rS7 = nodeLo (((dig >>> 60).extractLsb' 0 128) >>> (13 * t)) →
      s.getReg rS8 = nodeHi (((dig >>> 60).extractLsb' 0 128) >>> (13 * t)) →
      VerifyInputsMem msg pk sigBytes s →
      (∀ i : Fin FORS_TREES, i.val < t →
        s.getMem (BitVec.ofNat 64 (0x2410 + 16 * i.val)) = nodeLo (roots i) ∧
        s.getMem (BitVec.ofNat 64 (0x2410 + 16 * i.val + 8)) = nodeHi (roots i)) →
      RunsP verifyImage s
        (verifyForsLoop dig tree0 leaf0 (decodeSig sigBytes) rem t roots)
        (fun res s' =>
          s'.pc = BitVec.ofNat 64 (0x10e0 + 4 * 41) ∧
          s'.getReg rGp = BitVec.ofNat 64 GP_BASE ∧
          s'.getReg rS2 = BitVec.ofNat 64 2112 ∧
          s'.getReg rS3 = BitVec.ofNat 64 tree0 ∧
          s'.getReg rS4 = BitVec.ofNat 64 leaf0 ∧
          (∀ r, r = rSp ∨ r = rS9 ∨ r = rS11 → s'.getReg r = s.getReg r) ∧
          (∀ i : Fin FORS_TREES,
            s'.getMem (BitVec.ofNat 64 (0x2410 + 16 * i.val)) = nodeLo (res i) ∧
            s'.getMem (BitVec.ofNat 64 (0x2410 + 16 * i.val + 8)) = nodeHi (res i)) ∧
          MemAgree OutsideVerifyScratch s s')
        (rem * VF_FORS_ITER_STEPS) (rem * VF_FORS_ITER_CYCS) := by
  intro rem
  induction rem with
  | zero => intro _ hrem; omega
  | succ k ih =>
    intro t _ hsum roots s hpc hgp hs2 hs3 hs4 hs5 hs6 hs7 hs8 hvin hroots
    have ht_lt : t < FORS_TREES := by dsimp [FORS_TREES] at hsum ⊢; omega
    set sig := decodeSig sigBytes
    set idx := digestForsIdx dig t
    have hidx_lt : idx < 8192 := by unfold idx digestForsIdx FORS_HEIGHT; exact Nat.mod_lt _ (by decide)
    have hbd_f : 0x2000 + 8 ≤ MEMORY_BYTES ∧ 0x2008 + 8 ≤ MEMORY_BYTES ∧
        0x2010 + 8 ≤ MEMORY_BYTES ∧ 0x2018 + 8 ≤ MEMORY_BYTES ∧
        0x2020 + 8 ≤ MEMORY_BYTES ∧ 0x2028 + 8 ≤ MEMORY_BYTES ∧
        0x2030 + 8 ≤ MEMORY_BYTES ∧ 0x2038 + 8 ≤ MEMORY_BYTES ∧
        0x2040 + 8 ≤ MEMORY_BYTES ∧ 0x2048 + 8 ≤ MEMORY_BYTES ∧
        (96 + 224 * t) + 8 ≤ MEMORY_BYTES ∧ (96 + 224 * t + 8) + 8 ≤ MEMORY_BYTES ∧
        (0x2410 + 16 * t) + 8 ≤ MEMORY_BYTES ∧ (0x2410 + 16 * t + 8) + 8 ≤ MEMORY_BYTES := by
      dsimp [MEMORY_BYTES, FORS_TREES] at ht_lt ⊢; omega
    -- Unfold 1 step of `verifyForsLoop`
    have hspec :
        verifyForsLoop dig tree0 leaf0 sig (k + 1) t roots =
        (queryH (qForsLeaf tree0 leaf0 t idx (sig.forsSk ⟨t, ht_lt⟩)) >>= fun ans =>
          merkleClimb (qForsNode tree0 leaf0 t) FORS_HEIGHT 0 (hashLoNode ans) idx (sig.forsAuth ⟨t, ht_lt⟩) >>= fun tRoot =>
            verifyForsLoop dig tree0 leaf0 sig k (t + 1) (Function.update roots ⟨t, ht_lt⟩ tRoot)) := by
      conv_lhs => unfold verifyForsLoop
      rw [dif_pos ht_lt]
      simp only [hashNode, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def, idx]
    rw [hspec]
    rw [show (k + 1) * VF_FORS_ITER_STEPS =
          (24 + (6 + (11 + ((9 + 22 * FORS_HEIGHT) + (6 + k * VF_FORS_ITER_STEPS))))) by
            rw [Nat.add_mul, Nat.one_mul]; dsimp [VF_FORS_ITER_STEPS]; omega,
        show (k + 1) * VF_FORS_ITER_CYCS =
          (24 + ((5 + ORACLE_QUERY_RISCV_CYCLES) + (11 + ((9 + (21 + ORACLE_QUERY_RISCV_CYCLES) * FORS_HEIGHT) + (6 + k * VF_FORS_ITER_CYCS))))) by
            rw [Nat.add_mul, Nat.one_mul]; dsimp [VF_FORS_ITER_CYCS]; omega]
    -- [0..23] (24 steps) -> JAL subHash1 (`0x13c4`)
    rw [show 24 + (6 + (11 + ((9 + 22 * FORS_HEIGHT) + (6 + k * VF_FORS_ITER_STEPS)))) =
          ((((((((((((((((((((((((6 + (11 + ((9 + 22 * FORS_HEIGHT) + (6 + k * VF_FORS_ITER_STEPS)))) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1 by omega,
        show 24 + ((5 + ORACLE_QUERY_RISCV_CYCLES) + (11 + ((9 + (21 + ORACLE_QUERY_RISCV_CYCLES) * FORS_HEIGHT) + (6 + k * VF_FORS_ITER_CYCS)))) =
          (((((((((((((((((((((((((5 + ORACLE_QUERY_RISCV_CYCLES) + (11 + ((9 + (21 + ORACLE_QUERY_RISCV_CYCLES) * FORS_HEIGHT) + (6 + k * VF_FORS_ITER_CYCS)))) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1 by omega]
    -- [0..5] extract idx -> s10, shift (s7, s8) >>= 13
    refine RunsP.step_alu codeAt_verify_p2 (k := 0) rfl hpc (by decide) trivial (by decide) rfl ?_
    set s1 := execInstrBr s (.SLLI rS10 rS7 51#6)
    have hs1_pc : s1.pc = BitVec.ofNat 64 (0x10e0 + 4 * 1) := by simp only [s1, execInstrBr, hpc, pc_setPC, bv64_add_4_mul 0x10e0 0 (by decide)]
    refine RunsP.step_alu codeAt_verify_p2 (k := 1) rfl hs1_pc (by decide) trivial (by decide) rfl ?_
    set s2 := execInstrBr s1 (.SRLI rS10 rS10 51#6)
    have hs2_pc : s2.pc = BitVec.ofNat 64 (0x10e0 + 4 * 2) := by simp only [s2, execInstrBr, hs1_pc, pc_setPC, bv64_add_4_mul 0x10e0 1 (by decide)]
    refine RunsP.step_alu codeAt_verify_p2 (k := 2) rfl hs2_pc (by decide) trivial (by decide) rfl ?_
    set s3 := execInstrBr s2 (.SRLI rS7 rS7 13#6)
    have hs3_pc : s3.pc = BitVec.ofNat 64 (0x10e0 + 4 * 3) := by simp only [s3, execInstrBr, hs2_pc, pc_setPC, bv64_add_4_mul 0x10e0 2 (by decide)]
    refine RunsP.step_alu codeAt_verify_p2 (k := 3) rfl hs3_pc (by decide) trivial (by decide) rfl ?_
    set s4 := execInstrBr s3 (.SLLI rT1 rS8 51#6)
    have hs4_pc : s4.pc = BitVec.ofNat 64 (0x10e0 + 4 * 4) := by simp only [s4, execInstrBr, hs3_pc, pc_setPC, bv64_add_4_mul 0x10e0 3 (by decide)]
    refine RunsP.step_alu codeAt_verify_p2 (k := 4) rfl hs4_pc (by decide) trivial (by decide) rfl ?_
    set s5 := execInstrBr s4 (.OR rS7 rS7 rT1)
    have hs5_pc : s5.pc = BitVec.ofNat 64 (0x10e0 + 4 * 5) := by simp only [s5, execInstrBr, hs4_pc, pc_setPC, bv64_add_4_mul 0x10e0 4 (by decide)]
    refine RunsP.step_alu codeAt_verify_p2 (k := 5) rfl hs5_pc (by decide) trivial (by decide) rfl ?_
    set s6 := execInstrBr s5 (.SRLI rS8 rS8 13#6)
    have hs6_pc : s6.pc = BitVec.ofNat 64 (0x10e0 + 4 * 6) := by simp only [s6, execInstrBr, hs5_pc, pc_setPC, bv64_add_4_mul 0x10e0 5 (by decide)]
    have hs6_s10 : s6.getReg rS10 = BitVec.ofNat 64 idx := by
      simp only [s6, s5, s4, s3, s2, s1, execInstrBr, MachineState.getReg_setPC,
        reg_ne_get (show rS8 ≠ rS10 by decide), reg_ne_get (show rS7 ≠ rS10 by decide),
        reg_ne_get (show rT1 ≠ rS10 by decide), reg_eq_get (show rS10 ≠ .x0 by decide),
        hs7, show (51#6 : BitVec 6).toNat = 51 by decide]
      exact forsIdx_from_shift dig t ht_lt
    have hs6_s78 : s6.getReg rS7 = nodeLo (((dig >>> 60).extractLsb' 0 128) >>> (13 * (t + 1))) ∧
        s6.getReg rS8 = nodeHi (((dig >>> 60).extractLsb' 0 128) >>> (13 * (t + 1))) := by
      have hsh := shift128_step (((dig >>> 60).extractLsb' 0 128) >>> (13 * t)) 13 (by decide) (by decide)
      have hcomb : (((dig >>> 60).extractLsb' 0 128) >>> (13 * t)) >>> 13 =
          ((dig >>> 60).extractLsb' 0 128) >>> (13 * (t + 1)) := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp [BitVec.getLsbD_ushiftRight, show 13 * t + (13 + i) = 13 * (t + 1) + i by omega]
      rw [hcomb] at hsh
      constructor
      · simp only [s6, s5, s4, s3, s2, s1, execInstrBr, MachineState.getReg_setPC,
          reg_ne_get (show rS8 ≠ rS7 by decide), reg_eq_get (show rS7 ≠ .x0 by decide),
          reg_eq_get (show rT1 ≠ .x0 by decide), reg_ne_get (show rT1 ≠ rS7 by decide),
          reg_ne_get (show rS7 ≠ rS8 by decide), reg_ne_get (show rS10 ≠ rS8 by decide),
          reg_ne_get (show rS10 ≠ rS7 by decide), hs7, hs8,
          show (13#6 : BitVec 6).toNat = 13 by decide, show (51#6 : BitVec 6).toNat = 51 by decide]
        exact hsh.1
      · simp only [s6, s5, s4, s3, s2, s1, execInstrBr, MachineState.getReg_setPC,
          reg_eq_get (show rS8 ≠ .x0 by decide), reg_ne_get (show rS7 ≠ rS8 by decide),
          reg_ne_get (show rT1 ≠ rS8 by decide), reg_ne_get (show rS10 ≠ rS8 by decide),
          hs8, show (13#6 : BitVec 6).toNat = 13 by decide]
        exact hsh.2
    have hs6_reg : ∀ r, r ≠ rS7 → r ≠ rS8 → r ≠ rS10 → r ≠ rT1 → s6.getReg r = s.getReg r := fun r h1 h2 h3 h4 => by
      simp only [s6, s5, s4, s3, s2, s1, execInstrBr, MachineState.getReg_setPC,
        reg_ne_get h2.symm, reg_ne_get h1.symm, reg_ne_get h4.symm, reg_ne_get h3.symm]
    have hs6_mem : ∀ a, s6.getMem a = s.getMem a := fun a => by
      simp only [s6, s5, s4, s3, s2, s1, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
    -- [6..11] build hdr0 6 0 (t*512+leaf0) idx -> t2
    refine RunsP.step_alu codeAt_verify_p2 (k := 6) rfl hs6_pc (by decide) trivial (by decide) rfl ?_
    set s7 := execInstrBr s6 (.SLLI rT1 rS5 9#6)
    have hs7_pc : s7.pc = BitVec.ofNat 64 (0x10e0 + 4 * 7) := by simp only [s7, execInstrBr, hs6_pc, pc_setPC, bv64_add_4_mul 0x10e0 6 (by decide)]
    refine RunsP.step_alu codeAt_verify_p2 (k := 7) rfl hs7_pc (by decide) trivial (by decide) rfl ?_
    set s8 := execInstrBr s7 (.ADD rT1 rT1 rS4)
    have hs8_pc : s8.pc = BitVec.ofNat 64 (0x10e0 + 4 * 8) := by simp only [s8, execInstrBr, hs7_pc, pc_setPC, bv64_add_4_mul 0x10e0 7 (by decide)]
    refine RunsP.step_alu codeAt_verify_p2 (k := 8) rfl hs8_pc (by decide) trivial (by decide) rfl ?_
    set s9 := execInstrBr s8 (.SLLI rT1 rT1 16#6)
    have hs9_pc : s9.pc = BitVec.ofNat 64 (0x10e0 + 4 * 9) := by simp only [s9, execInstrBr, hs8_pc, pc_setPC, bv64_add_4_mul 0x10e0 8 (by decide)]
    refine RunsP.step_alu codeAt_verify_p2 (k := 9) rfl hs9_pc (by decide) trivial (by decide) rfl ?_
    set s10 := execInstrBr s9 (.SLLI rT2 rS10 32#6)
    have hs10_pc : s10.pc = BitVec.ofNat 64 (0x10e0 + 4 * 10) := by simp only [s10, execInstrBr, hs9_pc, pc_setPC, bv64_add_4_mul 0x10e0 9 (by decide)]
    refine RunsP.step_alu codeAt_verify_p2 (k := 10) rfl hs10_pc (by decide) trivial (by decide) rfl ?_
    set s11 := execInstrBr s10 (.OR rT2 rT1 rT2)
    have hs11_pc : s11.pc = BitVec.ofNat 64 (0x10e0 + 4 * 11) := by simp only [s11, execInstrBr, hs10_pc, pc_setPC, bv64_add_4_mul 0x10e0 10 (by decide)]
    refine RunsP.step_alu codeAt_verify_p2 (k := 11) rfl hs11_pc (by decide) trivial (by decide) rfl ?_
    set s12 := execInstrBr s11 (.ORI rT2 rT2 (imm12 6))
    have hs12_pc : s12.pc = BitVec.ofNat 64 (0x10e0 + 4 * 12) := by simp only [s12, execInstrBr, hs11_pc, pc_setPC, bv64_add_4_mul 0x10e0 11 (by decide)]
    have hs12_t2 : s12.getReg rT2 = hdr0 6 0 (t * 512 + leaf0) idx := by
      simp only [s12, s11, s10, s9, s8, s7, execInstrBr, MachineState.getReg_setPC,
        reg_eq_get (show rT2 ≠ .x0 by decide), reg_ne_get (show rT2 ≠ rT1 by decide),
        reg_eq_get (show rT1 ≠ .x0 by decide), reg_ne_get (show rT1 ≠ rS10 by decide),
        reg_ne_get (show rT1 ≠ rS4 by decide), hs6_s10,
        hs6_reg rS5 (by decide) (by decide) (by decide) (by decide),
        hs6_reg rS4 (by decide) (by decide) (by decide) (by decide), hs5, hs4,
        show (9#6 : BitVec 6).toNat = 9 by decide, show (16#6 : BitVec 6).toNat = 16 by decide,
        show (32#6 : BitVec 6).toNat = 32 by decide,
        bv64_shl_ofNat t 9 (by dsimp [FORS_TREES] at ht_lt; omega),
        bv64_add_ofNat (t * 2 ^ 9) leaf0 (by dsimp [FORS_TREES] at ht_lt; omega),
        sext12_nat 6 (by decide)]
      simpa [show t * 2 ^ 9 + leaf0 = t * 512 + leaf0 by omega] using hdr0_forsLeaf_eq t leaf0 idx ht_lt hl0 hidx_lt
    have hs12_reg : ∀ r, r ≠ rT1 → r ≠ rT2 → s12.getReg r = s6.getReg r := fun r h1 h2 => by
      simp only [s12, s11, s10, s9, s8, s7, execInstrBr, MachineState.getReg_setPC,
        reg_ne_get h2.symm, reg_ne_get h1.symm]
    have hs12_mem : ∀ a, s12.getMem a = s.getMem a := fun a => by
      simp only [s12, s11, s10, s9, s8, s7, execInstrBr, MachineState.getMem_setPC,
        MachineState.getMem_setReg, hs6_mem]
    have hs12_gp : s12.getReg rGp = BitVec.ofNat 64 GP_BASE := by
      rw [hs12_reg rGp (by decide) (by decide), hs6_reg rGp (by decide) (by decide) (by decide) (by decide), hgp]
    have hs12_s2 : s12.getReg rS2 = BitVec.ofNat 64 (96 + 224 * t) := by
      rw [hs12_reg rS2 (by decide) (by decide), hs6_reg rS2 (by decide) (by decide) (by decide) (by decide), hs2]
    have hs12_s3 : s12.getReg rS3 = BitVec.ofNat 64 tree0 := by
      rw [hs12_reg rS3 (by decide) (by decide), hs6_reg rS3 (by decide) (by decide) (by decide) (by decide), hs3]
    -- [12..23] Fill QBUF1 and JAL subHash1 (`0x13c4`)
    refine RunsP.step_sd codeAt_verify_p2 (k := 12) (addr := 0x2000) rfl hs12_pc (by decide)
      (by rw [hs12_gp, sext12_nat 0 (by decide), bv64_add_ofNat GP_BASE 0 (by decide)]) (by decide) hbd_f.1 ?_
    set s13 := (s12.setMem 0x2000#64 (s12.getReg rT2)).setPC (s12.pc + 4)
    have hs13_pc : s13.pc = BitVec.ofNat 64 (0x10e0 + 4 * 13) := by simp only [s13, hs12_pc, pc_setPC, bv64_add_4_mul 0x10e0 12 (by decide)]
    refine RunsP.step_sd codeAt_verify_p2 (k := 13) (addr := 0x2008) rfl hs13_pc (by decide)
      (by simp only [s13, MachineState.getReg_setPC, getReg_setMem, hs12_gp, sext12_nat 8 (by decide), bv64_add_ofNat GP_BASE 8 (by decide)])
      (by decide) hbd_f.2.1 ?_
    set s14 := (s13.setMem 0x2008#64 (s13.getReg rS3)).setPC (s13.pc + 4)
    have hs14_pc : s14.pc = BitVec.ofNat 64 (0x10e0 + 4 * 14) := by simp only [s14, hs13_pc, pc_setPC, bv64_add_4_mul 0x10e0 13 (by decide)]
    refine RunsP.step_ld codeAt_verify_p2 (k := 14) (addr := 96 + 224 * t) rfl hs14_pc (by decide)
      (by simp only [s14, s13, MachineState.getReg_setPC, getReg_setMem, hs12_s2, sext12_nat 0 (by decide),
            bv64_add_ofNat (96 + 224 * t) 0 (by dsimp [FORS_TREES] at ht_lt; omega), Nat.add_zero])
      (by omega) hbd_f.2.2.2.2.2.2.2.2.2.2.1 ?_
    set s15 := (s14.setReg rT2 (s14.getMem (BitVec.ofNat 64 (96 + 224 * t)))).setPC (s14.pc + 4)
    have hs15_pc : s15.pc = BitVec.ofNat 64 (0x10e0 + 4 * 15) := by simp only [s15, hs14_pc, pc_setPC, bv64_add_4_mul 0x10e0 14 (by decide)]
    refine RunsP.step_sd codeAt_verify_p2 (k := 15) (addr := 0x2010) rfl hs15_pc (by decide)
      (by simp only [s15, s14, s13, MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rT2 ≠ rGp by decide),
            hs12_gp, sext12_nat 16 (by decide), bv64_add_ofNat GP_BASE 16 (by decide)])
      (by decide) hbd_f.2.2.1 ?_
    set s16 := (s15.setMem 0x2010#64 (s15.getReg rT2)).setPC (s15.pc + 4)
    have hs16_pc : s16.pc = BitVec.ofNat 64 (0x10e0 + 4 * 16) := by simp only [s16, hs15_pc, pc_setPC, bv64_add_4_mul 0x10e0 15 (by decide)]
    refine RunsP.step_ld codeAt_verify_p2 (k := 16) (addr := 96 + 224 * t + 8) rfl hs16_pc (by decide)
      (by simp only [s16, s15, s14, s13, MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rT2 ≠ rS2 by decide),
            hs12_s2, sext12_nat 8 (by decide), bv64_add_ofNat (96 + 224 * t) 8 (by dsimp [FORS_TREES] at ht_lt; omega)])
      (by omega) hbd_f.2.2.2.2.2.2.2.2.2.2.2.1 ?_
    set s17 := (s16.setReg rT2 (s16.getMem (BitVec.ofNat 64 (96 + 224 * t + 8)))).setPC (s16.pc + 4)
    have hs17_pc : s17.pc = BitVec.ofNat 64 (0x10e0 + 4 * 17) := by simp only [s17, hs16_pc, pc_setPC, bv64_add_4_mul 0x10e0 16 (by decide)]
    refine RunsP.step_sd codeAt_verify_p2 (k := 17) (addr := 0x2018) rfl hs17_pc (by decide)
      (by simp only [s17, s16, s15, s14, s13, MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rT2 ≠ rGp by decide),
            hs12_gp, sext12_nat 24 (by decide), bv64_add_ofNat GP_BASE 24 (by decide)])
      (by decide) hbd_f.2.2.2.1 ?_
    set s18 := (s17.setMem 0x2018#64 (s17.getReg rT2)).setPC (s17.pc + 4)
    have hs18_pc : s18.pc = BitVec.ofNat 64 (0x10e0 + 4 * 18) := by simp only [s18, hs17_pc, pc_setPC, bv64_add_4_mul 0x10e0 17 (by decide)]
    refine RunsP.step_alu codeAt_verify_p2 (k := 18) rfl hs18_pc (by decide) trivial (by decide) rfl ?_
    set s19 := execInstrBr s18 (.ADDI rS2 rS2 (imm12 16))
    have hs19_pc : s19.pc = BitVec.ofNat 64 (0x10e0 + 4 * 19) := by simp only [s19, execInstrBr, hs18_pc, pc_setPC, bv64_add_4_mul 0x10e0 18 (by decide)]
    refine RunsP.step_sd codeAt_verify_p2 (k := 19) (addr := 0x2020) rfl hs19_pc (by decide)
      (by simp only [s19, s18, s17, s16, s15, s14, s13, execInstrBr, MachineState.getReg_setPC, getReg_setMem,
            reg_ne_get (show rS2 ≠ rGp by decide), reg_ne_get (show rT2 ≠ rGp by decide),
            hs12_gp, sext12_nat 32 (by decide), bv64_add_ofNat GP_BASE 32 (by decide)])
      (by decide) hbd_f.2.2.2.2.1 ?_
    set s20 := (s19.setMem 0x2020#64 (s19.getReg rZero)).setPC (s19.pc + 4)
    have hs20_pc : s20.pc = BitVec.ofNat 64 (0x10e0 + 4 * 20) := by simp only [s20, hs19_pc, pc_setPC, bv64_add_4_mul 0x10e0 19 (by decide)]
    refine RunsP.step_sd codeAt_verify_p2 (k := 20) (addr := 0x2028) rfl hs20_pc (by decide)
      (by simp only [s20, s19, s18, s17, s16, s15, s14, s13, execInstrBr, MachineState.getReg_setPC, getReg_setMem,
            reg_ne_get (show rS2 ≠ rGp by decide), reg_ne_get (show rT2 ≠ rGp by decide),
            hs12_gp, sext12_nat 40 (by decide), bv64_add_ofNat GP_BASE 40 (by decide)])
      (by decide) hbd_f.2.2.2.2.2.1 ?_
    set s21 := (s20.setMem 0x2028#64 (s20.getReg rZero)).setPC (s20.pc + 4)
    have hs21_pc : s21.pc = BitVec.ofNat 64 (0x10e0 + 4 * 21) := by simp only [s21, hs20_pc, pc_setPC, bv64_add_4_mul 0x10e0 20 (by decide)]
    refine RunsP.step_sd codeAt_verify_p2 (k := 21) (addr := 0x2030) rfl hs21_pc (by decide)
      (by simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, execInstrBr, MachineState.getReg_setPC, getReg_setMem,
            reg_ne_get (show rS2 ≠ rGp by decide), reg_ne_get (show rT2 ≠ rGp by decide),
            hs12_gp, sext12_nat 48 (by decide), bv64_add_ofNat GP_BASE 48 (by decide)])
      (by decide) hbd_f.2.2.2.2.2.2.1 ?_
    set s22 := (s21.setMem 0x2030#64 (s21.getReg rZero)).setPC (s21.pc + 4)
    have hs22_pc : s22.pc = BitVec.ofNat 64 (0x10e0 + 4 * 22) := by simp only [s22, hs21_pc, pc_setPC, bv64_add_4_mul 0x10e0 21 (by decide)]
    refine RunsP.step_sd codeAt_verify_p2 (k := 22) (addr := 0x2038) rfl hs22_pc (by decide)
      (by simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, execInstrBr, MachineState.getReg_setPC, getReg_setMem,
            reg_ne_get (show rS2 ≠ rGp by decide), reg_ne_get (show rT2 ≠ rGp by decide),
            hs12_gp, sext12_nat 56 (by decide), bv64_add_ofNat GP_BASE 56 (by decide)])
      (by decide) hbd_f.2.2.2.2.2.2.2.1 ?_
    set s23 := (s22.setMem 0x2038#64 (s22.getReg rZero)).setPC (s22.pc + 4)
    have hs23_pc : s23.pc = BitVec.ofNat 64 (0x10e0 + 4 * 23) := by simp only [s23, hs22_pc, pc_setPC, bv64_add_4_mul 0x10e0 22 (by decide)]
    refine RunsP.step_alu codeAt_verify_p2 (k := 23) rfl hs23_pc (by decide)
      (supported_of_codeAt codeAt_verify_p2 (k := 23) rfl) (by decide) rfl ?_
    set s24_call := execInstrBr s23 (.JAL rRa (imm21 648))
    have hs24c_pc : s24_call.pc = BitVec.ofNat 64 0x13c4 := by
      simp only [s24_call, execInstrBr, pc_setPC, hs23_pc]
      rw [bv64_add_sext21 (0x10e0 + 4 * 23) 648 (by decide) (by omega) (by omega) (by decide) (by decide)]; rfl
    have hs24c_ra : s24_call.getReg rRa = BitVec.ofNat 64 (0x10e0 + 4 * 24) := by
      simp only [s24_call, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rRa ≠ .x0 by decide),
        hs23_pc, bv64_add_4_mul 0x10e0 23 (by decide)]
    have hs24c_reg : ∀ r, r ≠ rRa → r ≠ rT2 → r ≠ rS2 → s24_call.getReg r = s12.getReg r := fun r h1 h2 h3 => by
      simp only [s24_call, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, execInstrBr,
        MachineState.getReg_setPC, getReg_setMem, reg_ne_get h1.symm, reg_ne_get h3.symm, reg_ne_get h2.symm]
    have hs24c_s2 : s24_call.getReg rS2 = BitVec.ofNat 64 (96 + 224 * t + 16) := by
      simp only [s24_call, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, execInstrBr,
        MachineState.getReg_setPC, getReg_setMem, reg_ne_get (show rRa ≠ rS2 by decide),
        reg_eq_get (show rS2 ≠ .x0 by decide), reg_ne_get (show rT2 ≠ rS2 by decide),
        hs12_s2, sext12_nat 16 (by decide), bv64_add_ofNat (96 + 224 * t) 16 (by dsimp [FORS_TREES] at ht_lt; omega)]
    have hs24c_out : MemAgree OutsideScratch s s24_call := by
      intro a ha
      have hne : ∀ m : Nat, 0x2000 ≤ m → m < 0x2040 → a ≠ BitVec.ofNat 64 m := fun m h1 h2 he => by
        have := congrArg BitVec.toNat he; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
        unfold OutsideScratch Outside QBUF1_BASE at ha; omega
      simp only [s24_call, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, execInstrBr,
        MachineState.getMem_setPC, MachineState.getMem_setReg,
        MachineState.getMem_setMem_ne (hne 0x2038 (by decide) (by decide)),
        MachineState.getMem_setMem_ne (hne 0x2030 (by decide) (by decide)),
        MachineState.getMem_setMem_ne (hne 0x2028 (by decide) (by decide)),
        MachineState.getMem_setMem_ne (hne 0x2020 (by decide) (by decide)),
        MachineState.getMem_setMem_ne (hne 0x2018 (by decide) (by decide)),
        MachineState.getMem_setMem_ne (hne 0x2010 (by decide) (by decide)),
        MachineState.getMem_setMem_ne (hne 0x2008 (by decide) (by decide)),
        MachineState.getMem_setMem_ne (hne 0x2000 (by decide) (by decide)), hs12_mem]
    have hsk_t := hvin.sig_forsSk ⟨t, ht_lt⟩
    have hs24c_q : qbuf1Query s24_call = qForsLeaf tree0 leaf0 t idx (sig.forsSk ⟨t, ht_lt⟩) := by
      unfold qbuf1Query qForsLeaf
      have hne_sk0 : BitVec.ofNat 64 (96 + 224 * t) ≠ 0x2008#64 ∧ BitVec.ofNat 64 (96 + 224 * t) ≠ 0x2000#64 :=
        ⟨bv64_ne_ofNat (by dsimp [FORS_TREES] at ht_lt; omega) (by dsimp [FORS_TREES] at ht_lt; omega) (by decide),
         bv64_ne_ofNat (by dsimp [FORS_TREES] at ht_lt; omega) (by dsimp [FORS_TREES] at ht_lt; omega) (by decide)⟩
      have hne_sk1 : BitVec.ofNat 64 (96 + 224 * t + 8) ≠ 0x2010#64 ∧
          BitVec.ofNat 64 (96 + 224 * t + 8) ≠ 0x2008#64 ∧ BitVec.ofNat 64 (96 + 224 * t + 8) ≠ 0x2000#64 :=
        ⟨bv64_ne_ofNat (by dsimp [FORS_TREES] at ht_lt; omega) (by dsimp [FORS_TREES] at ht_lt; omega) (by decide),
         bv64_ne_ofNat (by dsimp [FORS_TREES] at ht_lt; omega) (by dsimp [FORS_TREES] at ht_lt; omega) (by decide),
         bv64_ne_ofNat (by dsimp [FORS_TREES] at ht_lt; omega) (by dsimp [FORS_TREES] at ht_lt; omega) (by decide)⟩
      have hw0 : s24_call.getMem 0x2000#64 = hdr0 6 0 (t * 512 + leaf0) idx := by
        simp only [s24_call, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, execInstrBr,
          MachineState.getMem_setPC, MachineState.getMem_setReg,
          MachineState.getMem_setMem_ne (by decide : 0x2000#64 ≠ 0x2038#64),
          MachineState.getMem_setMem_ne (by decide : 0x2000#64 ≠ 0x2030#64),
          MachineState.getMem_setMem_ne (by decide : 0x2000#64 ≠ 0x2028#64),
          MachineState.getMem_setMem_ne (by decide : 0x2000#64 ≠ 0x2020#64),
          MachineState.getMem_setMem_ne (by decide : 0x2000#64 ≠ 0x2018#64),
          MachineState.getMem_setMem_ne (by decide : 0x2000#64 ≠ 0x2010#64),
          MachineState.getMem_setMem_ne (by decide : 0x2000#64 ≠ 0x2008#64),
          MachineState.getMem_setMem_eq, hs12_t2]
      have hw1 : s24_call.getMem 0x2008#64 = BitVec.ofNat 64 tree0 := by
        simp only [s24_call, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, execInstrBr,
          MachineState.getMem_setPC, MachineState.getMem_setReg,
          MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2038#64),
          MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2030#64),
          MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2028#64),
          MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2020#64),
          MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2018#64),
          MachineState.getMem_setMem_ne (by decide : 0x2008#64 ≠ 0x2010#64),
          MachineState.getMem_setMem_eq, MachineState.getReg_setPC, getReg_setMem, hs12_s3]
      have hw2 : s24_call.getMem 0x2010#64 = nodeLo (sig.forsSk ⟨t, ht_lt⟩) := by
        simp only [s24_call, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, execInstrBr,
          MachineState.getMem_setPC, MachineState.getMem_setReg,
          MachineState.getMem_setMem_ne (by decide : 0x2010#64 ≠ 0x2038#64),
          MachineState.getMem_setMem_ne (by decide : 0x2010#64 ≠ 0x2030#64),
          MachineState.getMem_setMem_ne (by decide : 0x2010#64 ≠ 0x2028#64),
          MachineState.getMem_setMem_ne (by decide : 0x2010#64 ≠ 0x2020#64),
          MachineState.getMem_setMem_ne (by decide : 0x2010#64 ≠ 0x2018#64),
          MachineState.getMem_setMem_eq, MachineState.getReg_setPC, reg_eq_get (show rT2 ≠ .x0 by decide),
          MachineState.getMem_setMem_ne hne_sk0.1, MachineState.getMem_setMem_ne hne_sk0.2, hs12_mem]
        exact hsk_t.1
      have hw3 : s24_call.getMem 0x2018#64 = nodeHi (sig.forsSk ⟨t, ht_lt⟩) := by
        simp only [s24_call, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, execInstrBr,
          MachineState.getMem_setPC, MachineState.getMem_setReg,
          MachineState.getMem_setMem_ne (by decide : 0x2018#64 ≠ 0x2038#64),
          MachineState.getMem_setMem_ne (by decide : 0x2018#64 ≠ 0x2030#64),
          MachineState.getMem_setMem_ne (by decide : 0x2018#64 ≠ 0x2028#64),
          MachineState.getMem_setMem_ne (by decide : 0x2018#64 ≠ 0x2020#64),
          MachineState.getMem_setMem_eq, MachineState.getReg_setPC, reg_eq_get (show rT2 ≠ .x0 by decide),
          MachineState.getMem_setMem_ne hne_sk1.1, MachineState.getMem_setMem_ne hne_sk1.2.1,
          MachineState.getMem_setMem_ne hne_sk1.2.2, hs12_mem]
        exact hsk_t.2
      have hw4 : s24_call.getMem 0x2020#64 = 0#64 := by
        simp only [s24_call, s23, s22, s21, s20, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
          MachineState.getMem_setMem_ne (by decide : 0x2020#64 ≠ 0x2038#64),
          MachineState.getMem_setMem_ne (by decide : 0x2020#64 ≠ 0x2030#64),
          MachineState.getMem_setMem_ne (by decide : 0x2020#64 ≠ 0x2028#64),
          MachineState.getMem_setMem_eq, getReg_x0]
      have hw5 : s24_call.getMem 0x2028#64 = 0#64 := by
        simp only [s24_call, s23, s22, s21, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
          MachineState.getMem_setMem_ne (by decide : 0x2028#64 ≠ 0x2038#64),
          MachineState.getMem_setMem_ne (by decide : 0x2028#64 ≠ 0x2030#64),
          MachineState.getMem_setMem_eq, getReg_x0]
      have hw6 : s24_call.getMem 0x2030#64 = 0#64 := by
        simp only [s24_call, s23, s22, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
          MachineState.getMem_setMem_ne (by decide : 0x2030#64 ≠ 0x2038#64),
          MachineState.getMem_setMem_eq, getReg_x0]
      have hw7 : s24_call.getMem 0x2038#64 = 0#64 := by
        simp only [s24_call, s23, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
          MachineState.getMem_setMem_eq, getReg_x0]
      rw [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7]; rfl
    refine RunsP.bind (subHash1_runs (retPC := 0x10e0 + 4 * 24) codeAt_verify_hash1 (by decide) hs24c_pc
      (by rw [hs24c_reg rGp (by decide) (by decide) (by decide), hs12_gp])
      hs24c_ra (by decide) (by decide) hs24c_q) ?_
    intro ans s24 hs24
    rcases hs24 with ⟨hs24_pc, hs24_h0, hs24_h1, _, _, hs24_reg, hs24_agree⟩
    have hs24_gp : s24.getReg rGp = BitVec.ofNat 64 GP_BASE := by
      rw [hs24_reg rGp (by decide) (by decide) (by decide) (by decide),
          hs24c_reg rGp (by decide) (by decide) (by decide), hs12_gp]
    -- [24..34] (11 steps) -> JAL subMerkleClimb (`0x1490`)
    rw [show 11 + ((9 + 22 * FORS_HEIGHT) + (6 + k * VF_FORS_ITER_STEPS)) =
          ((((((((((((9 + 22 * FORS_HEIGHT) + (6 + k * VF_FORS_ITER_STEPS)) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1 by omega,
        show 11 + ((9 + (21 + ORACLE_QUERY_RISCV_CYCLES) * FORS_HEIGHT) + (6 + k * VF_FORS_ITER_CYCS)) =
          ((((((((((((9 + (21 + ORACLE_QUERY_RISCV_CYCLES) * FORS_HEIGHT) + (6 + k * VF_FORS_ITER_CYCS)) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1 by omega]
    refine RunsP.step_ld codeAt_verify_p2 (k := 24) (addr := 0x2040) rfl hs24_pc (by decide)
      (by rw [hs24_gp, sext12_nat 64 (by decide), bv64_add_ofNat GP_BASE 64 (by decide)])
      (by decide) hbd_f.2.2.2.2.2.2.2.2.1 ?_
    set s25 := (s24.setReg rS0 (s24.getMem 0x2040#64)).setPC (s24.pc + 4)
    have hs25_pc : s25.pc = BitVec.ofNat 64 (0x10e0 + 4 * 25) := by simp only [s25, hs24_pc, pc_setPC, bv64_add_4_mul 0x10e0 24 (by decide)]
    refine RunsP.step_ld codeAt_verify_p2 (k := 25) (addr := 0x2048) rfl hs25_pc (by decide)
      (by simp only [s25, MachineState.getReg_setPC, reg_ne_get (show rS0 ≠ rGp by decide),
            hs24_gp, sext12_nat 72 (by decide), bv64_add_ofNat GP_BASE 72 (by decide)])
      (by decide) hbd_f.2.2.2.2.2.2.2.2.2.1 ?_
    set s26 := (s25.setReg rS1 (s25.getMem 0x2048#64)).setPC (s25.pc + 4)
    have hs26_pc : s26.pc = BitVec.ofNat 64 (0x10e0 + 4 * 26) := by simp only [s26, hs25_pc, pc_setPC, bv64_add_4_mul 0x10e0 25 (by decide)]
    refine RunsP.step_alu codeAt_verify_p2 (k := 26) rfl hs26_pc (by decide) trivial (by decide) rfl ?_
    set s27 := execInstrBr s26 (.SLLI rA3 rS5 9#6)
    have hs27_pc : s27.pc = BitVec.ofNat 64 (0x10e0 + 4 * 27) := by simp only [s27, execInstrBr, hs26_pc, pc_setPC, bv64_add_4_mul 0x10e0 26 (by decide)]
    refine RunsP.step_alu codeAt_verify_p2 (k := 27) rfl hs27_pc (by decide) trivial (by decide) rfl ?_
    set s28 := execInstrBr s27 (.ADD rA3 rA3 rS4)
    have hs28_pc : s28.pc = BitVec.ofNat 64 (0x10e0 + 4 * 28) := by simp only [s28, execInstrBr, hs27_pc, pc_setPC, bv64_add_4_mul 0x10e0 27 (by decide)]
    refine RunsP.step_alu codeAt_verify_p2 (k := 28) rfl hs28_pc (by decide) trivial (by decide) rfl ?_
    set s29 := execInstrBr s28 (.SLLI rA3 rA3 16#6)
    have hs29_pc : s29.pc = BitVec.ofNat 64 (0x10e0 + 4 * 29) := by simp only [s29, execInstrBr, hs28_pc, pc_setPC, bv64_add_4_mul 0x10e0 28 (by decide)]
    refine RunsP.step_alu codeAt_verify_p2 (k := 29) rfl hs29_pc (by decide) trivial (by decide) rfl ?_
    set s30 := execInstrBr s29 (.ORI rA3 rA3 (imm12 7))
    have hs30_pc : s30.pc = BitVec.ofNat 64 (0x10e0 + 4 * 30) := by simp only [s30, execInstrBr, hs29_pc, pc_setPC, bv64_add_4_mul 0x10e0 29 (by decide)]
    refine RunsP.step_alu codeAt_verify_p2 (k := 30) rfl hs30_pc (by decide) trivial (by decide) rfl ?_
    set s31 := execInstrBr s30 (.ADDI rA4 rS3 (imm12 0))
    have hs31_pc : s31.pc = BitVec.ofNat 64 (0x10e0 + 4 * 31) := by simp only [s31, execInstrBr, hs30_pc, pc_setPC, bv64_add_4_mul 0x10e0 30 (by decide)]
    refine RunsP.step_alu codeAt_verify_p2 (k := 31) rfl hs31_pc (by decide) trivial (by decide) rfl ?_
    set s32 := execInstrBr s31 (.ADDI rA5 rZero (imm12 13))
    have hs32_pc : s32.pc = BitVec.ofNat 64 (0x10e0 + 4 * 32) := by simp only [s32, execInstrBr, hs31_pc, pc_setPC, bv64_add_4_mul 0x10e0 31 (by decide)]
    refine RunsP.step_alu codeAt_verify_p2 (k := 32) rfl hs32_pc (by decide) trivial (by decide) rfl ?_
    set s33 := execInstrBr s32 (.ADDI rA6 rS10 (imm12 0))
    have hs33_pc : s33.pc = BitVec.ofNat 64 (0x10e0 + 4 * 33) := by simp only [s33, execInstrBr, hs32_pc, pc_setPC, bv64_add_4_mul 0x10e0 32 (by decide)]
    refine RunsP.step_alu codeAt_verify_p2 (k := 33) rfl hs33_pc (by decide) trivial (by decide) rfl ?_
    set s34 := execInstrBr s33 (.ADDI rA7 rZero (imm12 8))
    have hs34_pc : s34.pc = BitVec.ofNat 64 (0x10e0 + 4 * 34) := by simp only [s34, execInstrBr, hs33_pc, pc_setPC, bv64_add_4_mul 0x10e0 33 (by decide)]
    refine RunsP.step_alu codeAt_verify_p2 (k := 34) rfl hs34_pc (by decide)
      (supported_of_codeAt codeAt_verify_p2 (k := 34) rfl) (by decide) rfl ?_
    set s35_call := execInstrBr s34 (.JAL rRa (imm21 808))
    have hs35c_pc : s35_call.pc = BitVec.ofNat 64 0x1490 := by
      simp only [s35_call, execInstrBr, pc_setPC, hs34_pc]
      rw [bv64_add_sext21 (0x10e0 + 4 * 34) 808 (by decide) (by omega) (by omega) (by decide) (by decide)]; rfl
    have hs35c_reg : ∀ r, r ≠ rRa → r ≠ rS0 → r ≠ rS1 → r ≠ rA3 → r ≠ rA4 → r ≠ rA5 → r ≠ rA6 → r ≠ rA7 →
        s35_call.getReg r = s24.getReg r := fun r h1 h2 h3 h4 h5 h6 h7 h8 => by
      simp only [s35_call, s34, s33, s32, s31, s30, s29, s28, s27, s26, s25, execInstrBr,
        MachineState.getReg_setPC, reg_ne_get h1.symm, reg_ne_get h8.symm, reg_ne_get h7.symm,
        reg_ne_get h6.symm, reg_ne_get h5.symm, reg_ne_get h4.symm, reg_ne_get h3.symm, reg_ne_get h2.symm]
    have hs35c_mem : ∀ a, s35_call.getMem a = s24.getMem a := fun a => by
      simp only [s35_call, s34, s33, s32, s31, s30, s29, s28, s27, s26, s25, execInstrBr,
        MachineState.getMem_setPC, MachineState.getMem_setReg]
    have hs24_out : MemAgree OutsideScratch s s24 := hs24c_out.trans (hs24_agree.mono fun a ha => by
      unfold OutsideScratch Outside QBUF1_BASE at ha; unfold Outside; omega)
    have hmc := subMerkleClimb_runs (retPC := 0x10e0 + 4 * 35) (tree := tree0) (H := FORS_HEIGHT)
      (idx := idx) (hShift := 8) (authPtr := 96 + 224 * t + 16)
      (baseHdr := (BitVec.ofNat 64 (t * 512 + leaf0) <<< 16) ||| BitVec.ofNat 64 7)
      (node := hashLoNode ans) (auth := sig.forsAuth ⟨t, ht_lt⟩)
      codeAt_verify_merkleClimb (by decide) (by decide) (by decide) ht0 (by omega)
      (by decide) (by decide) (by decide) (by omega)
      (fun j hj => by unfold OutsideScratch Outside QBUF1_BASE; dsimp [FORS_TREES, FORS_HEIGHT] at ht_lt hj ⊢; omega)
      (by dsimp [MEMORY_BYTES, FORS_TREES, FORS_HEIGHT] at ht_lt ⊢; omega)
      (qForsNode_hdr_bridge tree0 leaf0 t ht0 hl0 ht_lt) hs35c_pc
      (by rw [hs35c_reg rGp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs24_gp])
      (by simp only [s35_call, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rRa ≠ .x0 by decide),
            hs34_pc, bv64_add_4_mul 0x10e0 34 (by decide)])
      (by simp only [s35_call, s34, s33, s32, s31, s30, s29, s28, s27, s26, s25, execInstrBr,
            MachineState.getReg_setPC, reg_ne_get (show rRa ≠ rA3 by decide),
            reg_ne_get (show rA7 ≠ rA3 by decide), reg_ne_get (show rA6 ≠ rA3 by decide),
            reg_ne_get (show rA5 ≠ rA3 by decide), reg_ne_get (show rA4 ≠ rA3 by decide),
            reg_eq_get (show rA3 ≠ .x0 by decide), reg_ne_get (show rA3 ≠ rS4 by decide),
            reg_ne_get (show rS1 ≠ rS4 by decide), reg_ne_get (show rS0 ≠ rS4 by decide),
            reg_ne_get (show rS1 ≠ rS5 by decide), reg_ne_get (show rS0 ≠ rS5 by decide),
            hs24_reg rS5 (by decide) (by decide) (by decide) (by decide),
            hs24c_reg rS5 (by decide) (by decide) (by decide),
            hs12_reg rS5 (by decide) (by decide), hs6_reg rS5 (by decide) (by decide) (by decide) (by decide), hs5,
            hs24_reg rS4 (by decide) (by decide) (by decide) (by decide),
            hs24c_reg rS4 (by decide) (by decide) (by decide),
            hs12_reg rS4 (by decide) (by decide), hs6_reg rS4 (by decide) (by decide) (by decide) (by decide), hs4,
            show (9#6 : BitVec 6).toNat = 9 by decide, show (16#6 : BitVec 6).toNat = 16 by decide,
            bv64_shl_ofNat t 9 (by dsimp [FORS_TREES] at ht_lt; omega),
            bv64_add_ofNat (t * 2 ^ 9) leaf0 (by dsimp [FORS_TREES] at ht_lt; omega),
            sext12_nat 7 (by decide), show t * 2 ^ 9 + leaf0 = t * 512 + leaf0 by omega])
      (by simp only [s35_call, s34, s33, s32, s31, s30, s29, s28, s27, s26, s25, execInstrBr,
            MachineState.getReg_setPC, reg_ne_get (show rRa ≠ rA4 by decide),
            reg_ne_get (show rA7 ≠ rA4 by decide), reg_ne_get (show rA6 ≠ rA4 by decide),
            reg_ne_get (show rA5 ≠ rA4 by decide), reg_eq_get (show rA4 ≠ .x0 by decide),
            reg_ne_get (show rA3 ≠ rS3 by decide), reg_ne_get (show rS1 ≠ rS3 by decide),
            reg_ne_get (show rS0 ≠ rS3 by decide),
            hs24_reg rS3 (by decide) (by decide) (by decide) (by decide),
            hs24c_reg rS3 (by decide) (by decide) (by decide), hs12_s3,
            sext12_nat 0 (by decide), BitVec.add_zero])
      (by simp only [s35_call, s34, s33, s32, execInstrBr, MachineState.getReg_setPC,
            reg_ne_get (show rRa ≠ rA5 by decide), reg_ne_get (show rA7 ≠ rA5 by decide),
            reg_ne_get (show rA6 ≠ rA5 by decide), reg_eq_get (show rA5 ≠ .x0 by decide),
            getReg_x0, bv64_zero_imm12 13 (by decide)]; rfl)
      (by simp only [s35_call, s34, s33, s32, s31, s30, s29, s28, s27, s26, s25, execInstrBr,
            MachineState.getReg_setPC, reg_ne_get (show rRa ≠ rA6 by decide),
            reg_ne_get (show rA7 ≠ rA6 by decide), reg_eq_get (show rA6 ≠ .x0 by decide),
            reg_ne_get (show rA5 ≠ rS10 by decide), reg_ne_get (show rA4 ≠ rS10 by decide),
            reg_ne_get (show rA3 ≠ rS10 by decide), reg_ne_get (show rS1 ≠ rS10 by decide),
            reg_ne_get (show rS0 ≠ rS10 by decide),
            hs24_reg rS10 (by decide) (by decide) (by decide) (by decide),
            hs24c_reg rS10 (by decide) (by decide) (by decide),
            hs12_reg rS10 (by decide) (by decide), hs6_s10, sext12_nat 0 (by decide), BitVec.add_zero])
      (by simp only [s35_call, s34, execInstrBr, MachineState.getReg_setPC,
            reg_ne_get (show rRa ≠ rA7 by decide), reg_eq_get (show rA7 ≠ .x0 by decide),
            getReg_x0, bv64_zero_imm12 8 (by decide)])
      (by simp only [s35_call, s34, s33, s32, s31, s30, s29, s28, s27, s26, s25, execInstrBr,
            MachineState.getReg_setPC, reg_ne_get (show rRa ≠ rS0 by decide),
            reg_ne_get (show rA7 ≠ rS0 by decide), reg_ne_get (show rA6 ≠ rS0 by decide),
            reg_ne_get (show rA5 ≠ rS0 by decide), reg_ne_get (show rA4 ≠ rS0 by decide),
            reg_ne_get (show rA3 ≠ rS0 by decide), reg_ne_get (show rS1 ≠ rS0 by decide),
            reg_eq_get (show rS0 ≠ .x0 by decide), hs24_h0, wordOf256_0_eq_nodeLo])
      (by simp only [s35_call, s34, s33, s32, s31, s30, s29, s28, s27, s26, s25, execInstrBr,
            MachineState.getReg_setPC, reg_ne_get (show rRa ≠ rS1 by decide),
            reg_ne_get (show rA7 ≠ rS1 by decide), reg_ne_get (show rA6 ≠ rS1 by decide),
            reg_ne_get (show rA5 ≠ rS1 by decide), reg_ne_get (show rA4 ≠ rS1 by decide),
            reg_ne_get (show rA3 ≠ rS1 by decide), reg_eq_get (show rS1 ≠ .x0 by decide),
            MachineState.getMem_setPC, MachineState.getMem_setReg, hs24_h1, wordOf256_1_eq_nodeHi])
      (by rw [hs35c_reg rS2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hs24_reg rS2 (by decide) (by decide) (by decide) (by decide), hs24c_s2])
      (fun i => by
        have hi := i.isLt; dsimp [FORS_TREES, FORS_HEIGHT] at ht_lt hi
        rw [hs35c_mem, hs35c_mem,
            hs24_out _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; unfold OutsideScratch Outside QBUF1_BASE; omega),
            hs24_out _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; unfold OutsideScratch Outside QBUF1_BASE; omega)]
        exact hvin.sig_forsAuth ⟨t, ht_lt⟩ i)
    refine RunsP.bind hmc ?_
    intro tRoot s35 hs35
    rcases hs35 with ⟨hs35_pc, hs35_s0, hs35_s1, hs35_s2, hs35_reg, hs35_agree⟩
    have hs35_s6 : s35.getReg rS6 = BitVec.ofNat 64 (0x2410 + 16 * t) := by
      rw [hs35_reg rS6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hs35c_reg rS6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hs24_reg rS6 (by decide) (by decide) (by decide) (by decide),
          hs24c_reg rS6 (by decide) (by decide) (by decide),
          hs12_reg rS6 (by decide) (by decide), hs6_reg rS6 (by decide) (by decide) (by decide) (by decide), hs6]
    have hs35_reg_s6 : ∀ r, r = rGp ∨ r = rSp ∨ r = rS3 ∨ r = rS4 ∨ r = rS5 ∨ r = rS7 ∨ r = rS8 ∨ r = rS9 ∨ r = rS11 →
        s35.getReg r = s6.getReg r := by
      intro r hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (rw [hs35_reg _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hs35c_reg _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hs24_reg _ (by decide) (by decide) (by decide) (by decide),
            hs24c_reg _ (by decide) (by decide) (by decide), hs12_reg _ (by decide) (by decide)])
    have hs35_out_s : MemAgree OutsideScratch s s35 :=
      hs24_out.trans (fun a ha => (hs35_agree a ha).trans (hs35c_mem a))
    -- [35..40] Store forsRoot[t], advance s6, s5, branch!
    rw [show 6 + k * VF_FORS_ITER_STEPS = ((((((k * VF_FORS_ITER_STEPS) + 1) + 1) + 1) + 1) + 1) + 1 by omega,
        show 6 + k * VF_FORS_ITER_CYCS = ((((((k * VF_FORS_ITER_CYCS) + 1) + 1) + 1) + 1) + 1) + 1 by omega]
    refine RunsP.step_sd codeAt_verify_p2 (k := 35) (addr := 0x2410 + 16 * t) rfl hs35_pc (by decide)
      (by rw [hs35_s6, sext12_nat 0 (by decide), bv64_add_ofNat (0x2410 + 16 * t) 0 (by dsimp [FORS_TREES] at ht_lt; omega), Nat.add_zero])
      (by omega) hbd_f.2.2.2.2.2.2.2.2.2.2.2.2.1 ?_
    set s36 := (s35.setMem (BitVec.ofNat 64 (0x2410 + 16 * t)) (s35.getReg rS0)).setPC (s35.pc + 4)
    have hs36_pc : s36.pc = BitVec.ofNat 64 (0x10e0 + 4 * 36) := by simp only [s36, hs35_pc, pc_setPC, bv64_add_4_mul 0x10e0 35 (by decide)]
    refine RunsP.step_sd codeAt_verify_p2 (k := 36) (addr := 0x2410 + 16 * t + 8) rfl hs36_pc (by decide)
      (by simp only [s36, MachineState.getReg_setPC, getReg_setMem, hs35_s6, sext12_nat 8 (by decide),
            bv64_add_ofNat (0x2410 + 16 * t) 8 (by dsimp [FORS_TREES] at ht_lt; omega)])
      (by omega) hbd_f.2.2.2.2.2.2.2.2.2.2.2.2.2 ?_
    set s37 := (s36.setMem (BitVec.ofNat 64 (0x2410 + 16 * t + 8)) (s36.getReg rS1)).setPC (s36.pc + 4)
    have hs37_pc : s37.pc = BitVec.ofNat 64 (0x10e0 + 4 * 37) := by simp only [s37, hs36_pc, pc_setPC, bv64_add_4_mul 0x10e0 36 (by decide)]
    refine RunsP.step_alu codeAt_verify_p2 (k := 37) rfl hs37_pc (by decide) trivial (by decide) rfl ?_
    set s38 := execInstrBr s37 (.ADDI rS6 rS6 (imm12 16))
    have hs38_pc : s38.pc = BitVec.ofNat 64 (0x10e0 + 4 * 38) := by simp only [s38, execInstrBr, hs37_pc, pc_setPC, bv64_add_4_mul 0x10e0 37 (by decide)]
    refine RunsP.step_alu codeAt_verify_p2 (k := 38) rfl hs38_pc (by decide) trivial (by decide) rfl ?_
    set s39 := execInstrBr s38 (.ADDI rS5 rS5 (imm12 1))
    have hs39_pc : s39.pc = BitVec.ofNat 64 (0x10e0 + 4 * 39) := by simp only [s39, execInstrBr, hs38_pc, pc_setPC, bv64_add_4_mul 0x10e0 38 (by decide)]
    refine RunsP.step_alu codeAt_verify_p2 (k := 39) rfl hs39_pc (by decide) trivial (by decide) rfl ?_
    set s40 := execInstrBr s39 (.ADDI rT1 rZero (imm12 9))
    have hs40_pc : s40.pc = BitVec.ofNat 64 (0x10e0 + 4 * 40) := by simp only [s40, execInstrBr, hs39_pc, pc_setPC, bv64_add_4_mul 0x10e0 39 (by decide)]
    have hs40_s5 : s40.getReg rS5 = BitVec.ofNat 64 (t + 1) := by
      simp only [s40, s39, s38, s37, s36, execInstrBr, MachineState.getReg_setPC, getReg_setMem,
        reg_ne_get (show rT1 ≠ rS5 by decide), reg_eq_get (show rS5 ≠ .x0 by decide),
        reg_ne_get (show rS6 ≠ rS5 by decide), hs35_reg_s6 rS5 (by simp),
        hs6_reg rS5 (by decide) (by decide) (by decide) (by decide), hs5,
        sext12_nat 1 (by decide), bv64_add_ofNat t 1 (by dsimp [FORS_TREES] at ht_lt; omega)]
    have hs40_t1 : s40.getReg rT1 = BitVec.ofNat 64 9 := by
      simp only [s40, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rT1 ≠ .x0 by decide),
        getReg_x0, bv64_zero_imm12 9 (by decide)]
    have hs40_reg : ∀ r, r ≠ rT1 → r ≠ rS5 → r ≠ rS6 → s40.getReg r = s35.getReg r := fun r h1 h2 h3 => by
      simp only [s40, s39, s38, s37, s36, execInstrBr, MachineState.getReg_setPC, getReg_setMem,
        reg_ne_get h1.symm, reg_ne_get h2.symm, reg_ne_get h3.symm]
    have hs40_out_v : MemAgree OutsideVerifyScratch s s40 := by
      intro a ha
      have h1 : OutsideScratch a.toNat := by have := ha.1; unfold OutsideScratch Outside QBUF1_BASE; dsimp [Outside] at this; omega
      have hne0 : a ≠ BitVec.ofNat 64 (0x2410 + 16 * t) := by
        intro h; have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [FORS_TREES] at ht_lt; omega)] at this
        have := ha.1; dsimp [Outside] at this; dsimp [FORS_TREES] at ht_lt; omega
      have hne1 : a ≠ BitVec.ofNat 64 (0x2410 + 16 * t + 8) := by
        intro h; have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [FORS_TREES] at ht_lt; omega)] at this
        have := ha.1; dsimp [Outside] at this; dsimp [FORS_TREES] at ht_lt; omega
      simp only [s40, s39, s38, s37, s36, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
        MachineState.getMem_setMem_ne hne1, MachineState.getMem_setMem_ne hne0, hs35_out_s a h1]
    have hroots_next : ∀ i : Fin FORS_TREES, i.val < t + 1 →
        s40.getMem (BitVec.ofNat 64 (0x2410 + 16 * i.val)) = nodeLo (Function.update roots ⟨t, ht_lt⟩ tRoot i) ∧
        s40.getMem (BitVec.ofNat 64 (0x2410 + 16 * i.val + 8)) = nodeHi (Function.update roots ⟨t, ht_lt⟩ tRoot i) := by
      intro i hi
      by_cases heq : i.val = t
      · have hf : i = ⟨t, ht_lt⟩ := Fin.ext heq; subst hf; simp only [Function.update_self]
        have hne : BitVec.ofNat 64 (0x2410 + 16 * t) ≠ BitVec.ofNat 64 (0x2410 + 16 * t + 8) :=
          bv64_ne_ofNat (by omega) (by dsimp [FORS_TREES] at ht_lt; omega) (by dsimp [FORS_TREES] at ht_lt; omega)
        constructor
        · simp only [s40, s39, s38, s37, s36, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
            MachineState.getMem_setMem_ne hne, MachineState.getMem_setMem_eq, hs35_s0]
        · simp only [s40, s39, s38, s37, s36, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
            MachineState.getMem_setMem_eq, MachineState.getReg_setPC, getReg_setMem, hs35_s1]
      · have hne : i ≠ ⟨t, ht_lt⟩ := fun h => heq (congrArg Fin.val h)
        simp only [Function.update_of_ne hne]
        have hilt : i.val < t := by omega
        have hne00 : BitVec.ofNat 64 (0x2410 + 16 * i.val) ≠ BitVec.ofNat 64 (0x2410 + 16 * t) :=
          bv64_ne_ofNat (by omega) (by dsimp [FORS_TREES] at ht_lt; omega) (by dsimp [FORS_TREES] at ht_lt; omega)
        have hne01 : BitVec.ofNat 64 (0x2410 + 16 * i.val) ≠ BitVec.ofNat 64 (0x2410 + 16 * t + 8) :=
          bv64_ne_ofNat (by omega) (by dsimp [FORS_TREES] at ht_lt; omega) (by dsimp [FORS_TREES] at ht_lt; omega)
        have hne10 : BitVec.ofNat 64 (0x2410 + 16 * i.val + 8) ≠ BitVec.ofNat 64 (0x2410 + 16 * t) :=
          bv64_ne_ofNat (by omega) (by dsimp [FORS_TREES] at ht_lt; omega) (by dsimp [FORS_TREES] at ht_lt; omega)
        have hne11 : BitVec.ofNat 64 (0x2410 + 16 * i.val + 8) ≠ BitVec.ofNat 64 (0x2410 + 16 * t + 8) :=
          bv64_ne_ofNat (by omega) (by dsimp [FORS_TREES] at ht_lt; omega) (by dsimp [FORS_TREES] at ht_lt; omega)
        simp only [s40, s39, s38, s37, s36, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
          MachineState.getMem_setMem_ne hne01, MachineState.getMem_setMem_ne hne00,
          MachineState.getMem_setMem_ne hne11, MachineState.getMem_setMem_ne hne10]
        rw [hs35_out_s _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [FORS_TREES] at ht_lt; omega)]; unfold OutsideScratch Outside QBUF1_BASE; omega),
            hs35_out_s _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [FORS_TREES] at ht_lt; omega)]; unfold OutsideScratch Outside QBUF1_BASE; omega)]
        exact hroots i hilt
    refine RunsP.step_alu codeAt_verify_p2 (k := 40) rfl hs40_pc (by decide)
      (supported_of_codeAt codeAt_verify_p2 (k := 40) rfl) (by decide) rfl ?_
    set s41 := execInstrBr s40 (.BNE rS5 rT1 (imm13 (-160)))
    cases k with
    | zero =>
      have ht8 : t + 1 = 9 := by dsimp [FORS_TREES] at hsum; omega
      have hbne : (BitVec.ofNat 64 (t + 1) != BitVec.ofNat 64 9) = false := by rw [ht8]; decide
      have hs41_pc : s41.pc = BitVec.ofNat 64 (0x10e0 + 4 * 41) := by
        simp only [s41, execInstrBr, hs40_s5, hs40_t1, hbne, Bool.false_eq_true, ↓reduceIte,
          pc_setPC, hs40_pc, bv64_add_4_mul 0x10e0 40 (by decide)]
      have hs41_reg : ∀ r, s41.getReg r = s40.getReg r := fun r => by
        simp only [s41, execInstrBr, hs40_s5, hs40_t1, hbne, Bool.false_eq_true, ↓reduceIte, MachineState.getReg_setPC]
      have hs41_mem : ∀ a, s41.getMem a = s40.getMem a := fun a => by
        simp only [s41, execInstrBr, hs40_s5, hs40_t1, hbne, Bool.false_eq_true, ↓reduceIte, MachineState.getMem_setPC]
      simp only [verifyForsLoop, Nat.zero_mul]
      refine RunsP.ret ⟨hs41_pc, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hs41_reg, hs40_reg rGp (by decide) (by decide) (by decide), hs35_reg_s6 rGp (by simp),
            hs6_reg rGp (by decide) (by decide) (by decide) (by decide), hgp]
      · rw [hs41_reg, hs40_reg rS2 (by decide) (by decide) (by decide), hs35_s2]
        exact congrArg (BitVec.ofNat 64) (by dsimp [FORS_HEIGHT]; omega)
      · rw [hs41_reg, hs40_reg rS3 (by decide) (by decide) (by decide), hs35_reg_s6 rS3 (by simp),
            hs6_reg rS3 (by decide) (by decide) (by decide) (by decide), hs3]
      · rw [hs41_reg, hs40_reg rS4 (by decide) (by decide) (by decide), hs35_reg_s6 rS4 (by simp),
            hs6_reg rS4 (by decide) (by decide) (by decide) (by decide), hs4]
      · intro r hr; rcases hr with rfl | rfl | rfl <;>
          rw [hs41_reg, hs40_reg _ (by decide) (by decide) (by decide), hs35_reg_s6 _ (by simp),
              hs6_reg _ (by decide) (by decide) (by decide) (by decide)]
      · intro i; rw [hs41_mem, hs41_mem]; exact hroots_next i (by have := i.isLt; dsimp [FORS_TREES] at this; omega)
      · intro a ha; rw [hs41_mem, hs40_out_v a ha]
    | succ k' =>
      have hbne : (BitVec.ofNat 64 (t + 1) != BitVec.ofNat 64 9) = true := by
        rw [bv64_bne_iff (t + 1) 9 (by dsimp [FORS_TREES] at hsum; omega) (by decide)]
        simp; dsimp [FORS_TREES] at hsum; omega
      have hs41_pc : s41.pc = BitVec.ofNat 64 (0x10e0 + 4 * 0) := by
        simp only [s41, execInstrBr, hs40_s5, hs40_t1, hbne, ↓reduceIte, pc_setPC, hs40_pc]
        rw [bv64_add_sext13 (0x10e0 + 4 * 40) (-160) (by decide) (by omega) (by omega) (by decide) (by decide)]; rfl
      have hs41_reg : ∀ r, s41.getReg r = s40.getReg r := fun r => by
        simp only [s41, execInstrBr, hs40_s5, hs40_t1, hbne, ↓reduceIte, MachineState.getReg_setPC]
      have hs41_mem : ∀ a, s41.getMem a = s40.getMem a := fun a => by
        simp only [s41, execInstrBr, hs40_s5, hs40_t1, hbne, ↓reduceIte, MachineState.getMem_setPC]
      have hs41_out : MemAgree OutsideVerifyScratch s s41 := fun a ha => (hs41_mem a).trans (hs40_out_v a ha)
      have hrec := ih (t + 1) (Nat.succ_pos k') (by omega) (Function.update roots ⟨t, ht_lt⟩ tRoot) s41 hs41_pc
        (by rw [hs41_reg, hs40_reg rGp (by decide) (by decide) (by decide), hs35_reg_s6 rGp (by simp),
              hs6_reg rGp (by decide) (by decide) (by decide) (by decide), hgp])
        (by rw [hs41_reg, hs40_reg rS2 (by decide) (by decide) (by decide), hs35_s2]
            exact congrArg (BitVec.ofNat 64) (by dsimp [FORS_HEIGHT]; omega))
        (by rw [hs41_reg, hs40_reg rS3 (by decide) (by decide) (by decide), hs35_reg_s6 rS3 (by simp),
              hs6_reg rS3 (by decide) (by decide) (by decide) (by decide), hs3])
        (by rw [hs41_reg, hs40_reg rS4 (by decide) (by decide) (by decide), hs35_reg_s6 rS4 (by simp),
              hs6_reg rS4 (by decide) (by decide) (by decide) (by decide), hs4])
        (by rw [hs41_reg, hs40_s5])
        (by rw [hs41_reg]
            simp only [s40, s39, s38, s37, s36, execInstrBr, MachineState.getReg_setPC, getReg_setMem,
              reg_ne_get (show rT1 ≠ rS6 by decide), reg_ne_get (show rS5 ≠ rS6 by decide),
              reg_eq_get (show rS6 ≠ .x0 by decide), hs35_s6, sext12_nat 16 (by decide),
              bv64_add_ofNat (0x2410 + 16 * t) 16 (by dsimp [FORS_TREES] at ht_lt; omega)]
            exact congrArg (BitVec.ofNat 64) (by omega))
        (by rw [hs41_reg, hs40_reg rS7 (by decide) (by decide) (by decide), hs35_reg_s6 rS7 (by simp), hs6_s78.1])
        (by rw [hs41_reg, hs40_reg rS8 (by decide) (by decide) (by decide), hs35_reg_s6 rS8 (by simp), hs6_s78.2])
        (hvin.of_memAgree hs41_out)
        (fun i hi => by rw [hs41_mem, hs41_mem]; exact hroots_next i hi)
      refine hrec.conseq_post fun res s' ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ => ⟨h1, h2, h3, h4, h5, ?_, h7, hs41_out.trans h8⟩
      intro r hr; rw [h6 r hr]
      rcases hr with rfl | rfl | rfl <;>
        rw [hs41_reg, hs40_reg _ (by decide) (by decide) (by decide), hs35_reg_s6 _ (by simp),
            hs6_reg _ (by decide) (by decide) (by decide) (by decide)]

/-! ### 5. `verify_wots_loop` (`verifyPhase4[0..32]`, base `0x1294`) -/

set_option maxHeartbeats 1600000 in
theorem verify_wots_loop (msg : Message) (pk : PublicKey) (sigBytes : Bytes SIG_BYTES)
    (l : Nat) (hl : l < HT_LAYERS) (tree leaf : Nat) (htree : tree < 2 ^ 64) (hleaf : leaf < 512)
    (d : Node) :
    ∀ (rem j : Nat) (_hrem : 0 < rem) (_hsum : j + rem = WOTS_LEN)
      (ends : Fin WOTS_LEN → Node) (s : MachineState),
      s.pc = BitVec.ofNat 64 (0x1294 + 4 * 0) →
      s.getReg rGp = BitVec.ofNat 64 GP_BASE →
      s.getReg rS2 = BitVec.ofNat 64 (2112 + 480 * l + 16 * j) →
      s.getReg rS3 = BitVec.ofNat 64 tree →
      s.getReg rS4 = BitVec.ofNat 64 leaf →
      s.getReg rS5 = BitVec.ofNat 64 l →
      s.getReg rS6 = BitVec.ofNat 64 (0x2410 + 16 * j) →
      s.getReg rS7 = nodeLo (d >>> wotsBitOffset j) →
      s.getReg rS8 = nodeHi (d >>> wotsBitOffset j) →
      s.getReg rS11 = BitVec.ofNat 64 j →
      VerifyInputsMem msg pk sigBytes s →
      (∀ i : Fin WOTS_LEN, i.val < j →
        s.getMem (BitVec.ofNat 64 (0x2410 + 16 * i.val)) = nodeLo (ends i) ∧
        s.getMem (BitVec.ofNat 64 (0x2410 + 16 * i.val + 8)) = nodeHi (ends i)) →
      RunsP verifyImage s
        (verifyWotsLoop (decodeSig sigBytes) l hl tree leaf d rem j ends)
        (fun res s' =>
          s'.pc = BitVec.ofNat 64 (0x1294 + 4 * 33) ∧
          s'.getReg rGp = BitVec.ofNat 64 GP_BASE ∧
          s'.getReg rS2 = BitVec.ofNat 64 (2112 + 480 * l + 336) ∧
          (∀ r, r = rSp ∨ r = rS3 ∨ r = rS4 ∨ r = rS5 ∨ r = rS9 ∨ r = rS10 → s'.getReg r = s.getReg r) ∧
          (∀ i : Fin WOTS_LEN,
            s'.getMem (BitVec.ofNat 64 (0x2410 + 16 * i.val)) = nodeLo (res i) ∧
            s'.getMem (BitVec.ofNat 64 (0x2410 + 16 * i.val + 8)) = nodeHi (res i)) ∧
          MemAgree (fun a => OutsideScratch a ∧ Outside 0x2400 0x2580 a) s s')
        (rem * 38 + 11 * wotsRemSteps d j)
        (rem * 38 + (10 + ORACLE_QUERY_RISCV_CYCLES) * wotsRemSteps d j) := by
  intro rem
  induction rem with
  | zero => intro _ hrem; omega
  | succ k ih =>
    intro j _ hsum ends s hpc hgp hs2 hs3 hs4 hs5 hs6 hs7 hs8 hs11 hvin hends
    have hj_lt : j < WOTS_LEN := by dsimp [WOTS_LEN] at hsum ⊢; omega
    have hl256 : l < 256 := by dsimp [HT_LAYERS] at hl; omega
    set sig := decodeSig sigBytes
    set dj := wotsDigit d j
    set mj := wotsMaxDigit j
    have hdj_le : dj ≤ mj := wotsDigit_le_max d j
    have hmj_le : mj ≤ 127 := by unfold mj wotsMaxDigit; split_ifs <;> omega
    have hrem_eq : wotsRemSteps d j = (mj - dj) + wotsRemSteps d (j + 1) := wotsRemSteps_step d j hj_lt
    have hbd_w : (2112 + 480 * l + 16 * j) + 8 ≤ MEMORY_BYTES ∧
        (2112 + 480 * l + 16 * j + 8) + 8 ≤ MEMORY_BYTES ∧
        (0x2410 + 16 * j) + 8 ≤ MEMORY_BYTES ∧ (0x2410 + 16 * j + 8) + 8 ≤ MEMORY_BYTES := by
      dsimp [MEMORY_BYTES, HT_LAYERS, WOTS_LEN] at hl hj_lt ⊢; omega
    -- Unfold 1 step of `verifyWotsLoop`
    have hspec :
        verifyWotsLoop sig l hl tree leaf d (k + 1) j ends =
        (wotsChain l tree leaf j dj (mj - dj) (sig.wotsSig ⟨l, hl⟩ ⟨j, hj_lt⟩) >>= fun e =>
          verifyWotsLoop sig l hl tree leaf d k (j + 1) (Function.update ends ⟨j, hj_lt⟩ e)) := by
      conv_lhs => unfold verifyWotsLoop
      rw [dif_pos hj_lt]
    rw [hspec]
    -- Factor out common continuation from `[15]` (`vw_run`)!
    have hfrom15 : ∀ s15 : MachineState,
        s15.pc = BitVec.ofNat 64 (0x1294 + 4 * 15) →
        s15.getReg rA5 = BitVec.ofNat 64 dj →
        s15.getReg rT2 = BitVec.ofNat 64 mj →
        s15.getReg rS7 = nodeLo (d >>> wotsBitOffset (j + 1)) →
        s15.getReg rS8 = nodeHi (d >>> wotsBitOffset (j + 1)) →
        (∀ r, r ≠ rT1 → r ≠ rT2 → r ≠ rT3 → r ≠ rA5 → r ≠ rS7 → r ≠ rS8 → s15.getReg r = s.getReg r) →
        (∀ a, s15.getMem a = s.getMem a) →
        RunsP verifyImage s15
          (wotsChain l tree leaf j dj (mj - dj) (sig.wotsSig ⟨l, hl⟩ ⟨j, hj_lt⟩) >>= fun e =>
            verifyWotsLoop sig l hl tree leaf d k (j + 1) (Function.update ends ⟨j, hj_lt⟩ e))
          (fun res s' =>
            s'.pc = BitVec.ofNat 64 (0x1294 + 4 * 33) ∧
            s'.getReg rGp = BitVec.ofNat 64 GP_BASE ∧
            s'.getReg rS2 = BitVec.ofNat 64 (2112 + 480 * l + 336) ∧
            (∀ r, r = rSp ∨ r = rS3 ∨ r = rS4 ∨ r = rS5 ∨ r = rS9 ∨ r = rS10 → s'.getReg r = s.getReg r) ∧
            (∀ i : Fin WOTS_LEN,
              s'.getMem (BitVec.ofNat 64 (0x2410 + 16 * i.val)) = nodeLo (res i) ∧
              s'.getMem (BitVec.ofNat 64 (0x2410 + 16 * i.val + 8)) = nodeHi (res i)) ∧
            MemAgree (fun a => OutsideScratch a ∧ Outside 0x2400 0x2580 a) s s')
          (12 + (11 + 11 * (mj - dj)) + (6 + (k * 38 + 11 * wotsRemSteps d (j + 1))))
          (12 + (11 + (10 + ORACLE_QUERY_RISCV_CYCLES) * (mj - dj)) +
            (6 + (k * 38 + (10 + ORACLE_QUERY_RISCV_CYCLES) * wotsRemSteps d (j + 1)))) := by
      intro s15 hs15_pc hs15_a5 hs15_t2 hs15_s7 hs15_s8 hs15_reg hs15_mem
      have hs15_s2 : s15.getReg rS2 = BitVec.ofNat 64 (2112 + 480 * l + 16 * j) := by
        rw [hs15_reg rS2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs2]
      rw [show 12 + (11 + 11 * (mj - dj)) + (6 + (k * 38 + 11 * wotsRemSteps d (j + 1))) =
            (((((((((((((11 + 11 * (mj - dj)) + (6 + (k * 38 + 11 * wotsRemSteps d (j + 1)))) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1 by omega,
          show 12 + (11 + (10 + ORACLE_QUERY_RISCV_CYCLES) * (mj - dj)) +
              (6 + (k * 38 + (10 + ORACLE_QUERY_RISCV_CYCLES) * wotsRemSteps d (j + 1))) =
            (((((((((((((11 + (10 + ORACLE_QUERY_RISCV_CYCLES) * (mj - dj)) +
              (6 + (k * 38 + (10 + ORACLE_QUERY_RISCV_CYCLES) * wotsRemSteps d (j + 1)))) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1 by omega]
      -- [15..26] (12 steps) -> JAL subWotsChain (`0x13dc`)
      refine RunsP.step_alu codeAt_verify_p4 (k := 15) rfl hs15_pc (by decide) trivial (by decide) rfl ?_
      set s16 := execInstrBr s15 (.SUB rA6 rT2 rA5)
      have hs16_pc : s16.pc = BitVec.ofNat 64 (0x1294 + 4 * 16) := by simp only [s16, execInstrBr, hs15_pc, pc_setPC, bv64_add_4_mul 0x1294 15 (by decide)]
      refine RunsP.step_ld codeAt_verify_p4 (k := 16) (addr := 2112 + 480 * l + 16 * j) rfl hs16_pc (by decide)
        (by simp only [s16, execInstrBr, MachineState.getReg_setPC, reg_ne_get (show rA6 ≠ rS2 by decide),
              hs15_s2, sext12_nat 0 (by decide), bv64_add_ofNat (2112 + 480 * l + 16 * j) 0 (by dsimp [HT_LAYERS, WOTS_LEN] at hl hj_lt; omega), Nat.add_zero])
        (by omega) hbd_w.1 ?_
      set s17 := (s16.setReg rS0 (s16.getMem (BitVec.ofNat 64 (2112 + 480 * l + 16 * j)))).setPC (s16.pc + 4)
      have hs17_pc : s17.pc = BitVec.ofNat 64 (0x1294 + 4 * 17) := by simp only [s17, hs16_pc, pc_setPC, bv64_add_4_mul 0x1294 16 (by decide)]
      refine RunsP.step_ld codeAt_verify_p4 (k := 17) (addr := 2112 + 480 * l + 16 * j + 8) rfl hs17_pc (by decide)
        (by simp only [s17, s16, execInstrBr, MachineState.getReg_setPC, reg_ne_get (show rS0 ≠ rS2 by decide),
              reg_ne_get (show rA6 ≠ rS2 by decide), hs15_s2, sext12_nat 8 (by decide),
              bv64_add_ofNat (2112 + 480 * l + 16 * j) 8 (by dsimp [HT_LAYERS, WOTS_LEN] at hl hj_lt; omega)])
        (by omega) hbd_w.2.1 ?_
      set s18 := (s17.setReg rS1 (s17.getMem (BitVec.ofNat 64 (2112 + 480 * l + 16 * j + 8)))).setPC (s17.pc + 4)
      have hs18_pc : s18.pc = BitVec.ofNat 64 (0x1294 + 4 * 18) := by simp only [s18, hs17_pc, pc_setPC, bv64_add_4_mul 0x1294 17 (by decide)]
      refine RunsP.step_alu codeAt_verify_p4 (k := 18) rfl hs18_pc (by decide) trivial (by decide) rfl ?_
      set s19 := execInstrBr s18 (.ADDI rS2 rS2 (imm12 16))
      have hs19_pc : s19.pc = BitVec.ofNat 64 (0x1294 + 4 * 19) := by simp only [s19, execInstrBr, hs18_pc, pc_setPC, bv64_add_4_mul 0x1294 18 (by decide)]
      refine RunsP.step_alu codeAt_verify_p4 (k := 19) rfl hs19_pc (by decide) trivial (by decide) rfl ?_
      set s20 := execInstrBr s19 (.SLLI rA3 rS5 8#6)
      have hs20_pc : s20.pc = BitVec.ofNat 64 (0x1294 + 4 * 20) := by simp only [s20, execInstrBr, hs19_pc, pc_setPC, bv64_add_4_mul 0x1294 19 (by decide)]
      refine RunsP.step_alu codeAt_verify_p4 (k := 20) rfl hs20_pc (by decide) trivial (by decide) rfl ?_
      set s21 := execInstrBr s20 (.SLLI rT1 rS4 16#6)
      have hs21_pc : s21.pc = BitVec.ofNat 64 (0x1294 + 4 * 21) := by simp only [s21, execInstrBr, hs20_pc, pc_setPC, bv64_add_4_mul 0x1294 20 (by decide)]
      refine RunsP.step_alu codeAt_verify_p4 (k := 21) rfl hs21_pc (by decide) trivial (by decide) rfl ?_
      set s22 := execInstrBr s21 (.OR rA3 rA3 rT1)
      have hs22_pc : s22.pc = BitVec.ofNat 64 (0x1294 + 4 * 22) := by simp only [s22, execInstrBr, hs21_pc, pc_setPC, bv64_add_4_mul 0x1294 21 (by decide)]
      refine RunsP.step_alu codeAt_verify_p4 (k := 22) rfl hs22_pc (by decide) trivial (by decide) rfl ?_
      set s23 := execInstrBr s22 (.SLLI rT1 rS11 40#6)
      have hs23_pc : s23.pc = BitVec.ofNat 64 (0x1294 + 4 * 23) := by simp only [s23, execInstrBr, hs22_pc, pc_setPC, bv64_add_4_mul 0x1294 22 (by decide)]
      refine RunsP.step_alu codeAt_verify_p4 (k := 23) rfl hs23_pc (by decide) trivial (by decide) rfl ?_
      set s24 := execInstrBr s23 (.OR rA3 rA3 rT1)
      have hs24_pc : s24.pc = BitVec.ofNat 64 (0x1294 + 4 * 24) := by simp only [s24, execInstrBr, hs23_pc, pc_setPC, bv64_add_4_mul 0x1294 23 (by decide)]
      refine RunsP.step_alu codeAt_verify_p4 (k := 24) rfl hs24_pc (by decide) trivial (by decide) rfl ?_
      set s25 := execInstrBr s24 (.ORI rA3 rA3 (imm12 9))
      have hs25_pc : s25.pc = BitVec.ofNat 64 (0x1294 + 4 * 25) := by simp only [s25, execInstrBr, hs24_pc, pc_setPC, bv64_add_4_mul 0x1294 24 (by decide)]
      refine RunsP.step_alu codeAt_verify_p4 (k := 25) rfl hs25_pc (by decide) trivial (by decide) rfl ?_
      set s26 := execInstrBr s25 (.ADDI rA4 rS3 (imm12 0))
      have hs26_pc : s26.pc = BitVec.ofNat 64 (0x1294 + 4 * 26) := by simp only [s26, execInstrBr, hs25_pc, pc_setPC, bv64_add_4_mul 0x1294 25 (by decide)]
      refine RunsP.step_alu codeAt_verify_p4 (k := 26) rfl hs26_pc (by decide)
        (supported_of_codeAt codeAt_verify_p4 (k := 26) rfl) (by decide) rfl ?_
      set s27_call := execInstrBr s26 (.JAL rRa (imm21 224))
      have hs27c_pc : s27_call.pc = BitVec.ofNat 64 0x13dc := by
        simp only [s27_call, execInstrBr, pc_setPC, hs26_pc]
        rw [bv64_add_sext21 (0x1294 + 4 * 26) 224 (by decide) (by omega) (by omega) (by decide) (by decide)]; rfl
      have hs27c_reg : ∀ r, r ≠ rRa → r ≠ rT1 → r ≠ rA3 → r ≠ rA4 → r ≠ rA6 → r ≠ rS0 → r ≠ rS1 → r ≠ rS2 →
          s27_call.getReg r = s15.getReg r := fun r h1 h2 h3 h4 h5 h6 h7 h8 => by
        simp only [s27_call, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, execInstrBr,
          MachineState.getReg_setPC, reg_ne_get h1.symm, reg_ne_get h4.symm, reg_ne_get h3.symm,
          reg_ne_get h2.symm, reg_ne_get h8.symm, reg_ne_get h7.symm, reg_ne_get h6.symm, reg_ne_get h5.symm]
      have hs27c_mem : ∀ a, s27_call.getMem a = s.getMem a := fun a => by
        simp only [s27_call, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, execInstrBr,
          MachineState.getMem_setPC, MachineState.getMem_setReg, hs15_mem]
      have hws_lj := hvin.sig_wotsSig ⟨l, hl⟩ ⟨j, hj_lt⟩
      have hwc := subWotsChain_runs (retPC := 0x1294 + 4 * 27) (layer := l) (tree := tree) (leaf := leaf)
        (chain := j) (start := dj) (steps := mj - dj) (x := sig.wotsSig ⟨l, hl⟩ ⟨j, hj_lt⟩)
        codeAt_verify_wotsChain (by decide) hl256 (by omega) (by dsimp [WOTS_LEN] at hj_lt; omega) htree
        (by omega) (by decide) (by decide) hs27c_pc
        (by rw [hs27c_reg rGp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hs15_reg rGp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hgp])
        (by simp only [s27_call, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rRa ≠ .x0 by decide),
              hs26_pc, bv64_add_4_mul 0x1294 26 (by decide)])
        (by simp only [s27_call, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, execInstrBr,
              MachineState.getReg_setPC, reg_ne_get (show rRa ≠ rA3 by decide),
              reg_ne_get (show rA4 ≠ rA3 by decide), reg_eq_get (show rA3 ≠ .x0 by decide),
              reg_eq_get (show rT1 ≠ .x0 by decide), reg_ne_get (show rT1 ≠ rA3 by decide),
              reg_ne_get (show rA3 ≠ rS11 by decide), reg_ne_get (show rT1 ≠ rS11 by decide),
              reg_ne_get (show rS2 ≠ rS11 by decide), reg_ne_get (show rS1 ≠ rS11 by decide),
              reg_ne_get (show rS0 ≠ rS11 by decide), reg_ne_get (show rA6 ≠ rS11 by decide),
              reg_ne_get (show rA3 ≠ rS4 by decide), reg_ne_get (show rS2 ≠ rS4 by decide),
              reg_ne_get (show rS1 ≠ rS4 by decide), reg_ne_get (show rS0 ≠ rS4 by decide),
              reg_ne_get (show rA6 ≠ rS4 by decide),
              reg_ne_get (show rS2 ≠ rS5 by decide), reg_ne_get (show rS1 ≠ rS5 by decide),
              reg_ne_get (show rS0 ≠ rS5 by decide), reg_ne_get (show rA6 ≠ rS5 by decide),
              hs15_reg rS5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs5,
              hs15_reg rS4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs4,
              hs15_reg rS11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs11,
              show (8#6 : BitVec 6).toNat = 8 by decide, show (16#6 : BitVec 6).toNat = 16 by decide,
              show (40#6 : BitVec 6).toNat = 40 by decide, sext12_nat 9 (by decide)]
            exact hdr0_wotsChain_base_eq l leaf j hl256 (by omega) hj_lt)
        (by simp only [s27_call, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, execInstrBr,
              MachineState.getReg_setPC, reg_ne_get (show rRa ≠ rA4 by decide),
              reg_eq_get (show rA4 ≠ .x0 by decide), reg_ne_get (show rA3 ≠ rS3 by decide),
              reg_ne_get (show rT1 ≠ rS3 by decide), reg_ne_get (show rS2 ≠ rS3 by decide),
              reg_ne_get (show rS1 ≠ rS3 by decide), reg_ne_get (show rS0 ≠ rS3 by decide),
              reg_ne_get (show rA6 ≠ rS3 by decide),
              hs15_reg rS3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs3,
              sext12_nat 0 (by decide), BitVec.add_zero])
        (by rw [hs27c_reg rA5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs15_a5])
        (by simp only [s27_call, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, execInstrBr,
              MachineState.getReg_setPC, reg_ne_get (show rRa ≠ rA6 by decide),
              reg_ne_get (show rA4 ≠ rA6 by decide), reg_ne_get (show rA3 ≠ rA6 by decide),
              reg_ne_get (show rT1 ≠ rA6 by decide), reg_ne_get (show rS2 ≠ rA6 by decide),
              reg_ne_get (show rS1 ≠ rA6 by decide), reg_ne_get (show rS0 ≠ rA6 by decide),
              reg_eq_get (show rA6 ≠ .x0 by decide), hs15_t2, hs15_a5]
            exact bv64_sub_ofNat mj dj hdj_le (by omega))
        (by simp only [s27_call, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, execInstrBr,
              MachineState.getReg_setPC, reg_ne_get (show rRa ≠ rS0 by decide),
              reg_ne_get (show rA4 ≠ rS0 by decide), reg_ne_get (show rA3 ≠ rS0 by decide),
              reg_ne_get (show rT1 ≠ rS0 by decide), reg_ne_get (show rS2 ≠ rS0 by decide),
              reg_ne_get (show rS1 ≠ rS0 by decide), reg_eq_get (show rS0 ≠ .x0 by decide),
              MachineState.getMem_setPC, MachineState.getMem_setReg, hs15_mem]
            exact hws_lj.1)
        (by simp only [s27_call, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, execInstrBr,
              MachineState.getReg_setPC, reg_ne_get (show rRa ≠ rS1 by decide),
              reg_ne_get (show rA4 ≠ rS1 by decide), reg_ne_get (show rA3 ≠ rS1 by decide),
              reg_ne_get (show rT1 ≠ rS1 by decide), reg_ne_get (show rS2 ≠ rS1 by decide),
              reg_eq_get (show rS1 ≠ .x0 by decide), MachineState.getMem_setPC, MachineState.getMem_setReg,
              hs15_mem]
            exact hws_lj.2)
      refine RunsP.bind hwc ?_
      intro e s27 hs27
      rcases hs27 with ⟨hs27_pc, hs27_s0, hs27_s1, _, _, hs27_reg, hs27_agree⟩
      have hs27_s6 : s27.getReg rS6 = BitVec.ofNat 64 (0x2410 + 16 * j) := by
        rw [hs27_reg rS6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hs27c_reg rS6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hs15_reg rS6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs6]
      have hs27_s2 : s27.getReg rS2 = BitVec.ofNat 64 (2112 + 480 * l + 16 * (j + 1)) := by
        rw [hs27_reg rS2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        simp only [s27_call, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, execInstrBr,
          MachineState.getReg_setPC, reg_ne_get (show rRa ≠ rS2 by decide),
          reg_ne_get (show rA4 ≠ rS2 by decide), reg_ne_get (show rA3 ≠ rS2 by decide),
          reg_ne_get (show rT1 ≠ rS2 by decide), reg_eq_get (show rS2 ≠ .x0 by decide),
          reg_ne_get (show rS1 ≠ rS2 by decide), reg_ne_get (show rS0 ≠ rS2 by decide),
          reg_ne_get (show rA6 ≠ rS2 by decide), hs15_s2, sext12_nat 16 (by decide),
          bv64_add_ofNat (2112 + 480 * l + 16 * j) 16 (by dsimp [HT_LAYERS, WOTS_LEN] at hl hj_lt; omega)]
        exact congrArg (BitVec.ofNat 64) (by omega)
      have hs27_reg_s15 : ∀ r, r = rGp ∨ r = rSp ∨ r = rS3 ∨ r = rS4 ∨ r = rS5 ∨ r = rS7 ∨ r = rS8 ∨ r = rS9 ∨ r = rS10 ∨ r = rS11 →
          s27.getReg r = s15.getReg r := by
        intro r hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (rw [hs27_reg _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
               hs27c_reg _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)])
      -- [27..32] Store end node, advance s6, s11, branch!
      rw [show 6 + (k * 38 + 11 * wotsRemSteps d (j + 1)) = ((((((k * 38 + 11 * wotsRemSteps d (j + 1)) + 1) + 1) + 1) + 1) + 1) + 1 by omega,
          show 6 + (k * 38 + (10 + ORACLE_QUERY_RISCV_CYCLES) * wotsRemSteps d (j + 1)) =
            ((((((k * 38 + (10 + ORACLE_QUERY_RISCV_CYCLES) * wotsRemSteps d (j + 1)) + 1) + 1) + 1) + 1) + 1) + 1 by omega]
      refine RunsP.step_sd codeAt_verify_p4 (k := 27) (addr := 0x2410 + 16 * j) rfl hs27_pc (by decide)
        (by rw [hs27_s6, sext12_nat 0 (by decide), bv64_add_ofNat (0x2410 + 16 * j) 0 (by dsimp [WOTS_LEN] at hj_lt; omega), Nat.add_zero])
        (by omega) hbd_w.2.2.1 ?_
      set s28 := (s27.setMem (BitVec.ofNat 64 (0x2410 + 16 * j)) (s27.getReg rS0)).setPC (s27.pc + 4)
      have hs28_pc : s28.pc = BitVec.ofNat 64 (0x1294 + 4 * 28) := by simp only [s28, hs27_pc, pc_setPC, bv64_add_4_mul 0x1294 27 (by decide)]
      refine RunsP.step_sd codeAt_verify_p4 (k := 28) (addr := 0x2410 + 16 * j + 8) rfl hs28_pc (by decide)
        (by simp only [s28, MachineState.getReg_setPC, getReg_setMem, hs27_s6, sext12_nat 8 (by decide),
              bv64_add_ofNat (0x2410 + 16 * j) 8 (by dsimp [WOTS_LEN] at hj_lt; omega)])
        (by omega) hbd_w.2.2.2 ?_
      set s29 := (s28.setMem (BitVec.ofNat 64 (0x2410 + 16 * j + 8)) (s28.getReg rS1)).setPC (s28.pc + 4)
      have hs29_pc : s29.pc = BitVec.ofNat 64 (0x1294 + 4 * 29) := by simp only [s29, hs28_pc, pc_setPC, bv64_add_4_mul 0x1294 28 (by decide)]
      refine RunsP.step_alu codeAt_verify_p4 (k := 29) rfl hs29_pc (by decide) trivial (by decide) rfl ?_
      set s30 := execInstrBr s29 (.ADDI rS6 rS6 (imm12 16))
      have hs30_pc : s30.pc = BitVec.ofNat 64 (0x1294 + 4 * 30) := by simp only [s30, execInstrBr, hs29_pc, pc_setPC, bv64_add_4_mul 0x1294 29 (by decide)]
      refine RunsP.step_alu codeAt_verify_p4 (k := 30) rfl hs30_pc (by decide) trivial (by decide) rfl ?_
      set s31 := execInstrBr s30 (.ADDI rS11 rS11 (imm12 1))
      have hs31_pc : s31.pc = BitVec.ofNat 64 (0x1294 + 4 * 31) := by simp only [s31, execInstrBr, hs30_pc, pc_setPC, bv64_add_4_mul 0x1294 30 (by decide)]
      refine RunsP.step_alu codeAt_verify_p4 (k := 31) rfl hs31_pc (by decide) trivial (by decide) rfl ?_
      set s32 := execInstrBr s31 (.ADDI rT1 rZero (imm12 21))
      have hs32_pc : s32.pc = BitVec.ofNat 64 (0x1294 + 4 * 32) := by simp only [s32, execInstrBr, hs31_pc, pc_setPC, bv64_add_4_mul 0x1294 31 (by decide)]
      have hs32_s11 : s32.getReg rS11 = BitVec.ofNat 64 (j + 1) := by
        simp only [s32, s31, s30, s29, s28, execInstrBr, MachineState.getReg_setPC, getReg_setMem,
          reg_ne_get (show rT1 ≠ rS11 by decide), reg_eq_get (show rS11 ≠ .x0 by decide),
          reg_ne_get (show rS6 ≠ rS11 by decide), hs27_reg_s15 rS11 (by simp),
          hs15_reg rS11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs11,
          sext12_nat 1 (by decide), bv64_add_ofNat j 1 (by dsimp [WOTS_LEN] at hj_lt; omega)]
      have hs32_t1 : s32.getReg rT1 = BitVec.ofNat 64 21 := by
        simp only [s32, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rT1 ≠ .x0 by decide),
          getReg_x0, bv64_zero_imm12 21 (by decide)]
      have hs32_reg : ∀ r, r ≠ rT1 → r ≠ rS11 → r ≠ rS6 → s32.getReg r = s27.getReg r := fun r h1 h2 h3 => by
        simp only [s32, s31, s30, s29, s28, execInstrBr, MachineState.getReg_setPC, getReg_setMem,
          reg_ne_get h1.symm, reg_ne_get h2.symm, reg_ne_get h3.symm]
      have hs32_out : MemAgree (fun a => OutsideScratch a ∧ Outside 0x2400 0x2580 a) s s32 := by
        intro a ha
        have hne0 : a ≠ BitVec.ofNat 64 (0x2410 + 16 * j) := by
          intro h; have := congrArg BitVec.toNat h
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [WOTS_LEN] at hj_lt; omega)] at this
          have := ha.2; dsimp [Outside] at this; dsimp [WOTS_LEN] at hj_lt; omega
        have hne1 : a ≠ BitVec.ofNat 64 (0x2410 + 16 * j + 8) := by
          intro h; have := congrArg BitVec.toNat h
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [WOTS_LEN] at hj_lt; omega)] at this
          have := ha.2; dsimp [Outside] at this; dsimp [WOTS_LEN] at hj_lt; omega
        simp only [s32, s31, s30, s29, s28, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
          MachineState.getMem_setMem_ne hne1, MachineState.getMem_setMem_ne hne0, hs27_agree a ha.1, hs27c_mem]
      have hends_next : ∀ i : Fin WOTS_LEN, i.val < j + 1 →
          s32.getMem (BitVec.ofNat 64 (0x2410 + 16 * i.val)) = nodeLo (Function.update ends ⟨j, hj_lt⟩ e i) ∧
          s32.getMem (BitVec.ofNat 64 (0x2410 + 16 * i.val + 8)) = nodeHi (Function.update ends ⟨j, hj_lt⟩ e i) := by
        intro i hi
        by_cases heq : i.val = j
        · have hf : i = ⟨j, hj_lt⟩ := Fin.ext heq; subst hf; simp only [Function.update_self]
          have hne : BitVec.ofNat 64 (0x2410 + 16 * j) ≠ BitVec.ofNat 64 (0x2410 + 16 * j + 8) :=
            bv64_ne_ofNat (by omega) (by dsimp [WOTS_LEN] at hj_lt; omega) (by dsimp [WOTS_LEN] at hj_lt; omega)
          constructor
          · simp only [s32, s31, s30, s29, s28, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
              MachineState.getMem_setMem_ne hne, MachineState.getMem_setMem_eq, hs27_s0]
          · simp only [s32, s31, s30, s29, s28, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
              MachineState.getMem_setMem_eq, MachineState.getReg_setPC, getReg_setMem, hs27_s1]
        · have hne : i ≠ ⟨j, hj_lt⟩ := fun h => heq (congrArg Fin.val h)
          simp only [Function.update_of_ne hne]
          have hilt : i.val < j := by omega
          have hne00 : BitVec.ofNat 64 (0x2410 + 16 * i.val) ≠ BitVec.ofNat 64 (0x2410 + 16 * j) :=
            bv64_ne_ofNat (by omega) (by dsimp [WOTS_LEN] at hj_lt; omega) (by dsimp [WOTS_LEN] at hj_lt; omega)
          have hne01 : BitVec.ofNat 64 (0x2410 + 16 * i.val) ≠ BitVec.ofNat 64 (0x2410 + 16 * j + 8) :=
            bv64_ne_ofNat (by omega) (by dsimp [WOTS_LEN] at hj_lt; omega) (by dsimp [WOTS_LEN] at hj_lt; omega)
          have hne10 : BitVec.ofNat 64 (0x2410 + 16 * i.val + 8) ≠ BitVec.ofNat 64 (0x2410 + 16 * j) :=
            bv64_ne_ofNat (by omega) (by dsimp [WOTS_LEN] at hj_lt; omega) (by dsimp [WOTS_LEN] at hj_lt; omega)
          have hne11 : BitVec.ofNat 64 (0x2410 + 16 * i.val + 8) ≠ BitVec.ofNat 64 (0x2410 + 16 * j + 8) :=
            bv64_ne_ofNat (by omega) (by dsimp [WOTS_LEN] at hj_lt; omega) (by dsimp [WOTS_LEN] at hj_lt; omega)
          simp only [s32, s31, s30, s29, s28, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg,
            MachineState.getMem_setMem_ne hne01, MachineState.getMem_setMem_ne hne00,
            MachineState.getMem_setMem_ne hne11, MachineState.getMem_setMem_ne hne10]
          rw [hs27_agree _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [WOTS_LEN] at hj_lt; omega)]; unfold OutsideScratch Outside QBUF1_BASE; omega),
              hs27_agree _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [WOTS_LEN] at hj_lt; omega)]; unfold OutsideScratch Outside QBUF1_BASE; omega),
              hs27c_mem, hs27c_mem]
          exact hends i hilt
      refine RunsP.step_alu codeAt_verify_p4 (k := 32) rfl hs32_pc (by decide)
        (supported_of_codeAt codeAt_verify_p4 (k := 32) rfl) (by decide) rfl ?_
      set s33 := execInstrBr s32 (.BNE rS11 rT1 (imm13 (-128)))
      cases k with
      | zero =>
        have hj20 : j + 1 = 21 := by dsimp [WOTS_LEN] at hsum; omega
        have hbne : (BitVec.ofNat 64 (j + 1) != BitVec.ofNat 64 21) = false := by rw [hj20]; decide
        have hs33_pc : s33.pc = BitVec.ofNat 64 (0x1294 + 4 * 33) := by
          simp only [s33, execInstrBr, hs32_s11, hs32_t1, hbne, Bool.false_eq_true, ↓reduceIte,
            pc_setPC, hs32_pc, bv64_add_4_mul 0x1294 32 (by decide)]
        have hs33_reg : ∀ r, s33.getReg r = s32.getReg r := fun r => by
          simp only [s33, execInstrBr, hs32_s11, hs32_t1, hbne, Bool.false_eq_true, ↓reduceIte, MachineState.getReg_setPC]
        have hs33_mem : ∀ a, s33.getMem a = s32.getMem a := fun a => by
          simp only [s33, execInstrBr, hs32_s11, hs32_t1, hbne, Bool.false_eq_true, ↓reduceIte, MachineState.getMem_setPC]
        have hrem0 : wotsRemSteps d (j + 1) = 0 := by rw [show j + 1 = WOTS_LEN by dsimp [WOTS_LEN]; omega]; exact wotsRemSteps_21 d
        simp only [verifyWotsLoop, Nat.zero_mul, hrem0, Nat.mul_zero, Nat.add_zero]
        refine RunsP.ret ⟨hs33_pc, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hs33_reg, hs32_reg rGp (by decide) (by decide) (by decide), hs27_reg_s15 rGp (by simp),
              hs15_reg rGp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hgp]
        · rw [hs33_reg, hs32_reg rS2 (by decide) (by decide) (by decide), hs27_s2]
          exact congrArg (BitVec.ofNat 64) (by omega)
        · intro r hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
            rw [hs33_reg, hs32_reg _ (by decide) (by decide) (by decide), hs27_reg_s15 _ (by simp),
                hs15_reg _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        · intro i; rw [hs33_mem, hs33_mem]; exact hends_next i (by have := i.isLt; dsimp [WOTS_LEN] at this; omega)
        · intro a ha; rw [hs33_mem, hs32_out a ha]
      | succ k' =>
        have hbne : (BitVec.ofNat 64 (j + 1) != BitVec.ofNat 64 21) = true := by
          rw [bv64_bne_iff (j + 1) 21 (by dsimp [WOTS_LEN] at hsum; omega) (by decide)]
          simp; dsimp [WOTS_LEN] at hsum; omega
        have hs33_pc : s33.pc = BitVec.ofNat 64 (0x1294 + 4 * 0) := by
          simp only [s33, execInstrBr, hs32_s11, hs32_t1, hbne, ↓reduceIte, pc_setPC, hs32_pc]
          rw [bv64_add_sext13 (0x1294 + 4 * 32) (-128) (by decide) (by omega) (by omega) (by decide) (by decide)]; rfl
        have hs33_reg : ∀ r, s33.getReg r = s32.getReg r := fun r => by
          simp only [s33, execInstrBr, hs32_s11, hs32_t1, hbne, ↓reduceIte, MachineState.getReg_setPC]
        have hs33_mem : ∀ a, s33.getMem a = s32.getMem a := fun a => by
          simp only [s33, execInstrBr, hs32_s11, hs32_t1, hbne, ↓reduceIte, MachineState.getMem_setPC]
        have hs33_out : MemAgree (fun a => OutsideScratch a ∧ Outside 0x2400 0x2580 a) s s33 :=
          fun a ha => (hs33_mem a).trans (hs32_out a ha)
        have hrec := ih (j + 1) (Nat.succ_pos k') (by omega) (Function.update ends ⟨j, hj_lt⟩ e) s33 hs33_pc
          (by rw [hs33_reg, hs32_reg rGp (by decide) (by decide) (by decide), hs27_reg_s15 rGp (by simp),
                hs15_reg rGp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hgp])
          (by rw [hs33_reg, hs32_reg rS2 (by decide) (by decide) (by decide), hs27_s2])
          (by rw [hs33_reg, hs32_reg rS3 (by decide) (by decide) (by decide), hs27_reg_s15 rS3 (by simp),
                hs15_reg rS3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs3])
          (by rw [hs33_reg, hs32_reg rS4 (by decide) (by decide) (by decide), hs27_reg_s15 rS4 (by simp),
                hs15_reg rS4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs4])
          (by rw [hs33_reg, hs32_reg rS5 (by decide) (by decide) (by decide), hs27_reg_s15 rS5 (by simp),
                hs15_reg rS5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs5])
          (by rw [hs33_reg]
              simp only [s32, s31, s30, s29, s28, execInstrBr, MachineState.getReg_setPC, getReg_setMem,
                reg_ne_get (show rT1 ≠ rS6 by decide), reg_ne_get (show rS11 ≠ rS6 by decide),
                reg_eq_get (show rS6 ≠ .x0 by decide), hs27_s6, sext12_nat 16 (by decide),
                bv64_add_ofNat (0x2410 + 16 * j) 16 (by dsimp [WOTS_LEN] at hj_lt; omega)]
              exact congrArg (BitVec.ofNat 64) (by omega))
          (by rw [hs33_reg, hs32_reg rS7 (by decide) (by decide) (by decide), hs27_reg_s15 rS7 (by simp), hs15_s7])
          (by rw [hs33_reg, hs32_reg rS8 (by decide) (by decide) (by decide), hs27_reg_s15 rS8 (by simp), hs15_s8])
          (by rw [hs33_reg, hs32_s11])
          (hvin.of_memAgree (hs33_out.mono fun a ha => ⟨by have := ha.1; unfold OutsideScratch Outside QBUF1_BASE; dsimp [Outside] at this; omega,
            by have := ha.1; dsimp [Outside] at this ⊢; omega⟩))
          (fun i hi => by rw [hs33_mem, hs33_mem]; exact hends_next i hi)
        refine hrec.conseq_post fun res s' ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨h1, h2, h3, ?_, h5, hs33_out.trans h6⟩
        intro r hr; rw [h4 r hr]
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
          rw [hs33_reg, hs32_reg _ (by decide) (by decide) (by decide), hs27_reg_s15 _ (by simp),
              hs15_reg _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    -- [0] SLTIU t1, s11, 2; [1] BNE t1, zero, 32
    by_cases hj2 : j < 2
    · -- Width 7: [0], [1] (taken -> [9]), [9..14] (8 steps ≤ 9) -> `hfrom15`
      have hsteps_le : 8 + (12 + (11 + 11 * (mj - dj)) + (6 + (k * 38 + 11 * wotsRemSteps d (j + 1)))) ≤
          (k + 1) * 38 + 11 * wotsRemSteps d j := by rw [hrem_eq]; omega
      have hcycs_le : 8 + (12 + (11 + (10 + ORACLE_QUERY_RISCV_CYCLES) * (mj - dj)) +
            (6 + (k * 38 + (10 + ORACLE_QUERY_RISCV_CYCLES) * wotsRemSteps d (j + 1)))) ≤
          (k + 1) * 38 + (10 + ORACLE_QUERY_RISCV_CYCLES) * wotsRemSteps d j := by
        rw [hrem_eq, Nat.mul_add]; omega
      refine RunsP.conseq ?_ (fun _ _ h => h) hsteps_le hcycs_le
      rw [show 8 + (12 + (11 + 11 * (mj - dj)) + (6 + (k * 38 + 11 * wotsRemSteps d (j + 1)))) =
            ((((((((12 + (11 + 11 * (mj - dj)) + (6 + (k * 38 + 11 * wotsRemSteps d (j + 1)))) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1 by omega,
          show 8 + (12 + (11 + (10 + ORACLE_QUERY_RISCV_CYCLES) * (mj - dj)) +
              (6 + (k * 38 + (10 + ORACLE_QUERY_RISCV_CYCLES) * wotsRemSteps d (j + 1)))) =
            ((((((((12 + (11 + (10 + ORACLE_QUERY_RISCV_CYCLES) * (mj - dj)) +
              (6 + (k * 38 + (10 + ORACLE_QUERY_RISCV_CYCLES) * wotsRemSteps d (j + 1)))) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1 by omega]
      refine RunsP.step_alu codeAt_verify_p4 (k := 0) rfl hpc (by decide) trivial (by decide) rfl ?_
      set s1 := execInstrBr s (.SLTIU rT1 rS11 (imm12 2))
      have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1294 + 4 * 1) := by simp only [s1, execInstrBr, hpc, pc_setPC, bv64_add_4_mul 0x1294 0 (by decide)]
      have hs1_t1 : s1.getReg rT1 = 1#64 := by
        simp only [s1, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rT1 ≠ .x0 by decide),
          hs11, sext12_nat 2 (by decide), bv64_ult_iff j 2 (by omega) (by decide), hj2, decide_true, ↓reduceIte]; rfl
      refine RunsP.step_alu codeAt_verify_p4 (k := 1) rfl hs1_pc (by decide)
        (supported_of_codeAt codeAt_verify_p4 (k := 1) rfl) (by decide) rfl ?_
      set s9 := execInstrBr s1 (.BNE rT1 rZero (imm13 32))
      have hs9_pc : s9.pc = BitVec.ofNat 64 (0x1294 + 4 * 9) := by
        simp only [s9, execInstrBr, hs1_t1, getReg_x0, show (1#64 != 0#64) = true by decide, ↓reduceIte, pc_setPC, hs1_pc]
        rw [bv64_add_sext13 (0x1294 + 4 * 1) 32 (by decide) (by omega) (by omega) (by decide) (by decide)]; rfl
      refine RunsP.step_alu codeAt_verify_p4 (k := 9) rfl hs9_pc (by decide) trivial (by decide) rfl ?_
      set s10 := execInstrBr s9 (.ANDI rA5 rS7 (imm12 127))
      have hs10_pc : s10.pc = BitVec.ofNat 64 (0x1294 + 4 * 10) := by simp only [s10, execInstrBr, hs9_pc, pc_setPC, bv64_add_4_mul 0x1294 9 (by decide)]
      refine RunsP.step_alu codeAt_verify_p4 (k := 10) rfl hs10_pc (by decide) trivial (by decide) rfl ?_
      set s11 := execInstrBr s10 (.ADDI rT2 rZero (imm12 127))
      have hs11_pc : s11.pc = BitVec.ofNat 64 (0x1294 + 4 * 11) := by simp only [s11, execInstrBr, hs10_pc, pc_setPC, bv64_add_4_mul 0x1294 10 (by decide)]
      refine RunsP.step_alu codeAt_verify_p4 (k := 11) rfl hs11_pc (by decide) trivial (by decide) rfl ?_
      set s12 := execInstrBr s11 (.SRLI rS7 rS7 7#6)
      have hs12_pc : s12.pc = BitVec.ofNat 64 (0x1294 + 4 * 12) := by simp only [s12, execInstrBr, hs11_pc, pc_setPC, bv64_add_4_mul 0x1294 11 (by decide)]
      refine RunsP.step_alu codeAt_verify_p4 (k := 12) rfl hs12_pc (by decide) trivial (by decide) rfl ?_
      set s13 := execInstrBr s12 (.SLLI rT3 rS8 57#6)
      have hs13_pc : s13.pc = BitVec.ofNat 64 (0x1294 + 4 * 13) := by simp only [s13, execInstrBr, hs12_pc, pc_setPC, bv64_add_4_mul 0x1294 12 (by decide)]
      refine RunsP.step_alu codeAt_verify_p4 (k := 13) rfl hs13_pc (by decide) trivial (by decide) rfl ?_
      set s14 := execInstrBr s13 (.OR rS7 rS7 rT3)
      have hs14_pc : s14.pc = BitVec.ofNat 64 (0x1294 + 4 * 14) := by simp only [s14, execInstrBr, hs13_pc, pc_setPC, bv64_add_4_mul 0x1294 13 (by decide)]
      refine RunsP.step_alu codeAt_verify_p4 (k := 14) rfl hs14_pc (by decide) trivial (by decide) rfl ?_
      set s15 := execInstrBr s14 (.SRLI rS8 rS8 7#6)
      have hs15_pc : s15.pc = BitVec.ofNat 64 (0x1294 + 4 * 15) := by simp only [s15, execInstrBr, hs14_pc, pc_setPC, bv64_add_4_mul 0x1294 14 (by decide)]
      have hs9_reg : ∀ r, r ≠ rT1 → s9.getReg r = s.getReg r := fun r hr => by
        simp only [s9, execInstrBr, hs1_t1, getReg_x0, show (1#64 != 0#64) = true by decide, ↓reduceIte, MachineState.getReg_setPC]
        simp only [s1, execInstrBr, MachineState.getReg_setPC, reg_ne_get hr.symm]
      have hmj_eq : mj = 127 := by unfold mj wotsMaxDigit; rw [if_pos hj2]
      have hsh := shift128_step (d >>> wotsBitOffset j) 7 (by decide) (by decide)
      have hcomb : (d >>> wotsBitOffset j) >>> 7 = d >>> wotsBitOffset (j + 1) := by
        rw [wotsBitOffset_succ, show wotsWidth j = 7 by unfold wotsWidth; rw [if_pos hj2]]
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp [BitVec.getLsbD_ushiftRight, show wotsBitOffset j + (7 + i) = wotsBitOffset j + 7 + i by omega]
      rw [hcomb] at hsh
      refine hfrom15 s15 hs15_pc ?_ ?_ ?_ ?_ ?_ ?_
      · simp only [s15, s14, s13, s12, s11, s10, execInstrBr, MachineState.getReg_setPC,
          reg_ne_get (show rS8 ≠ rA5 by decide), reg_ne_get (show rS7 ≠ rA5 by decide),
          reg_ne_get (show rT3 ≠ rA5 by decide), reg_ne_get (show rT2 ≠ rA5 by decide),
          reg_eq_get (show rA5 ≠ .x0 by decide), hs9_reg rS7 (by decide), hs7, sext12_nat 127 (by decide)]
        have hd := wotsDigit_from_shift d j hj_lt
        rw [show wotsMaxDigit j = 127 from hmj_eq] at hd; exact hd
      · simp only [s15, s14, s13, s12, s11, execInstrBr, MachineState.getReg_setPC,
          reg_ne_get (show rS8 ≠ rT2 by decide), reg_ne_get (show rS7 ≠ rT2 by decide),
          reg_ne_get (show rT3 ≠ rT2 by decide), reg_eq_get (show rT2 ≠ .x0 by decide),
          getReg_x0, bv64_zero_imm12 127 (by decide), hmj_eq]
      · simp only [s15, s14, s13, s12, s11, s10, execInstrBr, MachineState.getReg_setPC,
          reg_ne_get (show rS8 ≠ rS7 by decide), reg_eq_get (show rS7 ≠ .x0 by decide),
          reg_eq_get (show rT3 ≠ .x0 by decide), reg_ne_get (show rT3 ≠ rS7 by decide),
          reg_ne_get (show rS7 ≠ rS8 by decide), reg_ne_get (show rT2 ≠ rS8 by decide),
          reg_ne_get (show rA5 ≠ rS8 by decide), reg_ne_get (show rT2 ≠ rS7 by decide),
          reg_ne_get (show rA5 ≠ rS7 by decide), hs9_reg rS7 (by decide), hs9_reg rS8 (by decide),
          hs7, hs8, show (7#6 : BitVec 6).toNat = 7 by decide, show (57#6 : BitVec 6).toNat = 57 by decide]
        exact hsh.1
      · simp only [s15, s14, s13, s12, s11, s10, execInstrBr, MachineState.getReg_setPC,
          reg_eq_get (show rS8 ≠ .x0 by decide), reg_ne_get (show rS7 ≠ rS8 by decide),
          reg_ne_get (show rT3 ≠ rS8 by decide), reg_ne_get (show rT2 ≠ rS8 by decide),
          reg_ne_get (show rA5 ≠ rS8 by decide), hs9_reg rS8 (by decide), hs8,
          show (7#6 : BitVec 6).toNat = 7 by decide]
        exact hsh.2
      · intro r h1 h2 h3 h4 h5 h6
        simp only [s15, s14, s13, s12, s11, s10, execInstrBr, MachineState.getReg_setPC,
          reg_ne_get h6.symm, reg_ne_get h5.symm, reg_ne_get h3.symm, reg_ne_get h2.symm,
          reg_ne_get h4.symm, hs9_reg r h1]
      · intro a
        simp only [s15, s14, s13, s12, s11, s10, s9, execInstrBr, hs1_t1, getReg_x0,
          show (1#64 != 0#64) = true by decide, ↓reduceIte, MachineState.getMem_setPC, MachineState.getMem_setReg]
        simp only [s1, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
    · -- Width 6: [0..8] (9 steps) -> `hfrom15`
      have hsteps_le : 9 + (12 + (11 + 11 * (mj - dj)) + (6 + (k * 38 + 11 * wotsRemSteps d (j + 1)))) ≤
          (k + 1) * 38 + 11 * wotsRemSteps d j := by rw [hrem_eq]; omega
      have hcycs_le : 9 + (12 + (11 + (10 + ORACLE_QUERY_RISCV_CYCLES) * (mj - dj)) +
            (6 + (k * 38 + (10 + ORACLE_QUERY_RISCV_CYCLES) * wotsRemSteps d (j + 1)))) ≤
          (k + 1) * 38 + (10 + ORACLE_QUERY_RISCV_CYCLES) * wotsRemSteps d j := by
        rw [hrem_eq, Nat.mul_add]; omega
      refine RunsP.conseq ?_ (fun _ _ h => h) hsteps_le hcycs_le
      rw [show 9 + (12 + (11 + 11 * (mj - dj)) + (6 + (k * 38 + 11 * wotsRemSteps d (j + 1)))) =
            (((((((((12 + (11 + 11 * (mj - dj)) + (6 + (k * 38 + 11 * wotsRemSteps d (j + 1)))) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1 by omega,
          show 9 + (12 + (11 + (10 + ORACLE_QUERY_RISCV_CYCLES) * (mj - dj)) +
              (6 + (k * 38 + (10 + ORACLE_QUERY_RISCV_CYCLES) * wotsRemSteps d (j + 1)))) =
            (((((((((12 + (11 + (10 + ORACLE_QUERY_RISCV_CYCLES) * (mj - dj)) +
              (6 + (k * 38 + (10 + ORACLE_QUERY_RISCV_CYCLES) * wotsRemSteps d (j + 1)))) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1 by omega]
      refine RunsP.step_alu codeAt_verify_p4 (k := 0) rfl hpc (by decide) trivial (by decide) rfl ?_
      set s1 := execInstrBr s (.SLTIU rT1 rS11 (imm12 2))
      have hs1_pc : s1.pc = BitVec.ofNat 64 (0x1294 + 4 * 1) := by simp only [s1, execInstrBr, hpc, pc_setPC, bv64_add_4_mul 0x1294 0 (by decide)]
      have hs1_t1 : s1.getReg rT1 = 0#64 := by
        simp only [s1, execInstrBr, MachineState.getReg_setPC, reg_eq_get (show rT1 ≠ .x0 by decide),
          hs11, sext12_nat 2 (by decide), bv64_ult_iff j 2 (by dsimp [WOTS_LEN] at hj_lt; omega) (by decide),
          hj2, decide_false, Bool.false_eq_true, ↓reduceIte]; rfl
      refine RunsP.step_alu codeAt_verify_p4 (k := 1) rfl hs1_pc (by decide)
        (supported_of_codeAt codeAt_verify_p4 (k := 1) rfl) (by decide) rfl ?_
      set s2 := execInstrBr s1 (.BNE rT1 rZero (imm13 32))
      have hs2_pc : s2.pc = BitVec.ofNat 64 (0x1294 + 4 * 2) := by
        simp only [s2, execInstrBr, hs1_t1, getReg_x0, show (0#64 != 0#64) = false by decide,
          Bool.false_eq_true, ↓reduceIte, pc_setPC, hs1_pc, bv64_add_4_mul 0x1294 1 (by decide)]
      refine RunsP.step_alu codeAt_verify_p4 (k := 2) rfl hs2_pc (by decide) trivial (by decide) rfl ?_
      set s3 := execInstrBr s2 (.ANDI rA5 rS7 (imm12 63))
      have hs3_pc : s3.pc = BitVec.ofNat 64 (0x1294 + 4 * 3) := by simp only [s3, execInstrBr, hs2_pc, pc_setPC, bv64_add_4_mul 0x1294 2 (by decide)]
      refine RunsP.step_alu codeAt_verify_p4 (k := 3) rfl hs3_pc (by decide) trivial (by decide) rfl ?_
      set s4 := execInstrBr s3 (.ADDI rT2 rZero (imm12 63))
      have hs4_pc : s4.pc = BitVec.ofNat 64 (0x1294 + 4 * 4) := by simp only [s4, execInstrBr, hs3_pc, pc_setPC, bv64_add_4_mul 0x1294 3 (by decide)]
      refine RunsP.step_alu codeAt_verify_p4 (k := 4) rfl hs4_pc (by decide) trivial (by decide) rfl ?_
      set s5 := execInstrBr s4 (.SRLI rS7 rS7 6#6)
      have hs5_pc : s5.pc = BitVec.ofNat 64 (0x1294 + 4 * 5) := by simp only [s5, execInstrBr, hs4_pc, pc_setPC, bv64_add_4_mul 0x1294 4 (by decide)]
      refine RunsP.step_alu codeAt_verify_p4 (k := 5) rfl hs5_pc (by decide) trivial (by decide) rfl ?_
      set s6 := execInstrBr s5 (.SLLI rT3 rS8 58#6)
      have hs6_pc : s6.pc = BitVec.ofNat 64 (0x1294 + 4 * 6) := by simp only [s6, execInstrBr, hs5_pc, pc_setPC, bv64_add_4_mul 0x1294 5 (by decide)]
      refine RunsP.step_alu codeAt_verify_p4 (k := 6) rfl hs6_pc (by decide) trivial (by decide) rfl ?_
      set s7 := execInstrBr s6 (.OR rS7 rS7 rT3)
      have hs7_pc : s7.pc = BitVec.ofNat 64 (0x1294 + 4 * 7) := by simp only [s7, execInstrBr, hs6_pc, pc_setPC, bv64_add_4_mul 0x1294 6 (by decide)]
      refine RunsP.step_alu codeAt_verify_p4 (k := 7) rfl hs7_pc (by decide) trivial (by decide) rfl ?_
      set s8 := execInstrBr s7 (.SRLI rS8 rS8 6#6)
      have hs8_pc : s8.pc = BitVec.ofNat 64 (0x1294 + 4 * 8) := by simp only [s8, execInstrBr, hs7_pc, pc_setPC, bv64_add_4_mul 0x1294 7 (by decide)]
      refine RunsP.step_alu codeAt_verify_p4 (k := 8) rfl hs8_pc (by decide)
        (supported_of_codeAt codeAt_verify_p4 (k := 8) rfl) (by decide) rfl ?_
      set s15 := execInstrBr s8 (.JAL rZero (imm21 28))
      have hs15_pc : s15.pc = BitVec.ofNat 64 (0x1294 + 4 * 15) := by
        simp only [s15, execInstrBr, pc_setPC, hs8_pc]
        rw [bv64_add_sext21 (0x1294 + 4 * 8) 28 (by decide) (by omega) (by omega) (by decide) (by decide)]; rfl
      have hs2_reg : ∀ r, r ≠ rT1 → s2.getReg r = s.getReg r := fun r hr => by
        simp only [s2, execInstrBr, hs1_t1, getReg_x0, show (0#64 != 0#64) = false by decide,
          Bool.false_eq_true, ↓reduceIte, MachineState.getReg_setPC]
        simp only [s1, execInstrBr, MachineState.getReg_setPC, reg_ne_get hr.symm]
      have hmj_eq : mj = 63 := by unfold mj wotsMaxDigit; rw [if_neg hj2]
      have hsh := shift128_step (d >>> wotsBitOffset j) 6 (by decide) (by decide)
      have hcomb : (d >>> wotsBitOffset j) >>> 6 = d >>> wotsBitOffset (j + 1) := by
        rw [wotsBitOffset_succ, show wotsWidth j = 6 by unfold wotsWidth; rw [if_neg hj2]]
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp [BitVec.getLsbD_ushiftRight, show wotsBitOffset j + (6 + i) = wotsBitOffset j + 6 + i by omega]
      rw [hcomb] at hsh
      refine hfrom15 s15 hs15_pc ?_ ?_ ?_ ?_ ?_ ?_
      · simp only [s15, s8, s7, s6, s5, s4, s3, execInstrBr, setReg_x0, MachineState.getReg_setPC,
          reg_ne_get (show rS8 ≠ rA5 by decide), reg_ne_get (show rS7 ≠ rA5 by decide),
          reg_ne_get (show rT3 ≠ rA5 by decide), reg_ne_get (show rT2 ≠ rA5 by decide),
          reg_eq_get (show rA5 ≠ .x0 by decide), hs2_reg rS7 (by decide), hs7, sext12_nat 63 (by decide)]
        have hd := wotsDigit_from_shift d j hj_lt
        rw [show wotsMaxDigit j = 63 from hmj_eq] at hd; exact hd
      · simp only [s15, s8, s7, s6, s5, s4, execInstrBr, setReg_x0, MachineState.getReg_setPC,
          reg_ne_get (show rS8 ≠ rT2 by decide), reg_ne_get (show rS7 ≠ rT2 by decide),
          reg_ne_get (show rT3 ≠ rT2 by decide), reg_eq_get (show rT2 ≠ .x0 by decide),
          getReg_x0, bv64_zero_imm12 63 (by decide), hmj_eq]
      · simp only [s15, s8, s7, s6, s5, s4, s3, execInstrBr, setReg_x0, MachineState.getReg_setPC,
          reg_ne_get (show rS8 ≠ rS7 by decide), reg_eq_get (show rS7 ≠ .x0 by decide),
          reg_eq_get (show rT3 ≠ .x0 by decide), reg_ne_get (show rT3 ≠ rS7 by decide),
          reg_ne_get (show rS7 ≠ rS8 by decide), reg_ne_get (show rT2 ≠ rS8 by decide),
          reg_ne_get (show rA5 ≠ rS8 by decide), reg_ne_get (show rT2 ≠ rS7 by decide),
          reg_ne_get (show rA5 ≠ rS7 by decide), hs2_reg rS7 (by decide), hs2_reg rS8 (by decide),
          hs7, hs8, show (6#6 : BitVec 6).toNat = 6 by decide, show (58#6 : BitVec 6).toNat = 58 by decide]
        exact hsh.1
      · simp only [s15, s8, s7, s6, s5, s4, s3, execInstrBr, setReg_x0, MachineState.getReg_setPC,
          reg_eq_get (show rS8 ≠ .x0 by decide), reg_ne_get (show rS7 ≠ rS8 by decide),
          reg_ne_get (show rT3 ≠ rS8 by decide), reg_ne_get (show rT2 ≠ rS8 by decide),
          reg_ne_get (show rA5 ≠ rS8 by decide), hs2_reg rS8 (by decide), hs8,
          show (6#6 : BitVec 6).toNat = 6 by decide]
        exact hsh.2
      · intro r h1 h2 h3 h4 h5 h6
        simp only [s15, s8, s7, s6, s5, s4, s3, execInstrBr, setReg_x0, MachineState.getReg_setPC,
          reg_ne_get h6.symm, reg_ne_get h5.symm, reg_ne_get h3.symm, reg_ne_get h2.symm,
          reg_ne_get h4.symm, hs2_reg r h1]
      · intro a
        simp only [s15, s8, s7, s6, s5, s4, s3, s2, execInstrBr, hs1_t1, getReg_x0,
          show (0#64 != 0#64) = false by decide, Bool.false_eq_true, ↓reduceIte,
          MachineState.getMem_setPC, MachineState.getMem_setReg]
        simp only [s1, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]

end ShrincsGolfCandidate.RiscvVerifyLoops
