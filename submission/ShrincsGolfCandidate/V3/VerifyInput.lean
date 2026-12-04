import ShrincsGolfCandidate.V3.VerifyUnrank

namespace ShrincsGolfCandidate.V3.VerifyInput

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Rv RvCommon Requests Spec BgsCode VerifyUnrank

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

private abbrev image := Images.verifyImage

abbrev loaded (msg : Message) (pk : PublicKey) (sig : Bytes 2935) : MachineState :=
  initialState Images.submission .verify (msg, pk, sig)

private def withMessage (msg : Message) : MachineState :=
  initialMachine.writeBytesAsWords 0x30 (bytes msg)

private def withPublicKey (msg : Message) (pk : PublicKey) : MachineState :=
  (withMessage msg).writeBytesAsWords 0x20 (bytes pk)

theorem loaded_pc (msg : Message) (pk : PublicKey) (sig : Bytes 2935) :
    (loaded msg pk sig).pc = 0x1000 :=
  initialState_pc Images.submission .verify (msg, pk, sig)

private theorem loaded_memory (msg : Message) (pk : PublicKey) (sig : Bytes 2935) (addr : Word) :
    (loaded msg pk sig).getMem addr =
      ((withPublicKey msg pk).writeBytesAsWords 0x80 (bytes sig)).getMem addr := by
  simp only [loaded, initialState, inputBuffers, List.foldl_cons, List.foldl_nil,
    MachineState.getMem_setReg]
  change (MachineState.writeBytesAsWords
    (MachineState.writeBytesAsWords
      ((initialMachine.writeBytesAsWords _ []).writeBytesAsWords _ (bytes msg))
      _ (bytes pk)) _ (bytes sig)).getMem addr = _
  rw [MachineState.writeBytesAsWords_nil]
  rfl

theorem signature_word (msg : Message) (pk : PublicKey) (sig : Bytes 2935) (off : Nat)
    (align : off % 8 = 0) (inside : off < 2935) :
    (loaded msg pk sig).getMem (BitVec.ofNat 64 (0x80 + off)) = sig.extractLsb' (8 * off) 64 := by
  rw [loaded_memory]
  exact written_value 2935 sig 0x80 off _ (by decide) align inside

theorem message_word (msg : Message) (pk : PublicKey) (sig : Bytes 2935) (i : Fin 4) :
    (loaded msg pk sig).getMem (BitVec.ofNat 64 (0x30 + 8 * i.val)) =
      msg.extractLsb' (64 * i.val) 64 := by
  have hi := i.isLt
  have hsig : 0x80 + 8 * (bytes sig).length < 2 ^ 64 := by
    rw [bytes_length]
    decide
  have hpk : 0x20 + 8 * (bytes pk).length < 2 ^ 64 := by
    rw [bytes_length]
    decide
  rw [loaded_memory]
  refine (written_frame _ _ 0x80 (0x30 + 8 * i.val) hsig (by omega) (Or.inl (by omega))).trans ?_
  refine (written_frame _ _ 0x20 (0x30 + 8 * i.val) hpk (by omega)
    (Or.inr (by rw [bytes_length]; omega))).trans ?_
  rw [show 64 * i.val = 8 * (8 * i.val) by omega]
  exact written_value 32 msg 0x30 (8 * i.val) initialMachine (by decide) (by omega) (by omega)

theorem publicKey_word (msg : Message) (pk : PublicKey) (sig : Bytes 2935) (i : Fin 2) :
    (loaded msg pk sig).getMem (BitVec.ofNat 64 (0x20 + 8 * i.val)) =
      pk.extractLsb' (64 * i.val) 64 := by
  have hi := i.isLt
  have hsig : 0x80 + 8 * (bytes sig).length < 2 ^ 64 := by
    rw [bytes_length]
    decide
  rw [loaded_memory]
  refine (written_frame _ _ 0x80 (0x20 + 8 * i.val) hsig (by omega) (Or.inl (by omega))).trans ?_
  rw [show 64 * i.val = 8 * (8 * i.val) by omega]
  exact written_value 16 pk 0x20 (8 * i.val) (withMessage msg) (by decide) (by omega) (by omega)

private theorem not_decide_branch (p : Prop) [Decidable p] (yes no : Word) :
    (if !decide p then no else yes) = (if p then yes else no) := by
  by_cases h : p <;> simp [h]

shrincs_block reject := pathRun {} image 0 3 0x1f5c SymState.init

theorem halt_reject (s : MachineState) (pc : s.pc = 0x1f5c) :
    let t := reject.res.toState s
    Steps image s 2 2 t ∧ fetch image t = some (.base .ECALL) ∧ t.getReg .x5 = 1 ∧ t.getReg .x10 = 1 :=
  ⟨path_steps reject trivial (init_entry s pc), path_ecall reject trivial rfl, rfl, rfl⟩

/-- A field of a 64-bit word, zero-extended back to one word. -/
def sliceWord (w : Word) (start width : Nat) : Word := (w.extractLsb' start width).zeroExtend 64

theorem sliceWord_ofNat (w : Word) (k n : Nat) :
    sliceWord w k n = BitVec.ofNat 64 (w.extractLsb' k n).toNat := by
  exact (BitVec.ofNat_toNat 64 _).symm

theorem sliceWord_mask (w : Word) (k n : Nat) (hn : n ≤ 64) :
    (w >>> k) &&& BitVec.ofNat 64 (2 ^ n - 1) = sliceWord w k n := by
  apply BitVec.eq_of_toNat_eq
  have mask : 2 ^ n - 1 < 2 ^ 64 :=
    lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos _) (by decide)) (Nat.pow_le_pow_right (by decide) hn)
  rw [sliceWord_ofNat, BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt mask, Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod,
    BitVec.toNat_ofNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
    (Nat.pow_le_pow_right (by decide) hn))]

theorem sliceWord_shift (w : Word) (k : Nat) (hk : k ≤ 64) :
    w >>> k = sliceWord w k (64 - k) := by
  apply BitVec.eq_of_toNat_eq
  rw [sliceWord_ofNat, BitVec.toNat_ofNat, BitVec.extractLsb'_toNat, BitVec.toNat_ushiftRight]
  have b : w.toNat >>> k < 2 ^ (64 - k) := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add,
      show 64 - k + k = 64 by omega]
    exact w.isLt
  rw [Nat.mod_eq_of_lt b, Nat.mod_eq_of_lt (lt_of_lt_of_le b (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)))]

private theorem lowBits (w : Word) (k : Nat) (hk : k ≤ 64) :
    ((w <<< k) >>> k).toNat = w.toNat % 2 ^ (64 - k) := by
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
    show 2 ^ 64 = 2 ^ k * 2 ^ (64 - k) by rw [← pow_add]; congr 1; omega,
    Nat.mod_mul_right_div_self]
  simp

private theorem sliceWord_shl_shr (w : Word) (a b : Nat) (hab : a ≤ b) (hb : b ≤ 64) :
    (w <<< a) >>> b = sliceWord w (b - a) (64 - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [sliceWord_ofNat, BitVec.toNat_ofNat, BitVec.extractLsb'_toNat,
    BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
    show (2 : Nat) ^ 64 = 2 ^ (64 - a) * 2 ^ a by rw [← pow_add]; congr 1; omega,
    Nat.mul_mod_mul_right, show (2 : Nat) ^ b = 2 ^ (b - a) * 2 ^ a by rw [← pow_add]; congr 1; omega,
    Nat.mul_div_mul_right _ _ (Nat.two_pow_pos _), Nat.shiftRight_eq_div_pow]
  have h1 : w.toNat % 2 ^ (64 - a) / 2 ^ (b - a) = (w.toNat / 2 ^ (b - a)) % 2 ^ (64 - b) := by
    rw [show (2 : Nat) ^ (64 - a) = 2 ^ (b - a) * 2 ^ (64 - b) by rw [← pow_add]; congr 1; omega]
    exact Nat.mod_mul_right_div_self _ _ _
  have hlt : (w.toNat / 2 ^ (b - a)) % 2 ^ (64 - b) < 2 ^ 64 :=
    lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by decide) (by omega))
  have h64 : (2 : Nat) ^ (64 - a) * 2 ^ a = 2 ^ 64 := by rw [← pow_add]; congr 1; omega
  rw [h1, h64, Nat.mod_eq_of_lt hlt]

private theorem andSlice (w : Word) (n : Nat) (hn : n ≤ 64) :
    w &&& BitVec.ofNat 64 (2 ^ n - 1) = sliceWord w 0 n := by
  simpa only [BitVec.ushiftRight_zero] using sliceWord_mask w 0 n hn

private theorem appendWords {hi lo : Nat} (a : BitVec hi) (b : BitVec lo) (fit : lo + hi ≤ 64) :
    b.zeroExtend 64 ||| (a.zeroExtend 64 <<< lo) = BitVec.ofNat 64 (a ++ b).toNat := by
  have ha : a.zeroExtend 64 = BitVec.ofNat 64 a.toNat := (BitVec.ofNat_toNat 64 _).symm
  have hb : b.zeroExtend 64 = BitVec.ofNat 64 b.toNat := (BitVec.ofNat_toNat 64 _).symm
  rw [ha, hb, word_or_shift _ _ _ b.isLt]
  · simp only [BitVec.toNat_append, Nat.shiftLeft_eq]
    rw [Nat.mul_comm a.toNat, ← Nat.two_pow_add_eq_or_of_lt b.isLt, Nat.add_comm]
  · have h := (a ++ b).isLt
    rw [BitVec.toNat_append, Nat.shiftLeft_eq, Nat.mul_comm a.toNat, ← Nat.two_pow_add_eq_or_of_lt b.isLt, Nat.add_comm] at h
    rw [Nat.mul_comm (2 ^ lo) a.toNat] at h
    exact lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega : hi + lo ≤ 64))

private theorem tail0 (msg : Message) (pk : PublicKey) (sig : Bytes 2935) :
    (loaded msg pk sig).getMem 0xbe0 = sig.extractLsb' (8 * 2912) 64 :=
  signature_word msg pk sig 2912 (by decide) (by decide)

private theorem tail1 (msg : Message) (pk : PublicKey) (sig : Bytes 2935) :
    (loaded msg pk sig).getMem 0xbe8 = sig.extractLsb' (8 * 2920) 64 :=
  signature_word msg pk sig 2920 (by decide) (by decide)

private theorem tail2 (msg : Message) (pk : PublicKey) (sig : Bytes 2935) :
    (loaded msg pk sig).getMem 0xbf0 = (sig.extractLsb' (8 * 2928) 56).zeroExtend 64 := by
  have hsig := signature_word msg pk sig 2928 (by decide) (by decide)
  change (loaded msg pk sig).getMem 0xbf0 = _ at hsig
  rw [hsig]
  simpa only [show 8 * 2935 - 8 * 2928 = 56 by decide] using
    extractLsb'_tail_zeroExtend sig (8 * 2928) 64 (by decide)

private theorem tail2_extract_prefix {a b : Nat} (sig : Bytes 2935) (hab : a + b ≤ 56) :
    ((sig.extractLsb' (8 * 2928) 56).zeroExtend 64).extractLsb' a b =
      (sig.extractLsb' (8 * 2928) 56).extractLsb' a b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
    show a + i < 64 by omega, show a + i < 56 by omega]

/-! ### Phase 1A: `verifySetup` (`0x1000 .. 0x107c`, 23-byte tail unpack) -/

shrincs_block setupBlock := pathRun {} image 0x107c 32 0x1000 SymState.init

private theorem setup_frame (s : MachineState) (a : Word) (ha : a.toNat < 0x23e0 ∨ 0x2428 ≤ a.toNat) :
    (setupBlock.res.toState s).getMem a = s.getMem a :=
  result_frame_outside_constants setupBlock.res s 0x23e0 0x2428 a ha (by decide)

private theorem setup_run (msg : Message) (pk : PublicKey) (sig : Bytes 2935) :
    let s := loaded msg pk sig
    let t := setupBlock.res.toState s
    Steps image s 31 31 t ∧ t.pc = 0x107c ∧ t.getReg .x31 = 0x2000 ∧ t.getReg .x3 = 0x2200 ∧
      t.getReg .x28 = ((sig.extractLsb' (8 * 2928) 56).extractLsb' 4 52).zeroExtend 64 ∧
      t.getMem 0x2420 = (decodeTw3 sig).zeroExtend 64 ∧
      t.getMem 0x2400 = BitVec.ofNat 64 (decodeSig sig).ctrFts.toNat ∧
      (∀ l : Fin 4, t.getMem (BitVec.ofNat 64 (0x23e0 + 8 * l.val)) =
        BitVec.ofNat 64 ((decodeSig sig).ht l).ctr.toNat) ∧
      (∀ a : Word, a.toNat < 0x23e0 ∨ 0x2428 ≤ a.toNat → t.getMem a = s.getMem a) := by
  intro s t
  refine ⟨path_steps setupBlock trivial (init_entry s (loaded_pc msg pk sig)),
    rfl, rfl, rfl, ?_, ?_, ?_, ?_, fun a ha => setup_frame s a ha⟩
  · change s.getMem 0xbf0 >>> (4 : Nat) = _
    rw [tail2, sliceWord_shift _ 4 (by decide)]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [sliceWord, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
    by_cases h52 : i < 52
    · simp only [hi, h52, show 4 + i < 56 by omega, show 4 + i < 64 by omega, show i < 60 by omega,
        decide_true, Bool.true_and]
    · by_cases h60 : i < 60
      · simp only [hi, h52, show ¬ (4 + i < 56) by omega, h60, decide_true, decide_false,
          Bool.true_and, Bool.false_and, Bool.and_false]
      · simp only [hi, h52, show ¬ (4 + i < 56) by omega, h60, decide_true, decide_false,
          Bool.true_and, Bool.false_and, Bool.and_false]
  · change (s.getMem 0xbe0 <<< (32 : Nat)) >>> (32 : Nat) = _
    rw [tail0, sliceWord_shl_shr _ 32 32 (by decide) (by decide)]
    rfl
  · change (s.getMem 0xbe0 <<< (10 : Nat)) >>> (42 : Nat) = _
    rw [tail0, sliceWord_shl_shr _ 10 42 (by decide) (by decide), sliceWord_ofNat]
    rfl
  · intro l
    fin_cases l
    · change (s.getMem 0xbe0 >>> (54 : Nat)) ||| ((s.getMem 0xbe8 &&& 511#64) <<< (10 : Nat)) = _
      rw [show (511#64 : Word) = BitVec.ofNat 64 (2 ^ 9 - 1) from rfl, tail0, tail1, sliceWord_shift _ 54 (by decide),
        andSlice _ 9 (by decide)]
      exact appendWords ((sig.extractLsb' (8 * 2920) 64).extractLsb' 0 9)
        ((sig.extractLsb' (8 * 2912) 64).extractLsb' 54 10) (by decide)
    · change (s.getMem 0xbe8 <<< (35 : Nat)) >>> (44 : Nat) = _
      rw [tail1, sliceWord_shl_shr _ 35 44 (by decide) (by decide), sliceWord_ofNat]
      rfl
    · change (s.getMem 0xbe8 <<< (15 : Nat)) >>> (44 : Nat) = _
      rw [tail1, sliceWord_shl_shr _ 15 44 (by decide) (by decide), sliceWord_ofNat]
      rfl
    · change (s.getMem 0xbe8 >>> (49 : Nat)) ||| ((s.getMem 0xbf0 &&& 15#64) <<< (15 : Nat)) = _
      rw [show (15#64 : Word) = BitVec.ofNat 64 (2 ^ 4 - 1) from rfl, tail1, tail2, sliceWord_shift _ 49 (by decide),
        andSlice _ 4 (by decide)]
      have heq := appendWords ((sig.extractLsb' (8 * 2928) 56).zeroExtend 64 |>.extractLsb' 0 4)
        ((sig.extractLsb' (8 * 2920) 64).extractLsb' 49 15) (by decide)
      rw [tail2_extract_prefix sig (by decide)] at heq
      exact heq

/-! ### Phase 1B: `verifyCarrier*` (`0x107c .. 0x1120`, 140 bit-63 carrier extraction) -/

shrincs_block carrInit := pathRun {} image 0x1084 3 0x107c (pin SymState.init .x3 0x2200)
shrincs_block carrOuter0 := pathRun {} image 0x10d4 10 0x1084 (pin (pin SymState.init .x3 0x2200) .x15 0)
shrincs_block carrOuter1 := pathRun {} image 0x10d4 10 0x1084 (pin (pin SymState.init .x3 0x2200) .x15 1)
shrincs_block carrOuter2 := pathRun {} image 0x10d4 12 0x1084 (pin (pin SymState.init .x3 0x2200) .x15 2)
shrincs_block carrOuter3 := pathRun {} image 0x10d4 13 0x1084 (pin (pin SymState.init .x3 0x2200) .x15 3)
shrincs_block carrOuter4 := pathRun {} image 0x1114 5 0x1084 (pin (pin SymState.init .x3 0x2200) .x15 4)
shrincs_block carrBranchExit := symRunAux {} (Images.verifyCode.drop 53) 0x10d4 1 SymState.init
shrincs_block carrStepBody := symRunAux {} (Images.verifyCode.drop 54) 0x10d8 8 SymState.init
shrincs_block carrWordFlush := pathRun {} image 0x10d4 6 0x10f8 SymState.init
shrincs_block carrExit := pathRun {} image 0x1084 3 0x110c SymState.init
shrincs_block carrFinish := pathRun {} image 0x1120 4 0x1114 SymState.init

private def carrierBitAt (sig : Bytes 2935) (j : Nat) : BitVec 1 :=
  if h : j < 140 then sig.extractLsb' (128 * (chainNodeIdx ⟨j, h⟩).val + 127) 1 else 0#1

private theorem carrierInner_step_oblig (s : MachineState) (slotIdx : Nat) (hs : slotIdx < 182)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 (0x80 + 16 * slotIdx)) :
    carrStepBody.res.obligs s := by
  have size : MEMORY_BYTES = 16777216 := rfl
  change accessValid (s.getReg .x13 + BitVec.ofNat 64 8) 8 = true
  rw [hx13, ofNat64_add]
  exact validDword _ (by omega) (by omega)

private theorem carr_inner_loop (sig : Bytes 2935) (r : Nat)
    (tw2Hi : Word) (done rem : Nat) (hbound : done + rem ≤ 140)
    (s : MachineState)
    (hpc : s.pc = 0x10d4)
    (hx31 : s.getReg .x31 = 0x2000) (hx3 : s.getReg .x3 = 0x2200)
    (hx16 : s.getReg .x16 = 64) (hx15 : s.getReg .x15 = BitVec.ofNat 64 r)
    (hx28 : s.getReg .x28 = tw2Hi)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 (0x2408 + 8 * (done / 64)))
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 (done % 64))
    (hx11 : s.getReg .x11 = (Spec.packBits (done % 64)
      (fun i : Fin (done % 64) => carrierBitAt sig (64 * (done / 64) + i.val))).zeroExtend 64)
    (hx13 : ∀ h : done < 140, 0 < rem → s.getReg .x13 = BitVec.ofNat 64 (0x80 + 16 * (chainNodeIdx ⟨done, h⟩).val))
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 rem)
    (hsig : ∀ k : Fin 182, s.getMem (BitVec.ofNat 64 (0x80 + 16 * k.val + 8)) =
      sig.extractLsb' (8 * (16 * k.val + 8)) 64)
    (hstep : ∀ k, k + 1 < rem → (h : done + k + 1 < 140) →
      (chainNodeIdx ⟨done + k + 1, h⟩).val = (chainNodeIdx ⟨done + k, by omega⟩).val + 1) :
    ∃ stps cyc t, stps ≤ 14 * rem + 3 ∧ cyc = stps ∧ Steps image s stps cyc t ∧
      t.pc = 0x1084 ∧ t.getReg .x31 = 0x2000 ∧ t.getReg .x3 = 0x2200 ∧
      t.getReg .x16 = 64 ∧ t.getReg .x15 = BitVec.ofNat 64 (r + 1) ∧
      t.getReg .x28 = tw2Hi ∧
      t.getReg .x10 = BitVec.ofNat 64 (0x2408 + 8 * ((done + rem) / 64)) ∧
      t.getReg .x12 = BitVec.ofNat 64 ((done + rem) % 64) ∧
      t.getReg .x11 = (Spec.packBits ((done + rem) % 64)
        (fun i : Fin ((done + rem) % 64) => carrierBitAt sig (64 * ((done + rem) / 64) + i.val))).zeroExtend 64 ∧
      (∀ w < (done + rem) / 64, done / 64 ≤ w →
        t.getMem (BitVec.ofNat 64 (0x2408 + 8 * w)) =
          (Spec.packBits 64 (fun i : Fin 64 => carrierBitAt sig (64 * w + i.val))).zeroExtend 64) ∧
      (∀ a : Word,
        (∀ w, done / 64 ≤ w → w < (done + rem) / 64 → a ≠ BitVec.ofNat 64 (0x2408 + 8 * w)) →
        t.getMem a = s.getMem a) := by
  induction rem generalizing done s with
  | zero =>
    let b := carrBranchExit.res.toState s
    let t := carrExit.res.toState b
    have br : Steps image s 1 1 b := block_steps carrBranchExit
      (codeAt_drop image 0x10d4 53 rfl (by decide)) trivial (init_entry s hpc)
    have bpc : b.pc = 0x110c := by
      change (if s.getReg .x14 == 0#64 then (0x110c : Word) else 0x10d8) = _
      rw [hx14]; rfl
    have ex : Steps image b 2 2 t := path_steps carrExit trivial (init_entry b bpc)
    refine ⟨3, 3, t, by omega, rfl, br.trans ex, rfl, hx31, hx3, hx16, ?_, hx28,
      (show t.getReg .x10 = s.getReg .x10 from rfl).trans (by simpa using hx10),
      (show t.getReg .x12 = s.getReg .x12 from rfl).trans (by simpa using hx12),
      (show t.getReg .x11 = s.getReg .x11 from rfl).trans (by simpa using hx11),
      fun w hw1 hw2 => by omega, fun a _ => rfl⟩
    change s.getReg .x15 + 1#64 = _
    rw [hx15, ofNat64_add]
  | succ rem ih =>
    have hdone : done < 140 := by omega
    let b := carrBranchExit.res.toState s
    let m := carrStepBody.res.toState b
    have br : Steps image s 1 1 b := block_steps carrBranchExit
      (codeAt_drop image 0x10d4 53 rfl (by decide)) trivial (init_entry s hpc)
    have bpc : b.pc = 0x10d8 := by
      change (if s.getReg .x14 == 0#64 then (0x110c : Word) else 0x10d8) = _
      rw [hx14]
      have ne : BitVec.ofNat 64 (rem + 1) ≠ 0#64 := ofNat64_ne (by omega) (by decide) (by omega)
      simp [ne]
    let slot := chainNodeIdx ⟨done, hdone⟩
    have hx13' : s.getReg .x13 = BitVec.ofNat 64 (0x80 + 16 * slot.val) :=
      hx13 hdone (Nat.zero_lt_succ _)
    have obl := carrierInner_step_oblig b slot.val slot.isLt hx13'
    have body : Steps image b 8 8 m := block_steps carrStepBody
      (codeAt_drop image 0x10d8 54 rfl (by decide)) obl (init_entry b bpc)
    have hload : s.getMem (s.getReg .x13 + 8#64) = sig.extractLsb' (8 * (16 * slot.val + 8)) 64 := by
      rw [hx13', ofNat64_add, show 0x80 + 16 * slot.val + 8 = 0x80 + 16 * slot.val + 8 by rfl]
      exact hsig slot
    have hbit : (s.getMem (s.getReg .x13 + 8#64) >>> (63 : Nat)) =
        (carrierBitAt sig done).zeroExtend 64 := by
      rw [hload, word_hiBit, bytes_slot_hiBit sig slot.val]
      simp [carrierBitAt, dif_pos hdone, slot]
    have hm11 : m.getReg .x11 =
        (Spec.packBits (done % 64 + 1)
          (fun i : Fin (done % 64 + 1) => carrierBitAt sig (64 * (done / 64) + i.val))).zeroExtend 64 := by
      change s.getReg .x11 ||| BinOp.eval .sll (s.getMem (s.getReg .x13 + 8#64) >>> (63 : Nat)) (s.getReg .x12) = _
      rw [hx11, hbit, hx12]
      have hd64 : done % 64 < 64 := Nat.mod_lt _ (by decide)
      have hsh : ((BitVec.ofNat 64 (done % 64)).toNat % 64) = done % 64 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans hd64 (by decide)), Nat.mod_eq_of_lt hd64]
      change _ ||| ((carrierBitAt sig done).zeroExtend 64 <<< ((BitVec.ofNat 64 (done % 64)).toNat % 64)) = _
      rw [hsh]
      let f : Fin (done % 64 + 1) → BitVec 1 :=
        fun i => carrierBitAt sig (64 * (done / 64) + i.val)
      have hf1 : (fun i : Fin (done % 64) => carrierBitAt sig (64 * (done / 64) + i.val)) =
          (fun i : Fin (done % 64) => f i.castSucc) := rfl
      have hf2 : carrierBitAt sig done = f (Fin.last (done % 64)) := by
        dsimp [f]
        rw [show 64 * (done / 64) + (done % 64) = done by omega]
      rw [hf1, hf2]
      exact packBits_snoc f hd64
    have hm12 : m.getReg .x12 = BitVec.ofNat 64 (done % 64 + 1) := by
      change s.getReg .x12 + 1#64 = _
      rw [hx12, ofNat64_add]
    have hm13 : ∀ h : done + 1 < 140, 0 < rem →
        m.getReg .x13 = BitVec.ofNat 64 (0x80 + 16 * (chainNodeIdx ⟨done + 1, h⟩).val) := by
      intro h1 hrem
      change s.getReg .x13 + 16#64 = _
      rw [hx13', ofNat64_add, show (chainNodeIdx ⟨done + 1, h1⟩).val = slot.val + 1 by
        simpa [slot] using hstep 0 (by omega) h1]
      congr 1; try omega
    have hm14 : m.getReg .x14 = BitVec.ofNat 64 rem := by
      change s.getReg .x14 + 0xffffffffffffffff#64 = _
      rw [hx14]
      have hadd : BitVec.ofNat 64 rem + 1#64 = BitVec.ofNat 64 (rem + 1) := ofNat64_add rem 1
      rw [← hadd, BitVec.add_assoc, show (1#64 + 0xffffffffffffffff#64) = 0#64 from rfl, BitVec.add_zero]
    have hstep' : ∀ k, k + 1 < rem → (h : (done + 1) + k + 1 < 140) →
        (chainNodeIdx ⟨(done + 1) + k + 1, h⟩).val = (chainNodeIdx ⟨(done + 1) + k, by omega⟩).val + 1 := by
      intro k hk h
      have hs := hstep (k + 1) (by omega) (by rw [show done + (k + 1) + 1 = done + 1 + k + 1 by omega]; exact h)
      have eq1 : (⟨(done + 1) + k + 1, h⟩ : Fin 140) = ⟨done + (k + 1) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      have eq2 : (⟨(done + 1) + k, by omega⟩ : Fin 140) = ⟨done + (k + 1), by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [eq1, eq2]
      exact hs
    have hsum : done + 1 + rem = done + (rem + 1) := by omega
    by_cases hflush : done % 64 + 1 = 64
    · have mpc : m.pc = 0x10f8 := by
        change (if m.getReg .x12 != m.getReg .x16 then (0x10d4 : Word) else 0x10f8) = _
        rw [hm12, show m.getReg .x16 = 64#64 from hx16, hflush]
        rfl
      have hflushObl : carrWordFlush.res.obligs m := by
        simp only [carrWordFlush.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]
        rw [show m.getReg .x10 = BitVec.ofNat 64 (0x2408 + 8 * (done / 64)) from hx10]
        have size : MEMORY_BYTES = 16777216 := rfl
        exact validDword _ (by omega) (by omega)
      let u := carrWordFlush.res.toState m
      have wf : Steps image m 5 5 u := path_steps carrWordFlush hflushObl (init_entry m mpc)
      have hdiv : (done + 1) / 64 = done / 64 + 1 := by omega
      have hmod : (done + 1) % 64 = 0 := by omega
      have hu10 : u.getReg .x10 = BitVec.ofNat 64 (0x2408 + 8 * ((done + 1) / 64)) := by
        change m.getReg .x10 + 8#64 = _
        rw [show m.getReg .x10 = _ from hx10, ofNat64_add, hdiv, Nat.add_assoc,
          show 8 * (done / 64) + 8 = 8 * (done / 64 + 1) by omega]
      have hu11 : u.getReg .x11 = (Spec.packBits ((done + 1) % 64)
          (fun i : Fin ((done + 1) % 64) => carrierBitAt sig (64 * ((done + 1) / 64) + i.val))).zeroExtend 64 := by
        change (0 : Word) = _
        rw [hmod]
        rfl
      have hu12 : u.getReg .x12 = BitVec.ofNat 64 ((done + 1) % 64) := by
        change (0 : Word) = _
        rw [hmod]
        rfl
      have huMem (a : Word) : u.getMem a =
          if a = m.getReg .x10 + 0#64 then m.getReg .x11 else s.getMem a := by
        dsimp only [u, m, b]; rfl
      have husig : ∀ k : Fin 182, u.getMem (BitVec.ofNat 64 (0x80 + 16 * k.val + 8)) =
          sig.extractLsb' (8 * (16 * k.val + 8)) 64 := by
        intro k
        have hne : BitVec.ofNat 64 (0x80 + 16 * k.val + 8) ≠ BitVec.ofNat 64 (0x2408 + 8 * (done / 64)) :=
          ofNat64_ne (by have := k.isLt; omega) (by omega) (by have := k.isLt; omega)
        rw [huMem, BitVec.add_zero, show m.getReg .x10 = _ from hx10, if_neg hne]
        exact hsig k
      obtain ⟨sk, sc, t, skB, scE, rest, tpc, tx31, tx3, tx16, tx15, tx28, tx10, tx12, tx11, twords, tframe⟩ :=
        ih (done + 1) (by omega) u rfl hx31 hx3 hx16 hx15 hx28 hu10 hu12 hu11 hm13 hm14 husig hstep'
      rw [hsum] at tx10 tx12 tx11
      refine ⟨14 + sk, 14 + sc, t, by omega, by omega,
        ((br.trans body).trans wf).trans rest,
        tpc, tx31, tx3, tx16, tx15, tx28, tx10, tx12, tx11, ?_, ?_⟩
      · intro w hw1 hw2
        by_cases heq : w = done / 64
        · subst w
          have hnot : ∀ w', (done + 1) / 64 ≤ w' → w' < (done + 1 + rem) / 64 →
              BitVec.ofNat 64 (0x2408 + 8 * (done / 64)) ≠ BitVec.ofNat 64 (0x2408 + 8 * w') :=
            fun w' hw' _ => ofNat64_ne (by omega) (by omega) (by omega)
          rw [tframe _ hnot, huMem, BitVec.add_zero, show m.getReg .x10 = _ from hx10, if_pos rfl, hm11, hflush]
        · rw [← hsum] at hw1
          exact twords w hw1 (by omega)
      · intro a ha
        have hnot : ∀ w', (done + 1) / 64 ≤ w' → w' < (done + 1 + rem) / 64 →
            a ≠ BitVec.ofNat 64 (0x2408 + 8 * w') :=
          fun w' hw' hlt => ha w' (by omega) (by omega)
        rw [tframe a hnot, huMem, BitVec.add_zero, show m.getReg .x10 = _ from hx10,
          if_neg (ha (done / 64) (le_refl _) (by omega))]
    · have mpc : m.pc = 0x10d4 := by
        change (if m.getReg .x12 != m.getReg .x16 then (0x10d4 : Word) else 0x10f8) = _
        rw [hm12, show m.getReg .x16 = 64#64 from hx16]
        have hne : BitVec.ofNat 64 (done % 64 + 1) ≠ 64#64 :=
          ofNat64_ne (by omega) (by decide) hflush
        simp [hne]
      have hdiv : (done + 1) / 64 = done / 64 := by omega
      have hmod : (done + 1) % 64 = done % 64 + 1 := by omega
      have hm10 : m.getReg .x10 = BitVec.ofNat 64 (0x2408 + 8 * ((done + 1) / 64)) := by
        rw [hdiv]; exact hx10
      have hm11' : m.getReg .x11 = (Spec.packBits ((done + 1) % 64)
          (fun i : Fin ((done + 1) % 64) => carrierBitAt sig (64 * ((done + 1) / 64) + i.val))).zeroExtend 64 := by
        rw [hdiv, hmod]; exact hm11
      have hm12' : m.getReg .x12 = BitVec.ofNat 64 ((done + 1) % 64) := by
        rw [hmod]; exact hm12
      obtain ⟨sk, sc, t, skB, scE, rest, tpc, tx31, tx3, tx16, tx15, tx28, tx10, tx12, tx11, twords, tframe⟩ :=
        ih (done + 1) (by omega) m mpc hx31 hx3 hx16 hx15 hx28 hm10 hm12' hm11' hm13 hm14 hsig hstep'
      rw [hsum] at tx10 tx12 tx11
      refine ⟨9 + sk, 9 + sc, t, by omega, by omega,
        (br.trans body).trans rest,
        tpc, tx31, tx3, tx16, tx15, tx28, tx10, tx12, tx11, ?_, ?_⟩
      · intro w hw1 hw2
        exact twords w (by omega) (by omega)
      · intro a ha
        exact tframe a (fun w' hw' hlt => ha w' (by omega) (by omega))

private theorem chainNodeIdx_step_0 (k : Nat) (hk : k < 75) (h : 0 + k + 1 < 140) :
    (chainNodeIdx ⟨0 + k + 1, h⟩).val = (chainNodeIdx ⟨0 + k, by omega⟩).val + 1 := by
  simp only [chainNodeIdx, Nat.zero_add, show k < 76 by omega, show k + 1 < 76 by omega, ↓reduceIte]
  omega

private theorem chainNodeIdx_step_1 (k : Nat) (hk : k < 21) (h : 76 + k + 1 < 140) :
    (chainNodeIdx ⟨76 + k + 1, h⟩).val = (chainNodeIdx ⟨76 + k, by omega⟩).val + 1 := by
  simp only [chainNodeIdx, show ¬ (76 + k < 76) by omega, show ¬ (76 + k + 1 < 76) by omega,
    show 76 + k < 98 by omega, show 76 + k + 1 < 98 by omega, ↓reduceIte]
  omega

private theorem chainNodeIdx_step_2 (k : Nat) (hk : k < 19) (h : 98 + k + 1 < 140) :
    (chainNodeIdx ⟨98 + k + 1, h⟩).val = (chainNodeIdx ⟨98 + k, by omega⟩).val + 1 := by
  simp only [chainNodeIdx, show ¬ (98 + k < 76) by omega, show ¬ (98 + k + 1 < 76) by omega,
    show ¬ (98 + k < 98) by omega, show ¬ (98 + k + 1 < 98) by omega,
    show 98 + k < 118 by omega, show 98 + k + 1 < 118 by omega, ↓reduceIte]
  omega

private theorem chainNodeIdx_step_3 (k : Nat) (hk : k < 21) (h : 118 + k + 1 < 140) :
    (chainNodeIdx ⟨118 + k + 1, h⟩).val = (chainNodeIdx ⟨118 + k, by omega⟩).val + 1 := by
  simp only [chainNodeIdx, show ¬ (118 + k < 76) by omega, show ¬ (118 + k + 1 < 76) by omega,
    show ¬ (118 + k < 98) by omega, show ¬ (118 + k + 1 < 98) by omega,
    show ¬ (118 + k < 118) by omega, show ¬ (118 + k + 1 < 118) by omega, ↓reduceIte]
  omega

/-- Registers other than `sp` start at zero, and the setup block writes none of `a1`, `a2`, `a5`. -/
private theorem loaded_zero (msg : Message) (pk : PublicKey) (sig : Bytes 2935) (r : Reg)
    (hr : r = .x11 ∨ r = .x12 ∨ r = .x15) :
    (setupBlock.res.toState (loaded msg pk sig)).getReg r = 0 := by
  have start (r : Reg) (hr : r ≠ .x2) : (loaded msg pk sig).getReg r = 0 := by
    simp only [loaded, initialState, inputBuffers, List.foldl_cons, List.foldl_nil]
    rw [MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
    simp only [MachineState.getReg_writeBytesAsWords]
    cases r <;> first | exact absurd rfl hr | rfl
  rcases hr with rfl | rfl | rfl
  · exact (show _ = (loaded msg pk sig).getReg .x11 from rfl).trans (start _ (by decide))
  · exact (show _ = (loaded msg pk sig).getReg .x12 from rfl).trans (start _ (by decide))
  · exact (show _ = (loaded msg pk sig).getReg .x15 from rfl).trans (start _ (by decide))

private theorem carrier_run (sig : Bytes 2935) (s : MachineState)
    (hpc : s.pc = 0x107c) (hx31 : s.getReg .x31 = 0x2000) (hx3 : s.getReg .x3 = 0x2200)
    (hx28 : s.getReg .x28 = ((sig.extractLsb' (8 * 2928) 56).extractLsb' 4 52).zeroExtend 64)
    (hx11 : s.getReg .x11 = 0) (hx12 : s.getReg .x12 = 0) (hx15 : s.getReg .x15 = 0)
    (hsig : ∀ k : Fin 182, s.getMem (BitVec.ofNat 64 (0x80 + 16 * k.val + 8)) =
      sig.extractLsb' (8 * (16 * k.val + 8)) 64) :
    ∃ stps t, stps ≤ 2030 ∧ Steps image s stps stps t ∧
      t.pc = 0x1120 ∧ t.getReg .x31 = 0x2000 ∧ t.getReg .x3 = 0x2200 ∧
      t.getMem 0x2408 = decodeTw0 sig ∧
      t.getMem 0x2410 = decodeTw1 sig ∧
      t.getMem 0x2418 = decodeTw2 sig ∧
      ∀ a : Word, a ≠ 0x2408 → a ≠ 0x2410 → a ≠ 0x2418 → t.getMem a = s.getMem a := by
  let s0 := carrInit.res.toState s
  have pInit : Steps image s 2 2 s0 := path_steps carrInit trivial (pin_entry (init_entry s hpc) hx3)
  let o0 := carrOuter0.res.toState s0
  have pO0 : Steps image s0 6 6 o0 := path_steps carrOuter0 trivial
    (pin_entry (pin_entry (init_entry s0 rfl) rfl) (by change s.getReg .x15 = _; exact hx15))
  obtain ⟨k0, c0, s1, hk0, hc0, p0, pc1, x31_1, x3_1, x16_1, x15_1, x28_1, x10_1, x12_1, x11_1, w0, f0⟩ :=
    carr_inner_loop sig 0 _ 0 76 (by decide) o0 rfl hx31 rfl rfl rfl hx28
      (by simp only [Nat.zero_div, Nat.mul_zero, Nat.add_zero]; rfl)
      (by change s.getReg .x12 = _; rw [hx12]; rfl) (by change s.getReg .x11 = _; rw [hx11]; rfl)
      (fun _ _ => rfl) rfl hsig
      (fun k hk => chainNodeIdx_step_0 k (by omega))
  have hsig1 : ∀ k : Fin 182, s1.getMem (BitVec.ofNat 64 (0x80 + 16 * k.val + 8)) =
      sig.extractLsb' (8 * (16 * k.val + 8)) 64 := by
    intro k
    have hk := k.isLt
    rw [f0 _ (fun w hw1 hw2 => by
      have hw : w = 0 := by omega
      subst w
      exact ofNat64_ne (by omega) (by decide) (by omega))]
    exact hsig k
  let o1 := carrOuter1.res.toState s1
  have pO1 : Steps image s1 8 8 o1 := path_steps carrOuter1 trivial (pin_entry (pin_entry (init_entry s1 pc1) x3_1) x15_1)
  obtain ⟨k1, c1, s2, hk1, hc1, p1, pc2, x31_2, x3_2, x16_2, x15_2, x28_2, x10_2, x12_2, x11_2, w1, f1⟩ :=
    carr_inner_loop sig 1 _ 76 22 (by decide) o1 rfl x31_1 rfl x16_1 rfl x28_1
      x10_1 x12_1 x11_1 (fun _ _ => rfl) rfl hsig1 (fun k hk => chainNodeIdx_step_1 k (by omega))
  have hsig2 : ∀ k : Fin 182, s2.getMem (BitVec.ofNat 64 (0x80 + 16 * k.val + 8)) =
      sig.extractLsb' (8 * (16 * k.val + 8)) 64 := by
    intro k
    rw [f1 _ (fun w _ _ => by omega)]
    exact hsig1 k
  let o2 := carrOuter2.res.toState s2
  have pO2 : Steps image s2 10 10 o2 := path_steps carrOuter2 trivial (pin_entry (pin_entry (init_entry s2 pc2) x3_2) x15_2)
  obtain ⟨k2, c2, s3, hk2, hc2, p2, pc3, x31_3, x3_3, x16_3, x15_3, x28_3, x10_3, x12_3, x11_3, w2, f2⟩ :=
    carr_inner_loop sig 2 _ 98 20 (by decide) o2 rfl x31_2 rfl x16_2 rfl x28_2
      x10_2 x12_2 x11_2 (fun _ _ => rfl) rfl hsig2 (fun k hk => chainNodeIdx_step_2 k (by omega))
  have hsig3 : ∀ k : Fin 182, s3.getMem (BitVec.ofNat 64 (0x80 + 16 * k.val + 8)) =
      sig.extractLsb' (8 * (16 * k.val + 8)) 64 := by
    intro k
    rw [f2 _ (fun w _ _ => by omega)]
    exact hsig2 k
  let o3 := carrOuter3.res.toState s3
  have pO3 : Steps image s3 11 11 o3 := path_steps carrOuter3 trivial (pin_entry (pin_entry (init_entry s3 pc3) x3_3) x15_3)
  obtain ⟨k3, c3, s4, hk3, hc3, p3, pc4, x31_4, x3_4, x16_4, x15_4, x28_4, x10_4, x12_4, x11_4, w3, f3⟩ :=
    carr_inner_loop sig 3 _ 118 22 (by decide) o3 rfl x31_3 rfl x16_3 rfl x28_3
      x10_3 x12_3 x11_3 (fun _ _ => rfl) rfl hsig3 (fun k hk => chainNodeIdx_step_3 k (by omega))
  let o4 := carrOuter4.res.toState s4
  have pO4 : Steps image s4 2 2 o4 := path_steps carrOuter4 trivial (pin_entry (pin_entry (init_entry s4 pc4) x3_4) x15_4)
  have hfinObl : carrFinish.res.obligs o4 := by
    simp only [carrFinish.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]
    rw [show o4.getReg .x10 = s4.getReg .x10 from rfl, x10_4]
    decide
  let t := carrFinish.res.toState o4
  have pFin : Steps image o4 3 3 t := path_steps carrFinish hfinObl (init_entry o4 rfl)
  have htw0_pack : (Spec.packBits 64 (fun i : Fin 64 => carrierBitAt sig (64 * 0 + i.val))).zeroExtend 64 =
      decodeTw0 sig := by
    change BitVec.setWidth 64 (Spec.packBits 64 _) = decodeTw0 sig
    rw [BitVec.setWidth_eq]
    unfold decodeTw0
    congr 1; funext i
    simp only [Nat.mul_zero, Nat.zero_add, carrierBitAt]
    rw [dif_pos (by have := i.isLt; omega)]
  have htw1_pack : (Spec.packBits 64 (fun i : Fin 64 => carrierBitAt sig (64 * 1 + i.val))).zeroExtend 64 =
      decodeTw1 sig := by
    change BitVec.setWidth 64 (Spec.packBits 64 _) = decodeTw1 sig
    rw [BitVec.setWidth_eq]
    unfold decodeTw1
    congr 1; funext i
    simp only [Nat.mul_one, carrierBitAt]
    rw [dif_pos (by have := i.isLt; omega)]
  have htw2_pack : (Spec.packBits 12 (fun i : Fin 12 => carrierBitAt sig (64 * 2 + i.val))).zeroExtend 64 =
      (decodeTw2Lo sig).zeroExtend 64 := by
    congr 1
  have all := (((((((pInit.trans pO0).trans p0).trans pO1).trans p1).trans pO2).trans p2).trans pO3).trans
    ((p3.trans pO4).trans pFin)
  rw [hc0, hc1, hc2, hc3] at all
  refine ⟨2 + 6 + k0 + 8 + k1 + 10 + k2 + 11 + (k3 + 2 + 3), t, by omega, all, rfl, x31_4, rfl, ?_, ?_, ?_, ?_⟩
  · have h2408 : t.getMem 0x2408 = s1.getMem 0x2408 := by
      change (if (0x2408 : Word) = s4.getReg .x10 + 0#64 then _ else s4.getMem 0x2408) = _
      rw [BitVec.add_zero, x10_4, if_neg (by decide),
        f3 0x2408 (fun w hw1 hw2 => by have hw : w = 1 := (by omega); rw [hw]; decide)]
      change s3.getMem 0x2408 = _
      rw [f2 0x2408 (fun w hw1 hw2 => by omega)]
      change s2.getMem 0x2408 = _
      rw [f1 0x2408 (fun w hw1 hw2 => by omega)]
      rfl
    rw [h2408]
    exact (w0 0 (by decide) (by decide)).trans htw0_pack
  · have h2410 : t.getMem 0x2410 = s4.getMem 0x2410 := by
      change (if (0x2410 : Word) = s4.getReg .x10 + 0#64 then _ else s4.getMem 0x2410) = _
      rw [BitVec.add_zero, x10_4, if_neg (by decide)]
    rw [h2410]
    exact (w3 1 (by decide) (by decide)).trans htw1_pack
  · change (if (0x2418 : Word) = s4.getReg .x10 + 0#64 then
        s4.getReg .x11 ||| (s4.getReg .x28 <<< (12 : Nat)) else _) = _
    rw [BitVec.add_zero, x10_4, if_pos (by decide), x11_4, x28_4, htw2_pack]
    exact word_append_shift64 _ (decodeTw2Lo sig) (by decide)
  · intro a ha0 ha1 ha2
    change (if a = s4.getReg .x10 + 0#64 then _ else s4.getMem a) = s.getMem a
    rw [BitVec.add_zero, x10_4, if_neg (fun h => ha2 (h.trans (by decide))),
      f3 a (fun w hw1 hw2 => by have hw : w = 1 := (by omega); rw [hw]; exact ha1)]
    change s3.getMem a = s.getMem a
    rw [f2 a (fun w hw1 hw2 => by omega)]
    change s2.getMem a = s.getMem a
    rw [f1 a (fun w hw1 hw2 => by omega)]
    change s1.getMem a = s.getMem a
    rw [f0 a (fun w hw1 hw2 => by have hw : w = 0 := (by omega); rw [hw]; exact ha0)]
    rfl

/-! ### Phase 1C: `verifyCanonCheck` (`0x1120 .. 0x1180`, canonical `< 3^40 / 3^20`) -/

shrincs_block canonCheck0 := symRunAux {} (Images.verifyCode.drop 72) 0x1120 18 (pin SymState.init .x3 0x2200)
shrincs_block canonCheck1 := symRunAux {} (Images.verifyCode.drop 78) 0x1138 2 (pin SymState.init .x3 0x2200)
shrincs_block canonCheck2 := symRunAux {} (Images.verifyCode.drop 80) 0x1140 2 (pin SymState.init .x3 0x2200)
shrincs_block canonCheck3 := symRunAux {} (Images.verifyCode.drop 82) 0x1148 2 (pin SymState.init .x3 0x2200)

private theorem validTrits_iff (sig : Bytes 2935) :
    (decodeSig sig).validTrits = true ↔
      (((decodeTw0 sig).toNat < 3 ^ 40 ∧ (decodeTw1 sig).toNat < 3 ^ 40) ∧
        (decodeTw2 sig).toNat < 3 ^ 40) ∧ (decodeTw3 sig).toNat < 3 ^ 20 := by
  unfold decodeSig
  simp only [decide_eq_true_eq]
  exact ⟨fun ⟨a, b, c, d⟩ => ⟨⟨⟨a, b⟩, c⟩, d⟩, fun ⟨⟨⟨a, b⟩, c⟩, d⟩ => ⟨a, b, c, d⟩⟩

private theorem canon_check_run (sig : Bytes 2935) (s : MachineState)
    (hpc : s.pc = 0x1120) (hx31 : s.getReg .x31 = 0x2000) (hx3 : s.getReg .x3 = 0x2200)
    (htw0 : s.getMem 0x2408 = decodeTw0 sig)
    (htw1 : s.getMem 0x2410 = decodeTw1 sig)
    (htw2 : s.getMem 0x2418 = decodeTw2 sig)
    (htw3 : s.getMem 0x2420 = (decodeTw3 sig).zeroExtend 64) :
    ∃ k c t, k ≤ 24 ∧ c ≤ 24 ∧ Steps image s k c t ∧
      t.pc = (if (decodeSig sig).validTrits then 0x1150 else 0x1f5c) ∧
      t.getReg .x31 = 0x2000 ∧ t.getReg .x3 = 0x2200 ∧
      (∀ a : Word, t.getMem a = s.getMem a) := by
  let t0 := canonCheck0.res.toState s
  have p0 : Steps image s 6 15 t0 := block_steps canonCheck0
    (codeAt_drop image 0x1120 72 rfl (by decide)) trivial (pin_entry (init_entry s hpc) hx3)
  have pc0 : t0.pc = if (decodeTw0 sig).toNat < 3 ^ 40 then 0x1138 else 0x1f5c := by
    change (if !BitVec.ult (s.getMem 0x2408) (BitVec.ofNat 64 (3 ^ 40)) then (0x1f5c : Word) else 0x1138) = _
    rw [htw0, BitVec.ult]
    change (if !decide ((decodeTw0 sig).toNat < (BitVec.ofNat 64 (3 ^ 40)).toNat) then _ else _) = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt pow3_40_lt, not_decide_branch]
  by_cases h0 : (decodeTw0 sig).toNat < 3 ^ 40
  · let t1 := canonCheck1.res.toState t0
    have p1 : Steps image t0 2 2 t1 := block_steps canonCheck1
      (codeAt_drop image 0x1138 78 rfl (by decide)) trivial (pin_entry (init_entry t0 (pc0.trans (if_pos h0))) rfl)
    have pc1 : t1.pc = if (decodeTw1 sig).toNat < 3 ^ 40 then 0x1140 else 0x1f5c := by
      change (if !BitVec.ult (s.getMem 0x2410) (BitVec.ofNat 64 (3 ^ 40)) then (0x1f5c : Word) else 0x1140) = _
      rw [htw1, BitVec.ult]
      change (if !decide ((decodeTw1 sig).toNat < (BitVec.ofNat 64 (3 ^ 40)).toNat) then _ else _) = _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt pow3_40_lt, not_decide_branch]
    by_cases h1 : (decodeTw1 sig).toNat < 3 ^ 40
    · let t2 := canonCheck2.res.toState t1
      have p2 : Steps image t1 2 2 t2 := block_steps canonCheck2
        (codeAt_drop image 0x1140 80 rfl (by decide)) trivial (pin_entry (init_entry t1 (pc1.trans (if_pos h1))) rfl)
      have pc2 : t2.pc = if (decodeTw2 sig).toNat < 3 ^ 40 then 0x1148 else 0x1f5c := by
        change (if !BitVec.ult (s.getMem 0x2418) (BitVec.ofNat 64 (3 ^ 40)) then (0x1f5c : Word) else 0x1148) = _
        rw [htw2, BitVec.ult]
        change (if !decide ((decodeTw2 sig).toNat < (BitVec.ofNat 64 (3 ^ 40)).toNat) then _ else _) = _
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt pow3_40_lt, not_decide_branch]
      by_cases h2 : (decodeTw2 sig).toNat < 3 ^ 40
      · let t3 := canonCheck3.res.toState t2
        have p3 : Steps image t2 2 2 t3 := block_steps canonCheck3
          (codeAt_drop image 0x1148 82 rfl (by decide)) trivial (pin_entry (init_entry t2 (pc2.trans (if_pos h2))) rfl)
        have pc3 : t3.pc = if (decodeTw3 sig).toNat < 3 ^ 20 then 0x1150 else 0x1f5c := by
          change (if !BitVec.ult (s.getMem 0x2420) (BitVec.ofNat 64 (3 ^ 20)) then (0x1f5c : Word) else 0x1150) = _
          rw [htw3, BitVec.ult]
          change (if !decide (((decodeTw3 sig).zeroExtend 64).toNat < (BitVec.ofNat 64 (3 ^ 20)).toNat) then _ else _) = _
          rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (lt_trans (decodeTw3 sig).isLt (by decide)),
            Nat.mod_eq_of_lt (lt_trans pow3_20_lt (by decide)), not_decide_branch]
        refine ⟨12, 21, t3, by decide, by decide, ((p0.trans p1).trans p2).trans p3, ?_, hx31, rfl, fun _ => rfl⟩
        rw [pc3]
        by_cases h3 : (decodeTw3 sig).toNat < 3 ^ 20
        · rw [if_pos h3, if_pos ((validTrits_iff sig).mpr ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩)]
        · rw [if_neg h3, if_neg (fun hv => h3 ((validTrits_iff sig).mp hv).2)]
      · refine ⟨10, 19, t2, by decide, by decide, (p0.trans p1).trans p2, ?_, hx31, rfl, fun _ => rfl⟩
        rw [pc2, if_neg h2, if_neg (fun hv => h2 ((validTrits_iff sig).mp hv).1.2)]
    · refine ⟨8, 17, t1, by decide, by decide, p0.trans p1, ?_, hx31, rfl, fun _ => rfl⟩
      rw [pc1, if_neg h1, if_neg (fun hv => h1 ((validTrits_iff sig).mp hv).1.1.2)]
  · refine ⟨6, 15, t0, by decide, by decide, p0, ?_, hx31, rfl, fun _ => rfl⟩
    rw [pc0, if_neg h0, if_neg (fun hv => h0 ((validTrits_iff sig).mp hv).1.1.1)]

/-! ### Phase 1D: `verifyTritUnpack` (`0x1180 .. 0x11d8`, base-3 unpack of 140 trits to `0x2500..`) -/

def sigTritAt (sig : Bytes 2935) (j : Nat) : Fin 3 :=
  if j < 40 then ⟨((decodeTw0 sig).toNat / 3 ^ j) % 3, Nat.mod_lt _ (by decide)⟩
  else if j < 80 then ⟨((decodeTw1 sig).toNat / 3 ^ (j - 40)) % 3, Nat.mod_lt _ (by decide)⟩
  else if j < 120 then ⟨((decodeTw2 sig).toNat / 3 ^ (j - 80)) % 3, Nat.mod_lt _ (by decide)⟩
  else ⟨((decodeTw3 sig).toNat / 3 ^ (j - 120)) % 3, Nat.mod_lt _ (by decide)⟩

shrincs_block tritInit := pathRun {} image 0x1164 6 0x1150 (pin SymState.init .x3 0x2200)
shrincs_block tritOuter0 := pathRun {} image 0x1180 8 0x1164 (pin SymState.init .x18 0)
shrincs_block tritOuter1 := pathRun {} image 0x1180 8 0x1164 (pin SymState.init .x18 1)
shrincs_block tritOuter2 := pathRun {} image 0x1180 8 0x1164 (pin SymState.init .x18 2)
shrincs_block tritOuter3 := pathRun {} image 0x1180 8 0x1164 (pin SymState.init .x18 3)
shrincs_block tritOuter4 := pathRun {} image 0x11a8 3 0x1164 (pin SymState.init .x18 4)
shrincs_block tritInnerBranch := symRunAux {} (Images.verifyCode.drop 96) 0x1180 1 SymState.init
shrincs_block tritInnerStep := pathRun {} image 0x1180 7 0x1184 SymState.init
shrincs_block tritNext := pathRun {} image 0x1164 3 0x119c SymState.init

private theorem trit_inner_loop (g : Nat) (tw : Word) (base count done rem : Nat)
    (hcnt : done + rem = count) (hmax : base + count ≤ 140)
    (s : MachineState)
    (hpc : s.pc = 0x1180) (hx31 : s.getReg .x31 = 0x2000) (hx3 : s.getReg .x3 = 0x2200)
    (hx19 : s.getReg .x19 = 3) (hx18 : s.getReg .x18 = BitVec.ofNat 64 g)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 (0x2408 + 8 * g))
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 (0x2500 + 8 * (base + done)))
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 rem)
    (hx6 : s.getReg .x6 = BitVec.ofNat 64 (tw.toNat / 3 ^ done)) :
    ∃ stps cyc t, stps ≤ 7 * rem + 4 ∧ cyc ≤ 13 * rem + 4 ∧ Steps image s stps cyc t ∧
      t.pc = 0x1164 ∧ t.getReg .x31 = 0x2000 ∧ t.getReg .x3 = 0x2200 ∧
      t.getReg .x19 = 3 ∧ t.getReg .x18 = BitVec.ofNat 64 (g + 1) ∧
      t.getReg .x21 = BitVec.ofNat 64 (0x2408 + 8 * (g + 1)) ∧
      t.getReg .x20 = BitVec.ofNat 64 (0x2500 + 8 * (base + count)) ∧
      (∀ k, k < rem → t.getMem (BitVec.ofNat 64 (0x2500 + 8 * (base + done + k))) =
        BitVec.ofNat 64 ((tw.toNat / 3 ^ (done + k)) % 3)) ∧
      (∀ a : Word, a.toNat < 0x2500 + 8 * (base + done) ∨
        0x2500 + 8 * (base + count) ≤ a.toNat → t.getMem a = s.getMem a) := by
  induction rem generalizing done s with
  | zero =>
    let b := tritInnerBranch.res.toState s
    let t := tritNext.res.toState b
    have br : Steps image s 1 1 b := block_steps tritInnerBranch
      (codeAt_drop image 0x1180 96 rfl (by decide)) trivial (init_entry s hpc)
    have bpc : b.pc = 0x119c := by
      change (if s.getReg .x22 == 0#64 then (0x119c : Word) else 0x1184) = _
      rw [hx22]; rfl
    have nx : Steps image b 3 3 t := path_steps tritNext trivial (init_entry b bpc)
    refine ⟨4, 4, t, by omega, by omega, br.trans nx, rfl, hx31, hx3, hx19, ?_, ?_, ?_,
      fun _ hk => by omega, fun _ _ => rfl⟩
    · change s.getReg .x18 + 1#64 = _
      rw [hx18, ofNat64_add]
    · change s.getReg .x21 + 8#64 = _
      rw [hx21, ofNat64_add, Nat.add_assoc, show 8 * g + 8 = 8 * (g + 1) by omega]
    · change s.getReg .x20 = _
      rw [hx20, show base + done = base + count by omega]
  | succ rem ih =>
    let b := tritInnerBranch.res.toState s
    let m := tritInnerStep.res.toState b
    have br : Steps image s 1 1 b := block_steps tritInnerBranch
      (codeAt_drop image 0x1180 96 rfl (by decide)) trivial (init_entry s hpc)
    have bpc : b.pc = 0x1184 := by
      change (if s.getReg .x22 == 0#64 then (0x119c : Word) else 0x1184) = _
      rw [hx22]
      have ne : BitVec.ofNat 64 (rem + 1) ≠ 0#64 := ofNat64_ne (by omega) (by decide) (by omega)
      simp [ne]
    have obl : tritInnerStep.res.obligs b := by
      simp only [tritInnerStep.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]
      rw [show b.getReg .x20 = s.getReg .x20 from rfl, hx20]
      have size : MEMORY_BYTES = 16777216 := rfl
      exact validDword _ (by omega) (by omega)
    have stp : Steps image b 6 12 m := path_steps tritInnerStep obl (init_entry b bpc)
    have hm20 : m.getReg .x20 = BitVec.ofNat 64 (0x2500 + 8 * (base + (done + 1))) := by
      change s.getReg .x20 + 8#64 = _
      rw [hx20, ofNat64_add, Nat.add_assoc, show 8 * (base + done) + 8 = 8 * (base + (done + 1)) by omega]
    have hm22 : m.getReg .x22 = BitVec.ofNat 64 rem := by
      change s.getReg .x22 + 0xffffffffffffffff#64 = _
      rw [hx22]
      have hadd : BitVec.ofNat 64 rem + 1#64 = BitVec.ofNat 64 (rem + 1) := ofNat64_add rem 1
      rw [← hadd, BitVec.add_assoc, show (1#64 + 0xffffffffffffffff#64) = 0#64 from rfl, BitVec.add_zero]
    have hm6 : m.getReg .x6 = BitVec.ofNat 64 (tw.toNat / 3 ^ (done + 1)) := by
      change rv64_divu (s.getReg .x6) (s.getReg .x19) = _
      rw [hx6, hx19]
      apply BitVec.eq_of_toNat_eq
      change (rv64_divu (BitVec.ofNat 64 (tw.toNat / 3 ^ done)) (BitVec.ofNat 64 3)).toNat = _
      rw [wordDiv_toNat _ 3 (by decide) (by decide), BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) (BitVec.isLt _)),
        Nat.div_div_eq_div_mul, ← pow_succ, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) (BitVec.isLt _))]
    have hmMem (a : Word) : m.getMem a =
        if a = s.getReg .x20 + 0#64 then rv64_remu (s.getReg .x6) (s.getReg .x19) else s.getMem a := by
      dsimp only [m, b]; rfl
    obtain ⟨sk, sc, t, skB, scB, rest, tpc, tx31, tx3, tx19, tx18, tx21, tx20, ttrits, tframe⟩ :=
      ih (done + 1) (by omega) m rfl hx31 hx3 hx19 hx18 hx21 hm20 hm22 hm6
    refine ⟨7 + sk, 13 + sc, t, by omega, by omega, (br.trans stp).trans rest,
      tpc, tx31, tx3, tx19, tx18, tx21, tx20, ?_, ?_⟩
    · intro k hk
      cases k with
      | zero =>
        rw [Nat.add_zero, tframe _ (Or.inl (by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          omega)), hmMem, BitVec.add_zero, hx20, if_pos rfl, hx6, hx19]
        change rv64_remu (BitVec.ofNat 64 (tw.toNat / 3 ^ done)) (BitVec.ofNat 64 3) = _
        rw [trit_step_rem, Nat.add_zero, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) (BitVec.isLt _))]
      | succ k =>
        have hk' : k < rem := by omega
        have ht := ttrits k hk'
        rw [show base + (done + 1) + k = base + done + (k + 1) by omega,
          show done + 1 + k = done + (k + 1) by omega] at ht
        exact ht
    · intro a ha
      rw [tframe a (by rcases ha with h | h <;> [left; right] <;> omega), hmMem, BitVec.add_zero, hx20]
      have hne : a ≠ BitVec.ofNat 64 (0x2500 + 8 * (base + done)) := by
        intro he
        rw [he, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ha
        omega
      rw [if_neg hne]

private theorem trit_unpack_run (sig : Bytes 2935) (s : MachineState)
    (hpc : s.pc = 0x1150) (hx31 : s.getReg .x31 = 0x2000) (hx3 : s.getReg .x3 = 0x2200)
    (htw0 : s.getMem 0x2408 = decodeTw0 sig)
    (htw1 : s.getMem 0x2410 = decodeTw1 sig)
    (htw2 : s.getMem 0x2418 = decodeTw2 sig)
    (htw3 : s.getMem 0x2420 = (decodeTw3 sig).zeroExtend 64) :
    ∃ k c t, k ≤ 1030 ∧ c ≤ 1870 ∧ Steps image s k c t ∧
      t.pc = 0x11a8 ∧ t.getReg .x31 = 0x2000 ∧ t.getReg .x3 = 0x2200 ∧
      (∀ j : Fin 140, t.getMem (BitVec.ofNat 64 (0x2500 + 8 * j.val)) = topBit64 (sigTritAt sig j.val)) ∧
      (∀ a : Word, a.toNat < 0x2500 ∨ 0x2960 ≤ a.toNat → t.getMem a = s.getMem a) := by
  let s0 := tritInit.res.toState s
  have pInit : Steps image s 5 5 s0 := path_steps tritInit trivial (pin_entry (init_entry s hpc) hx3)
  have o0_obl : tritOuter0.res.obligs s0 := by
    have size : MEMORY_BYTES = 16777216 := rfl
    change accessValid 0x2408 8 = true; decide
  let o0 := tritOuter0.res.toState s0
  have pO0 : Steps image s0 6 6 o0 := path_steps tritOuter0 o0_obl (pin_entry (init_entry s0 rfl) rfl)
  obtain ⟨k0, c0, s1, hk0, hc0, p0, pc1, x31_1, x3_1, x19_1, x18_1, x21_1, x20_1, t0, f0⟩ :=
    trit_inner_loop 0 (decodeTw0 sig) 0 40 0 40 rfl (by decide) o0 rfl hx31 rfl rfl rfl rfl rfl rfl
      (by change s.getMem 0x2408 = BitVec.ofNat 64 ((decodeTw0 sig).toNat / 1); rw [htw0, Nat.div_one, BitVec.ofNat_toNat, BitVec.setWidth_eq])
  have m1_2410 : s1.getMem 0x2410 = decodeTw1 sig :=
    (f0 0x2410 (Or.inl (by decide))).trans htw1
  have o1_obl : tritOuter1.res.obligs s1 := by
    simp only [tritOuter1.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero, x21_1]
    decide
  let o1 := tritOuter1.res.toState s1
  have pO1 : Steps image s1 6 6 o1 := path_steps tritOuter1 o1_obl (pin_entry (init_entry s1 pc1) x18_1)
  obtain ⟨k1, c1, s2, hk1, hc1, p1, pc2, x31_2, x3_2, x19_2, x18_2, x21_2, x20_2, t1, f1⟩ :=
    trit_inner_loop 1 (decodeTw1 sig) 40 40 0 40 rfl (by decide) o1 rfl x31_1 x3_1 x19_1 rfl x21_1 x20_1 rfl
      (by change s1.getMem (s1.getReg .x21) = BitVec.ofNat 64 ((decodeTw1 sig).toNat / 1); rw [x21_1, show BitVec.ofNat 64 (0x2408 + 8 * (0 + 1)) = 0x2410 by decide, m1_2410, Nat.div_one, BitVec.ofNat_toNat, BitVec.setWidth_eq])
  have m2_2418 : s2.getMem 0x2418 = decodeTw2 sig :=
    (f1 0x2418 (Or.inl (by decide))).trans ((f0 0x2418 (Or.inl (by decide))).trans htw2)
  have o2_obl : tritOuter2.res.obligs s2 := by
    simp only [tritOuter2.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero, x21_2]
    decide
  let o2 := tritOuter2.res.toState s2
  have pO2 : Steps image s2 6 6 o2 := path_steps tritOuter2 o2_obl (pin_entry (init_entry s2 pc2) x18_2)
  obtain ⟨k2, c2, s3, hk2, hc2, p2, pc3, x31_3, x3_3, x19_3, x18_3, x21_3, x20_3, t2, f2⟩ :=
    trit_inner_loop 2 (decodeTw2 sig) 80 40 0 40 rfl (by decide) o2 rfl x31_2 x3_2 x19_2 rfl x21_2 x20_2 rfl
      (by change s2.getMem (s2.getReg .x21) = BitVec.ofNat 64 ((decodeTw2 sig).toNat / 1); rw [x21_2, show BitVec.ofNat 64 (0x2408 + 8 * (1 + 1)) = 0x2418 by decide, m2_2418, Nat.div_one, BitVec.ofNat_toNat, BitVec.setWidth_eq])
  have m3_2420 : s3.getMem 0x2420 = (decodeTw3 sig).zeroExtend 64 :=
    (f2 0x2420 (Or.inl (by decide))).trans ((f1 0x2420 (Or.inl (by decide))).trans
      ((f0 0x2420 (Or.inl (by decide))).trans htw3))
  have o3_obl : tritOuter3.res.obligs s3 := by
    simp only [tritOuter3.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero, x21_3]
    decide
  let o3 := tritOuter3.res.toState s3
  have pO3 : Steps image s3 7 7 o3 := path_steps tritOuter3 o3_obl (pin_entry (init_entry s3 pc3) x18_3)
  obtain ⟨k3, c3, s4, hk3, hc3, p3, pc4, x31_4, x3_4, x19_4, x18_4, x21_4, x20_4, t3, f3⟩ :=
    trit_inner_loop 3 ((decodeTw3 sig).zeroExtend 64) 120 20 0 20 rfl (by decide) o3 rfl x31_3 x3_3 x19_3 rfl
      x21_3 x20_3 rfl (by change s3.getMem (s3.getReg .x21) = BitVec.ofNat 64 (((decodeTw3 sig).zeroExtend 64).toNat / 1); rw [x21_3, show BitVec.ofNat 64 (0x2408 + 8 * (2 + 1)) = 0x2420 by decide, m3_2420, Nat.div_one, BitVec.ofNat_toNat, BitVec.setWidth_eq])
  let t := tritOuter4.res.toState s4
  have pO4 : Steps image s4 2 2 t := path_steps tritOuter4 trivial (pin_entry (init_entry s4 pc4) x18_4)
  have all := (((((((pInit.trans pO0).trans p0).trans pO1).trans p1).trans pO2).trans p2).trans pO3).trans
    (p3.trans pO4)
  refine ⟨_, _, t, by omega, by omega, all, rfl, x31_4, x3_4, ?_, ?_⟩
  · intro j
    have hj := j.isLt
    change s4.getMem (BitVec.ofNat 64 (0x2500 + 8 * j.val)) = topBit64 (sigTritAt sig j.val)
    by_cases h40 : j.val < 40
    · have ha : (BitVec.ofNat 64 (0x2500 + 8 * j.val)).toNat < 0x2500 + 8 * 40 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
      have h120 : (BitVec.ofNat 64 (0x2500 + 8 * j.val)).toNat < 0x2500 + 8 * (120 + 0) := by omega
      have h80 : (BitVec.ofNat 64 (0x2500 + 8 * j.val)).toNat < 0x2500 + 8 * (80 + 0) := by omega
      have h40' : (BitVec.ofNat 64 (0x2500 + 8 * j.val)).toNat < 0x2500 + 8 * (40 + 0) := by omega
      change s4.getMem (BitVec.ofNat 64 (0x2500 + 8 * j.val)) = topBit64 (sigTritAt sig j.val)
      rw [f3 _ (Or.inl h120)]
      change s3.getMem (BitVec.ofNat 64 (0x2500 + 8 * j.val)) = topBit64 (sigTritAt sig j.val)
      rw [f2 _ (Or.inl h80)]
      change s2.getMem (BitVec.ofNat 64 (0x2500 + 8 * j.val)) = topBit64 (sigTritAt sig j.val)
      rw [f1 _ (Or.inl h40')]
      have ht := t0 j.val h40
      rw [Nat.zero_add] at ht
      change s1.getMem (BitVec.ofNat 64 (0x2500 + 8 * j.val)) = topBit64 (sigTritAt sig j.val)
      simpa only [sigTritAt, if_pos h40, topBit64, Nat.zero_add] using ht
    · by_cases h80 : j.val < 80
      · have ha1 : (BitVec.ofNat 64 (0x2500 + 8 * j.val)).toNat < 0x2500 + 8 * 80 := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
        have h120 : (BitVec.ofNat 64 (0x2500 + 8 * j.val)).toNat < 0x2500 + 8 * (120 + 0) := by omega
        have h80' : (BitVec.ofNat 64 (0x2500 + 8 * j.val)).toNat < 0x2500 + 8 * (80 + 0) := by omega
        change s4.getMem (BitVec.ofNat 64 (0x2500 + 8 * j.val)) = topBit64 (sigTritAt sig j.val)
        rw [f3 _ (Or.inl h120)]
        change s3.getMem (BitVec.ofNat 64 (0x2500 + 8 * j.val)) = topBit64 (sigTritAt sig j.val)
        rw [f2 _ (Or.inl h80')]
        have ht := t1 (j.val - 40) (by omega)
        rw [show 40 + 0 + (j.val - 40) = j.val by omega, Nat.zero_add] at ht
        change s2.getMem (BitVec.ofNat 64 (0x2500 + 8 * j.val)) = topBit64 (sigTritAt sig j.val)
        simpa only [sigTritAt, if_neg h40, if_pos h80, topBit64] using ht
      · by_cases h120 : j.val < 120
        · have ha2 : (BitVec.ofNat 64 (0x2500 + 8 * j.val)).toNat < 0x2500 + 8 * 120 := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
          have h120' : (BitVec.ofNat 64 (0x2500 + 8 * j.val)).toNat < 0x2500 + 8 * (120 + 0) := by omega
          change s4.getMem (BitVec.ofNat 64 (0x2500 + 8 * j.val)) = topBit64 (sigTritAt sig j.val)
          rw [f3 _ (Or.inl h120')]
          have ht := t2 (j.val - 80) (by omega)
          rw [show 80 + 0 + (j.val - 80) = j.val by omega, Nat.zero_add] at ht
          change s3.getMem (BitVec.ofNat 64 (0x2500 + 8 * j.val)) = topBit64 (sigTritAt sig j.val)
          simpa only [sigTritAt, if_neg h40, if_neg h80, if_pos h120, topBit64] using ht
        · have htw3n : ((decodeTw3 sig).zeroExtend 64).toNat = (decodeTw3 sig).toNat := by
            rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_trans (decodeTw3 sig).isLt (by decide))]
          have ht := t3 (j.val - 120) (by omega)
          rw [htw3n, show 120 + 0 + (j.val - 120) = j.val by omega, Nat.zero_add] at ht
          simpa only [sigTritAt, if_neg h40, if_neg h80, if_neg h120, topBit64] using ht
  · intro a ha
    change s4.getMem a = s.getMem a
    rcases ha with h | h
    · exact (f3 a (Or.inl (by omega))).trans ((f2 a (Or.inl (by omega))).trans
        ((f1 a (Or.inl (by omega))).trans (f0 a (Or.inl (by omega)))))
    · exact (f3 a (Or.inr (by omega))).trans ((f2 a (Or.inr (by omega))).trans
        ((f1 a (Or.inr (by omega))).trans (f0 a (Or.inr (by omega)))))

/-! ### Phase 2: Grouped `g = 8` `H_MSG` Search (`0x11d8 .. 0x12d4`) -/

shrincs_block hmsgInitBlock := pathRun {} image 0x11d8 23 0x11a8 (pin SymState.init .x3 0x2200)
shrincs_block messageRequest := pathRun {} image 0 22 0x11d8 hashBases
shrincs_block checkWord0 := symRunAux {} (Images.verifyCode.drop 139) 0x122c 4 (pin SymState.init .x3 0x2200)
shrincs_block checkIndex := symRunAux {} (Images.verifyCode.drop 143) 0x123c 4 SymState.init
shrincs_block checkWord2 := symRunAux {} (Images.verifyCode.drop 147) 0x124c 5 (pin SymState.init .x3 0x2200)
shrincs_block checkWord3 := symRunAux {} (Images.verifyCode.drop 152) 0x1260 4 (pin SymState.init .x3 0x2200)
shrincs_block hmsgRetryBlock := symRunAux {} (Images.verifyCode.drop 156) 0x1270 2 SymState.init
shrincs_block hmsgRejectJump := pathRun {} image 0x1f5c 2 0x1278 SymState.init

private theorem extractMasked (w : Word) (k n : Nat) (hn : n ≤ 64) :
    ((w >>> k) &&& BitVec.ofNat 64 (2 ^ n - 1)).toNat = (w.toNat / 2 ^ k) % 2 ^ n := by
  have mask : 2 ^ n - 1 < 2 ^ 64 :=
    lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos _) (by decide)) (Nat.pow_le_pow_right (by decide) hn)
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt mask,
    Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod]

private theorem hmsgAccept_iff (digest : BitVec 256) :
    hmsgAccept digest = true ↔
      (((digest.extractLsb' 0 64).toNat % 2 ^ 32 < BGS_DELTA ∧
        ((digest.extractLsb' 0 64).toNat / 2 ^ 32) % 512 < 384) ∧
        (digest.extractLsb' 128 64).toNat % 2 ^ 52 < BGS_N6_4) ∧
      (digest.extractLsb' 192 64).toNat % 2 ^ 51 < BGS_N6_3_N5 := by
  dsimp only [hmsgAccept]
  simp only [Bool.and_eq_true_iff, decide_eq_true_eq]

structure DigestWords (s : MachineState) (digest : BitVec 256) : Prop where
  word0 : s.getReg .x5 = digest.extractLsb' 0 64
  word1 : s.getReg .x6 = digest.extractLsb' 64 64
  word2 : (s.getReg .x28).toNat = (digest.extractLsb' 128 64).toNat % 2 ^ 52
  word3 : (s.getReg .x29).toNat = (digest.extractLsb' 192 64).toNat % 2 ^ 51
  idx3 : (s.getReg .x12).toNat = ((digest.extractLsb' 0 64).toNat / 2 ^ 32) % 512

structure HMsgSearchResult where
  found : Option (Nat × BitVec 256)
  calls : Nat

def hmsgSearchOn (answer : Tape) (i base : Nat) (rand : Node) (msg : Message) :
    (fuel offset : Nat) → HMsgSearchResult
  | 0, _ => ⟨none, 0⟩
  | fuel + 1, off =>
    let q := reqHMsg (base + off) rand msg
    let d := answer i q
    if hmsgAccept d then ⟨some (base + off, d), 1⟩
    else
      let rest := hmsgSearchOn answer (i + 1) base rand msg fuel (off + 1)
      ⟨rest.found, 1 + rest.calls⟩

theorem hmsgSearchOn_const (h : Hash) (i base : Nat) (rand : Node) (msg : Message) (fuel off : Nat) :
    let out := hmsgSearchOn (fun _ => h) i base rand msg fuel off
    out.found.map Prod.fst = findCtrAux (fun c => hmsgAccept (h (reqHMsg c rand msg))) fuel (base + off) ∧
    out.calls = findCtrSteps (fun c => hmsgAccept (h (reqHMsg c rand msg))) fuel (base + off) ∧
    (∀ c d, out.found = some (c, d) → d = h (reqHMsg c rand msg) ∧ hmsgAccept d = true) := by
  induction fuel generalizing i off with
  | zero => simp [hmsgSearchOn, findCtrAux, findCtrSteps]
  | succ fuel ih =>
    dsimp only
    rw [hmsgSearchOn, findCtrAux, findCtrSteps]
    by_cases ha : hmsgAccept (h (reqHMsg (base + off) rand msg)) = true
    · simp only [ha, ↓reduceIte, Option.map_some, true_and]
      intro c d heq
      injection heq with hc
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc
      exact ⟨rfl, ha⟩
    · have haf : hmsgAccept (h (reqHMsg (base + off) rand msg)) = false := Bool.eq_false_iff.mpr ha
      simp only [haf, Bool.false_eq_true, ↓reduceIte]
      have ih' := ih (i + 1) (off + 1)
      rw [show base + (off + 1) = base + off + 1 by omega] at ih'
      refine ⟨ih'.1, by omega, ih'.2.2⟩

private theorem hmsgHeader (ctr : Nat) (hctr : ctr < 2 ^ 25) :
    (BitVec.ofNat 64 ctr <<< (8 : Nat)) ||| 3#64 = w0HMsg ctr := by
  rw [BitVec.or_comm]
  change BitVec.ofNat 64 3 ||| (BitVec.ofNat 64 ctr <<< 8) = _
  rw [word_or_shift _ _ _ (by decide) (lt_trans (show 3 + ctr * 2 ^ 8 < 2 ^ 34 by omega) (by decide))]
  unfold w0HMsg
  rw [Nat.mod_eq_of_lt hctr, Nat.mul_comm ctr]

private theorem hmsg_checks (s : MachineState) (digest : BitVec 256)
    (pc : s.pc = 0x1228) (target : s.getReg .x12 = 0x2220) (gp : s.getReg .x3 = 0x2200)
    (hx26 : s.getReg .x26 = BitVec.ofNat 64 BGS_DELTA)
    (hx27 : s.getReg .x27 = BitVec.ofNat 64 BGS_N6_4)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 BGS_N6_3_N5) :
    ∃ k t, k ≤ 17 ∧ Steps image (writeHash s digest) k k t ∧
      t.pc = (if hmsgAccept digest then 0x127c else 0x1270) ∧
      (∀ a : Word, t.getMem a = (writeHash s digest).getMem a) ∧
      t.getReg .x31 = s.getReg .x31 ∧ t.getReg .x3 = s.getReg .x3 ∧
      t.getReg .x22 = s.getReg .x22 ∧ t.getReg .x24 = s.getReg .x24 ∧
      t.getReg .x25 = s.getReg .x25 ∧ t.getReg .x26 = s.getReg .x26 ∧
      t.getReg .x27 = s.getReg .x27 ∧
      (hmsgAccept digest = true → DigestWords t digest) := by
  let after := writeHash s digest
  let t0 := checkWord0.res.toState after
  have apc : after.pc = 0x122c := by change s.pc + 4 = _; rw [pc]; rfl
  have b0 : Steps image after 4 4 t0 := block_steps checkWord0
    (codeAt_drop image 0x122c 139 rfl (by decide)) trivial
    (pin_entry (init_entry after apc) ((writeHash_reg s digest .x3).trans gp))
  have ws (a : Word) := writeHash_words s digest 0x2220 target a
  have w0 : after.getMem 0x2220 = digest.extractLsb' 0 64 := by rw [ws]; rfl
  have w1 : after.getMem 0x2228 = digest.extractLsb' 64 64 := by rw [ws]; rfl
  have w2 : after.getMem 0x2230 = digest.extractLsb' 128 64 := by rw [ws]; rfl
  have w3 : after.getMem 0x2238 = digest.extractLsb' 192 64 := by rw [ws]; rfl
  have rx26 : after.getReg .x26 = BitVec.ofNat 64 BGS_DELTA := (writeHash_reg s digest .x26).trans hx26
  have rx27 : after.getReg .x27 = BitVec.ofNat 64 BGS_N6_4 := (writeHash_reg s digest .x27).trans hx27
  have rx22 : after.getReg .x22 = BitVec.ofNat 64 BGS_N6_3_N5 := (writeHash_reg s digest .x22).trans hx22
  have a0 : t0.pc = (if (digest.extractLsb' 0 64).toNat % 2 ^ 32 < BGS_DELTA then 0x123c else 0x1270) := by
    change (if !BitVec.ult ((after.getMem 0x2220 <<< (32 : Nat)) >>> (32 : Nat)) (after.getReg .x26)
      then (0x1270 : Word) else 0x123c) = _
    rw [w0, rx26, BitVec.ult]
    change (if !decide (((digest.extractLsb' 0 64 <<< (32 : Nat)) >>> (32 : Nat)).toNat <
        (BitVec.ofNat 64 BGS_DELTA).toNat) then (0x1270 : Word) else 0x123c) = _
    rw [lowBits _ 32 (by decide), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : BGS_DELTA < 2 ^ 64),
      not_decide_branch]
  by_cases accept0 : (digest.extractLsb' 0 64).toNat % 2 ^ 32 < BGS_DELTA
  · let t1 := checkIndex.res.toState t0
    have path1 : Steps image t0 4 4 t1 := block_steps checkIndex
      (codeAt_drop image 0x123c 143 rfl (by decide)) trivial (init_entry t0 (a0.trans (if_pos accept0)))
    have i3 : (t1.getReg .x12).toNat = ((digest.extractLsb' 0 64).toNat / 2 ^ 32) % 512 := by
      change ((after.getMem 0x2220 >>> (32 : Nat)) &&& BitVec.ofNat 64 (2 ^ 9 - 1)).toNat = _
      rw [w0, extractMasked _ 32 9 (by decide)]
      rfl
    have a1 : t1.pc = (if ((digest.extractLsb' 0 64).toNat / 2 ^ 32) % 512 < 384 then 0x124c else 0x1270) := by
      change (if !decide ((t1.getReg .x12).toNat < 384) then (0x1270 : Word) else 0x124c) = _
      rw [i3]
      exact not_decide_branch _ _ _
    by_cases accept1 : ((digest.extractLsb' 0 64).toNat / 2 ^ 32) % 512 < 384
    · let t2 := checkWord2.res.toState t1
      have path2 : Steps image t1 5 5 t2 := block_steps checkWord2
        (codeAt_drop image 0x124c 147 rfl (by decide)) trivial
        (pin_entry (init_entry t1 (a1.trans (if_pos accept1))) rfl)
      have rem2 : (t2.getReg .x28).toNat = (digest.extractLsb' 128 64).toNat % 2 ^ 52 := by
        change ((after.getMem 0x2230 <<< (12 : Nat)) >>> (12 : Nat)).toNat = _
        rw [w2, lowBits _ 12 (by decide)]
      have a2 : t2.pc = (if (digest.extractLsb' 128 64).toNat % 2 ^ 52 < BGS_N6_4 then 0x1260 else 0x1270) := by
        change (if !BitVec.ult (t2.getReg .x28) (after.getReg .x27) then (0x1270 : Word) else 0x1260) = _
        rw [rx27, BitVec.ult]
        change (if !decide ((t2.getReg .x28).toNat < (BitVec.ofNat 64 BGS_N6_4).toNat)
          then (0x1270 : Word) else 0x1260) = _
        rw [rem2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : BGS_N6_4 < 2 ^ 64), not_decide_branch]
      by_cases accept2 : (digest.extractLsb' 128 64).toNat % 2 ^ 52 < BGS_N6_4
      · let t3 := checkWord3.res.toState t2
        have path3 : Steps image t2 4 4 t3 := block_steps checkWord3
          (codeAt_drop image 0x1260 152 rfl (by decide)) trivial
          (pin_entry (init_entry t2 (a2.trans (if_pos accept2))) rfl)
        have rem3 : (t3.getReg .x29).toNat = (digest.extractLsb' 192 64).toNat % 2 ^ 51 := by
          change ((after.getMem 0x2238 <<< (13 : Nat)) >>> (13 : Nat)).toNat = _
          rw [w3, lowBits _ 13 (by decide)]
        refine ⟨17, t3, by decide, ((b0.trans path1).trans path2).trans path3, ?_, fun _ => rfl,
          rfl, gp.symm, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨w0, w1, rem2, rem3, i3⟩⟩
        change (if BitVec.ult (t3.getReg .x29) (after.getReg .x22) then (0x127c : Word) else 0x1270) = _
        rw [rx22, BitVec.ult]
        change (if decide ((t3.getReg .x29).toNat < (BitVec.ofNat 64 BGS_N6_3_N5).toNat)
          then (0x127c : Word) else 0x1270) = _
        rw [rem3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : BGS_N6_3_N5 < 2 ^ 64)]
        by_cases accept3 : (digest.extractLsb' 192 64).toNat % 2 ^ 51 < BGS_N6_3_N5
        · rw [if_pos (decide_eq_true accept3),
            if_pos ((hmsgAccept_iff digest).mpr ⟨⟨⟨accept0, accept1⟩, accept2⟩, accept3⟩)]
        · rw [if_neg (by simpa using accept3),
            if_neg (fun eq => accept3 ((hmsgAccept_iff digest).mp eq).2)]
      · have failed : ¬ hmsgAccept digest = true := fun eq => accept2 ((hmsgAccept_iff digest).mp eq).1.2
        refine ⟨13, t2, by decide, (b0.trans path1).trans path2, ?_, fun _ => rfl,
          rfl, gp.symm, rfl, rfl, rfl, rfl, rfl, fun eq => (failed eq).elim⟩
        rw [a2, if_neg accept2, if_neg failed]
    · have failed : ¬ hmsgAccept digest = true := fun eq => accept1 ((hmsgAccept_iff digest).mp eq).1.1.2
      refine ⟨8, t1, by decide, b0.trans path1, ?_, fun _ => rfl,
        rfl, gp.symm, rfl, rfl, rfl, rfl, rfl, fun eq => (failed eq).elim⟩
      rw [a1, if_neg accept1, if_neg failed]
  · have failed : ¬ hmsgAccept digest = true := fun eq => accept0 ((hmsgAccept_iff digest).mp eq).1.1.1
    refine ⟨4, t0, by decide, b0, ?_, fun _ => rfl,
      rfl, gp.symm, rfl, rfl, rfl, rfl, rfl, fun eq => (failed eq).elim⟩
    rw [a0, if_neg accept0, if_neg failed]

private theorem hmsg_search_loop (answer : Tape) (i base : Nat) (hb : base < 2 ^ 25 - 7)
    (rand : Node) (msg : Message) (fuel off : Nat) (hsum : off + fuel = 8) (s : MachineState)
    (hpc : s.pc = 0x11d8) (hx31 : s.getReg .x31 = 0x2000) (hx3 : s.getReg .x3 = 0x2200)
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 (base + off))
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 (base + 8))
    (hx26 : s.getReg .x26 = BitVec.ofNat 64 BGS_DELTA)
    (hx27 : s.getReg .x27 = BitVec.ofNat 64 BGS_N6_4)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 BGS_N6_3_N5)
    (hrand : nodeAt s 0x80 = rand)
    (hmsg : ∀ j : Fin 4, s.getMem (BitVec.ofNat 64 (0x30 + 8 * j.val)) = msg.extractLsb' (64 * j.val) 64)
    (hpos : 0 < fuel) :
    let out := hmsgSearchOn answer i base rand msg fuel off
    ∃ k c t, k ≤ 41 * out.calls ∧ c ≤ 171 * out.calls ∧
      Trace image answer i s k c out.calls out.calls t ∧
      t.getReg .x31 = 0x2000 ∧ t.getReg .x3 = 0x2200 ∧
      (match out.found with
       | none => t.pc = 0x1f5c
       | some (_, d) => t.pc = 0x127c ∧ DigestWords t d ∧ hmsgAccept d = true) ∧
      ∀ a : Word, a.toNat < 0x2000 ∨ (0x2040 ≤ a.toNat ∧ a.toNat < 0x2220) ∨ 0x2240 ≤ a.toNat →
        t.getMem a = s.getMem a := by
  intro out
  induction fuel generalizing i off s with
  | zero => omega
  | succ fuel ih =>
    let q := reqHMsg (base + off) rand msg
    let d := answer i q
    let call := messageRequest.res.toState s
    have req : Steps image s 20 20 call :=
      path_steps messageRequest trivial (hashBases_entry s _ hpc hx31 hx3)
    have packet : hashInput call = q := by
      rw [hashInput_block1 call rfl rfl]
      change qBlock1 ((s.getReg .x24 <<< (8 : Nat)) ||| 3#64) 0#64 (s.getMem 0x80) (s.getMem 0x88)
        (s.getMem 0x30) (s.getMem 0x38) (s.getMem 0x40) (s.getMem 0x48) = _
      have hm0 := hmsg 0; change s.getMem 0x30 = _ at hm0
      have hm1 := hmsg 1; change s.getMem 0x38 = _ at hm1
      have hm2 := hmsg 2; change s.getMem 0x40 = _ at hm2
      have hm3 := hmsg 3; change s.getMem 0x48 = _ at hm3
      rw [hx24, hmsgHeader (base + off) (by omega), show s.getMem 0x80 = rand.1 from congrArg Prod.fst hrand,
        show s.getMem 0x88 = rand.2 from congrArg Prod.snd hrand, hm0, hm1, hm2, hm3]
      rfl
    have hashCall : Trace image answer i call 1 130 1 1 (writeHash call d) :=
      Trace.oneHash (path_ecall messageRequest trivial rfl) rfl
        (hashArguments_digest call rfl rfl rfl) packet (by change 0 < 6; decide)
    have c22 : call.getReg .x22 = s.getReg .x22 := rfl
    have c24 : call.getReg .x24 = s.getReg .x24 := rfl
    have c25 : call.getReg .x25 = s.getReg .x25 := rfl
    have c26 : call.getReg .x26 = s.getReg .x26 := rfl
    have c27 : call.getReg .x27 = s.getReg .x27 := rfl
    obtain ⟨kc, mid, kcB, chk, mpc, mmem, mx31, mx3, mx22, mx24, mx25, mx26, mx27, mwords⟩ :=
      hmsg_checks call d rfl rfl rfl (c26.trans hx26) (c27.trans hx27) (c22.trans hx22)
    have frameStep (a : Word) (ha : a.toNat < 0x2000 ∨ (0x2040 ≤ a.toNat ∧ a.toNat < 0x2220) ∨ 0x2240 ≤ a.toNat) :
        mid.getMem a = s.getMem a := by
      have ha' : a.toNat < 0x2220 ∨ 0x2220 + 24 < a.toNat := by
        rcases ha with h | ⟨_, h⟩ | h
        · exact Or.inl (lt_trans h (by decide))
        · exact Or.inl h
        · exact Or.inr (by omega)
      rw [mmem a, writeHash_frame_outside call d a 0x2220 rfl (by decide) ha']
      exact result_frame_outside_constants messageRequest.res s 0x2000 0x2040 a
        (by rcases ha with h | ⟨h, _⟩ | h <;> [left; right; right] <;> omega) (by decide)
    have stepTrace := Trace.ordinary req (hashCall.trans (.ofSteps chk))
    by_cases acc : hmsgAccept d = true
    · have outEq : out = ⟨some (base + off, d), 1⟩ := by
        dsimp only [out]; rw [hmsgSearchOn, if_pos acc]
      rw [outEq]
      refine ⟨_, _, mid, by dsimp only; omega, by dsimp only; omega, stepTrace,
        mx31.trans rfl, mx3.trans rfl, ⟨mpc.trans (if_pos acc), mwords acc, acc⟩, frameStep⟩
    · have accF : hmsgAccept d = false := Bool.eq_false_iff.mpr acc
      let rest := hmsgSearchOn answer (i + 1) base rand msg fuel (off + 1)
      have outEq : out = ⟨rest.found, 1 + rest.calls⟩ := by
        dsimp only [out]; rw [hmsgSearchOn, if_neg acc]
      let r1 := hmsgRetryBlock.res.toState mid
      have pRetry : Steps image mid 2 2 r1 := block_steps hmsgRetryBlock
        (codeAt_drop image 0x1270 156 rfl (by decide)) trivial (init_entry mid (mpc.trans (if_neg acc)))
      have r1_24 : r1.getReg .x24 = BitVec.ofNat 64 (base + (off + 1)) := by
        change mid.getReg .x24 + 1#64 = _
        rw [mx24, c24, hx24, ofNat64_add]
        rw [Nat.add_assoc]
      have r1_pc : r1.pc = if base + off + 1 < base + 8 then 0x11d8 else 0x1278 := by
        change (if BitVec.ult (r1.getReg .x24) (mid.getReg .x25) then (0x11d8 : Word) else 0x1278) = _
        rw [r1_24, mx25, c25, hx25, wordUlt (by omega) (by omega)]
        by_cases hlt : base + off + 1 < base + 8
        · rw [if_pos (by simp [show base + (off + 1) < base + 8 by omega]), if_pos hlt]
        · rw [if_neg (by simp [show ¬ (base + (off + 1) < base + 8) by omega]), if_neg hlt]
      cases fuel with
      | zero =>
        have hoff7 : off = 7 := by omega
        have r1_end : r1.pc = 0x1278 := r1_pc.trans (if_neg (by omega))
        let fin := hmsgRejectJump.res.toState r1
        have pRej : Steps image r1 1 1 fin := path_steps hmsgRejectJump trivial (init_entry r1 r1_end)
        have restNone : rest = ⟨none, 0⟩ := rfl
        rw [outEq, restNone]
        refine ⟨_, _, fin, by dsimp only; omega, by dsimp only; omega, stepTrace.trans (.ofSteps (pRetry.trans pRej)),
          mx31.trans rfl, mx3.trans rfl, rfl, fun a ha => frameStep a ha⟩
      | succ fuel' =>
        have hlt : base + off + 1 < base + 8 := by omega
        have r1_loop : r1.pc = 0x11d8 := r1_pc.trans (if_pos hlt)
        have r1_rand : nodeAt r1 0x80 = rand := by
          change nodeAt mid 0x80 = rand
          exact Prod.ext ((frameStep 0x80 (Or.inl (by decide))).trans (congrArg Prod.fst hrand))
            ((frameStep 0x88 (Or.inl (by decide))).trans (congrArg Prod.snd hrand))
        have r1_msg : ∀ j : Fin 4, r1.getMem (BitVec.ofNat 64 (0x30 + 8 * j.val)) = msg.extractLsb' (64 * j.val) 64 := by
          intro j
          have hj := j.isLt
          exact (frameStep _ (Or.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))).trans (hmsg j)
        obtain ⟨kr, cr, t, krB, crB, restTrace, tx31, tx3, tfound, tframe⟩ :=
          ih (i + 1) (off + 1) (by omega) r1 r1_loop (mx31.trans rfl) (mx3.trans rfl)
            r1_24 (mx25.trans (c25.trans hx25)) (mx26.trans (c26.trans hx26))
            (mx27.trans (c27.trans hx27)) (mx22.trans (c22.trans hx22)) r1_rand r1_msg (Nat.zero_lt_succ _)
        rw [outEq]
        refine ⟨_, _, t, by dsimp only [rest]; omega, by dsimp only [rest]; omega,
          (stepTrace.trans (.ofSteps pRetry)).trans restTrace,
          tx31, tx3, tfound, fun a ha => (tframe a ha).trans (frameStep a ha)⟩

/-! ### Phase 3: `decodeHMsg` + `bgsVerifyInit` (`0x12d4 .. 0x13d0`) -/

shrincs_block unpackDigest := pathRun {} image 0x1378 71 0x127c (pin SymState.init .x3 0x2200)

structure DigestDecoded (s : MachineState) (digest : BitVec 256) : Prop where
  pc : s.pc = 0x1378
  tree : s.getReg .x8 = BitVec.ofNat 64 (decodeHMsg digest).treeIdx.val
  owner : s.getReg .x9 = BitVec.ofNat 64 (decodeHMsg digest).uIdx.val
  childLo : s.getReg .x18 = 0
  childHi : s.getReg .x19 = 0
  childTop : s.getMem 0x24d0 = 0
  roundReg : s.getReg .x20 = 7
  leaf : ∀ i : Fin 8, s.getMem (BitVec.ofNat 64 (0x2260 + 8 * i.val)) =
    BitVec.ofNat 64 ((decodeHMsg digest).leafAt i)
  codeword : ∀ i : Fin 8, s.getMem (BitVec.ofNat 64 (0x22a0 + 8 * i.val)) =
    BitVec.ofNat 64 (codewordAt (decodeHMsg digest) i)

private theorem naturalWord (w : Word) : w = BitVec.ofNat 64 w.toNat := by
  apply BitVec.eq_of_toNat_eq
  exact (Nat.mod_eq_of_lt w.isLt).symm

private theorem divN6 (w : Word) : (rv64_divu w 7640).toNat = w.toNat / BGS_N6 :=
  wordDiv_toNat w BGS_N6 (by decide) (by decide)

private theorem remN6 (w : Word) : (rv64_remu w 7640).toNat = w.toNat % BGS_N6 :=
  wordRem_toNat w BGS_N6 (by decide) (by decide)

private theorem digestTree (s : MachineState) (d : BitVec 256) (words : DigestWords s d)
    (accept : hmsgAccept d = true) :
    (unpackDigest.res.toState s).getReg .x8 = BitVec.ofNat 64 (decodeHMsg d).treeIdx.val := by
  let w0 := d.extractLsb' 0 64
  let w1 := d.extractLsb' 64 64
  let idx0 := w1.toNat % 512
  let idx1 := (w0.toNat / 2 ^ 50) % 1024
  let idx2 := (w0.toNat / 2 ^ 41) % 512
  let idx3 := (w0.toNat / 2 ^ 32) % 512
  have h0 : idx0 < 512 := Nat.mod_lt _ (by decide)
  have h1 : idx1 < 1024 := Nat.mod_lt _ (by decide)
  have h2 : idx2 < 512 := Nat.mod_lt _ (by decide)
  have h3 : idx3 < 384 := ((hmsgAccept_iff _).mp accept).1.1.2
  have v0 : s.getReg .x6 &&& 511 = BitVec.ofNat 64 idx0 := by
    rw [words.word1, naturalWord (w1 &&& 511)]
    congr 1
    change (w1 &&& BitVec.ofNat 64 (2 ^ 9 - 1)).toNat = w1.toNat % 2 ^ 9
    simpa only [BitVec.ushiftRight_zero, pow_zero, Nat.div_one] using extractMasked w1 0 9 (by decide)
  have v1 : (s.getReg .x5 >>> (50 : Nat)) &&& 1023 = BitVec.ofNat 64 idx1 := by
    rw [words.word0, naturalWord ((w0 >>> (50 : Nat)) &&& 1023)]
    congr 1
    exact extractMasked w0 50 10 (by decide)
  have v2 : (s.getReg .x5 >>> (41 : Nat)) &&& 511 = BitVec.ofNat 64 idx2 := by
    rw [words.word0, naturalWord ((w0 >>> (41 : Nat)) &&& 511)]
    congr 1
    exact extractMasked w0 41 9 (by decide)
  have v3 : s.getReg .x12 = BitVec.ofNat 64 idx3 := (naturalWord _).trans (congrArg (BitVec.ofNat 64) words.idx3)
  change (s.getReg .x6 &&& 511) ||| (((s.getReg .x5 >>> (50 : Nat)) &&& 1023) <<< (9 : Nat)) |||
    (((s.getReg .x5 >>> (41 : Nat)) &&& 511) <<< (19 : Nat)) ||| (s.getReg .x12 <<< (28 : Nat)) = _
  rw [v0, v1, v2, v3, word_or_shift _ _ _ h0 (lt_trans (show idx0 + idx1 * 2 ^ 9 < 2 ^ 19 by omega) (by decide)),
    word_or_shift _ _ _ (by omega) (lt_trans (show idx0 + idx1 * 2 ^ 9 + idx2 * 2 ^ 19 < 2 ^ 28 by omega) (by decide)),
    word_or_shift _ _ _ (by omega)
      (lt_trans (show idx0 + idx1 * 2 ^ 9 + idx2 * 2 ^ 19 + idx3 * 2 ^ 28 < 2 ^ 37 by omega) (by decide))]
  change BitVec.ofNat 64 _ = BitVec.ofNat 64 (idx0 + 2 ^ 9 * idx1 + 2 ^ 19 * idx2 + 2 ^ 28 * (if idx3 < 384 then idx3 else 0))
  rw [if_pos h3, Nat.mul_comm (2 ^ 9), Nat.mul_comm (2 ^ 19), Nat.mul_comm (2 ^ 28)]

theorem hmsg_decode (s : MachineState) (digest : BitVec 256) (pc : s.pc = 0x127c)
    (words : DigestWords s digest) (accept : hmsgAccept digest = true) (gp : s.getReg .x3 = 0x2200) :
    let t := unpackDigest.res.toState s
    Steps image s 63 102 t ∧ DigestDecoded t digest ∧
      t.getReg .x31 = s.getReg .x31 ∧ t.getReg .x3 = s.getReg .x3 ∧
      ∀ a : Word, a.toNat < 0x2260 ∨ (0x22e0 ≤ a.toNat ∧ a ≠ 0x24d0) → t.getMem a = s.getMem a := by
  intro t
  refine ⟨path_steps unpackDigest trivial (pin_entry (init_entry s pc) gp),
    ⟨rfl, digestTree s digest words accept, ?_, rfl, rfl, rfl, rfl, ?_, ?_⟩, rfl, gp.symm, ?_⟩
  · change s.getReg .x5 >>> (60 : Nat) = _
    rw [words.word0]
    apply BitVec.eq_of_toNat_eq
    have hb : (digest.extractLsb' 0 64).toNat / 2 ^ 60 < 16 := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]
      exact (digest.extractLsb' 0 64).isLt
    change ((digest.extractLsb' 0 64) >>> (60 : Nat)).toNat =
      (BitVec.ofNat 64 (((digest.extractLsb' 0 64).toNat / 2 ^ 60) % 16)).toNat
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hb,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans hb (by decide))]
  · intro j
    fin_cases j
    · change ((s.getReg .x6 >>> (9 : Nat)) &&& BitVec.ofNat 64 (2 ^ 6 - 1)) = _
      apply BitVec.eq_of_toNat_eq
      rw [extractMasked _ 9 6 (by decide), words.word1]
      change _ = (_ % 64) % 2 ^ 64
      rw [Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide : 0 < 64)) (by decide : 64 < 2 ^ 64))]
      rfl
    · change (((s.getReg .x6 >>> (9 : Nat)) >>> (6 : Nat)) &&& BitVec.ofNat 64 (2 ^ 6 - 1)) = _
      apply BitVec.eq_of_toNat_eq
      rw [extractMasked _ 6 6 (by decide), words.word1]
      simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
      change _ = (_ % 64) % 2 ^ 64
      rw [Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide : 0 < 64)) (by decide : 64 < 2 ^ 64))]
      rfl
    · change ((((s.getReg .x6 >>> (9 : Nat)) >>> (6 : Nat)) >>> (6 : Nat)) &&& BitVec.ofNat 64 (2 ^ 6 - 1)) = _
      apply BitVec.eq_of_toNat_eq
      rw [extractMasked _ 6 6 (by decide), words.word1]
      simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
      change _ = (_ % 64) % 2 ^ 64
      rw [Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide : 0 < 64)) (by decide : 64 < 2 ^ 64))]
      rfl
    · change (((((s.getReg .x6 >>> (9 : Nat)) >>> (6 : Nat)) >>> (6 : Nat)) >>> (6 : Nat)) &&& BitVec.ofNat 64 (2 ^ 6 - 1)) = _
      apply BitVec.eq_of_toNat_eq
      rw [extractMasked _ 6 6 (by decide), words.word1]
      simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
      change _ = (_ % 64) % 2 ^ 64
      rw [Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide : 0 < 64)) (by decide : 64 < 2 ^ 64))]
      rfl
    · change ((((((s.getReg .x6 >>> (9 : Nat)) >>> (6 : Nat)) >>> (6 : Nat)) >>> (6 : Nat)) >>> (6 : Nat)) &&& BitVec.ofNat 64 (2 ^ 6 - 1)) = _
      apply BitVec.eq_of_toNat_eq
      rw [extractMasked _ 6 6 (by decide), words.word1]
      simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
      change _ = (_ % 64) % 2 ^ 64
      rw [Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide : 0 < 64)) (by decide : 64 < 2 ^ 64))]
      rfl
    · change (((((((s.getReg .x6 >>> (9 : Nat)) >>> (6 : Nat)) >>> (6 : Nat)) >>> (6 : Nat)) >>> (6 : Nat)) >>> (6 : Nat)) &&& BitVec.ofNat 64 (2 ^ 6 - 1)) = _
      apply BitVec.eq_of_toNat_eq
      rw [extractMasked _ 6 6 (by decide), words.word1]
      simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
      change _ = (_ % 64) % 2 ^ 64
      rw [Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide : 0 < 64)) (by decide : 64 < 2 ^ 64))]
      rfl
    · change ((((((((s.getReg .x6 >>> (9 : Nat)) >>> (6 : Nat)) >>> (6 : Nat)) >>> (6 : Nat)) >>> (6 : Nat)) >>> (6 : Nat)) >>> (6 : Nat)) &&& BitVec.ofNat 64 (2 ^ 6 - 1)) = _
      apply BitVec.eq_of_toNat_eq
      rw [extractMasked _ 6 6 (by decide), words.word1]
      simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
      change _ = (_ % 64) % 2 ^ 64
      rw [Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide : 0 < 64)) (by decide : 64 < 2 ^ 64))]
      rfl
    · change (((((((((s.getReg .x6 >>> (9 : Nat)) >>> (6 : Nat)) >>> (6 : Nat)) >>> (6 : Nat)) >>> (6 : Nat)) >>> (6 : Nat)) >>> (6 : Nat)) >>> (6 : Nat)) &&& BitVec.ofNat 64 (2 ^ 5 - 1)) = _
      apply BitVec.eq_of_toNat_eq
      rw [extractMasked _ 6 5 (by decide), words.word1]
      simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
      change _ = (_ % 32) % 2 ^ 64
      rw [Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide : 0 < 32)) (by decide : 32 < 2 ^ 64))]
      rfl
  · intro j
    fin_cases j
    · change rv64_remu (s.getReg .x28) 7640 = _
      apply BitVec.eq_of_toNat_eq
      rw [remN6, words.word2]
      let x := (digest.extractLsb' 128 64).toNat % 2 ^ 52
      change x % BGS_N6 = (x / 1 % BGS_N6) % 2 ^ 64
      rw [Nat.div_one, Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide : 0 < BGS_N6)) (by decide : BGS_N6 < 2 ^ 64))]
    · change rv64_remu (rv64_divu (s.getReg .x28) 7640) 7640 = _
      apply BitVec.eq_of_toNat_eq
      rw [remN6, divN6, words.word2]
      try rw [Nat.div_div_eq_div_mul]
      try rw [Nat.div_div_eq_div_mul]
      change _ = (_ % BGS_N6) % 2 ^ 64
      rw [Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide : 0 < BGS_N6)) (by decide : BGS_N6 < 2 ^ 64))]
      rfl
    · change rv64_remu (rv64_divu (rv64_divu (s.getReg .x28) 7640) 7640) 7640 = _
      apply BitVec.eq_of_toNat_eq
      rw [remN6, divN6, divN6, words.word2]
      try rw [Nat.div_div_eq_div_mul]
      try rw [Nat.div_div_eq_div_mul]
      change _ = (_ % BGS_N6) % 2 ^ 64
      rw [Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide : 0 < BGS_N6)) (by decide : BGS_N6 < 2 ^ 64))]
      rfl
    · change rv64_remu (rv64_divu (rv64_divu (rv64_divu (s.getReg .x28) 7640) 7640) 7640) 7640 = _
      apply BitVec.eq_of_toNat_eq
      rw [remN6, divN6, divN6, divN6, words.word2]
      try rw [Nat.div_div_eq_div_mul]
      try rw [Nat.div_div_eq_div_mul]
      change _ = (_ % BGS_N6) % 2 ^ 64
      rw [Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide : 0 < BGS_N6)) (by decide : BGS_N6 < 2 ^ 64))]
      rfl
    · change rv64_remu (s.getReg .x29) 7640 = _
      apply BitVec.eq_of_toNat_eq
      rw [remN6, words.word3]
      let x := (digest.extractLsb' 192 64).toNat % 2 ^ 51
      change x % BGS_N6 = (x / 1 % BGS_N6) % 2 ^ 64
      rw [Nat.div_one, Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide : 0 < BGS_N6)) (by decide : BGS_N6 < 2 ^ 64))]
    · change rv64_remu (rv64_divu (s.getReg .x29) 7640) 7640 = _
      apply BitVec.eq_of_toNat_eq
      rw [remN6, divN6, words.word3]
      try rw [Nat.div_div_eq_div_mul]
      try rw [Nat.div_div_eq_div_mul]
      change _ = (_ % BGS_N6) % 2 ^ 64
      rw [Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide : 0 < BGS_N6)) (by decide : BGS_N6 < 2 ^ 64))]
      rfl
    · change rv64_remu (rv64_divu (rv64_divu (s.getReg .x29) 7640) 7640) 7640 = _
      apply BitVec.eq_of_toNat_eq
      rw [remN6, divN6, divN6, words.word3]
      try rw [Nat.div_div_eq_div_mul]
      try rw [Nat.div_div_eq_div_mul]
      change _ = (_ % BGS_N6) % 2 ^ 64
      rw [Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide : 0 < BGS_N6)) (by decide : BGS_N6 < 2 ^ 64))]
      rfl
    · change (rv64_divu (rv64_divu (rv64_divu (s.getReg .x29) 7640) 7640) 7640) = _
      apply BitVec.eq_of_toNat_eq
      rw [divN6, divN6, divN6, words.word3, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
      have rem := ((hmsgAccept_iff _).mp accept).2
      have small : (digest.extractLsb' 192 64).toNat % 2 ^ 51 / (BGS_N6 ^ 3) < BGS_N5 :=
        (Nat.div_lt_iff_lt_mul (by decide)).mpr (by rw [Nat.mul_comm BGS_N5]; exact rem)
      change (digest.extractLsb' 192 64).toNat % 2 ^ 51 / (BGS_N6 ^ 3) =
        (((digest.extractLsb' 192 64).toNat % 2 ^ 51 / (BGS_N6 ^ 3)) % BGS_N5) % 2 ^ 64
      rw [Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt (lt_trans small (by decide))]
  · intro a ha
    rcases ha with h | ⟨h, ne⟩
    · exact result_frame_outside_constants unpackDigest.res s 0x2260 0x24d8 a (Or.inl h) (by decide)
    · apply Result.toState_getMem_frame
      intro p hp he
      have writes : unpackDigest.res.st.mem.all (fun p =>
          p.1.base.isNone && (decide (p.1.off.toNat < 0x22e0) || (p.1.off == (0x24d0 : Word)))) = true := by decide
      obtain ⟨base, loc⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp writes p hp)
      have hn : p.1.base = none := by simpa using base
      have ea : a = p.1.off := by simpa only [Addr.eval, hn] using he
      rcases Bool.or_eq_true_iff.mp loc with bound | top
      · have hb := of_decide_eq_true bound
        rw [← ea] at hb
        omega
      · exact ne (ea.trans (beq_iff_eq.mp top))

/-! ### Full V4-2935 Input Front-End Theorem (`0x1000 .. 0x13d0` or `0x20b0`) -/

private theorem hmsgSearchOn_calls_le (answer : Tape) (i base : Nat) (rand : Node) (msg : Message) :
    ∀ fuel off, (hmsgSearchOn answer i base rand msg fuel off).calls ≤ fuel
  | 0, _ => by simp [hmsgSearchOn]
  | fuel + 1, off => by
    dsimp only [hmsgSearchOn]
    split
    · dsimp only; omega
    · have ih := hmsgSearchOn_calls_le answer (i + 1) base rand msg fuel (off + 1)
      dsimp only; omega

theorem verify_input_run (answer : Tape) (msg : Message) (pk : PublicKey) (sig : Bytes 2935) :
    let dSig := decodeSig sig
    let search := hmsgSearchOn answer 0 (8 * dSig.ctrFts.toNat) dSig.rand msg 8 0
    let calls := if dSig.validTrits then search.calls else 0
    ∃ k c t, k ≤ 3550 ∧ c ≤ 5500 ∧ Trace image answer 0 (loaded msg pk sig) k c calls calls t ∧
      (if dSig.validTrits then
        match search.found with
        | none => t.pc = 0x1f5c
        | some (_, digest) =>
          t.pc = 0x1378 ∧ DigestDecoded t digest ∧ hmsgAccept digest = true ∧
          t.getReg .x31 = 0x2000 ∧ t.getReg .x3 = 0x2200 ∧
          (∀ l : Fin 4, t.getMem (BitVec.ofNat 64 (0x23e0 + 8 * l.val)) =
            BitVec.ofNat 64 (dSig.ht l).ctr.toNat) ∧
          (∀ j : Fin 140, t.getMem (BitVec.ofNat 64 (0x2500 + 8 * j.val)) =
            topBit64 (sigTritAt sig j.val)) ∧
          (∀ a : Word, a.toNat < 0x2000 → t.getMem a = (loaded msg pk sig).getMem a)
       else t.pc = 0x1f5c) := by
  intro dSig search calls
  let s := loaded msg pk sig
  let s1 := setupBlock.res.toState s
  obtain ⟨pSetup, pc1, x31_1, x3_1, x28_1, m2420, m2400, mht, fSetup⟩ := setup_run msg pk sig
  have hsig1 : ∀ k : Fin 182, s1.getMem (BitVec.ofNat 64 (0x80 + 16 * k.val + 8)) =
      sig.extractLsb' (8 * (16 * k.val + 8)) 64 := by
    intro k
    have hk := k.isLt
    have hlt : (BitVec.ofNat 64 (0x80 + 16 * k.val + 8)).toNat < 0x23e0 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    rw [fSetup _ (Or.inl hlt)]
    exact signature_word msg pk sig (16 * k.val + 8) (by omega) (by omega)
  obtain ⟨kcarr, s2, hkcarr, pCarr, pc2, x31_2, x3_2, m2408, m2410, m2418, fCarr⟩ :=
    carrier_run sig s1 pc1 x31_1 x3_1 x28_1 (loaded_zero msg pk sig .x11 (Or.inl rfl))
      (loaded_zero msg pk sig .x12 (Or.inr (Or.inl rfl))) (loaded_zero msg pk sig .x15 (Or.inr (Or.inr rfl))) hsig1
  have m2420_2 : s2.getMem 0x2420 = (decodeTw3 sig).zeroExtend 64 :=
    (fCarr 0x2420 (by decide) (by decide) (by decide)).trans m2420
  obtain ⟨kcan, ccan, s3, hkcan, hccan, pCan, pc3, x31_3, x3_3, fCan⟩ :=
    canon_check_run sig s2 pc2 x31_2 x3_2 m2408 m2410 m2418 m2420_2
  by_cases hvalid : dSig.validTrits = true
  · have hcalls : calls = search.calls := if_pos hvalid
    rw [hcalls]
    change ∃ k c t, k ≤ 3550 ∧ c ≤ 5500 ∧ Trace image answer 0 (loaded msg pk sig) k c search.calls search.calls t ∧ _
    simp only [hvalid, ↓reduceIte]
    have pc3' : s3.pc = 0x1150 := pc3.trans (if_pos hvalid)
    obtain ⟨kt, ct, s4, hkt, hct, pTrit, pc4, x31_4, x3_4, mtrits, fTrit⟩ :=
      trit_unpack_run sig s3 pc3' x31_3 x3_3
        ((fCan _).trans m2408) ((fCan _).trans m2410) ((fCan _).trans m2418) ((fCan _).trans m2420_2)
    let s5 := hmsgInitBlock.res.toState s4
    have hinitObl : hmsgInitBlock.res.obligs s4 := by
      simp only [hmsgInitBlock.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]
    have pHInit : Steps image s4 12 21 s5 := path_steps hmsgInitBlock hinitObl (pin_entry (init_entry s4 pc4) x3_4)
    have fLow (a : Word) (ha : a.toNat < 0x23e0) : s5.getMem a = s.getMem a := by
      change s4.getMem a = s.getMem a
      rw [fTrit a (Or.inl (by omega)), fCan a,
        fCarr a (by intro h; rw [h] at ha; revert ha; decide)
          (by intro h; rw [h] at ha; revert ha; decide)
          (by intro h; rw [h] at ha; revert ha; decide),
        fSetup a (Or.inl ha)]
    have fMid (a : Word) (ha : 0x23e0 ≤ a.toNat ∧ a.toNat < 0x2408) : s5.getMem a = s1.getMem a := by
      change s4.getMem a = s1.getMem a
      rw [fTrit a (Or.inl (by omega)), fCan a,
        fCarr a (by intro h; rw [h] at ha; revert ha; decide)
          (by intro h; rw [h] at ha; revert ha; decide)
          (by intro h; rw [h] at ha; revert ha; decide)]
    have m2400_4 : s4.getMem 0x2400 = BitVec.ofNat 64 dSig.ctrFts.toNat := by
      rw [fTrit 0x2400 (Or.inl (by decide)), fCan 0x2400,
        fCarr 0x2400 (by decide) (by decide) (by decide)]
      exact m2400
    have s5_24 : s5.getReg .x24 = BitVec.ofNat 64 (8 * dSig.ctrFts.toNat + 0) := by
      change s4.getMem 0x2400 <<< (3 : Nat) = _
      rw [m2400_4, wordShl, show (2 : Nat) ^ 3 = 8 by decide, Nat.mul_comm, Nat.add_zero]
    have s5_25 : s5.getReg .x25 = BitVec.ofNat 64 (8 * dSig.ctrFts.toNat + 8) := by
      change (s4.getMem 0x2400 <<< (3 : Nat)) + 8#64 = _
      rw [m2400_4, wordShl, show (2 : Nat) ^ 3 = 8 by decide, ofNat64_add, Nat.mul_comm]
    have s5_rand : nodeAt s5 0x80 = dSig.rand := by
      refine Prod.ext ((fLow 0x80 (by decide)).trans ?_) ((fLow 0x88 (by decide)).trans ?_)
      · exact signature_word msg pk sig 0 (by decide) (by decide)
      · exact signature_word msg pk sig 8 (by decide) (by decide)
    have s5_msg : ∀ j : Fin 4, s5.getMem (BitVec.ofNat 64 (0x30 + 8 * j.val)) = msg.extractLsb' (64 * j.val) 64 := by
      intro j
      have hj := j.isLt
      exact (fLow _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)).trans (message_word msg pk sig j)
    have hbase : 8 * dSig.ctrFts.toNat < 2 ^ 25 - 7 := by
      have hc := dSig.ctrFts.isLt
      change dSig.ctrFts.toNat < 2 ^ 22 at hc
      omega
    obtain ⟨ks, cs, s6, hks, hcs, pSearch, x31_6, x3_6, hfound, fSearch⟩ :=
      hmsg_search_loop answer 0 (8 * dSig.ctrFts.toNat) hbase dSig.rand msg 8 0 rfl
        s5 rfl x31_4 rfl s5_24 s5_25 rfl rfl rfl s5_rand s5_msg (by decide)
    have hc8 : (hmsgSearchOn answer 0 (8 * dSig.ctrFts.toNat) dSig.rand msg 8 0).calls ≤ 8 :=
      hmsgSearchOn_calls_le answer 0 (8 * dSig.ctrFts.toNat) dSig.rand msg 8 0
    have preSteps := (((pSetup.trans pCarr).trans pCan).trans pTrit).trans pHInit
    cases hf : search.found with
    | none =>
      have hf' : (hmsgSearchOn answer 0 (8 * dSig.ctrFts.toNat) dSig.rand msg 8 0).found = none := hf
      have pc6 : s6.pc = 0x1f5c := by
        rw [hf'] at hfound
        exact hfound
      exact ⟨_, _, s6, by dsimp only [search] at *; omega, by dsimp only [search] at *; omega,
        Trace.ordinary preSteps pSearch, pc6⟩
    | some pair =>
      rcases pair with ⟨ctr, digest⟩
      have hf' : (hmsgSearchOn answer 0 (8 * dSig.ctrFts.toNat) dSig.rand msg 8 0).found = some (ctr, digest) := hf
      have hres : s6.pc = 0x127c ∧ DigestWords s6 digest ∧ hmsgAccept digest = true := by
        rw [hf'] at hfound
        exact hfound
      obtain ⟨pc6, words6, acc6⟩ := hres
      let t := unpackDigest.res.toState s6
      obtain ⟨pDec, decT, x31_t, x3_t, fDec⟩ := hmsg_decode s6 digest pc6 words6 acc6 x3_6
      have fAll (a : Word) (ha : a.toNat < 0x2000 ∨ (0x23e0 ≤ a.toNat ∧ a.toNat < 0x2408) ∨
          (0x2500 ≤ a.toNat ∧ a.toNat < 0x2960)) : t.getMem a = s5.getMem a := by
        have h1 : a.toNat < 0x2260 ∨ (0x22e0 ≤ a.toNat ∧ a ≠ 0x24d0) := by
          rcases ha with h | ⟨h, hlt⟩ | ⟨h, _⟩
          · exact Or.inl (by omega)
          · exact Or.inr ⟨by omega, by intro he; rw [he] at hlt; revert hlt; decide⟩
          · exact Or.inr ⟨by omega, by intro he; rw [he] at h; revert h; decide⟩
        have h2 : a.toNat < 0x2000 ∨ (0x2040 ≤ a.toNat ∧ a.toNat < 0x2220) ∨ 0x2240 ≤ a.toNat := by
          rcases ha with h | ⟨h, _⟩ | ⟨h, _⟩
          · exact Or.inl h
          · exact Or.inr (Or.inr (by omega))
          · exact Or.inr (Or.inr (by omega))
        exact (fDec a h1).trans (fSearch a h2)
      refine ⟨_, _, t, by dsimp only [search] at *; omega, by dsimp only [search] at *; omega,
        Trace.ordinary preSteps (pSearch.trans (.ofSteps pDec)),
        decT.pc, decT, acc6, x31_t.trans x31_6, x3_t.trans x3_6, ?_, ?_, ?_⟩
      · intro l
        have hl := l.isLt
        have ha : (BitVec.ofNat 64 (0x23e0 + 8 * l.val)).toNat = 0x23e0 + 8 * l.val :=
          Nat.mod_eq_of_lt (by omega)
        rw [fAll _ (Or.inr (Or.inl (by rw [ha]; omega))), fMid _ (by rw [ha]; omega)]
        exact mht l
      · intro j
        have hj := j.isLt
        have ha : (BitVec.ofNat 64 (0x2500 + 8 * j.val)).toNat = 0x2500 + 8 * j.val :=
          Nat.mod_eq_of_lt (by omega)
        rw [fAll _ (Or.inr (Or.inr (by rw [ha]; omega)))]
        exact mtrits j
      · intro a ha
        exact (fAll a (Or.inl ha)).trans (fLow a (by omega))
  · have hcalls : calls = 0 := if_neg hvalid
    rw [hcalls]
    change ∃ k c t, k ≤ 3550 ∧ c ≤ 5500 ∧ Trace image answer 0 (loaded msg pk sig) k c 0 0 t ∧ _
    simp only [hvalid, Bool.false_eq_true, ↓reduceIte]
    have pc3' : s3.pc = 0x1f5c := pc3.trans (if_neg hvalid)
    exact ⟨_, _, s3, by omega, by omega, Trace.ofSteps ((pSetup.trans pCarr).trans pCan), pc3'⟩

end ShrincsGolfCandidate.V3.VerifyInput

