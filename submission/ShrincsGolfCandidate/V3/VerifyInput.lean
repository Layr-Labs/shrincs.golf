import ShrincsGolfCandidate.V3.VerifyUnrank
import ShrincsGolfCandidate.V3.Spec
import ShrincsGolfCandidate.V3.VerifyWire
import ShrincsGolfCandidate.V3.RetryTrace
import ShrincsGolfCandidate.V3.RetryMachine
import ShrincsGolfCandidate.V3.WireFields
import ShrincsGolfCandidate.V3.Selective2940Loader

namespace ShrincsGolfCandidate.V3.VerifyInput

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Rv RvCommon Requests Spec BgsCode VerifyUnrank CounterWire

set_option maxRecDepth 24000
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

private abbrev image := Images.verifyImage

abbrev loaded (msg : Message) (pk : PublicKey) (sig : Bytes 2935) : MachineState :=
  initialState Images.expandedSubmission .verify (msg, pk, sig)

private def withMessage (msg : Message) : MachineState :=
  initialMachine.writeBytesAsWords 0x30 (bytes msg)

private def withPublicKey (msg : Message) (pk : PublicKey) : MachineState :=
  (withMessage msg).writeBytesAsWords 0x20 (bytes pk)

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
  have hsig : 0x80 + 8 * (bytes sig).length < 2 ^ 64 := by rw [bytes_length]; decide
  have hpk : 0x20 + 8 * (bytes pk).length < 2 ^ 64 := by rw [bytes_length]; decide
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
  have hsig : 0x80 + 8 * (bytes sig).length < 2 ^ 64 := by rw [bytes_length]; decide
  rw [loaded_memory]
  refine (written_frame _ _ 0x80 (0x20 + 8 * i.val) hsig (by omega) (Or.inl (by omega))).trans ?_
  rw [show 64 * i.val = 8 * (8 * i.val) by omega]
  exact written_value 16 pk 0x20 (8 * i.val) (withMessage msg) (by decide) (by omega) (by omega)

private theorem not_decide_branch (p : Prop) [Decidable p] (yes no : Word) :
    (if !decide p then no else yes) = (if p then yes else no) := by
  by_cases h : p <;> simp [h]

shrincs_block reject := pathRun {} image 0 3 0x1edc SymState.init

theorem halt_reject (s : MachineState) (pc : s.pc = 0x1edc) :
    let t := reject.res.toState s
    Steps image s 2 2 t ∧ fetch image t = some (.base .ECALL) ∧ t.getReg .x5 = 1 ∧ t.getReg .x10 = 1 :=
  ⟨path_steps reject trivial (init_entry s pc), path_ecall reject trivial rfl, rfl, rfl⟩

/-- A field of a 64-bit word, zero-extended back to one word. -/
def sliceWord (w : Word) (start width : Nat) : Word := (w.extractLsb' start width).zeroExtend 64

theorem sliceWord_ofNat (w : Word) (k n : Nat) :
    sliceWord w k n = BitVec.ofNat 64 (w.extractLsb' k n).toNat :=
  (BitVec.ofNat_toNat 64 _).symm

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

private theorem lowBits (w : Word) (k : Nat) (hk : k ≤ 64) :
    ((w <<< k) >>> k).toNat = w.toNat % 2 ^ (64 - k) := by
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
    show 2 ^ 64 = 2 ^ k * 2 ^ (64 - k) by rw [← pow_add]; congr 1; omega,
    Nat.mod_mul_right_div_self]
  simp

private theorem andSlice (w : Word) (n : Nat) (hn : n ≤ 64) :
    w &&& BitVec.ofNat 64 (2 ^ n - 1) = sliceWord w 0 n := by
  simpa only [BitVec.ushiftRight_zero] using sliceWord_mask w 0 n hn

private theorem extractMasked (w : Word) (k n : Nat) (hn : n ≤ 64) :
    ((w >>> k) &&& BitVec.ofNat 64 (2 ^ n - 1)).toNat = (w.toNat / 2 ^ k) % 2 ^ n := by
  have mask : 2 ^ n - 1 < 2 ^ 64 :=
    lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos _) (by decide)) (Nat.pow_le_pow_right (by decide) hn)
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt mask,
    Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod]

private theorem subOne (n : Nat) (hn : 0 < n) :
    BitVec.ofNat 64 n + (-1 : Word) = BitVec.ofNat 64 (n - 1) := by
  cases n with
  | zero => omega
  | succ n =>
    change BitVec.ofNat 64 (n + 1) + _ = BitVec.ofNat 64 n
    rw [← ofNat64_add, BitVec.add_assoc]
    exact BitVec.add_zero _

private theorem ofNat_sub {x y : Nat} (h : y ≤ x) :
    BitVec.ofNat 64 x - BitVec.ofNat 64 y = BitVec.ofNat 64 (x - y) := by
  have eq : BitVec.ofNat 64 x = BitVec.ofNat 64 (x - y) + BitVec.ofNat 64 y := by
    rw [ofNat64_add, Nat.sub_add_cancel h]
  conv_lhs => rw [eq]
  simp

/-! ### Simplex Unrank Loops (`0x101c..0x1234`) -/

shrincs_block rankCheck := symRunAux {} (Images.verifyCode.drop 7) 0x101c 10 (pin SymState.init .x8 0x1000)
shrincs_block unpackHeader := pathRun {} image 0x10a4 25 0x1044 SymState.init
shrincs_block ur3Body := symRunAux {} (Images.verifyCode.drop 41) 0x10a4 8 SymState.init
shrincs_block ur3Dec := pathRun {} image 0x10a4 3 0x10c4 SymState.init
shrincs_block ur3Done := pathRun {} image 0x10d8 4 0x10cc SymState.init
shrincs_block ur2Body := symRunAux {} (Images.verifyCode.drop 54) 0x10d8 6 SymState.init
shrincs_block ur2Dec := pathRun {} image 0x10d8 3 0x10f0 SymState.init
shrincs_block ur2Done := pathRun {} image 0x1100 3 0x10f8 SymState.init
shrincs_block ur1Body := symRunAux {} (Images.verifyCode.drop 64) 0x1100 4 SymState.init
shrincs_block ur1Dec := pathRun {} image 0x1100 3 0x1110 SymState.init
shrincs_block finishStartup := pathRun {} image 0 75 0x1118 (pin hashBases .x9 0x23e0)

private theorem choose4_word (n : Nat) (hn : n ≤ 84) :
    rv64_divu (BitVec.ofNat 64 n * (BitVec.ofNat 64 n + (-1 : Word)) *
      (BitVec.ofNat 64 n + (-2 : Word)) * (BitVec.ofNat 64 n + (-3 : Word))) 24 =
      BitVec.ofNat 64 (choose4 n) := by
  interval_cases n <;> decide

private theorem choose3_word (n : Nat) (hn : n ≤ 84) :
    rv64_divu (BitVec.ofNat 64 n * (BitVec.ofNat 64 n + (-1 : Word)) *
      (BitVec.ofNat 64 n + (-2 : Word))) 6 =
      BitVec.ofNat 64 (choose3 n) := by
  interval_cases n <;> decide

private theorem choose2_word (n : Nat) (hn : n ≤ 84) :
    (BitVec.ofNat 64 n * (BitVec.ofNat 64 n + (-1 : Word))) >>> (1 : Nat) =
      BitVec.ofNat 64 (choose2 n) := by
  interval_cases n <;> decide

private theorem choose4_lt (n : Nat) (hn : n ≤ 84) : choose4 n < simplexCard := by
  interval_cases n <;> decide

private theorem choose3_lt (n : Nat) (hn : n ≤ 84) : choose3 n < simplexCard := by
  interval_cases n <;> decide

private theorem choose2_lt (n : Nat) (hn : n ≤ 84) : choose2 n < simplexCard := by
  interval_cases n <;> decide

private def urKeepRegs : List Reg := [.x3, .x6, .x9, .x15, .x16, .x17, .x29, .x31]

private theorem ur3_loop (rem n : Nat) (hrem : rem < simplexCard) (hn : n ≤ 84) (s : MachineState)
    (hpc : s.pc = 0x10a4) (hr : s.getReg .x10 = BitVec.ofNat 64 rem)
    (hx : s.getReg .x17 = BitVec.ofNat 64 n) (hdiv : s.getReg .x13 = 24) :
    let x := findLargest choose4 rem n
    ∃ k c t, k ≤ 10 * n + 8 ∧ c ≤ 22 * n + 20 ∧ Steps image s k c t ∧
      t.pc = 0x10cc ∧ t.getReg .x10 = BitVec.ofNat 64 rem ∧
      t.getReg .x17 = BitVec.ofNat 64 x ∧ t.getReg .x11 = BitVec.ofNat 64 (choose4 x) ∧
      t.getReg .x3 = s.getReg .x3 ∧ t.getReg .x6 = s.getReg .x6 ∧
      t.getReg .x9 = s.getReg .x9 ∧ t.getReg .x29 = s.getReg .x29 ∧
      t.getReg .x31 = s.getReg .x31 ∧ (∀ a, t.getMem a = s.getMem a) := by
  induction n generalizing s with
  | zero =>
    let b := ur3Body.res.toState s
    have sb : Steps image s 8 20 b :=
      block_steps ur3Body (codeAt_drop image 0x10a4 41 rfl (by decide)) trivial (init_entry s hpc)
    have h11 : b.getReg .x11 = BitVec.ofNat 64 (choose4 0) := by
      change rv64_divu (s.getReg .x17 * (s.getReg .x17 + (-1 : Word)) *
        (s.getReg .x17 + (-2 : Word)) * (s.getReg .x17 + (-3 : Word))) (s.getReg .x13) = _
      rw [hx, hdiv]; exact choose4_word 0 (by decide)
    have hpcB : b.pc = 0x10cc := by
      change (if !BitVec.ult (s.getReg .x10) (b.getReg .x11) then (0x10cc : Word) else 0x10c4) = _
      rw [hr, h11, wordUlt (by have : simplexCard = 2024785 := rfl; omega) (by decide)]
      simp [choose4]
    exact ⟨8, 20, b, by decide, by decide, sb, hpcB, hr, hx, h11, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  | succ n ih =>
    let b := ur3Body.res.toState s
    have sb : Steps image s 8 20 b :=
      block_steps ur3Body (codeAt_drop image 0x10a4 41 rfl (by decide)) trivial (init_entry s hpc)
    have h11 : b.getReg .x11 = BitVec.ofNat 64 (choose4 (n + 1)) := by
      change rv64_divu (s.getReg .x17 * (s.getReg .x17 + (-1 : Word)) *
        (s.getReg .x17 + (-2 : Word)) * (s.getReg .x17 + (-3 : Word))) (s.getReg .x13) = _
      rw [hx, hdiv]; exact choose4_word (n + 1) hn
    have hc4 := choose4_lt (n + 1) hn
    have hpcB : b.pc = if choose4 (n + 1) ≤ rem then 0x10cc else 0x10c4 := by
      change (if !BitVec.ult (s.getReg .x10) (b.getReg .x11) then (0x10cc : Word) else 0x10c4) = _
      rw [hr, h11, wordUlt (by have : simplexCard = 2024785 := rfl; omega) (by have : simplexCard = 2024785 := rfl; omega)]
      by_cases h : choose4 (n + 1) ≤ rem
      · simp [h, show ¬(rem < choose4 (n + 1)) by omega]
      · simp [h, show rem < choose4 (n + 1) by omega]
    by_cases hle : choose4 (n + 1) ≤ rem
    · refine ⟨8, 20, b, by omega, by omega, sb, hpcB.trans (if_pos hle), hr, ?_, ?_, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
      · change s.getReg .x17 = _; simpa [findLargest, hle] using hx
      · simpa [findLargest, hle] using h11
    · let m := ur3Dec.res.toState b
      have sm : Steps image b 2 2 m := path_steps ur3Dec trivial (init_entry b (hpcB.trans (if_neg hle)))
      have hx' : m.getReg .x17 = BitVec.ofNat 64 n := by
        change s.getReg .x17 + (-1 : Word) = _
        rw [hx, subOne (n + 1) (by omega)]; rfl
      obtain ⟨k, c, t, hk, hc, rest, tp, tr, tx, t11, t3, t6, t9, t29, t31, tmem⟩ :=
        ih (by omega) m rfl hr hx' hdiv
      refine ⟨10 + k, 22 + c, t, by omega, by omega, (sb.trans sm).trans rest, tp, tr, ?_, ?_,
        t3, t6, t9, t29, t31, tmem⟩
      · simpa [findLargest, hle] using tx
      · simpa [findLargest, hle] using t11

private theorem ur2_loop (rem n : Nat) (hrem : rem < simplexCard) (hn : n ≤ 84) (s : MachineState)
    (hpc : s.pc = 0x10d8) (hr : s.getReg .x10 = BitVec.ofNat 64 rem)
    (hx : s.getReg .x16 = BitVec.ofNat 64 n) (hdiv : s.getReg .x13 = 6) :
    let x := findLargest choose3 rem n
    ∃ k c t, k ≤ 8 * n + 6 ∧ c ≤ 17 * n + 15 ∧ Steps image s k c t ∧
      t.pc = 0x10f8 ∧ t.getReg .x10 = BitVec.ofNat 64 rem ∧
      t.getReg .x16 = BitVec.ofNat 64 x ∧ t.getReg .x11 = BitVec.ofNat 64 (choose3 x) ∧
      t.getReg .x17 = s.getReg .x17 ∧
      t.getReg .x3 = s.getReg .x3 ∧ t.getReg .x6 = s.getReg .x6 ∧
      t.getReg .x9 = s.getReg .x9 ∧ t.getReg .x29 = s.getReg .x29 ∧
      t.getReg .x31 = s.getReg .x31 ∧ (∀ a, t.getMem a = s.getMem a) := by
  induction n generalizing s with
  | zero =>
    let b := ur2Body.res.toState s
    have sb : Steps image s 6 15 b :=
      block_steps ur2Body (codeAt_drop image 0x10d8 54 rfl (by decide)) trivial (init_entry s hpc)
    have h11 : b.getReg .x11 = BitVec.ofNat 64 (choose3 0) := by
      change rv64_divu (s.getReg .x16 * (s.getReg .x16 + (-1 : Word)) *
        (s.getReg .x16 + (-2 : Word))) (s.getReg .x13) = _
      rw [hx, hdiv]; exact choose3_word 0 (by decide)
    have hpcB : b.pc = 0x10f8 := by
      change (if !BitVec.ult (s.getReg .x10) (b.getReg .x11) then (0x10f8 : Word) else 0x10f0) = _
      rw [hr, h11, wordUlt (by have : simplexCard = 2024785 := rfl; omega) (by decide)]
      simp [choose3]
    exact ⟨6, 15, b, by decide, by decide, sb, hpcB, hr, hx, h11, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  | succ n ih =>
    let b := ur2Body.res.toState s
    have sb : Steps image s 6 15 b :=
      block_steps ur2Body (codeAt_drop image 0x10d8 54 rfl (by decide)) trivial (init_entry s hpc)
    have h11 : b.getReg .x11 = BitVec.ofNat 64 (choose3 (n + 1)) := by
      change rv64_divu (s.getReg .x16 * (s.getReg .x16 + (-1 : Word)) *
        (s.getReg .x16 + (-2 : Word))) (s.getReg .x13) = _
      rw [hx, hdiv]; exact choose3_word (n + 1) hn
    have hc3 := choose3_lt (n + 1) hn
    have hpcB : b.pc = if choose3 (n + 1) ≤ rem then 0x10f8 else 0x10f0 := by
      change (if !BitVec.ult (s.getReg .x10) (b.getReg .x11) then (0x10f8 : Word) else 0x10f0) = _
      rw [hr, h11, wordUlt (by have : simplexCard = 2024785 := rfl; omega) (by have : simplexCard = 2024785 := rfl; omega)]
      by_cases h : choose3 (n + 1) ≤ rem
      · simp [h, show ¬(rem < choose3 (n + 1)) by omega]
      · simp [h, show rem < choose3 (n + 1) by omega]
    by_cases hle : choose3 (n + 1) ≤ rem
    · refine ⟨6, 15, b, by omega, by omega, sb, hpcB.trans (if_pos hle), hr, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
      · change s.getReg .x16 = _; simpa [findLargest, hle] using hx
      · simpa [findLargest, hle] using h11
    · let m := ur2Dec.res.toState b
      have sm : Steps image b 2 2 m := path_steps ur2Dec trivial (init_entry b (hpcB.trans (if_neg hle)))
      have hx' : m.getReg .x16 = BitVec.ofNat 64 n := by
        change s.getReg .x16 + (-1 : Word) = _
        rw [hx, subOne (n + 1) (by omega)]; rfl
      obtain ⟨k, c, t, hk, hc, rest, tp, tr, tx, t11, t17, t3, t6, t9, t29, t31, tmem⟩ :=
        ih (by omega) m rfl hr hx' hdiv
      refine ⟨8 + k, 17 + c, t, by omega, by omega, (sb.trans sm).trans rest, tp, tr, ?_, ?_,
        t17, t3, t6, t9, t29, t31, tmem⟩
      · simpa [findLargest, hle] using tx
      · simpa [findLargest, hle] using t11

private theorem ur1_loop (rem n : Nat) (hrem : rem < simplexCard) (hn : n ≤ 84) (s : MachineState)
    (hpc : s.pc = 0x1100) (hr : s.getReg .x10 = BitVec.ofNat 64 rem)
    (hx : s.getReg .x15 = BitVec.ofNat 64 n) :
    let x := findLargest choose2 rem n
    ∃ k c t, k ≤ 6 * n + 4 ∧ c ≤ 9 * n + 7 ∧ Steps image s k c t ∧
      t.pc = 0x1118 ∧ t.getReg .x10 = BitVec.ofNat 64 rem ∧
      t.getReg .x15 = BitVec.ofNat 64 x ∧ t.getReg .x11 = BitVec.ofNat 64 (choose2 x) ∧
      t.getReg .x16 = s.getReg .x16 ∧ t.getReg .x17 = s.getReg .x17 ∧
      t.getReg .x3 = s.getReg .x3 ∧ t.getReg .x6 = s.getReg .x6 ∧
      t.getReg .x9 = s.getReg .x9 ∧ t.getReg .x29 = s.getReg .x29 ∧
      t.getReg .x31 = s.getReg .x31 ∧ (∀ a, t.getMem a = s.getMem a) := by
  induction n generalizing s with
  | zero =>
    let b := ur1Body.res.toState s
    have sb : Steps image s 4 7 b :=
      block_steps ur1Body (codeAt_drop image 0x1100 64 rfl (by decide)) trivial (init_entry s hpc)
    have h11 : b.getReg .x11 = BitVec.ofNat 64 (choose2 0) := by
      change (s.getReg .x15 * (s.getReg .x15 + (-1 : Word))) >>> (1 : Nat) = _
      rw [hx]; exact choose2_word 0 (by decide)
    have hpcB : b.pc = 0x1118 := by
      change (if !BitVec.ult (s.getReg .x10) (b.getReg .x11) then (0x1118 : Word) else 0x1110) = _
      rw [hr, h11, wordUlt (by have : simplexCard = 2024785 := rfl; omega) (by decide)]
      simp [choose2]
    exact ⟨4, 7, b, by decide, by decide, sb, hpcB, hr, hx, h11, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  | succ n ih =>
    let b := ur1Body.res.toState s
    have sb : Steps image s 4 7 b :=
      block_steps ur1Body (codeAt_drop image 0x1100 64 rfl (by decide)) trivial (init_entry s hpc)
    have h11 : b.getReg .x11 = BitVec.ofNat 64 (choose2 (n + 1)) := by
      change (s.getReg .x15 * (s.getReg .x15 + (-1 : Word))) >>> (1 : Nat) = _
      rw [hx]; exact choose2_word (n + 1) hn
    have hc2 := choose2_lt (n + 1) hn
    have hpcB : b.pc = if choose2 (n + 1) ≤ rem then 0x1118 else 0x1110 := by
      change (if !BitVec.ult (s.getReg .x10) (b.getReg .x11) then (0x1118 : Word) else 0x1110) = _
      rw [hr, h11, wordUlt (by have : simplexCard = 2024785 := rfl; omega) (by have : simplexCard = 2024785 := rfl; omega)]
      by_cases h : choose2 (n + 1) ≤ rem
      · simp [h, show ¬(rem < choose2 (n + 1)) by omega]
      · simp [h, show rem < choose2 (n + 1) by omega]
    by_cases hle : choose2 (n + 1) ≤ rem
    · refine ⟨4, 7, b, by omega, by omega, sb, hpcB.trans (if_pos hle), hr, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
      · change s.getReg .x15 = _; simpa [findLargest, hle] using hx
      · simpa [findLargest, hle] using h11
    · let m := ur1Dec.res.toState b
      have sm : Steps image b 2 2 m := path_steps ur1Dec trivial (init_entry b (hpcB.trans (if_neg hle)))
      have hx' : m.getReg .x15 = BitVec.ofNat 64 n := by
        change s.getReg .x15 + (-1 : Word) = _
        rw [hx, subOne (n + 1) (by omega)]; rfl
      obtain ⟨k, c, t, hk, hc, rest, tp, tr, tx, t11, t16, t17, t3, t6, t9, t29, t31, tmem⟩ :=
        ih (by omega) m rfl hr hx'
      refine ⟨6 + k, 9 + c, t, by omega, by omega, (sb.trans sm).trans rest, tp, tr, ?_, ?_,
        t16, t17, t3, t6, t9, t29, t31, tmem⟩
      · simpa [findLargest, hle] using tx
      · simpa [findLargest, hle] using t11

/-- The WOTS top-bit masks retain the exact fields of the 2935-byte expanded signature tail. -/
def signatureWotsMask (sig : Bytes 2935) (l : Fin 4) : Word :=
  if l.val = 0 then sliceWord (sig.extractLsb' (8 * 2912) 64) 22 11
  else if l.val = 1 then sliceWord (sig.extractLsb' (8 * 2912) 64) 0 11
  else if l.val = 2 then sliceWord (sig.extractLsb' (8 * 2912) 64) 33 10
  else sliceWord (sig.extractLsb' (8 * 2912) 64) 11 11

def shortFtsMask (w : Short) : Word := (readShort w).1.bgs.zeroExtend 64

theorem decoded_rand (sig : Short) : (decodeSig sig).rand =
    (sig.extractLsb' 0 64, sig.extractLsb' 64 64) := by
  change nodeOfPrefix (CounterWire.readLong (CounterWire.unpack sig (fun _ => 0))).1.nodes 0 = _
  rw [CounterWire.unpack, CounterWire.read_writeLong, CounterWire.readShort_nodes]
  exact Prod.ext
    (CounterWire.extract_inside sig 0 23296 0 64 (by decide))
    (CounterWire.extract_inside sig 0 23296 64 64 (by decide))

theorem hmsgHeader (ctr : BitVec 26) :
    (BitVec.ofNat 64 ctr.toNat <<< 8) ||| 3 = w0HMsg ctr.toNat := by
  have b : ctr.toNat < 2 ^ 26 := ctr.isLt
  rw [BitVec.or_comm]
  change BitVec.ofNat 64 3 ||| (BitVec.ofNat 64 ctr.toNat <<< 8) = _
  rw [word_or_shift _ _ _ (by decide) (lt_trans (show 3 + ctr.toNat * 2 ^ 8 < 2 ^ 35 by omega) (by decide))]
  unfold w0HMsg
  rw [Nat.mod_eq_of_lt b, Nat.mul_comm ctr.toNat]

/-- Cached H_MSG acceptance thresholds held in registers across retries. -/
structure HMsgRegs (s : MachineState) : Prop where
  r19 : s.getReg .x19 = BitVec.ofNat 64 BGS_DELTA
  r20 : s.getReg .x20 = BitVec.ofNat 64 BGS_N6_4
  r21 : s.getReg .x21 = BitVec.ofNat 64 BGS_N6_3_N5
  r23 : s.getReg .x23 = 419

/-- Complete post-startup state right at the first `H_MSG` ecall (`0x1234`), when `validShort w`. -/
structure StartupState (msg : Message) (pk : PublicKey) (w : Short) (t : MachineState) : Prop where
  call : RetryMachine.Call .message t 9
  hregs : HMsgRegs t
  packet : hashInput t = reqHMsg (decodeSig w).ctrFts.toNat (decodeSig w).rand msg
  ftsMask : t.getMem 0x2408 = shortFtsMask w
  wotsMask : ∀ l : Fin 4, t.getMem (BitVec.ofNat 64 (0x2410 + 8 * l.val)) = signatureWotsMask w l
  counters : ∀ l : Fin 4, t.getMem (BitVec.ofNat 64 (0x23e0 + 8 * l.val)) =
    BitVec.ofNat 64 ((decodeSig w).ht l).ctr.toNat
  lowMem : ∀ a : Word, a.toNat < 0x2000 → t.getMem a = (loaded msg pk w).getMem a

private theorem findLargest_le' (f : Nat → Nat) (rem : Nat) : ∀ hi, findLargest f rem hi ≤ hi
  | 0 => le_refl 0
  | n + 1 => by
    unfold findLargest; split_ifs
    · exact le_refl _
    · exact (findLargest_le' f rem n).trans (Nat.le_succ n)

private theorem choose4_succ (n : Nat) (h : n < 84) : choose4 (n + 1) = choose4 n + choose3 n := by
  interval_cases n <;> decide

private theorem choose3_succ (n : Nat) (h : n < 84) : choose3 (n + 1) = choose3 n + choose2 n := by
  interval_cases n <;> decide

private theorem choose2_succ (n : Nat) (h : n < 84) : choose2 (n + 1) = choose2 n + n := by
  interval_cases n <;> decide

private theorem findLargest_ge_choose4 (r : Nat) (hr : r < simplexCard) :
    let x3 := findLargest choose4 r 84
    let r3 := r - choose4 x3
    let x2 := findLargest choose3 r3 (x3 - 1)
    let r2 := r3 - choose3 x2
    let x1 := findLargest choose2 r2 (x2 - 1)
    let x0 := r2 - choose2 x1
    choose4 x3 ≤ r ∧ choose3 x2 ≤ r3 ∧ choose2 x1 ≤ r2 ∧
      3 ≤ x3 ∧ x3 ≤ 84 ∧ 2 ≤ x2 ∧ x2 < x3 ∧ 1 ≤ x1 ∧ x1 < x2 ∧ x0 < x1 := by
  intro x3 r3 x2 r2 x1 x0
  have h1 : ∀ n ≤ 84, choose4 n ≤ choose4 (n + 1) := by decide
  have h2 : ∀ n ≤ 84, choose3 n ≤ choose3 (n + 1) := by decide
  have h3 : ∀ n ≤ 84, choose2 n ≤ choose2 (n + 1) := by decide
  have hfl (f : Nat → Nat) (hf0 : f 0 = 0) (hm : ∀ a ≤ 84, f a ≤ f (a + 1)) (rem hi : Nat) (hhi : hi ≤ 84) :
      f (findLargest f rem hi) ≤ rem ∧ findLargest f rem hi ≤ hi ∧
      (∀ y, findLargest f rem hi < y → y ≤ hi → rem < f y) := by
    induction hi with
    | zero => exact ⟨by simp [findLargest, hf0], le_refl 0, fun y hy hle => by omega⟩
    | succ n ih =>
      unfold findLargest
      by_cases h : f (n + 1) ≤ rem
      · rw [if_pos h]; exact ⟨h, le_refl _, fun y hy hle => by omega⟩
      · rw [if_neg h]
        obtain ⟨a, b, c⟩ := ih (by omega)
        refine ⟨a, b.trans (Nat.le_succ n), fun y hy hle => ?_⟩
        by_cases he : y = n + 1
        · subst he; omega
        · exact c y hy (by omega)
  obtain ⟨h3le, hx3le, h3gt⟩ := hfl choose4 rfl h1 r 84 (le_refl 84)
  change choose4 x3 ≤ r at h3le
  change x3 ≤ 84 at hx3le
  change ∀ y, x3 < y → y ≤ 84 → r < choose4 y at h3gt
  have hr3 : r3 < choose3 x3 := by
    by_cases h84 : x3 = 84
    · have : choose4 x3 = 1929501 := by rw [h84]; decide
      have : choose3 x3 = 95284 := by rw [h84]; decide
      change r < 2024785 at hr; dsimp [r3]; omega
    · have hgt := h3gt (x3 + 1) (by omega) (by omega)
      have hrec := choose4_succ x3 (by omega)
      dsimp [r3]; omega
  have hx3ge : 3 ≤ x3 := by
    by_contra hlt
    have : choose3 x3 = 0 := by
      have : x3 ≤ 2 := by omega
      interval_cases x3 <;> decide
    omega
  obtain ⟨h2le, hx2le, h2gt⟩ := hfl choose3 rfl h2 r3 (x3 - 1) (by omega)
  change choose3 x2 ≤ r3 at h2le
  change x2 ≤ x3 - 1 at hx2le
  change ∀ y, x2 < y → y ≤ x3 - 1 → r3 < choose3 y at h2gt
  have hr2 : r2 < choose2 x2 := by
    by_cases htop : x2 = x3 - 1
    · have hrec : choose3 x3 = choose3 x2 + choose2 x2 := by
        rw [show x3 = x2 + 1 by omega]; exact choose3_succ x2 (by omega)
      dsimp [r2]; omega
    · have hgt := h2gt (x2 + 1) (by omega) (by omega)
      have hrec := choose3_succ x2 (by omega)
      dsimp [r2]; omega
  have hx2ge : 2 ≤ x2 := by
    by_contra hlt
    have : choose2 x2 = 0 := by
      have : x2 ≤ 1 := by omega
      interval_cases x2 <;> decide
    omega
  obtain ⟨h1le, hx1le, h1gt⟩ := hfl choose2 rfl h3 r2 (x2 - 1) (by omega)
  change choose2 x1 ≤ r2 at h1le
  change x1 ≤ x2 - 1 at hx1le
  change ∀ y, x1 < y → y ≤ x2 - 1 → r2 < choose2 y at h1gt
  have hx1ge : 1 ≤ x1 := by
    by_contra hlt
    have : x1 = 0 := by omega
    have hgt := h1gt 1 (by omega) (by omega)
    have : choose2 1 = 0 := by decide
    omega
  have hr1 : x0 < x1 := by
    by_cases htop : x1 = x2 - 1
    · have hrec : choose2 x2 = choose2 x1 + x1 := by
        rw [show x2 = x1 + 1 by omega]; exact choose2_succ x1 (by omega)
      dsimp [x0]; omega
    · have hgt := h1gt (x1 + 1) (by omega) (by omega)
      have hrec := choose2_succ x1 (by omega)
      dsimp [x0]; omega
  exact ⟨h3le, h2le, h1le, hx3ge, hx3le, hx2ge, by omega, hx1ge, by omega, hr1⟩

private theorem startup_path_raw (msg : Message) (pk : PublicKey) (w : Short) (s0 : MachineState)
    (hpc0 : s0.pc = 0x101c) (hx8 : s0.getReg .x8 = 0x1000)
    (hx7 : s0.getReg .x7 = w.extractLsb' 23424 64)
    (hmem0 : ∀ a, s0.getMem a = (loaded msg pk w).getMem a) :
    ∃ k c t, k ≤ 2200 ∧ c ≤ 4500 ∧ Steps image s0 k c t ∧
      if validShort w then StartupState msg pk w t else t.pc = 0x1edc := by
  have hw0 : s0.getMem 0xbe0 = w.extractLsb' 23296 64 :=
    (hmem0 0xbe0).trans (signature_word msg pk w 2912 (by decide) (by decide))
  have hw1 : s0.getMem 0xbe8 = w.extractLsb' 23360 64 :=
    (hmem0 0xbe8).trans (signature_word msg pk w 2920 (by decide) (by decide))
  let s1 := rankCheck.res.toState s0
  have st1 : Steps image s0 10 10 s1 :=
    block_steps rankCheck (codeAt_drop image 0x101c 7 rfl (by decide)) trivial
      (pin_entry (init_entry s0 hpc0) hx8)
  have hrank : s1.getReg .x10 = BitVec.ofNat 64 (readShort w).2.rank.toNat := by
    change (s0.getReg .x7 <<< (43 : Nat)) >>> (43 : Nat) = _
    rw [hx7, VerifyWire.rank_slice, ← VerifyWire.fields_wire w]
    exact (BitVec.ofNat_toNat 64 _).symm
  have hpc1 : s1.pc = if validShort w then 0x1044 else 0x1edc := by
    change (if !BitVec.ult (s1.getReg .x10) (BitVec.ofNat 64 2024785) then (0x1edc : Word) else 0x1044) = _
    rw [hrank, wordUlt ((readShort w).2.rank.isLt.trans (by decide)) (by decide)]
    unfold validShort validGroups simplexCard
    by_cases hv : (readShort w).2.rank.toNat < 2024785 <;> simp [hv]
  by_cases hv : validShort w
  · simp only [if_pos hv]
    let s2 := unpackHeader.res.toState s1
    have st2 : Steps image s1 24 27 s2 :=
      path_steps unpackHeader trivial (init_entry s1 (hpc1.trans (if_pos hv)))
    have hr2 : s2.getReg .x10 = BitVec.ofNat 64 (readShort w).2.rank.toNat := hrank
    have hx5_1 : s1.getReg .x5 = w.extractLsb' 23296 64 := hw0
    have hx6_1 : s1.getReg .x6 = w.extractLsb' 23360 64 := hw1
    let r := (readShort w).2.rank.toNat
    have hrLt : r < simplexCard := hv
    obtain ⟨h3le, h2le, h1le, hx3ge, hx3le, hx2ge, hx2lt, hx1ge, hx1lt, hx0lt⟩ :=
      findLargest_ge_choose4 r hrLt
    set x3 := findLargest choose4 r 84
    set r3 := r - choose4 x3
    set x2 := findLargest choose3 r3 (x3 - 1)
    set r2 := r3 - choose3 x2
    set x1 := findLargest choose2 r2 (x2 - 1)
    set x0 := r2 - choose2 x1
    obtain ⟨k3, c3, s3, hk3, hc3, st3, pc3, r_3, reg17_3, reg11_3, reg3_3, reg6_3, reg9_3, reg29_3, reg31_3, mem3⟩ :=
      ur3_loop r 84 hrLt (le_refl 84) s2 rfl hr2 rfl rfl
    let s3' := ur3Done.res.toState s3
    have st3' : Steps image s3 3 3 s3' := path_steps ur3Done trivial (init_entry s3 pc3)
    have hrem3 : s3'.getReg .x10 = BitVec.ofNat 64 r3 := by
      change s3.getReg .x10 - s3.getReg .x11 = _
      rw [r_3, reg11_3, ofNat_sub h3le]
    have hx16_3 : s3'.getReg .x16 = BitVec.ofNat 64 (x3 - 1) := by
      change s3.getReg .x17 + (-1 : Word) = _
      rw [reg17_3, subOne x3 (by omega)]
    obtain ⟨k2, c2, s4, hk2, hc2, st4, pc4, r_4, reg16_4, reg11_4, reg17_4, reg3_4, reg6_4, reg9_4, reg29_4, reg31_4, mem4⟩ :=
      ur2_loop r3 (x3 - 1) (by omega) (by omega) s3' rfl hrem3 hx16_3 rfl
    let s4' := ur2Done.res.toState s4
    have st4' : Steps image s4 2 2 s4' := path_steps ur2Done trivial (init_entry s4 pc4)
    have hrem2 : s4'.getReg .x10 = BitVec.ofNat 64 r2 := by
      change s4.getReg .x10 - s4.getReg .x11 = _
      rw [r_4, reg11_4, ofNat_sub h2le]
    have hx15_4 : s4'.getReg .x15 = BitVec.ofNat 64 (x2 - 1) := by
      change s4.getReg .x16 + (-1 : Word) = _
      rw [reg16_4, subOne x2 (by omega)]
    obtain ⟨k1, c1, s5, hk1, hc1, st5, pc5, r_5, reg15_5, reg11_5, reg16_5, reg17_5, reg3_5, reg6_5, reg9_5, reg29_5, reg31_5, mem5⟩ :=
      ur1_loop r2 (x2 - 1) (by omega) (by omega) s4' rfl hrem2 hx15_4
    let t := finishStartup.res.toState s5
    have hsrc5 : s5.getReg .x31 = 0x2000 := reg31_5.trans (reg31_4.trans reg31_3)
    have hdst5 : s5.getReg .x3 = 0x2200 := reg3_5.trans (reg3_4.trans reg3_3)
    have hx9_5 : s5.getReg .x9 = 0x23e0 := reg9_5.trans (reg9_4.trans reg9_3)
    have st6 : Steps image s5 finishStartup.res.steps finishStartup.res.cycles t :=
      path_steps finishStartup trivial (pin_entry (hashBases_entry s5 _ pc5 hsrc5 hdst5) hx9_5)
    have hfs_k : finishStartup.res.steps ≤ 80 := by decide
    have hfs_c : finishStartup.res.cycles ≤ 100 := by decide
    have allSteps := ((((((st1.trans st2).trans st3).trans st3').trans st4).trans st4').trans st5).trans st6
    have memS5 (a : Word) : s5.getMem a = s2.getMem a := (mem5 a).trans ((mem4 a).trans (mem3 a))
    have memS2Low (a : Word) (ha : a.toNat < 0x2000) : s2.getMem a = (loaded msg pk w).getMem a :=
      (result_frame_outside_constants unpackHeader.res s1 0x2400 0x2430 a (Or.inl (by omega)) (by decide)).trans (hmem0 a)
    have memTLow (a : Word) (ha : a.toNat < 0x2000) : t.getMem a = (loaded msg pk w).getMem a :=
      (result_frame_outside_constants finishStartup.res s5 0x2000 0x2400 a (Or.inl ha) (by decide)).trans
        ((memS5 a).trans (memS2Low a ha))
    have memTAbove (a : Word) (ha : 0x2400 ≤ a.toNat) : t.getMem a = s2.getMem a :=
      (result_frame_outside_constants finishStartup.res s5 0x2000 0x2400 a (Or.inr ha) (by decide)).trans (memS5 a)
    have hgF : s5.getReg .x29 = BitVec.ofNat 64 (decodeSig w).ctrFts.toNat := by
      have h29 : s5.getReg .x29 = s2.getReg .x29 := reg29_5.trans (reg29_4.trans reg29_3)
      rw [h29]
      change (s1.getReg .x5 >>> (43 : Nat)) * BitVec.ofNat 64 10 = _
      rw [hx5_1, VerifyWire.gF_slice, VerifyWire.gather_fts]
      have hdec := Spec.restore_ctr w hv (fun _ => 0) 0 (by decide)
      change (decodeSig w).ctrFts.toNat = 10 * (readShort w).2.gF.toNat + 0 at hdec
      rw [← VerifyWire.fields_wire w] at hdec
      rw [hdec, Nat.add_zero]
      rfl
    have hhi0 : s5.getReg .x10 - s5.getReg .x11 = BitVec.ofNat 64 (htHighDigit r 0) := by
      rw [r_5, reg11_5, ofNat_sub h1le]; rfl
    have hhi1 : s5.getReg .x15 - (s5.getReg .x10 - s5.getReg .x11) + (-1 : Word) =
        BitVec.ofNat 64 (htHighDigit r 1) := by
      rw [r_5, reg11_5, ofNat_sub h1le, reg15_5, ofNat_sub (by omega : x0 ≤ x1), subOne (x1 - x0) (by omega)]; rfl
    have hhi2 : s5.getReg .x16 - s5.getReg .x15 + (-1 : Word) = BitVec.ofNat 64 (htHighDigit r 2) := by
      rw [reg16_5.trans reg16_4, reg15_5, ofNat_sub (by omega : x1 ≤ x2), subOne (x2 - x1) (by omega)]; rfl
    have hhi3 : s5.getReg .x17 - s5.getReg .x16 + (-1 : Word) = BitVec.ofNat 64 (htHighDigit r 3) := by
      rw [reg17_5.trans (reg17_4.trans reg17_3), reg16_5.trans reg16_4,
        ofNat_sub (by omega : x2 ≤ x3), subOne (x3 - x2) (by omega)]; rfl
    have hx6_5 : s5.getReg .x6 = w.extractLsb' 23360 64 := (reg6_5.trans (reg6_4.trans reg6_3)).trans hx6_1
    have hle81 (i : Fin 4) : htHighDigit r i ≤ 81 := CounterWire.htHighDigit_le_81 r hrLt i
    refine ⟨_, _, t, by omega, by omega, allSteps, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      ⟨rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_, ?_, memTLow⟩⟩
    · -- packet
      rw [hashInput_block1 t rfl rfl]
      have sr0 : s5.getMem 0x80 = w.extractLsb' 0 64 :=
        (memS5 0x80).trans ((memS2Low 0x80 (by decide)).trans (signature_word msg pk w 0 (by decide) (by decide)))
      have sr1 : s5.getMem 0x88 = w.extractLsb' 64 64 :=
        (memS5 0x88).trans ((memS2Low 0x88 (by decide)).trans (signature_word msg pk w 8 (by decide) (by decide)))
      have wm0 : s5.getMem 0x30 = msg.extractLsb' 0 64 :=
        (memS5 0x30).trans ((memS2Low 0x30 (by decide)).trans (message_word msg pk w 0))
      have wm1 : s5.getMem 0x38 = msg.extractLsb' 64 64 :=
        (memS5 0x38).trans ((memS2Low 0x38 (by decide)).trans (message_word msg pk w 1))
      have wm2 : s5.getMem 0x40 = msg.extractLsb' 128 64 :=
        (memS5 0x40).trans ((memS2Low 0x40 (by decide)).trans (message_word msg pk w 2))
      have wm3 : s5.getMem 0x48 = msg.extractLsb' 192 64 :=
        (memS5 0x48).trans ((memS2Low 0x48 (by decide)).trans (message_word msg pk w 3))
      rw [decoded_rand]
      exact qBlock1_congr (by change (s5.getReg .x29 <<< (8 : Nat)) ||| 3 = _; rw [hgF]; exact hmsgHeader _)
        rfl sr0 sr1 wm0 wm1 wm2 wm3
    · -- ftsMask
      rw [memTAbove 0x2408 (by decide)]
      change (s1.getReg .x6 >>> (60 : Nat)) ||| ((s0.getReg .x7 >>> (21 : Nat)) <<< (4 : Nat)) = shortFtsMask w
      rw [hx6_1, hx7]
      exact VerifyWire.forest_value w
    · -- wotsMask
      intro l
      fin_cases l
      · change t.getMem 0x2410 = _
        rw [memTAbove 0x2410 (by decide)]
        change (s1.getReg .x5 >>> (22 : Nat)) &&& BitVec.ofNat 64 (2 ^ 11 - 1) = _
        rw [hx5_1, sliceWord_mask _ 22 11 (by decide)]; rfl
      · change t.getMem 0x2418 = _
        rw [memTAbove 0x2418 (by decide)]
        change s1.getReg .x5 &&& BitVec.ofNat 64 (2 ^ 11 - 1) = _
        rw [hx5_1, andSlice _ 11 (by decide)]; rfl
      · change t.getMem 0x2420 = _
        rw [memTAbove 0x2420 (by decide)]
        change (s1.getReg .x5 >>> (33 : Nat)) &&& BitVec.ofNat 64 (2 ^ 10 - 1) = _
        rw [hx5_1, sliceWord_mask _ 33 10 (by decide)]; rfl
      · change t.getMem 0x2428 = _
        rw [memTAbove 0x2428 (by decide)]
        change (s1.getReg .x5 >>> (11 : Nat)) &&& BitVec.ofNat 64 (2 ^ 11 - 1) = _
        rw [hx5_1, sliceWord_mask _ 11 11 (by decide)]; rfl
    · -- counters
      intro l
      have hctr (i : Fin 5) : counterAt (decodeSig w) i = CounterWire.groupSize i * index (readShort w).2 i := by
        have := Spec.restore_ctr w hv (fun _ => 0) i (by fin_cases i <;> decide)
        simpa [decodeSig, groupIndex] using this
      fin_cases l
      · change (((s5.getReg .x6 <<< (49 : Nat)) >>> (49 : Nat)) |||
          ((s5.getReg .x10 - s5.getReg .x11) <<< (15 : Nat))) * BitVec.ofNat 64 6 =
          BitVec.ofNat 64 ((decodeSig w).ht 0).ctr.toNat
        rw [hx6_5, VerifyWire.lo0_slice, hhi0, VerifyWire.gather_ht _ _ 6 (hle81 0) (by decide)]
        have hc := hctr 1
        change ((decodeSig w).ht 0).ctr.toNat = _ at hc
        have hlo : (readShort w).2.lo0 = (w.extractLsb' 23360 64).extractLsb' 0 15 :=
          congrArg Groups.lo0 (VerifyWire.fields_wire w).symm
        rw [hc]; unfold CounterWire.groupSize index; rw [hlo]; rfl
      · change (((s5.getReg .x6 <<< (34 : Nat)) >>> (49 : Nat)) |||
          ((s5.getReg .x15 - (s5.getReg .x10 - s5.getReg .x11) + (-1 : Word)) <<< (15 : Nat))) * BitVec.ofNat 64 9 =
          BitVec.ofNat 64 ((decodeSig w).ht 1).ctr.toNat
        rw [hx6_5, VerifyWire.lo1_slice, hhi1, VerifyWire.gather_ht _ _ 9 (hle81 1) (by decide)]
        have hc := hctr 2
        change ((decodeSig w).ht 1).ctr.toNat = _ at hc
        have hlo : (readShort w).2.lo1 = (w.extractLsb' 23360 64).extractLsb' 15 15 :=
          congrArg Groups.lo1 (VerifyWire.fields_wire w).symm
        rw [hc]; unfold CounterWire.groupSize index; rw [hlo]; rfl
      · change (((s5.getReg .x6 <<< (19 : Nat)) >>> (49 : Nat)) |||
          ((s5.getReg .x16 - s5.getReg .x15 + (-1 : Word)) <<< (15 : Nat))) * BitVec.ofNat 64 7 =
          BitVec.ofNat 64 ((decodeSig w).ht 2).ctr.toNat
        rw [hx6_5, VerifyWire.lo2_slice, hhi2, VerifyWire.gather_ht _ _ 7 (hle81 2) (by decide)]
        have hc := hctr 3
        change ((decodeSig w).ht 2).ctr.toNat = _ at hc
        have hlo : (readShort w).2.lo2 = (w.extractLsb' 23360 64).extractLsb' 30 15 :=
          congrArg Groups.lo2 (VerifyWire.fields_wire w).symm
        rw [hc]; unfold CounterWire.groupSize index; rw [hlo]; rfl
      · change (((s5.getReg .x6 <<< (4 : Nat)) >>> (49 : Nat)) |||
          ((s5.getReg .x17 - s5.getReg .x16 + (-1 : Word)) <<< (15 : Nat))) * BitVec.ofNat 64 9 =
          BitVec.ofNat 64 ((decodeSig w).ht 3).ctr.toNat
        rw [hx6_5, VerifyWire.lo3_slice, hhi3, VerifyWire.gather_ht _ _ 9 (hle81 3) (by decide)]
        have hc := hctr 4
        change ((decodeSig w).ht 3).ctr.toNat = _ at hc
        have hlo : (readShort w).2.lo3 = (w.extractLsb' 23360 64).extractLsb' 45 15 :=
          congrArg Groups.lo3 (VerifyWire.fields_wire w).symm
        rw [hc]; unfold CounterWire.groupSize index; rw [hlo]; rfl
  · simp only [if_neg hv]
    exact ⟨10, 10, s1, by decide, by decide, st1, hpc1.trans (if_neg hv)⟩

/-- Execute from `afterWiden` (`0x101c`): reject immediately with 0 queries if `¬ validShort w`,
    otherwise unrank the 4D simplex trailer and land at the first `H_MSG` ecall (`0x1234`). -/
theorem startup_path (msg : Message) (pk : PublicKey) (w : Short) :
    let s0 := Selective2940Loader.afterWiden (loaded msg pk w) w
    ∃ k c t, k ≤ 2200 ∧ c ≤ 4500 ∧ Steps image s0 k c t ∧
      if validShort w then StartupState msg pk w t else t.pc = 0x1edc :=
  startup_path_raw msg pk w _ rfl rfl rfl (fun _ => rfl)

/-! ### H_MSG Acceptance Checks & Decoding (`0x1238..0x135c`) -/

shrincs_block checkWord0 := symRunAux {} (Images.verifyCode.drop 142) 0x1238 6 SymState.init
shrincs_block checkIndex := symRunAux {} (Images.verifyCode.drop 148) 0x1250 3 SymState.init
shrincs_block checkWord2 := symRunAux {} (Images.verifyCode.drop 151) 0x125c 4 (pin SymState.init .x6 0x2220)
shrincs_block checkWord3 := symRunAux {} (Images.verifyCode.drop 155) 0x126c 4 (pin SymState.init .x6 0x2220)

private theorem hmsgAccept_iff (digest : BitVec 256) :
    hmsgAccept digest = true ↔
      (((digest.extractLsb' 0 64).toNat % 2 ^ 32 < BGS_DELTA ∧
        ((digest.extractLsb' 0 64).toNat / 2 ^ 32) % 512 < 419) ∧
        (digest.extractLsb' 128 64).toNat % 2 ^ 51 < BGS_N6_4) ∧
      (digest.extractLsb' 192 64).toNat % 2 ^ 50 < BGS_N6_3_N5 := by
  dsimp only [hmsgAccept]
  simp only [Bool.and_eq_true_iff, decide_eq_true_eq]

structure DigestWords (s : MachineState) (digest : BitVec 256) : Prop where
  word0 : s.getReg .x5 = digest.extractLsb' 0 64
  word2 : (s.getReg .x28).toNat = (digest.extractLsb' 128 64).toNat % 2 ^ 51
  word3 : (s.getReg .x29).toNat = (digest.extractLsb' 192 64).toNat % 2 ^ 50
  idx3 : (s.getReg .x12).toNat = ((digest.extractLsb' 0 64).toNat / 2 ^ 32) % 512
  mem0 : s.getMem 0x2220 = digest.extractLsb' 0 64
  mem1 : s.getMem 0x2228 = digest.extractLsb' 64 64

/-- The four H_MSG acceptance branches (`0x1238..0x1278`). -/
theorem hmsg_checks (s : MachineState) (digest : BitVec 256)
    (pc : s.pc = 0x1234) (target : s.getReg .x12 = 0x2220) (hregs : HMsgRegs s) :
    ∃ k t, k ≤ 17 ∧ Steps image (writeHash s digest) k k t ∧
      t.pc = (if hmsgAccept digest then 0x1294 else 0x127c) ∧
      (∀ a : Word, t.getMem a = (writeHash s digest).getMem a) ∧
      t.getReg .x31 = s.getReg .x31 ∧ t.getReg .x3 = s.getReg .x3 ∧ t.getReg .x1 = s.getReg .x1 ∧
      HMsgRegs t ∧
      (hmsgAccept digest = true → DigestWords t digest) := by
  let after := writeHash s digest
  let t0 := checkWord0.res.toState after
  have apc : after.pc = 0x1238 := by change s.pc + 4 = _; rw [pc]; rfl
  have b0 : Steps image after 6 6 t0 := block_steps checkWord0
    (codeAt_drop image 0x1238 142 rfl (by decide)) trivial (init_entry after apc)
  have ws (a : Word) := writeHash_words s digest 0x2220 target a
  have w0 : after.getMem 0x2220 = digest.extractLsb' 0 64 := by rw [ws]; rfl
  have w1 : after.getMem 0x2228 = digest.extractLsb' 64 64 := by rw [ws]; rfl
  have w2 : after.getMem 0x2230 = digest.extractLsb' 128 64 := by rw [ws]; rfl
  have w3 : after.getMem 0x2238 = digest.extractLsb' 192 64 := by rw [ws]; rfl
  have a0 : t0.pc = (if (digest.extractLsb' 0 64).toNat % 2 ^ 32 < BGS_DELTA then 0x1250 else 0x127c) := by
    change (if !BitVec.ult ((after.getMem 0x2220 <<< (32 : Nat)) >>> (32 : Nat)) (s.getReg .x19)
      then (0x127c : Word) else 0x1250) = _
    rw [w0, hregs.r19]
    change (if !decide (((digest.extractLsb' 0 64 <<< (32 : Nat)) >>> (32 : Nat)).toNat <
      (BitVec.ofNat 64 BGS_DELTA).toNat) then (0x127c : Word) else 0x1250) = _
    rw [lowBits _ 32 (by decide), show (BitVec.ofNat 64 BGS_DELTA).toNat = BGS_DELTA by decide]
    exact not_decide_branch _ _ _
  by_cases accept0 : (digest.extractLsb' 0 64).toNat % 2 ^ 32 < BGS_DELTA
  · let t1 := checkIndex.res.toState t0
    have path1 : Steps image t0 3 3 t1 := block_steps checkIndex
      (codeAt_drop image 0x1250 148 rfl (by decide)) trivial (init_entry t0 (a0.trans (if_pos accept0)))
    have i3 : (t1.getReg .x12).toNat = ((digest.extractLsb' 0 64).toNat / 2 ^ 32) % 512 := by
      change ((after.getMem 0x2220 >>> (32 : Nat)) &&& BitVec.ofNat 64 (2 ^ 9 - 1)).toNat = _
      rw [w0, extractMasked _ 32 9 (by decide)]; rfl
    have a1 : t1.pc = (if ((digest.extractLsb' 0 64).toNat / 2 ^ 32) % 512 < 419 then 0x125c else 0x127c) := by
      change (if !BitVec.ult (t1.getReg .x12) (s.getReg .x23) then (0x127c : Word) else 0x125c) = _
      rw [hregs.r23]
      change (if !decide ((t1.getReg .x12).toNat < 419) then (0x127c : Word) else 0x125c) = _
      rw [i3]; exact not_decide_branch _ _ _
    by_cases accept1 : ((digest.extractLsb' 0 64).toNat / 2 ^ 32) % 512 < 419
    · let t2 := checkWord2.res.toState t1
      have path2 : Steps image t1 4 4 t2 := block_steps checkWord2
        (codeAt_drop image 0x125c 151 rfl (by decide)) trivial
        (pin_entry (init_entry t1 (a1.trans (if_pos accept1))) rfl)
      have rem2 : (t2.getReg .x28).toNat = (digest.extractLsb' 128 64).toNat % 2 ^ 51 := by
        change ((after.getMem 0x2230 <<< (13 : Nat)) >>> (13 : Nat)).toNat = _
        rw [w2, lowBits _ 13 (by decide)]
      have a2 : t2.pc = (if (digest.extractLsb' 128 64).toNat % 2 ^ 51 < BGS_N6_4 then 0x126c else 0x127c) := by
        change (if !BitVec.ult (t2.getReg .x28) (s.getReg .x20) then (0x127c : Word) else 0x126c) = _
        rw [hregs.r20]
        change (if !decide ((t2.getReg .x28).toNat < (BitVec.ofNat 64 BGS_N6_4).toNat)
          then (0x127c : Word) else 0x126c) = _
        rw [rem2, show (BitVec.ofNat 64 BGS_N6_4).toNat = BGS_N6_4 by decide]
        exact not_decide_branch _ _ _
      by_cases accept2 : (digest.extractLsb' 128 64).toNat % 2 ^ 51 < BGS_N6_4
      · let t3 := checkWord3.res.toState t2
        have path3 : Steps image t2 4 4 t3 := block_steps checkWord3
          (codeAt_drop image 0x126c 155 rfl (by decide)) trivial
          (pin_entry (init_entry t2 (a2.trans (if_pos accept2))) rfl)
        have rem3 : (t3.getReg .x29).toNat = (digest.extractLsb' 192 64).toNat % 2 ^ 50 := by
          change ((after.getMem 0x2238 <<< (14 : Nat)) >>> (14 : Nat)).toNat = _
          rw [w3, lowBits _ 14 (by decide)]
        refine ⟨17, t3, by decide, ((b0.trans path1).trans path2).trans path3, ?_, fun _ => rfl,
          rfl, rfl, rfl, ⟨hregs.r19, hregs.r20, hregs.r21, hregs.r23⟩, fun _ => ⟨w0, rem2, rem3, i3, w0, w1⟩⟩
        change (if BitVec.ult (t3.getReg .x29) (s.getReg .x21) then (0x1294 : Word) else 0x127c) = _
        rw [hregs.r21]
        change (if decide ((t3.getReg .x29).toNat < (BitVec.ofNat 64 BGS_N6_3_N5).toNat)
          then (0x1294 : Word) else 0x127c) = _
        rw [rem3, show (BitVec.ofNat 64 BGS_N6_3_N5).toNat = BGS_N6_3_N5 by decide]
        by_cases accept3 : (digest.extractLsb' 192 64).toNat % 2 ^ 50 < BGS_N6_3_N5
        · rw [if_pos (decide_eq_true accept3), if_pos ((hmsgAccept_iff digest).mpr ⟨⟨⟨accept0, accept1⟩, accept2⟩, accept3⟩)]
        · rw [if_neg (by simpa using accept3), if_neg (fun eq => accept3 ((hmsgAccept_iff digest).mp eq).2)]
      · have failed : ¬ hmsgAccept digest = true := fun eq => accept2 ((hmsgAccept_iff digest).mp eq).1.2
        refine ⟨13, t2, by decide, (b0.trans path1).trans path2, ?_, fun _ => rfl, rfl, rfl, rfl,
          ⟨hregs.r19, hregs.r20, hregs.r21, hregs.r23⟩, fun eq => (failed eq).elim⟩
        rw [a2, if_neg accept2, if_neg failed]
    · have failed : ¬ hmsgAccept digest = true := fun eq => accept1 ((hmsgAccept_iff digest).mp eq).1.1.2
      refine ⟨9, t1, by decide, b0.trans path1, ?_, fun _ => rfl, rfl, rfl, rfl,
        ⟨hregs.r19, hregs.r20, hregs.r21, hregs.r23⟩, fun eq => (failed eq).elim⟩
      rw [a1, if_neg accept1, if_neg failed]
  · have failed : ¬ hmsgAccept digest = true := fun eq => accept0 ((hmsgAccept_iff digest).mp eq).1.1.1
    refine ⟨6, t0, by decide, b0, ?_, fun _ => rfl, rfl, rfl, rfl,
      ⟨hregs.r19, hregs.r20, hregs.r21, hregs.r23⟩, fun eq => (failed eq).elim⟩
    rw [a0, if_neg accept0, if_neg failed]

shrincs_block unpackDigest := pathRun {} image 0x135c 120 0x1294 SymState.init

structure DigestDecoded (s : MachineState) (digest : BitVec 256) : Prop where
  pc : s.pc = 0x135c
  tree : s.getReg .x8 = BitVec.ofNat 64 (decodeHMsg digest).treeIdx.val
  owner : s.getReg .x9 = BitVec.ofNat 64 (decodeHMsg digest).uIdx.val
  childLo : s.getReg .x18 = 0
  childHi : s.getReg .x19 = 0
  childTop : s.getMem 0x24d0 = 0
  bgsBad : s.getMem 0x2450 = 0
  roundReg : s.getReg .x20 = 7
  leaf : ∀ i : Fin 8, s.getMem (BitVec.ofNat 64 (0x2260 + 8 * i.val)) =
    BitVec.ofNat 64 ((decodeHMsg digest).leafAt i)
  codeword : ∀ i : Fin 8, s.getMem (BitVec.ofNat 64 (0x22a0 + 8 * i.val)) =
    BitVec.ofNat 64 (codewordAt (decodeHMsg digest) i)

private theorem naturalWord (w : Word) : w = BitVec.ofNat 64 w.toNat := by
  apply BitVec.eq_of_toNat_eq
  exact (Nat.mod_eq_of_lt w.isLt).symm

private theorem divN6 (w : Word) : (rv64_divu w 6804).toNat = w.toNat / BGS_N6 :=
  wordDiv_toNat w BGS_N6 (by decide) (by decide)

private theorem remN6 (w : Word) : (rv64_remu w 6804).toNat = w.toNat % BGS_N6 :=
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
  have h3 : idx3 < 419 := ((hmsgAccept_iff _).mp accept).1.1.2
  have v0 : s.getMem 0x2228 &&& 511 = BitVec.ofNat 64 idx0 := by
    rw [words.mem1, naturalWord (w1 &&& 511)]
    congr 1
    change (w1 &&& BitVec.ofNat 64 (2 ^ 9 - 1)).toNat = w1.toNat % 2 ^ 9
    simpa only [BitVec.ushiftRight_zero, pow_zero, Nat.div_one] using extractMasked w1 0 9 (by decide)
  have v1 : (s.getMem 0x2220 >>> (50 : Nat)) &&& 1023 = BitVec.ofNat 64 idx1 := by
    rw [words.mem0, naturalWord ((w0 >>> (50 : Nat)) &&& 1023)]
    congr 1
    exact extractMasked w0 50 10 (by decide)
  have v2 : (s.getMem 0x2220 >>> (41 : Nat)) &&& 511 = BitVec.ofNat 64 idx2 := by
    rw [words.mem0, naturalWord ((w0 >>> (41 : Nat)) &&& 511)]
    congr 1
    exact extractMasked w0 41 9 (by decide)
  have v3 : s.getReg .x12 = BitVec.ofNat 64 idx3 := (naturalWord _).trans (congrArg (BitVec.ofNat 64) words.idx3)
  change (s.getMem 0x2228 &&& 511) ||| (((s.getMem 0x2220 >>> (50 : Nat)) &&& 1023) <<< (9 : Nat)) |||
    (((s.getMem 0x2220 >>> (41 : Nat)) &&& 511) <<< (19 : Nat)) ||| (s.getReg .x12 <<< (28 : Nat)) = _
  rw [v0, v1, v2, v3, word_or_shift _ _ _ h0 (lt_trans (show idx0 + idx1 * 2 ^ 9 < 2 ^ 19 by omega) (by decide)),
    word_or_shift _ _ _ (by omega) (lt_trans (show idx0 + idx1 * 2 ^ 9 + idx2 * 2 ^ 19 < 2 ^ 28 by omega) (by decide)),
    word_or_shift _ _ _ (by omega)
      (lt_trans (show idx0 + idx1 * 2 ^ 9 + idx2 * 2 ^ 19 + idx3 * 2 ^ 28 < 2 ^ 37 by omega) (by decide))]
  change BitVec.ofNat 64 _ = BitVec.ofNat 64 (idx0 + 2 ^ 9 * idx1 + 2 ^ 19 * idx2 + 2 ^ 28 * (if idx3 < 419 then idx3 else 0))
  rw [if_pos h3, Nat.mul_comm (2 ^ 9), Nat.mul_comm (2 ^ 19), Nat.mul_comm (2 ^ 28)]

theorem hmsg_decode (s : MachineState) (digest : BitVec 256) (pc : s.pc = 0x1294)
    (words : DigestWords s digest) (accept : hmsgAccept digest = true) :
    let t := unpackDigest.res.toState s
    ∃ k c, k ≤ 130 ∧ c ≤ 220 ∧ Steps image s k c t ∧ DigestDecoded t digest ∧
      t.getReg .x31 = s.getReg .x31 ∧ t.getReg .x3 = s.getReg .x3 ∧
      ∀ a : Word, a.toNat < 0x2260 ∨ (0x22e0 ≤ a.toNat ∧ a ≠ 0x24d0 ∧ a ≠ 0x2450) → t.getMem a = s.getMem a := by
  intro t
  refine ⟨unpackDigest.res.steps, unpackDigest.res.cycles, by decide, by decide,
    path_steps unpackDigest trivial (init_entry s pc),
    ⟨rfl, digestTree s digest words accept, ?_, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩, rfl, rfl, ?_⟩
  · change s.getMem 0x2220 >>> (60 : Nat) = _
    rw [words.mem0]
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
    · change ((s.getMem 0x2228 >>> (9 : Nat)) &&& BitVec.ofNat 64 (2 ^ 6 - 1)) = _
      apply BitVec.eq_of_toNat_eq
      rw [extractMasked _ 9 6 (by decide), words.mem1]
      change _ = (_ % 64) % 2 ^ 64
      rw [Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide : 0 < 64)) (by decide : 64 < 2 ^ 64))]
      rfl
    · change (((s.getMem 0x2228 >>> (9 : Nat)) >>> (6 : Nat)) &&& BitVec.ofNat 64 (2 ^ 6 - 1)) = _
      apply BitVec.eq_of_toNat_eq
      rw [extractMasked _ 6 6 (by decide), words.mem1]
      simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
      change _ = (_ % 64) % 2 ^ 64
      rw [Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide : 0 < 64)) (by decide : 64 < 2 ^ 64))]
      rfl
    · change ((((s.getMem 0x2228 >>> (9 : Nat)) >>> (6 : Nat)) >>> (6 : Nat)) &&& BitVec.ofNat 64 (2 ^ 6 - 1)) = _
      apply BitVec.eq_of_toNat_eq
      rw [extractMasked _ 6 6 (by decide), words.mem1]
      simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
      change _ = (_ % 64) % 2 ^ 64
      rw [Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide : 0 < 64)) (by decide : 64 < 2 ^ 64))]
      rfl
    · change (((((s.getMem 0x2228 >>> (9 : Nat)) >>> (6 : Nat)) >>> (6 : Nat)) >>> (6 : Nat)) &&& BitVec.ofNat 64 (2 ^ 6 - 1)) = _
      apply BitVec.eq_of_toNat_eq
      rw [extractMasked _ 6 6 (by decide), words.mem1]
      simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
      change _ = (_ % 64) % 2 ^ 64
      rw [Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide : 0 < 64)) (by decide : 64 < 2 ^ 64))]
      rfl
    · change ((((((s.getMem 0x2228 >>> (9 : Nat)) >>> (6 : Nat)) >>> (6 : Nat)) >>> (6 : Nat)) >>> (6 : Nat)) &&& BitVec.ofNat 64 (2 ^ 6 - 1)) = _
      apply BitVec.eq_of_toNat_eq
      rw [extractMasked _ 6 6 (by decide), words.mem1]
      simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
      change _ = (_ % 64) % 2 ^ 64
      rw [Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide : 0 < 64)) (by decide : 64 < 2 ^ 64))]
      rfl
    · change (((((((s.getMem 0x2228 >>> (9 : Nat)) >>> (6 : Nat)) >>> (6 : Nat)) >>> (6 : Nat)) >>> (6 : Nat)) >>> (6 : Nat)) &&& BitVec.ofNat 64 (2 ^ 6 - 1)) = _
      apply BitVec.eq_of_toNat_eq
      rw [extractMasked _ 6 6 (by decide), words.mem1]
      simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
      change _ = (_ % 64) % 2 ^ 64
      rw [Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide : 0 < 64)) (by decide : 64 < 2 ^ 64))]
      rfl
    · change ((((((((s.getMem 0x2228 >>> (9 : Nat)) >>> (6 : Nat)) >>> (6 : Nat)) >>> (6 : Nat)) >>> (6 : Nat)) >>> (6 : Nat)) >>> (6 : Nat)) &&& BitVec.ofNat 64 (2 ^ 6 - 1)) = _
      apply BitVec.eq_of_toNat_eq
      rw [extractMasked _ 6 6 (by decide), words.mem1]
      simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
      change _ = (_ % 64) % 2 ^ 64
      rw [Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide : 0 < 64)) (by decide : 64 < 2 ^ 64))]
      rfl
    · change (((((((((s.getMem 0x2228 >>> (9 : Nat)) >>> (6 : Nat)) >>> (6 : Nat)) >>> (6 : Nat)) >>> (6 : Nat)) >>> (6 : Nat)) >>> (6 : Nat)) >>> (6 : Nat)) &&& BitVec.ofNat 64 (2 ^ 5 - 1)) = _
      apply BitVec.eq_of_toNat_eq
      rw [extractMasked _ 6 5 (by decide), words.mem1]
      simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
      change _ = (_ % 32) % 2 ^ 64
      rw [Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide : 0 < 32)) (by decide : 32 < 2 ^ 64))]
      rfl
  · intro j
    fin_cases j
    · change rv64_remu (s.getReg .x28) 6804 = _
      apply BitVec.eq_of_toNat_eq
      rw [remN6, words.word2]
      let x := (digest.extractLsb' 128 64).toNat % 2 ^ 51
      change x % BGS_N6 = (x / 1 % BGS_N6) % 2 ^ 64
      rw [Nat.div_one, Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide : 0 < BGS_N6)) (by decide : BGS_N6 < 2 ^ 64))]
    · change rv64_remu (rv64_divu (s.getReg .x28) 6804) 6804 = _
      apply BitVec.eq_of_toNat_eq
      rw [remN6, divN6, words.word2]
      try rw [Nat.div_div_eq_div_mul]
      try rw [Nat.div_div_eq_div_mul]
      change _ = (_ % BGS_N6) % 2 ^ 64
      rw [Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide : 0 < BGS_N6)) (by decide : BGS_N6 < 2 ^ 64))]
      rfl
    · change rv64_remu (rv64_divu (rv64_divu (s.getReg .x28) 6804) 6804) 6804 = _
      apply BitVec.eq_of_toNat_eq
      rw [remN6, divN6, divN6, words.word2]
      try rw [Nat.div_div_eq_div_mul]
      try rw [Nat.div_div_eq_div_mul]
      change _ = (_ % BGS_N6) % 2 ^ 64
      rw [Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide : 0 < BGS_N6)) (by decide : BGS_N6 < 2 ^ 64))]
      rfl
    · change rv64_remu (rv64_divu (rv64_divu (rv64_divu (s.getReg .x28) 6804) 6804) 6804) 6804 = _
      apply BitVec.eq_of_toNat_eq
      rw [remN6, divN6, divN6, divN6, words.word2]
      try rw [Nat.div_div_eq_div_mul]
      try rw [Nat.div_div_eq_div_mul]
      change _ = (_ % BGS_N6) % 2 ^ 64
      rw [Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide : 0 < BGS_N6)) (by decide : BGS_N6 < 2 ^ 64))]
      rfl
    · change rv64_remu (s.getReg .x29) 6804 = _
      apply BitVec.eq_of_toNat_eq
      rw [remN6, words.word3]
      let x := (digest.extractLsb' 192 64).toNat % 2 ^ 50
      change x % BGS_N6 = (x / 1 % BGS_N6) % 2 ^ 64
      rw [Nat.div_one, Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide : 0 < BGS_N6)) (by decide : BGS_N6 < 2 ^ 64))]
    · change rv64_remu (rv64_divu (s.getReg .x29) 6804) 6804 = _
      apply BitVec.eq_of_toNat_eq
      rw [remN6, divN6, words.word3]
      try rw [Nat.div_div_eq_div_mul]
      try rw [Nat.div_div_eq_div_mul]
      change _ = (_ % BGS_N6) % 2 ^ 64
      rw [Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide : 0 < BGS_N6)) (by decide : BGS_N6 < 2 ^ 64))]
      rfl
    · change rv64_remu (rv64_divu (rv64_divu (s.getReg .x29) 6804) 6804) 6804 = _
      apply BitVec.eq_of_toNat_eq
      rw [remN6, divN6, divN6, words.word3]
      try rw [Nat.div_div_eq_div_mul]
      try rw [Nat.div_div_eq_div_mul]
      change _ = (_ % BGS_N6) % 2 ^ 64
      rw [Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide : 0 < BGS_N6)) (by decide : BGS_N6 < 2 ^ 64))]
      rfl
    · change rv64_divu (rv64_divu (rv64_divu (s.getReg .x29) 6804) 6804) 6804 = _
      apply BitVec.eq_of_toNat_eq
      rw [divN6, divN6, divN6, words.word3, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
      have rem := ((hmsgAccept_iff _).mp accept).2
      have small : (digest.extractLsb' 192 64).toNat % 2 ^ 50 / (BGS_N6 ^ 3) < BGS_N5 :=
        (Nat.div_lt_iff_lt_mul (by decide)).mpr (by rw [Nat.mul_comm BGS_N5]; exact rem)
      change (digest.extractLsb' 192 64).toNat % 2 ^ 50 / (BGS_N6 ^ 3) =
        (((digest.extractLsb' 192 64).toNat % 2 ^ 50 / (BGS_N6 ^ 3)) % BGS_N5) % 2 ^ 64
      rw [Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt (lt_trans small (by decide))]
  · intro a ha
    rcases ha with h | ⟨h, ne1, ne2⟩
    · exact result_frame_outside_constants unpackDigest.res s 0x2260 0x24d8 a (Or.inl h) (by decide)
    · apply Result.toState_getMem_frame
      intro p hp he
      have writes : unpackDigest.res.st.mem.all (fun p =>
          p.1.base.isNone && (decide (p.1.off.toNat < 0x22e0) ||
            (p.1.off == (0x24d0 : Word)) || (p.1.off == (0x2450 : Word)))) = true := by decide
      obtain ⟨base, loc⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp writes p hp)
      have hn : p.1.base = none := by simpa using base
      have ea : a = p.1.off := by simpa only [Addr.eval, hn] using he
      rcases Bool.or_eq_true_iff.mp loc with loc1 | bad
      · rcases Bool.or_eq_true_iff.mp loc1 with bound | top
        · have hb := of_decide_eq_true bound; rw [← ea] at hb; omega
        · exact ne1 (ea.trans (beq_iff_eq.mp top))
      · exact ne2 (ea.trans (beq_iff_eq.mp bad))

end ShrincsGolfCandidate.V3.VerifyInput
