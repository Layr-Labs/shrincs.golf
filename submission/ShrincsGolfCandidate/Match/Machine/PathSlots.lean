import ShrincsGolfCandidate.Match.Machine.PathBits
import ShrincsGolfCandidate.Match.Machine.Iface
import ShrincsGolfCandidate.Match.Machine.DigCw

/-! # `path_slots`: the code -/

namespace ShrincsGolfCandidate.S2769.Machine.PathP

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

abbrev PS (k : Nat) : Word := VF_PC_path_slots + BitVec.ofNat 64 (4 * k)
abbrev cut (i n : Nat) : List (BitVec 32) := (CODE_path_slots.drop i).take n

theorem blk {cfg : Config} {k n fuel : Nat} {r : Result} (hrun : symRun cfg (cut k n) (PS k) fuel = some r) (h : k + n ≤ 85) (s : MachineState) (hpc : s.pc = PS k) (ho : r.obligs s) :
    Steps verifyImage s r.steps r.cycles (r.toState s) := symRun_sound hrun (CodeAt.sub codeAt_VF_path_slots k n h) s hpc ho

shrincs_block a0 := symRun {} (cut 0 6) (PS 0) 60
shrincs_block a6 := symRun {} (cut 6 1) (PS 6) 60
shrincs_block a7 := symRun {} (cut 7 1) (PS 7) 60
shrincs_block a8 := symRun {} (cut 8 1) (PS 8) 60
shrincs_block a9 := symRun {} (cut 9 6) (PS 9) 60
shrincs_block a16 := symRun { noAlias := true } (cut 16 35) (PS 16) 60
shrincs_block a51 := symRun {} (cut 51 7) (PS 51) 60
shrincs_block a58 := symRun {} (cut 58 5) (PS 58) 60
shrincs_block a63 := symRun {} (cut 63 5) (PS 63) 60
shrincs_block a68 := symRun {} (cut 68 1) (PS 68) 60
shrincs_block a69 := symRun {} (cut 69 1) (PS 69) 60
shrincs_block a70 := symRun {} (cut 70 2) (PS 70) 60
shrincs_block a72 := symRun {} (cut 72 3) (PS 72) 60
shrincs_block a75 := symRun {} (cut 75 7) (PS 75) 60
shrincs_block a82 := symRun {} (cut 82 1) (PS 82) 60
shrincs_block a83 := symRun {} (cut 83 1) (PS 83) 60
shrincs_block a84 := symRun {} (cut 84 1) (PS 84) 60

theorem merge_b7_eq (w : Word) (h : Nat) :
    replaceByte w 7 (((extractByte (BitVec.ofNat 64 h) 0).zeroExtend 64).truncate 8) = (w <<< 8) >>> 8 ||| BitVec.ofNat 64 h <<< 56 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [replaceByte_getLsbD w 7 _ (by decide) i hi, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft]
  by_cases h56 : i < 56
  · have : ¬ (7 * 8 ≤ i ∧ i < 7 * 8 + 8) := by omega
    simp only [this, ↓reduceIte, show 8 + i < 64 by omega, show ¬ (8 + i < 8) by omega, show 8 + i - 8 = i by omega, h56,
      decide_true, decide_false, Bool.not_false, Bool.not_true, Bool.true_and, Bool.and_false, Bool.false_and, Bool.or_false]
  · have : 7 * 8 ≤ i ∧ i < 7 * 8 + 8 := by omega
    simp only [this, BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, extractByte_getLsbD, show i - 7 * 8 < 8 by omega,
      show i - 7 * 8 < 64 by omega, show ¬ (8 + i < 64) by omega, show ¬ (i < 56) by omega,
      show 0 * 8 + (i - 7 * 8) = i - 56 by omega, decide_true, decide_false, Bool.not_false, Bool.true_and, Bool.false_and, Bool.false_or, and_self, ↓reduceIte]

theorem byteAt (s : MachineState) (a b : Nat) (h8 : a % 8 = 0) (hb : b < 8) (ha : a + 8 < 2 ^ 64) :
    s.getByte (BitVec.ofNat 64 (a + b)) = extractByte (s.getMem (BitVec.ofNat 64 a)) b := by
  have e := bv_ofNat_toNat_of_lt (n := a) (by omega)
  have h := getByte_aligned_eq s (BitVec.ofNat 64 a) (by rw [e]; exact h8) 0 b hb (by rw [e]; omega)
  rw [e, Nat.mul_zero, Nat.zero_add, BitVec.add_zero] at h
  exact h

/-- A word of the received signature. -/
theorem sig_word {s : MachineState} {sig : Sig} (h : readBuffer s 80 S_BYTES = sig) (i : Nat) (hi : 8 * i + 8 ≤ 2757) :
    s.getMem (BitVec.ofNat 64 (80 + 8 * i)) = wd sig.toNat (64 * i) := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [wd_bit, ← BitVec.getLsbD, ← h, readBuffer_getLsbD _ _ _ _ (by simp only [S_BYTES]; omega), show 80 + (64 * i + k) / 8 = 80 + 8 * i + k / 8 by omega,
    byteAt _ (80 + 8 * i) (k / 8) (by omega) (by omega) (by omega), extractByte_getLsbD, decide_eq_true hk, decide_eq_true (show (64 * i + k) % 8 < 8 by omega)]
  simp only [Bool.true_and]
  congr 1; omega

/-- The row bytes. -/
theorem rob_row : ∀ a < 2, ∀ b < 2, ∀ j < 36, Dig.rob (1280 + 36 * (a + 2 * b) + j) = (row a b).getD j 0 := by decide +kernel

/-- At the head of the loop, `j` slots written. `N`: the signature as a number. -/
structure Lp (s0 : MachineState) (N a b : Nat) (hi : Nat → Nat) (j : Nat) (s : MachineState) : Prop where
  x10 : s.getReg .x10 = BitVec.ofNat 64 (0x30a0 + 32 * j)
  x11 : s.getReg .x11 = 0x3520#64
  x12 : s.getReg .x12 = BitVec.ofNat 64 (0x1ea8 + 8 * j)
  x13 : s.getReg .x13 = BitVec.ofNat 64 (408 + offs a b j)
  x28 : s.getReg .x28 = BitVec.ofNat 64 (RODATA_LO + (1280 + 36 * (a + 2 * b) + j))
  regs : RegsPreserved leafClob s0 s
  mem : MemEqOutside [(0x30a0, 0x3520)] s0 s
  slot : ∀ i < j, SlotAt s (mnodeA i) (val N (15960 + offs a b i) ((row a b).getD i 0) (hi i)) ((row a b).getD i 0)

theorem xor_sh (n : Nat) (hn : n < 2 ^ 64) : (BitVec.ofNat 64 n ^^^ 18446744073709551615#64).toNat % 64 = 63 - n % 64 := by
  rw [show (18446744073709551615#64 : Word) = BitVec.allOnes 64 from rfl, BitVec.xor_allOnes, BitVec.toNat_not, bv_ofNat_toNat_of_lt hn]
  omega

theorem turn {s0 : MachineState} {sig : Sig} {a b j : Nat} {hi : Nat → Nat} {s : MachineState} (hro : RodataAt s0) (hraw : readBuffer s0 80 S_BYTES = sig)
    (ha : a < 2) (hb : b < 2) (hj : j < 36) (hh : s0.getMem (BitVec.ofNat 64 (0x1ea8 + 8 * j)) = BitVec.ofNat 64 (hi j))
    (H : Lp s0 sig.toNat a b hi j s) (hpc : s.pc = PS 15) :
    ∃ t, Steps verifyImage s 36 36 t ∧ Lp s0 sig.toNat a b hi (j + 1) t ∧ t.pc = if j + 1 < 36 then PS 15 else PS 51 := by
  have hk : RODATA_LO = 0xfffa70 := rfl
  have hMB : MEMORY_BYTES = 2 ^ 24 := rfl
  obtain ⟨o1, o2⟩ := (row_ok a ha b hb).1 j hj
  have hB : (row a b).getD j 0 ≤ 19 := (by decide +kernel : ∀ a < 2, ∀ b < 2, ∀ j < 36, (row a b).getD j 0 ≤ 19) a ha b hb j hj
  have get : ∀ n, n < 0x30a0 ∨ 0x3520 ≤ n → n < 2 ^ 64 → s.getMem (BitVec.ofNat 64 n) = s0.getMem (BitVec.ofNat 64 n) := fun n h1 h2 =>
    H.mem _ (by simp only [List.mem_singleton, forall_eq]; rw [bv_ofNat_toNat_of_lt h2]; exact h1)
  have ro : RodataAt s := fun i hi => (get _ (by omega) (by omega)).trans (hro i hi)
  obtain ⟨u, st1, upc, ur, u29, um⟩ := Dig.lbu_ro codeAt_VF_path_slots 15 (w := 0x000e4e83#32) rfl (rd := .x29) (rs := .x28) (off := 0#12) rfl (by decide) s hpc ro
    (a := 1280 + 36 * (a + 2 * b) + j) (by omega) (by rw [H.x28]; exact BitVec.add_zero _)
  rw [rob_row a ha b hb j hj] at u29
  have u10 := (ur .x10 (by decide)).trans H.x10
  have u11 := (ur .x11 (by decide)).trans H.x11
  have u12 := (ur .x12 (by decide)).trans H.x12
  have u13 := (ur .x13 (by decide)).trans H.x13
  have u28 := (ur .x28 (by decide)).trans H.x28
  generalize hBB : (row a b).getD j 0 = B at *
  generalize hP : 408 + offs a b j = P at *
  have hP2 : P ≤ 4432 := by omega
  -- the three words
  have sh : BitVec.ofNat 64 P >>> 6 <<< 3 = BitVec.ofNat 64 (8 * (P / 64)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]; omega
  have wds : ∀ k ≤ 2, u.getMem (BitVec.ofNat 64 (8 * (P / 64)) + BitVec.ofNat 64 (2024 + 8 * k)) = wd sig.toNat (64 * ((15552 + P) / 64) + 64 * k) := fun k hk => by
    rw [um, bv_ofNat_add, get _ (by omega) (by omega), show 8 * (P / 64) + (2024 + 8 * k) = 80 + 8 * (243 + P / 64 + k) by omega, sig_word hraw _ (by omega)]
    congr 2; omega
  have w0 := wds 0 (by decide)
  have w1 := wds 1 (by decide)
  have w2 := wds 2 (by decide)
  have f1 := funnel sig.toNat (15552 + P)
  have f2 := funnel sig.toNat (15552 + P + 64)
  rw [show (15552 + P) % 64 = P % 64 by omega] at f1
  rw [show (15552 + P + 64) % 64 = P % 64 by omega, show 64 * ((15552 + P + 64) / 64) = 64 * ((15552 + P) / 64) + 64 * 1 by omega,
    show 64 * ((15552 + P) / 64) + 64 * 1 + 64 = 64 * ((15552 + P) / 64) + 64 * 2 by omega] at f2
  have hhw : u.getMem (BitVec.ofNat 64 (0x1ea8 + 8 * j)) = BitVec.ofNat 64 (hi j) := (um _).trans ((get _ (by omega) (by omega)).trans hh)
  have l1 := lo_word (N := sig.toNat) (P := 15552 + P) (h := hi j) hB
  have l2 := hi_word (N := sig.toNat) (P := 15552 + P) (h := hi j) hB
  have sP : (BitVec.ofNat 64 P).toNat % 64 = P % 64 := by rw [bv_ofNat_toNat_of_lt (by omega)]
  have sB : (BitVec.ofNat 64 B).toNat % 64 = B := by rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  have xP := xor_sh P (by omega)
  have xB := xor_sh B (by omega)
  rw [show B % 64 = B by omega] at xB
  have st2 := blk a16 (by decide) u upc (by
    simp only [Result.obligs, a16.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, u10, u12, u13, BitVec.reduceToNat, Nat.reduceMod, sh, BitVec.add_zero, and_true]
    have v : ∀ x y w : Nat, (x + y) % w = 0 → x + y + w ≤ 2 ^ 24 → accessValid (BitVec.ofNat 64 x + BitVec.ofNat 64 y) w = true := fun x y w h1 h2 => by
      rw [bv_ofNat_add]; exact accessValid_of_nat _ w (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact h1)
    have v0 : ∀ x w : Nat, x % w = 0 → x + w ≤ 2 ^ 24 → accessValid (BitVec.ofNat 64 x) w = true := fun x w h1 h2 =>
      accessValid_of_nat _ w (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact h1)
    have hne : BitVec.ofNat 64 (0x1ea8 + 8 * j) ≠ BitVec.ofNat 64 (0x30a0 + 32 * j) + 8#64 := fun e => by
      replace e := congrArg BitVec.toNat e; rw [bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at e; omega
    repeat (first | refine ⟨?_, ?_⟩ | exact v _ _ _ (by omega) (by omega) | exact v0 _ _ (by omega) (by omega) | exact hne | (rw [bv_ofNat_toNat_of_lt (by omega)]; omega)))
  set t := a16.res.toState u with ht
  have hA : mnodeA j = 0x30a0 + 32 * j := by unfold mnodeA; omega
  have v10 : u.getReg .x10 = BitVec.ofNat 64 (mnodeA j) := by rw [hA]; exact u10
  have e24 : BitVec.ofNat 64 (mnodeA j) + 24#64 = BitVec.ofNat 64 (mnodeA j + 24) := bv_ofNat_add _ 24
  have e16 : BitVec.ofNat 64 (mnodeA j) + 16#64 = BitVec.ofNat 64 (mnodeA j + 16) := bv_ofNat_add _ 16
  have e8 : BitVec.ofNat 64 (mnodeA j) + 8#64 = BitVec.ofNat 64 (mnodeA j + 8) := bv_ofNat_add _ 8
  have ne : ∀ {x y : Nat}, x < 2 ^ 64 → y < 2 ^ 64 → x ≠ y → BitVec.ofNat 64 x ≠ BitVec.ofNat 64 y := fun h1 h2 h e => h (by
    have := congrArg BitVec.toNat e; rwa [bv_ofNat_toNat_of_lt h1, bv_ofNat_toNat_of_lt h2] at this)
  have tm : ∀ m : Word, (m.toNat < mnodeA j ∨ mnodeA j + 32 ≤ m.toNat) → t.getMem m = s.getMem m := fun m hm => by
    rw [ht, Result.toState_getMem, memEval_eq_of_ne, um]
    intro kv hkv
    simp only [a16.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl <;> simp only [Addr.eval, E.eval, v10, e24, e16, e8, BitVec.add_zero] <;> rintro rfl <;>
      rw [bv_ofNat_toNat_of_lt (by omega)] at hm <;> omega
  have tr : RegsPreserved leafClob u t := SymState.regsPreserved (by decide) u _
  refine ⟨t, Steps.of_eq (st1.trans st2) rfl rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp only [ht, Result.toState_getReg, a16.res, RegFile.get, E.eval, BinOp.eval, u10]
    exact (bv_ofNat_add _ 32).trans (congrArg _ (by omega))
  · simp only [ht, Result.toState_getReg, a16.res, RegFile.get, E.eval, u11]
  · simp only [ht, Result.toState_getReg, a16.res, RegFile.get, E.eval, BinOp.eval, u12]
    exact (bv_ofNat_add _ 8).trans (congrArg _ (by omega))
  · simp only [ht, Result.toState_getReg, a16.res, RegFile.get, E.eval, BinOp.eval, u13, u29]
    rw [show (120#64 : Word) = BitVec.ofNat 64 120 from rfl, bv_ofNat_add]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]; omega
  · simp only [ht, Result.toState_getReg, a16.res, RegFile.get, E.eval, BinOp.eval, u28]
    exact (bv_ofNat_add _ 1).trans (congrArg _ (by omega))
  · exact (H.regs.trans ur (c := leafClob) (fun _ h => h) (by decide)).trans tr (fun _ h => h) (fun _ h => h)
  · intro m hm
    have := hm _ (List.mem_singleton.mpr rfl)
    exact (tm m (by simp only at this; omega)).trans (H.mem m hm)
  · intro i hi
    by_cases hij : i = j
    · subst hij
      rw [hBB, show 15960 + offs a b i = 15552 + P by omega]
      have q0 : BitVec.ofNat 64 (8 * (P / 64)) + 2024#64 = BitVec.ofNat 64 (8 * (P / 64)) + BitVec.ofNat 64 (2024 + 8 * 0) := rfl
      have q1 : BitVec.ofNat 64 (8 * (P / 64)) + 2032#64 = BitVec.ofNat 64 (8 * (P / 64)) + BitVec.ofNat 64 (2024 + 8 * 1) := rfl
      have q2 : BitVec.ofNat 64 (8 * (P / 64)) + 2040#64 = BitVec.ofNat 64 (8 * (P / 64)) + BitVec.ofNat 64 (2024 + 8 * 2) := rfl
      refine ⟨?_, ?_, ?_⟩ <;> simp only [ht, Result.toState_getMem, a16.res, memEval, Addr.eval, E.eval, v10, e24, e16, e8, BitVec.add_zero]
      · rw [if_neg (ne (by omega) (by omega) (by omega)), if_neg (ne (by omega) (by omega) (by omega)), if_pos trivial, ← l1, ← f1]
        simp only [BinOp.eval, u13, u29, BitVec.reduceToNat, Nat.reduceMod, sh, q0, q1, w0, w1, sP, sB, xP, Nat.mul_zero, Nat.add_zero, Nat.mul_one]
      · rw [if_neg (ne (by omega) (by omega) (by omega)), if_neg (ne (by omega) (by omega) (by omega)), if_neg (ne (by omega) (by omega) (by omega)), if_pos trivial, ← l2, ← f1, ← f2]
        simp only [BinOp.eval, UnOp.eval, LoadKind.fromWord, StoreKind.merge, u12, u13, u29, hhw, BitVec.reduceToNat, Nat.reduceMod, sh, q0, q1, q2, w0, w1, w2, sP, sB, xP, xB, Nat.mul_zero, Nat.add_zero, Nat.mul_one]
        exact merge_b7_eq _ _
      · rw [if_pos trivial]
        simp only [BinOp.eval, u29, sB]
        exact (by decide : ∀ B ≤ 19, (1#64 : Word) <<< B + 18446744073709551615#64 = BitVec.ofNat 64 (2 ^ B - 1)) B hB
    · have h := H.slot i (by omega)
      have hAi : mnodeA i = 0x30a0 + 32 * i := by unfold mnodeA; omega
      refine ⟨(tm _ ?_).trans h.lo, (tm _ ?_).trans h.hi, (tm _ ?_).trans h.mask⟩ <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
  · simp only [ht, Result.toState_pc, a16.res, E.eval, BinOp.eval, CmpOp.eval, u10, u11]
    clear * - hj; revert j; decide

/-- The whole loop. -/
theorem loop {s0 : MachineState} {sig : Sig} {a b : Nat} {hi : Nat → Nat} (hro : RodataAt s0) (hraw : readBuffer s0 80 S_BYTES = sig) (ha : a < 2) (hb : b < 2)
    (hh : ∀ j < 36, s0.getMem (BitVec.ofNat 64 (0x1ea8 + 8 * j)) = BitVec.ofNat 64 (hi j)) :
    ∀ (n j : Nat) (s : MachineState), j + (n + 1) = 36 → Lp s0 sig.toNat a b hi j s → s.pc = PS 15 →
      ∃ t, Steps verifyImage s (36 * (n + 1)) (36 * (n + 1)) t ∧ Lp s0 sig.toNat a b hi 36 t ∧ t.pc = PS 51
  | 0, j, s, hj, H, hpc => by
    obtain ⟨t, st, h1, h2⟩ := turn hro hraw ha hb (by omega) (hh j (by omega)) H hpc
    rw [if_neg (by omega)] at h2
    rw [show j + 1 = 36 by omega] at h1
    exact ⟨t, st, h1, h2⟩
  | n + 1, j, s, hj, H, hpc => by
    obtain ⟨t, st, h1, h2⟩ := turn hro hraw ha hb (by omega) (hh j (by omega)) H hpc
    rw [if_pos (by omega)] at h2
    obtain ⟨u, st', h3, h4⟩ := loop hro hraw ha hb hh n (j + 1) t (by omega) h1 h2
    exact ⟨u, (st.trans st').of_eq (by omega) (by omega), h3, h4⟩

/-- Bits of the stream, as bits of the signature. -/
theorem cut_eq (sig : Sig) (o n : Nat) (h : o + n ≤ 4116) : sig.toNat / 2 ^ (15960 + o) % 2 ^ n = ((sig.extractLsb' OFF_STREAM STREAM_BITS).extractLsb' o n).toNat := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_shiftRight,
    Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases hi : i < n
  · rw [decide_eq_true hi, decide_eq_true (show o + i < STREAM_BITS by simp only [STREAM_BITS]; omega), Bool.true_and, Bool.true_and, Bool.true_and]
    congr 1; simp only [OFF_STREAM, N_CHAINS]; omega
  · rw [decide_eq_false hi, Bool.false_and, Bool.false_and]

/-- `sltiu`, then `bne`. -/
theorem slt_ne {x c : Nat} {A B : Word} (hx : x < 2 ^ 64) (hc : c < 2 ^ 64) :
    (if ((if (BitVec.ofNat 64 x).ult (BitVec.ofNat 64 c) then 1#64 else 0#64) != 0#64) = true then A else B) = if x < c then A else B := by
  rw [bv_ult_eq, bv_ofNat_toNat_of_lt hx, bv_ofNat_toNat_of_lt hc]
  by_cases h : x < c
  · rw [decide_eq_true h, if_pos h]; rfl
  · rw [decide_eq_false h, if_neg h]; rfl

theorem stream_bit {sig : Sig} {p : ParsedSig} (h : decodeSig sig = some p) : p.stream = sig.extractLsb' OFF_STREAM STREAM_BITS := by
  unfold decodeSig at h
  split at h
  · cases h
  · rw [← Option.some.inj h]

/-- Low 4 bits of signature byte `2509` (`0xa1d` = `2589` in memory) equal bits `4112..4115` of `p.stream`. -/
theorem nib_eq {s : MachineState} {sig : Sig} {p : ParsedSig} (hraw : readBuffer s 80 S_BYTES = sig) (hdec : decodeSig sig = some p) :
    (extractByte (s.getMem 2584#64) 5).zeroExtend 64 &&& 15#64 = BitVec.ofNat 64 (p.stream.extractLsb' 4112 4).toNat := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_and, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
    show (BitVec.ofNat 64 (p.stream.extractLsb' 4112 4).toNat).getLsbD i = (decide (i < 64) && (p.stream.extractLsb' 4112 4).getLsbD i) by
      rw [BitVec.getLsbD_ofNat, BitVec.testBit_toNat],
    BitVec.getLsbD_extractLsb', stream_bit hdec, BitVec.getLsbD_extractLsb', ← hraw,
    show (15#64 : Word).getLsbD i = decide (i < 4) by revert i hi; decide]
  by_cases h4 : i < 4
  · rw [decide_eq_true h4, decide_eq_true (show 4112 + i < STREAM_BITS by unfold STREAM_BITS; omega),
      decide_eq_true hi, Bool.true_and, Bool.and_true, Bool.true_and, Bool.true_and,
      readBuffer_getLsbD s 80 S_BYTES (OFF_STREAM + (4112 + i)) (by unfold OFF_STREAM N_CHAINS S_BYTES; omega),
      show 80 + (OFF_STREAM + (4112 + i)) / 8 = 2584 + 5 by unfold OFF_STREAM N_CHAINS; omega,
      show (OFF_STREAM + (4112 + i)) % 8 = i by unfold OFF_STREAM N_CHAINS; omega,
      byteAt s 2584 5 (by decide) (by decide) (by decide), extractByte_getLsbD, decide_eq_true (show i < 8 by omega),
      Bool.true_and, Bool.true_and]
  · simp [h4]

theorem stream_lt_4115_iff (p : ParsedSig) : p.stream.toNat < 2 ^ 4115 ↔ (p.stream.extractLsb' 4112 4).toNat / 8 = 0 := by
  have hlt : p.stream.toNat < 2 ^ 4116 := p.stream.isLt
  have hpow : 16 * 2 ^ 4112 = 2 ^ 4116 := by rw [show (16 : Nat) = 2 ^ 4 from rfl, ← Nat.pow_add]
  have h1 : (p.stream.extractLsb' 4112 4).toNat = p.stream.toNat / 2 ^ 4112 := by
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt]
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 4112), hpow]; exact hlt
  rw [h1, Nat.div_div_eq_div_mul, show (2 ^ 4112 : Nat) * 8 = 2 ^ 4115 by rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_add], Nat.div_eq_zero_iff]
  have hp : 0 < 2 ^ 4115 := Nat.two_pow_pos 4115
  omega

theorem nonHi_1_eq (q : HTPos) (p : ParsedSig) (h1 : shallow 1 q.lf1.val = 1) :
    nonHi q p 1 = (p.stream.extractLsb' 4112 4).toNat / 2 ^ (if shallow 3 q.lf3.val = 1 then 0 else 3) % 2 := by
  have hsh := sh_lt 3 q.lf3.val
  have ho : slotOff q 36 = 4115 - 3 * shallow 3 q.lf3.val := by
    rw [slotOff_eq, (row_ok _ (sh_lt _ _) _ hsh).2, h1]
  unfold nonHi
  rw [if_pos ⟨rfl, h1⟩, show N_MERKLE = 36 from rfl, ho, BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat,
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have hlt : p.stream.toNat < 2 ^ 4116 := p.stream.isLt
  have hpow : 16 * 2 ^ 4112 = 2 ^ 4116 := by rw [show (16 : Nat) = 2 ^ 4 from rfl, ← Nat.pow_add]
  have hq : p.stream.toNat / 2 ^ 4112 < 16 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 4112)).mpr (hpow.symm ▸ hlt)
  rw [Nat.mod_eq_of_lt hq, Nat.div_div_eq_div_mul]
  split_ifs with h3
  · rw [h3]; simp
  · have h30 : shallow 3 q.lf3.val = 0 := by omega
    rw [h30, show (2 ^ 4112 : Nat) * 2 ^ 3 = 2 ^ 4115 by rw [← Nat.pow_add]]

theorem nonHi_3_eq (q : HTPos) (p : ParsedSig) (h3 : shallow 3 q.lf3.val = 1) :
    nonHi q p 3 = (p.stream.extractLsb' 4112 4).toNat / 2 % 4 := by
  have hsh := sh_lt 1 q.lf1.val
  have ho : slotOff q 36 + shallow 1 q.lf1.val = 4113 := by
    rw [slotOff_eq, (row_ok _ hsh _ (sh_lt _ _)).2, h3]; omega
  unfold nonHi
  rw [if_neg (fun h => by cases h.1), if_pos ⟨rfl, h3⟩, show N_MERKLE = 36 from rfl, ho, BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat,
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have hlt : p.stream.toNat < 2 ^ 4116 := p.stream.isLt
  have hpow : 16 * 2 ^ 4112 = 2 ^ 4116 := by rw [show (16 : Nat) = 2 ^ 4 from rfl, ← Nat.pow_add]
  have hq : p.stream.toNat / 2 ^ 4112 < 16 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 4112)).mpr (hpow.symm ▸ hlt)
  rw [Nat.mod_eq_of_lt hq, Nat.div_div_eq_div_mul, (Nat.pow_succ 2 4112).symm]

theorem padOK_iff (q : HTPos) (p : ParsedSig) (hp : Encodable p) :
    padOK q p = true ↔
      (shallow 3 q.lf3.val = 1 → (p.stream.extractLsb' 4112 4).toNat / 8 = 0) ∧
      (shallow 1 q.lf1.val = 1 → p.non 1 + 6 * nonHi q p 1 < 7) ∧
      (shallow 3 q.lf3.val = 1 → p.non 3 + 5 * nonHi q p 3 < 12) := by
  have hsh1 := sh_lt 1 q.lf1.val
  have hsh3 := sh_lt 3 q.lf3.val
  have hnon1 : p.non 1 < 6 := by have := hp.2.1 ⟨1, by decide⟩; simpa [ParsedSig.non, mNonce] using this
  have hnon3 : p.non 3 < 5 := by have := hp.2.1 ⟨3, by decide⟩; simpa [ParsedSig.non, mNonce] using this
  have ho : slotOff q N_MERKLE + extraNonceBits q = 4116 - shallow 3 q.lf3.val := by
    rw [show N_MERKLE = 36 from rfl, slotOff_eq, (row_ok _ hsh1 _ hsh3).2, extraNonceBits]; omega
  have hlim1 : nonLim q 1 = if shallow 1 q.lf1.val = 1 then 7 else 6 := by
    unfold nonLim; simp [HTPos.leafAt, mNonceSh, mNonce]
  have hlim3 : nonLim q 3 = if shallow 3 q.lf3.val = 1 then 12 else 5 := by
    unfold nonLim; simp [HTPos.leafAt, mNonceSh, mNonce]
  have hnf1 : nonFull q p 1 = p.non 1 + 6 * nonHi q p 1 := rfl
  have hnf3 : nonFull q p 3 = p.non 3 + 5 * nonHi q p 3 := rfl
  unfold padOK
  rw [decide_eq_true_eq, ho, hlim1, hlim3, hnf1, hnf3]
  constructor
  · rintro ⟨hs, h1, h3⟩
    refine ⟨fun hb => ?_, fun ha => ?_, fun hb => ?_⟩
    · rw [hb] at hs; exact (stream_lt_4115_iff p).mp hs
    · rwa [if_pos ha] at h1
    · rwa [if_pos hb] at h3
  · rintro ⟨hs, h1, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · by_cases hb : shallow 3 q.lf3.val = 1
      · rw [hb]; exact (stream_lt_4115_iff p).mpr (hs hb)
      · have hb0 : shallow 3 q.lf3.val = 0 := by omega
        rw [hb0]; exact p.stream.isLt
    · by_cases ha : shallow 1 q.lf1.val = 1
      · rw [if_pos ha]; exact h1 ha
      · rw [if_neg ha, nonHi, if_neg (by omega), if_neg (by omega)]; omega
    · by_cases hb : shallow 3 q.lf3.val = 1
      · rw [if_pos hb]; exact h3 hb
      · rw [if_neg hb, nonHi, if_neg (by omega), if_neg (by omega)]; omega

theorem sigFull_of_mem {s t : MachineState} {q : HTPos} {p : ParsedSig} (hs : SigInMem s p)
    (hm : MemEqOutside [(0x1a28, 0x1a40), (0x30a0, 0x3520)] s t)
    (h1 : t.getMem 0x1a28#64 = BitVec.ofNat 64 (nonFull q p 1))
    (h3 : t.getMem 0x1a38#64 = BitVec.ofNat 64 (nonFull q p 3))
    (h2 : t.getMem 0x1a30#64 = s.getMem 0x1a30#64) : SigFullInMem t q p := by
  have keep : ∀ a : Word, (a.toNat < 0x1a28 ∨ 0x1a40 ≤ a.toNat) → (a.toNat < 0x30a0 ∨ 0x3520 ≤ a.toNat) → t.getMem a = s.getMem a := fun a ha1 ha2 =>
    hm a fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> assumption
  have hnf0 : nonFull q p 0 = p.non 0 := by unfold nonFull nonHi; simp [mNonce]
  have hnf2 : nonFull q p 2 = p.non 2 := by unfold nonFull nonHi; simp [mNonce]
  refine ⟨(keep _ (by decide) (by decide)).trans hs.r0, (keep _ (by decide) (by decide)).trans hs.r1,
    fun l => (keep _ (by rw [show ADDR_CTRS = BitVec.ofNat 64 0x1070 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)
      (by rw [show ADDR_CTRS = BitVec.ofNat 64 0x1070 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hs.ctr l),
    ⟨(keep _ (by decide) (by decide)).trans hs.top.1, (keep _ (by decide) (by decide)).trans hs.top.2⟩,
    fun l hl => ⟨(keep _ (by rw [show ADDR_CARRY = BitVec.ofNat 64 0x1090 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)
        (by rw [show ADDR_CARRY = BitVec.ofNat 64 0x1090 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hs.carried l hl).1,
      (keep _ (by rw [show ADDR_CARRY = BitVec.ofNat 64 0x1090 from rfl, bv_ofNat_add, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)
        (by rw [show ADDR_CARRY = BitVec.ofNat 64 0x1090 from rfl, bv_ofNat_add, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hs.carried l hl).2⟩,
    fun i hi => ⟨(keep _ (by rw [bv_ofNat_toNat_of_lt (by unfold slotA; omega)]; unfold slotA; omega)
        (by rw [bv_ofNat_toNat_of_lt (by unfold slotA; omega)]; unfold slotA; omega)).trans (hs.chains i hi).1,
      (keep _ (by rw [bv_ofNat_add, bv_ofNat_toNat_of_lt (by unfold slotA; omega)]; unfold slotA; omega)
        (by rw [bv_ofNat_add, bv_ofNat_toNat_of_lt (by unfold slotA; omega)]; unfold slotA; omega)).trans (hs.chains i hi).2.1,
      (keep _ (by rw [bv_ofNat_add, bv_ofNat_toNat_of_lt (by unfold slotA; omega)]; unfold slotA; omega)
        (by rw [bv_ofNat_add, bv_ofNat_toNat_of_lt (by unfold slotA; omega)]; unfold slotA; omega)).trans (hs.chains i hi).2.2⟩,
    fun j hj => ?_,
    fun j => (keep _ (by have hj := j.isLt; unfold N_MERKLE at hj; rw [show ADDR_SMALL_DIGS = BitVec.ofNat 64 0x1a00 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)
      (by have hj := j.isLt; unfold N_MERKLE at hj; rw [show ADDR_SMALL_DIGS = BitVec.ofNat 64 0x1a00 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hs.hi j)⟩
  interval_cases j
  · exact (keep _ (by decide) (by decide)).trans ((hs.nonce 0 (by decide)).trans (by rw [hnf0]; rfl))
  · exact h1
  · exact h2.trans ((hs.nonce 2 (by decide)).trans (by rw [hnf2]; rfl))
  · exact h3
  · exact (keep _ (by decide) (by decide)).trans (hs.nonce 4 (by decide))

end ShrincsGolfCandidate.S2769.Machine.PathP

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers PathP

set_option maxRecDepth 8000

theorem pathSlots_spec : PathSpec := by
  intro s sig p gd hpc hgp htp hro hraw hdec hp hsig hdg
  set q := gd.pos with hq
  have h1 : s.getMem 4336#64 = BitVec.ofNat 64 q.lf1.val := hdg.leaf 1 (by decide)
  have h3 : s.getMem 4352#64 = BitVec.ofNat 64 q.lf3.val := hdg.leaf 3 (by decide)
  have b1 : q.lf1.val < 992 := q.lf1.isLt
  have b3 : q.lf3.val < 412 := q.lf3.isLt
  have s1 : shallow 1 q.lf1.val = if q.lf1.val < 960 then 0 else 1 := by unfold shallow; simp only [htDeep]; split_ifs <;> omega
  have s3 : shallow 3 q.lf3.val = if q.lf3.val < 312 then 0 else 1 := by unfold shallow; simp only [htDeep]; split_ifs <;> omega
  have hnon1_lt : p.non 1 < 6 := by have := hp.2.1 ⟨1, by decide⟩; simpa [ParsedSig.non, mNonce] using this
  have hnon3_lt : p.non 3 < 5 := by have := hp.2.1 ⟨3, by decide⟩; simpa [ParsedSig.non, mNonce] using this
  have hh : ∀ j < 36, s.getMem (BitVec.ofNat 64 (0x1ea8 + 8 * j)) = BitVec.ofNat 64 (if h : j < N_MERKLE then p.hi ⟨j, h⟩ else 0) := fun j hj => by
    rw [dif_pos hj, ← hsig.hi ⟨j, hj⟩, show ADDR_SMALL_DIGS = BitVec.ofNat 64 0x1a00 from rfl, bv_ofNat_add]
    congr 2; simp only; omega
  -- from `PS 51` (`padOK` and shallow-leaf nonce updates)
  have tail : ∀ t : MachineState, t.pc = PS 51 → Lp s sig.toNat (shallow 1 q.lf1.val) (shallow 3 q.lf3.val) (fun j => if h : j < N_MERKLE then p.hi ⟨j, h⟩ else 0) 36 t →
      SlotsInMem t q p →
      ∃ u k, k ≤ 35 ∧ Steps verifyImage t k k u ∧
        if padOK q p then Ret s u leafClob [(0x1a28, 0x1a40), (0x30a0, 0x3520)] ∧ SlotsInMem u q p ∧ SigFullInMem u q p else u.pc = 0x10f0#64 := by
    intro t tpc L hsl
    have tgp : t.getReg .x3 = 0x1000#64 := (L.regs .x3 (by decide)).trans hgp
    have tmem_lo : ∀ a : Word, a.toNat < 0x30a0 → t.getMem a = s.getMem a := fun a ha =>
      L.mem a fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact .inl ha
    have t1 : t.getMem 4336#64 = BitVec.ofNat 64 q.lf1.val := (tmem_lo _ (by decide)).trans h1
    have t3 : t.getMem 4352#64 = BitVec.ofNat 64 q.lf3.val := (tmem_lo _ (by decide)).trans h3
    have tn1 : t.getMem 0x1a28#64 = BitVec.ofNat 64 (p.non 1) := (tmem_lo _ (by decide)).trans (hsig.nonce 1 (by decide))
    have tn2 : t.getMem 0x1a30#64 = s.getMem 0x1a30#64 := tmem_lo _ (by decide)
    have tn3 : t.getMem 0x1a38#64 = BitVec.ofNat 64 (p.non 3) := (tmem_lo _ (by decide)).trans (hsig.nonce 3 (by decide))
    have traw : readBuffer t 80 S_BYTES = sig := by
      rw [← hraw]; apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [readBuffer_getLsbD t 80 S_BYTES i hi, readBuffer_getLsbD s 80 S_BYTES i hi]; unfold MachineState.getByte
      rw [tmem_lo _ (by rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by unfold S_BYTES at hi; omega)]; unfold S_BYTES at hi; omega)]
    have hnib := nib_eq traw hdec
    set nib := (p.stream.extractLsb' 4112 4).toNat with hnib_def
    have hnib_lt : nib < 16 := (p.stream.extractLsb' 4112 4).isLt
    have st51 := blk a51 (by decide) t tpc (by simp only [Result.obligs, a51.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, tgp]; decide)
    set u1 := a51.res.toState t with hu1
    have u1r : RegsPreserved leafClob s u1 := L.regs.trans (SymState.regsPreserved (clob := [.x5, .x6, .x7]) (by decide) t _) (fun _ h => h) (by decide)
    have u1m : ∀ a, u1.getMem a = t.getMem a := fun _ => rfl
    have slots_eq : ∀ {st1 st2}, (∀ a, st2.getMem a = st1.getMem a) → SlotsInMem st1 q p → SlotsInMem st2 q p :=
      fun hm hs j hj => ⟨(hm _).trans (hs j hj).lo, (hm _).trans (hs j hj).hi, (hm _).trans (hs j hj).mask⟩
    have mem_eq_out : ∀ {st1 st2}, (∀ a, st2.getMem a = st1.getMem a) → MemEqOutside [(0x1a28, 0x1a40), (0x30a0, 0x3520)] s st1 →
        MemEqOutside [(0x1a28, 0x1a40), (0x30a0, 0x3520)] s st2 := fun hm ho a ha => (hm a).trans (ho a ha)
    have u1_5 : u1.getReg .x5 = BitVec.ofNat 64 nib := by
      rw [← hnib]; simp only [hu1, Result.toState_getReg, a51.res, RegFile.get, E.eval, BinOp.eval, UnOp.eval, LoadKind.fromWord, tgp]; rfl
    have u1_7 : u1.getReg .x7 = (if (BitVec.ofNat 64 q.lf3.val).ult (BitVec.ofNat 64 312) then 1#64 else 0#64) := by
      simp only [hu1, Result.toState_getReg, a51.res, RegFile.get, E.eval, BinOp.eval, tgp, show (4096#64 + 256#64 : Word) = 4352#64 from rfl, t3]; rfl
    have u1_13 : u1.getReg .x13 = BitVec.ofNat 64 (408 + offs (shallow 1 q.lf1.val) (shallow 3 q.lf3.val) 36) :=
      ((SymState.regsPreserved (clob := [.x5, .x6, .x7]) (by decide) t _) .x13 (by decide)).trans L.x13
    have u1_pc : u1.pc = if q.lf1.val < 960 then PS 69 else PS 58 := by
      have hp0 : u1.pc = if ((if (t.getMem 4336#64).ult (BitVec.ofNat 64 960) then 1#64 else 0#64) != 0#64) = true then PS 69 else PS 58 := by
        simp only [hu1, Result.toState_pc, a51.res, E.eval, CmpOp.eval, BinOp.eval, tgp]; rfl
      rw [hp0, t1, slt_ne (by omega) (by decide)]
    clear hu1; clear_value u1
    -- helper: finish at PS 84 (fail)
    have go84 : ∀ w : MachineState, w.pc = PS 84 → ∃ u, Steps verifyImage w 1 1 u ∧ u.pc = 0x10f0#64 := fun w wpc =>
      ⟨a84.res.toState w, blk a84 (by decide) w wpc (by simp [Result.obligs, a84.res, Oblig.all]), rfl⟩
    -- helper: finish at PS 69 (after layer-1 check passed)
    have go69 : ∀ w : MachineState, w.pc = PS 69 → w.getReg .x5 = BitVec.ofNat 64 nib →
        w.getReg .x7 = (if (BitVec.ofNat 64 q.lf3.val).ult (BitVec.ofNat 64 312) then 1#64 else 0#64) →
        RegsPreserved leafClob s w → MemEqOutside [(0x1a28, 0x1a40), (0x30a0, 0x3520)] s w →
        SlotsInMem w q p → w.getMem 0x1a28#64 = BitVec.ofNat 64 (nonFull q p 1) →
        w.getMem 0x1a30#64 = s.getMem 0x1a30#64 → w.getMem 0x1a38#64 = BitVec.ofNat 64 (p.non 3) →
        (shallow 1 q.lf1.val = 1 → p.non 1 + 6 * nonHi q p 1 < 7) →
        ∃ u k, k ≤ 16 ∧ Steps verifyImage w k k u ∧
          if padOK q p then Ret s u leafClob [(0x1a28, 0x1a40), (0x30a0, 0x3520)] ∧ SlotsInMem u q p ∧ SigFullInMem u q p else u.pc = 0x10f0#64 := by
      intro w wpc w5 w7 wr wm wsl wn1 wn2 wn3 hok1
      have st69 := blk a69 (by decide) w wpc (by simp [Result.obligs, a69.res, Oblig.all])
      set w1 := a69.res.toState w
      have w1r : RegsPreserved leafClob s w1 := wr.trans (SymState.regsPreserved (clob := []) (by decide) w _) (fun _ h => h) (by decide)
      have w1m : ∀ a, w1.getMem a = w.getMem a := fun _ => rfl
      have w1_5 : w1.getReg .x5 = BitVec.ofNat 64 nib := w5
      have w1_pc : w1.pc = if q.lf3.val < 312 then PS 83 else PS 70 := by
        have hp0 : w1.pc = if (w.getReg .x7 != 0#64) = true then PS 83 else PS 70 := rfl
        rw [hp0, w7, slt_ne (by omega) (by decide)]
      clear_value w1
      by_cases h3lt : q.lf3.val < 312
      · rw [if_pos h3lt] at w1_pc s3
        have hpad : padOK q p = true := (padOK_iff q p hp).mpr ⟨by omega, hok1, by omega⟩
        have hnf3 : nonFull q p 3 = p.non 3 := by unfold nonFull nonHi; rw [if_neg (fun h => by cases h.1), if_neg (by omega)]; omega
        have st83 := blk a83 (by decide) w1 w1_pc (by simp [Result.obligs, a83.res, Oblig.all])
        have w1f_r : RegsPreserved leafClob s (a83.res.toState w1) := w1r.trans (SymState.regsPreserved (clob := []) (by decide) w1 _) (fun _ h => h) (by decide)
        have w1f_m : ∀ a, (a83.res.toState w1).getMem a = w.getMem a := fun a => w1m a
        refine ⟨a83.res.toState w1, 2, by decide, st69.trans st83, ?_⟩
        rw [if_pos hpad]
        exact ⟨⟨by change w1.getReg .x1 &&& ~~~1#64 = _; rw [w1r .x1 (by decide)], w1f_r, mem_eq_out w1f_m wm⟩, slots_eq w1f_m wsl,
          sigFull_of_mem hsig (mem_eq_out w1f_m wm) ((w1f_m _).trans wn1) ((w1f_m _).trans (wn3.trans (by rw [hnf3]))) ((w1f_m _).trans wn2)⟩
      · rw [if_neg h3lt] at w1_pc s3
        have st70 := blk a70 (by decide) w1 w1_pc (by simp [Result.obligs, a70.res, Oblig.all])
        set w2 := a70.res.toState w1
        have w2r : RegsPreserved leafClob s w2 := w1r.trans (SymState.regsPreserved (clob := [.x28]) (by decide) w1 _) (fun _ h => h) (by decide)
        have w2m : ∀ a, w2.getMem a = w.getMem a := fun a => w1m a
        have w2_5 : w2.getReg .x5 = BitVec.ofNat 64 nib := ((SymState.regsPreserved (clob := [.x28]) (by decide) w1 _) .x5 (by decide)).trans w1_5
        have w2_pc : w2.pc = if nib / 8 ≠ 0 then PS 84 else PS 72 := by
          have hp0 : w2.pc = if (w1.getReg .x5 >>> 3 != 0#64) = true then PS 84 else PS 72 := rfl
          have hsh : BitVec.ofNat 64 nib >>> 3 = BitVec.ofNat 64 (nib / 8) := bv_shr_ofNat_eq nib 3 (by omega)
          rw [hp0, w1_5, hsh]
          by_cases hz : nib / 8 ≠ 0
          · rw [if_pos hz, if_pos (bne_iff_ne.mpr (by intro e; exact hz (by have := congrArg BitVec.toNat e; rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact this)))]
          · rw [if_neg hz, show nib / 8 = 0 by omega]; rfl
        clear_value w2
        by_cases hbit3 : nib / 8 ≠ 0
        · rw [if_pos hbit3] at w2_pc
          have hpad : padOK q p = false := Bool.eq_false_iff.mpr fun h => hbit3 (((padOK_iff q p hp).mp h).1 s3)
          obtain ⟨u, st84, upc⟩ := go84 w2 w2_pc
          refine ⟨u, 4, by decide, (st69.trans st70).trans st84, ?_⟩
          rw [hpad]; exact upc
        · push_neg at hbit3
          rw [if_neg (show ¬(nib / 8 ≠ 0) by omega)] at w2_pc
          have st72 := blk a72 (by decide) w2 w2_pc (by simp [Result.obligs, a72.res, Oblig.all])
          set w3 := a72.res.toState w2
          have w3r : RegsPreserved leafClob s w3 := w2r.trans (SymState.regsPreserved (clob := [.x29]) (by decide) w2 _) (fun _ h => h) (by decide)
          have w3m : ∀ a, w3.getMem a = w.getMem a := fun a => w2m a
          have hnh3 : nonHi q p 3 = nib / 2 % 4 := nonHi_3_eq q p s3
          have hw3_29 : w3.getReg .x29 = BitVec.ofNat 64 (nonHi q p 3) := by
            have h0 : w3.getReg .x29 = (w2.getReg .x5 >>> 1) &&& 3#64 := rfl
            rw [h0, w2_5, bv_shr_ofNat_eq nib 1 (by omega), show (3#64 : Word) = BitVec.ofNat 64 (2 ^ 2 - 1) from rfl,
              bv_and_mask_eq _ 2 (by decide), bv_ofNat_toNat_of_lt (by omega), hnh3]; rfl
          have w3_pc : w3.pc = if nonHi q p 3 = 0 then PS 83 else PS 75 := by
            have hp0 : w3.pc = if ((w2.getReg .x5 >>> 1 &&& 3#64) == 0#64) = true then PS 83 else PS 75 := rfl
            have h0 : (w2.getReg .x5 >>> 1) &&& 3#64 = BitVec.ofNat 64 (nonHi q p 3) := hw3_29
            rw [hp0, h0]
            by_cases hz : nonHi q p 3 = 0
            · rw [if_pos hz, hz]; rfl
            · rw [if_neg hz, if_neg (by simp only [beq_iff_eq]; intro e; exact hz (by have := congrArg BitVec.toNat e; rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact this))]
          clear_value w3
          by_cases hz3 : nonHi q p 3 = 0
          · rw [if_pos hz3] at w3_pc
            have hpad : padOK q p = true := (padOK_iff q p hp).mpr ⟨fun _ => hbit3, hok1, fun _ => by omega⟩
            have hnf3 : nonFull q p 3 = p.non 3 := by unfold nonFull; rw [hz3]; omega
            have st83 := blk a83 (by decide) w3 w3_pc (by simp [Result.obligs, a83.res, Oblig.all])
            have w3f_r : RegsPreserved leafClob s (a83.res.toState w3) := w3r.trans (SymState.regsPreserved (clob := []) (by decide) w3 _) (fun _ h => h) (by decide)
            have w3f_m : ∀ a, (a83.res.toState w3).getMem a = w.getMem a := fun a => w3m a
            refine ⟨a83.res.toState w3, 7, by decide, ((st69.trans st70).trans st72).trans st83, ?_⟩
            rw [if_pos hpad]
            exact ⟨⟨by change w3.getReg .x1 &&& ~~~1#64 = _; rw [w3r .x1 (by decide)], w3f_r, mem_eq_out w3f_m wm⟩, slots_eq w3f_m wsl,
              sigFull_of_mem hsig (mem_eq_out w3f_m wm) ((w3f_m _).trans wn1) ((w3f_m _).trans (wn3.trans (by rw [hnf3]))) ((w3f_m _).trans wn2)⟩
          · rw [if_neg hz3] at w3_pc
            have st75 := blk a75 (by decide) w3 w3_pc (by simp [Result.obligs, a75.res, Oblig.all])
            set w4 := a75.res.toState w3
            have w4r : RegsPreserved leafClob s w4 := w3r.trans (SymState.regsPreserved (clob := [.x28, .x29, .x30, .x31]) (by decide) w3 _) (fun _ h => h) (by decide)
            have w4m : ∀ a, w4.getMem a = w.getMem a := fun a => w3m a
            have h31_eq : w4.getReg .x31 = BitVec.ofNat 64 (nonFull q p 3) := by
              have h0 : w4.getReg .x31 = w3.getMem 0x1a38#64 + (w3.getReg .x29 + (w3.getReg .x29 <<< 2)) := rfl
              rw [h0, w3m, wn3, hw3_29, bv_shl_ofNat_eq (nonHi q p 3) 2 (by decide) (by omega), bv_ofNat_add, bv_ofNat_add]
              congr 1; unfold nonFull; simp [mNonce]; omega
            have h4_30 : w4.getReg .x30 = 0x2000#64 := rfl
            have w4_pc : w4.pc = if p.non 3 + 5 * nonHi q p 3 < 12 then PS 82 else PS 84 := by
              have hp0 : w4.pc = if (!(w4.getReg .x31).ult 12#64) = true then PS 84 else PS 82 := by
                simp only [w4, Result.toState_pc, a75.res, E.eval, CmpOp.eval, BinOp.eval]; rfl
              rw [hp0, h31_eq, bv_ult_eq, bv_ofNat_toNat_of_lt (by unfold nonFull; simp [mNonce]; omega),
                show (12#64 : Word).toNat = 12 from rfl]
              unfold nonFull; simp only [mNonce]
              by_cases hlt : p.non 3 + 5 * nonHi q p 3 < 12 <;> simp [hlt]
            clear_value w4
            by_cases hok3 : p.non 3 + 5 * nonHi q p 3 < 12
            · rw [if_pos hok3] at w4_pc
              have hpad : padOK q p = true := (padOK_iff q p hp).mpr ⟨fun _ => hbit3, hok1, fun _ => hok3⟩
              have st82 := blk a82 (by decide) w4 w4_pc (by simp [Result.obligs, a82.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h4_30]; decide)
              set w5s := a82.res.toState w4
              have w5r : RegsPreserved leafClob s w5s := w4r.trans (SymState.regsPreserved (clob := []) (by decide) w4 _) (fun _ h => h) (by decide)
              have w5m : ∀ a, w5s.getMem a = if a = 0x1a38#64 then BitVec.ofNat 64 (nonFull q p 3) else w.getMem a := fun a => by
                simp only [w5s, Result.toState_getMem, a82.res, memEval, Addr.eval, E.eval, h4_30, h31_eq]; rw [← w4m a]; rfl
              have w5_pc : w5s.pc = PS 83 := rfl
              clear_value w5s
              have w5out : MemEqOutside [(0x1a28, 0x1a40), (0x30a0, 0x3520)] s w5s := fun a ha => by
                have h1a := ha (0x1a28, 0x1a40) (by simp)
                rw [w5m, if_neg (by rintro rfl; simp at h1a)]; exact wm a ha
              have w5sl : SlotsInMem w5s q p := fun j hj => by
                have hA : mnodeA j = 0x30a0 + 32 * j := by unfold mnodeA; omega
                have hne : ∀ d < 32, BitVec.ofNat 64 (mnodeA j + d) ≠ 0x1a38#64 := fun d hd e => by
                  have := congrArg BitVec.toNat e; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
                exact ⟨by rw [w5m, if_neg (by simpa using hne 0 (by decide))]; exact (wsl j hj).lo,
                  by rw [w5m, if_neg (hne 8 (by decide))]; exact (wsl j hj).hi,
                  by rw [w5m, if_neg (hne 24 (by decide))]; exact (wsl j hj).mask⟩
              have st83 := blk a83 (by decide) w5s w5_pc (by simp [Result.obligs, a83.res, Oblig.all])
              have w5f_r : RegsPreserved leafClob s (a83.res.toState w5s) := w5r.trans (SymState.regsPreserved (clob := []) (by decide) w5s _) (fun _ h => h) (by decide)
              have w5f_m : ∀ a, (a83.res.toState w5s).getMem a = w5s.getMem a := fun _ => rfl
              refine ⟨a83.res.toState w5s, 15, by decide, ((((st69.trans st70).trans st72).trans st75).trans st82).trans st83, ?_⟩
              rw [if_pos hpad]
              exact ⟨⟨by change w5s.getReg .x1 &&& ~~~1#64 = _; rw [w5r .x1 (by decide)], w5f_r, mem_eq_out w5f_m w5out⟩, slots_eq w5f_m w5sl,
                sigFull_of_mem hsig (mem_eq_out w5f_m w5out) (by rw [w5f_m, w5m, if_neg (by decide)]; exact wn1) (by rw [w5f_m, w5m, if_pos rfl]) (by rw [w5f_m, w5m, if_neg (by decide)]; exact wn2)⟩
            · rw [if_neg hok3] at w4_pc
              have hpad : padOK q p = false := Bool.eq_false_iff.mpr fun h => hok3 (((padOK_iff q p hp).mp h).2.2 s3)
              obtain ⟨u, st84, upc⟩ := go84 w4 w4_pc
              refine ⟨u, 14, by decide, (((st69.trans st70).trans st72).trans st75).trans st84, ?_⟩
              rw [hpad]; exact upc
    -- Layer 1 check
    have u1out : MemEqOutside [(0x1a28, 0x1a40), (0x30a0, 0x3520)] s u1 := fun a ha => (u1m a).trans (L.mem a (fun r hr => ha r (by simp at hr ⊢; right; exact hr)))
    have u1sl : SlotsInMem u1 q p := slots_eq u1m hsl
    by_cases h1lt : q.lf1.val < 960
    · rw [if_pos h1lt] at u1_pc s1
      have hnf1 : nonFull q p 1 = p.non 1 := by unfold nonFull nonHi; rw [if_neg (by omega), if_neg (fun h => by cases h.1)]; omega
      obtain ⟨u, k, hk, stu, hu⟩ := go69 u1 u1_pc u1_5 u1_7 u1r u1out u1sl ((u1m _).trans (tn1.trans (by rw [hnf1]))) ((u1m _).trans tn2) ((u1m _).trans tn3) (by omega)
      exact ⟨u, _, by simp only [a51.res]; omega, st51.trans stu, hu⟩
    · rw [if_neg h1lt] at u1_pc s1
      have st58 := blk a58 (by decide) u1 u1_pc (by simp [Result.obligs, a58.res, Oblig.all])
      set u2 := a58.res.toState u1
      have u2r : RegsPreserved leafClob s u2 := u1r.trans (SymState.regsPreserved (clob := [.x13, .x28, .x29]) (by decide) u1 _) (fun _ h => h) (by decide)
      have u2m : ∀ a, u2.getMem a = t.getMem a := fun a => u1m a
      have u2sl : SlotsInMem u2 q p := slots_eq u2m hsl
      have hnh1 : nonHi q p 1 = nib / 2 ^ (if shallow 3 q.lf3.val = 1 then 0 else 3) % 2 := nonHi_1_eq q p s1
      have ho1 : offs 1 (shallow 3 q.lf3.val) 36 = 4115 - 3 * shallow 3 q.lf3.val := (row_ok 1 (by decide) _ (sh_lt 3 q.lf3.val)).2
      have hoff1 : (408 + offs 1 (shallow 3 q.lf3.val) 36) % 8 = if shallow 3 q.lf3.val = 1 then 0 else 3 := by
        have hsh3 := sh_lt 3 q.lf3.val
        rw [ho1]; split_ifs <;> omega
      have hu2_29 : u2.getReg .x29 = BitVec.ofNat 64 (nonHi q p 1) := by
        have h0 : u2.getReg .x29 = (u1.getReg .x5 >>> ((u1.getReg .x13 &&& 7#64).toNat % 64)) &&& 1#64 := rfl
        have hm7 : (BitVec.ofNat 64 (408 + offs 1 (shallow 3 q.lf3.val) 36) &&& 7#64).toNat % 64 = if shallow 3 q.lf3.val = 1 then 0 else 3 := by
          rw [show (7#64 : Word) = BitVec.ofNat 64 (2 ^ 3 - 1) from rfl, bv_and_mask_eq _ 3 (by decide),
            bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), show 2 ^ 3 = 8 from rfl, hoff1]
          split_ifs <;> decide
        have hdiv_lt : nib / 2 ^ (if shallow 3 q.lf3.val = 1 then 0 else 3) < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
        rw [h0, u1_5, u1_13, s1, hm7, bv_shr_ofNat_eq nib _ (by omega), show (1#64 : Word) = BitVec.ofNat 64 (2 ^ 1 - 1) from rfl,
          bv_and_mask_eq _ 1 (by decide), bv_ofNat_toNat_of_lt hdiv_lt, pow_one, hnh1]
      have u2_pc : u2.pc = if nonHi q p 1 = 0 then PS 69 else PS 63 := by
        have hp0 : u2.pc = if (u2.getReg .x29 == 0#64) = true then PS 69 else PS 63 := rfl
        rw [hp0, hu2_29]
        by_cases hz : nonHi q p 1 = 0
        · rw [if_pos hz, hz]; rfl
        · rw [if_neg hz, if_neg (by simp only [beq_iff_eq]; intro e; exact hz (by have := congrArg BitVec.toNat e; rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact this))]
      have u2_5 : u2.getReg .x5 = BitVec.ofNat 64 nib := ((SymState.regsPreserved (clob := [.x13, .x28, .x29]) (by decide) u1 _) .x5 (by decide)).trans u1_5
      have u2_7 : u2.getReg .x7 = (if (BitVec.ofNat 64 q.lf3.val).ult (BitVec.ofNat 64 312) then 1#64 else 0#64) :=
        ((SymState.regsPreserved (clob := [.x13, .x28, .x29]) (by decide) u1 _) .x7 (by decide)).trans u1_7
      clear_value u2
      by_cases hz1 : nonHi q p 1 = 0
      · rw [if_pos hz1] at u2_pc
        have hnf1 : nonFull q p 1 = p.non 1 := by unfold nonFull; rw [hz1]; omega
        obtain ⟨u, k, hk, stu, hu⟩ := go69 u2 u2_pc u2_5 u2_7 u2r (mem_eq_out (fun a => (u2m a).trans (u1m a).symm) u1out) u2sl ((u2m _).trans (tn1.trans (by rw [hnf1]))) ((u2m _).trans tn2) ((u2m _).trans tn3) (fun _ => by omega)
        exact ⟨u, _, by simp only [a51.res, a58.res]; omega, (st51.trans st58).trans stu, hu⟩
      · rw [if_neg hz1] at u2_pc
        have hnh1_1 : nonHi q p 1 = 1 := by omega
        have st63 := blk a63 (by decide) u2 u2_pc (by simp [Result.obligs, a63.res, Oblig.all])
        set u3 := a63.res.toState u2
        have u3r : RegsPreserved leafClob s u3 := u2r.trans (SymState.regsPreserved (clob := [.x28, .x30, .x31]) (by decide) u2 _) (fun _ h => h) (by decide)
        have u3m : ∀ a, u3.getMem a = t.getMem a := fun a => u2m a
        have u3_31 : u3.getReg .x31 = BitVec.ofNat 64 (nonFull q p 1) := by
          have h0 : u3.getReg .x31 = u2.getMem 0x1a28#64 + 6#64 := rfl
          rw [h0, u2m, tn1, show (6#64 : Word) = BitVec.ofNat 64 6 from rfl, bv_ofNat_add]
          congr 1; unfold nonFull; rw [hnh1_1]; simp [mNonce]
        have u3_30 : u3.getReg .x30 = 0x2000#64 := rfl
        have u3_5 : u3.getReg .x5 = BitVec.ofNat 64 nib := ((SymState.regsPreserved (clob := [.x28, .x30, .x31]) (by decide) u2 _) .x5 (by decide)).trans u2_5
        have u3_7 : u3.getReg .x7 = (if (BitVec.ofNat 64 q.lf3.val).ult (BitVec.ofNat 64 312) then 1#64 else 0#64) :=
          ((SymState.regsPreserved (clob := [.x28, .x30, .x31]) (by decide) u2 _) .x7 (by decide)).trans u2_7
        have u3_pc : u3.pc = if p.non 1 + 6 * nonHi q p 1 < 7 then PS 68 else PS 84 := by
          have hp0 : u3.pc = if (!(u3.getReg .x31).ult 7#64) = true then PS 84 else PS 68 := by
            simp only [u3, Result.toState_pc, a63.res, E.eval, CmpOp.eval, BinOp.eval]; rfl
          rw [hp0, u3_31, bv_ult_eq, bv_ofNat_toNat_of_lt (by unfold nonFull; simp [mNonce]; omega), show (7#64 : Word).toNat = 7 from rfl]
          unfold nonFull; simp only [mNonce]
          by_cases hlt : p.non 1 + 6 * nonHi q p 1 < 7 <;> simp [hlt]
        clear_value u3
        by_cases hok1 : p.non 1 + 6 * nonHi q p 1 < 7
        · rw [if_pos hok1] at u3_pc
          have st68 := blk a68 (by decide) u3 u3_pc (by simp [Result.obligs, a68.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, u3_30]; decide)
          set u4 := a68.res.toState u3
          have u4r : RegsPreserved leafClob s u4 := u3r.trans (SymState.regsPreserved (clob := []) (by decide) u3 _) (fun _ h => h) (by decide)
          have u4m : ∀ a, u4.getMem a = if a = 0x1a28#64 then BitVec.ofNat 64 (nonFull q p 1) else t.getMem a := fun a => by
            simp only [u4, Result.toState_getMem, a68.res, memEval, Addr.eval, E.eval, u3_30, u3_31]; rw [← u3m a]; rfl
          have u4_pc : u4.pc = PS 69 := rfl
          have u4_5 : u4.getReg .x5 = BitVec.ofNat 64 nib := ((SymState.regsPreserved (clob := []) (by decide) u3 _) .x5 (by decide)).trans u3_5
          have u4_7 : u4.getReg .x7 = (if (BitVec.ofNat 64 q.lf3.val).ult (BitVec.ofNat 64 312) then 1#64 else 0#64) :=
            ((SymState.regsPreserved (clob := []) (by decide) u3 _) .x7 (by decide)).trans u3_7
          clear_value u4
          have u4out : MemEqOutside [(0x1a28, 0x1a40), (0x30a0, 0x3520)] s u4 := fun a ha => by
            have h1a := ha (0x1a28, 0x1a40) (by simp)
            rw [u4m, if_neg (by rintro rfl; simp at h1a), ← u1m a]; exact u1out a ha
          have u4sl : SlotsInMem u4 q p := fun j hj => by
            have hA : mnodeA j = 0x30a0 + 32 * j := by unfold mnodeA; omega
            have hne : ∀ d < 32, BitVec.ofNat 64 (mnodeA j + d) ≠ 0x1a28#64 := fun d hd e => by
              have := congrArg BitVec.toNat e; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
            exact ⟨by rw [u4m, if_neg (by simpa using hne 0 (by decide))]; exact (hsl j hj).lo,
              by rw [u4m, if_neg (hne 8 (by decide))]; exact (hsl j hj).hi,
              by rw [u4m, if_neg (hne 24 (by decide))]; exact (hsl j hj).mask⟩
          obtain ⟨u, k, hk, stu, hu⟩ := go69 u4 u4_pc u4_5 u4_7 u4r u4out u4sl
            (by rw [u4m, if_pos rfl]) (by rw [u4m, if_neg (by decide)]; exact tn2) (by rw [u4m, if_neg (by decide)]; exact tn3) (fun _ => hok1)
          exact ⟨u, _, by simp only [a51.res, a58.res, a63.res, a68.res]; omega, (((st51.trans st58).trans st63).trans st68).trans stu, hu⟩
        · rw [if_neg hok1] at u3_pc
          have hpad : padOK q p = false := Bool.eq_false_iff.mpr fun h => hok1 (((padOK_iff q p hp).mp h).2.1 s1)
          obtain ⟨u, st84, upc⟩ := go84 u3 u3_pc
          refine ⟨u, _, by simp only [a51.res, a58.res, a63.res]; omega, ((st51.trans st58).trans st63).trans st84, ?_⟩
          rw [hpad]; exact upc
  -- from `ps_deep1` on
  have rest : ∀ u : MachineState, u.pc = PS 7 → RegsPreserved leafClob s u → (∀ m, u.getMem m = s.getMem m) →
      u.getReg .x7 = (if (BitVec.ofNat 64 q.lf3.val).ult (BitVec.ofNat 64 312) then 1#64 else 0#64) →
      u.getReg .x28 = BitVec.ofNat 64 (RODATA_LO + 1280 + 36 * shallow 1 q.lf1.val) →
      ∃ t k, k ≤ 1350 ∧ Steps verifyImage u k k t ∧
        if padOK q p then Ret s t leafClob [(0x1a28, 0x1a40), (0x30a0, 0x3520)] ∧ SlotsInMem t q p ∧ SigFullInMem t q p else t.pc = 0x10f0#64 := by
    intro u upc ur um u7 u28
    have st1 := blk a7 (by decide) u upc (by simp [Result.obligs, a7.res, Oblig.all])
    have p1 : (a7.res.toState u).pc = if (u.getReg .x7 != 0#64) = true then PS 9 else PS 8 := rfl
    rw [u7, slt_ne (by omega) (by decide)] at p1
    obtain ⟨v, k, hk, st2, vpc, vr, vm, v28⟩ : ∃ v k, k ≤ 1 ∧ Steps verifyImage (a7.res.toState u) k k v ∧ v.pc = PS 9 ∧ RegsPreserved [.x28] u v ∧ (∀ m, v.getMem m = u.getMem m) ∧
        v.getReg .x28 = BitVec.ofNat 64 (RODATA_LO + (1280 + 36 * (shallow 1 q.lf1.val + 2 * shallow 3 q.lf3.val) + 0)) := by
      by_cases h : q.lf3.val < 312
      · rw [if_pos h] at p1
        rw [if_pos h] at s3
        exact ⟨_, 0, by decide, Steps.refl _, p1, SymState.regsPreserved (by decide) u _, fun _ => rfl, u28.trans (congrArg _ (by rw [s3]; omega))⟩
      · rw [if_neg h] at p1
        rw [if_neg h] at s3
        refine ⟨_, 1, le_rfl, blk a8 (by decide) _ p1 (by simp [Result.obligs, a8.res, Oblig.all]), rfl, ?_, fun _ => rfl, ?_⟩
        · exact (SymState.regsPreserved (clob := [.x28]) (by decide) u _).trans (SymState.regsPreserved (clob := [.x28]) (by decide) _ _) (fun _ h => h) (fun _ h => h)
        · change u.getReg .x28 + 72#64 = _
          rw [u28]; exact (bv_ofNat_add _ 72).trans (congrArg _ (by rw [s3]; omega))
    have st3 := blk a9 (by decide) v vpc (by simp [Result.obligs, a9.res, Oblig.all])
    have wr : RegsPreserved leafClob v (a9.res.toState v) := SymState.regsPreserved (by decide) v _
    obtain ⟨t, st4, L, tpc⟩ := loop (a := shallow 1 q.lf1.val) (b := shallow 3 q.lf3.val) hro hraw (sh_lt _ _) (sh_lt _ _) hh 35 0 (a9.res.toState v) rfl
      ⟨rfl, rfl, rfl, rfl, v28, (ur.trans vr (c := leafClob) (fun _ h => h) (by decide)).trans wr (fun _ h => h) (fun _ h => h),
        fun m _ => (vm m).trans (um m), fun i hi => absurd hi (Nat.not_lt_zero i)⟩ rfl
    have hsl : SlotsInMem t q p := fun j hj => by
      have g := L.slot j hj
      rw [← slotBits_eq, ← slotOff_eq] at g
      have e : val sig.toNat (15960 + slotOff q j) ((slotBits q).getD j 0) (if h : j < N_MERKLE then p.hi ⟨j, h⟩ else 0) = slotBase q p j := by
        rw [val, slotBase, stream_bit hdec]
        refine congrArg _ (congrArg (· * _) ?_)
        have ho : slotOff q j + (120 - (slotBits q).getD j 0) ≤ 4116 := by
          obtain ⟨r1, r2⟩ := row_ok _ (sh_lt 1 q.lf1.val) _ (sh_lt 3 q.lf3.val)
          rw [slotOff_eq, slotBits_eq, ← (r1 j hj).1]
          rcases (show j + 1 < 36 ∨ j + 1 = 36 by omega) with h | h
          · exact (r1 _ h).2.trans (by decide)
          · rw [h, r2]; omega
        exact cut_eq _ _ _ ho
      rw [e] at g; exact g
    obtain ⟨w, kw, hkw, st5, hw⟩ := tail t tpc L hsl
    refine ⟨w, _, ?_, Steps.of_eq ((((st1.trans st2).trans st3).trans st4).trans st5) rfl rfl, hw⟩
    simp only [a7.res, a9.res]; omega
  have st1 := blk a0 (by decide) s hpc (by
    simp only [Result.obligs, a0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hgp]; decide)
  have ur : RegsPreserved leafClob s (a0.res.toState s) := SymState.regsPreserved (by decide) s _
  have um : ∀ m, (a0.res.toState s).getMem m = s.getMem m := fun _ => rfl
  have p1 : (a0.res.toState s).pc = if ((if (s.getMem 4336#64).ult (BitVec.ofNat 64 960) then 1#64 else 0#64) != 0#64) = true then PS 7 else PS 6 := by
    simp only [Result.toState_pc, a0.res, E.eval, CmpOp.eval, BinOp.eval, Addr.eval, hgp]; rfl
  have u7 : (a0.res.toState s).getReg .x7 = (if (s.getMem 4352#64).ult (BitVec.ofNat 64 312) then 1#64 else 0#64) := by
    simp only [Result.toState_getReg, a0.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hgp]; rfl
  have u28 : (a0.res.toState s).getReg .x28 = BitVec.ofNat 64 (RODATA_LO + 1280) := by
    simp only [Result.toState_getReg, a0.res, RegFile.get, E.eval, BinOp.eval, htp]; rfl
  rw [h1, slt_ne (by omega) (by decide)] at p1
  rw [h3] at u7
  generalize hU : a0.res.toState s = u at *
  by_cases hd : q.lf1.val < 960
  · rw [if_pos hd] at p1 s1
    obtain ⟨t, k, hk, st, ht⟩ := rest u p1 ur um u7 (u28.trans (congrArg _ (by rw [s1])))
    refine ⟨t, _, _, ?_, ?_, st1.trans st, ht⟩ <;> simp only [a0.res] <;> omega
  · rw [if_neg hd] at p1 s1
    have st2 := blk a6 (by decide) u p1 (by simp [Result.obligs, a6.res, Oblig.all])
    obtain ⟨t, k, hk, st, ht⟩ := rest (a6.res.toState u) rfl
      (ur.trans (SymState.regsPreserved (clob := [.x28]) (by decide) _ _) (fun _ h => h) (by decide)) um u7 (by
        change u.getReg .x28 + 36#64 = _
        rw [u28]; exact (bv_ofNat_add _ 36).trans (congrArg _ (by rw [s1])))
    refine ⟨t, _, _, ?_, ?_, (st1.trans st2).trans st, ht⟩ <;> simp only [a0.res, a6.res] <;> omega

end ShrincsGolfCandidate.S2769.Machine
