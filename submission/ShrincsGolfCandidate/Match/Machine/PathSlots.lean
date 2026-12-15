import ShrincsGolfCandidate.Match.Machine.Rod
import ShrincsGolfCandidate.Match.Machine.Slot
import ShrincsGolfCandidate.Match.Machine.Iface
import ShrincsGolfCandidate.Match.Machine.DigCw

section E1PathBits

/-!
# `path_slots`: the arithmetic

Three neighbouring words of the signature give 128 bits from any bit position; the rest is shifts. The rows of the data section are the lists `slotBits`.
-/

namespace ShrincsGolfCandidate.S2769.Machine.PathP

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

/-- 64 bits of `N` from bit `P`. -/
abbrev wd (N P : Nat) : Word := BitVec.ofNat 64 (N / 2 ^ P)

theorem wd_bit (N P i : Nat) : (wd N P).getLsbD i = (decide (i < 64) && N.testBit (P + i)) := by
  rw [BitVec.getLsbD_ofNat, Nat.testBit_div_two_pow, Nat.add_comm]

theorem funnel (N P : Nat) : wd N (64 * (P / 64)) >>> (P % 64) ||| (wd N (64 * (P / 64) + 64) <<< 1) <<< (63 - P % 64) = wd N P := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, wd_bit, hi, decide_true, Bool.true_and]
  by_cases h : P % 64 + i < 64
  · have h2 : i < 63 - P % 64 ∨ i - (63 - P % 64) < 1 := by omega
    rw [show 64 * (P / 64) + (P % 64 + i) = P + i by omega]
    rcases h2 with h2 | h2 <;> simp [h, h2]
  · have h1 : ¬ i < 63 - P % 64 := by omega
    have h2 : ¬ i - (63 - P % 64) < 1 := by omega
    have h3 : i - (63 - P % 64) < 64 := by omega
    have h4 : i - (63 - P % 64) - 1 < 64 := by omega
    rw [show 64 * (P / 64) + 64 + (i - (63 - P % 64) - 1) = P + i by omega]
    simp [h, h1, h2, h3, h4]

/-- A path node without its matched bits: `120 - b` bits from bit `P`, and the top digit. -/
def val (N P b h : Nat) : Nat := h * 2 ^ 120 + N / 2 ^ P % 2 ^ (120 - b) * 2 ^ b

theorem val_bit {N P b h : Nat} (hb : b ≤ 19) (i : Nat) : (val N P b h).testBit i = if i < 120 then decide (b ≤ i) && N.testBit (P + (i - b)) else h.testBit (i - 120) := by
  have hlt : N / 2 ^ P % 2 ^ (120 - b) * 2 ^ b < 2 ^ 120 := by
    calc _ < 2 ^ (120 - b) * 2 ^ b := Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.two_pow_pos _)
      _ = 2 ^ 120 := by rw [← pow_add]; congr 1; omega
  rw [val, Nat.mul_comm h, Nat.testBit_two_pow_mul_add _ hlt]
  split_ifs with hi
  · rw [Nat.testBit_mul_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.add_comm P]
    by_cases h1 : b ≤ i
    · simp [h1, show i - b < 120 - b by omega]
    · simp [h1]
  · rfl

theorem lo_word {N P b h : Nat} (hb : b ≤ 19) : wd N P <<< b = BitVec.ofNat 64 (val N P b h) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_shiftLeft, wd_bit, BitVec.getLsbD_ofNat, val_bit hb]
  simp only [ hi, decide_true, Bool.true_and, if_pos (show i < 120 by omega), show i - b < 64 by omega]
  by_cases h1 : b ≤ i
  · simp [h1, show ¬ i < b by omega]
  · simp [h1, show i < b by omega]

theorem hi_word {N P b h : Nat} (hb : b ≤ 19) :
    ((wd N (P + 64) <<< b ||| wd N P >>> 1 >>> (63 - b)) <<< 8) >>> 8 ||| BitVec.ofNat 64 h <<< 56 = BitVec.ofNat 64 (val N P b h / 2 ^ 64) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, Nat.testBit_div_two_pow, val_bit hb, hi, decide_true,
    Bool.true_and]
  by_cases h1 : i < 56
  · have e1 : 8 + i - 8 = i := by omega
    simp only [e1, show 8 + i < 64 by omega, show ¬ 8 + i < 8 by omega, h1, show i + 64 < 120 by omega, show b ≤ i + 64 by omega, hi, decide_true, decide_false, Bool.true_and,
      Bool.not_true, Bool.not_false, Bool.false_and, Bool.or_false, if_true]
    by_cases h2 : i < b
    · simp only [h2, show 1 + (63 - b + i) < 64 by omega, decide_true, Bool.not_true, Bool.false_and, Bool.and_false, Bool.false_or, Bool.true_and]
      congr 1; omega
    · simp only [h2, show ¬ 1 + (63 - b + i) < 64 by omega, show i - b < 64 by omega, decide_true, decide_false, Bool.not_false, Bool.false_and, Bool.or_false, Bool.true_and]
      congr 1; omega
  · simp [h1, show ¬ 8 + i < 64 by omega, show ¬ i + 64 < 120 by omega, show i - 56 < 64 by omega, show i + 64 - 120 = i - 56 by omega]

/-! ### Rows -/

/-- `slotBits` of a route. -/
def row (a b : Nat) : List Nat := (List.range (4 + (a + b))).map (ftsBits (4 + (a + b))) ++ (List.range 4).flatMap fun l =>
  (List.range (htHeight l - (if l = 1 then a else if l = 3 then b else 0) - 1 - if l = 3 then 1 else 0)).map fun j =>
    mBit l (if j + 1 = 1 then htHeight l - 1 else htHeight l - (if l = 1 then a else if l = 3 then b else 0) - (j + 1))

theorem sh_lt (l lf : Nat) : shallow l lf < 2 := by unfold shallow; split_ifs <;> decide

theorem slotBits_eq (p : HTPos) : slotBits p = row (shallow 1 p.lf1.val) (shallow 3 p.lf3.val) := by
  have h0 : shallow 0 p.lf0.val = 0 := if_neg (Nat.not_le.mpr p.lf0.isLt)
  have h2 : shallow 2 p.lf2.val = 0 := if_neg (Nat.not_le.mpr p.lf2.isLt)
  have e : ∀ l < 4, shallow l (p.leafAt l) = if l = 1 then shallow 1 p.lf1.val else if l = 3 then shallow 3 p.lf3.val else 0 := by
    intro l hl
    interval_cases l
    exacts [h0, rfl, h2, rfl]
  unfold slotBits row
  refine congrArg₂ _ rfl ?_
  refine List.flatMap_congr fun l hl => ?_
  have hl4 := List.mem_range.mp hl
  simp only [layLen, layBits, pathLen, e l hl4, Nat.succ_ne_zero, if_false]

/-- First bits of the slots, the end of the stream, and the bytes of the data section. -/
def offs (a b j : Nat) : Nat := (((row a b).take j).map fun x => 120 - x).sum
theorem row_ok : ∀ a < 2, ∀ b < 2, (∀ j < 36, offs a b (j + 1) = offs a b j + (120 - (row a b).getD j 0) ∧ offs a b j ≤ 4024) ∧ offs a b 36 = 4112 := by decide +kernel
theorem slotOff_eq (p : HTPos) (j : Nat) : slotOff p j = offs (shallow 1 p.lf1.val) (shallow 3 p.lf3.val) j := by rw [slotOff, slotBits_eq]; rfl

end ShrincsGolfCandidate.S2769.Machine.PathP

end E1PathBits

section -- PathSlots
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
abbrev CODE_path_slotsI : List (BitVec 32) := (CODE_vf_start.drop 159).take 49
abbrev cut (i n : Nat) : List (BitVec 32) := (CODE_path_slotsI.drop i).take n

set_option maxRecDepth 20000 in
/-- `path_slots` is inline in `vf_start` (words 160..208). -/
theorem codeAt_VF_path_slots : CodeAt verifyImage VF_PC_path_slots CODE_path_slotsI := by
  have h := ShrincsGolfCandidate.S2795.Machine.Base.CodeAt.sub codeAt_VF_vf_start 158 49 (by decide)
  rw [List.drop_drop] at h
  simpa [CODE_path_slotsI, show VF_PC_vf_start + 4#64 + BitVec.ofNat 64 (4 * 158) = VF_PC_path_slots by decide] using h

theorem blk {cfg : Config} {k n fuel : Nat} {r : Result} (hrun : symRun cfg (cut k n) (PS k) fuel = some r) (h : k + n ≤ 49) (s : MachineState) (hpc : s.pc = PS k) (ho : r.obligs s) :
    Steps verifyImage s r.steps r.cycles (r.toState s) := symRun_sound hrun (CodeAt.sub codeAt_VF_path_slots k n h) s hpc ho

shrincs_block a0 := symRun {} (cut 0 6) (PS 0) 60
shrincs_block a6 := symRun {} (cut 6 1) (PS 6) 60
shrincs_block a7 := symRun {} (cut 7 1) (PS 7) 60
shrincs_block a8 := symRun {} (cut 8 1) (PS 8) 60
shrincs_block a9 := symRun {} (cut 9 5) (PS 9) 60
shrincs_block a15 := symRun { noAlias := true } (cut 15 34) (PS 15) 60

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
theorem sig_word {s : MachineState} {sig : Sig} (h : readBuffer s 80 S_BYTES = sig) (i : Nat) (hi : 8 * i + 8 ≤ 2755) :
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
    (H : Lp s0 sig.toNat a b hi j s) (hpc : s.pc = PS 14) :
    ∃ t, Steps verifyImage s 35 35 t ∧ Lp s0 sig.toNat a b hi (j + 1) t ∧ t.pc = if j + 1 < 36 then PS 14 else PS 49 := by
  have hk : RODATA_LO = 0xfffa70 := rfl
  have hMB : MEMORY_BYTES = 2 ^ 24 := rfl
  obtain ⟨o1, o2⟩ := (row_ok a ha b hb).1 j hj
  have hB : (row a b).getD j 0 ≤ 19 := (by decide +kernel : ∀ a < 2, ∀ b < 2, ∀ j < 36, (row a b).getD j 0 ≤ 19) a ha b hb j hj
  have get : ∀ n, n < 0x30a0 ∨ 0x3520 ≤ n → n < 2 ^ 64 → s.getMem (BitVec.ofNat 64 n) = s0.getMem (BitVec.ofNat 64 n) := fun n h1 h2 =>
    H.mem _ (by simp only [List.mem_singleton, forall_eq]; rw [bv_ofNat_toNat_of_lt h2]; exact h1)
  have ro : RodataAt s := fun i hi => (get _ (by omega) (by omega)).trans (hro i hi)
  obtain ⟨u, st1, upc, ur, u29, um⟩ := Dig.lbu_ro codeAt_VF_path_slots 14 (w := 0x000e4e83#32) rfl (rd := .x29) (rs := .x28) (off := 0#12) rfl (by decide) s hpc ro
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
  have st2 := blk a15 (by decide) u upc (by
    simp only [Result.obligs, a15.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, u10, u12, u13, BitVec.reduceToNat, Nat.reduceMod, sh, BitVec.add_zero, and_true]
    have v : ∀ x y w : Nat, (x + y) % w = 0 → x + y + w ≤ 2 ^ 24 → accessValid (BitVec.ofNat 64 x + BitVec.ofNat 64 y) w = true := fun x y w h1 h2 => by
      rw [bv_ofNat_add]; exact accessValid_of_nat _ w (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact h1)
    have v0 : ∀ x w : Nat, x % w = 0 → x + w ≤ 2 ^ 24 → accessValid (BitVec.ofNat 64 x) w = true := fun x w h1 h2 =>
      accessValid_of_nat _ w (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact h1)
    have hne : BitVec.ofNat 64 (0x1ea8 + 8 * j) ≠ BitVec.ofNat 64 (0x30a0 + 32 * j) + 8#64 := fun e => by
      replace e := congrArg BitVec.toNat e; rw [bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at e; omega
    repeat (first | refine ⟨?_, ?_⟩ | exact v _ _ _ (by omega) (by omega) | exact v0 _ _ (by omega) (by omega) | exact hne | (rw [bv_ofNat_toNat_of_lt (by omega)]; omega)))
  set t := a15.res.toState u with ht
  have hA : mnodeA j = 0x30a0 + 32 * j := by unfold mnodeA; omega
  have v10 : u.getReg .x10 = BitVec.ofNat 64 (mnodeA j) := by rw [hA]; exact u10
  have e24 : BitVec.ofNat 64 (mnodeA j) + 24#64 = BitVec.ofNat 64 (mnodeA j + 24) := bv_ofNat_add _ 24
  have e8 : BitVec.ofNat 64 (mnodeA j) + 8#64 = BitVec.ofNat 64 (mnodeA j + 8) := bv_ofNat_add _ 8
  have ne : ∀ {x y : Nat}, x < 2 ^ 64 → y < 2 ^ 64 → x ≠ y → BitVec.ofNat 64 x ≠ BitVec.ofNat 64 y := fun h1 h2 h e => h (by
    have := congrArg BitVec.toNat e; rwa [bv_ofNat_toNat_of_lt h1, bv_ofNat_toNat_of_lt h2] at this)
  have tm : ∀ m : Word, (m.toNat < mnodeA j ∨ mnodeA j + 32 ≤ m.toNat) → t.getMem m = s.getMem m := fun m hm => by
    rw [ht, Result.toState_getMem, memEval_eq_of_ne, um]
    intro kv hkv
    simp only [a15.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;> simp only [Addr.eval, E.eval, v10, e24, e8, BitVec.add_zero] <;> rintro rfl <;>
      rw [bv_ofNat_toNat_of_lt (by omega)] at hm <;> omega
  have tr : RegsPreserved leafClob u t := SymState.regsPreserved (by decide) u _
  refine ⟨t, Steps.of_eq (st1.trans st2) rfl rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp only [ht, Result.toState_getReg, a15.res, RegFile.get, E.eval, BinOp.eval, u10]
    exact (bv_ofNat_add _ 32).trans (congrArg _ (by omega))
  · simp only [ht, Result.toState_getReg, a15.res, RegFile.get, E.eval, u11]
  · simp only [ht, Result.toState_getReg, a15.res, RegFile.get, E.eval, BinOp.eval, u12]
    exact (bv_ofNat_add _ 8).trans (congrArg _ (by omega))
  · simp only [ht, Result.toState_getReg, a15.res, RegFile.get, E.eval, BinOp.eval, u13, u29]
    rw [show (120#64 : Word) = BitVec.ofNat 64 120 from rfl, bv_ofNat_add]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]; omega
  · simp only [ht, Result.toState_getReg, a15.res, RegFile.get, E.eval, BinOp.eval, u28]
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
      refine ⟨?_, ?_, ?_⟩ <;> simp only [ht, Result.toState_getMem, a15.res, memEval, Addr.eval, E.eval, v10, e24, e8, BitVec.add_zero]
      · rw [if_neg (ne (by omega) (by omega) (by omega)), if_pos trivial, ← l1, ← f1]
        simp only [BinOp.eval, u13, u29, BitVec.reduceToNat, Nat.reduceMod, sh, q0, q1, w0, w1, sP, sB, xP, Nat.mul_zero, Nat.add_zero, Nat.mul_one]
      · rw [if_neg (ne (by omega) (by omega) (by omega)), if_neg (ne (by omega) (by omega) (by omega)), if_pos trivial, ← l2, ← f1, ← f2]
        simp only [BinOp.eval, UnOp.eval, LoadKind.fromWord, StoreKind.merge, u12, u13, u29, hhw, BitVec.reduceToNat, Nat.reduceMod, sh, q0, q1, q2, w0, w1, w2, sP, sB, xP, xB, Nat.mul_zero, Nat.add_zero, Nat.mul_one]
        exact merge_b7_eq _ _
      · rw [if_pos trivial]
        simp only [BinOp.eval, u29, sB]
        exact (by decide : ∀ B ≤ 19, (1#64 : Word) <<< B + 18446744073709551615#64 = BitVec.ofNat 64 (2 ^ B - 1)) B hB
    · have h := H.slot i (by omega)
      have hAi : mnodeA i = 0x30a0 + 32 * i := by unfold mnodeA; omega
      refine ⟨(tm _ ?_).trans h.lo, (tm _ ?_).trans h.hi, (tm _ ?_).trans h.mask⟩ <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
  · simp only [ht, Result.toState_pc, a15.res, E.eval, BinOp.eval, CmpOp.eval, u10, u11]
    clear * - hj; revert j; decide

/-- The whole loop. -/
theorem loop {s0 : MachineState} {sig : Sig} {a b : Nat} {hi : Nat → Nat} (hro : RodataAt s0) (hraw : readBuffer s0 80 S_BYTES = sig) (ha : a < 2) (hb : b < 2)
    (hh : ∀ j < 36, s0.getMem (BitVec.ofNat 64 (0x1ea8 + 8 * j)) = BitVec.ofNat 64 (hi j)) :
    ∀ (n j : Nat) (s : MachineState), j + (n + 1) = 36 → Lp s0 sig.toNat a b hi j s → s.pc = PS 14 →
      ∃ t, Steps verifyImage s (35 * (n + 1)) (35 * (n + 1)) t ∧ Lp s0 sig.toNat a b hi 36 t ∧ t.pc = PS 49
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
theorem cut_eq (sig : Sig) (o n : Nat) (h : o + n ≤ 4112) : sig.toNat / 2 ^ (15960 + o) % 2 ^ n = ((sig.extractLsb' OFF_STREAM STREAM_BITS).extractLsb' o n).toNat := by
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

/-- Every route uses all stream bits. -/
theorem pad_true (q : HTPos) (p : ParsedSig) : padOK q p = true := by
  rw [padOK, show N_MERKLE = 36 from rfl, slotOff_eq, (row_ok _ (sh_lt _ _) _ (sh_lt _ _)).2]
  exact decide_eq_true p.stream.isLt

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
  intro s sig p gd hpc hgp htp h5 hro hraw hdec hsig hdg
  set q := gd.pos with hq
  have h1 : s.getMem 4336#64 = BitVec.ofNat 64 q.lf1.val := hdg.leaf 1 (by decide)
  have h3 : s.getMem 4352#64 = BitVec.ofNat 64 q.lf3.val := hdg.leaf 3 (by decide)
  have b1 : q.lf1.val < 992 := q.lf1.isLt
  have b3 : q.lf3.val < 412 := q.lf3.isLt
  have s1 : shallow 1 q.lf1.val = if q.lf1.val < 960 then 0 else 1 := by unfold shallow; simp only [htDeep]; split_ifs <;> omega
  have s3 : shallow 3 q.lf3.val = if q.lf3.val < 312 then 0 else 1 := by unfold shallow; simp only [htDeep]; split_ifs <;> omega
  have hpad := pad_true q p
  have hh : ∀ j < 36, s.getMem (BitVec.ofNat 64 (0x1ea8 + 8 * j)) = BitVec.ofNat 64 (if h : j < N_MERKLE then p.hi ⟨j, h⟩ else 0) := fun j hj => by
    rw [dif_pos hj, ← hsig.hi ⟨j, hj⟩, show ADDR_SMALL_DIGS = BitVec.ofNat 64 0x1a00 from rfl, bv_ofNat_add]
    congr 2; simp only; omega
  -- from `ps_deep1` on
  have rest : ∀ u : MachineState, u.pc = PS 7 → RegsPreserved leafClob s u → (∀ m, u.getMem m = s.getMem m) →
      u.getReg .x5 = 0x3000#64 →
      u.getReg .x7 = (if (BitVec.ofNat 64 q.lf3.val).ult (BitVec.ofNat 64 312) then 1#64 else 0#64) →
      u.getReg .x28 = BitVec.ofNat 64 (RODATA_LO + 1280 + 36 * shallow 1 q.lf1.val) →
      ∃ t k, k ≤ 1320 ∧ Steps verifyImage u k k t ∧ (t.pc = PS 49 ∧ RegsPreserved leafClob s t ∧ MemEqOutside [(0x30a0, 0x3520)] s t) ∧ SlotsInMem t q p := by
    intro u upc ur um u5 u7 u28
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
    have v5 : v.getReg .x5 = 0x3000#64 := (vr .x5 (by decide)).trans u5
    have st3 := blk a9 (by decide) v vpc (by simp [Result.obligs, a9.res, Oblig.all])
    have wr : RegsPreserved leafClob v (a9.res.toState v) := SymState.regsPreserved (by decide) v _
    obtain ⟨t, st4, L, tpc⟩ := loop (a := shallow 1 q.lf1.val) (b := shallow 3 q.lf3.val) hro hraw (sh_lt _ _) (sh_lt _ _) hh 35 0 (a9.res.toState v) rfl
      ⟨by simp [Result.toState_getReg, a9.res, RegFile.get, E.eval, BinOp.eval, v5],
       by simp [Result.toState_getReg, a9.res, RegFile.get, E.eval, BinOp.eval, v5],
       rfl, rfl, v28, (ur.trans vr (c := leafClob) (fun _ h => h) (by decide)).trans wr (fun _ h => h) (fun _ h => h),
       fun m _ => (vm m).trans (um m), fun i hi => absurd hi (Nat.not_lt_zero i)⟩ rfl
    refine ⟨_, _, ?_, Steps.of_eq (((st1.trans st2).trans st3).trans st4) rfl rfl, ⟨tpc, L.regs, fun m hm => L.mem m hm⟩, fun j hj => ?_⟩
    · simp only [a7.res, a9.res]; omega
    · have g := L.slot j hj
      rw [← slotBits_eq, ← slotOff_eq] at g
      have e : val sig.toNat (15960 + slotOff q j) ((slotBits q).getD j 0) (if h : j < N_MERKLE then p.hi ⟨j, h⟩ else 0) = slotBase q p j := by
        rw [val, slotBase, stream_bit hdec]
        refine congrArg _ (congrArg (· * _) ?_)
        have ho : slotOff q j + (120 - (slotBits q).getD j 0) ≤ 4112 := by
          obtain ⟨r1, r2⟩ := row_ok _ (sh_lt 1 q.lf1.val) _ (sh_lt 3 q.lf3.val)
          rw [slotOff_eq, slotBits_eq, ← (r1 j hj).1]
          rcases (show j + 1 < 36 ∨ j + 1 = 36 by omega) with h | h
          · exact (r1 _ h).2.trans (by decide)
          · rw [h, r2]
        exact cut_eq _ _ _ ho
      rw [e] at g
      exact ⟨g.lo, g.hi, g.mask⟩
  have st1 := blk a0 (by decide) s hpc (by
    simp only [Result.obligs, a0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hgp]; decide)
  have ur : RegsPreserved leafClob s (a0.res.toState s) := SymState.regsPreserved (by decide) s _
  have u5 : (a0.res.toState s).getReg .x5 = 0x3000#64 := (SymState.regsPreserved (clob := [.x6, .x7, .x28]) (by decide) s _ .x5 (by decide)).trans h5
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
    obtain ⟨t, k, hk, st, g1, g3⟩ := rest u p1 ur um u5 u7 (u28.trans (congrArg _ (by rw [s1])))
    refine ⟨t, _, _, ?_, ?_, st1.trans st, g1, hpad, g3⟩ <;> simp only [a0.res] <;> omega
  · rw [if_neg hd] at p1 s1
    have st2 := blk a6 (by decide) u p1 (by simp [Result.obligs, a6.res, Oblig.all])
    obtain ⟨t, k, hk, st, g1, g3⟩ := rest (a6.res.toState u) rfl
      (ur.trans (SymState.regsPreserved (clob := [.x28]) (by decide) _ _) (fun _ h => h) (by decide)) um
      ((SymState.regsPreserved (clob := [.x28]) (by decide) _ _ .x5 (by decide)).trans u5) u7 (by
        change u.getReg .x28 + 36#64 = _
        rw [u28]; exact (bv_ofNat_add _ 36).trans (congrArg _ (by rw [s1])))
    refine ⟨t, _, _, ?_, ?_, (st1.trans st2).trans st, g1, hpad, g3⟩ <;> simp only [a0.res, a6.res] <;> omega

abbrev pathSlots_iface : PathSpec := pathSlots_spec

end ShrincsGolfCandidate.S2769.Machine

end -- PathSlots
