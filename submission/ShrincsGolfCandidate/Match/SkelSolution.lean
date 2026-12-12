import ShrincsGolfCandidate.Match.Machine.PathBits
import ShrincsGolfCandidate.Match.Machine.Iface
import ShrincsGolfCandidate.Match.Machine.DigCw
import ShrincsGolf
import ShrincsGolfCandidate.Match.SearchP5
import ShrincsGolfCandidate.Match.TopP
import ShrincsGolfCandidate.Match.BudCount
import ShrincsGolfCandidate.Match.SkelTop
import ShrincsGolfCandidate.Match.WinTable
import ShrincsGolfCandidate.Match.Machine.VerifyTopStart
import ShrincsGolfCandidate.Match.Machine.UnpackSig
import ShrincsGolfCandidate.Match.Machine.HtVerRun
import ShrincsGolfCandidate.Match.Machine.SkelLeaves
import ShrincsGolfCandidate.Match.Machine.TreeAllAt
import ShrincsGolfCandidate.Match.Machine.TreeAll
import ShrincsGolfCandidate.Match.Machine.HtTreeU
import ShrincsGolfCandidate.Match.Machine.SignTop
import ShrincsGolfCandidate.Match.Machine.HtSignRest
import ShrincsGolfCandidate.Match.Machine.HtSignSib
import ShrincsGolfCandidate.Match.Machine.FtsSign
import ShrincsGolfCandidate.Match.Machine.FtsOwner2
import ShrincsGolfCandidate.Match.Machine.SignPre0
import ShrincsGolfCandidate.Match.Machine.UFts
import ShrincsGolfCandidate.Match.Machine.Pack
import ShrincsGolfCandidate.Match.Machine.SrAll
import ShrincsGolfCandidate.Match.Machine.VmBoot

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
abbrev CODE_path_slotsI : List (BitVec 32) := CODE_path_slots.take 51
abbrev cut (i n : Nat) : List (BitVec 32) := (CODE_path_slotsI.drop i).take n

set_option maxRecDepth 20000 in
/-- `path_slots` is inline in `vf_start` (words 179..229). -/
theorem codeAt_VF_path_slots : CodeAt verifyImage VF_PC_path_slots CODE_path_slotsI := by
  have h := ShrincsGolfCandidate.S2795.Machine.Base.CodeAt.sub codeAt_VF_vf_start 176 51 (by decide)
  rw [show ((CODE_vf_start.drop 1).drop 176).take 51 = CODE_path_slotsI by decide +kernel] at h
  exact h

theorem blk {cfg : Config} {k n fuel : Nat} {r : Result} (hrun : symRun cfg (cut k n) (PS k) fuel = some r) (h : k + n ≤ 51) (s : MachineState) (hpc : s.pc = PS k) (ho : r.obligs s) :
    Steps verifyImage s r.steps r.cycles (r.toState s) := symRun_sound hrun (CodeAt.sub codeAt_VF_path_slots k n h) s hpc ho

shrincs_block a0 := symRun {} (cut 0 6) (PS 0) 60
shrincs_block a6 := symRun {} (cut 6 1) (PS 6) 60
shrincs_block a7 := symRun {} (cut 7 1) (PS 7) 60
shrincs_block a8 := symRun {} (cut 8 1) (PS 8) 60
shrincs_block a9 := symRun {} (cut 9 6) (PS 9) 60
shrincs_block a16 := symRun { noAlias := true } (cut 16 35) (PS 16) 60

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
theorem cut_eq (sig : Sig) (o n : Nat) (h : o + n ≤ 4118) : sig.toNat / 2 ^ (15960 + o) % 2 ^ n = ((sig.extractLsb' OFF_STREAM STREAM_BITS).extractLsb' o n).toNat := by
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
  intro s sig p gd hpc hgp htp hro hraw hdec hsig hdg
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
      u.getReg .x7 = (if (BitVec.ofNat 64 q.lf3.val).ult (BitVec.ofNat 64 312) then 1#64 else 0#64) →
      u.getReg .x28 = BitVec.ofNat 64 (RODATA_LO + 1280 + 36 * shallow 1 q.lf1.val) →
      ∃ t k, k ≤ 1320 ∧ Steps verifyImage u k k t ∧ (t.pc = PS 51 ∧ RegsPreserved leafClob s t ∧ MemEqOutside [(0x30a0, 0x3520)] s t) ∧ SlotsInMem t q p := by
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
    refine ⟨_, _, ?_, Steps.of_eq (((st1.trans st2).trans st3).trans st4) rfl rfl, ⟨tpc, L.regs, fun m hm => L.mem m hm⟩, fun j hj => ?_⟩
    · simp only [a7.res, a9.res]; omega
    · have g := L.slot j hj
      rw [← slotBits_eq, ← slotOff_eq] at g
      have e : val sig.toNat (15960 + slotOff q j) ((slotBits q).getD j 0) (if h : j < N_MERKLE then p.hi ⟨j, h⟩ else 0) = slotBase q p j := by
        rw [val, slotBase, stream_bit hdec]
        refine congrArg _ (congrArg (· * _) ?_)
        have ho : slotOff q j + (120 - (slotBits q).getD j 0) ≤ 4118 := by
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
    obtain ⟨t, k, hk, st, g1, g3⟩ := rest u p1 ur um u7 (u28.trans (congrArg _ (by rw [s1])))
    refine ⟨t, _, _, ?_, ?_, st1.trans st, g1, hpad, g3⟩ <;> simp only [a0.res] <;> omega
  · rw [if_neg hd] at p1 s1
    have st2 := blk a6 (by decide) u p1 (by simp [Result.obligs, a6.res, Oblig.all])
    obtain ⟨t, k, hk, st, g1, g3⟩ := rest (a6.res.toState u) rfl
      (ur.trans (SymState.regsPreserved (clob := [.x28]) (by decide) _ _) (fun _ h => h) (by decide)) um u7 (by
        change u.getReg .x28 + 36#64 = _
        rw [u28]; exact (bv_ofNat_add _ 36).trans (congrArg _ (by rw [s1])))
    refine ⟨t, _, _, ?_, ?_, (st1.trans st2).trans st, g1, hpad, g3⟩ <;> simp only [a0.res, a6.res] <;> omega

end ShrincsGolfCandidate.S2769.Machine

end -- PathSlots

section -- SkelSolution
section -- ShrincsGolfCandidate.Match.SearchP6
namespace ShrincsGolfCandidate.S2769.SearchP

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Signer ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Red (asked)
open ShrincsGolfCandidate.S2795.Scheme (compBlocks hQuery)
open ShrincsGolfCandidate.S2795.Budgets (V zSign RCache OnlyQueries onlyQueries_pure onlyQueries_hQuery onlyQueries_bind)
open ShrincsGolfCandidate.S2769.Top (SearchRef)
open ShrincsGolfCandidate.S2769.Bud (signIdealS keygenIdealS againU)
open ShrincsGolfCandidate.S2769.BudU (LinkS V_keygenS V_sign_again)
open ShrincsGolfCandidate.S2769.BudU.Prog (only_fillP only_nextP only_batchP)
open ShrincsGolfCandidate.Match (Mo errG)

theorem only_searchP {P : Query → Prop} {c : Ctx} (hc : ∀ k i n a b, P (c.ask k i n a b)) : ∀ t k, OnlyQueries P (searchP c t k)
  | .tip _, _ => onlyQueries_pure _ _
  | .join b n tl tr, k => by
    refine onlyQueries_bind (only_fillP (only_nextP hc tl _ _) (only_nextP hc tr _ _) _ _) fun y => ?_
    obtain ⟨ok, H⟩ := y
    dsimp only
    split
    · exact onlyQueries_pure _ _
    · exact onlyQueries_bind (only_batchP hc _ _ _ _) fun _ => onlyQueries_bind (only_batchP hc _ _ _ _) fun _ => onlyQueries_pure _ _

/-! ### Blocks -/

theorem blocks_searchP {c : Ctx} (h1 : One c) (h : Hash) (t : Tr) (k : Nat) : compBlocks h (searchP c t k) = (asked h (searchP c t k)).length := by
  have e : ∀ q ∈ asked h (searchP c t k), q.blocks = 1 := fun q hq => by
    have hq := (searchP_mem h c t k q).1 hq
    cases t with
    | tip r => cases hq
    | join b n tl tr =>
      obtain ⟨La, Lb, p, f1, f2, _⟩ := search2_log h c b n tl tr k
      rcases List.mem_append.1 (p.mem_iff.1 hq) with hq | hq
      · obtain ⟨_, _, _, _, _, _, rfl⟩ := f1.at _ _ _ hq; exact h1 ..
      · obtain ⟨_, _, _, _, _, _, rfl⟩ := f2.at _ _ _ hq; exact h1 ..
  rw [compBlocks_asked, List.map_congr_left e]; simp

theorem blocks_searchP_le {c : Ctx} (h1 : One c) (h : Hash) (t : Tr) (k : Nat) : compBlocks h (searchP c t k) ≤ t.hard := by
  rw [blocks_searchP h1]; exact searchP_calls h c t k

/-! ### The hypotheses of the certificate -/

theorem searchP_ref : SearchRef searchP := ⟨fun h c t k _ => searchP_eq h c t k, fun h c t k _ q hq => (searchP_mem h c t k q).2 hq⟩

theorem searchP_ok : LinkS searchP where
  only hc := only_searchP hc
  hard h _ _ _ _ := blocks_searchP_le (one_fts' _ _) h _ _

theorem searchP_like : Like searchP where
  good h c t k h1 _ _ w g := by rw [blocks_searchP h1, blocks_search2 c h1, (searchP_good h c t k w g).length_eq]
  hard h c t k h1 _ _ _ := blocks_searchP_le h1 h t k

/-- **Signing budget of the program.** -/
theorem searchP_sign (sk : SecretKey) (msg : Message) : V zSign (signIdealS searchP (againU fullUP) sk msg) ∅ ≤ 2 ^ 16 := V_sign_again searchP_ok searchP_like sk msg
/-- **Keygen budget of the program.** -/
theorem searchP_key (sk : SecretKey) : V Match2769.zKey (keygenIdealS searchP sk) ∅ ≤ 2 ^ 16 := V_keygenS searchP_like sk

/-- **The certificate**, from the three programs. -/
theorem certificateP (hW : KeyW.Security.WinBill94) {layout : Layout} {image : Program → Riscv.Image} {C : Nat} (hadm : (ShrincsGolfCandidate.S2769.Top.sub69 layout image).Admission) (hok : ∀ p, Top.ProgOkP layout image p)
    (hcyc : (ShrincsGolfCandidate.S2769.Top.sub69 layout image).VerificationCycles C) (hclim : C ≤ S_BYTES * VERIFICATION_CYCLES_PER_BYTE) : ShrincsGolf.Certificate (ShrincsGolfCandidate.S2769.Top.sub69 layout image) C :=
  Top.certificate_of_programs hW searchP_ref Top.again_ref searchP_sign searchP_key hadm hok hcyc hclim

/-- The bound of `V_search2_le`. -/
theorem V_searchP_le (c : Ctx) {t : Tr} {k : Nat} (ht : 0 < t.hard) (hc : AskInjAt c t k 0) (hf : Fits t k) (hw : WFt t) (hb : Bits t) (h1 : One c) {c0 : RCache}
    (h0 : Fresh c t k c0) (z : ℝ) (hz : 1 ≤ z) :
    V (ENNReal.ofReal z) (searchP c t k) c0 ≤ ENNReal.ofReal (Mo merkleNodeOf rsd z (shp t) 1 + errG (1 / 2 ^ 126) (shp t) * z ^ t.hard) :=
  V_like_le c _ ht hc hf hw hb h1 (fun h => searchP_like.good h c t k h1 hc hf hw) (fun h => searchP_like.hard h c t k h1 hc hf hw) h0 z hz

end ShrincsGolfCandidate.S2769.SearchP

end -- ShrincsGolfCandidate.Match.SearchP6


namespace ShrincsGolfCandidate.S2769.Machine
theorem htSign_spec_hyb (hT : HtS.TreeRSpec) : HtS.HtSignSpecHyb :=
  HtS.sign_of HtS.entrySpec HtS.exitSpec HtS.sib_spec HtS.sib0_spec HtS.ag0_spec hT HtS.keep_run HtS.top_spec
end ShrincsGolfCandidate.S2769.Machine

section -- ShrincsGolfCandidate.Match.Machine.VmKeygenOk
/-
# End-to-End Black-Box VM Correctness for Keygen (`VmKeygenOk.lean`)

Composes:
1. `VmBoot.boot_unpack` (uncompressed uops + zeroed blob + `HostMatches` at `PC_VM_FETCH`),
2. `SafeSimRun0.emulate` (structural lift of ANY `SafeSimRun0 keygenImage` proof through the VM), and
3. `KeygenTopP.all_run` (`keygen_ok`)

to prove `ProgOkP layout69 emuImages69 .keygen` for the 3,370 B compressed-code VM keygen binary
(`-592 B` vs the 3,962 B native `keygenImage`), without modifying any scheme-specific proof.
-/

namespace ShrincsGolfCandidate.S2769.Machine.Vm

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2769.Machine.VmSafe
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud ShrincsGolfCandidate.S2769.Top

set_option maxRecDepth 8000

/-- Multi-step lift of `SafeSteps keygenImage` into `Steps emuKeygenImage`. -/
theorem emu_steps {g g' : MachineState} {k c : Nat}
    (hst : SafeSteps keygenImage g k c g') :
    ∀ {h : MachineState}, HostMatches kgUops64 h g →
      ∃ h' hk hc, hk ≤ 30 * k ∧ hc ≤ 30 * k ∧
        Steps emuKeygenImage h hk hc h' ∧
        HostMatches kgUops64 h' g' := by
  induction hst with
  | refl s =>
    intro h hm
    exact ⟨h, 0, 0, by omega, by omega, Steps.refl h, hm⟩
  | @step s t u i k' c' hf hs hsafe _ ih =>
    intro h hm
    obtain ⟨h1, hk1, hc1, hle1, hce1, st1, hm1⟩ := emu_ordinary_step hm hf hs hsafe
    obtain ⟨h2, hk2, hc2, hle2, hce2, st2, hm2⟩ := ih hm1
    exact ⟨h2, hk1 + hk2, hc1 + hc2, by omega, by omega, st1.trans st2, hm2⟩

/-- Black-box emulation theorem: ANY `SafeSimRun0 keygenImage` proof lifts directly to `emuKeygenImage`
with at most `30` host steps and `30` non-oracle host cycles per guest step, identical oracle
queries, and identical compression counts. -/
theorem SafeSimRun0.emulate {g : MachineState} {α : Type}
    {ideal : OracleComp HashSpec α} {m : Nat}
    {P : MachineState → α → ExecCost → Prop}
    (hrun : SafeSimRun0 keygenImage g ideal m P) :
    ∀ {h : MachineState}, HostMatches kgUops64 h g →
      ∀ (fuel : Nat), 30 * m ≤ fuel →
        ∀ {β : Type} (cont : α → OracleComp HashSpec β) (R : Execution → β → Nat → Nat → Prop),
          (∀ t a c h' hk hc, P t a c → c.steps ≤ m →
            hk ≤ 30 * c.steps → hc ≤ 30 * c.steps →
            HostMatches kgUops64 h' t →
            ExecSim (fun e b tailBlks tailCalls =>
              R (e.charge (hc + ORACLE_QUERY_RISCV_CYCLES * c.blocks) c.blocks)
                b (c.blocks + tailBlks) (c.calls + tailCalls))
              (Riscv.execute emuKeygenImage (fuel - hk) h') (cont a)) →
          ExecSim R (Riscv.execute emuKeygenImage fuel h) (ideal >>= cont) := by
  induction hrun with
  | @of_steps_val s t k cyc α val hst =>
    intro h hm fuel hfuel β cont R hcont
    obtain ⟨h', hk, hc, hle, hce, rst, hm'⟩ := emu_steps hst hm
    have hfk : fuel - hk + hk = fuel := by omega
    rw [← hfk, rst.execute (fuel - hk), pure_bind]
    apply ExecSim.map_left (fun r => r.charge hc 0)
    have hres := hcont t val ⟨k, cyc, 0, 0⟩ h' hk hc ⟨rfl, rfl, rfl⟩ le_rfl hle hce hm'
    simpa [Nat.mul_zero, Nat.add_zero] using hres
  | @of_hash s q hf ht0 hv hsafe hq =>
    intro h hm fuel hfuel β cont R hcont
    obtain ⟨he, ke, hke, ste, hfe, hpe, hs0, hs1, hs2, hs4, h5, h10, h11, h12, hmem⟩ :=
      emu_ecall_pre hm hf
    obtain ⟨hv_he, hq_he⟩ := emu_hash_input_eq hm h10 h11 h12 hmem hv hsafe
    have hke_fuel : (fuel - ke) + ke = fuel := by omega
    rw [← hke_fuel, ste.execute (fuel - ke)]
    apply ExecSim.map_left (fun r => r.charge ke 0)
    have h1_fuel : (fuel - ke - 1) + 1 = fuel - ke := by omega
    rw [← h1_fuel, execute_hash (fuel - ke - 1) hfe (h5.trans ht0) hv_he, hq_he, hq]
    apply ExecSim.query_bind
    intro a
    apply ExecSim.map_left (fun r => r.charge (ORACLE_QUERY_RISCV_CYCLES * q.blocks) q.blocks)
    obtain ⟨h', stpost, hm'⟩ := emu_hash_post a hm hpe hs0 hs1 hs2 hs4 h12 hmem hv hsafe
    have hpost_fuel : (fuel - ke - 1 - 1) + 1 = fuel - ke - 1 := by omega
    rw [← hpost_fuel, stpost.execute (fuel - ke - 1 - 1)]
    apply ExecSim.map_left (fun r => r.charge 1 0)
    have hsub : fuel - ke - 1 - 1 = fuel - (ke + 2) := by omega
    rw [hsub]
    have hres := hcont (writeHash s a) a ⟨1, ORACLE_QUERY_RISCV_CYCLES * q.blocks, q.blocks, 1⟩
      h' (ke + 2) (ke + 1) ⟨rfl, rfl⟩ le_rfl (by dsimp only; omega) (by dsimp only; omega) hm'
    refine hres.conseq ?_
    intro e b tailBlks tailCalls hr
    have hchg : ((e.charge 1 0).charge (ORACLE_QUERY_RISCV_CYCLES * q.blocks) q.blocks).charge ke 0 =
        e.charge (ke + 1 + ORACLE_QUERY_RISCV_CYCLES * q.blocks) q.blocks := by
      simp only [charge_charge, Nat.zero_add, Nat.add_zero]
      congr 1; omega
    rw [hchg]; exact hr
  | @bind_var s α β ideal₁ ideal₂ m₁ M m₂ P₁ P₂ _ hm' hbound _ ih₁ ih₂ =>
    intro h hm fuel hfuel γ cont R hcont
    rw [bind_assoc]
    apply ih₁ hm fuel (by omega) (fun a => ideal₂ a >>= cont) R
    intro t a c₁ h1 hk₁ hc₁ hp₁ hst₁ hle₁ hce₁ hm₁
    have hbd := hbound t a c₁ hp₁ hst₁
    apply ih₂ t a c₁ hp₁ hst₁ hm₁ (fuel - hk₁) (by omega) cont
      (fun e b tailBlks tailCalls =>
        R (e.charge (hc₁ + ORACLE_QUERY_RISCV_CYCLES * c₁.blocks) c₁.blocks)
          b (c₁.blocks + tailBlks) (c₁.calls + tailCalls))
    intro u b c₂ h2 hk₂ hc₂ hp₂ hst₂ hle₂ hce₂ hm₂
    have hsub : fuel - hk₁ - hk₂ = fuel - (hk₁ + hk₂) := by omega
    rw [hsub]
    have hres := hcont u b (c₁.add c₂) h2 (hk₁ + hk₂) (hc₁ + hc₂)
      ⟨t, a, c₁, c₂, hp₁, hst₁, hp₂, hst₂, rfl⟩
      (by simp [ExecCost.add]; omega)
      (by simp [ExecCost.add]; omega)
      (by simp [ExecCost.add]; omega) hm₂
    refine hres.conseq ?_
    intro e g tailBlks tailCalls hr
    have hchg : (e.charge (hc₂ + ORACLE_QUERY_RISCV_CYCLES * c₂.blocks) c₂.blocks).charge
          (hc₁ + ORACLE_QUERY_RISCV_CYCLES * c₁.blocks) c₁.blocks =
        e.charge (hc₁ + hc₂ + ORACLE_QUERY_RISCV_CYCLES * (c₁.add c₂).blocks) (c₁.add c₂).blocks := by
      simp only [charge_charge, ExecCost.add]
      congr 1; ring
    rw [hchg]
    simpa [ExecCost.add, Nat.add_assoc] using hr
  | @ghost s α γ g0 y m P _ ih =>
    intro h hm fuel hfuel β cont R hcont
    classical
    have ex : ∀ a, Out (Prod.fst <$> y) a → ∃ g, Out y (a, g) := fun a ha => ha (fun a => ∃ g, Out y (a, g)) <| by
      rw [map_eq_bind_pure_comp]; exact (Out.all y).bind fun x hx => (show ∃ g, Out y (x.1, g) from ⟨x.2, hx⟩)
    obtain ⟨f, hf1, hf2⟩ : ∃ f : α → γ → γ, (∀ a g, Out (Prod.fst <$> y) a → Out y (a, f a g)) ∧ ∀ a g, Out y (a, g) → f a g = g :=
      ⟨fun a g => if Out y (a, g) then g else if h : ∃ g, Out y (a, g) then h.choose else g, fun a g ha => by
        dsimp only; split_ifs with h1 h2
        · exact h1
        · exact h2.choose_spec
        · exact absurd (ex a ha) h2, fun a g h => if_pos h⟩
    rw [← PathInv.congr (f := fun b => cont (b.1, f b.1 b.2)) ((Out.all y).mono fun b hb => by rw [hf2 b.1 b.2 hb])]
    exact execSim_ghost_base g0 (fun b => cont (b.1, f b.1 b.2)) y R _ fun g =>
      ih hm fuel hfuel (fun a => cont (a, f a g)) R fun t a c h' hk hc hp hst hle hce hm' =>
        hcont t (a, f a g) c h' hk hc ⟨hp.1, hf1 a g hp.2⟩ hst hle hce hm'
  | @conseq s α ideal m₁ m₂ P₁ P₂ _ hm' himp ih =>
    intro h hm fuel hfuel β cont R hcont
    apply ih hm fuel (by omega) cont R
    intro t a c h' hk hc hp hst hle hce hm''
    exact hcont t a c h' hk hc (himp t a c hp hst) (Nat.le_trans hst hm') hle hce hm''

theorem emu_kg_limit :
    1900000 + 30 * KeygenTopP.KG_STEPS + ORACLE_QUERY_RISCV_CYCLES * (trBl 3 + 1) + 100 < CYCLE_LIMIT := by
  decide +kernel

/-- Emulated submission bundle (compressed VM keygen + Hybrid VM sign + native verify). -/
def emuImages69 : Program → Image
  | .keygen => emuKeygenImage
  | .verify => images69 .verify
  | .sign   => SgVm.emuSignImage

def emuSubmission69 : Submission :=
  { sizes := { signature := S_BYTES }, layout := layout69, image := emuImages69 }

private theorem readBuffer_of_mem_eq {s1 s2 : MachineState} (hm : ∀ a, s1.getMem a = s2.getMem a)
    (addr n : Nat) : readBuffer s1 addr n = readBuffer s2 addr n := by
  unfold readBuffer; congr 1; apply Finset.sum_congr rfl
  intro i _; simp only [MachineState.getByte, hm]

/-- Emulated keygen simulation: output, exact compressions, and cycle bound `< 2^36`. -/
theorem emu_keygen_sim (sk : SecretKey) :
    ExecSim
      (fun e pk blks _ => e.exit = .success ∧ readBuffer e.state 32 16 = pk ∧
        e.compressions = blks ∧ e.cycles < CYCLE_LIMIT)
      (Riscv.execute emuKeygenImage CYCLE_LIMIT (initialState emuSubmission69 .keygen sk))
      (keygenIdealS searchP sk) := by
  have hinit : initialState emuSubmission69 .keygen sk = emuKgInit sk := by
    simp only [initialState, emuKgInit, emuSubmission69, emuImages69, inputBuffers, layout69, List.foldl]
  have hnat : initialState submission69 .keygen sk = natKgInit sk := by
    simp only [initialState, natKgInit, submission69, images69, inputBuffers, layout69, List.foldl]
  rw [hinit]
  obtain ⟨h0, kboot, hkboot, stboot, hm0⟩ := boot_unpack sk
  rw [← hnat] at hm0
  have hlim := emu_kg_limit
  have hboot_fuel : (CYCLE_LIMIT - kboot) + kboot = CYCLE_LIMIT := by omega
  rw [← hboot_fuel, stboot.execute (CYCLE_LIMIT - kboot)]
  apply ExecSim.map_left (fun r => r.charge kboot 0)
  have hbind : keygenIdealS searchP sk >>= pure = keygenIdealS searchP sk := bind_pure _
  rw [← hbind]
  apply SafeSimRun0.emulate (KeygenTopP.all_run_safe sk) hm0 (CYCLE_LIMIT - kboot) (by omega) pure
  intro t pk c h' hk hc ⟨⟨hfe, h5, h10, hpk, hcost⟩, _⟩ hst hle hce hm'
  obtain ⟨he, ke, hke, ste, hfe_he, _, _, _, _, _, h5_he, h10_he, _, _, hmem_he⟩ :=
    emu_ecall_pre hm' hfe
  have hke_fuel : (CYCLE_LIMIT - kboot - hk - ke) + ke = CYCLE_LIMIT - kboot - hk := by omega
  rw [← hke_fuel, ste.execute (CYCLE_LIMIT - kboot - hk - ke)]
  apply ExecSim.map_left (fun r => r.charge ke 0)
  have h1_fuel : (CYCLE_LIMIT - kboot - hk - ke - 1) + 1 = CYCLE_LIMIT - kboot - hk - ke := by omega
  rw [← h1_fuel, execute_halt (CYCLE_LIMIT - kboot - hk - ke - 1) hfe_he (h5_he.trans h5)]
  apply ExecSim.pure
  have hrb_he : readBuffer he 32 16 = readBuffer h' 32 16 := readBuffer_of_mem_eq hmem_he 32 16
  have hrb_t : readBuffer h' 32 16 = readBuffer t 32 16 :=
    hm'.readBuffer_eq (Or.inl (by decide))
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Execution.charge, h10_he, h10]
  · simp only [Execution.charge]; rw [hrb_he, hrb_t, hpk]
  · simp [Execution.charge]
  · simp only [Execution.charge]
    have hb := Nat.mul_le_mul_left ORACLE_QUERY_RISCV_CYCLES hcost.2
    omega

/-- **`ProgOkP` for the 3,370 B compressed-code VM keygen binary (`-592 B`).** -/
theorem emu_keygen_ok : ProgOkP layout69 emuImages69 .keygen := by
  intro h sk
  have ho := eval_run_output emuSubmission69 .keygen sk h
  have hb := eval_run_compressions emuSubmission69 .keygen sk h
  have hy := eval_run_cycles emuSubmission69 .keygen sk h
  have hc := hashCalls_run emuSubmission69 .keygen sk h
  obtain ⟨h1, h2, h3, h4⟩ := (emu_keygen_sim sk).eval h
  refine ⟨?_, (hb.trans h3).trans (compBlocks_map h _ _).symm,
    (hc.trans ((emu_keygen_sim sk).hashCalls_eq h)).trans (hashCalls_map h _ _).symm, hy ▸ h4⟩
  refine ho.trans ((if_pos h1).trans ?_)
  change some (readBuffer _ 32 16) = evalWithAnswerFn h (some <$> keygenIdealS searchP sk)
  rw [evalWithAnswerFn_map]; exact congrArg some h2

/-- **`ProgOkP` for the Hybrid-VM sign binary (`emuSignImage`).** -/
theorem emu_sign_ok (hT : HtS.TreeRSpec) : ProgOkP layout69 emuImages69 .sign := by
  rintro h ⟨sk, msg⟩
  have hinit : initialState emuSubmission69 .sign (sk, msg) = SgVm.emuSgInit sk msg := by
    simp only [initialState, SgVm.emuSgInit, emuSubmission69, emuImages69, inputBuffers, layout69, List.foldl]
  have S := emu_sign_sim htTree3_hyb
    (Pre0P.pre0_spec (FtsSignP.bgsSign_hyb FtsOwn.buildOwner_spec))
    (htSign_spec_hyb hT) PackP.packSig_cold sk msg
  have ho := eval_run_output emuSubmission69 .sign (sk, msg) h
  have hb := eval_run_compressions emuSubmission69 .sign (sk, msg) h
  have hy := eval_run_cycles emuSubmission69 .sign (sk, msg) h
  have hc := hashCalls_run emuSubmission69 .sign (sk, msg) h
  rw [hinit] at ho hb hy hc
  obtain ⟨h1, h2, h3, h4⟩ := S.eval h
  refine ⟨ho.trans ?_, hb.trans h3, hc.trans (S.hashCalls_eq h), lt_of_eq_of_lt hy h4⟩
  change _ = evalWithAnswerFn h (signIdealS searchP (againU fullUP) sk msg)
  cases hx : evalWithAnswerFn h (signIdealS searchP (againU fullUP) sk msg) with
  | none => rw [hx] at h1; exact if_neg fun hx => by cases h1.symm.trans hx
  | some sig => rw [hx] at h1 h2; exact (if_pos h1).trans (congrArg some (h2 sig rfl))

end ShrincsGolfCandidate.S2769.Machine.Vm
end -- ShrincsGolfCandidate.Match.Machine.VmKeygenOk


section -- ShrincsGolfCandidate.Match.Machine.Unpack
/-! # Lane U: `unpack_sig` (verify) -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.S2795 (FracCodec.decode FracCodec.decode_cons FracCodec.decodeChecked)
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafByteSpecs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.DivLimbs

set_option maxRecDepth 8000

theorem unpackSig_spec (s : MachineState) (hpc : s.pc = VF_PC_unpack_sig) (hgp : s.getReg .x3 = 0x1000#64) (htp : s.getReg .x4 = 0x1000000#64) (sig : Sig) (hro : RodataAt s) (hsig : readBuffer s 80 S_BYTES = sig)
    (hctr0 : ∀ l < 4, s.getMem (BitVec.ofNat 64 (0x1070 + 8 * l)) = 0#64)
    (hsp : StackOK s 80) (hhi : (s.getReg .x2).toNat ≤ RO_R0) :
    ∃ t k cyc, k ≤ 47243 ∧ cyc ≤ 47243 ∧ Steps verifyImage s k cyc t ∧
      match decodeSig sig with
      | none => t.pc = 0xffc#64
      | some p => (t.pc = VF_PC_vf_start + 4#64 ∧ RegsPreserved allClob s t ∧ MemEqOutside [(0x1060, 0x10e0), (0x1800, 0x1fc8), (0x2000, 0x30a0), stk s 80] s t) ∧ SigInMem t p := by
  have hsp' : 0x200000 ≤ (s.getReg .x2).toNat ∧ (s.getReg .x2).toNat < 2 ^ 64 := by
    have := hsp.2.1; have := (s.getReg .x2).isLt; omega
  obtain ⟨t1, g1, i1⟩ := UnpackU.digits_run s hpc hgp htp sig hro hsig hsp hhi
  obtain ⟨t2, g2, p2, i2⟩ := UnpackU.test_run hsp' t1 i1
  rw [Bind2.decodeSig_eq, UnpackU.small_ext, FracCodec.decodeChecked]
  by_cases hN : UnpackU.smallN sig < smallRad.prod
  · rw [if_pos hN] at p2 ⊢
    obtain ⟨t3, g3, i3⟩ := UnpackU.mid_run hsp' t2 i2 hctr0 p2
    obtain ⟨t4, g4, i4⟩ := UnpackU.slots_run hsp' t3 i3
    obtain ⟨t5, g5, i5⟩ := UnpackU.car_start hsp' t4 i4
    obtain ⟨t6, g6, i6⟩ := UnpackU.Go.loop (n := 4) (a := 100) (fun _ hi s hs => UnpackU.car_step hsp' hi s hs) i5
    obtain ⟨t7, g7, p7, i7, q1, q2, q3, q4, q5⟩ := UnpackU.top_run hsp' t6 i6
    obtain ⟨k, c, hk, hc, hst⟩ :=
      ((((((g1.trans g2).trans g3).trans g4).trans g5).trans g6).trans g7).mono (b := 47243) (by decide)
    obtain ⟨regs, frame⟩ := UnpackU.unpack_frame hgp htp i7.fr
    exact ⟨t7, k, c, hk, hc, hst, ⟨p7, regs, frame⟩, UnpackU.sig_in_mem i7.digs q1 q2 q3 q4 q5⟩
  · rw [if_neg hN] at p2 ⊢
    obtain ⟨k, c, hk, hc, hst⟩ := (g1.trans g2).mono (b := 47243) (by decide)
    exact ⟨t2, k, c, hk, hc, hst, p2⟩

/-- The form that `VerifyTop` uses, with one written range instead of two. -/
theorem unpack_spec : UnpackSpec := fun s sig hpc hgp htp hro hsig hctr0 hsp hhi => by
  obtain ⟨t, k, c, hk, hc, hst, h⟩ := unpackSig_spec s hpc hgp htp sig hro hsig hctr0 hsp hhi
  refine ⟨t, k, c, hk, hc, hst, ?_⟩
  cases hd : decodeSig sig with
  | none =>
    rw [hd] at h
    exact h
  | some p =>
    rw [hd] at h
    obtain ⟨⟨r1, r2, r3⟩, h4⟩ := h
    refine ⟨⟨r1, r2, fun a ha => r3 a fun r hr => ?_⟩, h4⟩
    have h2 : a.toNat < 0x1800 ∨ 0x30a0 ≤ a.toNat := ha (0x1800, 0x30a0) (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ha _ (by simp)
    · show a.toNat < 0x1800 ∨ 0x1fc8 ≤ a.toNat; omega
    · show a.toNat < 0x2000 ∨ 0x30a0 ≤ a.toNat; omega
    · exact ha _ (by simp)

end ShrincsGolfCandidate.S2769.Machine
end -- ShrincsGolfCandidate.Match.Machine.Unpack


section -- VerifyOk
namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Top ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2769.Red (Sizes69)
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff compBlocks)
open ShrincsGolfCandidate.S2795.Transfer (calls)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

abbrev VF_OWN : Nat := 253294
theorem vf_sum : ORACLE_QUERY_RISCV_CYCLES * VERIFY_COMPS + VF_OWN ≤ 551400 := by decide

theorem verify_sim (UN : UnpackSpec) (HT : HtSpec) (msg : Message) (pk : PublicKey) (sig : Sig) : ExecSim
    (fun e ok blks _ => e.exit = (if ok then .success else .failure) ∧ e.compressions = blks ∧ e.cycles ≤ ORACLE_QUERY_RISCV_CYCLES * blks + VF_OWN)
    (Riscv.execute verifyImage CYCLE_LIMIT (initialState vfSub .verify (msg, pk, sig))) (verifyIdeal pk msg sig) :=
  VerifyTopP.finish (VerifyTopP.all_run (pk := pk) UN HT pathSlots_spec msg sig) (by decide) fun t ok c ⟨hd, h4⟩ _ => by
    rcases hd with ⟨h1, h2, h3⟩ | ⟨h1, rfl⟩
    · exact Or.inl ⟨h1, h2, by cases ok <;> simp [h3], rfl, by simp only [VF_OWN]; omega⟩
    · exact Or.inr ⟨h1, rfl, rfl, by simp only [VF_OWN]; omega⟩

theorem htVerify_spec (s : MachineState) (hpc : s.pc = VF_PC_ht_verify) (hgp : s.getReg .x3 = 0x1000#64) (htp : s.getReg .x4 = 0x1000000#64) (gd : GoodDigest) (p : ParsedSig) (authTop : Nat) (msg : Node × Node)
    (hp : Encodable p) (hro : RodataAt s) (hsig : SigInMem s p) (hgd : DigMem s gd) (hsl : SlotsInMem s gd.pos p) (hat : TopSlot s authTop)
    (htop : authTop * 2 ^ mBit 3 1 < MERKLE_RADIX) (hdp : ∀ l < 4, DpInMem s (dpA l) (htW l) (htV l)) (hsp : StackOK s 208) (hhi : (s.getReg .x2).toNat + 144 ≤ RO_R0)
    (hL : NodeRegs s .x12 .x13 .x14 msg.1) (hR : NodeRegs s .x15 .x16 .x17 msg.2)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 (0x30a0 + 32 * gd.pos.uLog)) (hhi1 : nodeHiBit msg.1 = 0) (hhi2 : nodeHiBit msg.2 = 0) :
    SimRun verifyImage s (layersM gd.pos p authTop 3 0 msg) 108610 (fun t r c =>
      (RegsPreserved (.x2 :: allClob) s t ∧ MemEqOutside [(0x1000, 0x1060), (0x1260, 0x1310), (0x1360, 0x1380), (0x1600, 0x1780), (0x3600, 0x38d0), ((s.getReg .x2).toNat, (s.getReg .x2).toNat + 144), stk s 208] s t) ∧ Cost c 105472 1733 ∧
      match r with
      | none => t.pc = 0xffc#64
      | some pk => t.pc = VF_PC_vf_end ∧ ∃ raw, HoutAt t raw ∧ pk = pkRootOf raw) :=
  HtVer.run_spec ⟨hp, hro, hsig, hgd, hsl, hat, htop, hdp, hsp.1, hsp.2.1, hhi⟩ hpc hgp htp hL hR hx22 hhi1 hhi2

theorem root_words (raw : BitVec 256) : (pkRootOf raw).extractLsb' 0 64 = raw.extractLsb' 0 64 ∧ (pkRootOf raw).extractLsb' 64 64 = raw.extractLsb' 64 64 := by
  constructor
  · unfold pkRootOf; ext i hi; simp
  · unfold pkRootOf; ext i hi; simp

theorem htVerify_iface : HtSpec := fun s gd p authTop msg hpc hgp htp hp htop hro hsig hgd hsl hat hdp hsp hhi hL hR hx22 hhi1 hhi2 => by
  refine (htVerify_spec s hpc hgp htp gd p authTop msg hp hro hsig hgd hsl hat htop hdp hsp hhi hL hR hx22 hhi1 hhi2).conseq le_rfl ?_
  rintro t r c ⟨h1, h2, h3⟩ _
  refine ⟨h1, HtVer.costMono h2 le_rfl (by decide), ?_⟩
  rcases r with _ | k
  · exact h3
  · obtain ⟨h4, raw, h5, rfl⟩ := h3
    exact ⟨h4, (by simpa using h5 0 (by decide) : t.getMem 0x1040#64 = raw.extractLsb' 0 64).trans (root_words raw).1.symm, (h5 1 (by decide)).trans (root_words raw).2.symm⟩

theorem verify_run (HT : HtSpec) (msg : Message) (pk : PublicKey) (sig : Sig) : ExecSim
    (fun e ok blks _ => e.exit = (if ok then .success else .failure) ∧ e.compressions = blks ∧ e.cycles ≤ ORACLE_QUERY_RISCV_CYCLES * blks + VF_OWN)
    (Riscv.execute verifyImage CYCLE_LIMIT (initialState vfSub .verify (msg, pk, sig))) (verifyIdeal pk msg sig) :=
  verify_sim unpack_spec HT msg pk sig

section
variable {image : Program → Image}

theorem verify_start (hv : image .verify = verifyImage) (msg : Message) (pk : PublicKey) (sig : Sig) :
    initialState (sub69 layout69 image) .verify (msg, pk, sig) = initialState vfSub .verify (msg, pk, sig) := by
  have e : ∀ i : Image, i = verifyImage → initialState (sub69 layout69 fun _ => i) .verify (msg, pk, sig) = initialState vfSub .verify (msg, pk, sig) := by
    rintro i rfl; rfl
  exact e _ hv

theorem verify_eval (HT : HtSpec) (hv : image .verify = verifyImage) (h : Hash) (msg : Message) (pk : PublicKey) (sig : Sig) :
    let r := evalWithAnswerFn h ((sub69 layout69 image).run .verify (msg, pk, sig))
    r.output = evalWithAnswerFn h ((fun ok => if ok then some () else none) <$> verifyIdeal pk msg sig) ∧
      r.compressions = compBlocks h ((fun ok : Bool => if ok then some () else none) <$> verifyIdeal pk msg sig) ∧
      calls h ((sub69 layout69 image).run .verify (msg, pk, sig)) = calls h ((fun ok : Bool => if ok then some () else none) <$> verifyIdeal pk msg sig) ∧
      r.cycles ≤ 551400 := by
  have ho := eval_run_output (sub69 layout69 image) .verify (msg, pk, sig) h
  have hb := eval_run_compressions (sub69 layout69 image) .verify (msg, pk, sig) h
  have hy := eval_run_cycles (sub69 layout69 image) .verify (msg, pk, sig) h
  have hc := hashCalls_run (sub69 layout69 image) .verify (msg, pk, sig) h
  rw [verify_start hv, show (sub69 layout69 image).image .verify = verifyImage from hv] at ho hb hy hc
  obtain ⟨h1, h2, h3⟩ := (verify_run HT msg pk sig).eval h
  have hk := Bud.compBlocks_verifyIdeal_le h pk msg sig
  have hs := vf_sum
  refine ⟨ho.trans ?_, (hb.trans h2).trans (ShrincsGolfCandidate.S2795.Machine.Base.compBlocks_map h _ _).symm, (hc.trans ((verify_run HT msg pk sig).hashCalls_eq h)).trans (hashCalls_map h _ _).symm, ?_⟩
  · rw [evalWithAnswerFn_map]
    cases hx : evalWithAnswerFn h (verifyIdeal pk msg sig) <;> rw [hx] at h1
    · exact if_neg fun hx => by cases h1.symm.trans hx
    · exact if_pos h1
  · rw [hy]; simp only [ORACLE_QUERY_RISCV_CYCLES] at h3 hs; exact h3.trans (by omega)

theorem verify_ok_of (HT : HtSpec) (hv : image .verify = verifyImage) (h : Hash) (input : Input Sizes69 .verify) :
    let r := evalWithAnswerFn h ((sub69 layout69 image).run .verify input)
    r.output = evalWithAnswerFn h (Red.idealProgram .verify input) ∧ r.compressions = compBlocks h (Red.idealProgram .verify input) ∧
      calls h ((sub69 layout69 image).run .verify input) = calls h (Red.idealProgram .verify input) ∧ r.cycles < CYCLE_LIMIT := by
  obtain ⟨msg, pk, sig⟩ := input
  obtain ⟨h1, h2, h3, h4⟩ := verify_eval HT hv h msg pk sig
  exact ⟨h1, h2, h3, lt_of_le_of_lt h4 (by decide)⟩

theorem verify_cycles_of (HT : HtSpec) (hv : image .verify = verifyImage) : (sub69 layout69 image).VerificationCycles 551400 :=
  fun h (msg, pk, sig) => (verify_eval HT hv h msg pk sig).2.2.2

theorem verify_ok (hv : image .verify = verifyImage) (h : Hash) (input : Input Sizes69 .verify) :
    let r := evalWithAnswerFn h ((sub69 layout69 image).run .verify input)
    r.output = evalWithAnswerFn h (Red.idealProgram .verify input) ∧ r.compressions = compBlocks h (Red.idealProgram .verify input) ∧
      calls h ((sub69 layout69 image).run .verify input) = calls h (Red.idealProgram .verify input) ∧ r.cycles < CYCLE_LIMIT :=
  verify_ok_of htVerify_iface hv h input

theorem verify_cycles (hv : image .verify = verifyImage) : (sub69 layout69 image).VerificationCycles 551400 := verify_cycles_of htVerify_iface hv
end

end ShrincsGolfCandidate.S2769.Machine
end -- VerifyOk

namespace ShrincsGolfCandidate.S2769.Draft

open ShrincsGolf
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Top ShrincsGolfCandidate.S2769.SearchP ShrincsGolfCandidate.S2769.Machine ShrincsGolfCandidate.S2769.Machine.Vm

set_option maxRecDepth 16000 in
theorem emuAdmission69 : emuSubmission69.Admission := by decide +kernel

/-- The certificate for the S = 2,757 B VM-compressed keygen + Hybrid-VM sign submission. -/
theorem emu_certificate_of_open (_hU : SgNat.MsUSpecNat) : ShrincsGolf.Certificate emuSubmission69 551400 :=
  certificateP ShrincsGolfCandidate.KeyW.Security.winBill94 emuAdmission69
    (fun
      | .keygen => emu_keygen_ok
      | .sign => emu_sign_ok (HtS.TR.tree_round htTreeU_hyb)
      | .verify => verify_ok rfl)
    (verify_cycles rfl) (by decide)

theorem emu_signature_bytes : emuSubmission69.sizes.signature = 2757 := rfl

end ShrincsGolfCandidate.S2769.Draft
end -- SkelSolution

