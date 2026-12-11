import ShrincsGolfCandidate.Match.Machine.PathBits
import ShrincsGolfCandidate.Match.Machine.Iface
import ShrincsGolfCandidate.Match.Machine.DigCw

/-! # `path_slots`: the code
S=2,758 constants (HI_A 135, HMSG_T 108,200, sig layout) follow altantosun's submission dc167b73 (PR #790).

The top byte of each slot is stored with one `sb`, from b10claude's PR #766; the node base comes from `t0 = 0x3000` of the caller and the
`0x1000` base from `gp`, which `vf_start` sets before the call.
Ported onto abhay's submission cc023e19 (PR #775). The `-0x90` of the row pointer and the `-0x158` of the top-byte pointer sit in the
`lbu`/`ld` offsets (50 words), from bal7hazar's PR #785 (submission 785fa04e).
Ported onto gunjoh001's submission 41866a07 (PR #787). -/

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

theorem blk {k n fuel : Nat} {r : Result} (hrun : symRun {} (cut k n) (PS k) fuel = some r) (h : k + n ≤ 50) (s : MachineState) (hpc : s.pc = PS k) (ho : r.obligs s) :
    Steps verifyImage s r.steps r.cycles (r.toState s) := symRun_sound hrun (CodeAt.sub codeAt_VF_path_slots k n h) s hpc ho

/-- Symbolic start state with `x3 = 0x1000` (set by `vf_start` before the call). -/
def σP : SymState := ⟨RegFile.init.set .x3 (.c 0x1000#64), [], []⟩

theorem σP_toState (s : MachineState) (h3 : s.getReg .x3 = 0x1000#64) : σP.toState s s.pc = s := by
  apply MachineState.ext' <;> try rfl
  funext r
  cases r <;> first | rfl | exact h3.symm

theorem blkP {n fuel : Nat} {r : Result} (hrun : symRunAux {} (cut 0 n) (PS 0) fuel σP = some r) (h : 0 + n ≤ 50) (s : MachineState) (hpc : s.pc = PS 0)
    (h3 : s.getReg .x3 = 0x1000#64) (ho : r.obligs s) : Steps verifyImage s r.steps r.cycles (r.toState s) := by
  have := (symRunAux_sound {} verifyImage s _ _ _ _ r hrun (CodeAt.sub codeAt_VF_path_slots 0 n h) ((Oblig.all_iff s _).mp ho)).1
  rwa [← hpc, σP_toState s h3] at this

theorem regsPreservedP {clob : List Reg} {st : SymState} (h : regFilePreserved (.x3 :: clob) st.regs = true) (hk : st.regs.get .x3 = .c 0x1000#64)
    (s : MachineState) (pc : Word) (h3 : s.getReg .x3 = 0x1000#64) : RegsPreserved clob s (st.toState s pc) := by
  intro r hr
  by_cases e : r = .x3
  · subst e; rw [SymState.toState_getReg, hk, h3]; rfl
  · exact SymState.regsPreserved h s pc r (by simp [e, hr])

shrincs_block a0 := symRunAux {} (cut 0 7) (PS 0) 60 σP
shrincs_block a8 := symRun {} (cut 7 1) (PS 7) 60
shrincs_block a9 := symRun {} (cut 8 1) (PS 8) 60
shrincs_block a10 := symRun {} (cut 9 1) (PS 9) 60
shrincs_block a11 := symRun {} (cut 10 3) (PS 10) 60
shrincs_block a18 := symRun {} (cut 14 35) (PS 14) 60
shrincs_block a56 := symRun {} (cut 49 1) (PS 49) 60

theorem byteAt (s : MachineState) (a b : Nat) (h8 : a % 8 = 0) (hb : b < 8) (ha : a + 8 < 2 ^ 64) :
    s.getByte (BitVec.ofNat 64 (a + b)) = extractByte (s.getMem (BitVec.ofNat 64 a)) b := by
  have e := bv_ofNat_toNat_of_lt (n := a) (by omega)
  have h := getByte_aligned_eq s (BitVec.ofNat 64 a) (by rw [e]; exact h8) 0 b hb (by rw [e]; omega)
  rw [e, Nat.mul_zero, Nat.zero_add, BitVec.add_zero] at h
  exact h

/-- A word of the received signature. -/
theorem sig_word {s : MachineState} {sig : Sig} (h : readBuffer s 80 S_BYTES = sig) (i : Nat) (hi : 8 * i + 8 ≤ 2758) :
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
  x12 : s.getReg .x12 = BitVec.ofNat 64 (0x2000 + 8 * j)
  x13 : s.getReg .x13 = BitVec.ofNat 64 (408 + offs a b j)
  x28 : s.getReg .x28 = BitVec.ofNat 64 (RODATA_LO + (1424 + 36 * (a + 2 * b) + j))
  regs : RegsPreserved leafClob s0 s
  mem : MemEqOutside [(0x30a0, 0x3520)] s0 s
  slot : ∀ i < j, SlotAt s (mnodeA i) (val N (15960 + offs a b i) ((row a b).getD i 0) (hi i)) ((row a b).getD i 0)

/-- `sb` into byte 7 of a dword, as a mask and an or. -/
theorem rb7 (x y : Word) : StoreKind.merge .b x 7 y = x <<< 8 >>> 8 ||| y <<< 56 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [StoreKind.merge]
  rw [replaceByte_getLsbD x 7 _ (by decide) i hi]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  by_cases h : 56 ≤ i
  · have h1 : ¬ 8 + i < 64 := by omega
    have h2 : i - 56 < 8 := by omega
    simp [h, h1, h2, show ¬ i < 56 by omega, show 7 * 8 ≤ i ∧ i < 7 * 8 + 8 from ⟨by omega, by omega⟩]
  · simp [h, show 8 + i < 64 by omega, show ¬ 8 + i < 8 by omega, show i < 56 by omega, show 8 + i - 8 = i by omega]

theorem xor_sh (n : Nat) (hn : n < 2 ^ 64) : (BitVec.ofNat 64 n ^^^ 18446744073709551615#64).toNat % 64 = 63 - n % 64 := by
  rw [show (18446744073709551615#64 : Word) = BitVec.allOnes 64 from rfl, BitVec.xor_allOnes, BitVec.toNat_not, bv_ofNat_toNat_of_lt hn]
  omega

theorem turn {s0 : MachineState} {sig : Sig} {a b j : Nat} {hi : Nat → Nat} {s : MachineState} (hro : RodataAt s0) (hraw : readBuffer s0 80 S_BYTES = sig)
    (ha : a < 2) (hb : b < 2) (hj : j < 36) (hh : s0.getMem (BitVec.ofNat 64 (0x1ea8 + 8 * j)) = BitVec.ofNat 64 (hi j))
    (H : Lp s0 sig.toNat a b hi j s) (hpc : s.pc = PS 13) :
    ∃ t, Steps verifyImage s 36 36 t ∧ Lp s0 sig.toNat a b hi (j + 1) t ∧ t.pc = if j + 1 < 36 then PS 13 else PS 49 := by
  have hk : RODATA_LO = 0xfffa70 := rfl
  have hMB : MEMORY_BYTES = 2 ^ 24 := rfl
  obtain ⟨o1, o2⟩ := (row_ok a ha b hb).1 j hj
  have hB : (row a b).getD j 0 ≤ 19 := (by decide +kernel : ∀ a < 2, ∀ b < 2, ∀ j < 36, (row a b).getD j 0 ≤ 19) a ha b hb j hj
  have get : ∀ n, n < 0x30a0 ∨ 0x3520 ≤ n → n < 2 ^ 64 → s.getMem (BitVec.ofNat 64 n) = s0.getMem (BitVec.ofNat 64 n) := fun n h1 h2 =>
    H.mem _ (by simp only [List.mem_singleton, forall_eq]; rw [bv_ofNat_toNat_of_lt h2]; exact h1)
  have ro : RodataAt s := fun i hi => (get _ (by omega) (by omega)).trans (hro i hi)
  obtain ⟨u, st1, upc, ur, u29, um⟩ := Dig.lbu_ro codeAt_VF_path_slots 13 (w := 0xf70e4e83#32) rfl (rd := .x29) (rs := .x28) (off := 0xf70#12) rfl (by decide) s hpc ro
    (a := 1280 + 36 * (a + 2 * b) + j) (by omega) (by
      rw [H.x28, show signExtend12 0xf70#12 = BitVec.ofNat 64 (2 ^ 64 - 144) from by decide, bv_ofNat_add]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega)
  rw [rob_row a ha b hb j hj] at u29
  have u10 := (ur .x10 (by decide)).trans H.x10
  have u11 := (ur .x11 (by decide)).trans H.x11
  have u12 := (ur .x12 (by decide)).trans H.x12
  have eA : BitVec.ofNat 64 (0x2000 + 8 * j) + 18446744073709551272#64 = BitVec.ofNat 64 (0x1ea8 + 8 * j) := by
    rw [show (18446744073709551272#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 344) from by decide, bv_ofNat_add]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have eA' : u.getReg .x12 + 18446744073709551272#64 = BitVec.ofNat 64 (0x1ea8 + 8 * j) := by rw [u12]; exact eA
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
  have st2 := blk a18 (by decide) u upc (by
    simp only [Result.obligs, a18.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, eA', u10, u12, eA, u13, BitVec.reduceToNat, Nat.reduceMod, sh, BitVec.add_zero, and_true]
    have v : ∀ x y : Nat, (x + y) % 8 = 0 → x + y + 8 ≤ 2 ^ 24 → accessValid (BitVec.ofNat 64 x + BitVec.ofNat 64 y) 8 = true := fun x y h1 h2 => by
      rw [bv_ofNat_add]; exact accessValid_of_align8 h1 h2
    have v1 : ∀ x y : Nat, x + y + 1 ≤ 2 ^ 24 → accessValid (BitVec.ofNat 64 x + BitVec.ofNat 64 y) 1 = true := fun x y h => by
      rw [bv_ofNat_add]; exact accessValid_of_nat _ 1 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega) (Nat.mod_one _)
    refine ⟨v _ 24 ?_ ?_, v _ 16 ?_ ?_, ?_, v1 _ 15 ?_, v _ 8 ?_ ?_, accessValid_of_align8 ?_ ?_, accessValid_of_align8 ?_ ?_, v _ 2040 ?_ ?_, v _ 2032 ?_ ?_, v _ 2024 ?_ ?_⟩ <;>
      (try rw [bv_ofNat_toNat_of_lt (by omega)]) <;> omega)
  set t := a18.res.toState u with ht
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
    simp only [a18.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl <;> simp only [Addr.eval, E.eval, v10, e24, e16, e8, BitVec.add_zero] <;> rintro rfl <;>
      rw [bv_ofNat_toNat_of_lt (by omega)] at hm <;> omega
  have tr : RegsPreserved leafClob u t := SymState.regsPreserved (by decide) u _
  refine ⟨t, Steps.of_eq (st1.trans st2) rfl rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp only [ht, Result.toState_getReg, a18.res, RegFile.get, E.eval, BinOp.eval, u10]
    exact (bv_ofNat_add _ 32).trans (congrArg _ (by omega))
  · simp only [ht, Result.toState_getReg, a18.res, RegFile.get, E.eval, u11]
  · simp only [ht, Result.toState_getReg, a18.res, RegFile.get, E.eval, BinOp.eval, u12]
    exact (bv_ofNat_add _ 8).trans (congrArg _ (by omega))
  · simp only [ht, Result.toState_getReg, a18.res, RegFile.get, E.eval, BinOp.eval, u13, u29]
    rw [show (120#64 : Word) = BitVec.ofNat 64 120 from rfl, bv_ofNat_add]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]; omega
  · simp only [ht, Result.toState_getReg, a18.res, RegFile.get, E.eval, BinOp.eval, u28]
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
      refine ⟨?_, ?_, ?_⟩ <;> simp only [ht, Result.toState_getMem, a18.res, memEval, Addr.eval, E.eval, v10, e24, e16, e8, BitVec.add_zero]
      · rw [if_neg (ne (by omega) (by omega) (by omega)), if_neg (ne (by omega) (by omega) (by omega)), if_neg (ne (by omega) (by omega) (by omega)), if_pos trivial, ← l1, ← f1]
        simp only [BinOp.eval, u13, u29, BitVec.reduceToNat, Nat.reduceMod, sh, q0, q1, w0, w1, sP, sB, xP, Nat.mul_zero, Nat.add_zero, Nat.mul_one]
      · rw [if_neg (ne (by omega) (by omega) (by omega)), if_neg (ne (by omega) (by omega) (by omega)), if_pos trivial, ← l2, ← f1, ← f2]
        simp only [BinOp.eval, rb7, eA', u12, eA, u13, u29, hhw, BitVec.reduceToNat, Nat.reduceMod, sh, q0, q1, q2, w0, w1, w2, sP, sB, xP, xB, Nat.mul_zero, Nat.add_zero, Nat.mul_one]
      · rw [if_pos trivial]
        simp only [BinOp.eval, u29, sB]
        exact (by decide : ∀ B ≤ 19, (1#64 : Word) <<< B + 18446744073709551615#64 = BitVec.ofNat 64 (2 ^ B - 1)) B hB
    · have h := H.slot i (by omega)
      have hAi : mnodeA i = 0x30a0 + 32 * i := by unfold mnodeA; omega
      refine ⟨(tm _ ?_).trans h.lo, (tm _ ?_).trans h.hi, (tm _ ?_).trans h.mask⟩ <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
  · simp only [ht, Result.toState_pc, a18.res, E.eval, BinOp.eval, CmpOp.eval, u10, u11]
    clear * - hj; revert j; decide

/-- The whole loop. -/
theorem loop {s0 : MachineState} {sig : Sig} {a b : Nat} {hi : Nat → Nat} (hro : RodataAt s0) (hraw : readBuffer s0 80 S_BYTES = sig) (ha : a < 2) (hb : b < 2)
    (hh : ∀ j < 36, s0.getMem (BitVec.ofNat 64 (0x1ea8 + 8 * j)) = BitVec.ofNat 64 (hi j)) :
    ∀ (n j : Nat) (s : MachineState), j + (n + 1) = 36 → Lp s0 sig.toNat a b hi j s → s.pc = PS 13 →
      ∃ t, Steps verifyImage s (36 * (n + 1)) (36 * (n + 1)) t ∧ Lp s0 sig.toNat a b hi 36 t ∧ t.pc = PS 49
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
theorem cut_eq (sig : Sig) (o n : Nat) (h : o + n ≤ 4120) : sig.toNat / 2 ^ (15960 + o) % 2 ^ n = ((sig.extractLsb' OFF_STREAM STREAM_BITS).extractLsb' o n).toNat := by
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
  intro s sig p gd hpc h5 g3 hro hraw hdec hsig hdg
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
  have rest : ∀ u : MachineState, u.pc = PS 8 → RegsPreserved leafClob s u → (∀ m, u.getMem m = s.getMem m) →
      u.getReg .x7 = (if (BitVec.ofNat 64 q.lf3.val).ult (BitVec.ofNat 64 312) then 1#64 else 0#64) →
      u.getReg .x28 = BitVec.ofNat 64 (RODATA_LO + 1424 + 36 * shallow 1 q.lf1.val) → u.getReg .x10 = 0x30a0#64 →
      ∃ t k, k ≤ 1600 ∧ Steps verifyImage u k k t ∧ Ret s t leafClob [(0x30a0, 0x3520)] ∧ SlotsInMem t q p := by
    intro u upc ur um u7 u28 u10
    have st1 := blk a9 (by decide) u upc (by simp [Result.obligs, a9.res, Oblig.all])
    have p1 : (a9.res.toState u).pc = if (u.getReg .x7 != 0#64) = true then PS 10 else PS 9 := rfl
    rw [u7, slt_ne (by omega) (by decide)] at p1
    obtain ⟨v, k, hk, st2, vpc, vr, vm, v28⟩ : ∃ v k, k ≤ 1 ∧ Steps verifyImage (a9.res.toState u) k k v ∧ v.pc = PS 10 ∧ RegsPreserved [.x28] u v ∧ (∀ m, v.getMem m = u.getMem m) ∧
        v.getReg .x28 = BitVec.ofNat 64 (RODATA_LO + (1424 + 36 * (shallow 1 q.lf1.val + 2 * shallow 3 q.lf3.val) + 0)) := by
      by_cases h : q.lf3.val < 312
      · rw [if_pos h] at p1
        rw [if_pos h] at s3
        exact ⟨_, 0, by decide, Steps.refl _, p1, SymState.regsPreserved (by decide) u _, fun _ => rfl, u28.trans (congrArg _ (by rw [s3]; omega))⟩
      · rw [if_neg h] at p1
        rw [if_neg h] at s3
        refine ⟨_, 1, le_rfl, blk a10 (by decide) _ p1 (by simp [Result.obligs, a10.res, Oblig.all]), rfl, ?_, fun _ => rfl, ?_⟩
        · exact (SymState.regsPreserved (clob := [.x28]) (by decide) u _).trans (SymState.regsPreserved (clob := [.x28]) (by decide) _ _) (fun _ h => h) (fun _ h => h)
        · change u.getReg .x28 + 72#64 = _
          rw [u28]; exact (bv_ofNat_add _ 72).trans (congrArg _ (by rw [s3]; omega))
    have st3 := blk a11 (by decide) v vpc (by simp [Result.obligs, a11.res, Oblig.all])
    have wr : RegsPreserved leafClob v (a11.res.toState v) := SymState.regsPreserved (by decide) v _
    have v10 : v.getReg .x10 = 0x30a0#64 := (vr .x10 (by decide)).trans u10
    have w10 : (a11.res.toState v).getReg .x10 = 0x30a0#64 :=
      ((SymState.regsPreserved (clob := [.x11, .x12, .x13]) (by decide) v _) .x10 (by decide)).trans v10
    have w11 : (a11.res.toState v).getReg .x11 = 0x3520#64 := by
      change v.getReg .x10 + 1152#64 = _
      rw [v10]; rfl
    obtain ⟨t, st4, L, tpc⟩ := loop (a := shallow 1 q.lf1.val) (b := shallow 3 q.lf3.val) hro hraw (sh_lt _ _) (sh_lt _ _) hh 35 0 (a11.res.toState v) rfl
      ⟨w10.trans rfl, w11, rfl, rfl, v28, (ur.trans vr (c := leafClob) (fun _ h => h) (by decide)).trans wr (fun _ h => h) (fun _ h => h),
        fun m _ => (vm m).trans (um m), fun i hi => absurd hi (Nat.not_lt_zero i)⟩ rfl
    have st5 := blk a56 (by decide) t tpc (by simp [Result.obligs, a56.res, Oblig.all])
    have wm : ∀ m, (a56.res.toState t).getMem m = t.getMem m := fun _ => rfl
    have wr5 : RegsPreserved leafClob s (a56.res.toState t) := L.regs.trans (SymState.regsPreserved (clob := [.x10]) (by decide) t _) (fun _ h => h) (by decide)
    refine ⟨_, _, ?_, Steps.of_eq ((((st1.trans st2).trans st3).trans st4).trans st5) rfl rfl, ⟨?_, wr5, fun m hm => (wm m).trans (L.mem m hm)⟩, fun j hj => ?_⟩
    · simp only [a9.res, a11.res, a56.res]; omega
    · change t.getReg .x1 &&& ~~~1#64 = _
      rw [L.regs .x1 (by decide)]
    · have g := L.slot j hj
      rw [← slotBits_eq, ← slotOff_eq] at g
      have e : val sig.toNat (15960 + slotOff q j) ((slotBits q).getD j 0) (if h : j < N_MERKLE then p.hi ⟨j, h⟩ else 0) = slotBase q p j := by
        rw [val, slotBase, stream_bit hdec]
        refine congrArg _ (congrArg (· * _) ?_)
        have ho : slotOff q j + (120 - (slotBits q).getD j 0) ≤ 4120 := by
          obtain ⟨r1, r2⟩ := row_ok _ (sh_lt 1 q.lf1.val) _ (sh_lt 3 q.lf3.val)
          rw [slotOff_eq, slotBits_eq, ← (r1 j hj).1]
          rcases (show j + 1 < 36 ∨ j + 1 = 36 by omega) with h | h
          · exact (r1 _ h).2.trans (by decide)
          · rw [h, r2]
        exact cut_eq _ _ _ ho
      rw [e] at g
      exact ⟨(wm _).trans g.lo, (wm _).trans g.hi, (wm _).trans g.mask⟩
  have st1 := blkP a0 (by decide) s hpc g3 (by simp [Result.obligs, a0.res, Oblig.all])
  have ur : RegsPreserved leafClob s (a0.res.toState s) := regsPreservedP (by decide) rfl s _ g3
  have um : ∀ m, (a0.res.toState s).getMem m = s.getMem m := fun _ => rfl
  have p1 : (a0.res.toState s).pc = if ((if (s.getMem 4336#64).ult (BitVec.ofNat 64 960) then 1#64 else 0#64) != 0#64) = true then PS 8 else PS 7 := rfl
  have u7 : (a0.res.toState s).getReg .x7 = (if (s.getMem 4352#64).ult (BitVec.ofNat 64 312) then 1#64 else 0#64) := rfl
  have u28 : (a0.res.toState s).getReg .x28 = BitVec.ofNat 64 (RODATA_LO + 1424) := rfl
  have u10 : (a0.res.toState s).getReg .x10 = 0x30a0#64 := by
    change s.getReg .x5 + 160#64 = _
    rw [h5]; rfl
  rw [h1, slt_ne (by omega) (by decide)] at p1
  rw [h3] at u7
  generalize hU : a0.res.toState s = u at *
  by_cases hd : q.lf1.val < 960
  · rw [if_pos hd] at p1 s1
    obtain ⟨t, k, hk, st, g1, g3⟩ := rest u p1 ur um u7 (u28.trans (congrArg _ (by rw [s1]))) u10
    refine ⟨t, _, _, ?_, ?_, st1.trans st, g1, hpad, g3⟩ <;> simp only [a0.res] <;> omega
  · rw [if_neg hd] at p1 s1
    have st2 := blk a8 (by decide) u p1 (by simp [Result.obligs, a8.res, Oblig.all])
    obtain ⟨t, k, hk, st, g1, g3⟩ := rest (a8.res.toState u) rfl
      (ur.trans (SymState.regsPreserved (clob := [.x28]) (by decide) _ _) (fun _ h => h) (by decide)) um u7 (by
        change u.getReg .x28 + 36#64 = _
        rw [u28]; exact (bv_ofNat_add _ 36).trans (congrArg _ (by rw [s1]))) u10
    refine ⟨t, _, _, ?_, ?_, (st1.trans st2).trans st, g1, hpad, g3⟩ <;> simp only [a0.res, a8.res] <;> omega

end ShrincsGolfCandidate.S2769.Machine
