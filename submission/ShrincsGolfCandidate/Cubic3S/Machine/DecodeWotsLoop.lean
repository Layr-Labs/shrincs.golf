import ShrincsGolfCandidate.Cubic3S.Machine.RoDataOps
import ShrincsGolfCandidate.Cubic3S.Machine.DecodeWotsPure
import ShrincsGolfCandidate.Cubic3S.Machine.DecodeWotsBlocks

/-!
# `Cubic3S` `decode_wots` loop refinements (`DecodeWotsLoop.lean`)

Exact machine refinement for `decode_wots` (`decodeWotsCode`, `61` insns, zero stack):
- Works on both `verifyImage` and `signImage` via `CodeAt image base decodeWotsCode`.
- Matches `Codebook.decodeHWots l ans` exactly (`a0 = 1` iff `isSome`).
- On acceptance (`decodeHWots l ans = some d`), populates:
  - `DIGITS[ci] = (d ci).val` for all `ci : Fin (htL l)`
  - `CTRS + 32 = wotsStep1Idx l d`
- Proves tight step/cycle bounds (`steps ≤ 440`, `cyc ≤ 520`), register preservation,
  and memory frame `MemEqOutside [(0x1300, 0x1320), (0x1360, 0x1368)]`.
-/

namespace ShrincsGolfCandidate.Cubic3S.Machine.DecodeWots

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Lib.Rv
open ShrincsGolfCandidate.Cubic3S
open ShrincsGolfCandidate.Cubic3S.Codebook
open ShrincsGolfCandidate.Cubic3S.Machine.Images
open ShrincsGolfCandidate.Cubic3S.Machine.AutoLayout
open ShrincsGolfCandidate.Cubic3S.Machine.Base
open ShrincsGolfCandidate.Cubic3S.Machine.StepMem
open ShrincsGolfCandidate.Cubic3S.Machine.RoDataOps

/-! Inner digit loop (`dw_dloop_spec`), outer word iteration (`dw_word_iter`) and parameter address
    lemmas; split out of `DecodeWots.lean` to keep every file within the LOC / build-time caps. -/

theorem htCnt_ite_pos (l k : Nat) (hl : l < D_LAYERS) :
    0 < (if k = 0 then htCnt0 l else if k = 1 then htCnt1 l else htCnt2 l) := by
  have hcb := htCnt_bounds l hl
  split_ifs with h0 h1 <;> omega

theorem htParamAddr_eq (l : Nat) (hl : l < D_LAYERS) (off : Nat) (hoff : off < 64) :
    ((BitVec.ofNat 64 l <<< 6) + 0xffff00#64) + BitVec.ofNat 64 off =
    RODATA_BASE + BitVec.ofNat 64 (400 + 64 * l + off) := by
  unfold D_LAYERS at hl
  rcases show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega with rfl | rfl | rfl | rfl <;>
  · apply BitVec.eq_of_toNat_eq
    simp only [show (BitVec.ofNat 64 0 <<< 6) + 0xffff00#64 = 0xffff00#64 from rfl,
      show (BitVec.ofNat 64 1 <<< 6) + 0xffff00#64 = 0xffff40#64 from rfl,
      show (BitVec.ofNat 64 2 <<< 6) + 0xffff00#64 = 0xffff80#64 from rfl,
      show (BitVec.ofNat 64 3 <<< 6) + 0xffff00#64 = 0xffffc0#64 from rfl,
      BitVec.toNat_add, bv_toNat_ofNat_mod, RODATA_BASE_toNat, RODATA_LO]
    omega

theorem htAddr24_eq (l : Nat) :
    (BitVec.ofNat 64 l <<< 6) + 0xffff18#64 = ((BitVec.ofNat 64 l <<< 6) + 0xffff00#64) + 24#64 := by
  rw [BitVec.add_assoc]; rfl

theorem htParamAddr_valid (l : Nat) (hl : l < D_LAYERS) (off : Nat) (hoff : off + 8 ≤ 64) (hal : off % 8 = 0) :
    accessValid (((BitVec.ofNat 64 l <<< 6) + 0xffff00#64) + BitVec.ofNat 64 off) 8 = true := by
  rw [htParamAddr_eq l hl off (by omega)]
  apply accessValid_of_nat
  · rw [roData_addr_toNat (400 + 64 * l + off) (by unfold D_LAYERS RODATA_LEN at *; omega)]
    simp only [RODATA_LO, MEMORY_BYTES]; unfold D_LAYERS at hl; omega
  · rw [roData_addr_toNat (400 + 64 * l + off) (by unfold D_LAYERS RODATA_LEN at *; omega)]
    simp only [RODATA_LO]; omega

/-! ============================================================================
    SECTION 3: Inner Digit Loop (`dw_dloop`, `[31..47)`)
    ============================================================================ -/

theorem dw_dloop_spec {image : Image} {base : Word}
    (hcode : CodeAt image base decodeWotsCode)
    (l : Nat) (hl : l < D_LAYERS)
    (rem : Nat) (hremPos : 0 < rem) :
    ∀ (ci x sum0 s1cnt0 s1idx0 : Nat)
      (hci : ci + rem ≤ htL l) (hx : x < 2 ^ 64)
      (hsum : sum0 + 128 * rem < 2 ^ 64) (hs1 : s1cnt0 + rem < 2 ^ 64)
      (ht0 ht1 hk : Word) (s : MachineState),
      s.pc = base + BitVec.ofNat 64 (4 * 31) →
      s.getReg .x5 = ht0 →
      s.getReg .x6 = ht1 →
      s.getReg .x7 = BitVec.ofNat 64 x →
      s.getReg .x11 = BitVec.ofNat 64 (htWLo l) →
      s.getReg .x12 = BitVec.ofNat 64 (htLHi l) →
      s.getReg .x14 = BitVec.ofNat 64 ci →
      s.getReg .x15 = BitVec.ofNat 64 sum0 →
      s.getReg .x16 = BitVec.ofNat 64 s1cnt0 →
      s.getReg .x17 = BitVec.ofNat 64 s1idx0 →
      s.getReg .x28 = BitVec.ofNat 64 rem →
      s.getReg .x31 = hk →
      ∃ t : MachineState, ∃ st cyc,
        st ≤ 16 * rem ∧ cyc ≤ 22 * rem ∧
        Steps image s st cyc t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 47) ∧
        t.getReg .x5 = ht0 ∧
        t.getReg .x6 = ht1 ∧
        t.getReg .x11 = BitVec.ofNat 64 (htWLo l) ∧
        t.getReg .x12 = BitVec.ofNat 64 (htLHi l) ∧
        t.getReg .x14 = BitVec.ofNat 64 (ci + rem) ∧
        t.getReg .x15 = BitVec.ofNat 64 (sum0 + (dwUnpack l rem ci x).foldl (· + ·) 0) ∧
        t.getReg .x16 = BitVec.ofNat 64 (dwListS1Cnt l ci (dwUnpack l rem ci x) s1cnt0) ∧
        t.getReg .x17 = BitVec.ofNat 64 (dwListS1Idx l ci (dwUnpack l rem ci x) s1idx0) ∧
        t.getReg .x31 = hk ∧
        (∀ j < rem, t.getByte (ADDR_DIGITS + BitVec.ofNat 64 (ci + j)) =
          BitVec.ofNat 8 ((dwUnpack l rem ci x).getD j 0)) ∧
        (∀ a : Word, a.toNat < 0x1300 + ci ∨ 0x1300 + ci + rem ≤ a.toNat → t.getByte a = s.getByte a) ∧
        RegsPreserved decodeWotsClob s t ∧
        MemEqOutside [(0x1300, 0x1320)] s t := by
  have hcb := htCnt_bounds l hl
  induction rem with
  | zero => omega
  | succ rem' ih =>
    intro ci x sum0 s1cnt0 s1idx0 hci hx hsum hs1 ht0 ht1 hk s hpc
      h5 h6 h7 h11 h12 h14 h15 h16 h17 h28 h31
    set b := htBase l ci with hbDef
    have hbPos : 0 < b := htBase_pos l ci
    have hbGe2 : 2 ≤ b := htBase_ge_two l ci
    have hbLt : b < 128 := htBase_lt_128 l ci hl
    have hbEq : b = htWLo l + (if ci < htLHi l then 1 else 0) := htBase_eq_wlo l ci hl
    have hdLt : x % b < b := Nat.mod_lt x hbPos
    -- 1. `dwDStep0` (`[31..37)`, 6 steps, 10 cycles)
    have hsub0 : CodeAt image (base + BitVec.ofNat 64 (4 * 31)) dwDStep0 := dwDStep0_at hcode
    have hst0 := symRun_reloc dwSymDS0 dwIndepDS0 hsub0 s hpc trivial
    set u0 := dwSymDS0.res.st.toState s (dwSymDS0.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 31) - 0x1000#64)) with hu0
    have hregs0 : RegsPreserved decodeWotsClob s u0 := SymState.regsPreserved dwPresDS0 s _
    have hmem0 : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil dwNilDS0 s _
    have hu0Base : BitVec.ofNat 64 (htWLo l) + (if BitVec.ult (BitVec.ofNat 64 ci) (BitVec.ofNat 64 (htLHi l)) then (1 : Word) else (0 : Word)) =
        BitVec.ofNat 64 b := by
      have hcmp : BitVec.ult (BitVec.ofNat 64 ci) (BitVec.ofNat 64 (htLHi l)) = decide (ci < htLHi l) := by
        simp only [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : ci < 2 ^ 64),
          bv_ofNat_toNat_of_lt (by omega : htLHi l < 2 ^ 64)]
      rw [hcmp, hbEq]
      by_cases hlt : ci < htLHi l
      · simp only [hlt, decide_true, ↓reduceIte]; exact bv_ofNat_add (htWLo l) 1
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero,
          show (0 : Word) = 0#64 from rfl, BitVec.add_zero]
    have hu0_7 : u0.getReg .x7 = BitVec.ofNat 64 (x / b) := by
      simp only [hu0, SymState.toState_getReg, dwSymDS0.res, RegFile.get, E.eval, BinOp.eval,
        h7, h11, h12, h14, hu0Base]
      exact rv64_divu_ofNat' x b hx hbPos (by omega)
    have hu0_30 : u0.getReg .x30 = BitVec.ofNat 64 (x % b) := by
      simp only [hu0, SymState.toState_getReg, dwSymDS0.res, RegFile.get, E.eval, BinOp.eval,
        h7, h11, h12, h14, hu0Base]
      exact rv64_remu_ofNat' x b hx hbPos (by omega)
    have hu0_29 : u0.getReg .x29 = BitVec.ofNat 64 (b - 2) := by
      simp only [hu0, SymState.toState_getReg, dwSymDS0.res, RegFile.get, E.eval, BinOp.eval,
        h11, h12, h14, hu0Base]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    have hu0_keep :
        u0.getReg .x5 = ht0 ∧ u0.getReg .x6 = ht1 ∧
        u0.getReg .x11 = BitVec.ofNat 64 (htWLo l) ∧ u0.getReg .x12 = BitVec.ofNat 64 (htLHi l) ∧
        u0.getReg .x14 = BitVec.ofNat 64 ci ∧ u0.getReg .x15 = BitVec.ofNat 64 sum0 ∧
        u0.getReg .x16 = BitVec.ofNat 64 s1cnt0 ∧ u0.getReg .x17 = BitVec.ofNat 64 s1idx0 ∧
        u0.getReg .x28 = BitVec.ofNat 64 (rem' + 1) ∧ u0.getReg .x31 = hk := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp only [hu0, SymState.toState_getReg, dwSymDS0.res, RegFile.get, E.eval,
          h5, h6, h11, h12, h14, h15, h16, h17, h28, h31]
    -- 2. Branch on `x % b = b - 2` (`dwDS1` if equal, skip if not) -> reaches `dw_ns1` (`off 39`)
    set s1cnt1 := if x % b = b - 2 then s1cnt0 + 1 else s1cnt0
    set s1idx1 := if x % b = b - 2 then ci else s1idx0
    have hns1 : ∃ u1 : MachineState, ∃ st1 cyc1,
        st1 ≤ 8 ∧ cyc1 ≤ 14 ∧
        Steps image s st1 cyc1 u1 ∧
        u1.pc = base + BitVec.ofNat 64 (4 * 39) ∧
        u1.getReg .x5 = ht0 ∧ u1.getReg .x6 = ht1 ∧
        u1.getReg .x7 = BitVec.ofNat 64 (x / b) ∧
        u1.getReg .x11 = BitVec.ofNat 64 (htWLo l) ∧ u1.getReg .x12 = BitVec.ofNat 64 (htLHi l) ∧
        u1.getReg .x14 = BitVec.ofNat 64 ci ∧ u1.getReg .x15 = BitVec.ofNat 64 sum0 ∧
        u1.getReg .x16 = BitVec.ofNat 64 s1cnt1 ∧ u1.getReg .x17 = BitVec.ofNat 64 s1idx1 ∧
        u1.getReg .x28 = BitVec.ofNat 64 (rem' + 1) ∧ u1.getReg .x30 = BitVec.ofNat 64 (x % b) ∧
        u1.getReg .x31 = hk ∧
        RegsPreserved decodeWotsClob s u1 ∧
        (∀ a, u1.getMem a = s.getMem a) := by
      have hbm : (BitVec.ofNat 64 (x % b) != BitVec.ofNat 64 (b - 2)) = decide (x % b ≠ b - 2) := by
        by_cases h : x % b = b - 2
        · simp [h]
        · simp only [h, not_false_eq_true, decide_true, bne_iff_ne, ne_eq]
          intro heq; apply h
          have := congrArg BitVec.toNat heq
          rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this
          exact this
      by_cases hm : x % b = b - 2
      · have hu0pc : u0.pc = base + BitVec.ofNat 64 (4 * 37) := by
          simp only [hu0, SymState.toState_pc, dwSymDS0.res, E.eval, CmpOp.eval, BinOp.eval,
            h7, h11, h12, h14, hu0Base]
          have hrem : rv64_remu (BitVec.ofNat 64 x) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (x % b) :=
            rv64_remu_ofNat' x b hx hbPos (by omega)
          have hsub : BitVec.ofNat 64 b + 0xfffffffffffffffe#64 = BitVec.ofNat 64 (b - 2) := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
            omega
          rw [hrem, hsub, hbm, show decide (x % b ≠ b - 2) = false by simp [hm]]
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 31)) (BitVec.ofNat 64 (4 * 6))
        have hsub1 : CodeAt image (base + BitVec.ofNat 64 (4 * 37)) dwDS1 := dwDS1_at hcode
        have hst1 := symRun_reloc dwSymDS1 dwIndepDS1 hsub1 u0 hu0pc trivial
        set u1 := dwSymDS1.res.st.toState u0 (dwSymDS1.res.pc.eval u0 + (base + BitVec.ofNat 64 (4 * 37) - 0x1000#64)) with hu1
        refine ⟨u1, 8, 14, by decide, by decide, Steps.of_eq (hst0.trans hst1) (by rfl) (by rfl), ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          hregs0.trans (SymState.regsPreserved dwPresDS1 u0 _) (fun _ h => h) (fun _ h => h),
          fun a => (SymState.memEq_of_nil dwNilDS1 u0 _ a).trans (hmem0 a)⟩
        · simp only [hu1, SymState.toState_pc, dwSymDS1.res, E.eval]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 37)) (BitVec.ofNat 64 (4 * 2))
        · simp only [hu1, SymState.toState_getReg, dwSymDS1.res, RegFile.get, E.eval, hu0_keep.1]
        · simp only [hu1, SymState.toState_getReg, dwSymDS1.res, RegFile.get, E.eval, hu0_keep.2.1]
        · simp only [hu1, SymState.toState_getReg, dwSymDS1.res, RegFile.get, E.eval, hu0_7]
        · simp only [hu1, SymState.toState_getReg, dwSymDS1.res, RegFile.get, E.eval, hu0_keep.2.2.1]
        · simp only [hu1, SymState.toState_getReg, dwSymDS1.res, RegFile.get, E.eval, hu0_keep.2.2.2.1]
        · simp only [hu1, SymState.toState_getReg, dwSymDS1.res, RegFile.get, E.eval, hu0_keep.2.2.2.2.1]
        · simp only [hu1, SymState.toState_getReg, dwSymDS1.res, RegFile.get, E.eval, hu0_keep.2.2.2.2.2.1]
        · simp only [hu1, SymState.toState_getReg, dwSymDS1.res, RegFile.get, E.eval, BinOp.eval,
            hu0_keep.2.2.2.2.2.2.1, s1cnt1, hm, ↓reduceIte]
          exact bv_ofNat_add s1cnt0 1
        · simp only [hu1, SymState.toState_getReg, dwSymDS1.res, RegFile.get, E.eval,
            hu0_keep.2.2.2.2.1, s1idx1, hm, ↓reduceIte]
        · simp only [hu1, SymState.toState_getReg, dwSymDS1.res, RegFile.get, E.eval, hu0_keep.2.2.2.2.2.2.2.2.1]
        · simp only [hu1, SymState.toState_getReg, dwSymDS1.res, RegFile.get, E.eval, hu0_30]
        · simp only [hu1, SymState.toState_getReg, dwSymDS1.res, RegFile.get, E.eval, hu0_keep.2.2.2.2.2.2.2.2.2]
      · have hu0pc : u0.pc = base + BitVec.ofNat 64 (4 * 39) := by
          simp only [hu0, SymState.toState_pc, dwSymDS0.res, E.eval, CmpOp.eval, BinOp.eval,
            h7, h11, h12, h14, hu0Base]
          have hrem : rv64_remu (BitVec.ofNat 64 x) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (x % b) :=
            rv64_remu_ofNat' x b hx hbPos (by omega)
          have hsub : BitVec.ofNat 64 b + 0xfffffffffffffffe#64 = BitVec.ofNat 64 (b - 2) := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
            omega
          rw [hrem, hsub, hbm, show decide (x % b ≠ b - 2) = true by simp [hm]]
          simp only [↓reduceIte]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 31)) (BitVec.ofNat 64 (4 * 8))
        refine ⟨u0, 6, 12, by decide, by decide, Steps.of_eq hst0 (by rfl) (by rfl), hu0pc,
          hu0_keep.1, hu0_keep.2.1, hu0_7, hu0_keep.2.2.1, hu0_keep.2.2.2.1, hu0_keep.2.2.2.2.1,
          hu0_keep.2.2.2.2.2.1, by simp [s1cnt1, hm, hu0_keep.2.2.2.2.2.2.1],
          by simp [s1idx1, hm, hu0_keep.2.2.2.2.2.2.2.1], hu0_keep.2.2.2.2.2.2.2.2.1,
          hu0_30, hu0_keep.2.2.2.2.2.2.2.2.2, hregs0, hmem0⟩
    obtain ⟨u1, st1, cyc1, hst1Le, hcyc1Le, hst1, hu1pc, hu1_5, hu1_6, hu1_7, hu1_11, hu1_12,
      hu1_14, hu1_15, hu1_16, hu1_17, hu1_28, hu1_30, hu1_31, hregs1, hmem1⟩ := hns1
    -- 3. `dwDAddr` (`[39..42)`) + `sb t5, 0(t4)` (`off 42`) + `dwDTail` (`[43..47)`)
    have hsubA : CodeAt image (base + BitVec.ofNat 64 (4 * 39)) dwDAddr := dwDAddr_at hcode
    have hstA := symRun_reloc dwSymDA dwIndepDA hsubA u1 hu1pc trivial
    set u2 := dwSymDA.res.st.toState u1 (dwSymDA.res.pc.eval u1 + (base + BitVec.ofNat 64 (4 * 39) - 0x1000#64)) with hu2
    have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 42) := by
      simp only [hu2, SymState.toState_pc, dwSymDA.res, E.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 39)) (BitVec.ofNat 64 (4 * 3))
    have hregs2 : RegsPreserved decodeWotsClob s u2 :=
      hregs1.trans (SymState.regsPreserved dwPresDA u1 _) (fun _ h => h) (fun _ h => h)
    have hmem2 : ∀ a, u2.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil dwNilDA u1 _ a).trans (hmem1 a)
    have hu2_29 : u2.getReg .x29 = ADDR_DIGITS + BitVec.ofNat 64 ci := by
      simp only [hu2, SymState.toState_getReg, dwSymDA.res, RegFile.get, E.eval, BinOp.eval, hu1_14, ADDR_DIGITS]
      exact BitVec.add_comm _ _
    have hu2_30 : u2.getReg .x30 = BitVec.ofNat 64 (x % b) := by
      simp only [hu2, SymState.toState_getReg, dwSymDA.res, RegFile.get, E.eval, hu1_30]
    have hsb := Steps.of_sb (rs1 := .x29) (rs2 := .x30) (off := 0#12)
      (by rw [dwFetch42 hcode u2 hu2pc]; rfl)
      (by
        rw [hu2_29, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]; apply accessValid_of_nat
        · simp only [BitVec.toNat_add, bv_toNat_ofNat_mod, ADDR_DIGITS, MEMORY_BYTES]; omega
        · exact Nat.mod_one _)
    set u3 := (u2.setByte (u2.getReg .x29 + signExtend12 0#12) ((u2.getReg .x30).extractLsb' 0 8)).setPC (u2.pc + 4#64) with hu3
    have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 43) := by
      change u2.pc + 4#64 = _; rw [hu2pc, BitVec.add_assoc]; rfl
    have haddrSB : u2.getReg .x29 + signExtend12 0#12 = ADDR_DIGITS + BitVec.ofNat 64 ci := by
      rw [hu2_29, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
    have hvalSB : (u2.getReg .x30).extractLsb' 0 8 = BitVec.ofNat 8 (x % b) := by
      rw [hu2_30]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    have hmem3 : MemEqOutside [(0x1300, 0x1320)] s u3 := fun a ha => by
      rw [hu3, MachineState.getMem_setPC, haddrSB]
      have hdisj := ha (0x1300, 0x1320) List.mem_cons_self
      rw [getMem_setByte_ne _ _ _ _ (fun heq => by
        have := congrArg BitVec.toNat heq
        rw [alignToDword_toNat, BitVec.toNat_add, BitVec.toNat_ofNat] at this
        simp [ADDR_DIGITS] at this; omega)]
      exact hmem2 a
    have hsubT : CodeAt image (base + BitVec.ofNat 64 (4 * 43)) dwDTail := dwDTail_at hcode
    have hstT := symRun_reloc dwSymDT dwIndepDT hsubT u3 hu3pc trivial
    set u4 := dwSymDT.res.st.toState u3 (dwSymDT.res.pc.eval u3 + (base + BitVec.ofNat 64 (4 * 43) - 0x1000#64)) with hu4
    have hregs4 : RegsPreserved decodeWotsClob s u4 :=
      (hregs2.trans (fun r hr => by rw [hu3, MachineState.getReg_setPC]; exact setByte_regsPreserved _ _ _ _ r hr)
        (fun _ h => h) (fun _ h => h)).trans (SymState.regsPreserved dwPresDT u3 _) (fun _ h => h) (fun _ h => h)
    have hmemDT : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil dwNilDT u3 _
    have hmem4 : MemEqOutside [(0x1300, 0x1320)] s u4 := fun a ha => (hmemDT a).trans (hmem3 a ha)
    have hu4Byte : ∀ a, u4.getByte a = u3.getByte a := fun a => by simp [MachineState.getByte, hmemDT]
    have hu2Byte : ∀ a, u2.getByte a = s.getByte a := fun a => by simp [MachineState.getByte, hmem2]
    have hstA_eq : dwSymDA.res.steps = 3 ∧ dwSymDA.res.cycles = 3 := ⟨rfl, rfl⟩
    have hstT_eq : dwSymDT.res.steps = 4 ∧ dwSymDT.res.cycles = 4 := ⟨rfl, rfl⟩
    have hstepOne : Steps image s (st1 + 8) (cyc1 + 8) u4 :=
      Steps.of_eq (((hst1.trans hstA).trans hsb).trans hstT) (by omega) (by omega)
    have hu3_reg : ∀ r : Reg, u3.getReg r = u2.getReg r := fun r => by rw [hu3, MachineState.getReg_setPC]; rfl
    have hu3_14 : u3.getReg .x14 = BitVec.ofNat 64 ci := by
      rw [hu3_reg]; simp only [hu2, SymState.toState_getReg, dwSymDA.res, RegFile.get, E.eval, hu1_14]
    have hu3_15 : u3.getReg .x15 = BitVec.ofNat 64 sum0 := by
      rw [hu3_reg]; simp only [hu2, SymState.toState_getReg, dwSymDA.res, RegFile.get, E.eval, hu1_15]
    have hu3_16 : u3.getReg .x16 = BitVec.ofNat 64 s1cnt1 := by
      rw [hu3_reg]; simp only [hu2, SymState.toState_getReg, dwSymDA.res, RegFile.get, E.eval, hu1_16]
    have hu3_17 : u3.getReg .x17 = BitVec.ofNat 64 s1idx1 := by
      rw [hu3_reg]; simp only [hu2, SymState.toState_getReg, dwSymDA.res, RegFile.get, E.eval, hu1_17]
    have hu3_28 : u3.getReg .x28 = BitVec.ofNat 64 (rem' + 1) := by
      rw [hu3_reg]; simp only [hu2, SymState.toState_getReg, dwSymDA.res, RegFile.get, E.eval, hu1_28]
    have hu3_30 : u3.getReg .x30 = BitVec.ofNat 64 (x % b) := (hu3_reg .x30).trans hu2_30
    have hu4_5 : u4.getReg .x5 = ht0 := by
      simp only [hu4, SymState.toState_getReg, dwSymDT.res, RegFile.get, E.eval, hu3_reg, hu2, dwSymDA.res, hu1_5]
    have hu4_6 : u4.getReg .x6 = ht1 := by
      simp only [hu4, SymState.toState_getReg, dwSymDT.res, RegFile.get, E.eval, hu3_reg, hu2, dwSymDA.res, hu1_6]
    have hu4_7 : u4.getReg .x7 = BitVec.ofNat 64 (x / b) := by
      simp only [hu4, SymState.toState_getReg, dwSymDT.res, RegFile.get, E.eval, hu3_reg, hu2, dwSymDA.res, hu1_7]
    have hu4_11 : u4.getReg .x11 = BitVec.ofNat 64 (htWLo l) := by
      simp only [hu4, SymState.toState_getReg, dwSymDT.res, RegFile.get, E.eval, hu3_reg, hu2, dwSymDA.res, hu1_11]
    have hu4_12 : u4.getReg .x12 = BitVec.ofNat 64 (htLHi l) := by
      simp only [hu4, SymState.toState_getReg, dwSymDT.res, RegFile.get, E.eval, hu3_reg, hu2, dwSymDA.res, hu1_12]
    have hu4_14 : u4.getReg .x14 = BitVec.ofNat 64 (ci + 1) := by
      simp only [hu4, SymState.toState_getReg, dwSymDT.res, RegFile.get, E.eval, BinOp.eval, hu3_14]
      exact bv_ofNat_add ci 1
    have hu4_15 : u4.getReg .x15 = BitVec.ofNat 64 (sum0 + x % b) := by
      simp only [hu4, SymState.toState_getReg, dwSymDT.res, RegFile.get, E.eval, BinOp.eval, hu3_15, hu3_30]
      exact bv_ofNat_add sum0 (x % b)
    have hu4_16 : u4.getReg .x16 = BitVec.ofNat 64 s1cnt1 := by
      simp only [hu4, SymState.toState_getReg, dwSymDT.res, RegFile.get, E.eval, hu3_16]
    have hu4_17 : u4.getReg .x17 = BitVec.ofNat 64 s1idx1 := by
      simp only [hu4, SymState.toState_getReg, dwSymDT.res, RegFile.get, E.eval, hu3_17]
    have hu4_28 : u4.getReg .x28 = BitVec.ofNat 64 rem' := by
      simp only [hu4, SymState.toState_getReg, dwSymDT.res, RegFile.get, E.eval, BinOp.eval, hu3_28]
      exact bv_ofNat_add_neg1 (by omega)
    have hu4_31 : u4.getReg .x31 = hk := by
      simp only [hu4, SymState.toState_getReg, dwSymDT.res, RegFile.get, E.eval, hu3_reg, hu2, dwSymDA.res, hu1_31]
    have hdec : BitVec.ofNat 64 (rem' + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 rem' :=
      bv_ofNat_add_neg1 (by omega)
    cases rem' with
    | zero =>
      have hu4pc : u4.pc = base + BitVec.ofNat 64 (4 * 47) := by
        simp only [hu4, SymState.toState_pc, dwSymDT.res, E.eval, CmpOp.eval, BinOp.eval, hu3_28, hdec]
        simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 43)) (BitVec.ofNat 64 (4 * 4))
      refine ⟨u4, st1 + 8, cyc1 + 8, by omega, by omega, hstepOne, hu4pc,
        hu4_5, hu4_6, hu4_11, hu4_12, hu4_14,
        by simpa [dwUnpack] using hu4_15,
        by simpa [dwUnpack, dwListS1Cnt, s1cnt1] using hu4_16,
        by simpa [dwUnpack, dwListS1Idx, s1idx1] using hu4_17,
        hu4_31, ?_, ?_, hregs4, hmem4⟩
      · intro j hj; have : j = 0 := by omega
        subst this
        rw [Nat.add_zero, hu4Byte, hu3, getByte_setPC, haddrSB, hvalSB, getByte_setByte_eq]
        rfl
      · intro a ha
        rw [hu4Byte, hu3, getByte_setPC, haddrSB,
          getByte_setByte_ne _ _ _ _ (fun heq => by
            have := congrArg BitVec.toNat heq; rw [BitVec.toNat_add, BitVec.toNat_ofNat] at this
            simp [ADDR_DIGITS] at this; omega), hu2Byte]
    | succ rem'' =>
      have hu4pc : u4.pc = base + BitVec.ofNat 64 (4 * 31) := by
        simp only [hu4, SymState.toState_pc, dwSymDT.res, E.eval, CmpOp.eval, BinOp.eval, hu3_28, hdec]
        have hne0 : (BitVec.ofNat 64 (rem'' + 1) != 0#64) = true := by
          simp only [bne_iff_ne, ne_eq]
          intro heq; have := congrArg BitVec.toNat heq
          rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this
        rw [hne0]; simp only [↓reduceIte]
        simpa using bv_reloc_pc base (BitVec.ofNat 64 (4 * 43)) 0xffffffffffffffd0#64
      obtain ⟨t, st2, cyc2, hst2Le, hcyc2Le, hst2, htpc, ht5, ht6, ht11, ht12, ht14, ht15, ht16, ht17,
        ht31, htDig, htOth, htRegs, htMem⟩ :=
        ih (by omega) (ci + 1) (x / b) (sum0 + x % b) s1cnt1 s1idx1
          (by omega) (by have := Nat.div_le_self x b; omega) (by omega)
          (by by_cases hm : x % b = b - 2 <;> simp only [s1cnt1, hm, ↓reduceIte] <;> omega) ht0 ht1 hk u4 hu4pc
          hu4_5 hu4_6 hu4_7 hu4_11 hu4_12 hu4_14 hu4_15 hu4_16 hu4_17 hu4_28 hu4_31
      refine ⟨t, st1 + 8 + st2, cyc1 + 8 + cyc2, by omega, by omega, hstepOne.trans hst2, htpc,
        ht5, ht6, ht11, ht12,
        by simpa [Nat.add_assoc, Nat.add_comm 1] using ht14,
        ?_,
        by simpa [dwUnpack, dwListS1Cnt, s1cnt1] using ht16,
        by simpa [dwUnpack, dwListS1Idx, s1idx1] using ht17,
        ht31, ?_, ?_,
        hregs4.trans htRegs (fun _ h => h) (fun _ h => h),
        fun a ha => (htMem a ha).trans (hmem4 a ha)⟩
      · rw [dwUnpack, List.foldl_cons, Nat.zero_add, foldl_add_shift, ← Nat.add_assoc]; exact ht15
      · intro j hj
        cases j with
        | zero =>
          rw [Nat.add_zero, htOth _ (Or.inl (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp [ADDR_DIGITS]; omega)),
              hu4Byte, hu3, getByte_setPC, haddrSB, hvalSB, getByte_setByte_eq]
          rfl
        | succ j' =>
          have h1 : ci + (j' + 1) = (ci + 1) + j' := by omega
          rw [h1, htDig j' (by omega)]
          rfl
      · intro a ha
        rw [htOth a (by omega), hu4Byte, hu3, getByte_setPC, haddrSB,
          getByte_setByte_ne _ _ _ _ (fun heq => by
            have := congrArg BitVec.toNat heq; rw [BitVec.toNat_add, BitVec.toNat_ofNat] at this
            simp [ADDR_DIGITS] at this; omega), hu2Byte]

/-! ============================================================================
    SECTION 4: Outer 3-Word Loop (`dw_wloop`, `[26..50)`) & Full `decodeWots_spec`
    ============================================================================ -/

theorem dw_word_iter {image : Image} {base : Word}
    (hcode : CodeAt image base decodeWotsCode)
    (l k ci sum0 s1cnt0 s1idx0 : Nat) (hl : l < D_LAYERS) (hk : k < 3)
    (ans : BitVec 256) (s : MachineState)
    (hro : RoDataAt s) (hhout : HoutAt s ans)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 26))
    (h5 : s.getReg .x5 = (BitVec.ofNat 64 l <<< 6) + 0xffff00#64)
    (h6 : s.getReg .x6 = ADDR_HOUT)
    (h11 : s.getReg .x11 = BitVec.ofNat 64 (htWLo l))
    (h12 : s.getReg .x12 = BitVec.ofNat 64 (htLHi l))
    (h14 : s.getReg .x14 = BitVec.ofNat 64 ci)
    (h15 : s.getReg .x15 = BitVec.ofNat 64 sum0)
    (h16 : s.getReg .x16 = BitVec.ofNat 64 s1cnt0)
    (h17 : s.getReg .x17 = BitVec.ofNat 64 s1idx0)
    (h31 : s.getReg .x31 = BitVec.ofNat 64 k)
    (hcnt : let cnt := if k = 0 then htCnt0 l else if k = 1 then htCnt1 l else htCnt2 l
            ci + cnt ≤ htL l ∧ sum0 + 128 * cnt < 2 ^ 64 ∧ s1cnt0 + cnt < 2 ^ 64) :
    let cnt := if k = 0 then htCnt0 l else if k = 1 then htCnt1 l else htCnt2 l
    let wk := (ansWord ans ⟨k, by omega⟩).toNat
    let ds := dwUnpack l cnt ci wk
    ∃ t : MachineState, ∃ st cyc,
      st ≤ 16 * cnt + 8 ∧ cyc ≤ 22 * cnt + 8 ∧
      Steps image s st cyc t ∧
      t.pc = base + BitVec.ofNat 64 (4 * (if k + 1 < 3 then 26 else 50)) ∧
      t.getReg .x5 = (BitVec.ofNat 64 l <<< 6) + 0xffff00#64 ∧
      t.getReg .x6 = ADDR_HOUT ∧
      t.getReg .x11 = BitVec.ofNat 64 (htWLo l) ∧
      t.getReg .x12 = BitVec.ofNat 64 (htLHi l) ∧
      t.getReg .x14 = BitVec.ofNat 64 (ci + cnt) ∧
      t.getReg .x15 = BitVec.ofNat 64 (sum0 + ds.foldl (· + ·) 0) ∧
      t.getReg .x16 = BitVec.ofNat 64 (dwListS1Cnt l ci ds s1cnt0) ∧
      t.getReg .x17 = BitVec.ofNat 64 (dwListS1Idx l ci ds s1idx0) ∧
      t.getReg .x31 = BitVec.ofNat 64 (k + 1) ∧
      (∀ j < cnt, t.getByte (ADDR_DIGITS + BitVec.ofNat 64 (ci + j)) = BitVec.ofNat 8 (ds.getD j 0)) ∧
      (∀ a : Word, a.toNat < 0x1300 + ci ∨ 0x1300 + ci + cnt ≤ a.toNat → t.getByte a = s.getByte a) ∧
      RegsPreserved decodeWotsClob s t ∧
      MemEqOutside [(0x1300, 0x1320)] s t := by
  intro cnt wk ds
  have hcb := htCnt_bounds l hl
  have hcntPos : 0 < cnt := htCnt_ite_pos l k hl
  -- 1. `dwWHead` (`[26..30)`)
  have hsubH : CodeAt image (base + BitVec.ofNat 64 (4 * 26)) dwWHead := dwWHead_at hcode
  have hwkAddr : ADDR_HOUT + (BitVec.ofNat 64 k <<< 3) = ADDR_HOUT + BitVec.ofNat 64 (8 * k) :=
    congrArg (ADDR_HOUT + ·) (by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, bv_toNat_ofNat_mod, Nat.shiftLeft_eq]; omega)
  have hoblH : dwSymWH.res.obligs s := by
    simp only [Result.obligs, dwSymWH.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      h6, h31, show (3#64 : Word).toNat % 64 = 3 from rfl, hwkAddr]
    apply accessValid_of_nat
    · simp only [BitVec.toNat_add, bv_toNat_ofNat_mod, ADDR_HOUT, MEMORY_BYTES]; omega
    · simp only [BitVec.toNat_add, bv_toNat_ofNat_mod, ADDR_HOUT]; omega
  have hstH := symRun_reloc dwSymWH dwIndepWH hsubH s hpc hoblH
  set u0 := dwSymWH.res.st.toState s (dwSymWH.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 26) - 0x1000#64)) with hu0
  have hu0pc : u0.pc = base + BitVec.ofNat 64 (4 * 30) := by
    simp only [hu0, SymState.toState_pc, dwSymWH.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 26)) (BitVec.ofNat 64 (4 * 4))
  have hregs0 : RegsPreserved decodeWotsClob s u0 := SymState.regsPreserved dwPresWH s _
  have hmem0 : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil dwNilWH s _
  have hu0_7 : u0.getReg .x7 = BitVec.ofNat 64 wk := by
    simp only [hu0, SymState.toState_getReg, dwSymWH.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
      h6, h31, show (3#64 : Word).toNat % 64 = 3 from rfl, hwkAddr]
    have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl | rfl
    · simpa [wk, BitVec.add_zero] using hhout.1.trans (bv_ofNat_toNat _).symm
    · simpa [wk] using hhout.2.1.trans (bv_ofNat_toNat _).symm
    · simpa [wk] using hhout.2.2.1.trans (bv_ofNat_toNat _).symm
  have hu0_28 : u0.getReg .x28 = ((BitVec.ofNat 64 l <<< 6) + 0xffff00#64) + BitVec.ofNat 64 k := by
    simp only [hu0, SymState.toState_getReg, dwSymWH.res, RegFile.get, E.eval, BinOp.eval, h5, h31]
  -- 2. `lbu t3, 0x36(t3)` (`off 30`)
  have hcntAddr : u0.getReg .x28 + signExtend12 0x36#12 = RODATA_BASE + BitVec.ofNat 64 (400 + 64 * l + (0x36 + k)) := by
    rw [hu0_28, show signExtend12 0x36#12 = 0x36#64 from rfl, BitVec.add_assoc]
    have hsumOff : BitVec.ofNat 64 k + 0x36#64 = BitVec.ofNat 64 (0x36 + k) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [hsumOff]; exact htParamAddr_eq l hl (0x36 + k) (by omega)
  have hlbu := Steps.of_lbu (rd := .x28) (rs1 := .x28) (off := 0x36#12)
    (by rw [dwFetch30 hcode u0 hu0pc]; rfl)
    (by
      rw [hcntAddr]; apply accessValid_of_nat
      · rw [roData_addr_toNat (400 + 64 * l + (0x36 + k)) (by unfold D_LAYERS RODATA_LEN at *; omega)]
        simp only [RODATA_LO, MEMORY_BYTES]; unfold D_LAYERS at hl; omega
      · exact Nat.mod_one _)
  set u1 := (u0.setReg .x28 ((u0.getByte (u0.getReg .x28 + signExtend12 0x36#12)).zeroExtend 64)).setPC (u0.pc + 4#64) with hu1
  have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 31) := by
    change u0.pc + 4#64 = _; rw [hu0pc, BitVec.add_assoc]; rfl
  have hu1_28 : u1.getReg .x28 = BitVec.ofNat 64 cnt := by
    rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hcntAddr]
    have hu0Byte : u0.getByte (RODATA_BASE + BitVec.ofNat 64 (400 + 64 * l + (0x36 + k))) =
        roByte (400 + 64 * l + (0x36 + k)) := by
      have : u0.getByte (RODATA_BASE + BitVec.ofNat 64 (400 + 64 * l + (0x36 + k))) =
             s.getByte (RODATA_BASE + BitVec.ofNat 64 (400 + 64 * l + (0x36 + k))) := by
        simp [MachineState.getByte, hmem0]
      rw [this]; exact roData_getByte hro _ (by unfold D_LAYERS RODATA_LEN at *; omega)
    rw [hu0Byte]
    have hrp := ro_htParams ⟨l, hl⟩
    have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl | rfl
    · simp only [cnt, ↓reduceIte, Nat.add_zero]
      rw [hrp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.zeroExtend]; omega
    · simp only [cnt, ↓reduceIte, show (1 : Nat) ≠ 0 by decide]
      rw [show (0x36 + 1 : Nat) = 0x37 from rfl, hrp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.zeroExtend]; omega
    · simp only [cnt, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
      rw [show (0x36 + 2 : Nat) = 0x38 from rfl, hrp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.zeroExtend]; omega
  have hregs1 : RegsPreserved decodeWotsClob s u1 :=
    hregs0.trans (fun r hr => by
      rw [hu1, MachineState.getReg_setPC]
      exact setReg_regsPreserved (by decide) u0 _ r hr) (fun _ h => h) (fun _ h => h)
  have hmem1 : ∀ a, u1.getMem a = s.getMem a := fun a => by
    rw [hu1, MachineState.getMem_setPC, MachineState.getMem_setReg]; exact hmem0 a
  -- 3. Inner loop `dw_dloop_spec`
  have hu1_reg : ∀ r : Reg, r ≠ .x28 → u1.getReg r = u0.getReg r := fun r hr => by
    rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
  obtain ⟨u2, stD, cycD, hstDLe, hcycDLe, hstD, hu2pc, hu2_5, hu2_6, hu2_11, hu2_12, hu2_14, hu2_15,
    hu2_16, hu2_17, hu2_31, hu2Dig, hu2Oth, hregsD, hmemD⟩ :=
    dw_dloop_spec hcode l hl cnt hcntPos ci wk sum0 s1cnt0 s1idx0 hcnt.1 (ansWord ans ⟨k, by omega⟩).isLt
      hcnt.2.1 hcnt.2.2 ((BitVec.ofNat 64 l <<< 6) + 0xffff00#64) ADDR_HOUT (BitVec.ofNat 64 k)
      u1 hu1pc
      (by rw [hu1_reg .x5 (by decide)]; simp [hu0, dwSymWH.res, RegFile.get, E.eval, h5])
      (by rw [hu1_reg .x6 (by decide)]; simp [hu0, dwSymWH.res, RegFile.get, E.eval, h6])
      (by rw [hu1_reg .x7 (by decide)]; exact hu0_7)
      (by rw [hu1_reg .x11 (by decide)]; simp [hu0, dwSymWH.res, RegFile.get, E.eval, h11])
      (by rw [hu1_reg .x12 (by decide)]; simp [hu0, dwSymWH.res, RegFile.get, E.eval, h12])
      (by rw [hu1_reg .x14 (by decide)]; simp [hu0, dwSymWH.res, RegFile.get, E.eval, h14])
      (by rw [hu1_reg .x15 (by decide)]; simp [hu0, dwSymWH.res, RegFile.get, E.eval, h15])
      (by rw [hu1_reg .x16 (by decide)]; simp [hu0, dwSymWH.res, RegFile.get, E.eval, h16])
      (by rw [hu1_reg .x17 (by decide)]; simp [hu0, dwSymWH.res, RegFile.get, E.eval, h17])
      hu1_28
      (by rw [hu1_reg .x31 (by decide)]; simp [hu0, dwSymWH.res, RegFile.get, E.eval, h31])
  -- 4. `dwWTail` (`[47..50)`)
  have hsubT : CodeAt image (base + BitVec.ofNat 64 (4 * 47)) dwWTail := dwWTail_at hcode
  have hstT := symRun_reloc dwSymWT dwIndepWT hsubT u2 hu2pc trivial
  set t := dwSymWT.res.st.toState u2 (dwSymWT.res.pc.eval u2 + (base + BitVec.ofNat 64 (4 * 47) - 0x1000#64)) with ht
  have hmemT : ∀ a, t.getMem a = u2.getMem a := SymState.memEq_of_nil dwNilWT u2 _
  have htByte : ∀ a, t.getByte a = u2.getByte a := fun a => by simp [MachineState.getByte, hmemT]
  have hu1Byte : ∀ a, u1.getByte a = s.getByte a := fun a => by simp [MachineState.getByte, hmem1]
  have htpc : t.pc = base + BitVec.ofNat 64 (4 * (if k + 1 < 3 then 26 else 50)) := by
    simp only [ht, SymState.toState_pc, dwSymWT.res, E.eval, CmpOp.eval, BinOp.eval, hu2_31]
    have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl | rfl
    · simp only [show BitVec.ult (0#64 + 1#64) 3#64 = true from rfl, ↓reduceIte]
      simpa using bv_reloc_pc base (BitVec.ofNat 64 (4 * 47)) 0xffffffffffffffac#64
    · simp only [show BitVec.ult (1#64 + 1#64) 3#64 = true from rfl, ↓reduceIte]
      simpa using bv_reloc_pc base (BitVec.ofNat 64 (4 * 47)) 0xffffffffffffffac#64
    · simp only [show BitVec.ult (2#64 + 1#64) 3#64 = false from rfl, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 47)) (BitVec.ofNat 64 (4 * 3))
  have hstWH_eq : dwSymWH.res.steps = 4 ∧ dwSymWH.res.cycles = 4 := ⟨rfl, rfl⟩
  have hstWT_eq : dwSymWT.res.steps = 3 ∧ dwSymWT.res.cycles = 3 := ⟨rfl, rfl⟩
  refine ⟨t, 5 + stD + 3, 5 + cycD + 3, by omega, by omega,
    Steps.of_eq (((hstH.trans hlbu).trans hstD).trans hstT) (by omega) (by omega),
    htpc,
    by simp only [ht, SymState.toState_getReg, dwSymWT.res, RegFile.get, E.eval, hu2_5],
    by simp only [ht, SymState.toState_getReg, dwSymWT.res, RegFile.get, E.eval, hu2_6],
    by simp only [ht, SymState.toState_getReg, dwSymWT.res, RegFile.get, E.eval, hu2_11],
    by simp only [ht, SymState.toState_getReg, dwSymWT.res, RegFile.get, E.eval, hu2_12],
    by simp only [ht, SymState.toState_getReg, dwSymWT.res, RegFile.get, E.eval, hu2_14],
    by simp only [ht, SymState.toState_getReg, dwSymWT.res, RegFile.get, E.eval, hu2_15, ds],
    by simp only [ht, SymState.toState_getReg, dwSymWT.res, RegFile.get, E.eval, hu2_16, ds],
    by simp only [ht, SymState.toState_getReg, dwSymWT.res, RegFile.get, E.eval, hu2_17, ds],
    by simp only [ht, SymState.toState_getReg, dwSymWT.res, RegFile.get, E.eval, BinOp.eval, hu2_31]
       exact bv_ofNat_add k 1,
    fun j hj => (htByte _).trans (hu2Dig j hj),
    fun a ha => (htByte a).trans ((hu2Oth a ha).trans (hu1Byte a)),
    (hregs1.trans hregsD (fun _ h => h) (fun _ h => h)).trans (SymState.regsPreserved dwPresWT u2 _) (fun _ h => h) (fun _ h => h),
    fun a ha => (hmemT a).trans ((hmemD a ha).trans (hmem1 a))⟩


end ShrincsGolfCandidate.Cubic3S.Machine.DecodeWots
